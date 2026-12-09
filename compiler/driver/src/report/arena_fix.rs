//! Source-level `fix │ ...` and `hint:` rendering for structured `proto-check` errors.
//!
//! Kept outside the trusted core (`proto-check`) so the checker reports only what failed
//! and where, while fix text, hints, and source-text rewriting stay in the driver's report layer.

use proto_check::{CheckError, CheckFix};
use proto_syntax::{Fix, FixTarget, Span, SyntaxError};

/// Converts a `CheckError` to a `SyntaxError`, expanding any structured `CheckFix`
/// into a source-level code fix or hint.
pub(crate) fn check_error_to_syntax_error(source: &str, err: &CheckError) -> SyntaxError {
    let mut diag = err.to_syntax_error();
    let Some(kind) = err.check_fix else {
        return diag;
    };
    match kind {
        CheckFix::ArenaCloneExpr | CheckFix::ArenaReturnExpr | CheckFix::ArenaPushArg => {
            if let Some((fspan, repl)) = build_arena_fix(source, err.span, kind) {
                diag.fix = Some(Fix {
                    target: FixTarget::SameLine(fspan),
                    code: repl,
                    safe: false,
                    description: None,
                });
                diag.hint = None;
            } else if diag.hint.is_none() {
                diag.hint = Some("copy it out with `.clone_in(mem.heap)`".to_string());
            }
        }
        CheckFix::ArenaCallMut => {
            diag.hint = Some(
                "this call may store an arena allocation into the `mut` argument; copy values out with `.clone_in(mem.heap)`"
                    .to_string(),
            );
        }
        CheckFix::ArenaCallClosure => {
            diag.hint = Some(
                "this `mut` closure may store an arena allocation into an outer captured variable; copy values out with `.clone_in(mem.heap)`"
                    .to_string(),
            );
        }
        CheckFix::ArenaCallLock => {
            diag.hint = Some(
                "this call may store an arena allocation in a `Lock`; copy values out with `.clone_in(mem.heap)`"
                    .to_string(),
            );
        }
        CheckFix::ArenaOpaqueFnCall => {
            diag.hint = Some(
                "this stored function value may store an arena allocation into an outer variable or `Lock`; move the call outside the arena block or copy values out with `.clone_in(mem.heap)`"
                    .to_string(),
            );
        }
        CheckFix::CalleeArenaCallback => {
            diag.hint = Some(
                "the callback runs inside the callee's arena; copy values out with `.clone_in(mem.heap)` before storing them"
                    .to_string(),
            );
        }
        CheckFix::CalleeLocalCallback => {
            diag.hint = Some(
                "the callback receives a value that dies when the callee returns; copy the data out instead of storing it"
                    .to_string(),
            );
        }
        CheckFix::OwnParamViewReturn => {
            diag.hint = Some("return the list itself or a copy".to_string());
        }
        CheckFix::OwnParamViewStore => {
            diag.hint = Some(
                "borrow from a non-`own` parameter, or copy the elements out with `.clone()`"
                    .to_string(),
            );
        }
        CheckFix::ViewInOwnedSlot => {
            diag.hint = Some(
                "copy the view with `.clone()` before storing it in a `ref`, `Lock`, or other owned slot"
                    .to_string(),
            );
        }
        CheckFix::ViewInOwnedSlotParam => {
            diag.hint = Some(
                "copy the view with `.clone()` before passing it to this function".to_string(),
            );
        }
    }
    diag
}

fn build_arena_fix(source: &str, span: Span, kind: CheckFix) -> Option<(Span, String)> {
    match kind {
        CheckFix::ArenaCloneExpr => clone_fix(source, span),
        CheckFix::ArenaReturnExpr => return_clone_fix(source, span),
        CheckFix::ArenaPushArg => source.get(span.start..span.end).and_then(|r| {
            let (lp, rp) = (r.find('(')?, r.rfind(')')?);
            clone_inner_arg_fix(source, span.start, r, lp, rp)
        }),
        CheckFix::ArenaCallMut
        | CheckFix::ArenaCallClosure
        | CheckFix::ArenaCallLock
        | CheckFix::ArenaOpaqueFnCall
        | CheckFix::CalleeArenaCallback
        | CheckFix::CalleeLocalCallback
        | CheckFix::OwnParamViewReturn
        | CheckFix::OwnParamViewStore
        | CheckFix::ViewInOwnedSlot
        | CheckFix::ViewInOwnedSlotParam => None,
    }
}

fn clone_inner_arg_fix(
    source: &str,
    base: usize,
    call_text: &str,
    lp: usize,
    rp: usize,
) -> Option<(Span, String)> {
    let inner = call_text.get(lp + 1..rp)?;
    let trimmed = inner.trim_start();
    let replace_off = lp + 1 + (inner.len() - trimmed.len());
    let after = trimmed
        .strip_prefix("own")
        .filter(|rest| rest.starts_with(char::is_whitespace))
        .map_or(trimmed, str::trim_start);
    let end = after.trim_end();
    let clone_off = lp + 1 + (inner.len() - after.len());
    let clone_end = base + clone_off + end.len();
    let (_, repl) = clone_fix(source, Span::new(base + clone_off, clone_end))?;
    Some((Span::new(base + replace_off, clone_end), repl))
}

fn matching_close_paren(s: &str, open_idx: usize) -> Option<usize> {
    let bytes = s.as_bytes();
    let mut depth = 0usize;
    let mut in_string = false;
    let mut escaped = false;
    for (idx, &b) in bytes.iter().enumerate().skip(open_idx) {
        if in_string {
            if escaped {
                escaped = false;
            } else if b == b'\\' {
                escaped = true;
            } else if b == b'"' {
                in_string = false;
            }
            continue;
        }
        match b {
            b'"' => in_string = true,
            b'(' => depth += 1,
            b')' => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return Some(idx);
                }
            }
            _ => {}
        }
    }
    None
}

fn unwrap_wrapper_call_parens(expr: &str) -> Option<(usize, usize)> {
    let trimmed = expr.trim_end();
    for ctor in ["Err", "Ok", "Some"] {
        if let Some(rest) = trimmed.strip_prefix(ctor) {
            let after_ctor = rest.trim_start();
            if after_ctor.starts_with('(') {
                let lp = trimmed.len() - after_ctor.len();
                let rp = matching_close_paren(trimmed, lp)?;
                if rp + 1 == trimmed.len() {
                    return Some((lp, rp));
                }
            }
        }
    }
    None
}

fn return_clone_fix(source: &str, span: Span) -> Option<(Span, String)> {
    let r = source.get(span.start..span.end)?;
    if let Some(after_ret) = r.strip_prefix("return") {
        if after_ret.is_empty() || !after_ret.starts_with(char::is_whitespace) {
            return None;
        }
        let t = after_ret.trim_start();
        let t_start = span.start + r.len() - t.len();
        if let Some((lp, rp)) = unwrap_wrapper_call_parens(t) {
            return clone_inner_arg_fix(source, t_start, t, lp, rp);
        }
        return clone_fix(source, Span::new(t_start, span.end));
    }
    if r.contains(['\n', '\r']) {
        return None;
    }
    let tail = source.get(span.end..)?;
    let ws = tail.len() - tail.trim_start_matches([' ', '\t']).len();
    if tail.as_bytes().get(ws) == Some(&b'?') {
        let q_end = span.end + ws + 1;
        return Some((
            Span::new(span.end, q_end),
            " or e { return Err(e.clone_in(mem.heap)) }".to_string(),
        ));
    }
    None
}

fn clone_fix(source: &str, span: Span) -> Option<(Span, String)> {
    let raw = source.get(span.start..span.end)?;
    let t = raw.trim();
    if t.is_empty() || raw.contains(['\n', '\r']) || t.contains('=') || t.starts_with("own ") {
        return None;
    }
    let parens = t.contains(' ')
        && !(t.starts_with('(') && t.ends_with(')'))
        && !(t.starts_with('"') && t.ends_with('"'));
    Some((
        span,
        if parens {
            format!("({t}).clone_in(mem.heap)")
        } else {
            format!("{t}.clone_in(mem.heap)")
        },
    ))
}
