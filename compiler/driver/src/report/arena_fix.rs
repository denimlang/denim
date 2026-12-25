//! Source-level `fix │ ...` and `hint:` rendering for structured `denim-check` errors.
//!
//! Kept outside the trusted core (`denim-check`) so the checker reports only what failed
//! and where, while fix text, hints, and source-text rewriting stay in the driver's report layer.

use std::collections::HashMap;

use denim_check::{CheckError, CheckFix, CopyViewSite};
use denim_mir::{FnId, MirLocalId, MirModule, MirType};
use denim_syntax::{Fix, FixTarget, Span, SyntaxError};

/// Converts `CheckError`s to `SyntaxError`s, expanding any structured `CheckFix`
/// into a source-level code fix or hint and merging repeated coerced local-list
/// returns in the same function into a single diagnostic.
pub(crate) fn check_errors_to_syntax_errors(
    source: &str,
    mir: &MirModule,
    errors: &[CheckError],
) -> Vec<SyntaxError> {
    let mut out: Vec<SyntaxError> = Vec::with_capacity(errors.len());
    let mut coerced_returns: HashMap<(FnId, MirLocalId, Span), usize> = HashMap::new();
    for err in errors {
        let (diag, coerced_ret_span) = check_error_to_syntax_error(source, mir, err);
        if let (Some(CheckFix::ReturnLocalView { fn_id, local_id }), Some(ret_span)) =
            (err.check_fix, coerced_ret_span)
        {
            if let Some(&idx) = coerced_returns.get(&(fn_id, local_id, ret_span)) {
                out[idx].secondary.extend(diag.secondary);
                continue;
            }
            coerced_returns.insert((fn_id, local_id, ret_span), out.len());
        }
        out.push(diag);
    }
    out
}

/// `line` counts through every file of the program; the reader wants the one in the file of `fn_id`.
fn shown_line(mir: &MirModule, fn_id: FnId, line: u32) -> u32 {
    mir.resolve_loc(Span::new(0, 0), line, mir.functions[fn_id.0].span)
        .1
}

/// A value with a `drop` keeps what it borrows until it drops, not until its last use.
fn holder_drops_hint(mir: &MirModule, fn_id: FnId, holder: MirLocalId, line: u32) -> String {
    let local = &mir.functions[fn_id.0].locals[holder.0];
    let what = if local.is_temp {
        let line = shown_line(mir, fn_id, line);
        format!("the value made on line {line}")
    } else {
        format!("`{}`", local.name)
    };
    format!(
        "{what} drops at the end of its block, not after its last use: move this after that block, or keep {what} in a smaller block"
    )
}

/// A change made to the copy would never reach the original, so each hint keeps one value.
fn cell_copy_hint(source: &str, span: Span, is_payload: bool) -> &'static str {
    if is_payload {
        return "store it as a `ref`, such as `Option[ref T]`, so this name shares the same value";
    }
    let before = source.get(..span.start).unwrap_or("");
    let line_start = before.rfind('\n').map_or(0, |i| i + 1);
    let line = source.get(line_start..).unwrap_or("");
    if line.trim_start().starts_with("for ") {
        "loop over the positions and point at each one: `x := Ptr(xs[i])`"
    } else {
        "point at it instead: `x := Ptr(...)`"
    }
}

fn check_error_to_syntax_error(
    source: &str,
    mir: &MirModule,
    err: &CheckError,
) -> (SyntaxError, Option<Span>) {
    let mut diag = err.to_syntax_error();
    let Some(kind) = err.check_fix else {
        return (diag, None);
    };
    let mut coerced_ret_span = None;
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
        CheckFix::ArenaNoClone => {
            diag.hint = Some(
                "this type has a `drop` and no `clone`, so make the value outside the arena block"
                    .to_string(),
            );
        }
        CheckFix::ReturnLocalView { fn_id, local_id } => {
            coerced_ret_span =
                apply_return_local_view(source, mir, err.span, fn_id, local_id, &mut diag);
        }
        CheckFix::BorrowIndexElem => {
            if let Some((fspan, repl)) = build_with_borrow_elem_fix(source, err.span) {
                diag.fix = Some(Fix {
                    target: FixTarget::SameLine(fspan),
                    code: repl,
                    safe: false,
                    description: None,
                });
                diag.hint = Some("or call `.clone()` / `.pop()` to take an owned copy".to_string());
            } else {
                diag.hint = Some(
                    "borrow it with `with x := ... { ... }`, or call `.take()`, `mem.replace(...)`, or `.clone()`"
                        .to_string(),
                );
            }
        }
        CheckFix::HolderDrops {
            fn_id,
            holder,
            line,
        } => {
            diag.hint = Some(holder_drops_hint(mir, fn_id, holder, line));
        }
        CheckFix::CellCopy { is_payload } => {
            diag.hint = Some(cell_copy_hint(source, err.span, is_payload).to_string());
        }
        CheckFix::TakeOrReplace { has_take } => {
            let hint = if has_take {
                "use `.take()` or `mem.replace(mut ..., ...)` to take the value out, or call `.clone()`"
            } else {
                "use `mem.replace(mut ..., ...)` to swap another value in, or call `.clone()`"
            };
            diag.hint = Some(hint.to_string());
        }
        CheckFix::StringReadNeedsOwn { read_span } => {
            if read_span.start < read_span.end
                && read_span.end <= source.len()
                && !source[read_span.start..read_span.end].contains('\n')
            {
                let expr_text = source[read_span.start..read_span.end].trim();
                diag.fix = Some(Fix {
                    target: FixTarget::SameLine(read_span),
                    code: format!("own {expr_text}"),
                    safe: true,
                    description: Some("marked string move `own`".to_string()),
                });
                diag.hint = Some(format!(
                    "or call `{expr_text}.clone()` to keep using `{expr_text}`"
                ));
            } else {
                diag.hint = Some("mark it `own` to move it, or call `.clone()`".to_string());
            }
        }
        CheckFix::InnerLocalBorrow {
            fn_id,
            src_id,
            dest_id,
        } => {
            apply_inner_local_borrow_hint(source, mir, fn_id, src_id, dest_id, &mut diag);
        }
        CheckFix::CopyViewEscape {
            fn_id,
            src_id,
            dest_id,
            site,
            clone_in,
            holds_view: true,
        } => {
            apply_copy_view_escape_hint(mir, fn_id, src_id, dest_id, site, clone_in, &mut diag);
        }
        CheckFix::CopyViewEscape {
            fn_id,
            src_id,
            holds_view: false,
            ..
        } => {
            let name = &mir.functions[fn_id.0].locals[src_id.0].name;
            diag.hint = Some(format!(
                "copying does not detach it from `{name}`: use the copy only while `{name}` lives, or make `{name}` where the copy goes"
            ));
        }
        CheckFix::BorrowIntoTypeParam => {
            if let Some((fspan, repl)) = build_borrow_into_type_param_fix(source, err.span) {
                diag.fix = Some(Fix {
                    target: FixTarget::SameLine(fspan),
                    code: repl,
                    safe: false,
                    description: None,
                });
            }
            if diag.hint.is_none() {
                diag.hint = Some("add `.clone()` so the value owns its data".to_string());
            }
        }
        other => {
            if let Some(hint) = static_check_fix_hint(other) {
                diag.hint = Some(hint.to_string());
            }
        }
    }
    (diag, coerced_ret_span)
}

fn static_check_fix_hint(kind: CheckFix) -> Option<&'static str> {
    Some(match kind {
        CheckFix::ArenaCallMut => {
            "this call may store an arena allocation into the `mut` argument; copy values out with `.clone_in(mem.heap)`"
        }
        CheckFix::ArenaMixedValues { .. } => {
            "make the container and everything put in it inside this block, not copied or moved in from outside"
        }
        CheckFix::ArenaCallClosure => {
            "this `mut` closure may store an arena allocation into an outer captured variable; copy values out with `.clone_in(mem.heap)`"
        }
        CheckFix::ArenaCallLock => {
            "this call may store an arena allocation in a `Lock`; copy values out with `.clone_in(mem.heap)`"
        }
        CheckFix::ArenaOpaqueFnCall => {
            "this stored function value may store an arena allocation into an outer variable or `Lock`; move the call outside the arena block or copy values out with `.clone_in(mem.heap)`"
        }
        CheckFix::CalleeArenaCallback => {
            "the callback runs inside the callee's arena; copy values out with `.clone_in(mem.heap)` before storing them"
        }
        CheckFix::CalleeLocalCallback => {
            "the callback receives a value that dies when the callee returns; copy the data out instead of storing it"
        }
        CheckFix::OwnParamViewReturn => "return the list itself or a copy",
        CheckFix::OwnParamViewStore => {
            "borrow from a non-`own` parameter, or copy the elements out with `.clone()`"
        }
        CheckFix::NestedElemRule => {
            "store one row at a time, `to[i] = from[i]` in a loop, or write the rows out as `[[a, b], [c, d]]`"
        }
        CheckFix::ViewInOwnedSlot => {
            "copy the view with `.clone()` before storing it in a `ref`, `Lock`, or other owned slot"
        }
        CheckFix::ViewInOwnedSlotParam => {
            "copy the view with `.clone()` before passing it to this function"
        }
        _ => return None,
    })
}

fn build_arena_fix(source: &str, span: Span, kind: CheckFix) -> Option<(Span, String)> {
    match kind {
        CheckFix::ArenaCloneExpr => clone_fix(source, span),
        CheckFix::ArenaReturnExpr => return_clone_fix(source, span),
        CheckFix::ArenaPushArg => source.get(span.start..span.end).and_then(|r| {
            let (lp, rp) = (r.find('(')?, r.rfind(')')?);
            clone_inner_arg_fix(source, span.start, r, lp, rp, true)
        }),
        CheckFix::ArenaCallMut
        | CheckFix::ArenaNoClone
        | CheckFix::ArenaMixedValues { .. }
        | CheckFix::ArenaCallClosure
        | CheckFix::ArenaCallLock
        | CheckFix::ArenaOpaqueFnCall
        | CheckFix::CalleeArenaCallback
        | CheckFix::CalleeLocalCallback
        | CheckFix::OwnParamViewReturn
        | CheckFix::OwnParamViewStore
        | CheckFix::ReturnLocalView { .. }
        | CheckFix::ViewInOwnedSlot
        | CheckFix::ViewInOwnedSlotParam
        | CheckFix::BorrowIntoTypeParam
        | CheckFix::BorrowIndexElem
        | CheckFix::NestedElemRule
        | CheckFix::TakeOrReplace { .. }
        | CheckFix::CellCopy { .. }
        | CheckFix::HolderDrops { .. }
        | CheckFix::InnerLocalBorrow { .. }
        | CheckFix::CopyViewEscape { .. }
        | CheckFix::StringReadNeedsOwn { .. } => None,
    }
}

fn build_borrow_into_type_param_fix(source: &str, span: Span) -> Option<(Span, String)> {
    let raw = source.get(span.start..span.end)?;
    if raw.contains('\n') || raw.contains(":=") || raw.contains('{') || raw.contains('}') {
        return None;
    }
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return None;
    }
    if let Some(rest) = trimmed.strip_prefix("return ") {
        let expr = rest.trim();
        if expr.is_empty() {
            return None;
        }
        return Some((span, format!("return {}", clone_inside_wrapper(expr))));
    }
    Some((span, clone_inside_wrapper(trimmed)))
}

/// `Some(x)`, `Ok(x)` and `Err(x)` get `.clone()` on `x`, since a bare `Ok(x).clone()`
/// has no `Result` type to build; anything else gets it at the end.
fn clone_inside_wrapper(expr: &str) -> String {
    for wrapper in ["Some(", "Ok(", "Err("] {
        if let Some(inner) = expr.strip_prefix(wrapper).and_then(|r| r.strip_suffix(')'))
            && parens_balanced(inner)
        {
            return format!("{wrapper}{}.clone())", inner.trim());
        }
    }
    format!("{expr}.clone()")
}

fn parens_balanced(text: &str) -> bool {
    let mut depth = 0i32;
    for c in text.chars() {
        match c {
            '(' | '[' => depth += 1,
            ')' | ']' => depth -= 1,
            _ => {}
        }
        if depth < 0 {
            return false;
        }
    }
    depth == 0
}

fn apply_copy_view_escape_hint(
    mir: &MirModule,
    fn_id: FnId,
    src_id: MirLocalId,
    dest_id: Option<MirLocalId>,
    site: CopyViewSite,
    clone_in: bool,
    diag: &mut SyntaxError,
) {
    let Some(func) = mir.functions.get(fn_id.0) else {
        return;
    };
    let Some(src) = func.locals.get(src_id.0) else {
        return;
    };
    let clone_call = if clone_in {
        "clone_in(mem.heap)"
    } else {
        "clone()"
    };
    let src_ty = match &src.ty {
        MirType::Ptr(inner) => inner.as_ref(),
        other => other,
    };
    let copy_expr = if !src.is_temp {
        match src_ty {
            MirType::List { .. } => format!("{}.{clone_call}", src.name),
            MirType::Array { .. } => format!("{}[..].{clone_call}", src.name),
            _ => format!("v.{clone_call}"),
        }
    } else {
        format!("v.{clone_call}")
    };
    let site_ty = match site {
        CopyViewSite::Return => Some(&func.return_type),
        CopyViewSite::Store => dest_id.and_then(|id| func.locals.get(id.0)).map(|l| &l.ty),
        CopyViewSite::Lock => None,
    };
    let inner_site_ty = site_ty.map(|t| match t {
        MirType::Ptr(inner) => inner.as_ref(),
        other => other,
    });
    let hint = if let Some(ty) = inner_site_ty
        && matches!(ty, MirType::Option(_))
    {
        let owned_ty = describe_owned_copy_type(mir, ty);
        match site {
            CopyViewSite::Return => format!(
                "return `{owned_ty}` and copy the elements out (for example `Some({copy_expr})`)"
            ),
            CopyViewSite::Lock => format!(
                "store `{owned_ty}` in `Lock` and copy the elements out (for example `Some({copy_expr})`)"
            ),
            CopyViewSite::Store => format!(
                "store `{owned_ty}` and copy the elements out (for example `Some({copy_expr})`)"
            ),
        }
    } else {
        format!(
            "copy the elements out with `{copy_expr}` instead of cloning a value holding a view"
        )
    };
    diag.hint = Some(hint);
}

fn describe_owned_copy_type(mir: &MirModule, ty: &MirType) -> String {
    match ty {
        MirType::View { elem } => format!("[..]{}", describe_owned_copy_type(mir, elem)),
        MirType::Option(inner) => format!("Option[{}]", describe_owned_copy_type(mir, inner)),
        MirType::Result { ok, err } => format!(
            "Result[{}, {}]",
            describe_owned_copy_type(mir, ok),
            describe_owned_copy_type(mir, err)
        ),
        MirType::Ptr(inner) => describe_owned_copy_type(mir, inner),
        other => format_mir_type(mir, other),
    }
}

fn apply_inner_local_borrow_hint(
    source: &str,
    mir: &MirModule,
    fn_id: FnId,
    src_id: MirLocalId,
    dest_id: MirLocalId,
    diag: &mut SyntaxError,
) {
    let Some(func) = mir.functions.get(fn_id.0) else {
        return;
    };
    let (Some(src), Some(dest)) = (func.locals.get(src_id.0), func.locals.get(dest_id.0)) else {
        return;
    };
    if let Some((close_span, close_line)) = find_enclosing_block_end(source, src.decl_span.end) {
        let dest_line = crate::line_col_of(source, dest.decl_span.start).0 as usize;
        let src_line = crate::line_col_of(source, src.decl_span.start).0 as usize;
        if close_line >= src_line && src.decl_depth > dest.decl_depth {
            diag.secondary
                .push((close_span, format!("`{}` dies here", src.name)));
            let close_line = shown_line(mir, fn_id, close_line as u32);
            let dest_line = shown_line(mir, fn_id, dest_line as u32);
            diag.hint = Some(format!(
                "`{}` dies at the end of the block on line {close_line}; declare `{}` before `{}` (line {dest_line})",
                src.name, src.name, dest.name
            ));
        }
    }
}

fn find_enclosing_block_end(source: &str, from: usize) -> Option<(Span, usize)> {
    let bytes = source.as_bytes();
    let mut depth = 0i32;
    let mut i = from.min(bytes.len());
    let mut in_str = false;
    let mut escaped = false;
    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            if escaped {
                escaped = false;
            } else if b == b'\\' {
                escaped = true;
            } else if b == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if b == b'/' && bytes.get(i + 1) == Some(&b'/') {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        match b {
            b'"' => in_str = true,
            b'{' => depth += 1,
            b'}' => {
                if depth == 0 {
                    let line = crate::line_col_of(source, i).0 as usize;
                    return Some((Span::new(i, i + 1), line));
                }
                depth -= 1;
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn build_with_borrow_elem_fix(source: &str, span: Span) -> Option<(Span, String)> {
    let line_start = source[..span.start].rfind('\n').map_or(0, |i| i + 1);
    let line_end = source[span.end..]
        .find('\n')
        .map_or(source.len(), |i| span.end + i);
    let line = &source[line_start..line_end];
    let code_part = match line.find("//") {
        Some(i) => &line[..i],
        None => line,
    };
    let trimmed = code_part.trim();
    let eq_pos = trimmed.find(":=")?;
    let lhs = trimmed[..eq_pos].trim();
    let rhs = trimmed[eq_pos + 2..].trim();
    if rhs.is_empty() {
        return None;
    }
    let lhs_ident = lhs.strip_prefix("mut ").map_or(lhs, str::trim);
    if lhs_ident.is_empty()
        || !lhs_ident
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return None;
    }
    let trim_start = line_start + line.len() - line.trim_start().len();
    let trim_end = line_start + code_part.trim_end().len();
    Some((
        Span::new(trim_start, trim_end),
        format!("with {lhs} := {rhs} {{ ... }}"),
    ))
}

enum WholeListView {
    Slice,
    Coerced,
}

fn apply_return_local_view(
    source: &str,
    mir: &MirModule,
    raw_span: Span,
    fn_id: FnId,
    local_id: MirLocalId,
    diag: &mut SyntaxError,
) -> Option<Span> {
    let func = mir.functions.iter().find(|f| f.id == fn_id)?;
    let local = func.locals.get(local_id.0)?;
    let fn_desc = if func.is_closure {
        "this closure".to_string()
    } else {
        format!("`{}`", func.name)
    };
    let expr_part = returned_expr_span(source, raw_span)
        .filter(|(_, text)| !text.is_empty() && !text.contains(['\n', '\r']));
    let (expr_span, expr_text) = match expr_part {
        Some((sp, text)) => {
            diag.span = sp;
            (sp, text)
        }
        None => (raw_span, "this view"),
    };

    // A `string` can be returned as its own copy without changing anything else.
    let copy_fix = (func.return_type == MirType::String && expr_part.is_some())
        .then(|| owned_copy_fix(expr_span, expr_text))
        .flatten();

    if local.is_temp {
        diag.message = format!(
            "`{expr_text}` borrows a temporary value, which is freed when {fn_desc} returns"
        );
        diag.hint = Some(
            "the temporary value is freed on return; return an owned value or borrow from a parameter"
                .to_string(),
        );
        if copy_fix.is_some() {
            diag.hint = None;
        }
        diag.fix = copy_fix;
        return None;
    }

    let local_name = local.name.as_str();
    for (_, sec_label) in &mut diag.secondary {
        if sec_label == "local buffer declared here" {
            *sec_label = format!("`{local_name}` is declared here");
        }
    }

    let whole_list_elem = if !local.is_param {
        match (&local.ty, &func.return_type) {
            (MirType::List { elem: le }, MirType::View { elem: re }) if le == re => {
                Some(le.as_ref())
            }
            _ => None,
        }
    } else {
        None
    };

    if let Some(elem_ty) = whole_list_elem
        && let Some(kind) = classify_whole_list_view(expr_text, local_name)
    {
        return apply_whole_list_return_fix(
            source,
            mir,
            func.decl_line,
            &fn_desc,
            local_name,
            expr_span,
            expr_text,
            elem_ty,
            kind,
            diag,
        );
    }

    diag.message =
        format!("`{expr_text}` borrows `{local_name}`, which is freed when {fn_desc} returns");
    diag.hint = Some(
        if let MirType::View { elem } = &func.return_type
            && expr_part.is_some()
        {
            let list_ty = format!("[..]{}", format_mir_type(mir, elem));
            format!("return `{expr_text}.clone()` and change the return type to `{list_ty}`")
        } else {
            "return an owned copy instead of a view, or borrow from a parameter".to_string()
        },
    );
    if copy_fix.is_some() {
        diag.hint = None;
    }
    diag.fix = copy_fix;
    None
}

fn owned_copy_fix(expr_span: Span, expr_text: &str) -> Option<Fix> {
    // `.clone()` would bind to the last branch only.
    if expr_text.starts_with("if ") || expr_text.starts_with("switch ") {
        return None;
    }
    Some(Fix {
        target: FixTarget::SameLine(expr_span),
        code: format!("{expr_text}.clone()"),
        safe: false,
        description: None,
    })
}

#[allow(clippy::too_many_arguments)]
fn apply_whole_list_return_fix(
    source: &str,
    mir: &MirModule,
    fn_decl_line: u32,
    fn_desc: &str,
    local_name: &str,
    expr_span: Span,
    expr_text: &str,
    elem_ty: &MirType,
    kind: WholeListView,
    diag: &mut SyntaxError,
) -> Option<Span> {
    let elem_name = format_mir_type(mir, elem_ty);
    let list_ty = format!("[..]{elem_name}");
    match kind {
        WholeListView::Slice => {
            diag.message = format!(
                "`{expr_text}` borrows `{local_name}`, which is freed when {fn_desc} returns"
            );
            diag.fix = Some(Fix {
                target: FixTarget::SameLine(expr_span),
                code: local_name.to_string(),
                safe: false,
                description: None,
            });
            diag.hint = Some(format!(
                "also change the return type to `{list_ty}`, so the list moves to the caller"
            ));
            None
        }
        WholeListView::Coerced => {
            diag.message = format!(
                "{fn_desc} returns a view of `{local_name}`, which is freed when {fn_desc} returns"
            );
            let view_ty = format!("[]{elem_name}");
            if let Some(ret_span) = find_fn_return_type_span(source, fn_decl_line, &view_ty) {
                diag.span = ret_span;
                diag.secondary = vec![(expr_span, format!("`{local_name}` is returned here"))];
                diag.fix = Some(Fix {
                    target: FixTarget::SameLine(ret_span),
                    code: list_ty,
                    safe: false,
                    description: None,
                });
                diag.hint = None;
                Some(ret_span)
            } else {
                diag.hint = Some(format!(
                    "change the return type to `{list_ty}`, so the list moves to the caller"
                ));
                None
            }
        }
    }
}

fn returned_expr_span(source: &str, span: Span) -> Option<(Span, &str)> {
    let raw = source.get(span.start..span.end)?;
    if let Some(after_ret) = raw.strip_prefix("return")
        && after_ret.starts_with(char::is_whitespace)
    {
        let trimmed_start = after_ret.trim_start();
        let start = span.start + raw.len() - trimmed_start.len();
        let expr = trimmed_start.trim_end();
        let end = start + expr.len();
        if end > start {
            return Some((Span::new(start, end), expr));
        }
    }
    let trimmed_start = raw.trim_start();
    let start = span.start + raw.len() - trimmed_start.len();
    let expr = trimmed_start.trim_end();
    (!expr.is_empty()).then(|| (Span::new(start, start + expr.len()), expr))
}

fn strip_outer_parens(mut s: &str) -> &str {
    loop {
        let t = s.trim();
        if let Some(inner) = t.strip_prefix('(').and_then(|r| r.strip_suffix(')')) {
            s = inner;
        } else {
            return t;
        }
    }
}

fn classify_whole_list_view(expr_text: &str, local_name: &str) -> Option<WholeListView> {
    let core = strip_outer_parens(expr_text);
    if core == local_name {
        return Some(WholeListView::Coerced);
    }
    let rest = core.strip_prefix(local_name)?.trim_start();
    let inside = rest.strip_prefix('[')?.strip_suffix(']')?.trim();
    (inside == "..").then_some(WholeListView::Slice)
}

fn find_fn_return_type_span(source: &str, start_line: u32, view_ty: &str) -> Option<Span> {
    if start_line == 0 {
        return None;
    }
    let mut line = 1u32;
    let mut line_start = 0usize;
    for (idx, b) in source.bytes().enumerate() {
        if line == start_line {
            break;
        }
        if b == b'\n' {
            line += 1;
            line_start = idx + 1;
        }
    }
    if line != start_line || line_start > source.len() {
        return None;
    }
    let line_end = source[line_start..]
        .find('\n')
        .map_or(source.len(), |off| line_start + off);
    let header = &source[line_start..line_end];
    let arrow = header.find("->")?;
    let after_arrow = &header[arrow + 2..];
    let rel = after_arrow.find(view_ty)?;
    let start = line_start + arrow + 2 + rel;
    Some(Span::new(start, start + view_ty.len()))
}

fn format_mir_type(mir: &MirModule, ty: &MirType) -> String {
    match ty {
        MirType::Int(k) => k.name().to_string(),
        MirType::Float(k) => k.name().to_string(),
        MirType::Bool => "bool".to_string(),
        MirType::String => "string".to_string(),
        MirType::Void => "void".to_string(),
        MirType::Struct(sid) => mir.structs[sid.0].name.clone(),
        MirType::Enum(eid) => mir.enums[eid.0].name.clone(),
        MirType::Option(inner) => format!("Option[{}]", format_mir_type(mir, inner)),
        MirType::Result { ok, err } => format!(
            "Result[{}, {}]",
            format_mir_type(mir, ok),
            format_mir_type(mir, err)
        ),
        MirType::View { elem } => format!("[]{}", format_mir_type(mir, elem)),
        MirType::List { elem } => format!("[..]{}", format_mir_type(mir, elem)),
        MirType::Array { len, elem } => format!("[{len}]{}", format_mir_type(mir, elem)),
        MirType::Ref { inner } => format!("ref {}", format_mir_type(mir, inner)),
        MirType::Weak { inner } => format!("weak {}", format_mir_type(mir, inner)),
        MirType::Ptr(inner) => format_mir_type(mir, inner),
        _ => "T".to_string(),
    }
}

fn clone_inner_arg_fix(
    source: &str,
    base: usize,
    call_text: &str,
    lp: usize,
    rp: usize,
    keep_own: bool,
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
    let (inner_span, repl) = clone_fix(source, Span::new(base + clone_off, clone_end))?;
    if keep_own {
        Some((inner_span, repl))
    } else {
        Some((Span::new(base + replace_off, inner_span.end), repl))
    }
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

fn unwrap_wrapper_call_parens(expr: &str) -> Option<(usize, usize, bool)> {
    let trimmed = expr.trim_end();
    let lp = trimmed.find('(')?;
    let head = trimmed[..lp].trim_end();
    if head.is_empty()
        || !head
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'.')
    {
        return None;
    }
    let last_seg = head.rsplit('.').next()?;
    if !last_seg.starts_with(|c: char| c.is_ascii_uppercase()) {
        return None;
    }
    let rp = matching_close_paren(trimmed, lp)?;
    if rp + 1 != trimmed.len() {
        return None;
    }
    let inner = &trimmed[lp + 1..rp];
    if inner.trim().is_empty() || has_top_level_comma(inner) {
        return None;
    }
    let keep_own = !matches!(head, "Err" | "Ok" | "Some");
    Some((lp, rp, keep_own))
}

fn has_top_level_comma(s: &str) -> bool {
    let mut depth = 0usize;
    let mut in_string = false;
    let mut escaped = false;
    for b in s.bytes() {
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
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth = depth.saturating_sub(1),
            b',' if depth == 0 => return true,
            _ => {}
        }
    }
    false
}

fn return_clone_fix(source: &str, span: Span) -> Option<(Span, String)> {
    let r = source.get(span.start..span.end)?;
    if let Some(after_ret) = r.strip_prefix("return") {
        if after_ret.is_empty() || !after_ret.starts_with(char::is_whitespace) {
            return None;
        }
        let t = after_ret.trim_start();
        let t_start = span.start + r.len() - t.len();
        if let Some((lp, rp, keep_own)) = unwrap_wrapper_call_parens(t) {
            return clone_inner_arg_fix(source, t_start, t, lp, rp, keep_own);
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
    if t.is_empty() || raw.contains(['\n', '\r']) || t.contains('=') {
        return None;
    }
    let stripped = t.strip_prefix("own ").map(str::trim_start);
    // Inside a call `own` marks the argument and stays; after `=` the clone is a fresh value.
    let in_call_args = source[..span.start].trim_end().ends_with(['(', ',']);
    let own = if stripped.is_some() && in_call_args {
        "own "
    } else {
        ""
    };
    let t = stripped.unwrap_or(t);
    if t.is_empty() {
        return None;
    }
    if let Some(base) = t.strip_suffix(".clone()") {
        let base = base.trim_end();
        if !base.is_empty() {
            return Some((span, format!("{own}{base}.clone_in(mem.heap)")));
        }
    }
    let lead = raw.len() - raw.trim_start().len();
    if let Some((lp, rp, keep_own)) = unwrap_wrapper_call_parens(t) {
        return clone_inner_arg_fix(source, span.start + lead, t, lp, rp, keep_own);
    }
    let parens = t.contains(' ')
        && !(t.starts_with('(') && t.ends_with(')'))
        && !(t.starts_with('"') && t.ends_with('"'));
    Some((
        span,
        if parens {
            format!("{own}({t}).clone_in(mem.heap)")
        } else {
            format!("{own}{t}.clone_in(mem.heap)")
        },
    ))
}
