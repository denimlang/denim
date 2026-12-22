//! "Guard with `if ...`" for `denim check --json --actions`: wraps the statement of an unproved
//! check in the condition `denim report` suggests. The edit is offered only after checking the
//! edited file: it must compile, with this check proved and no more checks left at runtime.

use std::path::Path;

use denim_sema::hir::{HirModule, HirStmt, HirStmtKind};
use denim_sema::hir_walk::{HirNode, walk_block_nodes};
use denim_syntax::{Span, TokenKind};

use crate::definition::find_entry_start;
use crate::lock::LockMode;
use crate::target::{LoadedTarget, load_target_with_stdin};
use crate::verbose::StageLog;
use crate::{CheckOutcome, report, run_check_pipeline};

/// Replaces `span` (byte offsets in the file under the cursor) with `new_text`.
pub(crate) struct GuardEdit {
    pub cond: String,
    pub span: Span,
    pub new_text: String,
}

pub(crate) fn guard_edit_at(
    path: &Path,
    file_src: &str,
    target: &LoadedTarget,
    cursor: usize,
) -> Option<GuardEdit> {
    let before = check_quietly(target)?;
    let proved = before.proved.as_ref()?;
    let entry = proved
        .summary
        .reachable_entries(&proved.mir)
        .into_iter()
        .filter(|e| !e.proved && e.span.start <= cursor && cursor < e.span.end)
        .min_by_key(|e| e.span.end - e.span.start)?;
    let cond = report::format_entry(&proved.mir, entry).guard?;
    if calls_something(&cond) {
        return None;
    }
    let stmt = innermost_stmt(before.module.as_ref()?, entry.span)?;
    if !matches!(
        stmt.kind,
        HirStmtKind::Assign { .. } | HirStmtKind::Expr(_) | HirStmtKind::Return(_)
    ) {
        return None;
    }
    let entry_start = find_entry_start(target);
    let local = Span::new(
        stmt.span.start.checked_sub(entry_start)?,
        stmt.span.end.checked_sub(entry_start)?,
    );
    let edit = wrap_in_if(file_src, local, cond)?;

    let edited = format!(
        "{}{}{}",
        &file_src[..edit.span.start],
        edit.new_text,
        &file_src[edit.span.end..]
    );
    let after = check_quietly(&load_target_with_stdin(path, edited.clone(), true).ok()?)?;
    let after = after.proved.as_ref()?;
    // The same expression inside the edit, still unproved: the guard does not help.
    let checked = |src: &str, span: Span| {
        let (start, end) = (
            span.start.checked_sub(entry_start)?,
            span.end.checked_sub(entry_start)?,
        );
        src.get(start..end).map(str::to_owned)
    };
    let wanted = checked(file_src, entry.span)?;
    let edited_end = entry_start + edit.span.start + edit.new_text.len();
    let still_unproved = after.summary.reachable_entries(&after.mir).iter().any(|e| {
        !e.proved
            && e.span.start >= entry_start + edit.span.start
            && e.span.end <= edited_end
            && checked(&edited, e.span).as_ref() == Some(&wanted)
    });
    let more = after.counts.runtime_checks > proved.counts.runtime_checks;
    (!still_unproved && !more).then_some(edit)
}

/// The check outcome, or `None` when the code has errors.
fn check_quietly(target: &LoadedTarget) -> Option<CheckOutcome> {
    let mut stages = StageLog::new(false, false);
    let outcome =
        run_check_pipeline(target, false, LockMode::Skip, true, false, &mut stages).ok()?;
    outcome.errors.is_empty().then_some(outcome)
}

/// A guard runs before the statement, so a call in it would run twice.
fn calls_something(cond: &str) -> bool {
    let tokens = denim_syntax::lex(cond).tokens;
    tokens.windows(2).any(|pair| {
        matches!(pair[0].kind, TokenKind::Ident(_) | TokenKind::RBracket)
            && pair[1].kind == TokenKind::LParen
    })
}

fn innermost_stmt(hir: &HirModule, check: Span) -> Option<HirStmt> {
    let mut best: Option<HirStmt> = None;
    for f in &hir.functions {
        walk_block_nodes(&f.body, &mut |node| {
            if let HirNode::Stmt(s) = node
                && s.span.start <= check.start
                && check.end <= s.span.end
                && best
                    .as_ref()
                    .is_none_or(|b| s.span.end - s.span.start <= b.span.end - b.span.start)
            {
                best = Some(s.clone());
            }
        });
    }
    best
}

/// Only a statement alone on its lines is wrapped; a comment after it moves inside with it.
fn wrap_in_if(src: &str, stmt: Span, cond: String) -> Option<GuardEdit> {
    let line_start = src[..stmt.start].rfind('\n').map_or(0, |i| i + 1);
    let indent = &src[line_start..stmt.start];
    let line_end = src[stmt.end..]
        .find('\n')
        .map_or(src.len(), |i| stmt.end + i);
    let after = src[stmt.end..line_end].trim();
    if !indent.trim().is_empty() || !(after.is_empty() || after.starts_with("//")) {
        return None;
    }
    let span = Span::new(stmt.start, line_end);
    // Indenting the lines of a multi-line string would change its text.
    let splits_a_token = denim_syntax::lex(src).tokens.iter().any(|t| {
        t.span.start >= span.start
            && t.span.end <= span.end
            && !matches!(t.kind, TokenKind::Newline)
            && src[t.span.start..t.span.end].contains('\n')
    });
    if splits_a_token {
        return None;
    }
    let mut body = String::new();
    for line in src[span.start..span.end].lines() {
        if !body.is_empty() {
            body.push('\n');
        }
        let line = line.trim_end();
        let line = line.strip_prefix(indent).unwrap_or(line);
        if !line.is_empty() {
            body.push_str(indent);
            body.push_str("    ");
            body.push_str(line);
        }
    }
    let new_text = format!("if {cond} {{\n{body}\n{indent}}}");
    Some(GuardEdit {
        cond,
        span,
        new_text,
    })
}
