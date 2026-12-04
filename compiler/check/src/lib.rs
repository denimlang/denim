//! The checker kernel (`proto-check`): ownership, moves, views, loans, and ghosts.
//!
//! Designed to be small, self-contained, and human-readable in full (`plan.md` §2).
//! Enforces:
//! - `TYP-18` / `TYP-22`: moves (`own`), use-after-move, copy vs move by content.
//! - `TYP-09` / `EXP-14`: second-class views, view structs (`with`/params only),
//!   returned read-only views borrowing from params, borrowing closures as views.
//! - `STM-09` / `CHK-08`: active loans (`with`, `for`, closures), one-writer rule,
//!   and `i != j` borrow-distinct checks for simultaneous indexed accesses.
//! - `CNT-05`: ghost variable detection (locals read only by asserts) and purity.

#![forbid(unsafe_code)]

mod ghost;
mod liveness;
mod ownership;
mod views;

use proto_mir::{MirModule, Span};
use proto_syntax::{CodeFix, SyntaxError};

/// A memory-model or contract-safety error reported by the checker kernel.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckError {
    pub message: String,
    pub span: Span,
    pub label: Option<String>,
    pub secondary: Option<(Span, String)>,
    pub note: Option<String>,
    pub fix: Option<String>,
    pub code_fix: Option<CodeFix>,
}

impl CheckError {
    #[must_use]
    pub fn new(message: impl Into<String>, span: Span) -> Self {
        Self {
            message: message.into(),
            span,
            label: None,
            secondary: None,
            note: None,
            fix: None,
            code_fix: None,
        }
    }

    #[must_use]
    pub fn with_label(mut self, label: impl Into<String>) -> Self {
        self.label = Some(label.into());
        self
    }

    #[must_use]
    pub fn with_secondary(mut self, span: Span, label: impl Into<String>) -> Self {
        self.secondary = Some((span, label.into()));
        self
    }

    #[must_use]
    pub fn with_note(mut self, note: impl Into<String>) -> Self {
        self.note = Some(note.into());
        self
    }

    #[must_use]
    pub fn with_fix(mut self, fix: impl Into<String>) -> Self {
        self.fix = Some(fix.into());
        self
    }

    #[must_use]
    pub fn with_code_fix(mut self, span: Span, replacement: impl Into<String>) -> Self {
        self.code_fix = Some(CodeFix {
            span,
            replacement: replacement.into(),
        });
        self
    }

    /// Converts to `proto_syntax::SyntaxError` for unified CNT-10 rendering.
    #[must_use]
    pub fn to_syntax_error(&self) -> SyntaxError {
        let mut diag = SyntaxError::new(self.message.clone(), self.span);
        if let Some(ref label) = self.label {
            diag = diag.with_label(label.clone());
        }
        if let Some((sec_span, ref sec_label)) = self.secondary {
            diag = diag.with_secondary(sec_span, sec_label.clone());
        }
        if let Some(ref note) = self.note {
            diag = diag.with_note(note.clone());
        }
        if let Some(ref fix) = self.fix {
            diag = diag.with_fix(fix.clone());
        }
        if let Some(ref cf) = self.code_fix {
            diag = diag.with_code_fix(cf.span, cf.replacement.clone());
        }
        diag
    }
}

/// Checks every function in `mir` for ownership, view, loan, aliasing, and ghost rules.
///
/// May insert `MirStmt::Check { kind: CheckKind::BorrowDistinct, .. }` (`CHK-08`) before
/// simultaneous indexed accesses with at least one writer, and marks ghost locals
/// (`MirLocal.is_ghost = true`, `CNT-05`) for `proto-lower`.
pub fn check_module(source: &str, mir: &mut MirModule) -> Vec<CheckError> {
    let mut errors = Vec::new();
    let fn_count = mir.functions.len();
    let arena_effects = views::infer_arena_effects(mir);

    for fn_idx in 0..fn_count {
        // 1. Second-class views, view structs, returned views, and borrowing closures.
        views::check_fn_views(source, mir, fn_idx, &arena_effects, &mut errors);

        // 2. Moves (use-after-move), active loans (one-writer), and CHK-08 `i != j`.
        ownership::check_fn_ownership(source, mir, fn_idx, &mut errors);

        // 3. Ghost variable detection & purity (`CNT-05`).
        ghost::check_fn_ghosts(source, mir, fn_idx, &mut errors);
    }

    errors.sort_by_key(|e| (e.span.start, e.span.end));
    errors
}

/// Renders one `CheckError` in full CNT-10 layout.
#[must_use]
pub fn render_error(file_name: &str, source: &str, err: &CheckError) -> String {
    proto_syntax::render_error(file_name, source, &err.to_syntax_error())
}

/// Renders all checker errors in source order in full CNT-10 layout.
#[must_use]
pub fn render_errors(file_name: &str, source: &str, errors: &[CheckError]) -> String {
    let syntax_errs: Vec<SyntaxError> = errors.iter().map(CheckError::to_syntax_error).collect();
    proto_syntax::render_errors(file_name, source, &syntax_errs)
}

/// Renders all checker errors in source order in `--short` diff form.
#[must_use]
pub fn render_errors_short(file_name: &str, source: &str, errors: &[CheckError]) -> String {
    let syntax_errs: Vec<SyntaxError> = errors.iter().map(CheckError::to_syntax_error).collect();
    proto_syntax::render_errors_short(file_name, source, &syntax_errs)
}

/// Returns `span` if non-empty, otherwise falls back to the trimmed span of `line_no`.
pub(crate) fn effective_span(source: &str, span: Span, line_no: u32) -> Span {
    if span.end > span.start && span.end <= source.len() {
        span
    } else {
        span_of_line(source, line_no)
    }
}

/// Computes the byte span of 1-based line `line_no` (trimmed of leading whitespace).
pub(crate) fn span_of_line(source: &str, line_no: u32) -> Span {
    if line_no == 0 {
        return Span::new(0, 0);
    }
    let mut cur_line = 1u32;
    let mut start = 0usize;
    for (idx, b) in source.bytes().enumerate() {
        if cur_line == line_no {
            let line_end = source[start..]
                .find('\n')
                .map_or(source.len(), |off| start + off);
            let slice = &source[start..line_end];
            let trimmed_start = start + slice.len().saturating_sub(slice.trim_start().len());
            let trimmed_end = trimmed_start + slice.trim().len();
            return Span::new(trimmed_start, trimmed_end.max(trimmed_start));
        }
        if b == b'\n' {
            cur_line += 1;
            start = idx + 1;
        }
    }
    if cur_line == line_no && start <= source.len() {
        let slice = &source[start..];
        let trimmed_start = start + slice.len().saturating_sub(slice.trim_start().len());
        let trimmed_end = trimmed_start + slice.trim().len();
        return Span::new(trimmed_start, trimmed_end.max(trimmed_start));
    }
    Span::new(0, 0)
}

/// Computes 1-based line number of `byte_offset` in `source`.
pub(crate) fn line_of_offset(source: &str, byte_offset: usize) -> u32 {
    let clamped = byte_offset.min(source.len());
    let mut line = 1u32;
    for &b in &source.as_bytes()[..clamped] {
        if b == b'\n' {
            line += 1;
        }
    }
    line
}

/// Pushes `err` only if `(line, key)` has not already been reported.
pub(crate) fn push_unique(
    errors: &mut Vec<CheckError>,
    reported: &mut std::collections::HashSet<(u32, String)>,
    line: u32,
    key: String,
    err: CheckError,
) {
    if reported.insert((line, key)) {
        errors.push(err);
    }
}

#[cfg(test)]
mod tests;
