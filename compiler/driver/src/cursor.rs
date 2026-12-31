//! Finding what `definition`, `hover` and `complete` are asked about: the byte under the
//! cursor, the checked module, and the innermost expression there.

use denim_sema::hir::{HirExpr, HirExprKind, HirModule};
use denim_sema::hir_walk::{walk_block_exprs, walk_expr};
use denim_sema::{StdValueIntrinsic, Type};
use denim_syntax::Span;

use crate::target::LoadedTarget;

/// Where line `line_1` (1-based) starts in `source`, and its text without the line ending.
pub(crate) fn line_at(source: &str, line_1: usize) -> Option<(usize, &str)> {
    let index = line_1.checked_sub(1)?;
    let mut offset = 0;
    for (i, part) in source.split('\n').enumerate() {
        if i == index {
            return Some((offset, part.strip_suffix('\r').unwrap_or(part)));
        }
        offset += part.len() + 1;
    }
    None
}

/// The byte at `(line_1, col_1)`, if the line has one there.
pub(crate) fn exact_cursor_offset(source: &str, line_1: usize, col_1: usize) -> Option<usize> {
    let (start, line) = line_at(source, line_1)?;
    let col_0 = col_1.checked_sub(1)?;
    (col_0 < line.len()).then_some(start + col_0)
}

/// Where the cursor stands, which while typing may be just past the end of its line.
pub(crate) fn clamped_cursor_offset(source: &str, line_1: usize, col_1: usize) -> usize {
    match line_at(source, line_1.max(1)) {
        Some((start, line)) => start + col_1.saturating_sub(1).min(line.len()),
        None => source.len(),
    }
}

/// Where the file under check starts in the combined source.
pub(crate) fn find_entry_start(target: &LoadedTarget) -> usize {
    if let Some(label) = &target.target_file_label {
        for entry in target.source_map.entries() {
            if &entry.name == label {
                return entry.start;
            }
        }
    }
    0
}

/// Checks the loaded packages the way the editor queries need them.
pub(crate) fn check_target(target: &LoadedTarget) -> denim_sema::CheckResult {
    let oom_error = target
        .manifest
        .as_ref()
        .is_some_and(|m| m.checks.oom == denim_pkg::OomMode::Error);
    denim_sema::check_workspace_with_options(
        target.source_map.combined(),
        &target.packages,
        denim_sema::WorkspaceOptions {
            oom_error,
            is_test_build: false,
            std_offsets: target.std_offsets.clone(),
            std_sources: Vec::new(),
        },
    )
}

pub(crate) struct ExprAt {
    pub(crate) span: Span,
    pub(crate) ty: Type,
    /// Set when the expression reads a value built into a std package.
    pub(crate) intrinsic: Option<&'static StdValueIntrinsic>,
}

/// The smallest typed expression holding the byte at `offset`.
pub(crate) fn innermost_expr_at(hir: &HirModule, offset: usize) -> Option<ExprAt> {
    let holds = |span: Span| span.start <= offset && offset < span.end;
    let mut best: Option<ExprAt> = None;
    let mut consider = |expr: &HirExpr| {
        if expr.ty.is_error() || !holds(expr.span) {
            return;
        }
        let len = expr.span.end - expr.span.start;
        if best
            .as_ref()
            .is_some_and(|prev| len > prev.span.end - prev.span.start)
        {
            return;
        }
        let intrinsic = match &expr.kind {
            HirExprKind::StdIntrinsic { kind, .. } => StdValueIntrinsic::from_kind(*kind),
            _ => None,
        };
        best = Some(ExprAt {
            span: expr.span,
            ty: expr.ty.clone(),
            intrinsic,
        });
    };
    for f in &hir.functions {
        if holds(f.body.span) {
            walk_block_exprs(&f.body, &mut consider);
        }
    }
    for c in &hir.consts {
        if holds(c.value.span) {
            walk_expr(&c.value, &mut consider);
        }
    }
    for g in &hir.globals {
        if holds(g.value.span) {
            walk_expr(&g.value, &mut consider);
        }
    }
    best
}
