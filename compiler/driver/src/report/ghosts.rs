//! Formats user ghost declarations kept alive by an unproved runtime check (`CNT-05`).

use proto_mir::{MirFn, MirLocalId, MirModule, MirStmt, PlaceBase};
use proto_prove::CheckReportEntry;

/// Returns the trimmed source declaration lines of any allocating/owning user ghost locals
/// (`CNT-05`) kept alive by `entry` when it remains unproved at runtime.
pub(crate) fn kept_ghost_lines(
    source: &str,
    mir: &MirModule,
    entry: &CheckReportEntry,
) -> Vec<String> {
    let func = &mir.functions[entry.fn_id.0];
    let kept = proto_lower::kept_ghost_locals_for_check(func, &entry.fact);
    let mut lines = Vec::new();
    for id in kept {
        if !ghost_has_runtime_cost(mir, func, id) {
            continue;
        }
        let span = func.locals[id.0].decl_span;
        let line = strip_trailing_comment(super::source_line_at(source, span.start)).trim();
        if !line.is_empty() && !lines.iter().any(|prev| prev == line) {
            lines.push(line.to_string());
        }
    }
    lines
}

fn ghost_has_runtime_cost(mir: &MirModule, func: &MirFn, id: MirLocalId) -> bool {
    if mir.needs_drop(&func.locals[id.0].ty) {
        return true;
    }
    let decl_line = func.locals[id.0].decl_line;
    func.blocks.iter().any(|bb| {
        bb.stmts.iter().any(|stmt| match stmt {
            MirStmt::Assign { place, rvalue, .. }
                if place.projections.is_empty()
                    && matches!(place.base, PlaceBase::Local(dst) if dst == id) =>
            {
                rvalue.allocates_in_context()
            }
            MirStmt::Assign {
                place,
                rvalue,
                line,
                ..
            } if decl_line > 0
                && *line == decl_line
                && place.projections.is_empty()
                && matches!(place.base, PlaceBase::Local(dst) if func.locals[dst.0].is_temp) =>
            {
                rvalue.allocates_in_context()
            }
            _ => false,
        })
    })
}

/// Formats `kept_ghost_lines` into `"keeps <line1>; keeps <line2>"` (`CNT-05`).
pub(crate) fn format_kept_ghosts(lines: &[String]) -> Option<String> {
    if lines.is_empty() {
        return None;
    }
    Some(
        lines
            .iter()
            .map(|l| format!("keeps {l}"))
            .collect::<Vec<_>>()
            .join("; "),
    )
}

fn strip_trailing_comment(line: &str) -> &str {
    let bytes = line.as_bytes();
    let mut in_str = false;
    let mut in_char = false;
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            if b == b'\\' {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_str = false;
            }
        } else if in_char {
            if b == b'\\' {
                i += 2;
                continue;
            }
            if b == b'\'' {
                in_char = false;
            }
        } else if b == b'"' {
            in_str = true;
        } else if b == b'\'' {
            in_char = true;
        } else if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            return &line[..i];
        }
        i += 1;
    }
    line
}
