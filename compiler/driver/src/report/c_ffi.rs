//! What `denim report` says about C: every call of a C function, and everything the
//! compiler takes on trust from `extern fn` lines and hand-written C.

use std::fmt::Write as _;

use denim_mir::{MirExtern, MirModule, MirType};
use denim_sema::StdCLib;
use denim_syntax::{SourceMap, SyntaxError};

use crate::c_pkg::CSource;
use crate::target;

/// `line` with the number of C calls after it, when there are any.
pub(crate) fn with_c_calls(line: String, count: usize) -> String {
    match count {
        0 => line,
        1 => format!("{line}, 1 C call"),
        n => format!("{line}, {n} C calls"),
    }
}

pub(crate) fn c_call_diagnostics(mir: &MirModule) -> impl Iterator<Item = SyntaxError> + '_ {
    mir.c_bindings
        .calls
        .iter()
        .map(|c| SyntaxError::check(format!("C call `{}`", c.name), c.span))
}

/// The facts no proof or runtime check backs, as `(place, fact)`.
pub(crate) fn assumed_facts(
    mir: &MirModule,
    source_map: &SourceMap,
    c_sources: &[CSource],
) -> Vec<(String, String)> {
    let mut facts = Vec::new();
    // What std binds for itself was reviewed with the compiler.
    let own = |ext: &&MirExtern| StdCLib::from_name(&ext.pkg).is_none();
    for ext in mir.c_bindings.externs.iter().filter(own) {
        let file = &source_map.file_for_offset(ext.span.start).name;
        let place = format!("{file}:{}", mir.extern_line(ext));
        let name = format!("{}.{}", ext.shown, ext.c_name);
        if let Some(caps) = &ext.caps {
            let fact = if caps.is_empty() {
                format!("`{name}` uses no capability")
            } else {
                let list: Vec<String> = caps.iter().map(|c| format!("`{c}`")).collect();
                format!("`{name}` uses only {}", list.join(", "))
            };
            facts.push((place.clone(), fact));
        }
        let ret = &mir.functions[ext.fn_id.0].return_type;
        if matches!(ret, MirType::RawPtr(_) | MirType::RawMutPtr(_)) {
            facts.push((place, format!("`{name}` never returns NULL")));
        }
    }
    for source in c_sources {
        facts.push((
            target::normalize_display_path(&source.path),
            "hand-written C, compiled but not checked".to_string(),
        ));
    }
    facts
}

/// The `assumed about C` list, or nothing for a program without C.
pub(crate) fn assumed_section(
    mir: &MirModule,
    source_map: &SourceMap,
    c_sources: &[CSource],
) -> String {
    let facts = assumed_facts(mir, source_map, c_sources);
    if facts.is_empty() {
        return String::new();
    }
    let mut out = "\n  assumed about C\n".to_string();
    write_columns(&mut out, &facts);
    out
}

/// The `C calls` list of the short report.
pub(crate) fn short_calls_section(
    mir: &MirModule,
    source_map: &SourceMap,
    multi_file: bool,
) -> String {
    if mir.c_bindings.calls.is_empty() {
        return String::new();
    }
    let calls: Vec<(String, String)> = mir
        .c_bindings
        .calls
        .iter()
        .map(|call| {
            let (line, col) = crate::source_map_line_col(source_map, call.span.start);
            let place = if multi_file {
                let file = &source_map.file_for_offset(call.span.start).name;
                format!("{file}:{line}:{col}")
            } else {
                format!("{line}:{col}")
            };
            (place, call.name.clone())
        })
        .collect();
    let mut out = "\n  C calls\n".to_string();
    write_columns(&mut out, &calls);
    out
}

fn write_columns(out: &mut String, rows: &[(String, String)]) {
    let width = rows.iter().map(|(l, _)| l.len()).max().unwrap_or(0);
    for (left, right) in rows {
        let _ = writeln!(out, "    {left:<width$}  {right}");
    }
}
