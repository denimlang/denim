//! The list in `denim report` of std's recursive functions that nothing shows to end.

use std::fmt::Write as _;

use denim_mir::{MirFn, MirModule};
use denim_syntax::SourceMap;

/// `fs.remove_all`, or `mem.Type.method`.
fn written_name(f: &MirFn) -> String {
    let package = f.pkg.as_deref().unwrap_or_default();
    let package = package.strip_prefix("std_").unwrap_or(package);
    format!("{package}.{}", f.name)
}

/// Nothing when the program reaches none.
pub(super) fn unproved_recursion_section(mir: &MirModule, source_map: &SourceMap) -> String {
    let mut rows: Vec<(String, String)> = denim_mir::unproved_std_recursion(mir)
        .into_iter()
        .map(|id| {
            let f = &mir.functions[id.0];
            let file = &source_map.file_for_offset(f.span.start).name;
            let (line, _) = crate::source_map_line_col(source_map, f.span.start);
            (written_name(f), format!("{file}:{line}"))
        })
        .collect();
    // One row for all the instances of a generic function.
    rows.sort();
    rows.dedup();
    if rows.is_empty() {
        return String::new();
    }
    let width = rows.iter().map(|(name, _)| name.len()).max().unwrap_or(0);
    let mut out = "\n  recursion in std not proved to end\n".to_string();
    for (name, place) in rows {
        let _ = writeln!(out, "    {name:<width$}  {place}");
    }
    out
}
