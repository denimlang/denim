//! Output formatting for the four `codemap` modes.

use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use crate::extract::{FileMap, ItemEntry, parse_file};
use crate::workspace::{CrateInfo, crate_root_file, rel_display};

/// Format mode 1 (`codemap`): whole workspace overview grouped by crate.
pub fn format_overview(crates: &[CrateInfo]) -> Result<String, String> {
    let mut out = String::new();
    for (idx, krate) in crates.iter().enumerate() {
        if idx > 0 {
            out.push('\n');
        }
        format_crate_overview(krate, &mut out)?;
    }
    Ok(out)
}

fn format_crate_overview(krate: &CrateInfo, out: &mut String) -> Result<(), String> {
    let root_file = crate_root_file(krate);
    let header_doc = match root_file {
        Some(path) => read_module_doc(path)?,
        None => None,
    };
    match header_doc {
        Some(doc) => writeln!(out, "{}: {doc}", krate.name).unwrap(),
        None => writeln!(out, "{}:", krate.name).unwrap(),
    }

    let mut rows: Vec<(String, Option<String>)> = Vec::new();
    for file in &krate.files {
        if root_file == Some(file) {
            continue;
        }
        let rel = rel_display(file, &krate.dir);
        let doc = read_module_doc(file)?;
        rows.push((rel, doc));
    }

    let col_width = rows
        .iter()
        .map(|(rel, _)| rel.len())
        .max()
        .unwrap_or(0)
        .max(22);

    for (rel, doc) in rows {
        match doc {
            Some(doc) => writeln!(out, "  {rel:<col_width$}  {doc}").unwrap(),
            None => writeln!(out, "  {rel}").unwrap(),
        }
    }
    Ok(())
}

/// Format mode 2 (`codemap <file | dir | crate>`): items without bodies.
pub fn format_items(files: &[PathBuf], root: &Path) -> Result<String, String> {
    let mut out = String::new();
    for (idx, path) in files.iter().enumerate() {
        if idx > 0 {
            out.push('\n');
        }
        let parsed = parse_path(path)?;
        let header = rel_display(path, root);
        writeln!(out, "{header}").unwrap();
        format_file_items(&parsed.items, &mut out);
    }
    Ok(out)
}

fn format_file_items(items: &[ItemEntry], out: &mut String) {
    let line_width = items
        .iter()
        .map(|i| format!("L{}-{}", i.line, i.end_line).len())
        .max()
        .unwrap_or(0)
        .max(6);
    let sig_col = 42;

    for item in items {
        let line_tag = format!("L{}-{}", item.line, item.end_line);
        let indent = "  ".repeat(item.depth);
        let left = format!("  {line_tag:<line_width$}  {indent}{}", item.signature);
        match &item.doc {
            Some(doc) => {
                let target_col = 2 + line_width + 2 + sig_col;
                if left.len() + 2 <= target_col {
                    let pad = target_col - left.len();
                    writeln!(out, "{left}{}{doc}", " ".repeat(pad)).unwrap();
                } else {
                    writeln!(out, "{left}  {doc}").unwrap();
                }
            }
            None => writeln!(out, "{left}").unwrap(),
        }
    }
}

/// Format mode 3 (`codemap --find <name>`): definition locations matching `name`.
pub fn format_find(name: &str, crates: &[CrateInfo], root: &Path) -> Result<String, String> {
    let mut out = String::new();
    for krate in crates {
        for path in &krate.files {
            let parsed = parse_path(path)?;
            let rel = rel_display(path, root);
            for item in &parsed.items {
                if item.name.as_deref() == Some(name) {
                    writeln!(
                        out,
                        "{rel}:{}-{}  {}",
                        item.line, item.end_line, item.signature
                    )
                    .unwrap();
                }
            }
        }
    }
    Ok(out)
}

/// Result of `--check`: total files scanned and any workspace-relative paths missing `//!`.
pub struct CheckResult {
    pub checked: usize,
    pub missing: Vec<String>,
}

/// Run mode 4 (`codemap --check`): verify every `.rs` file has a `//!` module doc line.
pub fn check_workspace(crates: &[CrateInfo], root: &Path) -> Result<CheckResult, String> {
    let mut checked = 0;
    let mut missing = Vec::new();
    for krate in crates {
        for path in &krate.files {
            checked += 1;
            let parsed = parse_path(path)?;
            if parsed.module_doc.is_none() {
                missing.push(rel_display(path, root));
            }
        }
    }
    Ok(CheckResult { checked, missing })
}

fn read_module_doc(path: &Path) -> Result<Option<String>, String> {
    Ok(parse_path(path)?.module_doc)
}

fn parse_path(path: &Path) -> Result<FileMap, String> {
    let source =
        fs::read_to_string(path).map_err(|e| format!("failed to read {}: {e}", path.display()))?;
    parse_file(&source).map_err(|e| format!("failed to parse {}: {e}", path.display()))
}
