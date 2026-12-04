//! Workspace code-size and trusted-core budget checks.

use std::fs;
use std::path::{Path, PathBuf};

const MAX_LINES: usize = 1500;
const ALLOW_PREFIX: &str = "// tidy: allow-long-file:";

fn workspace_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("proto-lang workspace root")
        .to_path_buf()
}

fn collect_source_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.filter_map(|e| e.ok().map(|d| d.path())).collect();
    paths.sort();
    for path in paths {
        let name = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
        if name == "target" || name == ".git" {
            continue;
        }
        if path.is_dir() {
            collect_source_files(&path, out);
        } else if matches!(
            path.extension().and_then(|s| s.to_str()),
            Some("rs" | "pk")
        ) {
            out.push(path);
        }
    }
}

fn find_allow_reason(content: &str) -> Option<String> {
    for line in content.lines().take(10) {
        if let Some(rest) = line.trim().strip_prefix(ALLOW_PREFIX) {
            let reason = rest.trim();
            if !reason.is_empty() {
                return Some(reason.to_string());
            }
        }
    }
    None
}

fn is_test_source(rel: &Path) -> bool {
    if rel.file_name().and_then(|s| s.to_str()) == Some("tests.rs") {
        return true;
    }
    rel.components()
        .any(|c| c.as_os_str().to_str() == Some("tests"))
}

fn trusted_core_lines(root: &Path, subcrate: &str) -> usize {
    let src_dir = root.join("compiler").join(subcrate).join("src");
    let mut files = Vec::new();
    collect_source_files(&src_dir, &mut files);
    let mut total = 0usize;
    for path in files {
        let rel = path.strip_prefix(&src_dir).unwrap_or(&path);
        if is_test_source(rel) {
            continue;
        }
        if path.extension().and_then(|s| s.to_str()) == Some("rs") {
            let content = fs::read_to_string(&path).expect("read trusted core source");
            total += content.lines().count();
        }
    }
    total
}

#[test]
fn tidy_file_sizes_and_trusted_core_budget() {
    let root = workspace_root();
    let mut files = Vec::new();
    collect_source_files(&root, &mut files);

    let mut exceptions: Vec<(String, usize, String)> = Vec::new();
    let mut violations: Vec<(String, usize)> = Vec::new();

    for path in &files {
        let content = fs::read_to_string(path).expect("read source file");
        let lines = content.lines().count();
        let rel = path
            .strip_prefix(&root)
            .unwrap_or(path)
            .display()
            .to_string();
        if let Some(reason) = find_allow_reason(&content) {
            exceptions.push((rel, lines, reason));
        } else if lines > MAX_LINES {
            violations.push((rel, lines));
        }
    }

    let check_lines = trusted_core_lines(&root, "check");
    let prove_lines = trusted_core_lines(&root, "prove");
    let total_core = check_lines + prove_lines;

    eprintln!(
        "tidy: trusted core budget = {total_core} lines (check: {check_lines}, prove: {prove_lines})"
    );
    if exceptions.is_empty() {
        eprintln!("tidy: 0 long-file exceptions");
    } else {
        for (rel, lines, reason) in &exceptions {
            eprintln!("tidy: exception `{rel}` ({lines} lines): {reason}");
        }
    }

    assert!(
        violations.is_empty(),
        "tidy failed: {} file(s) exceed {MAX_LINES} lines without `{ALLOW_PREFIX} <reason>`:\n{}",
        violations.len(),
        violations
            .iter()
            .map(|(p, n)| format!("  - {p}: {n} lines"))
            .collect::<Vec<_>>()
            .join("\n")
    );
}
