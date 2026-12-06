//! Workspace hygiene checks: formatting (`cargo fmt --check`) and spec decision tags.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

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
        } else if matches!(path.extension().and_then(|s| s.to_str()), Some("rs" | "pk")) {
            out.push(path);
        }
    }
}

#[test]
fn tidy_cargo_fmt_check() {
    let root = workspace_root();
    let out = Command::new("cargo")
        .current_dir(&root)
        .args(["fmt", "--all", "--", "--check"])
        .output()
        .expect("run `cargo fmt --all -- --check`");
    assert!(
        out.status.success(),
        "tidy failed: `cargo fmt --all -- --check` reported unformatted files:\n{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct SpecTagUse {
    location: String,
    tags: Vec<String>,
}

#[derive(Debug, Default, PartialEq, Eq)]
struct SpecTagReport {
    errors: Vec<String>,
    untagged_built: Vec<String>,
    tagged_not_built: BTreeMap<String, usize>,
}

fn is_valid_spec_id(s: &str) -> bool {
    let Some((prefix, digits)) = s.split_once('-') else {
        return false;
    };
    (2..=4).contains(&prefix.len())
        && prefix.bytes().all(|b| b.is_ascii_uppercase())
        && digits.len() == 2
        && digits.bytes().all(|b| b.is_ascii_digit())
}

fn heading_is_built(title_and_status: &str) -> bool {
    let candidates = [
        (title_and_status.find("(`built`"), true),
        (title_and_status.find("(`decided`"), false),
        (title_and_status.find("(`open`"), false),
    ];
    candidates
        .into_iter()
        .filter_map(|(pos, built)| pos.map(|idx| (idx, built)))
        .min_by_key(|(idx, _)| *idx)
        .is_some_and(|(_, built)| built)
}

/// Parses `## <ID>: ... (<status>)` headings into `ID -> is_built`.
fn parse_spec_decisions(content: &str, out: &mut BTreeMap<String, bool>) {
    for line in content.lines() {
        let Some(rest) = line.strip_prefix("## ") else {
            continue;
        };
        let Some((id, title_and_status)) = rest.split_once(':') else {
            continue;
        };
        let id = id.trim();
        if !is_valid_spec_id(id) {
            continue;
        }
        out.insert(id.to_string(), heading_is_built(title_and_status));
    }
}

fn load_spec_decisions(spec_dir: &Path) -> BTreeMap<String, bool> {
    let mut entries: Vec<PathBuf> = fs::read_dir(spec_dir)
        .unwrap_or_else(|e| panic!("failed to read spec dir `{}`: {e}", spec_dir.display()))
        .filter_map(|e| e.ok().map(|d| d.path()))
        .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("md"))
        .collect();
    entries.sort();

    let mut decisions = BTreeMap::new();
    for path in entries {
        let content = fs::read_to_string(&path).expect("read spec markdown");
        parse_spec_decisions(&content, &mut decisions);
    }
    decisions
}

fn parse_spec_tag_comment(line: &str) -> Option<Vec<String>> {
    let rest = line.trim_start().strip_prefix("// spec:")?;
    let tags = rest
        .split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(ToString::to_string)
        .collect();
    Some(tags)
}

fn extract_pk_spec_tags(rel_path: &str, content: &str, out: &mut Vec<SpecTagUse>) {
    let Some(first_line) = content.lines().next() else {
        return;
    };
    if let Some(tags) = parse_spec_tag_comment(first_line) {
        out.push(SpecTagUse {
            location: format!("{rel_path}:1"),
            tags,
        });
    }
}

fn followed_by_test_attr(lines: &[&str], start_idx: usize) -> bool {
    for line in &lines[start_idx..] {
        let trimmed = line.trim();
        if trimmed == "#[test]" {
            return true;
        }
        if trimmed.starts_with("#[") || trimmed.starts_with("//") {
            continue;
        }
        return false;
    }
    false
}

fn extract_rs_spec_tags(rel_path: &str, content: &str, out: &mut Vec<SpecTagUse>) {
    let lines: Vec<&str> = content.lines().collect();
    for (idx, line) in lines.iter().enumerate() {
        let Some(tags) = parse_spec_tag_comment(line) else {
            continue;
        };
        if followed_by_test_attr(&lines, idx + 1) {
            out.push(SpecTagUse {
                location: format!("{rel_path}:{}", idx + 1),
                tags,
            });
        }
    }
}

fn validate_spec_tags(
    decisions: &BTreeMap<String, bool>,
    tag_uses: &[SpecTagUse],
) -> SpecTagReport {
    let mut report = SpecTagReport::default();
    let mut seen_ids: BTreeSet<String> = BTreeSet::new();

    for use_site in tag_uses {
        if use_site.tags.is_empty() {
            report
                .errors
                .push(format!("{}: empty `// spec:` tag list", use_site.location));
            continue;
        }
        for tag in &use_site.tags {
            match decisions.get(tag) {
                None => report
                    .errors
                    .push(format!("{}: unknown spec ID `{tag}`", use_site.location)),
                Some(&is_built) => {
                    seen_ids.insert(tag.clone());
                    if !is_built {
                        *report.tagged_not_built.entry(tag.clone()).or_insert(0) += 1;
                    }
                }
            }
        }
    }

    for (id, &is_built) in decisions {
        if is_built && !seen_ids.contains(id) {
            report.untagged_built.push(id.clone());
        }
    }

    report
}

fn collect_all_spec_tag_uses(root: &Path) -> Vec<SpecTagUse> {
    let mut uses = Vec::new();
    for subdir in ["tests/run", "tests/reject"] {
        let mut pk_files = Vec::new();
        collect_source_files(&root.join(subdir), &mut pk_files);
        for path in pk_files {
            if path.extension().and_then(|s| s.to_str()) != Some("pk") {
                continue;
            }
            let rel = path
                .strip_prefix(root)
                .unwrap_or(&path)
                .display()
                .to_string();
            let content = fs::read_to_string(&path).expect("read corpus pk file");
            extract_pk_spec_tags(&rel, &content, &mut uses);
        }
    }

    let mut rs_files = Vec::new();
    collect_source_files(&root.join("compiler"), &mut rs_files);
    for path in rs_files {
        if path.extension().and_then(|s| s.to_str()) != Some("rs") {
            continue;
        }
        let rel = path
            .strip_prefix(root)
            .unwrap_or(&path)
            .display()
            .to_string();
        let content = fs::read_to_string(&path).expect("read compiler rs file");
        extract_rs_spec_tags(&rel, &content, &mut uses);
    }

    uses
}

#[test]
fn tidy_spec_decision_tags() {
    let root = workspace_root();
    let spec_dir = root
        .parent()
        .expect("workspace parent directory")
        .join("notes/spec");
    let decisions = load_spec_decisions(&spec_dir);
    assert!(
        !decisions.is_empty(),
        "expected spec decisions in `{}`",
        spec_dir.display()
    );

    let tag_uses = collect_all_spec_tag_uses(&root);
    let report = validate_spec_tags(&decisions, &tag_uses);

    eprintln!(
        "tidy: spec tags checked ({} tagged tests, {} spec decisions)",
        tag_uses.len(),
        decisions.len()
    );
    if !report.untagged_built.is_empty() {
        eprintln!(
            "tidy: {} `built` decision(s) not named by any test: {}",
            report.untagged_built.len(),
            report.untagged_built.join(", ")
        );
    }
    if !report.tagged_not_built.is_empty() {
        eprintln!(
            "tidy: {} non-`built` decision(s) named by tests (spec status may need updating):",
            report.tagged_not_built.len()
        );
        for (id, count) in &report.tagged_not_built {
            eprintln!("  - {id} ({count} test(s))");
        }
    }

    assert!(
        report.errors.is_empty(),
        "tidy spec tag check failed ({} error(s)):\n{}",
        report.errors.len(),
        report
            .errors
            .iter()
            .map(|e| format!("  - {e}"))
            .collect::<Vec<_>>()
            .join("\n")
    );
}

#[test]
fn tidy_spec_tag_validation_unit() {
    let spec_md = concat!(
        "## LEX-01: Source encoding (`built`)\n",
        "## CNT-05: Ghost values (`built` 2026-12-04, M3; extra M4)\n",
        "## CNT-06: Struct invariants (`decided` 2026-12-04, M5)\n",
        "## CNT-10: Diagnostics (`decided` 2026-12-04, M5; Layer 1 report `built`)\n",
        "## CNT-11: Success-only promises (`open`)\n",
        "## Non-decision Heading\n",
    );
    let mut decisions = BTreeMap::new();
    parse_spec_decisions(spec_md, &mut decisions);
    assert_eq!(decisions.get("LEX-01"), Some(&true));
    assert_eq!(decisions.get("CNT-05"), Some(&true));
    assert_eq!(decisions.get("CNT-06"), Some(&false));
    assert_eq!(decisions.get("CNT-10"), Some(&false));
    assert_eq!(decisions.get("CNT-11"), Some(&false));
    assert_eq!(decisions.len(), 5);

    let mut uses = Vec::new();
    extract_pk_spec_tags(
        "tests/run/ok.pk",
        concat!("// spec: CNT-05, CNT-06\n", "fn main() {}\n"),
        &mut uses,
    );
    extract_pk_spec_tags(
        "tests/run/empty.pk",
        "// spec:   \nfn main() {}\n",
        &mut uses,
    );
    extract_rs_spec_tags(
        "compiler/foo/src/tests.rs",
        concat!(
            "// spec: BOGUS-99\n",
            "#[cfg(unix)]\n",
            "#[test]\n",
            "fn bad_tag_test() {}\n",
            "// spec: IGNORED-01\n",
            "fn not_a_test() {}\n",
        ),
        &mut uses,
    );

    let report = validate_spec_tags(&decisions, &uses);
    assert_eq!(
        report.errors,
        vec![
            "tests/run/empty.pk:1: empty `// spec:` tag list".to_string(),
            "compiler/foo/src/tests.rs:1: unknown spec ID `BOGUS-99`".to_string(),
        ]
    );
    assert_eq!(report.untagged_built, vec!["LEX-01".to_string()]);
    assert_eq!(report.tagged_not_built.get("CNT-06"), Some(&1));
    assert!(!report.tagged_not_built.contains_key("CNT-05"));
}
