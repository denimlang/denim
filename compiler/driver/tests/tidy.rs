//! Workspace hygiene checks: formatting (`cargo fmt --check`), trusted core report, and spec decision tags.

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

fn is_non_test_rust_file(path: &Path) -> bool {
    if path.extension().and_then(|s| s.to_str()) != Some("rs") {
        return false;
    }
    let name = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
    if name == "tests.rs" || name.starts_with("tests_") {
        return false;
    }
    !path.components().any(|c| c.as_os_str() == "tests")
}

fn count_non_test_rust_lines(path: &Path) -> usize {
    if path.is_file() {
        return fs::read_to_string(path)
            .expect("read source file")
            .lines()
            .count();
    }
    let mut files = Vec::new();
    collect_source_files(path, &mut files);
    files
        .into_iter()
        .filter(|p| is_non_test_rust_file(p))
        .map(|p| {
            fs::read_to_string(&p)
                .expect("read source file")
                .lines()
                .count()
        })
        .sum()
}

fn count_rust_fn_lines(path: &Path, fn_name: &str) -> usize {
    let content = fs::read_to_string(path).expect("read source file");
    let needle = format!("fn {fn_name}(");
    let mut lines = content.lines();
    let Some(first_line) = lines.find(|line| line.contains(&needle)) else {
        return 0;
    };
    let indent = first_line.len() - first_line.trim_start().len();
    let mut count = 1;
    for line in lines {
        count += 1;
        let cur_indent = line.len() - line.trim_start().len();
        if cur_indent == indent && line.trim() == "}" {
            return count;
        }
    }
    0
}

#[test]
fn tidy_trusted_core_report() {
    let root = workspace_root();
    let check_lines = count_non_test_rust_lines(&root.join("compiler/check/src"));
    let certify_lines = count_non_test_rust_lines(&root.join("compiler/certify/src"));
    let lower_del_path = root.join("compiler/lower/src/delete_checks.rs");
    let lower_del_lines = count_non_test_rust_lines(&lower_del_path);
    let forall_path = root.join("compiler/mir/src/lower/contracts/forall.rs");
    let elems_path = root.join("compiler/mir/src/lower/contracts/elems.rs");
    let lower_lib_path = root.join("compiler/lower/src/lib.rs");
    let const_eval_path = root.join("compiler/sema/src/checker/const_eval.rs");
    let forall_lines = count_non_test_rust_lines(&forall_path);
    let elems_lines = count_non_test_rust_lines(&elems_path);
    let lower_lib_lines = count_non_test_rust_lines(&lower_lib_path);
    let const_array_rule_lines =
        count_rust_fn_lines(&const_eval_path, "infer_const_int_array_elem_rule");
    let assume_total = forall_lines + elems_lines + lower_lib_lines + const_array_rule_lines;
    let prove_lines = count_non_test_rust_lines(&root.join("compiler/prove/src"));
    let core_total = check_lines + certify_lines + lower_del_lines;

    eprintln!(
        "tidy: trusted core = {core_total} lines (check: {check_lines}, certify: {certify_lines}, lower/delete_checks.rs: {lower_del_lines}); assumption sources = {assume_total} lines (mir/lower/contracts/forall.rs: {forall_lines}, mir/lower/contracts/elems.rs: {elems_lines}, lower/src/lib.rs: {lower_lib_lines}, sema/checker/const_eval.rs::infer_const_int_array_elem_rule: {const_array_rule_lines}); prove (untrusted): {prove_lines} lines"
    );

    assert!(check_lines > 0, "expected non-empty compiler/check/src");
    assert!(certify_lines > 0, "expected non-empty compiler/certify/src");
    assert!(
        lower_del_lines > 0,
        "expected non-empty compiler/lower/src/delete_checks.rs"
    );
    assert!(
        forall_lines > 0,
        "expected non-empty compiler/mir/src/lower/contracts/forall.rs"
    );
    assert!(
        elems_lines > 0,
        "expected non-empty compiler/mir/src/lower/contracts/elems.rs"
    );
    assert!(
        lower_lib_lines > 0,
        "expected non-empty compiler/lower/src/lib.rs"
    );
    assert!(
        const_array_rule_lines > 0,
        "expected non-empty infer_const_int_array_elem_rule in compiler/sema/src/checker/const_eval.rs"
    );
    assert!(prove_lines > 0, "expected non-empty compiler/prove/src");

    for crate_name in ["check", "certify", "lower", "mir", "sema"] {
        let manifest = fs::read_to_string(root.join(format!("compiler/{crate_name}/Cargo.toml")))
            .expect("read trusted-core Cargo.toml");
        let deps_section = manifest
            .split("[dependencies]")
            .nth(1)
            .and_then(|rest| rest.split("\n[").next())
            .unwrap_or("");
        assert!(
            !deps_section.contains("proto-prove"),
            "trusted-core / assumption-source crate `compiler/{crate_name}` must not depend on `proto-prove` in [dependencies]"
        );
    }

    let del_src = fs::read_to_string(&lower_del_path).expect("read delete_checks.rs");
    assert!(
        del_src.contains("certified: true") && !del_src.contains("proved: true"),
        "compiler/lower/src/delete_checks.rs must delete only `certified: true` checks"
    );
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct SpecTagUse {
    location: String,
    is_run_test: bool,
    tags: Vec<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SpecStatus {
    Built,
    Building,
    Decided,
    Open,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct SpecDecision {
    status: SpecStatus,
    spec_file: String,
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

fn heading_status(title_and_status: &str) -> SpecStatus {
    let candidates = [
        (title_and_status.find("(`built`"), SpecStatus::Built),
        (title_and_status.find("(`building`"), SpecStatus::Building),
        (title_and_status.find("(`decided`"), SpecStatus::Decided),
        (title_and_status.find("(`open`"), SpecStatus::Open),
    ];
    candidates
        .into_iter()
        .filter_map(|(pos, status)| pos.map(|idx| (idx, status)))
        .min_by_key(|(idx, _)| *idx)
        .map_or(SpecStatus::Open, |(_, status)| status)
}

fn heading_is_built(title_and_status: &str) -> bool {
    matches!(
        heading_status(title_and_status),
        SpecStatus::Built | SpecStatus::Building
    )
}

/// Parses `## <ID>: ... (<status>)` headings into `ID -> SpecDecision`.
fn parse_spec_decisions(spec_file: &str, content: &str, out: &mut BTreeMap<String, SpecDecision>) {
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
        let status = heading_status(title_and_status);
        debug_assert_eq!(
            heading_is_built(title_and_status),
            matches!(status, SpecStatus::Built | SpecStatus::Building)
        );
        out.insert(
            id.to_string(),
            SpecDecision {
                status,
                spec_file: spec_file.to_string(),
            },
        );
    }
}

fn load_spec_decisions(spec_dir: &Path) -> BTreeMap<String, SpecDecision> {
    let mut entries: Vec<PathBuf> = fs::read_dir(spec_dir)
        .unwrap_or_else(|e| panic!("failed to read spec dir `{}`: {e}", spec_dir.display()))
        .filter_map(|e| e.ok().map(|d| d.path()))
        .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("md"))
        .collect();
    entries.sort();

    let mut decisions = BTreeMap::new();
    for path in entries {
        let content = fs::read_to_string(&path).expect("read spec markdown");
        let file_name = path
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("unknown.md");
        parse_spec_decisions(&format!("spec/{file_name}"), &content, &mut decisions);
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

fn is_run_test_path(rel_path: &str) -> bool {
    rel_path.starts_with("tests/run/") || rel_path.starts_with("compiler/driver/tests/")
}

fn extract_pk_spec_tags(rel_path: &str, content: &str, out: &mut Vec<SpecTagUse>) {
    let Some(first_line) = content.lines().next() else {
        return;
    };
    if let Some(tags) = parse_spec_tag_comment(first_line) {
        out.push(SpecTagUse {
            location: format!("{rel_path}:1"),
            is_run_test: is_run_test_path(rel_path),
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
    let is_run_test = is_run_test_path(rel_path);
    for (idx, line) in lines.iter().enumerate() {
        let Some(tags) = parse_spec_tag_comment(line) else {
            continue;
        };
        if followed_by_test_attr(&lines, idx + 1) {
            out.push(SpecTagUse {
                location: format!("{rel_path}:{}", idx + 1),
                is_run_test,
                tags,
            });
        }
    }
}

fn validate_spec_tags(
    decisions: &BTreeMap<String, SpecDecision>,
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
                Some(dec) => {
                    seen_ids.insert(tag.clone());
                    if dec.status != SpecStatus::Built {
                        *report.tagged_not_built.entry(tag.clone()).or_insert(0) += 1;
                    }
                    if use_site.is_run_test
                        && !matches!(dec.status, SpecStatus::Built | SpecStatus::Building)
                    {
                        report.errors.push(format!(
                            "{}: run test names unbuilt rule `{tag}` (mark `{tag}` `building` in {}, or untag the test)",
                            use_site.location, dec.spec_file
                        ));
                    }
                }
            }
        }
    }

    for (id, dec) in decisions {
        if dec.status == SpecStatus::Built && !seen_ids.contains(id) {
            report.untagged_built.push(id.clone());
            report.errors.push(format!(
                "{}: `built` rule `{id}` is named by no test (add `// spec: {id}` to a test or mark `{id}` `decided` in {})",
                dec.spec_file, dec.spec_file
            ));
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
        "## CNT-06: Struct invariants (`building` 2026-12-04, M5)\n",
        "## CNT-10: Diagnostics (`building` 2026-12-04, M5; Layer 1 report `built`)\n",
        "## TYP-21: Floats (`decided` 2026-12-04, M6)\n",
        "## CNT-11: Success-only promises (`open`)\n",
        "## Non-decision Heading\n",
    );
    let mut decisions = BTreeMap::new();
    parse_spec_decisions("spec/contracts.md", spec_md, &mut decisions);
    assert_eq!(
        decisions.get("LEX-01").map(|d| d.status),
        Some(SpecStatus::Built)
    );
    assert_eq!(
        decisions.get("CNT-05").map(|d| d.status),
        Some(SpecStatus::Built)
    );
    assert_eq!(
        decisions.get("CNT-06").map(|d| d.status),
        Some(SpecStatus::Building)
    );
    assert_eq!(
        decisions.get("CNT-10").map(|d| d.status),
        Some(SpecStatus::Building)
    );
    assert_eq!(
        decisions.get("TYP-21").map(|d| d.status),
        Some(SpecStatus::Decided)
    );
    assert_eq!(
        decisions.get("CNT-11").map(|d| d.status),
        Some(SpecStatus::Open)
    );
    assert_eq!(decisions.len(), 6);
    assert!(heading_is_built("(`built`)"));
    assert!(heading_is_built("(`building`, M5)"));
    assert!(!heading_is_built("(`decided`, M6)"));
    assert!(!heading_is_built("(`open`)"));

    let mut uses = Vec::new();
    // Run test naming `built` + `building` passes; `building` with no tests also passes.
    extract_pk_spec_tags(
        "tests/run/ok.pk",
        concat!("// spec: CNT-05, CNT-06\n", "fn main() {}\n"),
        &mut uses,
    );
    // Reject test may name `decided` / `open` unbuilt rules.
    extract_pk_spec_tags(
        "tests/reject/unbuilt_float.pk",
        "// spec: TYP-21\nfn main() {}\n",
        &mut uses,
    );
    // Run tests (tests/run/ and compiler/driver/tests/) naming `decided` or `open` fail.
    extract_pk_spec_tags(
        "tests/run/bad_open.pk",
        "// spec: CNT-11\nfn main() {}\n",
        &mut uses,
    );
    extract_rs_spec_tags(
        "compiler/driver/tests/e2e/bad_decided.rs",
        "// spec: TYP-21\n#[test]\nfn bad_e2e_tag() {}\n",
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
            "tests/run/bad_open.pk:1: run test names unbuilt rule `CNT-11` (mark `CNT-11` `building` in spec/contracts.md, or untag the test)".to_string(),
            "compiler/driver/tests/e2e/bad_decided.rs:1: run test names unbuilt rule `TYP-21` (mark `TYP-21` `building` in spec/contracts.md, or untag the test)".to_string(),
            "tests/run/empty.pk:1: empty `// spec:` tag list".to_string(),
            "compiler/foo/src/tests.rs:1: unknown spec ID `BOGUS-99`".to_string(),
            "spec/contracts.md: `built` rule `LEX-01` is named by no test (add `// spec: LEX-01` to a test or mark `LEX-01` `decided` in spec/contracts.md)".to_string(),
        ]
    );
    assert_eq!(report.untagged_built, vec!["LEX-01".to_string()]);
    assert_eq!(report.tagged_not_built.get("CNT-06"), Some(&1));
    assert!(!report.tagged_not_built.contains_key("CNT-05"));
    assert!(!report.tagged_not_built.contains_key("CNT-10"));
}

#[test]
fn tidy_spec_tag_building_and_reject_paths_unit() {
    let mut decisions = BTreeMap::new();
    parse_spec_decisions(
        "spec/types.md",
        "## TYP-19: Distinct (`building`)\n## TYP-21: Floats (`decided`)\n",
        &mut decisions,
    );
    parse_spec_decisions(
        "spec/contracts.md",
        "## CNT-05: Ghost (`built`)\n## CNT-11: Promises (`open`)\n",
        &mut decisions,
    );

    let mut uses = Vec::new();
    // E2E run test naming `building` passes cleanly, and reject test satisfies `built` (b).
    extract_rs_spec_tags(
        "compiler/driver/tests/e2e/ok.rs",
        "// spec: TYP-19\n#[test]\nfn e2e_building_ok() {}\n",
        &mut uses,
    );
    extract_pk_spec_tags(
        "tests/reject/reject_covers_built_and_open.pk",
        "// spec: CNT-05, CNT-11, TYP-21\nfn main() {}\n",
        &mut uses,
    );

    let report = validate_spec_tags(&decisions, &uses);
    assert!(
        report.errors.is_empty(),
        "expected e2e `building` + reject `built`/`open`/`decided` to pass, got:\n{:?}",
        report.errors
    );
    assert!(report.untagged_built.is_empty());
    assert_eq!(report.tagged_not_built.get("TYP-19"), Some(&1));
    assert_eq!(report.tagged_not_built.get("CNT-11"), Some(&1));
    assert_eq!(report.tagged_not_built.get("TYP-21"), Some(&1));
}
