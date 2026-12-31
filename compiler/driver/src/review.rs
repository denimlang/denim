//! `denim review`: everything a person has to read and agree to before trusting a program:
//! its `unsafe` code, what it takes on trust about C, and what its packages are granted.

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use denim_mir::{MirModule, MirUnsafeSite, MirUnsafeSiteKind};
use denim_pkg::{AllowCap, DepSpec};

use crate::target::{LoadedTarget, load_target_for_tests, normalize_display_path};
use crate::{help, lock, report, verbose};

pub(crate) fn cmd_review(args: &[String]) -> ExitCode {
    if crate::has_help_flag(args) {
        help::print_command_help("review");
        return ExitCode::SUCCESS;
    }
    let parsed = match crate::parse_optional_file_args("denim review", "review", args, None, None) {
        Ok(v) => v,
        Err(code) => return code,
    };
    let path = match crate::resolve_report_target(parsed.raw_path) {
        Ok(v) => v.path,
        Err(code) => return code,
    };
    // As for `denim test`, so that the `unsafe` in tests and test-only packages is listed.
    let target = match load_target_for_tests(&path, parsed.short_mode) {
        Ok(t) => t,
        Err(e) => {
            e.print("denim review");
            return ExitCode::from(1);
        }
    };
    let mut stages = verbose::StageLog::new(parsed.verbose, parsed.profile);
    let outcome = match crate::run_check_pipeline(
        &target,
        false,
        lock::LockMode::Skip,
        false,
        true,
        &mut stages,
    ) {
        Ok(o) => o,
        Err(err) => {
            eprint!("{}", err.render_text());
            return ExitCode::from(1);
        }
    };
    match outcome.proved {
        Some(proved) if outcome.errors.is_empty() => {
            stages.print_before_closing();
            print!("{}", review_text(&target, &proved.mir));
            ExitCode::SUCCESS
        }
        _ => {
            let (_, errors) = crate::render_stderr_outcome(
                &target,
                &outcome.hints,
                &outcome.errors,
                false,
                false,
            );
            eprint!("{}", errors.unwrap_or_default());
            ExitCode::from(1)
        }
    }
}

/// A list of the review: its heading and its rows of place and fact.
struct List {
    heading: &'static str,
    rows: Vec<(String, String)>,
}

fn review_text(target: &LoadedTarget, mir: &MirModule) -> String {
    let lists = [
        List {
            heading: "unsafe",
            rows: unsafe_rows(target, mir),
        },
        List {
            heading: "assumed about C",
            rows: report::assumed_facts(mir, &target.source_map, &target.c.sources),
        },
        List {
            heading: "authority granted in package.toml",
            rows: grant_rows(target),
        },
    ];
    let count =
        |n: usize, one: &str, many: &str| format!("{n} {}", if n == 1 { one } else { many });
    let mut out = format!(
        "{}: {} unsafe, {}, {}\n",
        target.display_name,
        lists[0].rows.len(),
        count(lists[1].rows.len(), "assumed fact", "assumed facts"),
        count(lists[2].rows.len(), "grant", "grants"),
    );
    for list in lists.iter().filter(|l| !l.rows.is_empty()) {
        let _ = writeln!(out, "\n  {}", list.heading);
        let width = list.rows.iter().map(|(at, _)| at.len()).max().unwrap_or(0);
        for (at, what) in &list.rows {
            let _ = writeln!(out, "    {at:<width$}  {what}");
        }
    }
    out
}

/// std's own `unsafe` is left out: it is reviewed with the compiler.
fn unsafe_rows(target: &LoadedTarget, mir: &MirModule) -> Vec<(String, String)> {
    let row = |site: &MirUnsafeSite| {
        let file = &target.source_map.file_for_offset(site.span.start).name;
        let (line, _) = crate::source_map_line_col(&target.source_map, site.span.start);
        // A `test` block is a function with a name of the compiler's own.
        let test = mir
            .tests
            .iter()
            .find(|t| mir.functions[t.fn_id.0].name == site.name);
        let name = test.map_or_else(|| site.name.clone(), |t| format!("test \"{}\"", t.name));
        let what = match site.kind {
            MirUnsafeSiteKind::Fn => format!("unsafe fn {name}"),
            MirUnsafeSiteKind::Block if name.is_empty() => "unsafe block".to_string(),
            MirUnsafeSiteKind::Block => format!("unsafe block in {name}"),
        };
        (format!("{file}:{line}"), what)
    };
    mir.own_unsafe_sites().map(row).collect()
}

/// Every `allow` of the `package.toml` files the program is built from, the root's first.
fn grant_rows(target: &LoadedTarget) -> Vec<(String, String)> {
    let Some(root) = &target.root_dir else {
        return Vec::new();
    };
    let mut rows = Vec::new();
    let mut seen = BTreeSet::new();
    let mut to_read: Vec<PathBuf> = vec![root.clone()];
    let mut next = 0;
    while let Some(dir) = to_read.get(next).cloned() {
        next += 1;
        // The manifests were read and checked when the target was loaded.
        let file = dir.join("package.toml");
        let Ok(manifest) = denim_pkg::read_manifest(&file) else {
            continue;
        };
        let sections = [(&manifest.deps, ""), (&manifest.test_deps, " (test-deps)")];
        for (deps, section) in sections {
            for spec in deps.values() {
                if !spec.allow.is_empty() {
                    rows.push(grant_row(&file, spec, section));
                }
                let child = dir.join(&spec.path);
                if seen.insert(child.canonicalize().unwrap_or_else(|_| child.clone())) {
                    to_read.push(child);
                }
            }
        }
    }
    rows
}

fn grant_row(file: &Path, spec: &DepSpec, section: &str) -> (String, String) {
    let allowed: Vec<&str> = spec.allow.iter().copied().map(AllowCap::as_str).collect();
    (
        format!("{}:{}", normalize_display_path(file), spec.line),
        format!("`{}` may use {}{section}", spec.name, allowed.join(", ")),
    )
}
