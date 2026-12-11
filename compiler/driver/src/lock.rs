//! Lockfile (`package.lock`) rules for `proto` commands.
//!
//! - `build`, `check` (non-stdin), `run`, and `test` verify an existing `package.lock`
//!   matches `package.toml` (refusing stale or invalid lockfiles with `fix | proto update`),
//!   create `package.lock` when missing, and never silently rewrite an existing one.
//! - `check --stdin`, `report`, `fmt`, and `fix` never read or write `package.lock`.
//! - Only `proto update` rewrites an existing `package.lock`, printing dependency
//!   capability expansions.
//! - Single-file targets (no `package.toml`) never read or create `package.lock`.

use std::collections::HashMap;
use std::fs;
use std::path::Path;

use proto_pkg::{LockedPackage, Lockfile};
use proto_sema::PackageReport;

use crate::target::{ExpectedLockPkg, LoadedTarget, load_target_for_tests, normalize_display_path};

/// How a command interacts with `package.lock`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum LockMode {
    /// Never read or write `package.lock` (e.g. `proto check --stdin`, `proto report`).
    Skip,
    /// Verify existing `package.lock` matches `package.toml` (fail with `fix │ proto update` if
    /// stale), create it when missing, and never rewrite an existing one (`build`/`check`/`run`/`test`).
    VerifyOrCreate,
}

/// Structured error from verifying `package.lock`, shared by plain-text and JSON renderers.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct LockError {
    pub file: String,
    pub line: Option<usize>,
    pub message: String,
    pub fix: Option<String>,
}

impl LockError {
    pub(crate) fn render_text(&self) -> String {
        let loc = match self.line {
            Some(line) => format!("{}:{line}", self.file),
            None => self.file.clone(),
        };
        match &self.fix {
            Some(fix) => format!("{loc}: {}\n  fix │ {fix}\n", self.message),
            None => format!("{loc}: {}\n", self.message),
        }
    }
}

/// Checks that an existing `package.lock` still matches `package.toml`.
/// Returns `Ok(())` when the target has no manifest or no `package.lock` yet.
pub(crate) fn verify_existing_lockfile(target: &LoadedTarget) -> Result<(), LockError> {
    if target.manifest.is_none() {
        return Ok(());
    }
    let Some(ref root_dir) = target.root_dir else {
        return Ok(());
    };
    let lock_path = root_dir.join("package.lock");
    if !lock_path.exists() {
        return Ok(());
    }
    let label = normalize_display_path(&lock_path);
    let raw = fs::read_to_string(&lock_path).map_err(|e| LockError {
        file: label.clone(),
        line: None,
        message: format!("cannot read: {e}"),
        fix: Some("proto update".to_string()),
    })?;
    let lock = proto_pkg::parse_lockfile(&raw).map_err(|e| LockError {
        file: label.clone(),
        line: e.line,
        message: e.message,
        fix: Some("proto update".to_string()),
    })?;

    let mut actual: Vec<ExpectedLockPkg> = lock
        .packages
        .iter()
        .map(|p| ExpectedLockPkg {
            name: p.name.clone(),
            version: p.version.clone(),
            path: p.path.clone(),
        })
        .collect();
    actual.sort_by(|a, b| {
        a.path
            .is_some()
            .cmp(&b.path.is_some())
            .then_with(|| a.name.cmp(&b.name))
            .then_with(|| a.path.cmp(&b.path))
    });

    if actual != target.expected_lock_pkgs {
        let reason = describe_mismatch(&actual, &target.expected_lock_pkgs);
        return Err(LockError {
            file: label,
            line: None,
            message: format!("does not match `package.toml` ({reason})"),
            fix: Some("proto update".to_string()),
        });
    }
    Ok(())
}

/// Returns true when the target has a `package.toml` whose `package.lock` does not exist yet.
pub(crate) fn is_lockfile_missing(target: &LoadedTarget) -> bool {
    target.manifest.is_some()
        && target
            .root_dir
            .as_ref()
            .is_some_and(|d| !d.join("package.lock").exists())
}

/// Creates `package.lock` when missing, without ever rewriting an existing one.
pub(crate) fn create_lockfile_if_missing(
    target: &LoadedTarget,
    pkg_reports: &HashMap<String, PackageReport>,
    includes_test_deps: bool,
    short_mode: bool,
) {
    if !is_lockfile_missing(target) {
        return;
    }
    let Some(ref root_dir) = target.root_dir else {
        return;
    };
    let has_test_deps = target
        .manifest
        .as_ref()
        .is_some_and(|m| !m.test_deps.is_empty());
    let lock = if !includes_test_deps && has_test_deps {
        match compute_full_lockfile(root_dir, short_mode) {
            Some(full) => full,
            None => build_lockfile(target, pkg_reports),
        }
    } else {
        build_lockfile(target, pkg_reports)
    };
    let lock_path = root_dir.join("package.lock");
    let _ = fs::write(&lock_path, proto_pkg::format_lockfile(&lock));
}

/// Rewrites `package.lock` for `proto update`, reporting dependency capability expansions.
/// Returns `Ok(changed)` indicating whether the file contents changed.
pub(crate) fn rewrite_lockfile(
    target: &LoadedTarget,
    pkg_reports: &HashMap<String, PackageReport>,
) -> Result<bool, String> {
    let Some(ref root_dir) = target.root_dir else {
        return Err("target has no `package.toml`\n".to_string());
    };
    let lock_path = root_dir.join("package.lock");
    let prev = proto_pkg::read_lockfile(&lock_path);
    let lock = build_lockfile(target, pkg_reports);

    if let Some(ref old) = prev {
        for notice in proto_pkg::diff_dependency_caps(old, &lock) {
            eprintln!("note: {notice}");
        }
    }

    let text = proto_pkg::format_lockfile(&lock);
    let unchanged = fs::read_to_string(&lock_path)
        .ok()
        .is_some_and(|existing| existing == text);
    if !unchanged {
        fs::write(&lock_path, text).map_err(|e| {
            format!(
                "cannot write `{}`: {e}\n",
                normalize_display_path(&lock_path)
            )
        })?;
    }
    Ok(!unchanged)
}

fn compute_full_lockfile(root_dir: &Path, short_mode: bool) -> Option<Lockfile> {
    let full_target = load_target_for_tests(root_dir, short_mode).ok()?;
    if !full_target.parse_errors.is_empty() {
        return None;
    }
    let oom_error = full_target
        .manifest
        .as_ref()
        .is_some_and(|m| m.checks.oom == proto_pkg::OomMode::Error);
    let checked = proto_sema::check_workspace_with_options(
        full_target.source_map.combined(),
        &full_target.packages,
        proto_sema::WorkspaceOptions {
            oom_error,
            is_test_build: true,
            std_offsets: full_target.std_offsets.clone(),
            std_sources: Vec::new(),
        },
    );
    Some(build_lockfile(&full_target, &checked.pkg_reports))
}

fn build_lockfile(target: &LoadedTarget, pkg_reports: &HashMap<String, PackageReport>) -> Lockfile {
    let mut packages = Vec::with_capacity(target.lock_meta.len());
    for meta in &target.lock_meta {
        let report = pkg_reports.get(&meta.name);
        let caps = report
            .map(|r| {
                r.caps
                    .to_lockfile_list()
                    .into_iter()
                    .map(ToString::to_string)
                    .collect()
            })
            .unwrap_or_default();
        let pub_fn_allocs = report.map(|r| r.pub_fn_allocs.clone()).unwrap_or_default();
        packages.push(LockedPackage {
            name: meta.name.clone(),
            version: meta.version.clone(),
            path: meta.path.clone(),
            hash: meta.content_hash.clone(),
            caps,
            pub_fn_allocs,
        });
    }
    Lockfile {
        toolchain: format!("proto {}", env!("CARGO_PKG_VERSION")),
        packages,
    }
}

fn describe_mismatch(actual: &[ExpectedLockPkg], expected: &[ExpectedLockPkg]) -> String {
    for exp in expected {
        if !actual.iter().any(|a| a.name == exp.name) {
            return format!("missing package `{}`", exp.name);
        }
    }
    for act in actual {
        if !expected.iter().any(|e| e.name == act.name) {
            return format!("removed package `{}`", act.name);
        }
    }
    for exp in expected {
        if let Some(act) = actual.iter().find(|a| a.name == exp.name) {
            if act.path != exp.path {
                return format!("path changed for `{}`", exp.name);
            }
            if act.version != exp.version {
                return format!("version changed for `{}`", exp.name);
            }
        }
    }
    "dependencies changed".to_string()
}
