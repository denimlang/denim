//! Build script for `denim-driver`: records the git commit hash and dirty state for `denim version`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn main() {
    let manifest_dir = PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").unwrap_or_default());
    let root = manifest_dir.join("../..");

    watch_if_exists(&root.join(".git/HEAD"));
    watch_if_exists(&root.join(".git/refs/heads"));
    watch_if_exists(&root.join(".git/index"));
    watch_if_exists(&root.join("Cargo.toml"));
    watch_if_exists(&root.join("Cargo.lock"));
    watch_source_tree(&root.join("compiler"));
    watch_source_tree(&root.join("std"));

    let commit = git_short_commit(&root);
    let dirty = commit != "unknown" && git_is_dirty(&root);
    let stamp = if dirty {
        format!("{commit}+dirty")
    } else {
        commit
    };

    println!("cargo:rustc-env=DENIM_GIT_COMMIT={stamp}");
    let std_dir = root.join("std");
    let std_abs = fs::canonicalize(&std_dir).unwrap_or(std_dir);
    println!("cargo:rustc-env=DENIM_STD_DIR={}", std_abs.display());
}

fn watch_if_exists(path: &Path) {
    if path.exists() {
        println!("cargo:rerun-if-changed={}", path.display());
    }
}

fn watch_source_tree(dir: &Path) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    println!("cargo:rerun-if-changed={}", dir.display());
    for entry in entries.flatten() {
        let path = entry.path();
        let Ok(ft) = entry.file_type() else {
            continue;
        };
        if ft.is_dir() {
            let name = entry.file_name();
            if name == "target" || name == ".git" {
                continue;
            }
            watch_source_tree(&path);
        } else if ft.is_file() && is_watched_source(&path) {
            println!("cargo:rerun-if-changed={}", path.display());
        }
    }
}

fn is_watched_source(path: &Path) -> bool {
    if path.file_name().and_then(|n| n.to_str()) == Some("Cargo.toml") {
        return true;
    }
    matches!(
        path.extension().and_then(|e| e.to_str()),
        Some("rs" | "den")
    )
}

fn git_short_commit(root: &Path) -> String {
    Command::new("git")
        .current_dir(root)
        .args(["--no-optional-locks", "rev-parse", "--short", "HEAD"])
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "unknown".to_string())
}

fn git_is_dirty(root: &Path) -> bool {
    Command::new("git")
        .current_dir(root)
        .args(["--no-optional-locks", "status", "--porcelain"])
        .output()
        .ok()
        .filter(|o| o.status.success())
        .is_some_and(|o| !String::from_utf8_lossy(&o.stdout).trim().is_empty())
}
