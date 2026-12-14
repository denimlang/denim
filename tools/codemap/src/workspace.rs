//! Workspace discovery, crate listing, and target resolution for `codemap`.

use std::fs;
use std::path::{Path, PathBuf};

/// A workspace crate and all of its `.rs` files.
#[derive(Debug, Clone)]
pub struct CrateInfo {
    /// Short crate directory name (e.g. `mir`, `codemap`).
    pub name: String,
    /// Package name from `Cargo.toml`, if found (e.g. `denim-mir`).
    pub package_name: Option<String>,
    /// Absolute path to the crate directory.
    pub dir: PathBuf,
    /// Sorted absolute paths to all `.rs` files inside the crate.
    pub files: Vec<PathBuf>,
}

/// Find the workspace root by walking up from `start`, falling back to `start/lang`
/// and finally the workspace containing `codemap` itself.
pub fn find_workspace_root(start: &Path) -> Result<PathBuf, String> {
    if let Some(root) = walk_up_for_workspace(start) {
        return Ok(root);
    }
    let lang_child = start.join("lang");
    if is_workspace_root(&lang_child) {
        return Ok(lang_child);
    }
    let manifest_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent);
    if let Some(root) = manifest_root
        && is_workspace_root(root)
    {
        return Ok(root.to_path_buf());
    }
    Err(format!(
        "could not find a Cargo workspace root from {}",
        start.display()
    ))
}

fn walk_up_for_workspace(start: &Path) -> Option<PathBuf> {
    let mut cur = start;
    loop {
        if is_workspace_root(cur) {
            return Some(cur.to_path_buf());
        }
        cur = cur.parent()?;
    }
}

fn is_workspace_root(dir: &Path) -> bool {
    let cargo_toml = dir.join("Cargo.toml");
    let Ok(text) = fs::read_to_string(cargo_toml) else {
        return false;
    };
    text.lines().any(|line| line.trim() == "[workspace]")
}

/// Discover all crates under the workspace (`compiler/*`, `tools/*`, or any member pattern).
pub fn discover_crates(root: &Path) -> Result<Vec<CrateInfo>, String> {
    let cargo_toml = root.join("Cargo.toml");
    let text = fs::read_to_string(&cargo_toml)
        .map_err(|e| format!("failed to read {}: {e}", cargo_toml.display()))?;
    let patterns = parse_workspace_members(&text);

    let mut crate_dirs = Vec::new();
    for pat in patterns {
        expand_member_pattern(root, &pat, &mut crate_dirs)?;
    }
    crate_dirs.sort();
    crate_dirs.dedup();

    let mut crates = Vec::new();
    for dir in crate_dirs {
        let name = dir
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("")
            .to_string();
        let package_name = read_package_name(&dir.join("Cargo.toml"));
        let mut files = Vec::new();
        collect_rs_files(&dir, &mut files)?;
        files.sort();
        crates.push(CrateInfo {
            name,
            package_name,
            dir,
            files,
        });
    }
    Ok(crates)
}

fn parse_workspace_members(cargo_toml: &str) -> Vec<String> {
    let mut in_workspace = false;
    let mut collecting = false;
    let mut members = Vec::new();

    for raw in cargo_toml.lines() {
        let line = raw.split('#').next().unwrap_or("").trim();
        if line.starts_with('[') {
            in_workspace = line == "[workspace]";
            collecting = false;
            continue;
        }
        if !in_workspace {
            continue;
        }
        let slice = if collecting {
            line
        } else if let Some(rest) = line.strip_prefix("members") {
            let Some(after_eq) = rest.trim_start().strip_prefix('=') else {
                continue;
            };
            collecting = true;
            after_eq.trim_start()
        } else {
            continue;
        };
        extract_quoted_strings(slice, &mut members);
        if slice.contains(']') {
            collecting = false;
        }
    }
    members
}

fn extract_quoted_strings(s: &str, out: &mut Vec<String>) {
    let mut rest = s;
    while let Some(start) = rest.find('"') {
        rest = &rest[start + 1..];
        let Some(end) = rest.find('"') else {
            break;
        };
        out.push(rest[..end].to_string());
        rest = &rest[end + 1..];
    }
}

fn expand_member_pattern(root: &Path, pattern: &str, out: &mut Vec<PathBuf>) -> Result<(), String> {
    if let Some(prefix) = pattern.strip_suffix("/*") {
        let parent = root.join(prefix);
        if !parent.is_dir() {
            return Ok(());
        }
        let entries = fs::read_dir(&parent)
            .map_err(|e| format!("failed to read {}: {e}", parent.display()))?;
        for entry in entries {
            let path = entry
                .map_err(|e| format!("failed to read dir entry in {}: {e}", parent.display()))?
                .path();
            if path.is_dir() && path.join("Cargo.toml").is_file() {
                out.push(path);
            }
        }
    } else {
        let dir = root.join(pattern);
        if dir.is_dir() && dir.join("Cargo.toml").is_file() {
            out.push(dir);
        }
    }
    Ok(())
}

fn read_package_name(cargo_toml: &Path) -> Option<String> {
    let text = fs::read_to_string(cargo_toml).ok()?;
    let mut in_package = false;
    for raw in text.lines() {
        let line = raw.split('#').next().unwrap_or("").trim();
        if line.starts_with('[') {
            in_package = line == "[package]";
            continue;
        }
        if !in_package {
            continue;
        }
        if let Some(rest) = line.strip_prefix("name")
            && let Some(after_eq) = rest.trim_start().strip_prefix('=')
        {
            let mut names = Vec::new();
            extract_quoted_strings(after_eq, &mut names);
            if let Some(name) = names.into_iter().next() {
                return Some(name);
            }
        }
    }
    None
}

/// Recursively collect `.rs` files under `dir`, skipping `target/` and `.git/`.
pub fn collect_rs_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries =
        fs::read_dir(dir).map_err(|e| format!("failed to read {}: {e}", dir.display()))?;
    for entry in entries {
        let path = entry
            .map_err(|e| format!("failed to read dir entry in {}: {e}", dir.display()))?
            .path();
        let name = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
        if name == "target" || name == ".git" {
            continue;
        }
        if path.is_dir() {
            collect_rs_files(&path, out)?;
        } else if path.extension().and_then(|s| s.to_str()) == Some("rs") {
            out.push(path);
        }
    }
    Ok(())
}

/// Resolve `<file | dir | crate>` into a sorted list of `.rs` file paths.
pub fn resolve_target(
    target: &str,
    cwd: &Path,
    root: &Path,
    crates: &[CrateInfo],
) -> Result<Vec<PathBuf>, String> {
    for krate in crates {
        if krate.name == target || krate.package_name.as_deref() == Some(target) {
            return Ok(krate.files.clone());
        }
    }

    let candidate = find_existing_path(target, cwd, root)
        .ok_or_else(|| format!("target not found: '{target}' (expected file, dir, or crate)"))?;

    if candidate.is_file() {
        return Ok(vec![candidate]);
    }
    if candidate.is_dir() {
        let mut files = Vec::new();
        collect_rs_files(&candidate, &mut files)?;
        files.sort();
        return Ok(files);
    }
    Err(format!(
        "target is neither a file nor a directory: {}",
        candidate.display()
    ))
}

fn find_existing_path(target: &str, cwd: &Path, root: &Path) -> Option<PathBuf> {
    let p = Path::new(target);
    if p.is_absolute() && p.exists() {
        return Some(p.to_path_buf());
    }
    let from_cwd = cwd.join(p);
    if from_cwd.exists() {
        return Some(from_cwd);
    }
    let from_root = root.join(p);
    if from_root.exists() {
        return Some(from_root);
    }
    None
}

/// Display `path` relative to `base` using forward slashes.
pub fn rel_display(path: &Path, base: &Path) -> String {
    let rel = path.strip_prefix(base).unwrap_or(path);
    rel.to_string_lossy().replace('\\', "/")
}

/// Return the root entry file of a crate (`src/lib.rs`, falling back to `src/main.rs`).
pub fn crate_root_file(krate: &CrateInfo) -> Option<&PathBuf> {
    let lib = krate.dir.join("src/lib.rs");
    if let Some(found) = krate.files.iter().find(|p| **p == lib) {
        return Some(found);
    }
    let main = krate.dir.join("src/main.rs");
    krate.files.iter().find(|p| **p == main)
}
