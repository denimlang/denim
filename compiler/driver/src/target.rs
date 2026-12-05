//! Loading single-file targets or multi-package workspaces into a unified `SourceMap`.

use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};

use proto_pkg::{AllowCap, Manifest, hash_package_content};
use proto_sema::{AllowedCaps, PackageInput};
use proto_syntax::ast::SourceFile;
use proto_syntax::{SourceMap, SyntaxError};

/// Metadata collected per package for generating `package.lock`.
#[derive(Debug, Clone)]
pub(crate) struct LockPkgMeta {
    pub name: String,
    pub version: Option<String>,
    pub path: Option<String>,
    pub content_hash: String,
}

/// A loaded single-file program or multi-package workspace ready for sema/MIR/prove.
#[allow(dead_code)]
pub(crate) struct LoadedTarget {
    pub display_name: String,
    pub root_dir: Option<PathBuf>,
    pub manifest: Option<Manifest>,
    pub cache_fingerprint: String,
    pub source_map: SourceMap,
    pub packages: Vec<PackageInput>,
    pub lock_meta: Vec<LockPkgMeta>,
    pub parse_errors: Vec<SyntaxError>,
}

/// Loads `path` as either a single `.pk` file or a flat folder package (plus its `[deps]`).
/// If `path` is a file inside a folder containing `package.toml`, loads that package folder.
pub(crate) fn load_target(path: &Path) -> Result<LoadedTarget, String> {
    load_target_inner(path, false)
}

/// Loads `path` for `proto test`, also including `[test-deps]` declared in the root `package.toml`.
pub(crate) fn load_target_for_tests(path: &Path) -> Result<LoadedTarget, String> {
    load_target_inner(path, true)
}

fn load_target_inner(path: &Path, include_test_deps: bool) -> Result<LoadedTarget, String> {
    if path.is_dir() {
        return load_workspace_from_dir(path, include_test_deps);
    }
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
        && parent.join("package.toml").is_file()
    {
        return load_workspace_from_dir(parent, include_test_deps);
    }
    load_single_file(path)
}

fn load_single_file(path: &Path) -> Result<LoadedTarget, String> {
    let source = fs::read_to_string(path)
        .map_err(|e| format!("cannot read `{}`: {e}", path.display()))?;
    let file_label = path.display().to_string();
    let display_name = path
        .file_name()
        .and_then(|s| s.to_str())
        .map_or_else(|| file_label.clone(), ToString::to_string);
    let parsed = proto_syntax::parse_with_offset(&source, 0);
    let cache_fingerprint = source.clone();
    let source_map = SourceMap::single(file_label, source);
    let pkg = PackageInput {
        name: None,
        is_root: true,
        allowed: AllowedCaps::all(),
        dep_alias: None,
        dep_path: None,
        deps: HashMap::new(),
        test_deps: HashMap::new(),
        files: vec![parsed.file],
    };
    Ok(LoadedTarget {
        display_name,
        root_dir: None,
        manifest: None,
        cache_fingerprint,
        source_map,
        packages: vec![pkg],
        lock_meta: Vec::new(),
        parse_errors: parsed.errors,
    })
}

struct RawPackage {
    name: String,
    version: Option<String>,
    is_root: bool,
    allowed: AllowedCaps,
    dep_alias: Option<String>,
    dep_path: Option<String>,
    deps: HashMap<String, String>,
    test_deps: HashMap<String, String>,
    file_range: (usize, usize),
    content_hash: String,
}

#[derive(Default)]
struct LoadedDeps {
    deps: HashMap<String, String>,
    test_deps: HashMap<String, String>,
}

struct WorkspaceLoader {
    visiting: Vec<(PathBuf, String)>,
    visited: HashMap<PathBuf, String>,
    claimed_names: HashMap<String, PathBuf>,
    all_files: Vec<(String, String)>,
    manifest_raws: Vec<String>,
    raw_pkgs: Vec<RawPackage>,
    root_manifest: Option<Manifest>,
}

impl WorkspaceLoader {
    fn new() -> Self {
        Self {
            visiting: Vec::new(),
            visited: HashMap::new(),
            claimed_names: HashMap::new(),
            all_files: Vec::new(),
            manifest_raws: Vec::new(),
            raw_pkgs: Vec::new(),
            root_manifest: None,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn load_pkg(
        &mut self,
        dir: &Path,
        fallback_name: Option<&str>,
        is_root: bool,
        include_test_deps: bool,
        granted: AllowedCaps,
        dep_alias: Option<&str>,
        dep_path: Option<&str>,
    ) -> Result<String, String> {
        let canon = fs::canonicalize(dir)
            .map_err(|e| format!("cannot access directory `{}`: {e}", dir.display()))?;

        if let Some(name) = self.visited.get(&canon) {
            if let Some(rp) = self.raw_pkgs.iter_mut().find(|p| p.name == *name) {
                rp.allowed = rp.allowed.intersect(granted);
            }
            return Ok(name.clone());
        }
        if let Some(pos) = self.visiting.iter().position(|(p, _)| p == &canon) {
            let mut chain: Vec<&str> = self.visiting[pos..]
                .iter()
                .map(|(_, n)| n.as_str())
                .collect();
            chain.push(&self.visiting[pos].1);
            return Err(format!("dependency cycle detected: {}", chain.join(" -> ")));
        }

        let (manifest, manifest_raw, pkg_name) =
            self.read_pkg_manifest(dir, fallback_name, is_root)?;
        if let Some(prev) = self.claimed_names.get(&pkg_name)
            && prev != &canon
        {
            return Err(format!(
                "duplicate package name `{pkg_name}` at `{}` and `{}`",
                prev.display(),
                canon.display()
            ));
        }

        self.visiting.push((canon.clone(), pkg_name.clone()));

        let loaded_deps = if let Some(ref m) = manifest {
            self.load_pkg_deps(dir, m, &pkg_name, is_root, include_test_deps, granted)?
        } else {
            LoadedDeps::default()
        };

        let file_start = self.all_files.len();
        collect_folder_pk_files(dir, &mut self.all_files)?;
        let file_end = self.all_files.len();

        let mut hash_chunks: Vec<(&str, &str)> = Vec::new();
        if let Some(ref raw) = manifest_raw {
            hash_chunks.push(("package.toml", raw.as_str()));
        }
        for (fname, content) in &self.all_files[file_start..file_end] {
            let short = Path::new(fname)
                .file_name()
                .and_then(|s| s.to_str())
                .unwrap_or(fname.as_str());
            hash_chunks.push((short, content.as_str()));
        }
        let content_hash = hash_package_content(&hash_chunks);

        self.visiting.pop();
        self.visited.insert(canon.clone(), pkg_name.clone());
        self.claimed_names.insert(pkg_name.clone(), canon);
        let version = manifest.as_ref().map(|m| m.package.version.clone());
        if is_root {
            self.root_manifest = manifest;
        }
        self.raw_pkgs.push(RawPackage {
            name: pkg_name.clone(),
            version,
            is_root,
            allowed: granted,
            dep_alias: dep_alias.map(ToString::to_string),
            dep_path: dep_path.map(ToString::to_string),
            deps: loaded_deps.deps,
            test_deps: loaded_deps.test_deps,
            file_range: (file_start, file_end),
            content_hash,
        });
        Ok(pkg_name)
    }

    fn load_pkg_deps(
        &mut self,
        dir: &Path,
        m: &Manifest,
        pkg_name: &str,
        is_root: bool,
        include_test_deps: bool,
        granted: AllowedCaps,
    ) -> Result<LoadedDeps, String> {
        validate_dep_paths(dir, m)?;
        let mut dep_map = HashMap::new();
        for (child_alias, spec) in &m.deps {
            let child_allowed = allow_set_to_caps(&spec.allow);
            if !is_root {
                check_transitive_grant(dir, pkg_name, child_alias, granted, &spec.allow)?;
            }
            let dep_dir = dir.join(&spec.path);
            let canonical_dep = self.load_pkg(
                &dep_dir,
                Some(child_alias),
                false,
                false,
                child_allowed,
                Some(child_alias),
                Some(&spec.raw_path),
            )?;
            dep_map.insert(child_alias.clone(), canonical_dep);
        }
        let mut test_dep_map = HashMap::new();
        if is_root {
            for (child_alias, spec) in &m.test_deps {
                if include_test_deps {
                    let child_allowed = allow_set_to_caps(&spec.allow);
                    let dep_dir = dir.join(&spec.path);
                    let canonical_dep = self.load_pkg(
                        &dep_dir,
                        Some(child_alias),
                        false,
                        false,
                        child_allowed,
                        Some(child_alias),
                        Some(&spec.raw_path),
                    )?;
                    test_dep_map.insert(child_alias.clone(), canonical_dep);
                } else {
                    test_dep_map.insert(child_alias.clone(), child_alias.clone());
                }
            }
        }
        Ok(LoadedDeps {
            deps: dep_map,
            test_deps: test_dep_map,
        })
    }

    fn read_pkg_manifest(
        &mut self,
        dir: &Path,
        fallback_name: Option<&str>,
        is_root: bool,
    ) -> Result<(Option<Manifest>, Option<String>, String), String> {
        let manifest_path = dir.join("package.toml");
        if manifest_path.is_file() {
            let raw = fs::read_to_string(&manifest_path)
                .map_err(|e| format!("cannot read `{}`: {e}", manifest_path.display()))?;
            let m = proto_pkg::parse_manifest(&manifest_path.display().to_string(), &raw)
                .map_err(|e| e.to_string())?;
            let name = m.package.name.clone();
            self.manifest_raws.push(raw.clone());
            return Ok((Some(m), Some(raw), name));
        }
        let name = fallback_name.map_or_else(
            || {
                fs::canonicalize(dir)
                    .ok()
                    .and_then(|p| p.file_name().map(|n| n.to_string_lossy().into_owned()))
                    .or_else(|| dir.file_name().map(|n| n.to_string_lossy().into_owned()))
                    .unwrap_or_else(|| if is_root { "pkg" } else { "dep" }.to_string())
            },
            ToString::to_string,
        );
        Ok((None, None, name))
    }
}

fn load_workspace_from_dir(dir: &Path, include_test_deps: bool) -> Result<LoadedTarget, String> {
    let mut loader = WorkspaceLoader::new();
    let root_name = loader.load_pkg(
        dir,
        None,
        true,
        include_test_deps,
        AllowedCaps::all(),
        None,
        None,
    )?;

    let source_map = SourceMap::from_files(loader.all_files);
    let mut ast_files: Vec<SourceFile> = Vec::with_capacity(source_map.entries().len());
    let mut parse_errors = Vec::new();
    for entry in source_map.entries() {
        let parsed = proto_syntax::parse_with_offset(source_map.slice_entry(entry), entry.start);
        ast_files.push(parsed.file);
        parse_errors.extend(parsed.errors);
    }

    let mut packages = Vec::with_capacity(loader.raw_pkgs.len());
    let mut lock_meta = Vec::with_capacity(loader.raw_pkgs.len());
    for rp in loader.raw_pkgs {
        let files = ast_files[rp.file_range.0..rp.file_range.1].to_vec();
        lock_meta.push(LockPkgMeta {
            name: rp.name.clone(),
            version: rp.version,
            path: if rp.is_root { None } else { rp.dep_path.clone() },
            content_hash: rp.content_hash,
        });
        packages.push(PackageInput {
            name: Some(rp.name),
            is_root: rp.is_root,
            allowed: rp.allowed,
            dep_alias: rp.dep_alias,
            dep_path: rp.dep_path,
            deps: rp.deps,
            test_deps: rp.test_deps,
            files,
        });
    }

    let mut fingerprint = String::new();
    for raw in &loader.manifest_raws {
        fingerprint.push_str(raw);
        fingerprint.push('\0');
    }
    fingerprint.push_str(source_map.combined());

    Ok(LoadedTarget {
        display_name: root_name,
        root_dir: Some(dir.to_path_buf()),
        manifest: loader.root_manifest,
        cache_fingerprint: fingerprint,
        source_map,
        packages,
        lock_meta,
        parse_errors,
    })
}

fn collect_folder_pk_files(dir: &Path, out: &mut Vec<(String, String)>) -> Result<(), String> {
    let mut pk_paths: Vec<PathBuf> = Vec::new();
    let entries = fs::read_dir(dir)
        .map_err(|e| format!("cannot read directory `{}`: {e}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("cannot read directory `{}`: {e}", dir.display()))?;
        let p = entry.path();
        if p.is_file() && p.extension().and_then(|e| e.to_str()) == Some("pk") {
            pk_paths.push(p);
        }
    }
    pk_paths.sort_by(|a, b| a.file_name().cmp(&b.file_name()));
    if pk_paths.is_empty() {
        return Err(format!("no `.pk` files found in `{}`", dir.display()));
    }
    for p in &pk_paths {
        let content = fs::read_to_string(p)
            .map_err(|e| format!("cannot read `{}`: {e}", p.display()))?;
        out.push((p.display().to_string(), content));
    }
    Ok(())
}

fn allow_set_to_caps(set: &std::collections::BTreeSet<AllowCap>) -> AllowedCaps {
    AllowedCaps {
        fs: set.contains(&AllowCap::Fs),
        net: set.contains(&AllowCap::Net),
        proc: set.contains(&AllowCap::Proc),
        vars: set.contains(&AllowCap::Vars),
    }
}

fn check_transitive_grant(
    dir: &Path,
    parent_name: &str,
    child_alias: &str,
    parent_allowed: AllowedCaps,
    child_allow: &std::collections::BTreeSet<AllowCap>,
) -> Result<(), String> {
    for &cap in child_allow {
        let held = match cap {
            AllowCap::Fs => parent_allowed.fs,
            AllowCap::Net => parent_allowed.net,
            AllowCap::Proc => parent_allowed.proc,
            AllowCap::Vars => parent_allowed.vars,
        };
        if !held {
            return Err(format!(
                "{}: package `{parent_name}` cannot grant `{}` to `{child_alias}` because `{parent_name}` is not allowed `{}`\n  fix: add `\"{}\"` to `{parent_name}`'s `allow` list in the root manifest, or remove it from `{child_alias}`",
                dir.join("package.toml").display(),
                cap.as_str(),
                cap.as_str(),
                cap.as_str(),
            ));
        }
    }
    Ok(())
}

fn validate_dep_paths(base_dir: &Path, manifest: &Manifest) -> Result<(), String> {
    for (section, map) in [("deps", &manifest.deps), ("test-deps", &manifest.test_deps)] {
        for (name, spec) in map {
            let resolved = base_dir.join(&spec.path);
            if !resolved.is_dir() {
                return Err(format!(
                    "{}: [{section}].{name} path `{}` does not exist or is not a directory",
                    base_dir.join("package.toml").display(),
                    spec.raw_path
                ));
            }
        }
    }
    Ok(())
}
