//! Loading single-file targets or multi-package workspaces into a unified `SourceMap`.

use std::collections::{BTreeSet, HashMap};
use std::fs;
use std::path::{Component, Path, PathBuf};

use proto_pkg::{
    AllowCap, Manifest, ManifestError, find_quoted_str, format_dep_line, hash_package_content,
};
use proto_sema::{AllowedCaps, PackageInput, StdPkg};
use proto_syntax::ast::SourceFile;
use proto_syntax::{SourceMap, Span, SyntaxError};

/// Metadata collected per package for generating `package.lock`.
#[derive(Debug, Clone)]
pub(crate) struct LockPkgMeta {
    pub name: String,
    pub version: Option<String>,
    pub path: Option<String>,
    pub content_hash: String,
}

/// Error returned when loading a target or workspace.
pub(crate) enum LoadError {
    /// Already rendered in standard CNT-10 diagnostic format (print verbatim).
    Diagnostic(String),
    /// Plain CLI / I/O error (printed with `proto <cmd>:` prefix).
    Message(String),
}

impl LoadError {
    pub(crate) fn print(&self, cmd: &str) {
        match self {
            Self::Diagnostic(diag) => eprint!("{diag}"),
            Self::Message(msg) => eprintln!("{cmd}: {msg}"),
        }
    }
}

/// A loaded single-file program or multi-package workspace ready for sema/MIR/prove.
#[allow(dead_code)]
pub(crate) struct LoadedTarget {
    pub display_name: String,
    pub target_file_label: Option<String>,
    pub root_dir: Option<PathBuf>,
    pub manifest: Option<Manifest>,
    pub cache_fingerprint: String,
    pub source_map: SourceMap,
    pub user_file_count: usize,
    pub std_offsets: Vec<(StdPkg, usize)>,
    pub packages: Vec<PackageInput>,
    pub lock_meta: Vec<LockPkgMeta>,
    pub parse_errors: Vec<SyntaxError>,
}

fn append_std_files(source_map: &mut SourceMap) -> Vec<(StdPkg, usize)> {
    StdPkg::ALL
        .into_iter()
        .map(|pkg| (pkg, source_map.push_file(pkg.file_name(), pkg.source())))
        .collect()
}

/// Lexically normalizes `path` for diagnostics: strips `./`, resolves `a/..` pairs,
/// and expresses paths relative to the current working directory when practical.
pub(crate) fn normalize_display_path(path: &Path) -> String {
    let cwd = std::env::current_dir().ok().map(|p| lexical_normalize(&p));
    let display = if path.is_absolute() {
        let norm = lexical_normalize(path);
        match &cwd {
            Some(base) => match norm.strip_prefix(base) {
                Ok(rel) if !rel.as_os_str().is_empty() => rel.to_path_buf(),
                Ok(_) => PathBuf::from("."),
                Err(_) => norm,
            },
            None => norm,
        }
    } else if let Some(base) = &cwd {
        let joined = lexical_normalize(&base.join(path));
        relative_between(base, &joined)
    } else {
        lexical_normalize(path)
    };
    let s = display.to_string_lossy();
    if s.is_empty() {
        ".".to_string()
    } else {
        s.into_owned()
    }
}

fn lexical_normalize(path: &Path) -> PathBuf {
    let mut out: Vec<Component<'_>> = Vec::new();
    for comp in path.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => match out.last() {
                Some(Component::Normal(_)) => {
                    out.pop();
                }
                Some(Component::RootDir | Component::Prefix(_)) => {}
                _ => out.push(Component::ParentDir),
            },
            other => out.push(other),
        }
    }
    if out.is_empty() {
        return PathBuf::from(".");
    }
    out.into_iter().collect()
}

fn relative_between(base: &Path, target: &Path) -> PathBuf {
    let base_comps: Vec<Component<'_>> = base.components().collect();
    let target_comps: Vec<Component<'_>> = target.components().collect();
    let mut common = 0usize;
    while common < base_comps.len()
        && common < target_comps.len()
        && base_comps[common] == target_comps[common]
    {
        common += 1;
    }
    let mut rel = PathBuf::new();
    for _ in common..base_comps.len() {
        rel.push("..");
    }
    for comp in &target_comps[common..] {
        rel.push(comp.as_os_str());
    }
    if rel.as_os_str().is_empty() {
        PathBuf::from(".")
    } else {
        rel
    }
}

/// Loads `path` as either a single `.pk` file or a flat folder package (plus its `[deps]`).
/// If `path` is a file inside a folder containing `package.toml`, loads that package folder.
pub(crate) fn load_target(path: &Path, short_mode: bool) -> Result<LoadedTarget, LoadError> {
    load_target_inner(path, false, short_mode)
}

/// Loads `path` for `proto test`, also including `[test-deps]` declared in the root `package.toml`.
pub(crate) fn load_target_for_tests(
    path: &Path,
    short_mode: bool,
) -> Result<LoadedTarget, LoadError> {
    load_target_inner(path, true, short_mode)
}

/// Loads `path` using `stdin_source` as its file contents (without reading `path` from disk).
/// Its parent folder still decides whether it belongs to a `package.toml` package.
pub(crate) fn load_target_with_stdin(
    path: &Path,
    stdin_source: String,
    short_mode: bool,
) -> Result<LoadedTarget, LoadError> {
    if path.is_dir() {
        return Err(LoadError::Message(format!(
            "`--stdin` requires a file path, not directory `{}`",
            normalize_display_path(path)
        )));
    }
    let file_label = normalize_display_path(path);
    if let Some(parent) = path.parent() {
        let parent_dir = if parent.as_os_str().is_empty() {
            Path::new(".")
        } else {
            parent
        };
        if parent_dir.join("package.toml").is_file() {
            let file_name = path
                .file_name()
                .and_then(|s| s.to_str())
                .ok_or_else(|| LoadError::Message(format!("invalid file path `{file_label}`")))?
                .to_string();
            let mut loaded = load_workspace_from_dir(
                parent_dir,
                false,
                short_mode,
                Some(StdinOverride {
                    file_name,
                    label: file_label.clone(),
                    content: stdin_source,
                }),
            )?;
            loaded.target_file_label = Some(file_label);
            return Ok(loaded);
        }
    }
    Ok(load_single_file_from_source(path, file_label, stdin_source))
}

fn load_target_inner(
    path: &Path,
    include_test_deps: bool,
    short_mode: bool,
) -> Result<LoadedTarget, LoadError> {
    if path.is_dir() {
        let mut loaded = load_workspace_from_dir(path, include_test_deps, short_mode, None)?;
        loaded.target_file_label = Some(normalize_display_path(path));
        return Ok(loaded);
    }
    if let Some(parent) = path.parent() {
        let parent_dir = if parent.as_os_str().is_empty() {
            Path::new(".")
        } else {
            parent
        };
        if parent_dir.join("package.toml").is_file() {
            let mut loaded =
                load_workspace_from_dir(parent_dir, include_test_deps, short_mode, None)?;
            loaded.target_file_label = Some(normalize_display_path(path));
            return Ok(loaded);
        }
    }
    load_single_file(path)
}

fn load_single_file(path: &Path) -> Result<LoadedTarget, LoadError> {
    let file_label = normalize_display_path(path);
    let source = fs::read_to_string(path)
        .map_err(|e| LoadError::Message(format!("cannot read `{file_label}`: {e}")))?;
    Ok(load_single_file_from_source(path, file_label, source))
}

fn load_single_file_from_source(path: &Path, file_label: String, source: String) -> LoadedTarget {
    let display_name = path
        .file_name()
        .and_then(|s| s.to_str())
        .map_or_else(|| file_label.clone(), ToString::to_string);
    let parsed = proto_syntax::parse_with_offset(&source, 0);
    let cache_fingerprint = source.clone();
    let mut source_map = SourceMap::single(file_label.clone(), source);
    let std_offsets = append_std_files(&mut source_map);
    let pkg = PackageInput {
        name: None,
        is_root: true,
        allowed: AllowedCaps::all(),
        dep_alias: None,
        dep_path: None,
        manifest_path: None,
        dep_line: None,
        deps: HashMap::new(),
        test_deps: HashMap::new(),
        files: vec![parsed.file],
    };
    LoadedTarget {
        display_name,
        target_file_label: Some(file_label),
        root_dir: None,
        manifest: None,
        cache_fingerprint,
        source_map,
        user_file_count: 1,
        std_offsets,
        packages: vec![pkg],
        lock_meta: Vec::new(),
        parse_errors: parsed.errors,
    }
}

/// Where a dependency was declared in its parent `package.toml` (for CNT-10 diagnostics and fixes).
#[derive(Debug, Clone)]
struct ParentDepDecl {
    manifest_path: String,
    manifest_src: String,
    dep_alias: String,
    dep_raw_path: String,
    dep_line: usize,
    dep_line_span: (usize, usize),
}

struct RawPackage {
    name: String,
    version: Option<String>,
    is_root: bool,
    allowed: AllowedCaps,
    dep_alias: Option<String>,
    dep_path: Option<String>,
    manifest_path: Option<String>,
    dep_line: Option<usize>,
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

struct ReadManifest {
    manifest: Option<Manifest>,
    raw: Option<String>,
    label: Option<String>,
    pkg_name: String,
}

struct StdinOverride {
    file_name: String,
    label: String,
    content: String,
}

struct WorkspaceLoader {
    short_mode: bool,
    stdin_override: Option<StdinOverride>,
    visiting: Vec<(PathBuf, String)>,
    visited: HashMap<PathBuf, String>,
    claimed_names: HashMap<String, PathBuf>,
    all_files: Vec<(String, String)>,
    manifest_raws: Vec<String>,
    raw_pkgs: Vec<RawPackage>,
    root_manifest: Option<Manifest>,
}

impl WorkspaceLoader {
    fn new(short_mode: bool, stdin_override: Option<StdinOverride>) -> Self {
        Self {
            short_mode,
            stdin_override,
            visiting: Vec::new(),
            visited: HashMap::new(),
            claimed_names: HashMap::new(),
            all_files: Vec::new(),
            manifest_raws: Vec::new(),
            raw_pkgs: Vec::new(),
            root_manifest: None,
        }
    }

    fn load_pkg(
        &mut self,
        dir: &Path,
        is_root: bool,
        include_test_deps: bool,
        granted: AllowedCaps,
        parent_decl: Option<&ParentDepDecl>,
    ) -> Result<String, LoadError> {
        let dir_label = normalize_display_path(dir);
        let canon = fs::canonicalize(dir).map_err(|e| {
            LoadError::Message(format!("cannot access directory `{dir_label}`: {e}"))
        })?;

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
            return Err(LoadError::Message(format!(
                "dependency cycle detected: {}",
                chain.join(" -> ")
            )));
        }

        let fallback = parent_decl.map(|d| d.dep_alias.as_str());
        let rm = self.read_pkg_manifest(dir, fallback, is_root)?;
        let (manifest, manifest_raw, manifest_label, pkg_name) =
            (rm.manifest, rm.raw, rm.label, rm.pkg_name);
        if let Some(prev) = self.claimed_names.get(&pkg_name)
            && prev != &canon
        {
            return Err(LoadError::Message(format!(
                "duplicate package name `{pkg_name}` at `{}` and `{}`",
                normalize_display_path(prev),
                normalize_display_path(&canon),
            )));
        }

        self.visiting.push((canon.clone(), pkg_name.clone()));

        let loaded_deps = if let (Some(m), Some(raw), Some(m_label)) = (
            manifest.as_ref(),
            manifest_raw.as_deref(),
            manifest_label.as_deref(),
        ) {
            self.load_pkg_deps(
                dir,
                m,
                m_label,
                raw,
                &pkg_name,
                is_root,
                include_test_deps,
                granted,
                parent_decl,
            )?
        } else {
            LoadedDeps::default()
        };

        let file_start = self.all_files.len();
        let override_ref = if is_root {
            self.stdin_override.as_ref()
        } else {
            None
        };
        collect_folder_pk_files(dir, override_ref, &mut self.all_files)?;
        let file_end = self.all_files.len();

        let content_hash = hash_pkg_files(
            manifest_raw.as_deref(),
            &self.all_files[file_start..file_end],
        );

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
            dep_alias: parent_decl.map(|d| d.dep_alias.clone()),
            dep_path: parent_decl.map(|d| d.dep_raw_path.clone()),
            manifest_path: parent_decl.map(|d| d.manifest_path.clone()),
            dep_line: parent_decl.map(|d| d.dep_line),
            deps: loaded_deps.deps,
            test_deps: loaded_deps.test_deps,
            file_range: (file_start, file_end),
            content_hash,
        });
        Ok(pkg_name)
    }

    #[allow(clippy::too_many_arguments)]
    fn load_pkg_deps(
        &mut self,
        dir: &Path,
        m: &Manifest,
        manifest_label: &str,
        manifest_raw: &str,
        pkg_name: &str,
        is_root: bool,
        include_test_deps: bool,
        granted: AllowedCaps,
        parent_decl: Option<&ParentDepDecl>,
    ) -> Result<LoadedDeps, LoadError> {
        validate_dep_paths(dir, m, manifest_label, manifest_raw, self.short_mode)?;
        let mut dep_map = HashMap::new();
        for (child_alias, spec) in &m.deps {
            let child_allowed = allow_set_to_caps(&spec.allow);
            if !is_root {
                check_transitive_grant(
                    pkg_name,
                    child_alias,
                    granted,
                    &spec.allow,
                    parent_decl,
                    manifest_label,
                    manifest_raw,
                    spec.line_span,
                    self.short_mode,
                )?;
            }
            let child_decl = ParentDepDecl {
                manifest_path: manifest_label.to_string(),
                manifest_src: manifest_raw.to_string(),
                dep_alias: child_alias.clone(),
                dep_raw_path: spec.raw_path.clone(),
                dep_line: spec.line,
                dep_line_span: spec.line_span,
            };
            let dep_dir = dir.join(&spec.path);
            let canonical_dep =
                self.load_pkg(&dep_dir, false, false, child_allowed, Some(&child_decl))?;
            dep_map.insert(child_alias.clone(), canonical_dep);
        }
        let mut test_dep_map = HashMap::new();
        if is_root {
            for (child_alias, spec) in &m.test_deps {
                if include_test_deps {
                    let child_allowed = allow_set_to_caps(&spec.allow);
                    let child_decl = ParentDepDecl {
                        manifest_path: manifest_label.to_string(),
                        manifest_src: manifest_raw.to_string(),
                        dep_alias: child_alias.clone(),
                        dep_raw_path: spec.raw_path.clone(),
                        dep_line: spec.line,
                        dep_line_span: spec.line_span,
                    };
                    let dep_dir = dir.join(&spec.path);
                    let canonical_dep =
                        self.load_pkg(&dep_dir, false, false, child_allowed, Some(&child_decl))?;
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
    ) -> Result<ReadManifest, LoadError> {
        let manifest_path = dir.join("package.toml");
        if manifest_path.is_file() {
            let manifest_label = normalize_display_path(&manifest_path);
            let raw = fs::read_to_string(&manifest_path)
                .map_err(|e| LoadError::Message(format!("cannot read `{manifest_label}`: {e}")))?;
            let m = proto_pkg::parse_manifest(&manifest_label, &raw).map_err(|e| {
                LoadError::Diagnostic(render_manifest_error(
                    &manifest_label,
                    &raw,
                    &e,
                    self.short_mode,
                ))
            })?;
            let name = m.package.name.clone();
            self.manifest_raws.push(raw.clone());
            return Ok(ReadManifest {
                manifest: Some(m),
                raw: Some(raw),
                label: Some(manifest_label),
                pkg_name: name,
            });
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
        Ok(ReadManifest {
            manifest: None,
            raw: None,
            label: None,
            pkg_name: name,
        })
    }
}

fn hash_pkg_files(manifest_raw: Option<&str>, files: &[(String, String)]) -> String {
    let mut hash_chunks: Vec<(&str, &str)> = Vec::new();
    if let Some(raw) = manifest_raw {
        hash_chunks.push(("package.toml", raw));
    }
    for (fname, content) in files {
        let short = Path::new(fname)
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or(fname.as_str());
        hash_chunks.push((short, content.as_str()));
    }
    hash_package_content(&hash_chunks)
}

fn load_workspace_from_dir(
    dir: &Path,
    include_test_deps: bool,
    short_mode: bool,
    stdin_override: Option<StdinOverride>,
) -> Result<LoadedTarget, LoadError> {
    let mut loader = WorkspaceLoader::new(short_mode, stdin_override);
    let root_name = loader.load_pkg(dir, true, include_test_deps, AllowedCaps::all(), None)?;

    let mut source_map = SourceMap::from_files(loader.all_files);
    let user_file_count = source_map.entries().len();
    let mut ast_files: Vec<SourceFile> = Vec::with_capacity(user_file_count);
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
            path: if rp.is_root {
                None
            } else {
                rp.dep_path.clone()
            },
            content_hash: rp.content_hash,
        });
        packages.push(PackageInput {
            name: Some(rp.name),
            is_root: rp.is_root,
            allowed: rp.allowed,
            dep_alias: rp.dep_alias,
            dep_path: rp.dep_path,
            manifest_path: rp.manifest_path,
            dep_line: rp.dep_line,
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
    let std_offsets = append_std_files(&mut source_map);

    Ok(LoadedTarget {
        display_name: root_name,
        target_file_label: None,
        root_dir: Some(dir.to_path_buf()),
        manifest: loader.root_manifest,
        cache_fingerprint: fingerprint,
        source_map,
        user_file_count,
        std_offsets,
        packages,
        lock_meta,
        parse_errors,
    })
}

fn collect_folder_pk_files(
    dir: &Path,
    stdin_override: Option<&StdinOverride>,
    out: &mut Vec<(String, String)>,
) -> Result<(), LoadError> {
    let dir_label = normalize_display_path(dir);
    let mut pk_entries: Vec<(String, Option<PathBuf>)> = Vec::new();
    let entries = fs::read_dir(dir)
        .map_err(|e| LoadError::Message(format!("cannot read directory `{dir_label}`: {e}")))?;
    for entry in entries {
        let entry = entry
            .map_err(|e| LoadError::Message(format!("cannot read directory `{dir_label}`: {e}")))?;
        let p = entry.path();
        if p.is_file()
            && p.extension().and_then(|e| e.to_str()) == Some("pk")
            && let Some(fname) = p.file_name().and_then(|s| s.to_str())
        {
            pk_entries.push((fname.to_string(), Some(p)));
        }
    }
    if let Some(ov) = stdin_override
        && !pk_entries.iter().any(|(name, _)| name == &ov.file_name)
    {
        pk_entries.push((ov.file_name.clone(), None));
    }
    pk_entries.sort_by(|a, b| a.0.cmp(&b.0));
    if pk_entries.is_empty() {
        return Err(LoadError::Message(format!(
            "no `.pk` files found in `{dir_label}`"
        )));
    }
    for (fname, path_opt) in &pk_entries {
        if let Some(ov) = stdin_override
            && fname == &ov.file_name
        {
            out.push((ov.label.clone(), ov.content.clone()));
            continue;
        }
        let p = path_opt
            .as_ref()
            .expect("non-overridden entry always has a disk path");
        let label = normalize_display_path(p);
        let content = fs::read_to_string(p)
            .map_err(|e| LoadError::Message(format!("cannot read `{label}`: {e}")))?;
        out.push((label, content));
    }
    Ok(())
}

fn allow_set_to_caps(set: &BTreeSet<AllowCap>) -> AllowedCaps {
    AllowedCaps {
        fs: set.contains(&AllowCap::Fs),
        net: set.contains(&AllowCap::Net),
        proc: set.contains(&AllowCap::Proc),
        vars: set.contains(&AllowCap::Vars),
    }
}

fn caps_to_allow_set(caps: AllowedCaps) -> BTreeSet<AllowCap> {
    let mut set = BTreeSet::new();
    if caps.fs {
        set.insert(AllowCap::Fs);
    }
    if caps.net {
        set.insert(AllowCap::Net);
    }
    if caps.proc {
        set.insert(AllowCap::Proc);
    }
    if caps.vars {
        set.insert(AllowCap::Vars);
    }
    set
}

fn render_manifest_diag(
    file_label: &str,
    source: &str,
    diag: &SyntaxError,
    short_mode: bool,
) -> String {
    if short_mode {
        proto_syntax::render_error_short(file_label, source, diag)
    } else {
        proto_syntax::render_error(file_label, source, diag)
    }
}

fn render_manifest_error(
    file_label: &str,
    source: &str,
    err: &ManifestError,
    short_mode: bool,
) -> String {
    let mut diag = SyntaxError::new(err.message.clone(), Span::new(err.span.0, err.span.1));
    if let Some((fspan, repl)) = err.code_fix() {
        diag = diag.with_code_fix(Span::new(fspan.0, fspan.1), repl);
    }
    if let Some(hint) = &err.hint {
        diag = diag.with_hint(hint.clone());
    }
    render_manifest_diag(file_label, source, &diag, short_mode)
}

#[allow(clippy::too_many_arguments)]
fn check_transitive_grant(
    parent_name: &str,
    child_alias: &str,
    parent_allowed: AllowedCaps,
    child_allow: &BTreeSet<AllowCap>,
    parent_decl: Option<&ParentDepDecl>,
    child_manifest_label: &str,
    child_manifest_src: &str,
    child_line_span: (usize, usize),
    short_mode: bool,
) -> Result<(), LoadError> {
    for &cap in child_allow {
        let held = match cap {
            AllowCap::Fs => parent_allowed.fs,
            AllowCap::Net => parent_allowed.net,
            AllowCap::Proc => parent_allowed.proc,
            AllowCap::Vars => parent_allowed.vars,
        };
        if !held {
            let cap_name = cap.as_str();
            let msg = format!(
                "package `{parent_name}` cannot grant `{cap_name}` to `{child_alias}`: `{parent_name}` is not allowed `{cap_name}`"
            );
            if let Some(pdecl) = parent_decl {
                let mut new_caps = caps_to_allow_set(parent_allowed);
                new_caps.insert(cap);
                let fix_line = format_dep_line(&pdecl.dep_alias, &pdecl.dep_raw_path, &new_caps);
                let span = Span::new(pdecl.dep_line_span.0, pdecl.dep_line_span.1);
                let diag = SyntaxError::new(msg, span).with_code_fix(span, fix_line);
                return Err(LoadError::Diagnostic(render_manifest_diag(
                    &pdecl.manifest_path,
                    &pdecl.manifest_src,
                    &diag,
                    short_mode,
                )));
            }
            let span = Span::new(child_line_span.0, child_line_span.1);
            let diag = SyntaxError::new(msg, span);
            return Err(LoadError::Diagnostic(render_manifest_diag(
                child_manifest_label,
                child_manifest_src,
                &diag,
                short_mode,
            )));
        }
    }
    Ok(())
}

fn validate_dep_paths(
    base_dir: &Path,
    manifest: &Manifest,
    manifest_label: &str,
    manifest_raw: &str,
    short_mode: bool,
) -> Result<(), LoadError> {
    for (section, map) in [("deps", &manifest.deps), ("test-deps", &manifest.test_deps)] {
        for (name, spec) in map {
            let resolved = base_dir.join(&spec.path);
            if !resolved.is_dir() {
                let span_pair = find_quoted_str(manifest_raw, spec.line_span, &spec.raw_path)
                    .unwrap_or(spec.line_span);
                let mut diag = SyntaxError::new(
                    format!(
                        "`[{section}].{name}` path `{}` does not exist or is not a directory",
                        spec.raw_path
                    ),
                    Span::new(span_pair.0, span_pair.1),
                );
                let default_rel = format!("../{name}");
                if spec.raw_path != default_rel {
                    diag = diag.with_code_fix(
                        Span::new(spec.line_span.0, spec.line_span.1),
                        format_dep_line(name, &default_rel, &spec.allow),
                    );
                }
                diag = diag.with_hint(format!(
                    "check that the path exists relative to `{manifest_label}`"
                ));
                return Err(LoadError::Diagnostic(render_manifest_diag(
                    manifest_label,
                    manifest_raw,
                    &diag,
                    short_mode,
                )));
            }
        }
    }
    Ok(())
}
