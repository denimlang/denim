//! Loading single-file targets or multi-package workspaces into a unified `SourceMap`.

use std::collections::{BTreeSet, HashMap};
use std::fs;
use std::path::{Component, Path, PathBuf};

use denim_pkg::{
    AllowCap, Manifest, ManifestError, Targets, find_quoted_str, format_dep_line,
    hash_package_content,
};
use denim_sema::{AllowedCaps, IntWidth, ListedOs, PackageInput, StdPkg};
use denim_syntax::ast::SourceFile;
use denim_syntax::{SourceMap, Span, SyntaxError};

use crate::c_pkg::{self, CInputs, CPackage, CSource, RawC};
use crate::platform::Platform;

/// Metadata collected per package for generating `package.lock`.
#[derive(Debug, Clone)]
pub(crate) struct LockPkgMeta {
    pub name: String,
    pub version: Option<String>,
    pub path: Option<String>,
    pub content_hash: String,
}

/// Lightweight manifest-graph identity for verifying an existing `package.lock` against `package.toml`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct ExpectedLockPkg {
    pub name: String,
    pub version: Option<String>,
    pub path: Option<String>,
}

/// Structured manifest/package diagnostic preserved for both plain-text and JSON output.
pub(crate) struct StructuredLoadError {
    pub file: String,
    pub source: String,
    pub diag: SyntaxError,
    pub short_mode: bool,
}

/// Error returned when loading a target or workspace.
pub(crate) enum LoadError {
    /// Structured diagnostic against a specific file and source text (e.g. `package.toml`).
    Structured(Box<StructuredLoadError>),
    /// No `package.toml` found when searching upward from cwd.
    NoPackage { cmd: String },
    /// Plain CLI / I/O error (printed with `denim <cmd>:` prefix).
    Message { file: Option<String>, msg: String },
    /// Command-prefixed error with a `fix │` line (rendered in the usual layout).
    FixMessage {
        file: Option<String>,
        headline: String,
        fix: String,
    },
}

impl LoadError {
    pub(crate) fn structured(
        file: String,
        source: String,
        diag: SyntaxError,
        short_mode: bool,
    ) -> Self {
        Self::Structured(Box::new(StructuredLoadError {
            file,
            source,
            diag,
            short_mode,
        }))
    }

    pub(crate) fn msg(msg: impl Into<String>) -> Self {
        Self::Message {
            file: None,
            msg: msg.into(),
        }
    }

    pub(crate) fn msg_in_file(file: impl Into<String>, msg: impl Into<String>) -> Self {
        Self::Message {
            file: Some(file.into()),
            msg: msg.into(),
        }
    }

    pub(crate) fn print(&self, cmd: &str) {
        match self {
            Self::Structured(s) => {
                eprint!(
                    "{}",
                    render_manifest_diag(&s.file, &s.source, &s.diag, s.short_mode)
                );
            }
            Self::NoPackage { cmd: subcmd } => {
                eprint!(
                    "{}",
                    format_no_package_toml(subcmd, crate::help::stderr_color())
                );
            }
            Self::Message { msg, .. } => eprintln!("{cmd}: {msg}"),
            Self::FixMessage { headline, fix, .. } => {
                eprint!(
                    "{}",
                    format_fix_message(cmd, headline, fix, crate::help::stderr_color())
                );
            }
        }
    }
}

fn format_fix_message(cmd: &str, headline: &str, fix: &str, color: bool) -> String {
    if color {
        use denim_syntax::ansi;
        format!(
            "\n{cmd}: {}{headline}{}\n  {}fix{} {}│{} {}{fix}{}\n\n",
            ansi::BOLD,
            ansi::RESET,
            ansi::GREEN,
            ansi::RESET,
            ansi::GREY,
            ansi::RESET,
            ansi::GREEN,
            ansi::RESET
        )
    } else {
        format!("\n{cmd}: {headline}\n  fix │ {fix}\n\n")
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
    pub expected_lock_pkgs: Vec<ExpectedLockPkg>,
    pub parse_errors: Vec<SyntaxError>,
    /// The C headers, libraries and files the program is built with.
    pub c: CInputs,
}

fn append_std_files(source_map: &mut SourceMap) -> Vec<(StdPkg, usize)> {
    let mut out = Vec::new();
    for pkg in StdPkg::ALL {
        for &(file_name, src) in pkg.sources() {
            out.push((pkg, source_map.push_file(file_name, src)));
        }
        for lib in pkg.c_libs() {
            out.push((pkg, source_map.push_file(lib.file_name, lib.facts)));
        }
    }
    out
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

pub(crate) fn lexical_normalize(path: &Path) -> PathBuf {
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

fn path_to_slash_string(path: &Path) -> String {
    let parts: Vec<String> = path
        .components()
        .filter_map(|c| match c {
            Component::ParentDir => Some("..".to_string()),
            Component::Normal(s) => Some(s.to_string_lossy().into_owned()),
            Component::CurDir | Component::RootDir | Component::Prefix(_) => None,
        })
        .collect();
    if parts.is_empty() {
        ".".to_string()
    } else {
        parts.join("/")
    }
}

fn abs_lexical(path: &Path) -> PathBuf {
    if path.is_absolute() {
        lexical_normalize(path)
    } else if let Ok(cwd) = std::env::current_dir() {
        lexical_normalize(&cwd.join(path))
    } else {
        lexical_normalize(path)
    }
}

/// Finds the owning package for a `.den` file: the nearest ancestor holding
/// `package.toml`, iff `path` sits under that ancestor's `src/` folder.
/// Returns `(package_root, slash_relative_path_from_root)`.
fn find_owning_package(path: &Path) -> Option<(PathBuf, String)> {
    let abs = abs_lexical(path);
    let mut cur = abs.parent()?;
    loop {
        if cur.join("package.toml").is_file() {
            let src_dir = cur.join("src");
            if abs.strip_prefix(&src_dir).is_ok() {
                let rel = abs.strip_prefix(cur).ok()?;
                return Some((cur.to_path_buf(), path_to_slash_string(rel)));
            }
            return None;
        }
        cur = cur.parent()?;
    }
}

/// Finds the package root holding the current working directory (nearest ancestor with
/// `package.toml`). If none exists, returns one diagnostic offering `denim new <name>` or a file path.
pub(crate) fn find_current_package_root(cmd: &str) -> Result<PathBuf, LoadError> {
    let cwd = std::env::current_dir()
        .map_err(|e| LoadError::msg(format!("cannot read current directory: {e}")))?;
    let abs = lexical_normalize(&cwd);
    for anc in abs.ancestors() {
        if anc.join("package.toml").is_file() {
            return Ok(anc.to_path_buf());
        }
    }
    Err(LoadError::NoPackage {
        cmd: cmd.to_string(),
    })
}

pub(crate) const NO_PACKAGE_HEADLINE: &str = "no `package.toml` found in this folder or any parent";

fn format_no_package_toml(cmd: &str, color: bool) -> String {
    if color {
        use denim_syntax::ansi;
        format!(
            "\ndenim {cmd}: {}{NO_PACKAGE_HEADLINE}{}\n  {}fix{} {}│{} {}denim new <name>{}\n   {}or{} {}│{} {}denim {cmd} <file.den>{}\n\n",
            ansi::BOLD,
            ansi::RESET,
            ansi::GREEN,
            ansi::RESET,
            ansi::GREY,
            ansi::RESET,
            ansi::GREEN,
            ansi::RESET,
            ansi::GREEN,
            ansi::RESET,
            ansi::GREY,
            ansi::RESET,
            ansi::GREEN,
            ansi::RESET
        )
    } else {
        format!(
            "\ndenim {cmd}: {NO_PACKAGE_HEADLINE}\n  fix │ denim new <name>\n   or │ denim {cmd} <file.den>\n\n"
        )
    }
}

fn find_enclosing_package_dir(dir: &Path) -> Option<PathBuf> {
    if dir.join("package.toml").is_file() {
        return Some(dir.to_path_buf());
    }
    let abs = abs_lexical(dir);
    for anc in abs.ancestors().skip(1) {
        if anc.join("package.toml").is_file() {
            return Some(anc.to_path_buf());
        }
    }
    None
}

/// Validates a package's fixed folders and returns all `src/**/*.den` paths in deterministic
/// `/`-separated relative order (used by `denim fmt` and `denim fix`).
pub(crate) fn collect_pkg_src_pk_paths(dir: &Path) -> Result<Vec<PathBuf>, LoadError> {
    let resolved = find_enclosing_package_dir(dir).unwrap_or_else(|| dir.to_path_buf());
    let dir = resolved.as_path();
    if !dir.join("package.toml").is_file() {
        let dir_label = normalize_display_path(dir);
        let manifest_label = normalize_display_path(&dir.join("package.toml"));
        return Err(LoadError::msg_in_file(
            manifest_label,
            format!(
                "no `package.toml` found in `{dir_label}` (run `denim new <dir>` to create a package, or pass a single `.den` file)"
            ),
        ));
    }
    validate_root_files(dir)?;
    let facts_dir = dir.join("facts");
    if facts_dir.is_dir() && !facts_dir.is_symlink() {
        validate_facts_dir(dir, &facts_dir)?;
    }
    let c_dir = dir.join("c");
    if c_dir.is_dir() && !c_dir.is_symlink() {
        validate_c_dir(dir, &c_dir)?;
    }
    let src_dir = dir.join("src");
    let mut pk_entries: Vec<(String, Option<PathBuf>)> = Vec::new();
    if src_dir.is_dir() && !src_dir.is_symlink() {
        walk_src_dir(dir, &src_dir, &mut pk_entries)?;
    }
    pk_entries.sort_by(|a, b| a.0.cmp(&b.0));
    if pk_entries.is_empty() {
        let src_label = normalize_display_path(&src_dir);
        return Err(LoadError::msg_in_file(
            src_label.clone(),
            format!("no `.den` files found in `{src_label}`"),
        ));
    }
    Ok(pk_entries.into_iter().filter_map(|(_, p)| p).collect())
}

/// Loads `path` as either a single `.den` file or a fixed-folder package (plus its `[deps]`).
/// A `.den` file belongs to the nearest ancestor holding `package.toml` when it sits under `src/`.
pub(crate) fn load_target(path: &Path, short_mode: bool) -> Result<LoadedTarget, LoadError> {
    load_target_inner(path, false, short_mode)
}

/// Loads `path` for `denim test` or `denim update`, also including `[test-deps]` declared in the
/// root `package.toml`.
pub(crate) fn load_target_for_tests(
    path: &Path,
    short_mode: bool,
) -> Result<LoadedTarget, LoadError> {
    load_target_inner(path, true, short_mode)
}

/// Loads `path` using `stdin_source` as its file contents (without reading `path` from disk).
/// Uses the same nearest-`package.toml` + `src/` ownership rule as `load_target`.
pub(crate) fn load_target_with_stdin(
    path: &Path,
    stdin_source: String,
    short_mode: bool,
) -> Result<LoadedTarget, LoadError> {
    if path.is_dir() {
        let dir_label = normalize_display_path(path);
        return Err(LoadError::msg_in_file(
            dir_label.clone(),
            format!("`--stdin` requires a file path, not directory `{dir_label}`"),
        ));
    }
    let file_label = normalize_display_path(path);
    if let Some((pkg_root, rel_path)) = find_owning_package(path) {
        let mut loaded = load_workspace_from_dir(
            &pkg_root,
            false,
            short_mode,
            Some(StdinOverride {
                rel_path,
                label: file_label.clone(),
                content: stdin_source,
            }),
        )?;
        loaded.target_file_label = Some(file_label);
        return Ok(loaded);
    }
    Ok(load_single_file_from_source(path, file_label, stdin_source))
}

/// Loads source text read from stdin without requiring a path on disk.
pub(crate) fn load_stdin_only(stdin_source: String) -> LoadedTarget {
    load_single_file_from_source(Path::new("<stdin>"), "<stdin>".to_string(), stdin_source)
}

fn load_target_inner(
    path: &Path,
    include_test_deps: bool,
    short_mode: bool,
) -> Result<LoadedTarget, LoadError> {
    if path.is_dir() {
        let pkg_dir = find_enclosing_package_dir(path).unwrap_or_else(|| path.to_path_buf());
        let mut loaded = load_workspace_from_dir(&pkg_dir, include_test_deps, short_mode, None)?;
        loaded.target_file_label = Some(normalize_display_path(&pkg_dir));
        return Ok(loaded);
    }
    if let Some((pkg_root, _)) = find_owning_package(path) {
        let mut loaded = load_workspace_from_dir(&pkg_root, include_test_deps, short_mode, None)?;
        loaded.target_file_label = Some(normalize_display_path(path));
        return Ok(loaded);
    }
    load_single_file(path)
}

fn load_single_file(path: &Path) -> Result<LoadedTarget, LoadError> {
    let file_label = normalize_display_path(path);
    let source = fs::read_to_string(path).map_err(|e| {
        LoadError::msg_in_file(&file_label, format!("cannot read `{file_label}`: {e}"))
    })?;
    Ok(load_single_file_from_source(path, file_label, source))
}

fn load_single_file_from_source(path: &Path, file_label: String, source: String) -> LoadedTarget {
    let display_name = path
        .file_name()
        .and_then(|s| s.to_str())
        .map_or_else(|| file_label.clone(), ToString::to_string);
    let parsed = denim_syntax::parse_with_offset(&source, 0);
    let cache_fingerprint = source.clone();
    let mut source_map = SourceMap::single(file_label.clone(), source);
    let std_offsets = append_std_files(&mut source_map);
    let pkg = PackageInput {
        name: None,
        is_root: true,
        int_width: IntWidth::Portable32Or64,
        listed_os: ListedOs::ALL,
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
        expected_lock_pkgs: Vec::new(),
        parse_errors: parsed.errors,
        c: CInputs::default(),
    }
}

/// Where a dependency was declared in its parent `package.toml` (for diagnostics and fixes).
#[derive(Debug, Clone)]
struct ParentDepDecl {
    manifest_path: String,
    manifest_src: String,
    dep_alias: String,
    dep_raw_path: String,
    dep_line: usize,
    dep_line_span: (usize, usize),
    parent_targets: Targets,
}

struct RawPackage {
    name: String,
    version: Option<String>,
    is_root: bool,
    targets: Targets,
    allowed: AllowedCaps,
    dep_alias: Option<String>,
    dep_path: Option<String>,
    lock_rel_path: Option<String>,
    manifest_path: Option<String>,
    dep_line: Option<usize>,
    deps: HashMap<String, String>,
    test_deps: HashMap<String, String>,
    file_range: (usize, usize),
    content_hash: String,
    c: RawC,
    /// Where each C package's facts file is in `all_files`, in the order of `c.libs`.
    facts_files: Vec<usize>,
}

#[derive(Default)]
struct LoadedDeps {
    deps: HashMap<String, String>,
    test_deps: HashMap<String, String>,
}

struct ReadManifest {
    manifest: Manifest,
    raw: String,
    label: String,
    pkg_name: String,
}

struct StdinOverride {
    /// `/`-separated path relative to package root (e.g. `src/sub/foo.den`).
    rel_path: String,
    label: String,
    content: String,
}

struct WorkspaceLoader {
    short_mode: bool,
    stdin_override: Option<StdinOverride>,
    root_canon: Option<PathBuf>,
    visiting: Vec<(PathBuf, String)>,
    visited: HashMap<PathBuf, (String, Targets)>,
    claimed_names: HashMap<String, PathBuf>,
    all_files: Vec<(String, String)>,
    manifest_raws: Vec<String>,
    raw_pkgs: Vec<RawPackage>,
    expected_lock_pkgs: BTreeSet<ExpectedLockPkg>,
    manifest_visited: HashMap<PathBuf, (String, Targets)>,
    root_manifest: Option<Manifest>,
}

impl WorkspaceLoader {
    fn new(short_mode: bool, stdin_override: Option<StdinOverride>) -> Self {
        Self {
            short_mode,
            stdin_override,
            root_canon: None,
            visiting: Vec::new(),
            visited: HashMap::new(),
            claimed_names: HashMap::new(),
            all_files: Vec::new(),
            manifest_raws: Vec::new(),
            raw_pkgs: Vec::new(),
            expected_lock_pkgs: BTreeSet::new(),
            manifest_visited: HashMap::new(),
            root_manifest: None,
        }
    }

    /// A dependency has to support every system and CPU its parent does, and a parent of a
    /// 64-bit package has to be one itself.
    fn check_dep_target_compat(
        &self,
        parent_decl: Option<&ParentDepDecl>,
        child_name: &str,
        child: &Targets,
    ) -> Result<(), LoadError> {
        let Some(decl) = parent_decl else {
            return Ok(());
        };
        let parent = &decl.parent_targets;
        let (message, fix) = if let Some(missing) = child.missing_for(parent) {
            (
                format!("package supports `{missing}`, which dependency `{child_name}` does not"),
                format!(
                    "`{child_name}` has `targets = {}`; narrow `[package].targets` to match or remove the dependency",
                    child.listed()
                ),
            )
        } else if child.pins_64_bit() && !parent.pins_64_bit() {
            (
                format!("portable package cannot depend on 64-bit package `{child_name}`"),
                "add `targets = [\"64-bit\"]` under `[package]` or remove the dependency"
                    .to_string(),
            )
        } else {
            return Ok(());
        };
        let span = Span::new(decl.dep_line_span.0, decl.dep_line_span.1);
        Err(LoadError::structured(
            decl.manifest_path.clone(),
            decl.manifest_src.clone(),
            SyntaxError::new(message, span).with_fix(fix),
            self.short_mode,
        ))
    }

    fn rel_path_from_root(&self, canon: &Path) -> Option<String> {
        let root = self.root_canon.as_ref()?;
        Some(path_to_slash_string(&relative_between(root, canon)))
    }

    fn check_duplicate_pkg_name(
        &self,
        pkg_name: &str,
        canon: &Path,
        manifest_label: &str,
    ) -> Result<(), LoadError> {
        if let Some(prev) = self.claimed_names.get(pkg_name)
            && prev != canon
        {
            return Err(LoadError::msg_in_file(
                manifest_label,
                format!(
                    "duplicate package name `{pkg_name}` at `{}` and `{}`",
                    normalize_display_path(prev),
                    normalize_display_path(canon),
                ),
            ));
        }
        Ok(())
    }

    fn cycle_error(
        &self,
        pos: usize,
        dir: &Path,
        parent_decl: Option<&ParentDepDecl>,
    ) -> LoadError {
        let mut chain: Vec<&str> = self.visiting[pos..]
            .iter()
            .map(|(_, n)| n.as_str())
            .collect();
        chain.push(&self.visiting[pos].1);
        let file = parent_decl
            .map(|d| d.manifest_path.clone())
            .unwrap_or_else(|| normalize_display_path(&dir.join("package.toml")));
        LoadError::msg_in_file(
            file,
            format!("dependency cycle detected: {}", chain.join(" -> ")),
        )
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
            LoadError::msg_in_file(
                &dir_label,
                format!("cannot access directory `{dir_label}`: {e}"),
            )
        })?;
        if is_root {
            self.root_canon = Some(canon.clone());
        }

        if let Some((name, child_targets)) = self.visited.get(&canon) {
            let name = name.clone();
            self.check_dep_target_compat(parent_decl, &name, child_targets)?;
            if let Some(rp) = self.raw_pkgs.iter_mut().find(|p| p.name == name) {
                rp.allowed = rp.allowed.intersect(granted);
            }
            return Ok(name);
        }
        if let Some(pos) = self.visiting.iter().position(|(p, _)| p == &canon) {
            return Err(self.cycle_error(pos, dir, parent_decl));
        }

        let rm = self.read_pkg_manifest(dir, is_root, parent_decl)?;
        let (manifest, manifest_raw, manifest_label, pkg_name) =
            (rm.manifest, rm.raw, rm.label, rm.pkg_name);
        let targets = manifest.package.targets.clone();
        self.check_dep_target_compat(parent_decl, &pkg_name, &targets)?;
        self.check_duplicate_pkg_name(&pkg_name, &canon, &manifest_label)?;

        self.visiting.push((canon.clone(), pkg_name.clone()));

        let loaded_deps = self.load_pkg_deps(
            dir,
            &manifest,
            &manifest_label,
            &manifest_raw,
            &pkg_name,
            is_root,
            include_test_deps,
            granted,
            parent_decl,
        )?;

        let file_start = self.all_files.len();
        let override_ref = if is_root {
            self.stdin_override.as_ref()
        } else {
            None
        };
        let rel_files = collect_package_files(dir, override_ref, &mut self.all_files)?;
        let file_end = self.all_files.len();

        let c = c_pkg::read_c_inputs(dir, &manifest)?;
        let mut facts_files = Vec::with_capacity(c.libs.len());
        for lib in &c.libs {
            facts_files.push(self.all_files.len());
            self.all_files
                .push((lib.facts_label.clone(), lib.facts.clone()));
        }

        let mut hashed_names = rel_files.clone();
        let mut hashed_files = self.all_files[file_start..file_end].to_vec();
        for (name, content) in c
            .libs
            .iter()
            .map(|l| (format!("facts/{}.facts", l.lib), &l.facts))
            .chain(c.c_files.iter().map(|(n, c)| (n.clone(), c)))
        {
            hashed_names.push(name.clone());
            hashed_files.push((name, content.clone()));
        }
        let content_hash = hash_pkg_files(&manifest_raw, &hashed_names, &hashed_files);

        let lock_rel_path = if is_root {
            None
        } else {
            self.rel_path_from_root(&canon)
        };
        let version = Some(manifest.package.version.clone());
        self.expected_lock_pkgs.insert(ExpectedLockPkg {
            name: pkg_name.clone(),
            version: version.clone(),
            path: lock_rel_path.clone(),
        });
        self.manifest_visited
            .insert(canon.clone(), (pkg_name.clone(), targets.clone()));

        self.visiting.pop();
        self.visited
            .insert(canon.clone(), (pkg_name.clone(), targets.clone()));
        self.claimed_names.insert(pkg_name.clone(), canon);
        if is_root {
            self.root_manifest = Some(manifest);
        }
        self.raw_pkgs.push(RawPackage {
            name: pkg_name.clone(),
            version,
            is_root,
            targets,
            allowed: granted,
            dep_alias: parent_decl.map(|d| d.dep_alias.clone()),
            dep_path: parent_decl.map(|d| d.dep_raw_path.clone()),
            lock_rel_path,
            manifest_path: parent_decl.map(|d| d.manifest_path.clone()),
            dep_line: parent_decl.map(|d| d.dep_line),
            deps: loaded_deps.deps,
            test_deps: loaded_deps.test_deps,
            file_range: (file_start, file_end),
            content_hash,
            c,
            facts_files,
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
                parent_targets: m.package.targets.clone(),
            };
            let dep_dir = dir.join(&spec.path);
            let canonical_dep =
                self.load_pkg(&dep_dir, false, false, child_allowed, Some(&child_decl))?;
            dep_map.insert(child_alias.clone(), canonical_dep);
        }
        let mut test_dep_map = HashMap::new();
        if is_root {
            for (child_alias, spec) in &m.test_deps {
                let child_decl = ParentDepDecl {
                    manifest_path: manifest_label.to_string(),
                    manifest_src: manifest_raw.to_string(),
                    dep_alias: child_alias.clone(),
                    dep_raw_path: spec.raw_path.clone(),
                    dep_line: spec.line,
                    dep_line_span: spec.line_span,
                    parent_targets: m.package.targets.clone(),
                };
                let dep_dir = dir.join(&spec.path);
                if include_test_deps {
                    let child_allowed = allow_set_to_caps(&spec.allow);
                    let canonical_dep =
                        self.load_pkg(&dep_dir, false, false, child_allowed, Some(&child_decl))?;
                    test_dep_map.insert(child_alias.clone(), canonical_dep);
                } else {
                    self.collect_manifest_only_dep(&dep_dir, &child_decl)?;
                    test_dep_map.insert(child_alias.clone(), child_alias.clone());
                }
            }
        }
        Ok(LoadedDeps {
            deps: dep_map,
            test_deps: test_dep_map,
        })
    }

    /// Walks `[test-deps]` manifests during non-test builds so `expected_lock_pkgs` matches
    /// `package.lock` without parsing or compiling test-only dependencies.
    fn collect_manifest_only_dep(
        &mut self,
        dir: &Path,
        parent_decl: &ParentDepDecl,
    ) -> Result<(), LoadError> {
        let dir_label = normalize_display_path(dir);
        let canon = fs::canonicalize(dir).map_err(|e| {
            LoadError::msg_in_file(
                &dir_label,
                format!("cannot access directory `{dir_label}`: {e}"),
            )
        })?;
        if let Some((name, child_targets)) = self.manifest_visited.get(&canon) {
            let name = name.clone();
            self.check_dep_target_compat(Some(parent_decl), &name, child_targets)?;
            return Ok(());
        }
        let rm = self.read_pkg_manifest(dir, false, Some(parent_decl))?;
        let child_targets = rm.manifest.package.targets.clone();
        self.check_dep_target_compat(Some(parent_decl), &rm.pkg_name, &child_targets)?;
        self.manifest_visited
            .insert(canon.clone(), (rm.pkg_name.clone(), child_targets.clone()));
        let lock_rel_path = self.rel_path_from_root(&canon);
        self.expected_lock_pkgs.insert(ExpectedLockPkg {
            name: rm.pkg_name,
            version: Some(rm.manifest.package.version.clone()),
            path: lock_rel_path,
        });
        validate_dep_paths(dir, &rm.manifest, &rm.label, &rm.raw, self.short_mode)?;
        for (alias, spec) in &rm.manifest.deps {
            let child_decl = ParentDepDecl {
                manifest_path: rm.label.clone(),
                manifest_src: rm.raw.clone(),
                dep_alias: alias.clone(),
                dep_raw_path: spec.raw_path.clone(),
                dep_line: spec.line,
                dep_line_span: spec.line_span,
                parent_targets: child_targets.clone(),
            };
            self.collect_manifest_only_dep(&dir.join(&spec.path), &child_decl)?;
        }
        Ok(())
    }

    fn read_pkg_manifest(
        &mut self,
        dir: &Path,
        is_root: bool,
        parent_decl: Option<&ParentDepDecl>,
    ) -> Result<ReadManifest, LoadError> {
        let manifest_path = dir.join("package.toml");
        let manifest_label = normalize_display_path(&manifest_path);
        if !manifest_path.is_file() {
            let dir_label = normalize_display_path(dir);
            if let Some(decl) = parent_decl {
                let span = Span::new(decl.dep_line_span.0, decl.dep_line_span.1);
                let diag = SyntaxError::new(
                    format!(
                        "dependency `{}` at `{dir_label}` has no `package.toml`",
                        decl.dep_alias
                    ),
                    span,
                );
                return Err(LoadError::structured(
                    decl.manifest_path.clone(),
                    decl.manifest_src.clone(),
                    diag,
                    self.short_mode,
                ));
            }
            if is_root {
                return Err(LoadError::msg_in_file(
                    manifest_label,
                    format!(
                        "no `package.toml` found in `{dir_label}` (run `denim new <dir>` to create a package, or pass a single `.den` file)"
                    ),
                ));
            }
            return Err(LoadError::msg_in_file(
                manifest_label,
                format!("no `package.toml` found in `{dir_label}`"),
            ));
        }
        let raw = fs::read_to_string(&manifest_path).map_err(|e| {
            LoadError::msg_in_file(
                &manifest_label,
                format!("cannot read `{manifest_label}`: {e}"),
            )
        })?;
        let m = denim_pkg::parse_manifest(&manifest_label, &raw).map_err(|e| {
            LoadError::structured(
                manifest_label.clone(),
                raw.clone(),
                manifest_error_to_syntax_error(&e),
                self.short_mode,
            )
        })?;
        let name = m.package.name.clone();
        self.manifest_raws.push(raw.clone());
        Ok(ReadManifest {
            manifest: m,
            raw,
            label: manifest_label,
            pkg_name: name,
        })
    }
}

fn listed_os(targets: &Targets) -> ListedOs {
    ListedOs {
        windows: targets.supports_os("windows"),
        macos: targets.supports_os("macos"),
        linux: targets.supports_os("linux"),
    }
}

/// The error for building for a system or CPU that the root package's `targets` leaves out.
pub(crate) fn check_platform_listed(
    target: &LoadedTarget,
    platform: Platform,
    short_mode: bool,
) -> Result<(), String> {
    let (Some(manifest), Some(root_dir)) = (&target.manifest, &target.root_dir) else {
        return Ok(());
    };
    let targets = &manifest.package.targets;
    let (os, cpu) = (platform.os_name(), platform.cpu_name());
    let missing = if !targets.supports_os(os) {
        os
    } else if !targets.supports_cpu(cpu) {
        cpu
    } else {
        return Ok(());
    };
    let path = root_dir.join("package.toml");
    let source = fs::read_to_string(&path).unwrap_or_default();
    let line = source.find("targets").unwrap_or(0);
    let span = Span::new(line, line + "targets".len());
    let list = targets.listed();
    let diag = SyntaxError::new(
        format!("cannot build for `{missing}`: `[package].targets` is {list}"),
        span,
    )
    .with_fix(format!(
        "add `\"{missing}\"` to `targets`, or build with `--target` for a listed system and CPU"
    ));
    let label = normalize_display_path(&path);
    Err(render_manifest_diag(&label, &source, &diag, short_mode))
}

fn hash_pkg_files(manifest_raw: &str, rel_paths: &[String], files: &[(String, String)]) -> String {
    let mut hash_chunks: Vec<(&str, &str)> = Vec::with_capacity(files.len() + 1);
    hash_chunks.push(("package.toml", manifest_raw));
    for (rel, (_, content)) in rel_paths.iter().zip(files.iter()) {
        hash_chunks.push((rel.as_str(), content.as_str()));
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
        let parse = if entry.name.ends_with(".facts") {
            denim_syntax::parse_facts_with_offset
        } else {
            denim_syntax::parse_with_offset
        };
        let parsed = parse(source_map.slice_entry(entry), entry.start);
        ast_files.push(parsed.file);
        parse_errors.extend(parsed.errors);
    }

    let owners: Vec<(&str, &RawC)> = loader
        .raw_pkgs
        .iter()
        .map(|rp| (rp.name.as_str(), &rp.c))
        .collect();
    let c_names = c_pkg::c_package_names(&owners);
    let loader_c_files: Vec<(String, String)> = loader
        .raw_pkgs
        .iter()
        .flat_map(|rp| rp.c.c_files.iter().cloned())
        .collect();
    let mut c = CInputs::default();
    let mut packages = Vec::with_capacity(loader.raw_pkgs.len());
    let mut lock_meta = Vec::with_capacity(loader.raw_pkgs.len());
    for rp in loader.raw_pkgs {
        let files = ast_files[rp.file_range.0..rp.file_range.1].to_vec();
        let listed_os = listed_os(&rp.targets);
        let int_width = if rp.targets.pins_64_bit() {
            IntWidth::Pin64
        } else {
            IntWidth::Portable32Or64
        };
        // A C package is checked like a dependency of its owner, so it comes first.
        let mut deps = rp.deps;
        for (lib, &file) in rp.c.libs.iter().zip(&rp.facts_files) {
            let names = &c_names[&(rp.name.clone(), lib.lib.clone())];
            let name = names.unique.clone();
            deps.insert(lib.lib.clone(), name.clone());
            packages.push(PackageInput {
                name: Some(name.clone()),
                is_root: false,
                int_width,
                listed_os,
                // Its functions' capabilities are charged to whoever calls them.
                allowed: AllowedCaps::all(),
                dep_alias: Some(names.shown.clone()),
                dep_path: None,
                manifest_path: None,
                dep_line: None,
                deps: HashMap::new(),
                test_deps: HashMap::new(),
                files: vec![ast_files[file].clone()],
            });
            c.packages.push(CPackage {
                name,
                shown: names.shown.clone(),
                headers: lib.headers.clone(),
                libs: lib.libs.clone(),
                facts_label: lib.facts_label.clone(),
                include_dir: rp.c.include_dir.clone(),
            });
        }
        if let Some(include_dir) = &rp.c.include_dir {
            c.sources.extend(rp.c.sources.iter().map(|path| CSource {
                path: path.clone(),
                include_dir: include_dir.clone(),
            }));
        }
        lock_meta.push(LockPkgMeta {
            name: rp.name.clone(),
            version: rp.version,
            path: if rp.is_root { None } else { rp.lock_rel_path },
            content_hash: rp.content_hash,
        });
        packages.push(PackageInput {
            name: Some(rp.name),
            is_root: rp.is_root,
            int_width,
            listed_os,
            allowed: rp.allowed,
            dep_alias: rp.dep_alias,
            dep_path: rp.dep_path,
            manifest_path: rp.manifest_path,
            dep_line: rp.dep_line,
            deps,
            test_deps: rp.test_deps,
            files,
        });
    }
    lock_meta.sort_by(|a, b| {
        a.path
            .is_some()
            .cmp(&b.path.is_some())
            .then_with(|| a.name.cmp(&b.name))
            .then_with(|| a.path.cmp(&b.path))
    });

    let mut expected_lock_pkgs: Vec<ExpectedLockPkg> =
        loader.expected_lock_pkgs.into_iter().collect();
    expected_lock_pkgs.sort_by(|a, b| {
        a.path
            .is_some()
            .cmp(&b.path.is_some())
            .then_with(|| a.name.cmp(&b.name))
            .then_with(|| a.path.cmp(&b.path))
    });

    let mut fingerprint = String::new();
    for raw in &loader.manifest_raws {
        fingerprint.push_str(raw);
        fingerprint.push('\0');
    }
    fingerprint.push_str(source_map.combined());
    for (name, content) in loader_c_files {
        fingerprint.push('\0');
        fingerprint.push_str(&name);
        fingerprint.push('\0');
        fingerprint.push_str(&content);
    }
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
        expected_lock_pkgs,
        parse_errors,
        c,
    })
}

pub(crate) fn sorted_dir_entries(
    dir: &Path,
) -> Result<Vec<(String, PathBuf, fs::FileType)>, LoadError> {
    let dir_label = normalize_display_path(dir);
    let entries = fs::read_dir(dir).map_err(|e| {
        LoadError::msg_in_file(
            &dir_label,
            format!("cannot read directory `{dir_label}`: {e}"),
        )
    })?;
    let mut items = Vec::new();
    for entry in entries {
        let entry = entry.map_err(|e| {
            LoadError::msg_in_file(
                &dir_label,
                format!("cannot read directory `{dir_label}`: {e}"),
            )
        })?;
        let ft = entry.file_type().map_err(|e| {
            LoadError::msg_in_file(
                &dir_label,
                format!("cannot read directory `{dir_label}`: {e}"),
            )
        })?;
        let name = entry.file_name().to_string_lossy().into_owned();
        items.push((name, entry.path(), ft));
    }
    items.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(items)
}

pub(crate) fn is_skipped_subfolder(name: &str, path: &Path, ft: fs::FileType) -> bool {
    if ft.is_symlink() {
        return path.is_dir();
    }
    ft.is_dir() && name.starts_with('.')
}

fn misplaced_error(root: &Path, file_path: &Path, target_folder: &str) -> LoadError {
    let label = normalize_display_path(file_path);
    let file_name = file_path
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_else(|| label.clone());
    let dest = normalize_display_path(&root.join(target_folder).join(file_name));
    LoadError::FixMessage {
        file: Some(label.clone()),
        headline: format!("`{label}` belongs in `{target_folder}/`"),
        fix: format!("move it to {dest}"),
    }
}

fn misplaced_manifest_error(file_path: &Path, folder: &str) -> LoadError {
    let label = normalize_display_path(file_path);
    LoadError::FixMessage {
        file: Some(label.clone()),
        headline: format!("`{label}` cannot live inside `{folder}/`"),
        fix: "move it to its own package folder".to_string(),
    }
}

pub(crate) const EMIT_C_MARKER: &str = "/* Generated by denim --emit-c */\n";

fn is_generated_emit_c_file(path: &Path) -> bool {
    let Ok(mut file) = fs::File::open(path) else {
        return false;
    };
    use std::io::Read as _;
    let mut buf = [0u8; 64];
    let Ok(n) = file.read(&mut buf) else {
        return false;
    };
    buf[..n].starts_with(EMIT_C_MARKER.as_bytes())
}

fn validate_root_files(root: &Path) -> Result<(), LoadError> {
    for (_, path, ft) in sorted_dir_entries(root)? {
        if ft.is_dir() || (ft.is_symlink() && path.is_dir()) {
            continue;
        }
        match path.extension().and_then(|e| e.to_str()) {
            Some("den") => return Err(misplaced_error(root, &path, "src")),
            Some("facts") => return Err(misplaced_error(root, &path, "facts")),
            Some("c") if is_generated_emit_c_file(&path) => {}
            Some("c" | "h") => return Err(misplaced_error(root, &path, "c")),
            _ => {}
        }
    }
    Ok(())
}

fn walk_src_dir(
    root: &Path,
    cur: &Path,
    out_entries: &mut Vec<(String, Option<PathBuf>)>,
) -> Result<(), LoadError> {
    for (name, path, ft) in sorted_dir_entries(cur)? {
        if is_skipped_subfolder(&name, &path, ft) {
            continue;
        }
        if ft.is_dir() {
            walk_src_dir(root, &path, out_entries)?;
            continue;
        }
        if name == "package.toml" {
            return Err(misplaced_manifest_error(&path, "src"));
        }
        match path.extension().and_then(|e| e.to_str()) {
            Some("den") => {
                let rel = path.strip_prefix(root).unwrap_or(&path);
                out_entries.push((path_to_slash_string(rel), Some(path)));
            }
            Some("c") if is_generated_emit_c_file(&path) => {}
            Some("c" | "h") => return Err(misplaced_error(root, &path, "c")),
            Some("facts") => return Err(misplaced_error(root, &path, "facts")),
            _ => {}
        }
    }
    Ok(())
}

fn validate_facts_dir(root: &Path, facts_dir: &Path) -> Result<(), LoadError> {
    for (name, path, ft) in sorted_dir_entries(facts_dir)? {
        if is_skipped_subfolder(&name, &path, ft) {
            continue;
        }
        if ft.is_dir() {
            let label = normalize_display_path(&path);
            let facts_dest = normalize_display_path(facts_dir);
            return Err(LoadError::FixMessage {
                file: Some(label.clone()),
                headline: format!("`facts/` is flat; `{label}` cannot be a subfolder"),
                fix: format!("move *.facts files directly into {facts_dest}/"),
            });
        }
        if name == "package.toml" {
            return Err(misplaced_manifest_error(&path, "facts"));
        }
        match path.extension().and_then(|e| e.to_str()) {
            Some("den") => return Err(misplaced_error(root, &path, "src")),
            Some("c" | "h") => return Err(misplaced_error(root, &path, "c")),
            _ => {}
        }
    }
    Ok(())
}

fn validate_c_dir(root: &Path, cur: &Path) -> Result<(), LoadError> {
    for (name, path, ft) in sorted_dir_entries(cur)? {
        if is_skipped_subfolder(&name, &path, ft) {
            continue;
        }
        if ft.is_dir() {
            validate_c_dir(root, &path)?;
            continue;
        }
        if name == "package.toml" {
            return Err(misplaced_manifest_error(&path, "c"));
        }
        match path.extension().and_then(|e| e.to_str()) {
            Some("den") => return Err(misplaced_error(root, &path, "src")),
            Some("facts") => return Err(misplaced_error(root, &path, "facts")),
            _ => {}
        }
    }
    Ok(())
}

/// Validates fixed package folders (`src/`, `facts/`, `c/`) and collects `src/**/*.den` in
/// deterministic `/`-separated relative path order.
fn collect_package_files(
    dir: &Path,
    stdin_override: Option<&StdinOverride>,
    out: &mut Vec<(String, String)>,
) -> Result<Vec<String>, LoadError> {
    validate_root_files(dir)?;

    let facts_dir = dir.join("facts");
    if facts_dir.is_dir() && !facts_dir.is_symlink() {
        validate_facts_dir(dir, &facts_dir)?;
    }
    let c_dir = dir.join("c");
    if c_dir.is_dir() && !c_dir.is_symlink() {
        validate_c_dir(dir, &c_dir)?;
    }

    let src_dir = dir.join("src");
    let mut pk_entries: Vec<(String, Option<PathBuf>)> = Vec::new();
    if src_dir.is_dir() && !src_dir.is_symlink() {
        walk_src_dir(dir, &src_dir, &mut pk_entries)?;
    }
    if let Some(ov) = stdin_override
        && !pk_entries.iter().any(|(rel, _)| rel == &ov.rel_path)
    {
        pk_entries.push((ov.rel_path.clone(), None));
    }
    pk_entries.sort_by(|a, b| a.0.cmp(&b.0));

    if pk_entries.is_empty() {
        let src_label = normalize_display_path(&src_dir);
        return Err(LoadError::msg_in_file(
            src_label.clone(),
            format!("no `.den` files found in `{src_label}`"),
        ));
    }

    let mut rel_paths = Vec::with_capacity(pk_entries.len());
    for (rel_path, path_opt) in pk_entries {
        if let Some(ov) = stdin_override
            && rel_path == ov.rel_path
        {
            out.push((ov.label.clone(), ov.content.clone()));
            rel_paths.push(rel_path);
            continue;
        }
        let p = path_opt
            .as_ref()
            .expect("non-overridden entry always has a disk path");
        let label = normalize_display_path(p);
        let content = fs::read_to_string(p)
            .map_err(|e| LoadError::msg_in_file(&label, format!("cannot read `{label}`: {e}")))?;
        out.push((label, content));
        rel_paths.push(rel_path);
    }
    Ok(rel_paths)
}

fn allow_set_to_caps(set: &BTreeSet<AllowCap>) -> AllowedCaps {
    AllowedCaps {
        fs: set.contains(&AllowCap::Fs),
        net: set.contains(&AllowCap::Net),
        proc: set.contains(&AllowCap::Proc),
        vars: set.contains(&AllowCap::Vars),
        random: set.contains(&AllowCap::Random),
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
    if caps.random {
        set.insert(AllowCap::Random);
    }
    set
}

fn render_manifest_diag(
    file_label: &str,
    source: &str,
    diag: &SyntaxError,
    short_mode: bool,
) -> String {
    let color = crate::help::stderr_color();
    let rendered = if short_mode {
        denim_syntax::render_error_short_colored(file_label, source, diag, color)
    } else {
        denim_syntax::render_error_colored(file_label, source, diag, color)
    };
    let closing = crate::help::format_closing_line(file_label, 1, false);
    crate::help::wrap_message_output(&rendered, short_mode, Some(&closing))
}

fn manifest_error_to_syntax_error(err: &ManifestError) -> SyntaxError {
    let mut diag = SyntaxError::new(err.message.clone(), Span::new(err.span.0, err.span.1));
    if let Some((fspan, repl)) = err.code_fix() {
        diag = diag.with_code_fix(Span::new(fspan.0, fspan.1), repl);
    }
    if let Some(hint) = &err.hint {
        diag = diag.with_hint(hint.clone());
    }
    diag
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
            AllowCap::Random => parent_allowed.random,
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
                return Err(LoadError::structured(
                    pdecl.manifest_path.clone(),
                    pdecl.manifest_src.clone(),
                    diag,
                    short_mode,
                ));
            }
            let span = Span::new(child_line_span.0, child_line_span.1);
            let diag = SyntaxError::new(msg, span);
            return Err(LoadError::structured(
                child_manifest_label.to_string(),
                child_manifest_src.to_string(),
                diag,
                short_mode,
            ));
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
                return Err(LoadError::structured(
                    manifest_label.to_string(),
                    manifest_raw.to_string(),
                    diag,
                    short_mode,
                ));
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use denim_syntax::ansi;

    #[test]
    fn no_package_toml_colors_fix_and_or_identically() {
        let out = format_no_package_toml("check", true);
        assert!(!out.contains("\x1b[31m") && !out.contains("\x1b[91m"));
        assert!(out.contains(&format!(
            "  {}fix{} {}│{} {}denim new <name>{}",
            ansi::GREEN,
            ansi::RESET,
            ansi::GREY,
            ansi::RESET,
            ansi::GREEN,
            ansi::RESET
        )));
        assert!(out.contains(&format!(
            "   {}or{} {}│{} {}denim check <file.den>{}",
            ansi::GREEN,
            ansi::RESET,
            ansi::GREY,
            ansi::RESET,
            ansi::GREEN,
            ansi::RESET
        )));
    }

    #[test]
    fn misplaced_fix_message_renders_plain_and_colored() {
        let plain = format_fix_message(
            "denim build",
            "`extra.den` belongs in `src/`",
            "move it to src/extra.den",
            false,
        );
        assert_eq!(
            plain,
            "\ndenim build: `extra.den` belongs in `src/`\n  fix │ move it to src/extra.den\n\n"
        );

        let colored = format_fix_message(
            "denim build",
            "`extra.den` belongs in `src/`",
            "move it to src/extra.den",
            true,
        );
        assert!(colored.contains(&format!(
            "  {}fix{} {}│{} {}move it to src/extra.den{}",
            ansi::GREEN,
            ansi::RESET,
            ansi::GREY,
            ansi::RESET,
            ansi::GREEN,
            ansi::RESET
        )));
    }
}
