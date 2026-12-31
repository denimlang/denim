//! Parsing and validation of `package.toml` manifests.
//!
//! Supported sections and keys:
//! - `[package]`: `name` (valid lowercase package name) and `version`.
//! - `[deps]` and `[test-deps]`: `<name> = { path = "<dir>", allow = ["fs", "net", "proc", "vars", "random"] }`.
//! - `[checks]`: `unproved = "runtime" | "error"` (default `"runtime"`),
//!   `oom = "stop" | "error"` (default `"stop"`).
//!
//! Unknown sections, unknown keys, invalid package names, and unknown capabilities are refused.

use crate::c_libs::{CLib, parse_c_sections};
use crate::targets::{CPU_NAMES, OS_NAMES, Targets, WIDTH_NAME};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};

/// The five gated capability kinds allowed in `[deps]` `allow = [...]`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AllowCap {
    Fs,
    Net,
    Proc,
    Vars,
    Random,
}

impl AllowCap {
    /// Parses a manifest `allow` string (`"fs"`, `"net"`, `"proc"`, `"vars"`, `"random"`).
    #[must_use]
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "fs" => Some(Self::Fs),
            "net" => Some(Self::Net),
            "proc" => Some(Self::Proc),
            "vars" => Some(Self::Vars),
            "random" => Some(Self::Random),
            _ => None,
        }
    }

    /// Canonical manifest name of this capability kind.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Fs => "fs",
            Self::Net => "net",
            Self::Proc => "proc",
            Self::Vars => "vars",
            Self::Random => "random",
        }
    }
}

/// How unproved runtime checks are handled (`[checks] unproved`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum UnprovedMode {
    #[default]
    Runtime,
    Error,
}

/// How out-of-memory allocations are handled (`[checks] oom`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum OomMode {
    #[default]
    Stop,
    Error,
}

/// `[package]` section of `package.toml`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackageMeta {
    pub name: String,
    pub version: String,
    pub targets: Targets,
}

/// One entry in `[deps]` or `[test-deps]` (M4: path dependencies only).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DepSpec {
    pub name: String,
    pub path: PathBuf,
    pub raw_path: String,
    pub allow: BTreeSet<AllowCap>,
    /// 1-based line number of this dependency entry in `package.toml`.
    pub line: usize,
    /// Half-open byte span of this dependency entry's line in `package.toml`.
    pub line_span: (usize, usize),
}

/// `[checks]` section of `package.toml`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct ChecksConfig {
    pub unproved: UnprovedMode,
    pub oom: OomMode,
}

/// A validated `package.toml` manifest.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Manifest {
    pub package: PackageMeta,
    pub deps: BTreeMap<String, DepSpec>,
    pub test_deps: BTreeMap<String, DepSpec>,
    pub checks: ChecksConfig,
    /// The `[c.name]` sections.
    pub c_libs: BTreeMap<String, CLib>,
}

/// An error while reading or validating `package.toml`, with byte span and optional code fix.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ManifestError {
    pub path: String,
    pub message: String,
    pub span: (usize, usize),
    pub fix: Option<Box<((usize, usize), String)>>,
    pub hint: Option<String>,
}

impl ManifestError {
    pub(crate) fn new(path: &str, message: impl Into<String>, span: (usize, usize)) -> Self {
        Self {
            path: path.to_string(),
            message: message.into(),
            span,
            fix: None,
            hint: None,
        }
    }

    fn with_code_fix(mut self, span: (usize, usize), replacement: impl Into<String>) -> Self {
        self.fix = Some(Box::new((span, replacement.into())));
        self
    }

    fn with_hint(mut self, hint: impl Into<String>) -> Self {
        self.hint = Some(hint.into());
        self
    }

    /// Returns the single-line code fix `(span, replacement)`, if any.
    #[must_use]
    pub fn code_fix(&self) -> Option<((usize, usize), &str)> {
        self.fix.as_deref().map(|(sp, r)| (*sp, r.as_str()))
    }
}

impl fmt::Display for ManifestError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.path, self.message)
    }
}

impl std::error::Error for ManifestError {}

/// Formats a canonical single-line dependency entry for `package.toml`.
#[must_use]
pub fn format_dep_line(alias: &str, raw_path: &str, allow: &BTreeSet<AllowCap>) -> String {
    if allow.is_empty() {
        format!("{alias} = {{ path = \"{raw_path}\" }}")
    } else {
        let caps: Vec<String> = allow
            .iter()
            .map(|c| format!("\"{}\"", c.as_str()))
            .collect();
        format!(
            "{alias} = {{ path = \"{raw_path}\", allow = [{}] }}",
            caps.join(", ")
        )
    }
}

/// Reads and validates a `package.toml` file from disk.
pub fn read_manifest(path: &Path) -> Result<Manifest, ManifestError> {
    let display = path.display().to_string();
    let content = fs::read_to_string(path)
        .map_err(|e| ManifestError::new(&display, format!("cannot read manifest: {e}"), (0, 0)))?;
    parse_manifest(&display, &content)
}

/// Parses and validates `package.toml` source text, rejecting unknown keys with source spans.
pub fn parse_manifest(path: &str, source: &str) -> Result<Manifest, ManifestError> {
    let table: toml::Table = toml::from_str(source).map_err(|e| {
        let span = e.span().map_or((0, 0), |r| (r.start, r.end));
        ManifestError::new(path, format!("invalid TOML: {}", e.message()), span)
    })?;

    for key in table.keys() {
        if !matches!(
            key.as_str(),
            "package" | "deps" | "test-deps" | "checks" | "c"
        ) {
            let hit = find_key_in_section(source, None, key);
            let span = hit.map_or((0, 0), |h| h.key_span);
            return Err(ManifestError::new(
                path,
                format!("unknown key `{key}` in `package.toml`"),
                span,
            )
            .with_hint(
                "valid sections are `[package]`, `[deps]`, `[test-deps]`, `[checks]` and `[c.name]`",
            ));
        }
    }

    let package = parse_package_section(path, source, &table)?;
    let deps = parse_deps_section(path, source, &table, "deps")?;
    let test_deps = parse_deps_section(path, source, &table, "test-deps")?;
    let checks = parse_checks_section(path, source, &table)?;
    let c_libs = parse_c_sections(path, source, &table)?;

    Ok(Manifest {
        package,
        deps,
        test_deps,
        checks,
        c_libs,
    })
}

fn parse_package_section(
    path: &str,
    source: &str,
    root: &toml::Table,
) -> Result<PackageMeta, ManifestError> {
    let Some(val) = root.get("package") else {
        return Err(
            ManifestError::new(path, "missing required `[package]` section", (0, 0))
                .with_hint("add `[package]` with `name = \"...\"`"),
        );
    };
    let Some(tbl) = val.as_table() else {
        let span = find_key_in_section(source, None, "package").map_or((0, 0), |h| h.line_span);
        return Err(ManifestError::new(
            path,
            "`[package]` must be a table",
            span,
        ));
    };
    for key in tbl.keys() {
        if !matches!(key.as_str(), "name" | "version" | "targets") {
            let span =
                find_key_in_section(source, Some("package"), key).map_or((0, 0), |h| h.key_span);
            return Err(ManifestError::new(
                path,
                format!("unknown key `{key}` in `[package]`"),
                span,
            )
            .with_hint("valid keys in `[package]` are `name`, `version`, and `targets`"));
        }
    }
    let name = match tbl.get("name") {
        Some(toml::Value::String(s)) if !s.is_empty() => s.clone(),
        Some(_) => {
            let hit = find_key_in_section(source, Some("package"), "name");
            let val_span = hit.map_or((0, 0), |h| find_val_span(source, h.line_span));
            return Err(ManifestError::new(
                path,
                "`[package].name` must be a non-empty string",
                val_span,
            )
            .with_code_fix(val_span, "\"app\""));
        }
        None => {
            let span = find_section_header(source, "package").map_or((0, 0), |h| h.line_span);
            return Err(
                ManifestError::new(path, "missing required `[package].name`", span)
                    .with_hint("add `name = \"app\"` under `[package]`"),
            );
        }
    };
    let name_span = find_key_in_section(source, Some("package"), "name")
        .map_or((0, 0), |h| find_val_span(source, h.line_span));
    validate_pkg_name(path, "[package].name", &name, name_span, true)?;

    let version = match tbl.get("version") {
        None => {
            let span = find_section_header(source, "package").map_or((0, 0), |h| h.line_span);
            return Err(
                ManifestError::new(path, "missing required `[package].version`", span)
                    .with_hint("add `version = \"0.1.0\"` under `[package]`"),
            );
        }
        Some(toml::Value::String(s)) if is_valid_semver(s) => s.clone(),
        Some(toml::Value::String(s)) => {
            let hit = find_key_in_section(source, Some("package"), "version");
            let val_span = hit.map_or((0, 0), |h| find_val_span(source, h.line_span));
            return Err(ManifestError::new(
                path,
                format!("invalid `[package].version` `{s}`: expected `major.minor.patch`"),
                val_span,
            )
            .with_code_fix(val_span, "\"0.1.0\""));
        }
        Some(_) => {
            let hit = find_key_in_section(source, Some("package"), "version");
            let val_span = hit.map_or((0, 0), |h| find_val_span(source, h.line_span));
            return Err(ManifestError::new(
                path,
                "`[package].version` must be a `major.minor.patch` string",
                val_span,
            )
            .with_code_fix(val_span, "\"0.1.0\""));
        }
    };
    let targets = parse_package_targets(path, source, tbl)?;
    Ok(PackageMeta {
        name,
        version,
        targets,
    })
}

fn parse_package_targets(
    path: &str,
    source: &str,
    tbl: &toml::Table,
) -> Result<Targets, ManifestError> {
    let Some(val) = tbl.get("targets") else {
        return Ok(Targets::default());
    };
    let hit = find_key_in_section(source, Some("package"), "targets");
    let line_span = hit.map_or((0, 0), |h| h.line_span);
    let val_span = hit.map_or((0, 0), |h| find_val_span(source, h.line_span));
    let Some(items) = val.as_array() else {
        return Err(ManifestError::new(
            path,
            "`[package].targets` must be an array of target names",
            val_span,
        )
        .with_code_fix(val_span, "[\"64-bit\"]"));
    };
    if items.is_empty() {
        return Err(
            ManifestError::new(path, "`[package].targets` cannot be empty", val_span)
                .with_hint("omit `targets` to support every system and CPU"),
        );
    }
    let mut names = Vec::with_capacity(items.len());
    for item in items {
        let Some(s) = item.as_str() else {
            return Err(ManifestError::new(
                path,
                "`[package].targets` entries must be strings",
                val_span,
            )
            .with_code_fix(val_span, "[\"64-bit\"]"));
        };
        if !(OS_NAMES.contains(&s) || CPU_NAMES.contains(&s) || s == WIDTH_NAME) {
            let item_span = find_quoted_str(source, line_span, s).unwrap_or(val_span);
            let allowed: Vec<String> = OS_NAMES
                .iter()
                .chain(&CPU_NAMES)
                .map(|name| format!("\"{name}\""))
                .collect();
            return Err(ManifestError::new(
                path,
                format!("unsupported target `{s}` in `[package].targets`"),
                item_span,
            )
            .with_hint(format!(
                "`targets` takes {} and \"{WIDTH_NAME}\"",
                allowed.join(", ")
            )));
        }
        names.push(s.to_string());
    }
    Ok(Targets::new(names))
}

fn is_valid_semver(s: &str) -> bool {
    let core = s.split_once('-').map_or(s, |(c, pre)| {
        if pre.is_empty()
            || !pre
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'.' || b == b'-')
        {
            ""
        } else {
            c
        }
    });
    let mut parts = core.split('.');
    let (Some(maj), Some(min), Some(pat), None) =
        (parts.next(), parts.next(), parts.next(), parts.next())
    else {
        return false;
    };
    [maj, min, pat]
        .iter()
        .all(|p| !p.is_empty() && p.bytes().all(|b| b.is_ascii_digit()))
}

/// Reason a package name was rejected, together with a valid suggested replacement.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PkgNameError {
    pub reason: String,
    pub suggestion: String,
}

/// Validates a package name (`[a-z][a-z0-9_]*`, not `std`, a keyword, or a built-in type name).
pub fn check_pkg_name(name: &str) -> Result<(), PkgNameError> {
    if name == "std" {
        return Err(PkgNameError {
            reason: "`std` is reserved".to_string(),
            suggestion: "my_std".to_string(),
        });
    }
    if name.starts_with("std_") {
        return Err(PkgNameError {
            reason: format!("`{name}` is reserved (`std_` names are reserved)"),
            suggestion: format!("my_{name}"),
        });
    }
    if denim_syntax::TokenKind::keyword_from_str(name).is_some() {
        return Err(PkgNameError {
            reason: format!("`{name}` is a keyword"),
            suggestion: format!("{name}_pkg"),
        });
    }
    if denim_syntax::is_builtin_type_name(name) {
        return Err(PkgNameError {
            reason: format!("`{name}` is a built-in type name"),
            suggestion: format!("{name}_pkg"),
        });
    }
    let mut chars = name.chars();
    let first_ok = chars.next().is_some_and(|c| c.is_ascii_lowercase());
    let rest_ok = chars.all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_');
    if !first_ok || !rest_ok {
        return Err(PkgNameError {
            reason: format!("invalid package name `{name}`"),
            suggestion: sanitize_pkg_name(name),
        });
    }
    Ok(())
}

fn validate_pkg_name(
    path: &str,
    field: &str,
    name: &str,
    span: (usize, usize),
    quoted: bool,
) -> Result<(), ManifestError> {
    if let Err(err) = check_pkg_name(name) {
        let repl = if quoted {
            format!("\"{}\"", err.suggestion)
        } else {
            err.suggestion
        };
        return Err(
            ManifestError::new(path, format!("{} in `{field}`", err.reason), span)
                .with_code_fix(span, repl)
                .with_hint(
                    "use lowercase letters, digits, and `_`, starting with a letter (`[a-z][a-z0-9_]*`)",
                ),
        );
    }
    Ok(())
}

fn sanitize_pkg_name(name: &str) -> String {
    let mut out = String::new();
    for ch in name.chars() {
        let lower = ch.to_ascii_lowercase();
        if lower.is_ascii_lowercase() || lower.is_ascii_digit() || lower == '_' {
            out.push(lower);
        } else {
            out.push('_');
        }
    }
    let trimmed = out.trim_start_matches('_');
    let mut candidate = if trimmed.is_empty() {
        "pkg".to_string()
    } else if trimmed.starts_with(|c: char| c.is_ascii_lowercase()) {
        trimmed.to_string()
    } else {
        format!("p{trimmed}")
    };
    if candidate == "std" || candidate.starts_with("std_") {
        candidate = format!("my_{candidate}");
    } else if denim_syntax::TokenKind::keyword_from_str(&candidate).is_some()
        || denim_syntax::is_builtin_type_name(&candidate)
    {
        candidate.push_str("_pkg");
    }
    candidate
}

fn parse_deps_section(
    path: &str,
    source: &str,
    root: &toml::Table,
    section: &str,
) -> Result<BTreeMap<String, DepSpec>, ManifestError> {
    let mut deps = BTreeMap::new();
    let Some(val) = root.get(section) else {
        return Ok(deps);
    };
    let Some(tbl) = val.as_table() else {
        let span = find_key_in_section(source, None, section).map_or((0, 0), |h| h.line_span);
        return Err(ManifestError::new(
            path,
            format!("`[{section}]` must be a table"),
            span,
        ));
    };
    for (dep_name, dep_val) in tbl {
        let hit = find_key_in_section(source, Some(section), dep_name);
        let key_span = hit.map_or((0, 0), |h| h.key_span);
        validate_pkg_name(
            path,
            &format!("[{section}].{dep_name}"),
            dep_name,
            key_span,
            false,
        )?;
        let spec = parse_dep_entry(path, source, section, dep_name, dep_val, hit)?;
        deps.insert(dep_name.clone(), spec);
    }
    Ok(deps)
}

fn parse_dep_entry(
    path: &str,
    source: &str,
    section: &str,
    dep_name: &str,
    val: &toml::Value,
    hit: Option<LineHit>,
) -> Result<DepSpec, ManifestError> {
    let line_span = hit.map_or((0, 0), |h| h.line_span);
    let line_no = hit.map_or(1, |h| h.line_no);
    let Some(tbl) = val.as_table() else {
        let val_span = find_val_span(source, line_span);
        return Err(ManifestError::new(
            path,
            format!("`[{section}].{dep_name}` must be a path dependency (registry dependencies are not built yet)"),
            val_span,
        )
        .with_code_fix(line_span, format_dep_line(dep_name, &format!("../{dep_name}"), &BTreeSet::new())));
    };
    for key in tbl.keys() {
        if !matches!(key.as_str(), "path" | "allow") {
            let key_span = find_inline_key(source, line_span, key).unwrap_or(line_span);
            let raw_p = tbl
                .get("path")
                .and_then(toml::Value::as_str)
                .filter(|s| !s.is_empty())
                .map_or_else(|| format!("../{dep_name}"), ToString::to_string);
            let valid_caps = collect_valid_allow_caps(tbl.get("allow"));
            return Err(ManifestError::new(
                path,
                format!("unknown key `{key}` in `[{section}].{dep_name}`"),
                key_span,
            )
            .with_code_fix(line_span, format_dep_line(dep_name, &raw_p, &valid_caps))
            .with_hint(format!(
                "valid keys in `[{section}].{dep_name}` are `path` and `allow`"
            )));
        }
    }
    let raw_path = match tbl.get("path") {
        Some(toml::Value::String(s)) if !s.is_empty() => s.clone(),
        Some(_) => {
            let span = find_inline_key(source, line_span, "path").unwrap_or(line_span);
            let valid_caps = collect_valid_allow_caps(tbl.get("allow"));
            return Err(ManifestError::new(
                path,
                format!("`[{section}].{dep_name}.path` must be a non-empty string"),
                span,
            )
            .with_code_fix(
                line_span,
                format_dep_line(dep_name, &format!("../{dep_name}"), &valid_caps),
            ));
        }
        None => {
            let valid_caps = collect_valid_allow_caps(tbl.get("allow"));
            return Err(ManifestError::new(
                path,
                format!("missing required `path` in `[{section}].{dep_name}`"),
                line_span,
            )
            .with_code_fix(
                line_span,
                format_dep_line(dep_name, &format!("../{dep_name}"), &valid_caps),
            ));
        }
    };
    let allow = parse_allow_list(
        path,
        source,
        section,
        dep_name,
        &raw_path,
        line_span,
        tbl.get("allow"),
    )?;
    Ok(DepSpec {
        name: dep_name.to_string(),
        path: PathBuf::from(&raw_path),
        raw_path,
        allow,
        line: line_no,
        line_span,
    })
}

fn collect_valid_allow_caps(val: Option<&toml::Value>) -> BTreeSet<AllowCap> {
    let mut caps = BTreeSet::new();
    if let Some(arr) = val.and_then(toml::Value::as_array) {
        for elem in arr {
            if let Some(cap) = elem.as_str().and_then(AllowCap::from_name) {
                caps.insert(cap);
            }
        }
    }
    caps
}

fn parse_allow_list(
    path: &str,
    source: &str,
    section: &str,
    dep_name: &str,
    raw_path: &str,
    line_span: (usize, usize),
    val: Option<&toml::Value>,
) -> Result<BTreeSet<AllowCap>, ManifestError> {
    let mut caps = BTreeSet::new();
    let Some(val) = val else {
        return Ok(caps);
    };
    let Some(arr) = val.as_array() else {
        let span = find_inline_key(source, line_span, "allow").unwrap_or(line_span);
        return Err(ManifestError::new(
            path,
            format!("`[{section}].{dep_name}.allow` must be an array of capability names"),
            span,
        )
        .with_code_fix(
            line_span,
            format_dep_line(dep_name, raw_path, &BTreeSet::new()),
        ));
    };
    for elem in arr {
        let Some(name) = elem.as_str() else {
            let span = find_inline_key(source, line_span, "allow").unwrap_or(line_span);
            let valid_caps = collect_valid_allow_caps(Some(val));
            return Err(ManifestError::new(
                path,
                format!("`[{section}].{dep_name}.allow` entries must be strings"),
                span,
            )
            .with_code_fix(line_span, format_dep_line(dep_name, raw_path, &valid_caps)));
        };
        let Some(cap) = AllowCap::from_name(name) else {
            let span = find_quoted_str(source, line_span, name).unwrap_or(line_span);
            let valid_caps = collect_valid_allow_caps(Some(val));
            let msg = if name == "user" {
                format!("capability `user` in `[{section}].{dep_name}.allow` is not built yet")
            } else {
                format!("unknown capability `{name}` in `[{section}].{dep_name}.allow`")
            };
            return Err(ManifestError::new(path, msg, span)
                .with_code_fix(line_span, format_dep_line(dep_name, raw_path, &valid_caps))
                .with_hint(
                    "valid capability kinds are \"fs\", \"net\", \"proc\", \"vars\", \"random\", and \"user\" (not built yet)",
                ));
        };
        caps.insert(cap);
    }
    Ok(caps)
}

fn parse_checks_section(
    path: &str,
    source: &str,
    root: &toml::Table,
) -> Result<ChecksConfig, ManifestError> {
    let mut cfg = ChecksConfig::default();
    let Some(val) = root.get("checks") else {
        return Ok(cfg);
    };
    let Some(tbl) = val.as_table() else {
        let span = find_key_in_section(source, None, "checks").map_or((0, 0), |h| h.line_span);
        return Err(ManifestError::new(path, "`[checks]` must be a table", span));
    };
    for key in tbl.keys() {
        if !matches!(key.as_str(), "unproved" | "oom") {
            let span =
                find_key_in_section(source, Some("checks"), key).map_or((0, 0), |h| h.key_span);
            return Err(ManifestError::new(
                path,
                format!("unknown key `{key}` in `[checks]`"),
                span,
            )
            .with_hint("valid keys in `[checks]` are `unproved` and `oom`"));
        }
    }
    if let Some(u) = tbl.get("unproved") {
        cfg.unproved = match u.as_str() {
            Some("runtime") => UnprovedMode::Runtime,
            Some("error") => UnprovedMode::Error,
            _ => {
                let val_span = find_key_in_section(source, Some("checks"), "unproved")
                    .map_or((0, 0), |h| find_val_span(source, h.line_span));
                return Err(ManifestError::new(
                    path,
                    "`[checks].unproved` must be \"runtime\" or \"error\"",
                    val_span,
                )
                .with_code_fix(val_span, "\"error\"")
                .with_hint("valid values are \"runtime\" and \"error\""));
            }
        };
    }
    if let Some(o) = tbl.get("oom") {
        cfg.oom = match o.as_str() {
            Some("stop") => OomMode::Stop,
            Some("error") => OomMode::Error,
            _ => {
                let val_span = find_key_in_section(source, Some("checks"), "oom")
                    .map_or((0, 0), |h| find_val_span(source, h.line_span));
                return Err(ManifestError::new(
                    path,
                    "`[checks].oom` must be \"stop\" or \"error\"",
                    val_span,
                )
                .with_code_fix(val_span, "\"error\"")
                .with_hint("valid values are \"stop\" and \"error\""));
            }
        };
    }
    Ok(cfg)
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct LineHit {
    pub(crate) key_span: (usize, usize),
    line_span: (usize, usize),
    line_no: usize,
}

pub(crate) fn find_section_header(source: &str, section: &str) -> Option<LineHit> {
    let target = format!("[{section}]");
    let mut offset = 0usize;
    for (idx, raw_line) in source.split('\n').enumerate() {
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        let trimmed = strip_toml_comment(line).trim();
        if trimmed == target {
            let lead = line.len() - line.trim_start().len();
            let start = offset + lead;
            let end = start + trimmed.len();
            return Some(LineHit {
                key_span: (start, end),
                line_span: (offset, offset + line.len()),
                line_no: idx + 1,
            });
        }
        offset += raw_line.len() + 1;
    }
    None
}

fn find_key_in_section(source: &str, section: Option<&str>, key: &str) -> Option<LineHit> {
    let mut cur_section: Option<String> = None;
    let mut offset = 0usize;
    for (idx, raw_line) in source.split('\n').enumerate() {
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        let trimmed = strip_toml_comment(line).trim();
        let lead = line.len() - line.trim_start().len();
        if let Some(inner) = trimmed.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
            let sec_name = inner.trim();
            if section.is_none() && (sec_name == key || sec_name.starts_with(&format!("{key}."))) {
                let start = offset + lead;
                let end = start + trimmed.len();
                return Some(LineHit {
                    key_span: (start, end),
                    line_span: (offset, offset + line.len()),
                    line_no: idx + 1,
                });
            }
            cur_section = Some(sec_name.to_string());
        } else if cur_section.as_deref() == section
            && let Some(rest) = trimmed.strip_prefix(key)
            && (rest.starts_with('=') || rest.starts_with(' ') || rest.starts_with('\t'))
        {
            let start = offset + lead;
            let end = start + key.len();
            return Some(LineHit {
                key_span: (start, end),
                line_span: (offset, offset + line.len()),
                line_no: idx + 1,
            });
        }
        offset += raw_line.len() + 1;
    }
    None
}

fn find_val_span(source: &str, line_span: (usize, usize)) -> (usize, usize) {
    let Some(line) = source.get(line_span.0..line_span.1) else {
        return line_span;
    };
    let clean = strip_toml_comment(line);
    let Some(eq_pos) = clean.find('=') else {
        return line_span;
    };
    let after = &clean[eq_pos + 1..];
    let trimmed = after.trim();
    if trimmed.is_empty() {
        return line_span;
    }
    let lead = after.len() - after.trim_start().len();
    let start = line_span.0 + eq_pos + 1 + lead;
    (start, start + trimmed.len())
}

fn find_inline_key(source: &str, line_span: (usize, usize), key: &str) -> Option<(usize, usize)> {
    let line = source.get(line_span.0..line_span.1)?;
    let brace = line.find('{')?;
    let mut i = brace + 1;
    let bytes = line.as_bytes();
    let mut in_str = false;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' && (i == 0 || bytes[i - 1] != b'\\') {
            in_str = !in_str;
            i += 1;
            continue;
        }
        if !in_str && line[i..].starts_with(key) {
            let prev_ok = i == brace + 1 || matches!(bytes[i - 1], b' ' | b'\t' | b',' | b'{');
            let after = &line[i + key.len()..];
            let next_ok =
                after.starts_with('=') || after.starts_with(' ') || after.starts_with('\t');
            if prev_ok && next_ok {
                let start = line_span.0 + i;
                return Some((start, start + key.len()));
            }
        }
        i += 1;
    }
    None
}

/// Finds a double-quoted string literal `"needle"` within `line_span` of `source`.
#[must_use]
pub fn find_quoted_str(
    source: &str,
    line_span: (usize, usize),
    needle: &str,
) -> Option<(usize, usize)> {
    let line = source.get(line_span.0..line_span.1)?;
    let quoted = format!("\"{needle}\"");
    let pos = line.find(&quoted)?;
    let start = line_span.0 + pos;
    Some((start, start + quoted.len()))
}

fn strip_toml_comment(line: &str) -> &str {
    let bytes = line.as_bytes();
    let mut in_str = false;
    for (i, &b) in bytes.iter().enumerate() {
        if b == b'"' && (i == 0 || bytes[i - 1] != b'\\') {
            in_str = !in_str;
        } else if !in_str && b == b'#' {
            return &line[..i];
        }
    }
    line
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_full_manifest() {
        let src = r#"
[package]
name = "app"
version = "0.2.0"

[deps]
helper = { path = "../helper", allow = ["fs", "vars"] }
pure_lib = { path = "../pure_lib" }

[test-deps]
fake = { path = "../fake", allow = ["net"] }

[checks]
unproved = "error"
oom = "error"
"#;
        let m = parse_manifest("package.toml", src).expect("valid manifest");
        assert_eq!(m.package.name, "app");
        assert_eq!(m.package.version, "0.2.0");
        assert_eq!(m.deps.len(), 2);
        assert_eq!(m.deps["helper"].line, 7);
        assert!(m.deps["helper"].allow.contains(&AllowCap::Fs));
        assert!(m.deps["helper"].allow.contains(&AllowCap::Vars));
        assert!(m.deps["pure_lib"].allow.is_empty());
        assert!(m.test_deps["fake"].allow.contains(&AllowCap::Net));
        assert_eq!(m.checks.unproved, UnprovedMode::Error);
        assert_eq!(m.checks.oom, OomMode::Error);
    }

    #[test]
    fn rejects_unknown_keys_in_every_section() {
        let top = "[package]\nname = \"a\"\n[extra]\nx = 1\n";
        let err = parse_manifest("package.toml", top).unwrap_err();
        assert!(err.message.contains("unknown key `extra`"), "{err}");
        assert_eq!(&top[err.span.0..err.span.1], "[extra]");

        let pkg = "[package]\nname = \"a\"\nversion = \"0.1.0\"\nauthor = \"me\"\n";
        let err = parse_manifest("package.toml", pkg).unwrap_err();
        assert!(err.message.contains("unknown key `author`"), "{err}");
        assert_eq!(&pkg[err.span.0..err.span.1], "author");

        let dep = "[package]\nname = \"a\"\nversion = \"0.1.0\"\n[deps]\nh = { path = \"../h\", version = \"1.0\" }\n";
        let err = parse_manifest("package.toml", dep).unwrap_err();
        assert!(err.message.contains("unknown key `version`"), "{err}");
        assert_eq!(&dep[err.span.0..err.span.1], "version");
        assert_eq!(
            err.code_fix().map(|(_, r)| r),
            Some("h = { path = \"../h\" }")
        );

        let chk = "[package]\nname = \"a\"\nversion = \"0.1.0\"\n[checks]\nstrict = true\n";
        let err = parse_manifest("package.toml", chk).unwrap_err();
        assert!(err.message.contains("unknown key `strict`"), "{err}");
        assert_eq!(&chk[err.span.0..err.span.1], "strict");
    }

    #[test]
    fn rejects_registry_shorthand_and_unknown_allow_cap() {
        let reg = "[package]\nname = \"a\"\nversion = \"0.1.0\"\n[deps]\nhttp = \"1.0\"\n";
        let err = parse_manifest("package.toml", reg).unwrap_err();
        assert!(
            err.message
                .contains("registry dependencies are not built yet"),
            "{err}"
        );
        assert_eq!(
            err.code_fix().map(|(_, r)| r),
            Some("http = { path = \"../http\" }")
        );

        let cap = "[package]\nname = \"a\"\nversion = \"0.1.0\"\n[deps]\nh = { path = \"../h\", allow = [\"clock\"] }\n";
        let err = parse_manifest("package.toml", cap).unwrap_err();
        assert!(err.message.contains("unknown capability `clock`"), "{err}");
        assert_eq!(&cap[err.span.0..err.span.1], "\"clock\"");
    }

    #[test]
    fn rejects_invalid_checks_values() {
        let bad_u = "[package]\nname = \"a\"\nversion = \"0.1.0\"\n[checks]\nunproved = \"warn\"\n";
        let err = parse_manifest("package.toml", bad_u).unwrap_err();
        assert!(err.message.contains("[checks].unproved"), "{err}");
        assert_eq!(&bad_u[err.span.0..err.span.1], "\"warn\"");
        assert_eq!(err.code_fix().map(|(_, r)| r), Some("\"error\""));

        let bad_o = "[package]\nname = \"a\"\nversion = \"0.1.0\"\n[checks]\noom = \"panic\"\n";
        let err = parse_manifest("package.toml", bad_o).unwrap_err();
        assert!(err.message.contains("[checks].oom"), "{err}");
        assert_eq!(&bad_o[err.span.0..err.span.1], "\"panic\"");
        assert_eq!(err.code_fix().map(|(_, r)| r), Some("\"error\""));
    }

    #[test]
    fn requires_and_validates_package_version() {
        let missing = "[package]\nname = \"a\"\n";
        let err = parse_manifest("package.toml", missing).unwrap_err();
        assert!(
            err.message.contains("missing required `[package].version`"),
            "{err}"
        );

        let bad = "[package]\nname = \"a\"\nversion = \"banana\"\n";
        let err = parse_manifest("package.toml", bad).unwrap_err();
        assert!(
            err.message.contains("invalid `[package].version` `banana`"),
            "{err}"
        );
        assert_eq!(err.code_fix().map(|(_, r)| r), Some("\"0.1.0\""));

        let pre = "[package]\nname = \"a\"\nversion = \"1.2.3-rc.1\"\n";
        let m = parse_manifest("package.toml", pre).expect("valid prerelease");
        assert_eq!(m.package.version, "1.2.3-rc.1");
    }

    #[test]
    fn validates_package_names_and_suggests_fixes() {
        assert!(check_pkg_name("app").is_ok());
        assert!(check_pkg_name("my_pkg_2").is_ok());

        let hyphen = check_pkg_name("my-pkg").unwrap_err();
        assert_eq!(hyphen.suggestion, "my_pkg");

        let upper = check_pkg_name("MyApp").unwrap_err();
        assert_eq!(upper.suggestion, "myapp");

        let digit = check_pkg_name("123app").unwrap_err();
        assert_eq!(digit.suggestion, "p123app");

        let std_err = check_pkg_name("std").unwrap_err();
        assert_eq!(std_err.reason, "`std` is reserved");
        assert!(check_pkg_name(&std_err.suggestion).is_ok());

        let std_pref_err = check_pkg_name("std_foo").unwrap_err();
        assert_eq!(
            std_pref_err.reason,
            "`std_foo` is reserved (`std_` names are reserved)"
        );
        assert!(check_pkg_name(&std_pref_err.suggestion).is_ok());

        let kw_err = check_pkg_name("fn").unwrap_err();
        assert_eq!(kw_err.suggestion, "fn_pkg");

        let ty_err = check_pkg_name("int").unwrap_err();
        assert_eq!(ty_err.suggestion, "int_pkg");
    }

    #[test]
    fn parses_and_validates_package_targets() {
        let portable = "[package]\nname = \"a\"\nversion = \"0.1.0\"\n";
        let m = parse_manifest("package.toml", portable).expect("portable");
        assert!(!m.package.targets.pins_64_bit());

        let pinned = "[package]\nname = \"a\"\nversion = \"0.1.0\"\ntargets = [\"64-bit\"]\n";
        let m = parse_manifest("package.toml", pinned).expect("pinned 64-bit");
        assert!(m.package.targets.pins_64_bit());

        let empty = "[package]\nname = \"a\"\nversion = \"0.1.0\"\ntargets = []\n";
        let err = parse_manifest("package.toml", empty).unwrap_err();
        assert!(err.message.contains("cannot be empty"), "{err}");

        let unsupported = "[package]\nname = \"a\"\nversion = \"0.1.0\"\ntargets = [\"32-bit\"]\n";
        let err = parse_manifest("package.toml", unsupported).unwrap_err();
        assert!(err.message.contains("unsupported target `32-bit`"), "{err}");

        let triple = "[package]\nname = \"a\"\nversion = \"0.1.0\"\ntargets = [\"linux-x86_64\"]\n";
        let err = parse_manifest("package.toml", triple).unwrap_err();
        assert!(
            err.message.contains("unsupported target `linux-x86_64`"),
            "{err}"
        );
    }
}
