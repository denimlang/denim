//! Parsing and validation of `package.toml` manifests (`TYP-25`, `CAP-03`, `CNT-12`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};

/// The four gated capability kinds allowed in `[deps]` `allow = [...]` (`CAP-03`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AllowCap {
    Fs,
    Net,
    Proc,
    Vars,
}

impl AllowCap {
    /// Parses a manifest `allow` string (`"fs"`, `"net"`, `"proc"`, `"vars"`).
    #[must_use]
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "fs" => Some(Self::Fs),
            "net" => Some(Self::Net),
            "proc" => Some(Self::Proc),
            "vars" => Some(Self::Vars),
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
        }
    }
}

/// How unproved runtime checks are handled (`[checks] unproved`, `CNT-12`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum UnprovedMode {
    #[default]
    Runtime,
    Error,
}

/// How out-of-memory allocations are handled (`[checks] oom`, `CAP-05`, `CNT-12`).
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
    fn new(path: &str, message: impl Into<String>, span: (usize, usize)) -> Self {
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
        if !matches!(key.as_str(), "package" | "deps" | "test-deps" | "checks") {
            let hit = find_key_in_section(source, None, key);
            let span = hit.map_or((0, 0), |h| h.key_span);
            return Err(ManifestError::new(
                path,
                format!("unknown key `{key}` in `package.toml`"),
                span,
            )
            .with_hint("valid sections are `[package]`, `[deps]`, `[test-deps]`, and `[checks]`"));
        }
    }

    let package = parse_package_section(path, source, &table)?;
    let deps = parse_deps_section(path, source, &table, "deps")?;
    let test_deps = parse_deps_section(path, source, &table, "test-deps")?;
    let checks = parse_checks_section(path, source, &table)?;

    Ok(Manifest {
        package,
        deps,
        test_deps,
        checks,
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
        if !matches!(key.as_str(), "name" | "version") {
            let span =
                find_key_in_section(source, Some("package"), key).map_or((0, 0), |h| h.key_span);
            return Err(ManifestError::new(
                path,
                format!("unknown key `{key}` in `[package]`"),
                span,
            )
            .with_hint("valid keys in `[package]` are `name` and `version`"));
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
        None => "0.1.0".to_string(),
        Some(toml::Value::String(s)) if !s.is_empty() => s.clone(),
        Some(_) => {
            let hit = find_key_in_section(source, Some("package"), "version");
            let val_span = hit.map_or((0, 0), |h| find_val_span(source, h.line_span));
            return Err(ManifestError::new(
                path,
                "`[package].version` must be a non-empty string",
                val_span,
            )
            .with_code_fix(val_span, "\"0.1.0\""));
        }
    };
    Ok(PackageMeta { name, version })
}

fn validate_pkg_name(
    path: &str,
    field: &str,
    name: &str,
    span: (usize, usize),
    quoted: bool,
) -> Result<(), ManifestError> {
    if name == "std" || name.starts_with("std_") {
        return Err(ManifestError::new(
            path,
            format!("`{field}` cannot be `{name}` (`std` is reserved)"),
            span,
        ));
    }
    let mut chars = name.chars();
    let first_ok = chars
        .next()
        .is_some_and(|c| c.is_ascii_lowercase() || c == '_');
    let rest_ok =
        chars.all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_' || c == '-');
    if !first_ok || !rest_ok {
        let suggested = sanitize_pkg_name(name);
        let repl = if quoted {
            format!("\"{suggested}\"")
        } else {
            suggested
        };
        return Err(ManifestError::new(
            path,
            format!("invalid package name `{name}` in `{field}`"),
            span,
        )
        .with_code_fix(span, repl)
        .with_hint("use lowercase letters, digits, `_`, or `-`"));
    }
    Ok(())
}

fn sanitize_pkg_name(name: &str) -> String {
    let mut out = String::new();
    for ch in name.chars() {
        let lower = ch.to_ascii_lowercase();
        if lower.is_ascii_lowercase() || lower.is_ascii_digit() || lower == '_' || lower == '-' {
            out.push(lower);
        } else {
            out.push('_');
        }
    }
    if out.is_empty() || !out.starts_with(|c: char| c.is_ascii_lowercase() || c == '_') {
        out.insert(0, 'p');
    }
    out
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
            return Err(ManifestError::new(
                path,
                format!("unknown capability `{name}` in `[{section}].{dep_name}.allow`"),
                span,
            )
            .with_code_fix(line_span, format_dep_line(dep_name, raw_path, &valid_caps))
            .with_hint("valid capability kinds are \"fs\", \"net\", \"proc\", and \"vars\""));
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
struct LineHit {
    key_span: (usize, usize),
    line_span: (usize, usize),
    line_no: usize,
}

fn find_section_header(source: &str, section: &str) -> Option<LineHit> {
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

        let pkg = "[package]\nname = \"a\"\nauthor = \"me\"\n";
        let err = parse_manifest("package.toml", pkg).unwrap_err();
        assert!(err.message.contains("unknown key `author`"), "{err}");
        assert_eq!(&pkg[err.span.0..err.span.1], "author");

        let dep = "[package]\nname = \"a\"\n[deps]\nh = { path = \"../h\", version = \"1.0\" }\n";
        let err = parse_manifest("package.toml", dep).unwrap_err();
        assert!(err.message.contains("unknown key `version`"), "{err}");
        assert_eq!(&dep[err.span.0..err.span.1], "version");
        assert_eq!(
            err.code_fix().map(|(_, r)| r),
            Some("h = { path = \"../h\" }")
        );

        let chk = "[package]\nname = \"a\"\n[checks]\nstrict = true\n";
        let err = parse_manifest("package.toml", chk).unwrap_err();
        assert!(err.message.contains("unknown key `strict`"), "{err}");
        assert_eq!(&chk[err.span.0..err.span.1], "strict");
    }

    #[test]
    fn rejects_registry_shorthand_and_unknown_allow_cap() {
        let reg = "[package]\nname = \"a\"\n[deps]\nhttp = \"1.0\"\n";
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

        let cap = "[package]\nname = \"a\"\n[deps]\nh = { path = \"../h\", allow = [\"clock\"] }\n";
        let err = parse_manifest("package.toml", cap).unwrap_err();
        assert!(err.message.contains("unknown capability `clock`"), "{err}");
        assert_eq!(&cap[err.span.0..err.span.1], "\"clock\"");
    }

    #[test]
    fn rejects_invalid_checks_values() {
        let bad_u = "[package]\nname = \"a\"\n[checks]\nunproved = \"warn\"\n";
        let err = parse_manifest("package.toml", bad_u).unwrap_err();
        assert!(err.message.contains("[checks].unproved"), "{err}");
        assert_eq!(&bad_u[err.span.0..err.span.1], "\"warn\"");
        assert_eq!(err.code_fix().map(|(_, r)| r), Some("\"error\""));

        let bad_o = "[package]\nname = \"a\"\n[checks]\noom = \"panic\"\n";
        let err = parse_manifest("package.toml", bad_o).unwrap_err();
        assert!(err.message.contains("[checks].oom"), "{err}");
        assert_eq!(&bad_o[err.span.0..err.span.1], "\"panic\"");
        assert_eq!(err.code_fix().map(|(_, r)| r), Some("\"error\""));
    }
}
