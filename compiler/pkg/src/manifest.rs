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

/// An error while reading or validating `package.toml`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ManifestError {
    pub path: String,
    pub message: String,
}

impl ManifestError {
    fn new(path: &str, message: impl Into<String>) -> Self {
        Self {
            path: path.to_string(),
            message: message.into(),
        }
    }
}

impl fmt::Display for ManifestError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.path, self.message)
    }
}

impl std::error::Error for ManifestError {}

/// Reads and validates a `package.toml` file from disk.
pub fn read_manifest(path: &Path) -> Result<Manifest, ManifestError> {
    let display = path.display().to_string();
    let content = fs::read_to_string(path)
        .map_err(|e| ManifestError::new(&display, format!("cannot read manifest: {e}")))?;
    parse_manifest(&display, &content)
}

/// Parses and validates `package.toml` source text, rejecting unknown keys clearly.
pub fn parse_manifest(path: &str, source: &str) -> Result<Manifest, ManifestError> {
    let table: toml::Table = toml::from_str(source)
        .map_err(|e| ManifestError::new(path, format!("invalid TOML: {e}")))?;

    for key in table.keys() {
        if !matches!(key.as_str(), "package" | "deps" | "test-deps" | "checks") {
            return Err(ManifestError::new(
                path,
                format!(
                    "unknown key `{key}` in package.toml; valid sections are [package], [deps], [test-deps], and [checks]"
                ),
            ));
        }
    }

    let package = parse_package_section(path, &table)?;
    let deps = parse_deps_section(path, &table, "deps")?;
    let test_deps = parse_deps_section(path, &table, "test-deps")?;
    let checks = parse_checks_section(path, &table)?;

    Ok(Manifest {
        package,
        deps,
        test_deps,
        checks,
    })
}

fn parse_package_section(path: &str, root: &toml::Table) -> Result<PackageMeta, ManifestError> {
    let Some(val) = root.get("package") else {
        return Err(ManifestError::new(
            path,
            "missing required `[package]` section",
        ));
    };
    let Some(tbl) = val.as_table() else {
        return Err(ManifestError::new(path, "`[package]` must be a table"));
    };
    for key in tbl.keys() {
        if !matches!(key.as_str(), "name" | "version") {
            return Err(ManifestError::new(
                path,
                format!("unknown key `{key}` in [package]; valid keys are `name` and `version`"),
            ));
        }
    }
    let name = match tbl.get("name") {
        Some(toml::Value::String(s)) if !s.is_empty() => s.clone(),
        Some(_) => {
            return Err(ManifestError::new(
                path,
                "`[package].name` must be a non-empty string",
            ));
        }
        None => {
            return Err(ManifestError::new(
                path,
                "missing required `[package].name`",
            ));
        }
    };
    validate_pkg_name(path, "[package].name", &name)?;

    let version = match tbl.get("version") {
        None => "0.1.0".to_string(),
        Some(toml::Value::String(s)) if !s.is_empty() => s.clone(),
        Some(_) => {
            return Err(ManifestError::new(
                path,
                "`[package].version` must be a non-empty string",
            ));
        }
    };
    Ok(PackageMeta { name, version })
}

fn validate_pkg_name(path: &str, field: &str, name: &str) -> Result<(), ManifestError> {
    if name == "std" || name.starts_with("std_") {
        return Err(ManifestError::new(
            path,
            format!("`{field}` cannot be `{name}` (`std` is reserved)"),
        ));
    }
    let mut chars = name.chars();
    let first_ok = chars
        .next()
        .is_some_and(|c| c.is_ascii_lowercase() || c == '_');
    let rest_ok = chars.all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_' || c == '-');
    if !first_ok || !rest_ok {
        return Err(ManifestError::new(
            path,
            format!(
                "invalid package name `{name}` in `{field}`; use lowercase letters, digits, `_`, or `-`"
            ),
        ));
    }
    Ok(())
}

fn parse_deps_section(
    path: &str,
    root: &toml::Table,
    section: &str,
) -> Result<BTreeMap<String, DepSpec>, ManifestError> {
    let mut deps = BTreeMap::new();
    let Some(val) = root.get(section) else {
        return Ok(deps);
    };
    let Some(tbl) = val.as_table() else {
        return Err(ManifestError::new(
            path,
            format!("`[{section}]` must be a table"),
        ));
    };
    for (dep_name, dep_val) in tbl {
        validate_pkg_name(path, &format!("[{section}].{dep_name}"), dep_name)?;
        let spec = parse_dep_entry(path, section, dep_name, dep_val)?;
        deps.insert(dep_name.clone(), spec);
    }
    Ok(deps)
}

fn parse_dep_entry(
    path: &str,
    section: &str,
    dep_name: &str,
    val: &toml::Value,
) -> Result<DepSpec, ManifestError> {
    let Some(tbl) = val.as_table() else {
        return Err(ManifestError::new(
            path,
            format!(
                "`[{section}].{dep_name}` must be a path dependency table like `{dep_name} = {{ path = \"../{dep_name}\" }}` (registry dependencies are not built yet)"
            ),
        ));
    };
    for key in tbl.keys() {
        if !matches!(key.as_str(), "path" | "allow") {
            return Err(ManifestError::new(
                path,
                format!(
                    "unknown key `{key}` in [{section}].{dep_name}; valid keys are `path` and `allow`"
                ),
            ));
        }
    }
    let raw_path = match tbl.get("path") {
        Some(toml::Value::String(s)) if !s.is_empty() => s.clone(),
        Some(_) => {
            return Err(ManifestError::new(
                path,
                format!("`[{section}].{dep_name}.path` must be a non-empty string"),
            ));
        }
        None => {
            return Err(ManifestError::new(
                path,
                format!("missing required `path` in `[{section}].{dep_name}`"),
            ));
        }
    };
    let allow = parse_allow_list(path, section, dep_name, tbl.get("allow"))?;
    Ok(DepSpec {
        name: dep_name.to_string(),
        path: PathBuf::from(&raw_path),
        raw_path,
        allow,
    })
}

fn parse_allow_list(
    path: &str,
    section: &str,
    dep_name: &str,
    val: Option<&toml::Value>,
) -> Result<BTreeSet<AllowCap>, ManifestError> {
    let mut caps = BTreeSet::new();
    let Some(val) = val else {
        return Ok(caps);
    };
    let Some(arr) = val.as_array() else {
        return Err(ManifestError::new(
            path,
            format!("`[{section}].{dep_name}.allow` must be an array of capability names"),
        ));
    };
    for elem in arr {
        let Some(name) = elem.as_str() else {
            return Err(ManifestError::new(
                path,
                format!("`[{section}].{dep_name}.allow` entries must be strings"),
            ));
        };
        let Some(cap) = AllowCap::from_name(name) else {
            return Err(ManifestError::new(
                path,
                format!(
                    "unknown capability `{name}` in `[{section}].{dep_name}.allow`; valid kinds are \"fs\", \"net\", \"proc\", \"vars\""
                ),
            ));
        };
        caps.insert(cap);
    }
    Ok(caps)
}

fn parse_checks_section(path: &str, root: &toml::Table) -> Result<ChecksConfig, ManifestError> {
    let mut cfg = ChecksConfig::default();
    let Some(val) = root.get("checks") else {
        return Ok(cfg);
    };
    let Some(tbl) = val.as_table() else {
        return Err(ManifestError::new(path, "`[checks]` must be a table"));
    };
    for key in tbl.keys() {
        if !matches!(key.as_str(), "unproved" | "oom") {
            return Err(ManifestError::new(
                path,
                format!("unknown key `{key}` in [checks]; valid keys are `unproved` and `oom`"),
            ));
        }
    }
    if let Some(u) = tbl.get("unproved") {
        cfg.unproved = match u.as_str() {
            Some("runtime") => UnprovedMode::Runtime,
            Some("error") => UnprovedMode::Error,
            _ => {
                return Err(ManifestError::new(
                    path,
                    "`[checks].unproved` must be \"runtime\" or \"error\"",
                ));
            }
        };
    }
    if let Some(o) = tbl.get("oom") {
        cfg.oom = match o.as_str() {
            Some("stop") => OomMode::Stop,
            Some("error") => OomMode::Error,
            _ => {
                return Err(ManifestError::new(
                    path,
                    "`[checks].oom` must be \"stop\" or \"error\"",
                ));
            }
        };
    }
    Ok(cfg)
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

        let pkg = "[package]\nname = \"a\"\nauthor = \"me\"\n";
        let err = parse_manifest("package.toml", pkg).unwrap_err();
        assert!(err.message.contains("unknown key `author`"), "{err}");

        let dep = "[package]\nname = \"a\"\n[deps]\nh = { path = \"../h\", version = \"1.0\" }\n";
        let err = parse_manifest("package.toml", dep).unwrap_err();
        assert!(err.message.contains("unknown key `version`"), "{err}");

        let chk = "[package]\nname = \"a\"\n[checks]\nstrict = true\n";
        let err = parse_manifest("package.toml", chk).unwrap_err();
        assert!(err.message.contains("unknown key `strict`"), "{err}");
    }

    #[test]
    fn rejects_registry_shorthand_and_unknown_allow_cap() {
        let reg = "[package]\nname = \"a\"\n[deps]\nhttp = \"1.0\"\n";
        let err = parse_manifest("package.toml", reg).unwrap_err();
        assert!(err.message.contains("registry dependencies are not built yet"), "{err}");

        let cap = "[package]\nname = \"a\"\n[deps]\nh = { path = \"../h\", allow = [\"clock\"] }\n";
        let err = parse_manifest("package.toml", cap).unwrap_err();
        assert!(err.message.contains("unknown capability `clock`"), "{err}");
    }

    #[test]
    fn rejects_invalid_checks_values() {
        let bad_u = "[package]\nname = \"a\"\n[checks]\nunproved = \"warn\"\n";
        let err = parse_manifest("package.toml", bad_u).unwrap_err();
        assert!(err.message.contains("[checks].unproved"), "{err}");

        let bad_o = "[package]\nname = \"a\"\n[checks]\noom = \"panic\"\n";
        let err = parse_manifest("package.toml", bad_o).unwrap_err();
        assert!(err.message.contains("[checks].oom"), "{err}");
    }
}
