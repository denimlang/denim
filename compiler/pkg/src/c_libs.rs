//! The `[c.name]` sections of `package.toml`: the headers and libraries of a C package
//! (spec/c-interop.md). Source code never names them.
//!
//! These names end up in `#include` lines and on the compiler's command line, so only
//! plain file and library names are accepted.

use crate::manifest::{ManifestError, check_pkg_name, find_section_header};

/// One `[c.name]` section.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CLib {
    pub headers: Vec<String>,
    pub libs: Vec<String>,
}

/// A library or header file name: no leading `-` or `.`, no spaces, quotes or
/// anything a shell, the preprocessor or C could read as more than a name.
fn is_plain_name(name: &str) -> bool {
    name.starts_with(|c: char| c.is_ascii_alphanumeric() || c == '_')
        && name
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | '+' | '-'))
}

fn is_header_name(name: &str) -> bool {
    name.ends_with(".h") && name.split('/').all(is_plain_name)
}

pub(crate) fn parse_c_sections(
    path: &str,
    source: &str,
    root: &toml::Table,
) -> Result<std::collections::BTreeMap<String, CLib>, ManifestError> {
    let mut libs = std::collections::BTreeMap::new();
    let Some(value) = root.get("c") else {
        return Ok(libs);
    };
    let Some(sections) = value.as_table() else {
        return Err(ManifestError::new(
            path,
            "`c` must hold sections such as `[c.zlib]`",
            (0, 0),
        ));
    };
    for (name, section) in sections {
        let span =
            find_section_header(source, &format!("c.{name}")).map_or((0, 0), |hit| hit.key_span);
        let error = |message: String| Err(ManifestError::new(path, message, span));
        if let Err(err) = check_pkg_name(name) {
            return error(format!("{} in `[c.{name}]`", err.reason));
        }
        let Some(table) = section.as_table() else {
            return error(format!("`c.{name}` must be a section: `[c.{name}]`"));
        };
        for key in table.keys() {
            if !matches!(key.as_str(), "headers" | "libs") {
                return error(format!(
                    "unknown key `{key}` in `[c.{name}]`; it holds `headers` and `libs`"
                ));
            }
        }
        let strings = |key: &str| -> Result<Vec<String>, ManifestError> {
            let bad = || {
                ManifestError::new(
                    path,
                    format!("`{key}` in `[c.{name}]` must be a list of strings"),
                    span,
                )
            };
            let Some(value) = table.get(key) else {
                return Ok(Vec::new());
            };
            value
                .as_array()
                .ok_or_else(bad)?
                .iter()
                .map(|v| v.as_str().map(ToString::to_string).ok_or_else(bad))
                .collect()
        };
        let lib = CLib {
            headers: strings("headers")?,
            libs: strings("libs")?,
        };
        if lib.headers.is_empty() {
            return error(format!(
                "`[c.{name}]` needs `headers`, such as `headers = [\"{name}.h\"]`"
            ));
        }
        if let Some(bad) = lib.headers.iter().find(|h| !is_header_name(h)) {
            return error(format!(
                "`{}` is not a header name in `[c.{name}]`: use a file name such as `zlib.h`",
                bad.escape_default()
            ));
        }
        if let Some(bad) = lib.libs.iter().find(|l| !is_plain_name(l)) {
            return error(format!(
                "`{}` is not a library name in `[c.{name}]`: use the name alone, such as `z`",
                bad.escape_default()
            ));
        }
        libs.insert(name.clone(), lib);
    }
    Ok(libs)
}
