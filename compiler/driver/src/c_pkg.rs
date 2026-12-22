//! What a package brings from C: the `[c.name]` sections of `package.toml`, the
//! `facts/name.facts` files that go with them, and its own `c/` folder.

use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

use denim_pkg::Manifest;

use crate::target::{LoadError, is_skipped_subfolder, normalize_display_path, sorted_dir_entries};

/// One `[c.name]` section with its facts file, as read from disk.
#[derive(Debug, Clone)]
pub(crate) struct RawCLib {
    /// The name code writes after `use`.
    pub lib: String,
    pub headers: Vec<String>,
    pub libs: Vec<String>,
    pub facts_label: String,
    pub facts: String,
}

/// Everything one package brings from C.
#[derive(Debug, Clone, Default)]
pub(crate) struct RawC {
    pub libs: Vec<RawCLib>,
    /// The `c/**/*.c` files.
    pub sources: Vec<PathBuf>,
    /// The `c/` folder, where the package's own headers are found.
    pub include_dir: Option<PathBuf>,
    /// Name and content of every file under `c/`, so a change to one is noticed.
    pub c_files: Vec<(String, String)>,
}

/// A C package of the loaded program.
#[derive(Debug, Clone)]
pub(crate) struct CPackage {
    /// The unique package name the compiler gives it; `lib` unless two packages share one.
    pub name: String,
    /// The name messages use.
    pub shown: String,
    pub headers: Vec<String>,
    pub libs: Vec<String>,
    pub facts_label: String,
    pub include_dir: Option<PathBuf>,
}

/// A hand-written C file of a package.
#[derive(Debug, Clone)]
pub(crate) struct CSource {
    pub path: PathBuf,
    pub include_dir: PathBuf,
}

/// Everything the C compiler needs beyond the generated program.
#[derive(Debug, Clone, Default)]
pub(crate) struct CInputs {
    pub packages: Vec<CPackage>,
    pub sources: Vec<CSource>,
}

pub(crate) fn read_c_inputs(dir: &Path, manifest: &Manifest) -> Result<RawC, LoadError> {
    let mut raw = RawC::default();
    let c_dir = dir.join("c");
    if c_dir.is_dir() && !c_dir.is_symlink() {
        read_c_dir(&c_dir, &c_dir, &mut raw)?;
        raw.include_dir = Some(c_dir);
    }

    let facts_dir = dir.join("facts");
    if facts_dir.is_dir() && !facts_dir.is_symlink() {
        for (name, path, _) in sorted_dir_entries(&facts_dir)? {
            let Some(lib) = name.strip_suffix(".facts") else {
                continue;
            };
            // A file that declares nothing needs no section.
            let declares = || {
                fs::read_to_string(&path).is_ok_and(|text| {
                    text.lines()
                        .map(str::trim)
                        .any(|l| !l.is_empty() && !l.starts_with("//"))
                })
            };
            if !manifest.c_libs.contains_key(lib) && declares() {
                let label = normalize_display_path(&path);
                return Err(LoadError::FixMessage {
                    file: Some(label.clone()),
                    headline: format!("`{label}` has no `[c.{lib}]` section in `package.toml`"),
                    fix: format!("add `[c.{lib}]` with `headers = [\"{lib}.h\"]`"),
                });
            }
        }
    }

    for (lib, section) in &manifest.c_libs {
        if manifest.deps.contains_key(lib) || manifest.test_deps.contains_key(lib) {
            let label = normalize_display_path(&dir.join("package.toml"));
            return Err(LoadError::msg_in_file(
                &label,
                format!(
                    "`use {lib}` could mean the Denim package `{lib}` in `[deps]` or the C package `[c.{lib}]`; rename one"
                ),
            ));
        }
        let path = facts_dir.join(format!("{lib}.facts"));
        let label = normalize_display_path(&path);
        let facts = fs::read_to_string(&path).map_err(|_| LoadError::FixMessage {
            file: Some(normalize_display_path(&dir.join("package.toml"))),
            headline: format!("`[c.{lib}]` has no facts file `{label}`"),
            fix: format!("write its `extern fn` lines in `{label}`"),
        })?;
        raw.libs.push(RawCLib {
            lib: lib.clone(),
            headers: section.headers.clone(),
            libs: section.libs.clone(),
            facts_label: label,
            facts,
        });
    }
    Ok(raw)
}

fn read_c_dir(root: &Path, cur: &Path, raw: &mut RawC) -> Result<(), LoadError> {
    for (name, path, ft) in sorted_dir_entries(cur)? {
        if is_skipped_subfolder(&name, &path, ft) {
            continue;
        }
        if ft.is_dir() {
            read_c_dir(root, &path, raw)?;
            continue;
        }
        let bytes = fs::read(&path).map_err(|e| {
            let label = normalize_display_path(&path);
            LoadError::msg_in_file(&label, format!("cannot read `{label}`: {e}"))
        })?;
        let rel = path.strip_prefix(root).unwrap_or(&path);
        raw.c_files.push((
            format!("c/{}", rel.display()),
            String::from_utf8_lossy(&bytes).into_owned(),
        ));
        if path.extension().is_some_and(|e| e == "c") {
            raw.sources.push(path);
        }
    }
    Ok(())
}

/// The names of one C package.
#[derive(Debug, Clone)]
pub(crate) struct CName {
    /// The name no other package has, which the compiler and its symbols use.
    pub unique: String,
    /// The name messages use: the library's, unless two packages bind it.
    pub shown: String,
}

/// Gives every C package a name no other package has: its own when it can, or
/// `<owner>_<lib>` when two packages bind the same library or a Denim package has
/// that name. Keyed by owner and library name.
pub(crate) fn c_package_names(owners: &[(&str, &RawC)]) -> HashMap<(String, String), CName> {
    let mut count: HashMap<&str, usize> = HashMap::new();
    for (_, raw) in owners {
        for lib in &raw.libs {
            *count.entry(lib.lib.as_str()).or_default() += 1;
        }
    }
    let mut taken: HashSet<String> = owners.iter().map(|(o, _)| (*o).to_string()).collect();
    let mut names = HashMap::new();
    for (owner, raw) in owners {
        for lib in &raw.libs {
            let mut name = lib.lib.clone();
            if count[lib.lib.as_str()] > 1 || taken.contains(&name) {
                name = format!("{owner}_{}", lib.lib);
            }
            while !taken.insert(name.clone()) {
                name.push_str("_c");
            }
            let shown = if count[lib.lib.as_str()] > 1 {
                name.clone()
            } else {
                lib.lib.clone()
            };
            let both = CName {
                unique: name,
                shown,
            };
            names.insert(((*owner).to_string(), lib.lib.clone()), both);
        }
    }
    names
}
