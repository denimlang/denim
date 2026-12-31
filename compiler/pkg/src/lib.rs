//! Package manifest (`package.toml`), lockfile (`package.lock`), and folder layout rules.
//!
//! A package folder contains:
//! - `package.toml` at the package root (required) and optional `package.lock`.
//! - `src/` holding all `.den` source files for the package (no `.den` files at the root and
//!   no nested subdirectories inside `src/`).
//! - `out/` for generated artifacts (`out/<pkg>` binaries, `out/.cache/` run cache, and
//!   `out/.gitignore` created on build).

pub mod c_libs;
pub mod lockfile;
pub mod manifest;
pub mod targets;

pub use c_libs::CLib;
pub use lockfile::{
    LockedPackage, Lockfile, LockfileParseError, diff_dependency_caps, format_lockfile,
    hash_package_content, parse_lockfile, read_lockfile,
};
pub use manifest::{
    AllowCap, ChecksConfig, DepSpec, Manifest, ManifestError, OomMode, PackageMeta, PkgNameError,
    UnprovedMode, check_pkg_name, find_quoted_str, format_dep_line, parse_manifest, read_manifest,
};
pub use targets::Targets;
