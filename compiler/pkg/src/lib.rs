//! Package manifest (`package.toml`) and lockfile (`package.lock`) handling (`TYP-25`, `CAP-03`).

pub mod lockfile;
pub mod manifest;

pub use lockfile::{
    LockedPackage, Lockfile, diff_dependency_caps, format_lockfile, hash_package_content,
    parse_lockfile, read_lockfile,
};
pub use manifest::{
    AllowCap, ChecksConfig, DepSpec, Manifest, ManifestError, OomMode, PackageMeta, UnprovedMode,
    find_quoted_str, format_dep_line, parse_manifest, read_manifest,
};
