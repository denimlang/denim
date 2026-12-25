//! Build script for `denim-prove`: hashes the source that decides what a cached proof means.

use std::fs;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::path::{Path, PathBuf};

/// The prover, the certifier, and the crates whose types and helpers they work with.
const HASHED_CRATES: [&str; 4] = ["prove", "certify", "mir", "sema"];

fn main() {
    let manifest_dir =
        PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").expect("cargo sets this"));
    let compiler_dir = manifest_dir.join("..");
    let mut hasher = DefaultHasher::new();
    for name in HASHED_CRATES {
        let src = compiler_dir.join(name).join("src");
        println!("cargo:rerun-if-changed={}", src.display());
        hash_dir(&src, &mut hasher);
    }
    println!(
        "cargo:rustc-env=DENIM_PROVER_SOURCE_HASH={:016x}",
        hasher.finish()
    );
}

/// Hashes each file's name and content, in sorted order so that every machine agrees.
fn hash_dir(dir: &Path, hasher: &mut DefaultHasher) {
    let mut paths: Vec<PathBuf> = fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("cannot read {}: {e}", dir.display()))
        .map(|entry| entry.expect("read a directory entry").path())
        .collect();
    paths.sort();
    for path in paths {
        if path.is_dir() {
            hash_dir(&path, hasher);
        } else {
            path.file_name().hash(hasher);
            fs::read(&path)
                .unwrap_or_else(|e| panic!("cannot read {}: {e}", path.display()))
                .hash(hasher);
        }
    }
}
