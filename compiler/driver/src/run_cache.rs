//! Per-file binary cache for `denim run`.
//!
//! Keeps at most one compiled binary per absolute source path: `<cache>/<path_hash>`
//! alongside `<cache>/<path_hash>.hash` storing the hash of the source and compiler version.
//! Rebuilds only when the source or compiler changes, replacing the old binary in place.

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::UNIX_EPOCH;

/// Cache entry paths for one source file.
pub(crate) struct RunCacheEntry {
    pub bin_path: PathBuf,
    pub stamp_path: PathBuf,
    pub content_hash: String,
}

impl RunCacheEntry {
    /// Resolves the cache location and computes the path key and content hash for `source_path`.
    pub(crate) fn for_source(
        source_path: &Path,
        file_name: &str,
        source: &str,
        mode: crate::BuildMode,
    ) -> std::io::Result<Self> {
        let dir = resolve_cache_dir(mode)?;
        let abs = fs::canonicalize(source_path).unwrap_or_else(|_| {
            if source_path.is_absolute() {
                source_path.to_path_buf()
            } else {
                env::current_dir()
                    .map(|cwd| cwd.join(source_path))
                    .unwrap_or_else(|_| source_path.to_path_buf())
            }
        });
        let path_key = fnv1a_128_hex(&[abs.to_string_lossy().as_bytes()]);
        let bin_name = if cfg!(windows) {
            format!("{path_key}.exe")
        } else {
            path_key.clone()
        };
        let bin_path = dir.join(bin_name);
        let stamp_path = dir.join(format!("{path_key}.hash"));
        let exe_stamp = compiler_exe_stamp();
        let toolchain_stamp = crate::toolchain::Toolchain::find().cache_stamp();
        let content_hash = content_hash_for(&exe_stamp, &toolchain_stamp, mode, file_name, source);
        Ok(Self {
            bin_path,
            stamp_path,
            content_hash,
        })
    }

    /// Returns `true` if a cached binary exists and matches `self.content_hash`.
    pub(crate) fn is_fresh(&self) -> bool {
        self.bin_path.is_file()
            && fs::read_to_string(&self.stamp_path).is_ok_and(|stored| {
                stored
                    .split_once('\n')
                    .map_or(stored.trim(), |(h, _)| h.trim())
                    == self.content_hash
            })
    }

    /// Returns any cached hints recorded alongside the fresh binary.
    pub(crate) fn read_cached_hints(&self) -> Option<String> {
        let s = fs::read_to_string(&self.stamp_path).ok()?;
        let (_, hints) = s.split_once('\n')?;
        if hints.is_empty() {
            None
        } else {
            Some(hints.to_string())
        }
    }

    pub(crate) fn c_path(&self) -> PathBuf {
        self.bin_path.with_extension("c")
    }

    pub(crate) fn obj_path(&self) -> PathBuf {
        self.bin_path.with_extension("o")
    }

    /// Atomically updates the content hash stamp and cached hints for the compiled binary.
    pub(crate) fn write_stamp(&self, hints: Option<&str>) -> std::io::Result<()> {
        let tmp_stamp = self
            .stamp_path
            .with_extension(format!("hash.tmp-{}", std::process::id()));
        let mut stamp_body = self.content_hash.clone();
        if let Some(h) = hints
            && !h.is_empty()
        {
            stamp_body.push('\n');
            stamp_body.push_str(h);
        }
        fs::write(&tmp_stamp, &stamp_body)?;
        fs::rename(&tmp_stamp, &self.stamp_path)
    }
}

pub(crate) fn resolve_cache_dir(mode: crate::BuildMode) -> std::io::Result<PathBuf> {
    if let Ok(override_dir) = env::var("DENIM_CACHE_DIR")
        && !override_dir.is_empty()
    {
        let dir = PathBuf::from(override_dir).join(mode.dir_name());
        fs::create_dir_all(&dir)?;
        return Ok(dir);
    }

    if let Some(primary) = default_platform_cache_dir().map(|p| p.join(mode.dir_name()))
        && fs::create_dir_all(&primary).is_ok()
    {
        return Ok(primary);
    }

    let fallback = env::temp_dir()
        .join("denim-cache")
        .join("run")
        .join(mode.dir_name());
    fs::create_dir_all(&fallback)?;
    Ok(fallback)
}

/// Where the runtimes compiled for a target are kept, beside the `run` cache.
pub(crate) fn runtime_cache_dir() -> std::io::Result<PathBuf> {
    let base = match env::var_os("DENIM_CACHE_DIR").filter(|dir| !dir.is_empty()) {
        Some(dir) => PathBuf::from(dir),
        None => default_platform_cache_dir()
            .and_then(|run| run.parent().map(Path::to_path_buf))
            .unwrap_or_else(|| env::temp_dir().join("denim-cache")),
    };
    let dir = base.join("rt");
    fs::create_dir_all(&dir)?;
    Ok(dir)
}

fn default_platform_cache_dir() -> Option<PathBuf> {
    if cfg!(target_os = "macos") {
        let home = env::var_os("HOME")?;

        // TODO: Why does the args first arg is a cache name?
        return Some(PathBuf::from(home).join("Library/Caches/denim/run"));
    }
    if let Ok(xdg) = env::var("XDG_CACHE_HOME")
        && !xdg.is_empty()
    {
        return Some(PathBuf::from(xdg).join("denim/run"));
    }
    // Windows has no `HOME`, and its temporary folder, the fallback, is cleared.
    if cfg!(windows)
        && let Some(local) = env::var_os("LOCALAPPDATA").filter(|dir| !dir.is_empty())
    {
        return Some(PathBuf::from(local).join("denim").join("run"));
    }
    let home = env::var_os("HOME")?;
    Some(PathBuf::from(home).join(".cache/denim/run"))
}

/// Identifies the running `denim` binary so dev rebuilds invalidate cached binaries even when
/// `CARGO_PKG_VERSION` has not changed.
fn compiler_exe_stamp() -> String {
    let Ok(exe) = env::current_exe() else {
        return String::new();
    };
    let Ok(meta) = fs::metadata(exe) else {
        return String::new();
    };
    let len = meta.len();
    let mtime = meta
        .modified()
        .ok()
        .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
        .map_or(0, |d| d.as_nanos());
    format!("{len}:{mtime}")
}

/// Deterministic 128-bit FNV-1a hash formatted as 32 lowercase hex digits.
pub(crate) fn fnv1a_128_hex(chunks: &[&[u8]]) -> String {
    const OFFSET: u128 = 0x6c62_272e_07bb_0142_62b8_2175_6295_c58d;
    const PRIME: u128 = 0x0000_0000_0100_0000_0000_0000_0000_013b;
    let mut hash = OFFSET;
    for chunk in chunks {
        for &byte in *chunk {
            hash ^= u128::from(byte);
            hash = hash.wrapping_mul(PRIME);
        }
    }
    format!("{hash:032x}")
}

fn content_hash_for(
    exe_stamp: &str,
    toolchain_stamp: &str,
    mode: crate::BuildMode,
    file_name: &str,
    source: &str,
) -> String {
    let mut chunks: Vec<&[u8]> = vec![
        env!("CARGO_PKG_VERSION").as_bytes(),
        b"\0",
        exe_stamp.as_bytes(),
        b"\0",
        toolchain_stamp.as_bytes(),
        b"\0",
    ];
    for flag in mode.clang_c_flags() {
        chunks.push(flag.as_bytes());
        chunks.push(b"\0");
    }
    chunks.extend_from_slice(&[file_name.as_bytes(), b"\0", source.as_bytes()]);
    fnv1a_128_hex(&chunks)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn toolchain_change_invalidates_run_cache_hash() {
        let a = content_hash_for(
            "100:1",
            "\nbundle /x/denim-cc:10:1",
            crate::BuildMode::Debug,
            "main.den",
            "fn main() {}",
        );
        let b = content_hash_for(
            "100:1",
            "\nbundle /x/denim-cc:10:2",
            crate::BuildMode::Debug,
            "main.den",
            "fn main() {}",
        );
        let c = content_hash_for(
            "100:1",
            "\ncc gcc ",
            crate::BuildMode::Debug,
            "main.den",
            "fn main() {}",
        );
        assert_ne!(a, b);
        assert_ne!(a, c);
        assert_ne!(b, c);
    }
}
