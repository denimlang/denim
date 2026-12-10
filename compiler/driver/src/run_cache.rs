//! Per-file binary cache for `proto run`.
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
    pub dir: PathBuf,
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
    ) -> std::io::Result<Self> {
        let dir = resolve_cache_dir()?;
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
        let mut chunks: Vec<&[u8]> = vec![
            env!("CARGO_PKG_VERSION").as_bytes(),
            b"\0",
            exe_stamp.as_bytes(),
            b"\0",
        ];
        for flag in crate::CLANG_BUILD_FLAGS {
            chunks.push(flag.as_bytes());
            chunks.push(b"\0");
        }
        chunks.extend_from_slice(&[file_name.as_bytes(), b"\0", source.as_bytes()]);
        let content_hash = fnv1a_128_hex(&chunks);
        Ok(Self {
            dir,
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

    /// Atomically replaces the cached binary, hints, and content hash stamp.
    pub(crate) fn commit(&self, tmp_bin: &Path, hints: Option<&str>) -> std::io::Result<()> {
        fs::rename(tmp_bin, &self.bin_path)?;
        let tmp_dsym = dsym_path_for(tmp_bin);
        if tmp_dsym.exists() {
            let dst_dsym = dsym_path_for(&self.bin_path);
            let _ = fs::remove_dir_all(&dst_dsym);
            if fs::rename(&tmp_dsym, &dst_dsym).is_err() {
                let _ = fs::remove_dir_all(&tmp_dsym);
            }
        }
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

fn dsym_path_for(bin: &Path) -> PathBuf {
    let mut os = bin.as_os_str().to_os_string();
    os.push(".dSYM");
    PathBuf::from(os)
}

fn resolve_cache_dir() -> std::io::Result<PathBuf> {
    if let Ok(override_dir) = env::var("PROTO_CACHE_DIR")
        && !override_dir.is_empty()
    {
        let dir = PathBuf::from(override_dir);
        fs::create_dir_all(&dir)?;
        return Ok(dir);
    }

    if let Some(primary) = default_platform_cache_dir()
        && fs::create_dir_all(&primary).is_ok()
    {
        return Ok(primary);
    }

    let fallback = env::temp_dir().join("proto-cache").join("run");
    fs::create_dir_all(&fallback)?;
    Ok(fallback)
}

fn default_platform_cache_dir() -> Option<PathBuf> {
    if cfg!(target_os = "macos") {
        let home = env::var_os("HOME")?;

        // TODO: Why does the args first arg is a cache name?
        return Some(PathBuf::from(home).join("Library/Caches/proto/run"));
    }
    if let Ok(xdg) = env::var("XDG_CACHE_HOME")
        && !xdg.is_empty()
    {
        return Some(PathBuf::from(xdg).join("proto/run"));
    }
    let home = env::var_os("HOME")?;
    Some(PathBuf::from(home).join(".cache/proto/run"))
}

/// Identifies the running `proto` binary so dev rebuilds invalidate cached binaries even when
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
fn fnv1a_128_hex(chunks: &[&[u8]]) -> String {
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
