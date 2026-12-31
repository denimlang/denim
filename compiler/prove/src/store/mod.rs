//! Per-user, size-capped proof store caching verified linear certificates.
//!
//! Cached certificates skip prover search only: `denim-certify` still independently re-checks
//! every cached certificate before any `MirStmt::Check` is marked `certified = true`.

pub mod codec;
pub mod key;
#[cfg(test)]
mod tests;

use std::collections::HashSet;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

use denim_certify::linear::LinearFnCert;

/// Prover version tag included in every proof-store key.
pub const PROVER_VERSION: &str = "l1-v4";
/// Default maximum disk size of the per-user proof store (64 MiB).
pub const DEFAULT_MAX_BYTES: u64 = 64 * 1024 * 1024;
/// Environment variable overriding the proof store directory (`none` / `off` disables disk I/O).
pub const PROOF_STORE_DIR_ENV: &str = "DENIM_PROOF_STORE_DIR";
/// Environment variable overriding the proof store byte cap (`u64::MAX` means no cap).
pub const PROOF_STORE_MAX_BYTES_ENV: &str = "DENIM_PROOF_STORE_MAX_BYTES";

static TMP_SEQ: AtomicUsize = AtomicUsize::new(0);

/// Cache hit/miss/write/eviction counters recorded by a [`ProofStore`] session.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct ProofStoreStats {
    pub hits: usize,
    pub misses: usize,
    pub writes: usize,
    pub evictions: usize,
}

/// Per-user, size-capped certificate store keyed by body + contracts + callee summaries + prover version.
///
/// One handle serves one run. [`trim`](Self::trim) ends it, and never removes what the run
/// loaded or saved, since the next run of the same program needs exactly that: a program whose
/// proofs are larger than the cap leaves the store holding its proofs and nothing else.
#[derive(Debug, Clone)]
pub struct ProofStore {
    dir: Option<PathBuf>,
    max_bytes: u64,
    prover_version: String,
    stats: ProofStoreStats,
    /// The entry files this run loaded or saved.
    used: HashSet<PathBuf>,
}

impl ProofStore {
    /// Opens the default per-user proof store, respecting `DENIM_PROOF_STORE_DIR` and
    /// `DENIM_PROOF_STORE_MAX_BYTES`. Never fails a user build: falls back to disabled on I/O errors.
    #[must_use]
    pub fn open_default() -> Self {
        let max_bytes = env::var(PROOF_STORE_MAX_BYTES_ENV)
            .ok()
            .and_then(|s| s.trim().parse::<u64>().ok())
            .unwrap_or(DEFAULT_MAX_BYTES);
        let dir = resolve_store_dir();
        let prover_version = default_prover_version();
        Self {
            dir,
            max_bytes,
            prover_version,
            stats: ProofStoreStats::default(),
            used: HashSet::new(),
        }
    }

    /// Opens a proof store in an explicit directory with custom size cap and prover version.
    #[must_use]
    pub fn in_dir(dir: PathBuf, max_bytes: u64, prover_version: impl Into<String>) -> Self {
        let ready = fs::create_dir_all(&dir).ok().map(|()| dir);
        Self {
            dir: ready,
            max_bytes,
            prover_version: prover_version.into(),
            stats: ProofStoreStats::default(),
            used: HashSet::new(),
        }
    }

    /// Creates a disabled (no-op) store that performs no disk I/O.
    #[must_use]
    pub fn disabled() -> Self {
        Self {
            dir: None,
            max_bytes: 0,
            prover_version: PROVER_VERSION.to_string(),
            stats: ProofStoreStats::default(),
            used: HashSet::new(),
        }
    }

    /// Returns the prover version string hashed into keys.
    #[must_use]
    pub fn prover_version(&self) -> &str {
        &self.prover_version
    }

    /// Returns the active store directory, if enabled.
    #[must_use]
    pub fn dir(&self) -> Option<&Path> {
        self.dir.as_deref()
    }

    /// Returns cumulative hit/miss/write/eviction counts for this store handle.
    #[must_use]
    pub const fn stats(&self) -> ProofStoreStats {
        self.stats
    }

    /// Returns the on-disk path for `key` if the store is enabled.
    #[must_use]
    pub fn entry_path(&self, key: &str) -> Option<PathBuf> {
        Some(self.dir.as_ref()?.join(format!("{key}.cert")))
    }

    /// Loads a cached certificate bundle for `key`. Corrupt or unreadable files are treated as misses.
    pub fn load(&mut self, key: &str) -> Option<Vec<LinearFnCert>> {
        let path = self.entry_path(key)?;
        let Ok(bytes) = fs::read(&path) else {
            self.stats.misses += 1;
            return None;
        };
        let Some(certs) = codec::decode_cert_bundle(&bytes) else {
            // Corrupt or obsolete entry: ignore cleanly so the prover re-generates and overwrites it.
            let _ = fs::remove_file(&path);
            self.stats.misses += 1;
            return None;
        };
        touch_mtime(&path);
        self.stats.hits += 1;
        self.used.insert(path);
        Some(certs)
    }

    /// Atomically writes `certs` under `key`. The store may stay over `max_bytes` until
    /// [`trim`](Self::trim).
    pub fn save(&mut self, key: &str, certs: &[LinearFnCert]) {
        let Some(dir) = self.dir.as_deref() else {
            return;
        };
        if self.max_bytes == 0 {
            return;
        }
        let bytes = codec::encode_cert_bundle(certs);
        if bytes.len() as u64 > self.max_bytes {
            return;
        }
        let dst = dir.join(format!("{key}.cert"));
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let tmp = dir.join(format!("{key}.tmp-{}-{seq}", std::process::id()));
        if fs::write(&tmp, &bytes).is_err() {
            let _ = fs::remove_file(&tmp);
            return;
        }
        if fs::rename(&tmp, &dst).is_err() {
            let _ = fs::remove_file(&tmp);
            return;
        }
        self.stats.writes += 1;
        self.used.insert(dst);
    }

    /// Removes the oldest entries this run did not use until the store is within `max_bytes`.
    /// A run that wrote nothing leaves the store as it found it.
    pub fn trim(&mut self) {
        let Some(dir) = self.dir.as_deref() else {
            return;
        };
        if self.stats.writes > 0 {
            self.stats.evictions += enforce_size_cap(dir, self.max_bytes, &self.used);
        }
    }
}

fn touch_mtime(path: &Path) {
    if let Ok(file) = fs::OpenOptions::new().write(true).open(path) {
        let _ = file.set_modified(SystemTime::now());
    }
}

fn enforce_size_cap(dir: &Path, max_bytes: u64, keep: &HashSet<PathBuf>) -> usize {
    // Every run that writes would read the whole folder for nothing.
    if max_bytes == u64::MAX {
        return 0;
    }
    let Ok(entries) = fs::read_dir(dir) else {
        return 0;
    };
    let mut files: Vec<(PathBuf, u64, u128)> = Vec::new();
    let mut total: u64 = 0;
    for entry in entries.flatten() {
        let path = entry.path();
        if path.extension().and_then(|e| e.to_str()) != Some("cert") {
            continue;
        }
        let Ok(meta) = entry.metadata() else {
            continue;
        };
        if !meta.is_file() {
            continue;
        }
        let size = meta.len();
        let mtime = meta
            .modified()
            .ok()
            .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
            .map_or(0, |d| d.as_nanos());
        total = total.saturating_add(size);
        files.push((path, size, mtime));
    }
    if total <= max_bytes {
        return 0;
    }
    // Evict oldest `.cert` files first (tie-broken by path), never deleting one in `keep`.
    files.sort_by(|a, b| a.2.cmp(&b.2).then_with(|| a.0.cmp(&b.0)));
    let mut evicted = 0;
    for (path, size, _) in files {
        if total <= max_bytes {
            break;
        }
        if keep.contains(&path) {
            continue;
        }
        if fs::remove_file(&path).is_ok() {
            total = total.saturating_sub(size);
            evicted += 1;
        }
    }
    evicted
}

fn resolve_store_dir() -> Option<PathBuf> {
    if let Ok(override_dir) = env::var(PROOF_STORE_DIR_ENV) {
        let trimmed = override_dir.trim();
        if trimmed.eq_ignore_ascii_case("none") || trimmed.eq_ignore_ascii_case("off") {
            return None;
        }
        if !trimmed.is_empty() {
            let dir = PathBuf::from(trimmed);
            return fs::create_dir_all(&dir).ok().map(|()| dir);
        }
    }
    if let Some(primary) = default_platform_store_dir()
        && fs::create_dir_all(&primary).is_ok()
    {
        return Some(primary);
    }
    let fallback = env::temp_dir().join("denim-cache").join("proofs");
    fs::create_dir_all(&fallback).ok().map(|()| fallback)
}

fn default_platform_store_dir() -> Option<PathBuf> {
    if cfg!(target_os = "macos") {
        let home = env::var_os("HOME")?;
        return Some(PathBuf::from(home).join("Library/Caches/denim/proofs"));
    }
    if let Ok(xdg) = env::var("XDG_CACHE_HOME")
        && !xdg.is_empty()
    {
        return Some(PathBuf::from(xdg).join("denim/proofs"));
    }
    let home = env::var_os("HOME")?;
    Some(PathBuf::from(home).join(".cache/denim/proofs"))
}

/// Names the prover by a hash of its source, which `build.rs` computes. A changed prover starts
/// with no cached proofs, and a rebuild that leaves the prover alone keeps them.
fn default_prover_version() -> String {
    format!("{PROVER_VERSION}:{}", env!("DENIM_PROVER_SOURCE_HASH"))
}
