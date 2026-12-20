//! Shared helpers for `denim-driver` end-to-end tests: temp dirs, clang detection,
//! and the sanitizer build/run helpers.
//!
//! Each test binary that does `mod common;` compiles its own copy, so unused helpers are allowed.

#![allow(dead_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

static TEMP_SEQ: AtomicUsize = AtomicUsize::new(0);

fn sanitize_component(tag: &str) -> String {
    tag.chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '-' || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect()
}

/// Workspace `target/` directory, honoring `CARGO_TARGET_DIR` when set.
pub fn target_dir() -> PathBuf {
    if let Some(dir) = std::env::var_os("CARGO_TARGET_DIR").filter(|s| !s.is_empty()) {
        return PathBuf::from(dir);
    }
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("Denim workspace root")
        .join("target")
}

fn create_test_dir(suite: &str, tag: &str) -> PathBuf {
    let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = target_dir()
        .join("test-bins")
        .join(sanitize_component(suite))
        .join(format!(
            "{}-{}-{seq}",
            sanitize_component(tag),
            std::process::id()
        ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create test-bins dir");
    dir
}

/// A unique per-test directory under `target/test-bins/<suite>/<tag>-<pid>-<seq>/`.
/// Removed on drop when the test passes; kept (printing its path to stderr) when the test panics
/// or when marked via [`TestDir::keep`].
pub struct TestDir {
    path: PathBuf,
    keep: bool,
}

impl TestDir {
    pub fn new(suite: &str, tag: &str) -> Self {
        Self {
            path: create_test_dir(suite, tag),
            keep: false,
        }
    }

    pub fn path(&self) -> &Path {
        &self.path
    }

    /// Prevents removal on drop (used when a test harness returns `Err` instead of panicking).
    pub fn keep(&mut self) {
        self.keep = true;
    }
}

impl std::ops::Deref for TestDir {
    type Target = Path;

    fn deref(&self) -> &Self::Target {
        &self.path
    }
}

impl AsRef<Path> for TestDir {
    fn as_ref(&self) -> &Path {
        &self.path
    }
}

impl AsRef<std::ffi::OsStr> for TestDir {
    fn as_ref(&self) -> &std::ffi::OsStr {
        self.path.as_os_str()
    }
}

impl Drop for TestDir {
    fn drop(&mut self) {
        if self.keep {
            return;
        }
        if std::thread::panicking() {
            eprintln!("test failed; keeping test dir: {}", self.path.display());
        } else {
            let _ = fs::remove_dir_all(&self.path);
        }
    }
}

/// Creates an empty, unique per-test dir under `target/test-bins/<prefix>/`.
/// Removed automatically when the test passes; kept on failure.
pub fn temp_dir_with_prefix(prefix: &str, tag: &str) -> TestDir {
    TestDir::new(prefix, tag)
}

/// Per-test dir under `target/test-bins/e2e/`.
pub fn temp_dir(tag: &str) -> TestDir {
    TestDir::new("e2e", tag)
}

/// A unique per-test dir under `target/test-bins/e2e/` with public `PathBuf` field `.0`.
/// Removed when the test passes; kept (printing its path) if the test panics.
pub struct TempDir(pub PathBuf);

impl TempDir {
    pub fn new(tag: &str) -> Self {
        Self(create_test_dir("e2e", tag))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        if std::thread::panicking() {
            eprintln!("test failed; keeping test dir: {}", self.0.display());
        } else {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
}

/// True when `clang` runs.
pub fn clang_available() -> bool {
    clang_runs()
}

/// True when `clang --version` succeeds.
pub fn clang_runs() -> bool {
    Command::new("clang")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

/// Path of the built `denim` binary.
pub fn denim_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_denim"))
}

/// Command for the built `denim` binary with the per-user proof store disabled (`DENIM_PROOF_STORE_DIR=off`)
/// and strict certificate verification enabled (`DENIM_STRICT_CERTIFY=1`).
pub fn denim_cmd() -> Command {
    let mut cmd = Command::new(denim_bin());
    cmd.env("DENIM_PROOF_STORE_DIR", "off");
    cmd.env("DENIM_STRICT_CERTIFY", "1");
    cmd
}

/// Runs `f` over every item in `items` across `available_parallelism()` scoped worker threads.
/// Returns all failure messages pushed by `f`, sorted for stable output.
/// Any panic in a worker propagates when `thread::scope` joins.
pub fn run_in_parallel<T: Sync, F>(items: &[T], f: F) -> Vec<String>
where
    F: Fn(&T, &mut Vec<String>) + Sync,
{
    if items.is_empty() {
        return Vec::new();
    }
    let worker_count = std::thread::available_parallelism()
        .map(std::num::NonZeroUsize::get)
        .unwrap_or(4)
        .min(items.len());
    let next_idx = AtomicUsize::new(0);
    let failures: std::sync::Mutex<Vec<String>> = std::sync::Mutex::new(Vec::new());

    std::thread::scope(|scope| {
        for _ in 0..worker_count {
            scope.spawn(|| {
                let mut local = Vec::new();
                loop {
                    let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                    let Some(item) = items.get(idx) else {
                        break;
                    };
                    f(item, &mut local);
                }
                if !local.is_empty() {
                    failures.lock().expect("lock failures").extend(local);
                }
            });
        }
    });

    let mut failures = failures.into_inner().expect("unwrap failures");
    failures.sort();
    failures
}

/// clang flags for compiling emitted C with AddressSanitizer, UBSan, and runtime leak checks.
pub const CLANG_SAN_FLAGS: &[&str] = &[
    "-std=c11",
    "-Wall",
    "-Wextra",
    "-Werror",
    "-pedantic",
    "-fno-strict-aliasing",
    "-ffp-contract=off",
    "-fno-math-errno",
    "-fsanitize=undefined,address",
    "-fno-omit-frame-pointer",
    "-DDENIM_CHECK_LEAKS",
];

/// Builds `src` with `denim build --emit-c`, compiles the emitted C with sanitizers, and runs
/// both binaries. Returns `(emitted C text, plain run output, sanitized run output)`.
pub fn build_emit_and_run_san(src: &Path, dir: &Path, stem: &str) -> (String, Output, Output) {
    let c_out = dir.join(format!("{stem}.c"));
    let bin = dir.join(stem);
    let san_bin = dir.join(format!("{stem}_san"));
    let build = denim_cmd()
        .args([
            "build",
            src.to_str().unwrap(),
            "--emit-c",
            c_out.to_str().unwrap(),
            "-o",
            bin.to_str().unwrap(),
        ])
        .output()
        .expect("denim build");
    assert!(
        build.status.success(),
        "denim build failed:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let c_text = fs::read_to_string(&c_out).expect("read emitted C");
    let run = Command::new(&bin).output().expect("run built binary");
    let san = Command::new("clang")
        .args(CLANG_SAN_FLAGS)
        .arg(&c_out)
        .arg("-o")
        .arg(&san_bin)
        .output()
        .expect("clang san");
    assert!(
        san.status.success(),
        "clang san failed:\n{}\nC:\n{c_text}",
        String::from_utf8_lossy(&san.stderr)
    );
    let san_run = Command::new(&san_bin).output().expect("run san binary");
    (c_text, run, san_run)
}

/// Compiles `src` to C with the prover on, builds it under sanitizers, runs it and returns stdout.
pub fn compile_and_run_sanitized(dir: &std::path::Path, src: &str, is_test: bool) -> String {
    let checked = denim_sema::check_workspace_with_options(
        src,
        &[denim_sema::PackageInput {
            name: None,
            is_root: true,
            int_width: denim_sema::IntWidth::Portable32Or64,
            allowed: denim_sema::AllowedCaps::all(),
            dep_alias: None,
            dep_path: None,
            manifest_path: None,
            dep_line: None,
            deps: std::collections::HashMap::new(),
            test_deps: std::collections::HashMap::new(),
            files: vec![denim_syntax::parse(src).file],
        }],
        denim_sema::WorkspaceOptions {
            oom_error: false,
            is_test_build: is_test,
            std_offsets: Vec::new(),
            std_sources: Vec::new(),
        },
    );
    assert!(
        checked.errors.is_empty(),
        "sema errors: {:?}",
        checked.errors
    );
    let mut mir = denim_mir::lower("m4d_errors_and_tests.den", src, &checked.module);
    denim_lower::insert_drops(&mut mir);
    let check_errs = denim_check::check_module(src, &mut mir);
    assert!(check_errs.is_empty(), "check errors: {check_errs:?}");
    let (_, cert) = denim_prove::prove_module_with_cert(&mut mir);
    let report = denim_certify::certify_module(&mut mir, &cert);
    assert_eq!(report.rejected_checks, 0, "{:?}", report.rejections);
    denim_lower::lower_module(
        &mut mir,
        denim_lower::LowerOptions {
            is_test_build: is_test,
        },
    );
    mir.test_harness = is_test;
    let c_code = denim_cgen::emit_c(&mir);

    let tag = if is_test { "test" } else { "main" };
    let c_path = dir.join(format!("m4d_{tag}.c"));
    let bin_path = dir.join(format!("m4d_{tag}"));
    fs::write(&c_path, &c_code).expect("write c");
    let cc = Command::new("clang")
        .args([
            "-std=c11",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-pedantic",
            "-fno-strict-aliasing",
            "-ffp-contract=off",
            "-fno-math-errno",
            "-fsanitize=undefined,address",
            "-fno-omit-frame-pointer",
            "-DDENIM_CHECK_LEAKS",
        ])
        .arg(&c_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .expect("clang");
    assert!(
        cc.status.success(),
        "clang ({tag}) failed:\n{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let mut exec = Command::new(&bin_path);
    if is_test {
        exec.arg("0");
    }
    let out = exec.output().expect("exec");
    assert!(
        out.status.success(),
        "sanitized run ({tag}) failed:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}
