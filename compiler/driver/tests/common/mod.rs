//! Shared helpers for `denim-driver` end-to-end tests: temp dirs, clang detection,
//! and the sanitizer build/run helpers.
//!
//! Each test binary that does `mod common;` compiles its own copy, so unused helpers are allowed.

#![allow(dead_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Condvar, Mutex, OnceLock};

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

/// The proof store all programs of this test process share, so that std is proved once and not
/// for every program. It starts empty in each process: a store kept between runs would hide a
/// prover that got worse. `denim-certify` still checks every proof taken from it.
fn proof_store_dir() -> &'static Path {
    static DIR: OnceLock<PathBuf> = OnceLock::new();
    DIR.get_or_init(|| {
        let exe = std::env::current_exe().expect("path of the test binary");
        let name = exe.file_stem().expect("name of the test binary");
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
            .join("proofs")
            .join(name);
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create the shared proof store");
        dir
    })
}

/// Makes `cmd` use the shared proof store, without a size cap.
pub fn share_proofs(cmd: &mut Command) -> &mut Command {
    cmd.env("DENIM_PROOF_STORE_DIR", proof_store_dir())
        .env("DENIM_PROOF_STORE_MAX_BYTES", u64::MAX.to_string())
}

/// The shared proof store for programs compiled inside the test process.
pub fn proof_store() -> denim_prove::ProofStore {
    denim_prove::ProofStore::in_dir(
        proof_store_dir().to_path_buf(),
        u64::MAX,
        denim_prove::store::PROVER_VERSION,
    )
}

/// Command for the built `denim` binary with the shared proof store and strict certificate
/// verification (`DENIM_STRICT_CERTIFY=1`).
pub fn denim_cmd() -> Command {
    let mut cmd = Command::new(denim_bin());
    share_proofs(&mut cmd).env("DENIM_STRICT_CERTIFY", "1");
    cmd
}

/// How many programs are compiled and run at once: `RUST_TEST_THREADS`, which
/// `.cargo/config.toml` sets.
fn test_jobs() -> usize {
    static JOBS: OnceLock<usize> = OnceLock::new();
    *JOBS.get_or_init(|| {
        std::env::var("RUST_TEST_THREADS")
            .ok()
            .and_then(|s| s.trim().parse().ok())
            .filter(|&n| n > 0)
            .unwrap_or(6)
    })
}

static BUSY: Mutex<usize> = Mutex::new(0);
static FREED: Condvar = Condvar::new();

/// One of the `test_jobs()` places, shared by every `run_in_parallel` of the process.
struct Job;

impl Job {
    fn wait() -> Self {
        let mut busy = BUSY.lock().expect("lock job count");
        while *busy >= test_jobs() {
            busy = FREED.wait(busy).expect("wait for a free job");
        }
        *busy += 1;
        Self
    }
}

impl Drop for Job {
    fn drop(&mut self) {
        if let Ok(mut busy) = BUSY.lock() {
            *busy -= 1;
        }
        FREED.notify_one();
    }
}

/// Runs `f` over every item in `items`, at most `test_jobs()` at once in the whole process.
/// Returns all failure messages pushed by `f`, sorted for stable output.
/// Any panic in a worker propagates when `thread::scope` joins.
pub fn run_in_parallel<T: Sync, F>(items: &[T], f: F) -> Vec<String>
where
    F: Fn(&T, &mut Vec<String>) + Sync,
{
    if items.is_empty() {
        return Vec::new();
    }
    let worker_count = test_jobs().min(items.len());
    let next_idx = AtomicUsize::new(0);
    let failures: Mutex<Vec<String>> = Mutex::new(Vec::new());

    std::thread::scope(|scope| {
        for _ in 0..worker_count {
            scope.spawn(|| {
                let mut local = Vec::new();
                loop {
                    let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                    let Some(item) = items.get(idx) else {
                        break;
                    };
                    let _job = Job::wait();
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
        .args(emitted_shims(&c_out))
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
            listed_os: denim_sema::ListedOs::ALL,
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
            ..denim_lower::LowerOptions::default()
        },
    );
    mir.test_harness = is_test;
    let c_code = denim_cgen::emit_c(&mir);
    let shims = write_std_shims(dir, &denim_cgen::build_shim_files(&mir, &[]));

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
        .args(&shims)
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

/// Writes the shims of the C that std binds for itself into `dir`. A harness compiles them
/// along with the program's C file, which calls them.
pub fn write_std_shims(dir: &Path, shims: &[denim_cgen::ShimFile]) -> Vec<PathBuf> {
    shims
        .iter()
        .map(|shim| {
            let path = dir.join(format!("{}.c", shim.pkg));
            fs::write(&path, &shim.source).expect("write shim");
            path
        })
        .collect()
}

/// The shim files `denim build --emit-c` wrote beside `c_out`.
pub fn emitted_shims(c_out: &Path) -> Vec<PathBuf> {
    let prefix = format!(
        "{}.ext_",
        c_out.file_stem().expect("emitted C name").to_string_lossy()
    );
    let dir = c_out.parent().expect("emitted C folder");
    fs::read_dir(dir)
        .expect("read emitted C folder")
        .filter_map(|entry| Some(entry.ok()?.path()))
        .filter(|p| {
            let name = p.file_name().unwrap_or_default().to_string_lossy();
            name.starts_with(&prefix) && name.ends_with(".c")
        })
        .collect()
}
