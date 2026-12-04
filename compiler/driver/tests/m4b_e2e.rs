//! M4b end-to-end tests: proved allocating ghost inside `with Alloc.none`,
//! allocation-free `io.stderr().write("{x=}\n")` with stdout-before-stderr ordering,
//! and `{p=}` fix rendering.

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

static TMP_SEQ: AtomicUsize = AtomicUsize::new(0);

fn proto_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_proto"))
}

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let dir = std::env::temp_dir().join(format!(
            "proto-m4b-e2e-{tag}-{}-{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn proved_allocating_ghost_inside_alloc_none_is_erased_and_runs_cleanly() {
    let source = "\
fn check_non_empty(xs: [..]int) -> int {
    with Alloc.none {
        // `before` allocates via `.clone()`, but the assert is trivially proved
        // (`before.len >= 0`), so the prover erases both assert and ghost before codegen.
        before := xs.clone()
        assert(before.len >= 0)
        return xs.len
    }
}

fn main() {
    mut xs := [..]int{}
    xs.push(10)
    xs.push(20)
    print(\"len={check_non_empty(xs)}\")
}
";
    let tmp = TempDir::new("proved_ghost");
    let pk = tmp.0.join("proved_ghost.pk");
    fs::write(&pk, source).expect("write pk");

    let out = Command::new(proto_bin())
        .args(["run", pk.to_str().unwrap()])
        .output()
        .expect("run proto");
    assert!(
        out.status.success(),
        "expected proved allocating ghost in `with Alloc.none` to pass:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout), "len=2\n");
}

#[test]
fn alloc_none_stderr_debug_write_flushes_stdout_and_never_allocates() {
    let source = "\
use std.io

struct Pair {
    a: int
    b: int
}

fn main() {
    p := Pair{ a: 1, b: 2 }
    with Alloc.none {
        print(\"first\")
        _ := io.stderr().write(\"second: {p=}\\n\")
    }
}
";
    let tmp = TempDir::new("stderr_dbg");
    let pk = tmp.0.join("stderr_dbg.pk");
    let bin = tmp.0.join("stderr_dbg");
    fs::write(&pk, source).expect("write pk");

    let build = Command::new(proto_bin())
        .args(["build", pk.to_str().unwrap(), "-o", bin.to_str().unwrap()])
        .output()
        .expect("build");
    assert!(
        build.status.success(),
        "build failed: {}",
        String::from_utf8_lossy(&build.stderr)
    );

    let combined = Command::new("sh")
        .args(["-c", &format!("{} 2>&1", bin.display())])
        .output()
        .expect("run piped");
    assert!(combined.status.success());
    let text = String::from_utf8_lossy(&combined.stdout);
    assert_eq!(text, "first\nsecond: p = Pair{a: 1, b: 2}\n");
}

#[test]
fn arena_escape_diagnostic_names_alloc_line_and_shows_clone_in_code_fix() {
    let source = "\
use std.mem

fn main() {
    arena := mem.Arena.new(1024)
    mut kept := [..]int{}
    with Alloc(arena) {
        mut xs := [..]int{}
        xs.push(1)
        kept = xs
    }
    _ := kept
}
";
    let tmp = TempDir::new("arena_fix");
    let pk = tmp.0.join("arena_fix.pk");
    fs::write(&pk, source).expect("write pk");

    let out = Command::new(proto_bin())
        .args(["check", pk.to_str().unwrap()])
        .output()
        .expect("check");
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("allocated in the arena on line 7")
            && stderr.contains("fix │         kept = xs.clone_in(mem.heap)"),
        "unexpected arena diagnostic:\n{stderr}"
    );
}

#[cfg(unix)]
#[test]
fn proto_run_reports_signal_crash_and_exits_128_plus_sig() {
    let source = "fn main() {}\n";
    let tmp = TempDir::new("sigsegv");
    let cache_dir = tmp.0.join("cache");
    let pk = tmp.0.join("sig.pk");
    fs::write(&pk, source).expect("write pk");

    let warm = Command::new(proto_bin())
        .env("PROTO_CACHE_DIR", &cache_dir)
        .args(["run", pk.to_str().unwrap()])
        .output()
        .expect("warm run");
    assert!(warm.status.success());

    let crash_c = tmp.0.join("crash.c");
    let crash_bin = tmp.0.join("crash_bin");
    fs::write(
        &crash_c,
        "#include <signal.h>\nint main(void) { raise(SIGSEGV); return 0; }\n",
    )
    .expect("write crash.c");
    let cc = Command::new("clang")
        .arg(&crash_c)
        .arg("-o")
        .arg(&crash_bin)
        .status()
        .expect("clang crash");
    assert!(cc.success());

    let mut replaced = false;
    for entry in fs::read_dir(&cache_dir).expect("read cache dir").flatten() {
        let path = entry.path();
        if path.extension().is_none() && path.is_file() {
            fs::copy(&crash_bin, &path).expect("overwrite cached binary");
            replaced = true;
            break;
        }
    }
    assert!(replaced, "expected cached binary in {}", cache_dir.display());

    let crashed = Command::new(proto_bin())
        .env("PROTO_CACHE_DIR", &cache_dir)
        .args(["run", pk.to_str().unwrap()])
        .output()
        .expect("run crashed");
    assert_eq!(crashed.status.code(), Some(128 + 11));
    let stderr = String::from_utf8_lossy(&crashed.stderr);
    assert!(
        stderr.contains("program crashed: segmentation fault (signal 11)"),
        "unexpected crash stderr:\n{stderr}"
    );
}

