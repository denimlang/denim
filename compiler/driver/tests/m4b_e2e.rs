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
