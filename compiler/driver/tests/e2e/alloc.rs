//! Allocation and arenas: `with Alloc`, `Alloc.none`, arena escape diagnostics.

use crate::common::{TempDir, proto_bin, temp_dir};
use std::fs;
use std::process::Command;

// spec: CNT-05, CAP-05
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

// spec: CAP-05, CAP-07, LEX-12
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

// spec: CAP-05, CNT-10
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
            && stderr.contains("fix │ kept = xs.clone_in(mem.heap)"),
        "unexpected arena diagnostic:\n{stderr}"
    );
}

// spec: CAP-05, CNT-10
#[test]
fn m5a_arena_escape_in_two_package_m4_tour_names_local_alloc_line() {
    let dir = temp_dir("m4-tour-escape");
    let helper_dir = dir.join("helper");
    let app_dir = dir.join("app");
    fs::create_dir_all(&helper_dir).expect("mkdir helper");
    fs::create_dir_all(&app_dir).expect("mkdir app");

    fs::write(
        helper_dir.join("package.toml"),
        "[package]\nname = \"helper\"\nversion = \"0.1.0\"\n",
    )
    .expect("write helper manifest");
    fs::write(
        helper_dir.join("lib.pk"),
        "\
use std.fs

pub fn load(path: string) -> Result[string, fs.Error] {
    return fs.read(path)
}
",
    )
    .expect("write helper/lib.pk");

    fs::write(
        app_dir.join("package.toml"),
        "\
[package]
name = \"app\"
version = \"0.1.0\"

[deps]
helper = { path = \"../helper\", allow = [\"fs\"] }
",
    )
    .expect("write app manifest");
    // Exact `archive/tours/m4.md` "The escape" program:
    // L20: with Alloc(arena) {
    // L21:     msg := "config has {n} bytes"
    // L23:     last = msg
    // L27: print(last)
    fs::write(
        app_dir.join("main.pk"),
        "\
use std.fake
use std.mem
use helper

enum ConfigErr { Empty }

fn read_config() -> Result[int, _] {
    text := helper.load(\"cfg.txt\")?
    if text.len == 0 { return Err(ConfigErr.Empty) }
    return Ok(text.len)
}

fn main() -> Result[void, _] {
    mut disk := fake.Disk.new()
    disk.add(\"cfg.txt\", \"port=80\")
    mut last := \"\"
    with Fs(disk.fs()) {
        n := read_config()?
        with arena := mem.Arena.new(4096) {
            with Alloc(arena) {
                msg := \"config has {n} bytes\"
                print(msg)
                last = msg
            }
        }
    }
    print(last)
    return Ok()
}
",
    )
    .expect("write app/main.pk");

    let out = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["check", "."])
        .current_dir(&app_dir)
        .output()
        .expect("proto check .");
    let _ = fs::remove_dir_all(&dir);
    assert!(!out.status.success(), "expected arena escape error");
    let stderr = String::from_utf8_lossy(&out.stderr);
    let expected = "\
main.pk:23:24: value cannot leave the arena block
   23 │ last = msg
      │        ─── allocated in the arena on line 21; arena block starts on line 20
  fix │ last = msg.clone_in(mem.heap)
";
    assert_eq!(stderr, expected, "exact diagnostic mismatch:\n{stderr}");
}
