//! `--backend=llvm` on `denim build`, `run` and `test`.

use std::fs;
use std::path::Path;
use std::process::{Command, Output};

use crate::common::{clang_runs, denim_bin, denim_cmd, temp_dir};

/// Builds `source` in `dir` with `flags` and runs the program.
fn built_and_run(dir: &Path, source: &Path, flags: &[&str], name: &str) -> Output {
    let binary = dir.join(name);
    let build = Command::new(denim_bin())
        .current_dir(dir)
        .args(["build", "--debug"])
        .args(flags)
        .arg("-o")
        .arg(&binary)
        .arg(source)
        .output()
        .expect("run denim build");
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    Command::new(binary).output().expect("run the program")
}

#[test]
fn backend_llvm_builds_a_debug_program_that_behaves_as_the_c_one() {
    if !clang_runs() {
        return;
    }
    let dir = temp_dir("backend-llvm");
    let source = dir.path().join("sum.den");
    fs::write(
        &source,
        "struct Pair { a: int, b: int }\n\n\
         fn add(p: Pair) -> int { return p.a + p.b }\n\n\
         fn main() {\n\
         \x20   mut total := 0\n\
         \x20   for i in 0..4 { total += add(Pair{a: i, b: 1}) }\n\
         \x20   print(\"total {total}\")\n\
         \x20   xs := [1, 2, 3]\n\
         \x20   print(\"{xs[total]}\")\n\
         }\n",
    )
    .expect("write the source");
    let c = built_and_run(dir.path(), &source, &[], "c");
    let llvm = built_and_run(dir.path(), &source, &["--backend=llvm"], "llvm");
    assert_eq!(String::from_utf8_lossy(&llvm.stdout), "total 10\n");
    assert_eq!(
        llvm.status.code(),
        Some(i32::from(denim_cgen::TRAP_EXIT_CODE))
    );
    assert_eq!(llvm.stdout, c.stdout);
    assert_eq!(llvm.stderr, c.stderr);
}

const SMALL_FACTS: &str = "\
extern fn less8(x: i8) -> i8 {
    caps []
}
extern fn more8(x: u8) -> u8 {
    caps []
}
extern fn less16(x: i16) -> i16 {
    caps []
}
extern fn flip(x: bool) -> bool {
    caps []
}
";

const SMALL_H: &str = "\
#include <stdbool.h>
#include <stdint.h>
int8_t less8(int8_t x);
uint8_t more8(uint8_t x);
int16_t less16(int16_t x);
bool flip(bool x);
";

const SMALL_C: &str = "\
#include \"small.h\"
int8_t less8(int8_t x) { return (int8_t)(x - 1); }
uint8_t more8(uint8_t x) { return (uint8_t)(x + 100); }
int16_t less16(int16_t x) { return (int16_t)(x - 1); }
bool flip(bool x) { return !x; }
";

const SMALL_MAIN: &str = "
use small

fn main() {
    unsafe {
        print(\"{small.less8(-100)} {small.less8(-128)} {small.more8(200)}\")
        print(\"{small.less16(-32768)} {small.flip(true)} {small.flip(false)}\")
        a := small.less8(5)
        print(\"{int(a)} {a < i8(0)}\")
    }
}
";

/// C expects a small integer or `bool` already widened, by its own sign.
#[test]
fn backend_llvm_passes_small_integers_to_c_as_c_does() {
    if !clang_runs() {
        return;
    }
    let dir = temp_dir("backend-llvm-c");
    for (name, text) in [
        (
            "package.toml",
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\n\n[c.small]\nheaders = [\"small.h\"]\n",
        ),
        ("facts/small.facts", SMALL_FACTS),
        ("c/small.h", SMALL_H),
        ("c/small.c", SMALL_C),
        ("src/main.den", SMALL_MAIN),
    ] {
        let path = dir.path().join(name);
        fs::create_dir_all(path.parent().expect("a parent")).expect("create folders");
        fs::write(path, text).expect("write the package");
    }
    let llvm = built_and_run(dir.path(), dir.path(), &["--backend=llvm"], "llvm");
    assert_eq!(
        String::from_utf8_lossy(&llvm.stdout),
        "-101 127 44\n32767 false true\n4 false\n"
    );
}

#[test]
fn backend_llvm_needs_a_debug_build() {
    let out = Command::new(denim_bin())
        .args(["build", "--backend=llvm", "nothing.den"])
        .output()
        .expect("run denim build");
    assert_eq!(out.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&out.stderr).contains("needs `--debug`"));
}

#[test]
fn backend_llvm_runs_and_tests_a_program_as_c_does() {
    if !clang_runs() {
        return;
    }
    let dir = temp_dir("backend-llvm-run");
    let source = dir.path().join("trap.den");
    fs::write(
        &source,
        "mut AT: Atomic[int] = Atomic.new(5)\n\n\
         fn main() {\n\
         \x20   xs := [1]\n\
         \x20   print(\"before\")\n\
         \x20   print(\"{xs[AT.load()]}\")\n\
         }\n\n\
         test \"passes\" { test assert(AT.load() == 5) }\n\
         test \"traps\" {\n\
         \x20   xs := [1]\n\
         \x20   print(\"{xs[AT.load()]}\")\n\
         }\n",
    )
    .expect("write the source");
    for command in ["run", "test"] {
        let denim = |flags: &[&str]| {
            denim_cmd()
                .current_dir(dir.path())
                .arg(command)
                .args(flags)
                .arg(&source)
                .output()
                .expect("run denim")
        };
        let c = denim(&[]);
        let llvm = denim(&["--backend=llvm"]);
        assert_eq!(llvm.status.code(), c.status.code(), "{llvm:?}");
        assert_eq!(
            String::from_utf8_lossy(&llvm.stdout),
            String::from_utf8_lossy(&c.stdout)
        );
        assert_eq!(
            String::from_utf8_lossy(&llvm.stderr),
            String::from_utf8_lossy(&c.stderr)
        );
        assert!(!llvm.status.success(), "{command} trapped: {llvm:?}");

        let release = denim(&["--release", "--backend=llvm"]);
        assert_eq!(release.status.code(), Some(2));
        assert!(String::from_utf8_lossy(&release.stderr).contains("needs `--debug`"));
    }
}
