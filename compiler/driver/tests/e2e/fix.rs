//! `proto fix`: which fixes are applied, and which never are.

use crate::common;
use crate::common::clang_available;
use std::fs;
use std::process::Command;

// spec: CNT-10, TYP-25
#[test]
fn m4a_proto_fix_deletes_unused_import_line() {
    common::install_e2e_spec_tag_panic_hook();
    let dir = std::env::temp_dir().join(format!("proto-m4a-fix-use-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");

    let path = dir.join("unused_use.pk");
    fs::write(&path, "use std.fs\nfn main() {\n    print(\"ok\")\n}\n")
        .expect("write unused_use.pk");

    let fix_out = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .args(["fix", "unused_use.pk"])
        .output()
        .expect("proto fix");
    assert!(
        fix_out.status.success(),
        "proto fix failed: {}",
        String::from_utf8_lossy(&fix_out.stderr)
    );
    let fixed = fs::read_to_string(&path).expect("read fixed file");
    assert_eq!(fixed, "fn main() {\n    print(\"ok\")\n}\n");

    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-10, EXP-15, STM-08
#[test]
fn proto_fix_applies_only_safe_single_fixes_and_preserves_run_output() {
    if !clang_available() {
        eprintln!("skipping `proto fix` e2e test: clang not found");
        return;
    }

    let dir = std::env::temp_dir().join(format!("proto-driver-fix-{}", std::process::id()));
    fs::create_dir_all(&dir).expect("create temp dir");

    // 1. Safe fixes: missing commas between values + unused local turned into `_`.
    let path = dir.join("fix_me.pk");
    let broken = "\
struct Pair {
    a: int
    b: int
}

fn add(x: int, y: int) -> int {
    return x + y
}

fn main() {
    unused := 99
    p := Pair{
        a: 10
        b: 20
    }
    xs := [
        p.a
        p.b
    ]
    total := add(
        xs[0]
        xs[1]
    )
    print(\"{total}\")
}
";
    fs::write(&path, broken).expect("write fix_me.pk");

    let fix_out = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .args(["fix", "fix_me.pk"])
        .output()
        .expect("invoke proto fix");
    assert!(
        fix_out.status.success(),
        "proto fix failed: {}",
        String::from_utf8_lossy(&fix_out.stderr)
    );
    let stdout = String::from_utf8_lossy(&fix_out.stdout);
    assert!(stdout.contains("fix_me.pk:13: added \",\""), "{stdout}");
    assert!(stdout.contains("fix_me.pk:17: added \",\""), "{stdout}");
    assert!(stdout.contains("fix_me.pk:21: added \",\""), "{stdout}");
    assert!(
        stdout.contains("fix_me.pk:11: renamed `unused` to `_`"),
        "{stdout}"
    );

    // Running the fixed program produces the exact expected output.
    let run_out = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .args(["run", "fix_me.pk"])
        .output()
        .expect("invoke proto run on fixed file");
    assert!(
        run_out.status.success(),
        "proto run after fix failed:\n{}",
        String::from_utf8_lossy(&run_out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run_out.stdout), "30\n");

    // Running `proto fix` again makes no further changes.
    let second = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .args(["fix", "fix_me.pk"])
        .output()
        .expect("invoke proto fix second time");
    assert!(second.status.success());
    assert_eq!(String::from_utf8_lossy(&second.stdout), "");

    // 2. Multi-option error (missing enum field) MUST NOT be auto-fixed.
    let multi_path = dir.join("multi_opt.pk");
    let multi_src = "\
enum Mode {
    Fast
    Slow
}
struct S {
    mode: Mode
}
fn main() {
    s := S{}
    _ := s
}
";
    fs::write(&multi_path, multi_src).expect("write multi_opt.pk");
    let multi_out = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .args(["fix", "multi_opt.pk"])
        .output()
        .expect("invoke proto fix on multi-option error");
    assert!(multi_out.status.success());
    assert_eq!(String::from_utf8_lossy(&multi_out.stdout), "");
    assert_eq!(
        fs::read_to_string(&multi_path).expect("read multi_opt.pk"),
        multi_src
    );

    let _ = fs::remove_dir_all(&dir);
}

// spec: EXP-14, CNT-10
#[test]
fn proto_fix_adds_missing_mut_to_mutating_closure() {
    common::install_e2e_spec_tag_panic_hook();
    let dir = std::env::temp_dir().join(format!(
        "proto-driver-fix-mut-closure-{}",
        std::process::id()
    ));
    fs::create_dir_all(&dir).expect("create temp dir");

    let path = dir.join("fix_mut.pk");
    let src = "\
fn run(f: mut fn()) {
    f()
}

fn main() {
    mut x := 0
    run(() => {
        x = 7
    })
    print(\"{x}\")
}
";
    fs::write(&path, src).expect("write fix_mut.pk");

    let fix_out = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .args(["fix", "fix_mut.pk"])
        .output()
        .expect("invoke proto fix fix_mut.pk");
    assert!(
        fix_out.status.success(),
        "proto fix failed: {}",
        String::from_utf8_lossy(&fix_out.stderr)
    );
    let fixed = fs::read_to_string(&path).expect("read fixed fix_mut.pk");
    assert!(
        fixed.contains("run(mut () => {"),
        "expected proto fix to insert `mut ` before closure:\n{fixed}"
    );

    let check_out = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .args(["check", "fix_mut.pk"])
        .output()
        .expect("invoke proto check fix_mut.pk");
    assert!(
        check_out.status.success(),
        "fixed file failed proto check: {}",
        String::from_utf8_lossy(&check_out.stderr)
    );

    let _ = fs::remove_dir_all(&dir);
}
