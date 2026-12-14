//! `proto fix`: which fixes are applied, and which never are.

use crate::common::{self, clang_available, temp_dir};
use std::fs;

#[test]
fn m4a_proto_fix_deletes_unused_import_line() {
    let dir = temp_dir("m4a-fix-use");

    let path = dir.join("unused_use.pk");
    fs::write(&path, "use std.fs\nfn main() {\n    print(\"ok\")\n}\n")
        .expect("write unused_use.pk");

    let fix_out = crate::common::proto_cmd()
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
}

#[test]
fn proto_fix_applies_only_safe_single_fixes_and_preserves_run_output() {
    if !clang_available() {
        eprintln!("skipping `proto fix` e2e test: clang not found");
        return;
    }

    let dir = temp_dir("driver-fix");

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

    let fix_out = crate::common::proto_cmd()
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
    let run_out = crate::common::proto_cmd()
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
    let second = crate::common::proto_cmd()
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
    let multi_out = crate::common::proto_cmd()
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
}

#[test]
fn proto_fix_adds_missing_mut_to_mutating_closure() {
    let dir = temp_dir("driver-fix-mut-closure");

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

    let fix_out = crate::common::proto_cmd()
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

    let check_out = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["check", "fix_mut.pk"])
        .output()
        .expect("invoke proto check fix_mut.pk");
    assert!(
        check_out.status.success(),
        "fixed file failed proto check: {}",
        String::from_utf8_lossy(&check_out.stderr)
    );
}

#[test]
fn r12_proto_fix_applies_unused_local_hint_fixes() {
    let dir = common::temp_dir("r12-fix-unused");
    let path = dir.join("unused_fix.pk");
    fs::write(
        &path,
        "\
fn main() {
    x := 42
    print(\"ok\")
}
",
    )
    .expect("write unused_fix.pk");

    let fix_out = common::proto_cmd()
        .current_dir(&dir)
        .args(["fix", "unused_fix.pk"])
        .output()
        .expect("proto fix unused_fix.pk");
    assert!(
        fix_out.status.success(),
        "proto fix failed: {}",
        String::from_utf8_lossy(&fix_out.stderr)
    );
    let fixed = fs::read_to_string(&path).expect("read fixed unused_fix.pk");
    assert!(
        fixed.contains("_ := 42"),
        "expected proto fix to rewrite `x := 42` to `_ := 42`:\n{fixed}"
    );

    let check_out = common::proto_cmd()
        .current_dir(&dir)
        .args(["check", "unused_fix.pk"])
        .output()
        .expect("proto check unused_fix.pk");
    assert!(check_out.status.success());
    assert!(
        String::from_utf8_lossy(&check_out.stderr).is_empty(),
        "expected no remaining hints after proto fix, got:\n{}",
        String::from_utf8_lossy(&check_out.stderr)
    );
}

#[test]
fn cursor_index_proto_fix_adds_list() {
    let dir = common::temp_dir("cursor_index_fix");
    let path = dir.join("cursor_fix.pk");
    fs::write(
        &path,
        "\
fn main() {
    parts := \"alpha,beta\".split(\",\")
    print(\"{parts[0]}\")
}
",
    )
    .expect("write cursor_fix.pk");

    let fix_out = common::proto_cmd()
        .current_dir(&dir)
        .args(["fix", "cursor_fix.pk"])
        .output()
        .expect("proto fix cursor_fix.pk");
    assert!(
        fix_out.status.success(),
        "proto fix failed: {}",
        String::from_utf8_lossy(&fix_out.stderr)
    );
    let fixed = fs::read_to_string(&path).expect("read fixed cursor_fix.pk");
    assert!(
        fixed.contains("parts.list()[0]"),
        "expected proto fix to rewrite `parts[0]` to `parts.list()[0]`:\n{fixed}"
    );

    let run_out = common::proto_cmd()
        .current_dir(&dir)
        .args(["run", "cursor_fix.pk"])
        .output()
        .expect("proto run fixed cursor_fix.pk");
    assert!(
        run_out.status.success(),
        "proto run failed:\n{}",
        String::from_utf8_lossy(&run_out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run_out.stdout).trim(), "alpha");
}

#[test]
fn m5e_24_proto_fix_adds_and_removes_mut_dedups_repeated_writes_and_runs_under_san() {
    let dir = common::temp_dir("m5e-24-fix-mut");
    let path = dir.join("mut_fix.pk");
    fs::write(
        &path,
        "\
fn bump(mut x: int) {
    x = x + 1
}

fn read(x: int) -> int {
    return x * 2
}

fn main() {
    n := 1
    n = n + 2
    n = n + 3
    v := 10
    bump(v)
    res := read(mut v)
    print(\"{n},{res}\")
}
",
    )
    .expect("write mut_fix.pk");

    let fix_out = common::proto_cmd()
        .current_dir(&dir)
        .args(["fix", "mut_fix.pk"])
        .output()
        .expect("proto fix mut_fix.pk");
    assert!(
        fix_out.status.success(),
        "proto fix failed:\n{}",
        String::from_utf8_lossy(&fix_out.stderr)
    );
    let fixed = fs::read_to_string(&path).expect("read fixed mut_fix.pk");
    assert!(
        fixed.contains("    mut n := 1\n")
            && !fixed.contains("mut mut")
            && fixed.contains("    mut v := 10\n")
            && fixed.contains("    bump(mut v)\n")
            && fixed.contains("    res := read(v)\n"),
        "unexpected fixed source:\n{fixed}"
    );

    // Idempotent: a second `proto fix` produces no edits.
    let second = common::proto_cmd()
        .current_dir(&dir)
        .args(["fix", "mut_fix.pk"])
        .output()
        .expect("second proto fix");
    assert!(second.status.success());
    assert_eq!(String::from_utf8_lossy(&second.stdout), "");

    if clang_available() {
        let c_path = dir.join("mut_fix.c");
        let bin_path = dir.join("mut_fix");
        let build = common::proto_cmd()
            .current_dir(&dir)
            .args([
                "build",
                "mut_fix.pk",
                "--emit-c",
                c_path.to_str().unwrap(),
                "-o",
                bin_path.to_str().unwrap(),
            ])
            .output()
            .expect("proto build mut_fix.pk");
        assert!(
            build.status.success(),
            "proto build failed:\n{}",
            String::from_utf8_lossy(&build.stderr)
        );
        let san_bin = dir.join("mut_fix_san");
        let cc = std::process::Command::new("clang")
            .args([
                "-std=c11",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-pedantic",
                "-fno-strict-aliasing",
                "-fsanitize=undefined,address",
                "-fno-omit-frame-pointer",
            ])
            .arg(&c_path)
            .arg("-o")
            .arg(&san_bin)
            .output()
            .expect("clang san");
        assert!(
            cc.status.success(),
            "sanitized clang failed:\n{}",
            String::from_utf8_lossy(&cc.stderr)
        );
        let run = std::process::Command::new(&san_bin)
            .output()
            .expect("run mut_fix_san");
        assert!(run.status.success());
        assert_eq!(String::from_utf8_lossy(&run.stdout), "6,22\n");
    }
}

#[test]
fn m5e_24_proto_fix_never_applies_requirements_own_moves_or_param_mut() {
    let dir = common::temp_dir("m5e-24-fix-unsafe");
    let cases = [
        (
            "pub_req.pk",
            "pub fn head(xs: []int) -> int { return xs[0] }\nfn main() { print(\"{head([1])}\") }\n",
        ),
        (
            "own_move.pk",
            "fn consume(own xs: [..]int) { print(\"{xs.len}\") }\nfn main() {\n    xs := list(1)\n    consume(xs)\n}\n",
        ),
        (
            "param_mut.pk",
            "fn inc(x: int) -> int {\n    x = x + 1\n    return x\n}\nfn main() { print(\"{inc(1)}\") }\n",
        ),
    ];

    for (name, src) in cases {
        let path = dir.join(name);
        fs::write(&path, src).expect("write case");
        let out = common::proto_cmd()
            .current_dir(&dir)
            .args(["fix", name])
            .output()
            .expect("proto fix");
        assert!(out.status.success());
        assert_eq!(
            String::from_utf8_lossy(&out.stdout),
            "",
            "`proto fix` must not report edits for `{name}`"
        );
        assert_eq!(
            fs::read_to_string(&path).expect("read case"),
            src,
            "`proto fix` must never modify `{name}`"
        );
    }
}

#[test]
fn proto_fix_removes_semicolons_in_file_and_package_and_sorts_lines() {
    let dir = common::temp_dir("m7-fix-semis-order");
    let pkg = dir.join("app");
    let src_dir = pkg.join("src");
    fs::create_dir_all(&src_dir).expect("mkdir");
    fs::write(
        pkg.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n",
    )
    .expect("toml");
    let main_pk = src_dir.join("main.pk");
    fs::write(
        &main_pk,
        "\
fn main() {
    a := 1
    b := 2;
    c := 3;
    print(\"{c}\")
}
",
    )
    .expect("write main.pk");

    let out = common::proto_cmd()
        .current_dir(&pkg)
        .args(["fix"])
        .output()
        .expect("proto fix pkg");
    assert!(
        out.status.success(),
        "proto fix failed:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    let fixed = fs::read_to_string(&main_pk).expect("read main.pk");
    assert!(!fixed.contains(';'), "semicolons not removed:\n{fixed}");
    assert!(fixed.contains("_ := 1"), "unused var not fixed:\n{fixed}");
    // Fixes must be listed in ascending line order (2, 3, 4).
    let lines: Vec<u32> = stdout
        .lines()
        .filter_map(|l| l.split(':').nth(1)?.parse::<u32>().ok())
        .collect();
    let mut sorted = lines.clone();
    sorted.sort();
    assert_eq!(lines, sorted, "fixes not in line order:\n{stdout}");
    assert!(lines.len() >= 3, "expected at least 3 fixes:\n{stdout}");
}

#[test]
fn with_cap_old_syntax_gives_one_error_and_proto_fix_applies() {
    let dir = common::temp_dir("with_cap_fix");
    let path = dir.join("old_with.pk");
    fs::write(
        &path,
        "\
use std.fs
use std.mem
use std.sim

fn main() -> Result[void, fs.Error] {
    mut disk := sim.Disk.new()
    disk.add(\"a.txt\", \"hi\")
    mut out := \"\"
    with Fs(disk.fs()) {
        out = fs.read(\"a.txt\")?
    }
    with Alloc.none {
        print(\"{out}\")
    }
    return Ok()
}
",
    )
    .expect("write old_with.pk");

    // Each old form emits exactly one error with a fix line (total 2 errors).
    let chk = common::proto_cmd()
        .current_dir(&dir)
        .args(["check", "old_with.pk"])
        .output()
        .expect("proto check old_with.pk");
    assert!(!chk.status.success());
    let chk_err = String::from_utf8_lossy(&chk.stderr);
    assert!(
        chk_err.contains("fix │     with Fs = disk.fs() {")
            || chk_err.contains("fix │ with Fs = disk.fs() {"),
        "expected fix line for `with Fs(...)`, got:\n{chk_err}"
    );
    assert!(
        chk_err.contains("fix │     with Alloc = mem.none {")
            || chk_err.contains("fix │ with Alloc = mem.none {"),
        "expected fix line for `with Alloc.none`, got:\n{chk_err}"
    );
    assert!(
        chk_err.contains("2 errors"),
        "expected exactly 1 error per old form (2 total), got:\n{chk_err}"
    );

    let fix_out = common::proto_cmd()
        .current_dir(&dir)
        .args(["fix", "old_with.pk"])
        .output()
        .expect("proto fix old_with.pk");
    assert!(
        fix_out.status.success(),
        "proto fix failed:\n{}",
        String::from_utf8_lossy(&fix_out.stderr)
    );
    let fixed = fs::read_to_string(&path).expect("read fixed old_with.pk");
    assert!(
        fixed.contains("with Fs = disk.fs() {") && fixed.contains("with Alloc = mem.none {"),
        "unexpected fixed source:\n{fixed}"
    );

    if common::clang_available() {
        let run_out = common::proto_cmd()
            .current_dir(&dir)
            .args(["run", "old_with.pk"])
            .output()
            .expect("proto run fixed old_with.pk");
        assert!(
            run_out.status.success(),
            "proto run failed:\n{}",
            String::from_utf8_lossy(&run_out.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&run_out.stdout), "hi\n");
    }

    // `Fs(x)` outside `with` says `Fs` is a capability kind, never "define `fn Fs`".
    let bad = dir.join("cap_call.pk");
    fs::write(
        &bad,
        "\
use std.sim

fn main() {
    disk := sim.Disk.new()
    _ := Fs(disk.fs())
}
",
    )
    .expect("write cap_call.pk");
    let bad_chk = common::proto_cmd()
        .current_dir(&dir)
        .args(["check", "cap_call.pk"])
        .output()
        .expect("proto check cap_call.pk");
    assert!(!bad_chk.status.success());
    let bad_err = String::from_utf8_lossy(&bad_chk.stderr);
    assert!(
        bad_err.contains("`Fs` is a capability kind") && !bad_err.contains("define `fn Fs`"),
        "expected capability kind diagnostic without `define fn Fs`, got:\n{bad_err}"
    );
}

#[test]
fn string_read_proto_fix_adds_own_moves() {
    let dir = common::temp_dir("string-read-fix-own");
    let path = dir.join("str_own.pk");
    fs::write(
        &path,
        "\
struct Item {
    name: string
}

fn make_item(n: int) -> Item {
    s := \"item-{n}\"
    return Item{name: s}
}

fn main() {
    mut xs := [..]string{}
    a := \"v-{1}\"
    xs.push(a)
    it := make_item(2)
    print(\"{xs[0]}:{it.name}\")
}
",
    )
    .expect("write str_own.pk");

    let fix_out = common::proto_cmd()
        .current_dir(&dir)
        .args(["fix", "str_own.pk"])
        .output()
        .expect("proto fix str_own.pk");
    assert!(
        fix_out.status.success(),
        "proto fix failed:\n{}",
        String::from_utf8_lossy(&fix_out.stderr)
    );
    let fixed = fs::read_to_string(&path).expect("read fixed str_own.pk");
    assert!(
        fixed.contains("Item{name: own s}") && fixed.contains("xs.push(own a)"),
        "expected proto fix to add `own` to string moves:\n{fixed}"
    );

    let run_out = common::proto_cmd()
        .current_dir(&dir)
        .args(["run", "str_own.pk"])
        .output()
        .expect("proto run str_own.pk");
    assert!(
        run_out.status.success(),
        "proto run failed:\n{}",
        String::from_utf8_lossy(&run_out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&run_out.stdout).trim(),
        "v-1:item-2"
    );
}
