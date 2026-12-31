//! `denim fix`: which fixes are applied, and which never are.

use crate::common::{self, clang_available, temp_dir};
use std::fs;

#[test]
fn m4a_denim_fix_deletes_unused_import_line() {
    let dir = temp_dir("m4a-fix-use");

    let path = dir.join("unused_use.den");
    fs::write(&path, "use std.fs\nfn main() {\n    print(\"ok\")\n}\n")
        .expect("write unused_use.den");

    let fix_out = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["fix", "unused_use.den"])
        .output()
        .expect("denim fix");
    assert!(
        fix_out.status.success(),
        "denim fix failed: {}",
        String::from_utf8_lossy(&fix_out.stderr)
    );
    let fixed = fs::read_to_string(&path).expect("read fixed file");
    assert_eq!(fixed, "fn main() {\n    print(\"ok\")\n}\n");
}

#[test]
fn denim_fix_applies_only_safe_single_fixes_and_preserves_run_output() {
    if !clang_available() {
        eprintln!("skipping `denim fix` e2e test: clang not found");
        return;
    }

    let dir = temp_dir("driver-fix");

    // 1. Safe fixes: missing commas between values + unused local turned into `_`.
    let path = dir.join("fix_me.den");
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
    fs::write(&path, broken).expect("write fix_me.den");

    let fix_out = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["fix", "fix_me.den"])
        .output()
        .expect("invoke denim fix");
    assert!(
        fix_out.status.success(),
        "denim fix failed: {}",
        String::from_utf8_lossy(&fix_out.stderr)
    );
    let stdout = String::from_utf8_lossy(&fix_out.stdout);
    assert!(stdout.contains("fix_me.den:13: added \",\""), "{stdout}");
    assert!(stdout.contains("fix_me.den:17: added \",\""), "{stdout}");
    assert!(stdout.contains("fix_me.den:21: added \",\""), "{stdout}");
    assert!(
        stdout.contains("fix_me.den:11: renamed `unused` to `_`"),
        "{stdout}"
    );

    // Running the fixed program produces the exact expected output.
    let run_out = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["run", "fix_me.den"])
        .output()
        .expect("invoke denim run on fixed file");
    assert!(
        run_out.status.success(),
        "denim run after fix failed:\n{}",
        String::from_utf8_lossy(&run_out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run_out.stdout), "30\n");

    // Running `denim fix` again makes no further changes.
    let second = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["fix", "fix_me.den"])
        .output()
        .expect("invoke denim fix second time");
    assert!(second.status.success());
    assert_eq!(String::from_utf8_lossy(&second.stdout), "");

    // 2. Multi-option error (missing enum field) MUST NOT be auto-fixed.
    let multi_path = dir.join("multi_opt.den");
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
    fs::write(&multi_path, multi_src).expect("write multi_opt.den");
    let multi_out = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["fix", "multi_opt.den"])
        .output()
        .expect("invoke denim fix on multi-option error");
    assert!(multi_out.status.success());
    assert_eq!(String::from_utf8_lossy(&multi_out.stdout), "");
    assert_eq!(
        fs::read_to_string(&multi_path).expect("read multi_opt.den"),
        multi_src
    );
}

#[test]
fn denim_fix_adds_missing_mut_to_mutating_closure() {
    let dir = temp_dir("driver-fix-mut-closure");

    let path = dir.join("fix_mut.den");
    let src = "\
fn main() {
    mut x := 0
    mut f := () => {
        x = 7
    }
    f()
    print(\"{x}\")
}
";
    fs::write(&path, src).expect("write fix_mut.den");

    let fix_out = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["fix", "fix_mut.den"])
        .output()
        .expect("invoke denim fix fix_mut.den");
    assert!(
        fix_out.status.success(),
        "denim fix failed: {}",
        String::from_utf8_lossy(&fix_out.stderr)
    );
    let fixed = fs::read_to_string(&path).expect("read fixed fix_mut.den");
    assert!(
        fixed.contains("mut f := mut () => {"),
        "expected denim fix to insert `mut ` before closure:\n{fixed}"
    );

    let check_out = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "fix_mut.den"])
        .output()
        .expect("invoke denim check fix_mut.den");
    assert!(
        check_out.status.success(),
        "fixed file failed denim check: {}",
        String::from_utf8_lossy(&check_out.stderr)
    );
}

#[test]
fn r12_denim_fix_applies_unused_local_hint_fixes() {
    let dir = common::temp_dir("r12-fix-unused");
    let path = dir.join("unused_fix.den");
    fs::write(
        &path,
        "\
fn main() {
    x := 42
    print(\"ok\")
}
",
    )
    .expect("write unused_fix.den");

    let fix_out = common::denim_cmd()
        .current_dir(&dir)
        .args(["fix", "unused_fix.den"])
        .output()
        .expect("denim fix unused_fix.den");
    assert!(
        fix_out.status.success(),
        "denim fix failed: {}",
        String::from_utf8_lossy(&fix_out.stderr)
    );
    let fixed = fs::read_to_string(&path).expect("read fixed unused_fix.den");
    assert!(
        fixed.contains("_ := 42"),
        "expected denim fix to rewrite `x := 42` to `_ := 42`:\n{fixed}"
    );

    let check_out = common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "unused_fix.den"])
        .output()
        .expect("denim check unused_fix.den");
    assert!(check_out.status.success());
    assert!(
        String::from_utf8_lossy(&check_out.stderr).is_empty(),
        "expected no remaining hints after denim fix, got:\n{}",
        String::from_utf8_lossy(&check_out.stderr)
    );
}

#[test]
fn cursor_index_denim_fix_adds_list() {
    let dir = common::temp_dir("cursor_index_fix");
    let path = dir.join("cursor_fix.den");
    fs::write(
        &path,
        "\
fn main() {
    parts := \"alpha,beta\".split(\",\")
    print(\"{parts[0]}\")
}
",
    )
    .expect("write cursor_fix.den");

    let fix_out = common::denim_cmd()
        .current_dir(&dir)
        .args(["fix", "cursor_fix.den"])
        .output()
        .expect("denim fix cursor_fix.den");
    assert!(
        fix_out.status.success(),
        "denim fix failed: {}",
        String::from_utf8_lossy(&fix_out.stderr)
    );
    let fixed = fs::read_to_string(&path).expect("read fixed cursor_fix.den");
    assert!(
        fixed.contains("parts.list()[0]"),
        "expected denim fix to rewrite `parts[0]` to `parts.list()[0]`:\n{fixed}"
    );

    let run_out = common::denim_cmd()
        .current_dir(&dir)
        .args(["run", "cursor_fix.den"])
        .output()
        .expect("denim run fixed cursor_fix.den");
    assert!(
        run_out.status.success(),
        "denim run failed:\n{}",
        String::from_utf8_lossy(&run_out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run_out.stdout).trim(), "alpha");
}

#[test]
fn m5e_24_denim_fix_adds_and_removes_mut_dedups_repeated_writes_and_runs_under_san() {
    let dir = common::temp_dir("m5e-24-fix-mut");
    let path = dir.join("mut_fix.den");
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
    .expect("write mut_fix.den");

    let fix_out = common::denim_cmd()
        .current_dir(&dir)
        .args(["fix", "mut_fix.den"])
        .output()
        .expect("denim fix mut_fix.den");
    assert!(
        fix_out.status.success(),
        "denim fix failed:\n{}",
        String::from_utf8_lossy(&fix_out.stderr)
    );
    let fixed = fs::read_to_string(&path).expect("read fixed mut_fix.den");
    assert!(
        fixed.contains("    mut n := 1\n")
            && !fixed.contains("mut mut")
            && fixed.contains("    mut v := 10\n")
            && fixed.contains("    bump(mut v)\n")
            && fixed.contains("    res := read(v)\n"),
        "unexpected fixed source:\n{fixed}"
    );

    // Idempotent: a second `denim fix` produces no edits.
    let second = common::denim_cmd()
        .current_dir(&dir)
        .args(["fix", "mut_fix.den"])
        .output()
        .expect("second denim fix");
    assert!(second.status.success());
    assert_eq!(String::from_utf8_lossy(&second.stdout), "");

    if clang_available() {
        let c_path = dir.join("mut_fix.c");
        let bin_path = dir.join("mut_fix");
        let build = common::denim_cmd()
            .current_dir(&dir)
            .args([
                "build",
                "mut_fix.den",
                "--emit-c",
                c_path.to_str().unwrap(),
                "-o",
                bin_path.to_str().unwrap(),
            ])
            .output()
            .expect("denim build mut_fix.den");
        assert!(
            build.status.success(),
            "denim build failed:\n{}",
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
fn m5e_24_denim_fix_never_applies_requirements_or_param_mut() {
    let dir = common::temp_dir("m5e-24-fix-unsafe");
    let cases = [
        (
            "pub_req.den",
            "pub fn head(xs: []int) -> int { return xs[0] }\nfn main() { print(\"{head([1])}\") }\n",
        ),
        (
            "param_mut.den",
            "fn inc(x: int) -> int {\n    x = x + 1\n    return x\n}\nfn main() { print(\"{inc(1)}\") }\n",
        ),
    ];

    for (name, src) in cases {
        let path = dir.join(name);
        fs::write(&path, src).expect("write case");
        let out = common::denim_cmd()
            .current_dir(&dir)
            .args(["fix", name])
            .output()
            .expect("denim fix");
        assert!(out.status.success());
        assert_eq!(
            String::from_utf8_lossy(&out.stdout),
            "",
            "`denim fix` must not report edits for `{name}`"
        );
        assert_eq!(
            fs::read_to_string(&path).expect("read case"),
            src,
            "`denim fix` must never modify `{name}`"
        );
    }

    let own_path = dir.join("own_move.den");
    fs::write(
        &own_path,
        "fn consume(own xs: [..]int) { print(\"{xs.len}\") }\nfn main() {\n    xs := [..]int{1}\n    consume(xs)\n}\n",
    )
    .expect("write own_move");
    let out = common::denim_cmd()
        .current_dir(&dir)
        .args(["fix", "own_move.den"])
        .output()
        .expect("denim fix own_move");
    assert!(out.status.success());
    assert!(
        fs::read_to_string(&own_path)
            .expect("read own_move")
            .contains("consume(own xs)"),
        "expected `denim fix` to add `own`"
    );
}

#[test]
fn denim_fix_removes_semicolons_in_file_and_package_and_sorts_lines() {
    let dir = common::temp_dir("m7-fix-semis-order");
    let pkg = dir.join("app");
    let src_dir = pkg.join("src");
    fs::create_dir_all(&src_dir).expect("mkdir");
    fs::write(
        pkg.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n",
    )
    .expect("toml");
    let main_pk = src_dir.join("main.den");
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
    .expect("write main.den");

    let out = common::denim_cmd()
        .current_dir(&pkg)
        .args(["fix"])
        .output()
        .expect("denim fix pkg");
    assert!(
        out.status.success(),
        "denim fix failed:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    let fixed = fs::read_to_string(&main_pk).expect("read main.den");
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
fn with_cap_old_syntax_gives_one_error_and_denim_fix_applies() {
    let dir = common::temp_dir("with_cap_fix");
    let path = dir.join("old_with.den");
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
    .expect("write old_with.den");

    // Each old form emits exactly one error with a fix line (total 2 errors).
    let chk = common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "old_with.den"])
        .output()
        .expect("denim check old_with.den");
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

    let fix_out = common::denim_cmd()
        .current_dir(&dir)
        .args(["fix", "old_with.den"])
        .output()
        .expect("denim fix old_with.den");
    assert!(
        fix_out.status.success(),
        "denim fix failed:\n{}",
        String::from_utf8_lossy(&fix_out.stderr)
    );
    let fixed = fs::read_to_string(&path).expect("read fixed old_with.den");
    assert!(
        fixed.contains("with Fs = disk.fs() {") && fixed.contains("with Alloc = mem.none {"),
        "unexpected fixed source:\n{fixed}"
    );

    if common::clang_available() {
        let run_out = common::denim_cmd()
            .current_dir(&dir)
            .args(["run", "old_with.den"])
            .output()
            .expect("denim run fixed old_with.den");
        assert!(
            run_out.status.success(),
            "denim run failed:\n{}",
            String::from_utf8_lossy(&run_out.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&run_out.stdout), "hi\n");
    }

    // `Fs(x)` outside `with` says `Fs` is a capability kind, never "define `fn Fs`".
    let bad = dir.join("cap_call.den");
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
    .expect("write cap_call.den");
    let bad_chk = common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "cap_call.den"])
        .output()
        .expect("denim check cap_call.den");
    assert!(!bad_chk.status.success());
    let bad_err = String::from_utf8_lossy(&bad_chk.stderr);
    assert!(
        bad_err.contains("`Fs` is a capability kind") && !bad_err.contains("define `fn Fs`"),
        "expected capability kind diagnostic without `define fn Fs`, got:\n{bad_err}"
    );
}

#[test]
fn string_read_denim_fix_adds_own_moves() {
    let dir = common::temp_dir("string-read-fix-own");
    let path = dir.join("str_own.den");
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
    .expect("write str_own.den");

    let fix_out = common::denim_cmd()
        .current_dir(&dir)
        .args(["fix", "str_own.den"])
        .output()
        .expect("denim fix str_own.den");
    assert!(
        fix_out.status.success(),
        "denim fix failed:\n{}",
        String::from_utf8_lossy(&fix_out.stderr)
    );
    let fixed = fs::read_to_string(&path).expect("read fixed str_own.den");
    assert!(
        fixed.contains("Item{name: own s}") && fixed.contains("xs.push(own a)"),
        "expected denim fix to add `own` to string moves:\n{fixed}"
    );

    let run_out = common::denim_cmd()
        .current_dir(&dir)
        .args(["run", "str_own.den"])
        .output()
        .expect("denim run str_own.den");
    assert!(
        run_out.status.success(),
        "denim run failed:\n{}",
        String::from_utf8_lossy(&run_out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&run_out.stdout).trim(),
        "v-1:item-2"
    );
}

#[test]
fn m8_owning_reads_with_rewrite_and_own_fixes() {
    let dir = common::temp_dir("m8-owning-reads-fix");
    let path = dir.join("owning_reads.den");
    fs::write(
        &path,
        r#"struct SpanView {
    data: []int
}

struct Bag {
    items: [..]int
}

struct Out {
    buf: [..]u8
}

fn take_bag(own b: Bag) -> int {
    return b.items.len
}

fn fresh_out() -> Out {
    return Out{buf: [..]u8{1, 2, 3}}
}

fn ret_field() -> [..]u8 {
    out := fresh_out()
    return own out.buf
}

fn generic_id[T](own x: T) -> T {
    y := own x
    return y
}

fn main() {
    xs := [..]int{10, 20, 30}
    mut sum := 0
    with r := xs {
        for v in r {
            sum += v
        }
    }
    with sv := SpanView{data: xs} {
        sum += sv.data[0]
    }
    with fo := fresh_out() {
        sum += fo.buf.len
    }
    n := own 7
    g := generic_id(own 5)
    bag := Bag{items: xs}
    c := take_bag(bag)
    b := ret_field()
    print("{sum}:{n}:{g}:{c}:{b.len}")
}
"#,
    )
    .expect("write owning_reads.den");

    let fix_out = common::denim_cmd()
        .current_dir(&dir)
        .args(["fix", "owning_reads.den"])
        .output()
        .expect("denim fix owning_reads.den");
    assert!(
        fix_out.status.success(),
        "denim fix failed:\n{}",
        String::from_utf8_lossy(&fix_out.stderr)
    );
    let fixed = fs::read_to_string(&path).expect("read fixed owning_reads.den");
    assert!(
        fixed.contains("r := xs\n") && !fixed.contains("with r := xs"),
        "expected readonly `with r := xs` rewrite:\n{fixed}"
    );
    assert!(
        fixed.contains("with sv := SpanView{data: xs}"),
        "expected view struct literal `with` to be kept:\n{fixed}"
    );
    assert!(
        fixed.contains("with fo := fresh_out()"),
        "expected fresh value `with` to be kept:\n{fixed}"
    );
    assert!(
        fixed.contains("return out.buf") && !fixed.contains("return own out.buf"),
        "expected `return own` removal:\n{fixed}"
    );
    assert!(
        fixed.contains("n := 7") && !fixed.contains("n := own 7"),
        "expected redundant `own` removal on copy type:\n{fixed}"
    );
    assert!(
        fixed.contains("y := own x"),
        "expected `own` inside generic body to be kept:\n{fixed}"
    );
    assert!(
        fixed.contains("Bag{items: own xs}") && fixed.contains("take_bag(own bag)"),
        "expected `denim fix` to add `own` on moves:\n{fixed}"
    );

    let run_out = common::denim_cmd()
        .current_dir(&dir)
        .args(["run", "owning_reads.den"])
        .output()
        .expect("denim run owning_reads.den");
    assert!(
        run_out.status.success(),
        "denim run failed:\n{}",
        String::from_utf8_lossy(&run_out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&run_out.stdout).trim(),
        "73:7:5:3:3"
    );
}

#[test]
fn denim_fix_rewrites_sort_and_search_methods() {
    let dir = common::temp_dir("denim_fix_sort_search_methods");
    let path = dir.join("sort_fix.den");
    fs::write(
        &path,
        r#"const FIXED = [10, 20, 30]

fn sort_view(mut xs: []int) -> Result[void, AllocError] {
    xs.try_sort()?
    xs.try_sort_by((a, b) => a < b)?
    return
}

fn main() -> Result[u8, AllocError] {
    mut a := [..]int{3, 1, 2}
    a.sort()
    a.sort_by((x, y) => {
        return x < y
    })
    a.sort_unstable()
    a.sort_unstable_by((x, y) => x < y)
    sort_view(mut a)?
    idx := a.binary_search(2) or -1
    lb := FIXED.lower_bound(20)
    print("{a[0]}:{idx}:{lb}")
    return 0
}
"#,
    )
    .expect("write sort_fix.den");

    let fix_out = common::denim_cmd()
        .current_dir(&dir)
        .args(["fix", "sort_fix.den"])
        .output()
        .expect("denim fix sort_fix.den");
    assert!(
        fix_out.status.success(),
        "denim fix failed:\n{}",
        String::from_utf8_lossy(&fix_out.stderr)
    );

    let fixed = fs::read_to_string(&path).expect("read fixed sort_fix.den");
    for expected in [
        "try_sort(mut xs)?",
        "try_sort_stable_alloc_by(mut xs, (a, b) => a < b)?",
        "sort_stable_alloc_by(mut a, (left, right) => left < right)",
        "sort_stable_alloc_by(mut a, (x, y) => {",
        "sort_in_place(mut a)",
        "sort_in_place_by(mut a, (x, y) => x < y)",
        "binary_search(a, 2)",
        "lower_bound(FIXED, 20)",
    ] {
        assert!(
            fixed.contains(expected),
            "expected `{expected}` after denim fix:\n{fixed}"
        );
    }

    let fix_again = common::denim_cmd()
        .current_dir(&dir)
        .args(["fix", "sort_fix.den"])
        .output()
        .expect("second denim fix");
    assert!(fix_again.status.success());
    assert_eq!(
        fs::read_to_string(&path).unwrap(),
        fixed,
        "second denim fix must be a no-op"
    );

    let run_out = common::denim_cmd()
        .current_dir(&dir)
        .args(["run", "sort_fix.den"])
        .output()
        .expect("denim run sort_fix.den");
    assert!(
        run_out.status.success(),
        "denim run failed:\n{}",
        String::from_utf8_lossy(&run_out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run_out.stdout).trim(), "1:1:1");
}

#[test]
fn bare_enum_variant_in_switch_is_rewritten_to_leading_dot() {
    let dir = common::temp_dir("fix-bare-enum-case");
    let path = dir.join("bare_case.den");
    fs::write(
        &path,
        r#"enum Action {
    Help
    Print
    Invalid(off: int)
}

fn run_action(a: Action) -> int {
    return switch a {
    case Help, Print: 1
    case Invalid(off): off
    }
}

fn run_opt(a: Option[Action]) -> int {
    return switch a {
    case Some(Help): 10
    case Some(.Print): 20
    case Some(.Invalid(n)): n
    case None: 0
    }
}

fn main() {
    print("{run_action(.Help)}:{run_action(.Invalid(7))}:{run_opt(.Help)}")
}
"#,
    )
    .expect("write bare_case.den");

    let fix_out = common::denim_cmd()
        .current_dir(&dir)
        .args(["fix", "bare_case.den"])
        .output()
        .expect("denim fix bare_case.den");
    assert!(
        fix_out.status.success(),
        "denim fix failed:\n{}",
        String::from_utf8_lossy(&fix_out.stderr)
    );

    let fixed = fs::read_to_string(&path).expect("read fixed bare_case.den");
    for expected in [
        "case .Help, .Print: 1",
        "case .Invalid(off): off",
        "case Some(.Help): 10",
    ] {
        assert!(
            fixed.contains(expected),
            "expected `{expected}` after denim fix:\n{fixed}"
        );
    }

    let fix_again = common::denim_cmd()
        .current_dir(&dir)
        .args(["fix", "bare_case.den"])
        .output()
        .expect("second denim fix");
    assert!(fix_again.status.success());
    assert_eq!(
        fs::read_to_string(&path).unwrap(),
        fixed,
        "second denim fix must be a no-op"
    );

    let run_out = common::denim_cmd()
        .current_dir(&dir)
        .args(["run", "bare_case.den"])
        .output()
        .expect("denim run bare_case.den");
    assert!(
        run_out.status.success(),
        "denim run failed:\n{}",
        String::from_utf8_lossy(&run_out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run_out.stdout).trim(), "1:7:10");
}

#[test]
fn denim_fix_moves_impl_blocks_across_a_package_and_the_result_runs() {
    let dir = temp_dir("fix-impl");
    fs::create_dir_all(dir.join("src")).expect("mkdir");
    fs::write(
        dir.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n",
    )
    .expect("write manifest");
    fs::write(dir.join("src/shapes.den"), "struct Box {\n    w: int\n}\n").expect("write shapes");
    fs::write(
        dir.join("src/main.den"),
        "impl Box {\n    fn width(self) -> int {\n        return self.w\n    }\n}\n\nfn main() {\n    print(\"{Box{w: 4}.width()}\")\n}\n",
    )
    .expect("write main");
    let before = common::denim_cmd()
        .arg("check")
        .arg(dir.path())
        .output()
        .expect("check");
    assert!(!before.status.success());
    let err = String::from_utf8_lossy(&before.stderr);
    assert!(
        err.contains("`impl` is gone") && err.contains("denim fix"),
        "got:\n{err}"
    );

    let fix = common::denim_cmd()
        .arg("fix")
        .arg(dir.path())
        .output()
        .expect("fix");
    assert!(fix.status.success());
    assert!(String::from_utf8_lossy(&fix.stdout).contains("moved `impl Box` into the type"));
    assert_eq!(
        fs::read_to_string(dir.join("src/shapes.den")).expect("read"),
        "struct Box {\n    w: int\n\n    fn width(self) -> int {\n        return self.w\n    }\n}\n"
    );
    let after = common::denim_cmd()
        .arg("check")
        .arg(dir.path())
        .output()
        .expect("check");
    assert!(
        after.status.success(),
        "{}",
        String::from_utf8_lossy(&after.stderr)
    );
}

/// Writes `src/main.den` in a new package, runs `denim fix` on it, and returns success, the file and stderr.
fn fix_one_file_package(name: &str, source: &str) -> (std::path::PathBuf, bool, String, String) {
    let pkg = common::temp_dir(name).join("app");
    let main_den = pkg.join("src/main.den");
    fs::create_dir_all(pkg.join("src")).expect("mkdir");
    fs::write(
        pkg.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n",
    )
    .expect("toml");
    fs::write(&main_den, source).expect("write main.den");
    let out = common::denim_cmd()
        .current_dir(&pkg)
        .arg("fix")
        .output()
        .expect("denim fix");
    let fixed = fs::read_to_string(&main_den).expect("read main.den");
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    (pkg, out.status.success(), fixed, stderr)
}

#[test]
fn denim_fix_changes_nothing_else_in_a_package_with_syntax_errors() {
    let source = "\
struct Cmd {
    args: [..]string
}

fn main() {
    c := Cmd{args: [..]string{\"-x\", \"-k\"}}
    n := int(5)
    print(\"{c.args.len} {n}\")
    m := )
}
";
    let (_, ok, fixed, stderr) = fix_one_file_package("fix-syntax-errors", source);
    assert_eq!(fixed, source);
    assert!(!ok, "a file it cannot read is a failure");
    assert!(
        stderr.contains("main.den:9:") && stderr.contains("correct the syntax errors above"),
        "{stderr}"
    );
}

#[test]
fn denim_fix_keeps_types_that_decide_a_type_parameter() {
    let source = "\
enum Shape {
    Side(n: int)
    Dot
}

fn size[T](xs: [..]T) -> int {
    return xs.len
}

fn same[T](own x: T) -> T {
    return x
}

fn main() {
    mut xs := [..]int{}
    print(\"{size(xs)} {size([..]string{})}\")
    xs.push(1)
    s := same(Shape.Side(3))
    n := switch s {
        case Shape.Side(n): n
        case Shape.Dot: 0
    }
    print(\"{n} {xs.len}\")
}
";
    let (pkg, ok, fixed, stderr) = fix_one_file_package("fix-type-params", source);
    assert!(ok, "{stderr}");
    for kept in [
        "xs := [..]int{}",
        "size([..]string{})",
        "same(Shape.Side(3))",
    ] {
        assert!(fixed.contains(kept), "lost `{kept}`:\n{fixed}");
    }
    let run = common::denim_cmd()
        .current_dir(&pkg)
        .arg("run")
        .output()
        .expect("denim run");
    assert_eq!(
        String::from_utf8_lossy(&run.stdout),
        "0 0\n3 1\n",
        "{fixed}\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
}

#[test]
fn denim_fix_keeps_locals_used_in_a_call_to_a_missing_method() {
    let dir = temp_dir("fix-missing-method");
    let path = dir.join("extend.den");
    let source = "fn main() {\n    mut xs := [..]u8{}\n    ys := [..]u8{}\n    xs.extend(ys)\n    print(xs.len)\n}\n";
    fs::write(&path, source).expect("write extend.den");

    let out = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["fix", "extend.den"])
        .output()
        .expect("denim fix");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let after = fs::read_to_string(&path).expect("read extend.den");
    assert!(
        after.contains("ys := ") && !after.contains("_ := [..]u8{}"),
        "`ys` is used by the failing call and must not be renamed:\n{after}"
    );
}

#[test]
fn denim_fix_upgrades_empty_list_from_push_try_list_expected_type_and_test_blocks() {
    let dir = common::temp_dir("fix-list-push-trylist-tests");

    // 1. Single file: `mut ss := list()` followed by `ss.push(...)`, `return try_list(1, 2)` with
    //    expected `Result[[..]u8, AllocError]`, and `list(1, 2)` inside a `test` block.
    let single = dir.join("upgrade.den");
    fs::write(
        &single,
        r#"fn make_bytes() -> Result[[..]u8, AllocError] {
    return try_list(1, 2)
}

fn collect_labels(n: int) -> [..]string {
    mut ss := list()
    for i in 0..n {
        ss.push("a{i}")
    }
    return own ss
}

fn main() {
    ss := collect_labels(3)
    bs := make_bytes() or _ { return }
    print("{ss.len}:{ss[2]}:{bs.len}:{bs[1]}")
}

test "list in test block" {
    xs := list(1, 2)
    assert(xs.len == 2)
    assert(xs[0] + xs[1] == 3)
}
"#,
    )
    .expect("write upgrade.den");

    let fix_out = common::denim_cmd()
        .current_dir(&dir)
        .args(["fix", "upgrade.den"])
        .output()
        .expect("denim fix upgrade.den");
    assert!(
        fix_out.status.success(),
        "denim fix failed:\n{}",
        String::from_utf8_lossy(&fix_out.stderr)
    );
    let fixed = fs::read_to_string(&single).expect("read fixed upgrade.den");
    for expected in [
        "return [u8(1), 2][..].try_clone()",
        "mut ss := [..]string{}",
        "xs := [..]int{1, 2}",
    ] {
        assert!(
            fixed.contains(expected),
            "expected `{expected}` after denim fix:\n{fixed}"
        );
    }

    let run_out = common::denim_cmd()
        .current_dir(&dir)
        .args(["run", "upgrade.den"])
        .output()
        .expect("denim run upgrade.den");
    assert!(
        run_out.status.success(),
        "denim run failed:\n{}",
        String::from_utf8_lossy(&run_out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run_out.stdout).trim(), "3:a2:2:2");

    let test_out = common::denim_cmd()
        .current_dir(&dir)
        .args(["test", "upgrade.den"])
        .output()
        .expect("denim test upgrade.den");
    assert!(
        test_out.status.success(),
        "denim test failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&test_out.stdout),
        String::from_utf8_lossy(&test_out.stderr)
    );

    // 2. Package directory: `denim fix` must also fix `test` blocks so `denim test` passes.
    let pkg = dir.join("pkg");
    let src_dir = pkg.join("src");
    fs::create_dir_all(&src_dir).expect("mkdir pkg/src");
    fs::write(
        pkg.join("package.toml"),
        "[package]\nname = \"pkg\"\nversion = \"0.1.0\"\n",
    )
    .expect("write package.toml");
    let main_den = src_dir.join("main.den");
    fs::write(
        &main_den,
        r#"fn main() {}

test "pkg test block" {
    xs := list(1, 2)
    mut ss := list()
    ss.push("ok")
    assert(xs.len == 2)
    assert(ss[0] == "ok")
}
"#,
    )
    .expect("write pkg/src/main.den");

    let pkg_fix = common::denim_cmd()
        .current_dir(&pkg)
        .args(["fix"])
        .output()
        .expect("denim fix pkg");
    assert!(
        pkg_fix.status.success(),
        "denim fix pkg failed:\n{}",
        String::from_utf8_lossy(&pkg_fix.stderr)
    );
    let pkg_fixed = fs::read_to_string(&main_den).expect("read pkg main.den");
    assert!(
        pkg_fixed.contains("xs := [..]int{1, 2}") && pkg_fixed.contains("mut ss := [..]string{}"),
        "expected package test block to be fixed:\n{pkg_fixed}"
    );

    let pkg_test = common::denim_cmd()
        .current_dir(&pkg)
        .args(["test"])
        .output()
        .expect("denim test pkg");
    assert!(
        pkg_test.status.success(),
        "denim test pkg failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&pkg_test.stdout),
        String::from_utf8_lossy(&pkg_test.stderr)
    );
}

#[test]
fn denim_fix_keeps_a_case_binding_whose_drop_runs_when_the_case_ends() {
    let source = "\
struct T {
    n: int

    fn drop(mut self) {
        print(self.n)
    }
}

fn make(n: int) -> Option[T] {
    return T{n: n}
}

fn main() {
    switch make(1) {
        case Some(a):
            print(100)
        case None:
            print(0)
    }
}
";
    let (_, ok, fixed, stderr) = fix_one_file_package("fix-drop-binding", source);
    assert!(ok, "{stderr}");
    assert_eq!(fixed, source);
}

#[test]
fn denim_fix_renames_std_args_to_std_cli_and_leaves_locals_alone() {
    let dir = temp_dir("fix-std-cli");
    let path = dir.join("old.den");
    let old = "\
use std.args
use std.os

struct Opts {
    of: int
}

fn first(mut a: args.Args) -> Result[Option[args.Arg], args.Error] {
    return a.next()
}

fn zero(_: args.Args) -> int {
    return 0
}

fn count(args: Opts) -> int {
    return args.of
}

fn main() {
    mut a := args.of(os.args())
    switch first(mut a) {
        case Ok(Some(.Flag(name))):
            print(name)
        case Err(.Missing(flag)):
            print(flag)
        default:
            print(\"{zero(args.of([..]string{}))}\")
    }
    word := args.Arg.Word(\"w\")
    failed := args.Error.Unexpected(\"x\")
    print(word == word)
    print(\"{failed}\")
    args := os.args()
    print(args.len)
    print(count(Opts{of: 1}))
}
";
    fs::write(&path, old).expect("write old.den");
    let denim = |command: &str| {
        crate::common::denim_cmd()
            .current_dir(&dir)
            .args([command, "old.den"])
            .output()
            .expect("run denim")
    };

    let before = denim("check");
    assert!(!before.status.success());
    let stderr = String::from_utf8_lossy(&before.stderr);
    assert!(stderr.contains("`std.args` is now `std.cli`"), "{stderr}");

    let fix_out = denim("fix");
    assert!(
        fix_out.status.success(),
        "denim fix failed: {}",
        String::from_utf8_lossy(&fix_out.stderr)
    );
    let expected = old
        .replace("use std.args", "use std.cli")
        .replace("args.of(", "cli.parser(")
        .replace("args.Args", "cli.Parser")
        .replace("args.Arg", "cli.Arg")
        .replace("args.Error", "cli.Error");
    let fixed = fs::read_to_string(&path).expect("read fixed file");
    assert_eq!(fixed, expected);
    assert!(fixed.contains("return args.of\n") && fixed.contains("os.args()"));

    let after = denim("check");
    assert!(
        after.status.success(),
        "fixed file does not check:\n{}",
        String::from_utf8_lossy(&after.stderr)
    );
}

#[test]
fn denim_fix_adds_alloc_to_an_allocator_after_with_alloc() {
    let dir = temp_dir("denim_fix_with_allocator");
    let path = dir.join("old_alloc.den");
    let old = "use std.mem

struct App {
    arena: mem.Arena

    fn run(self) {
        with Alloc = self.arena {
            print(\"field {1}\")
        }
    }
}

struct Wrapped {
    arena: mem.Arena

    fn alloc(self) -> Alloc {
        return self.arena.alloc()
    }
}

fn main() {
    arena := mem.Arena.new(1024)
    lim := mem.Limit.new(4096)
    wrapped := Wrapped{arena: mem.Arena.new(64)}
    with Alloc = arena {
        print(\"local {2}\")
    }
    with Alloc = mem.Arena.new(1024) {
        print(\"temporary {3}\")
    }
    with Alloc = lim {
        with Alloc = arena {
            print(\"nested {4}\")
        }
    }
    with Alloc = wrapped {
        print(\"own type {5}\")
    }
    app := App{arena: mem.Arena.new(1024)}
    app.run()
}
";
    fs::write(&path, old).expect("write old_alloc.den");
    let denim = |command: &str| {
        common::denim_cmd()
            .current_dir(&dir)
            .args([command, "old_alloc.den"])
            .output()
            .expect("run denim")
    };

    let chk = denim("check");
    let stderr = String::from_utf8_lossy(&chk.stderr);
    assert!(
        stderr.contains("fix │ with Alloc = self.arena.alloc() {"),
        "{stderr}"
    );

    let fix_out = denim("fix");
    assert!(
        fix_out.status.success(),
        "denim fix failed: {}",
        String::from_utf8_lossy(&fix_out.stderr)
    );
    let expected = old
        .replace("= self.arena {", "= self.arena.alloc() {")
        .replace("= arena {", "= arena.alloc() {")
        .replace("= mem.Arena.new(1024) {", "= mem.Arena.new(1024).alloc() {")
        .replace("= lim {", "= lim.alloc() {")
        .replace("= wrapped {", "= wrapped.alloc() {");
    let fixed = fs::read_to_string(&path).expect("read fixed file");
    assert_eq!(fixed, expected);

    let after = denim("check");
    assert!(
        after.status.success(),
        "fixed file does not check:\n{}",
        String::from_utf8_lossy(&after.stderr)
    );
    if common::clang_available() {
        let run_out = denim("run");
        assert!(
            run_out.status.success(),
            "fixed file does not run:\n{}",
            String::from_utf8_lossy(&run_out.stderr)
        );
        assert_eq!(
            String::from_utf8_lossy(&run_out.stdout),
            "local 2\ntemporary 3\nnested 4\nown type 5\nfield 1\n"
        );
    }
}

#[test]
fn with_alloc_of_a_type_without_an_alloc_method_is_a_type_error_with_no_rewrite() {
    let dir = temp_dir("denim_fix_with_non_allocator");
    let old = "struct S {
    n: int

    fn alloc(self) -> int {
        return self.n
    }
}

fn main() {
    s := S{n: 1}
    with Alloc = s {
        print(\"x\")
    }
}
";
    let path = dir.join("not_alloc.den");
    fs::write(&path, old).expect("write not_alloc.den");
    let out = common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "not_alloc.den"])
        .output()
        .expect("denim check");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("expects `Alloc`, got `S`"), "{stderr}");
    assert!(!stderr.contains("s.alloc()"), "{stderr}");
}

#[test]
fn clone_in_of_the_arena_is_told_to_clone_inside_a_with_block_that_lacks_alloc() {
    let dir = temp_dir("denim_fix_clone_in_provider");
    let path = dir.join("old_alloc.den");
    let old = "use std.mem

fn main() {
    arena := mem.Arena.new(1024)
    text := \"a {1}\"
    with Alloc = arena {
        copy := text.clone_in(arena)
        print(copy)
    }
}
";
    fs::write(&path, old).expect("write old_alloc.den");
    let out = common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "old_alloc.den"])
        .output()
        .expect("run denim");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("copy := text.clone()"), "{stderr}");
    assert!(!stderr.contains("clone_in(mem.heap)"), "{stderr}");
}

#[test]
fn denim_fix_removes_own_from_what_for_iterates() {
    if !clang_available() {
        eprintln!("skipping `denim fix` e2e test: clang not found");
        return;
    }

    let dir = temp_dir("driver-fix-for-own");
    let path = dir.join("own_in_for.den");
    fs::write(
        &path,
        "fn main() {\n    mut names := [..]string{\"a\", \"b\"}\n    for s in own names {\n        print(s)\n    }\n    for n in own [..]int{7} {\n        print(n)\n    }\n}\n",
    )
    .expect("write own_in_for.den");

    let fix_out = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["fix", "own_in_for.den"])
        .output()
        .expect("denim fix");
    assert!(
        fix_out.status.success(),
        "denim fix failed: {}",
        String::from_utf8_lossy(&fix_out.stderr)
    );
    let fixed = fs::read_to_string(&path).expect("read fixed file");
    assert_eq!(
        fixed,
        "fn main() {\n    mut names := [..]string{\"a\", \"b\"}\n    for s in names {\n        print(s)\n    }\n    for n in [..]int{7} {\n        print(n)\n    }\n}\n"
    );

    let run = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["run", "own_in_for.den"])
        .output()
        .expect("denim run");
    assert_eq!(String::from_utf8_lossy(&run.stdout), "a\nb\n7\n");
}

#[test]
fn denim_fix_ignores_fields_a_variant_gained() {
    if !clang_available() {
        eprintln!("skipping `denim fix` e2e test: clang not found");
        return;
    }

    let dir = temp_dir("driver-fix-variant-fields");
    let path = dir.join("fields.den");
    fs::write(
        &path,
        "use std.fs\n\nfn main() {\n    switch fs.read(\"\") {\n        case Err(.Io(p)):\n            print(p)\n        default:\n            print(\"other\")\n    }\n}\n",
    )
    .expect("write fields.den");

    let fix_out = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["fix", "fields.den"])
        .output()
        .expect("denim fix");
    assert!(
        fix_out.status.success(),
        "denim fix failed: {}",
        String::from_utf8_lossy(&fix_out.stderr)
    );
    let fixed = fs::read_to_string(&path).expect("read fixed file");
    assert!(fixed.contains("case Err(.Io(p, _)):"), "{fixed}");

    let run = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["run", "fields.den"])
        .output()
        .expect("denim run");
    assert_eq!(String::from_utf8_lossy(&run.stdout), "other\n");
}

#[test]
fn denim_fix_splits_io_stream_and_adds_error_codes() {
    if !clang_available() {
        eprintln!("skipping `denim fix` e2e test: clang not found");
        return;
    }

    let dir = temp_dir("driver-fix-io-stream");
    let path = dir.join("streams.den");
    fs::write(
        &path,
        r#"use std.fs
use std.io
use std.proc

struct Log {
    out: io.Stream

    fn say(self, s: string) {
        _ := self.out.write_all(s)
    }
}

fn first(s: io.Stream) -> int {
    mut buf := [1]u8{}
    return s.read(mut buf) or 0
}

fn lines(own s: io.Stream) -> io.Reader {
    return io.reader(own s, 64)
}

fn source(p: string) -> Result[io.Stream, fs.Error] {
    return fs.open(p)
}

fn why(e: io.Error) -> string {
    return switch e {
        case .Io: "io"
        default: "other"
    }
}

fn start(e: proc.Error) -> string {
    return switch e {
        case .FailedToStart: "start"
        default: "other"
    }
}

fn main() {
    log := Log{out: io.stdout()}
    log.say("hello\n")
    _ := first(io.stdin())
    _ := lines(own io.stdin())
    missing := source("missing").is_err()
    print("{missing} {why(.Closed)} {start(.OutOfMemory)}")
}
"#,
    )
    .expect("write streams.den");

    let fix_out = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["fix", "streams.den"])
        .output()
        .expect("denim fix");
    assert!(
        fix_out.status.success(),
        "denim fix failed: {}",
        String::from_utf8_lossy(&fix_out.stderr)
    );
    let fixed = fs::read_to_string(&path).expect("read fixed file");
    for want in [
        "    out: io.Output\n",
        "fn first(s: io.Input)",
        "fn lines(own s: io.Input)",
        "Result[io.Input, fs.Error]",
        "case .Io(_):",
        "case .FailedToStart(_):",
    ] {
        assert!(fixed.contains(want), "missing `{want}` in:\n{fixed}");
    }

    let run = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["run", "streams.den"])
        .stdin(std::process::Stdio::null())
        .output()
        .expect("denim run");
    assert_eq!(
        String::from_utf8_lossy(&run.stdout),
        "hello\ntrue other other\n",
        "{}",
        String::from_utf8_lossy(&run.stderr)
    );
}

/// A row that repeats the type of the list around it is a hint, and `denim fix` removes the type.
#[test]
fn denim_fix_removes_the_type_of_list_rows() {
    let dir = common::temp_dir("fix-list-rows");
    let path = dir.join("rows.den");
    fs::write(
        &path,
        "\
type Row = [..]int

fn main() {
    a := [..][..]int{[..]int{1, 2}, {3}, [..]int{}}
    b := [..][..][..]int{[..][..]int{[..]int{1}}, {}}
    c := [..][..]int{
        [..]int{1},
        {2},
    }
    kept := [..]Row{[..]int{1}}
    print(\"{a=} {b=} {c=} {kept=}\")
}
",
    )
    .expect("write rows.den");
    let run = |args: &[&str]| {
        common::denim_cmd()
            .current_dir(&dir)
            .args(args)
            .output()
            .expect("denim")
    };
    let before = run(&["run", "rows.den"]);
    let hints = String::from_utf8_lossy(&before.stderr).to_string();
    assert!(
        hints.contains("hint: `[..]int` is not needed here"),
        "{hints}"
    );
    assert!(run(&["fix", "rows.den"]).status.success());
    let fixed = fs::read_to_string(&path).expect("read rows.den");
    assert_eq!(
        fixed,
        "\
type Row = [..]int

fn main() {
    a := [..][..]int{ {1, 2}, {3}, {} }
    b := [..][..][..]int{ { {1} }, {} }
    c := [..][..]int{
        {1},
        {2},
    }
    kept := [..]Row{[..]int{1}}
    print(\"{a=} {b=} {c=} {kept=}\")
}
"
    );
    assert!(run(&["fmt", "--check", "rows.den"]).status.success());
    let after = run(&["run", "rows.den"]);
    assert_eq!(after.stdout, before.stdout);
    assert!(!String::from_utf8_lossy(&after.stderr).contains("hint:"));
}

/// A number local used to take its type from a later line. `denim fix` writes that type where
/// the local is set.
#[test]
fn fix_writes_the_number_type_a_later_line_used_to_decide() {
    let before = "\
fn take_i32(mut v: i32) {
    v += 1
}

fn take_u8(v: u8) {
    _ := v
}

fn take_f32(v: f32) {
    _ := v
}

fn main() {
    mut status := 0
    take_i32(mut status)
    scale := 1.5
    take_f32(scale)
    for i in 8..33 {
        take_u8(i)
    }
    mut total := 0
    xs := [..]u64{1, 2}
    for x in xs {
        total += x
    }
    mut best := None
    best = total
    print(\"{status} {total} {best=}\")
}
";
    let dir = temp_dir("fix_number_types");
    let file = dir.join("n.den");
    std::fs::write(&file, before).expect("write n.den");
    let run = |command: &str| {
        crate::common::denim_cmd()
            .current_dir(&dir)
            .args([command, "n.den"])
            .output()
            .expect("denim n.den")
    };
    let check = run("check");
    let err = String::from_utf8_lossy(&check.stderr);
    assert!(
        !check.status.success()
            && err.contains("`status` is `int` from the line that sets it, but is used as `i32`")
            && err.contains("fix 14 │ mut status := i32(0)"),
        "{err}"
    );
    assert!(run("fix").status.success());
    let after = before
        .replace("status := 0", "status := i32(0)")
        .replace("scale := 1.5", "scale := f32(1.5)")
        .replace("8..33", "u8(8)..33")
        .replace("total := 0", "total := u64(0)");
    assert_eq!(std::fs::read_to_string(&file).expect("read n.den"), after);
    let check = run("check");
    let err = String::from_utf8_lossy(&check.stderr);
    assert!(check.status.success() && !err.contains("hint:"), "{err}");
}

/// `sort_by`, `sort_unstable`, `sort_unstable_by` and `make_mut` were renamed, and there is no
/// plain `sort`. `denim fix` writes the new names.
#[test]
fn fix_renames_the_sort_functions_and_make_mut() {
    let before = "\
struct Counter {
    n: int
}

fn main() {
    mut xs := [..]int{3, 1, 2}
    sort(mut xs)
    sort_by(mut xs, (a, b) => a < b)
    sort_unstable(mut xs)
    sort_unstable_by(mut xs, (a, b) => a < b)
    xs.sort()
    xs.sort_by((a, b) => a < b)
    try_sort_by(mut xs, (a, b) => a < b) or e {
        panic(\"{e}\")
    }
    mut r := ref Counter{n: 1}
    with mut c := r.make_mut() {
        c.n += 1
    }
    print(\"{xs[0]} {xs[2]} {r.n}\")
}
";
    let dir = temp_dir("fix_sort_names");
    let file = dir.join("s.den");
    std::fs::write(&file, before).expect("write s.den");
    let run = |command: &str| {
        crate::common::denim_cmd()
            .current_dir(&dir)
            .args([command, "s.den"])
            .output()
            .expect("denim s.den")
    };
    let check = run("check");
    let err = String::from_utf8_lossy(&check.stderr);
    for part in [
        "there is no plain `sort`",
        "`sort_by` is now `sort_stable_alloc_by`",
        "`sort_unstable` is now `sort_in_place`",
        "`sort_unstable_by` is now `sort_in_place_by`",
        "`try_sort_by` is now `try_sort_stable_alloc_by`",
        "`make_mut` is now `clone_mut`",
    ] {
        assert!(err.contains(part), "missing `{part}` in:\n{err}");
    }
    assert!(run("fix").status.success());
    let stable = "sort_stable_alloc_by(mut xs, (left, right) => left < right)";
    let after = before
        .replace("    sort(mut xs)\n", &format!("    {stable}\n"))
        .replace("    xs.sort()\n", &format!("    {stable}\n"))
        .replace("    sort_by(mut xs, ", "    sort_stable_alloc_by(mut xs, ")
        .replace("    xs.sort_by(", "    sort_stable_alloc_by(mut xs, ")
        .replace("    sort_unstable(", "    sort_in_place(")
        .replace("    sort_unstable_by(", "    sort_in_place_by(")
        .replace("    try_sort_by(", "    try_sort_stable_alloc_by(")
        .replace("r.make_mut()", "r.clone_mut()");
    assert_eq!(std::fs::read_to_string(&file).expect("read s.den"), after);
    let run_out = run("run");
    assert_eq!(
        String::from_utf8_lossy(&run_out.stdout).trim(),
        "1 3 2",
        "{}",
        String::from_utf8_lossy(&run_out.stderr)
    );
}

#[test]
fn fix_of_plain_sort_does_not_reuse_a_visible_name() {
    let dir = temp_dir("fix_sort_visible_names");
    let file = dir.join("s.den");
    let before = "\
fn main() {
    left := 1
    mut xs := [..]int{2, 1}
    sort(mut xs)
    f := (right: int) => {
        mut ys := [..]int{right, left}
        ys.sort()
        print(\"{ys[0]}\")
    }
    f(3)
    print(\"{xs[0]}\")
}
";
    std::fs::write(&file, before).expect("write s.den");
    let run = |command: &str| {
        crate::common::denim_cmd()
            .current_dir(&dir)
            .args([command, "s.den"])
            .output()
            .expect("denim s.den")
    };
    assert!(run("fix").status.success());
    let check = run("check");
    let fixed = std::fs::read_to_string(&file).expect("read s.den");
    assert!(
        check.status.success(),
        "{}\n{fixed}",
        String::from_utf8_lossy(&check.stderr)
    );
    let call = "(sort_left, sort_right) => sort_left < sort_right)";
    assert_eq!(fixed.matches(call).count(), 2, "{fixed}");
}
