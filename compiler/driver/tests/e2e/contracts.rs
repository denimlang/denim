//! Contract rules in types and asserts (`CNT-*`): element, struct, loop and tagged-return rules, checked under sanitizers.

use crate::common::{build_emit_and_run_san, temp_dir};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn compile_with_sanitizers(src: &Path, dir: &Path, name: &str) -> (PathBuf, String) {
    let proto = env!("CARGO_BIN_EXE_proto");
    let c_path = dir.join(format!("{name}.c"));
    let dbg_bin = dir.join(format!("{name}_dbg"));
    let build = Command::new(proto)
        .args([
            "build",
            src.to_str().unwrap(),
            "--emit-c",
            c_path.to_str().unwrap(),
            "-o",
            dbg_bin.to_str().unwrap(),
        ])
        .output()
        .expect("proto build --emit-c");
    assert!(
        build.status.success(),
        "proto build failed:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let build_stdout = String::from_utf8_lossy(&build.stdout).into_owned();

    let san_bin = dir.join(format!("{name}_san"));
    let cc = Command::new("clang")
        .args([
            "-std=c11",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-pedantic",
            "-fno-strict-aliasing",
            "-fsanitize=undefined,address",
            "-fno-omit-frame-pointer",
            c_path.to_str().unwrap(),
            "-o",
            san_bin.to_str().unwrap(),
        ])
        .output()
        .expect("clang with sanitizers");
    assert!(
        cc.status.success(),
        "clang sanitizer build failed:\n{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    (san_bin, build_stdout)
}

// spec: CNT-02, CNT-04, CNT-06, CHK-09
#[test]
fn m5b_exit_test_contracts_both_runs_and_sanitizers() {
    let dir = temp_dir("exit-test");
    let src = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/run/m5b_contracts.pk");
    let (san_bin, build_out) = compile_with_sanitizers(&src, &dir, "m5b_contracts");
    assert!(
        build_out.contains("8 checks, 6 proved, 2 run at runtime"),
        "expected Percent, clamp promise, both parts of get req, and xs[i] all proved; got:\n{build_out}"
    );

    // Run 1: no arguments -> 10%, 6, 1.
    let run0 = Command::new(&san_bin).output().expect("run 0 args");
    assert!(
        run0.status.success(),
        "expected 0-arg run to succeed:\n{}",
        String::from_utf8_lossy(&run0.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run0.stdout), "10%\n6\n1\n");

    // Run 2: 2 arguments -> traps at Range line naming rule and values `lo = 3, hi = 1`.
    let run2 = Command::new(&san_bin)
        .args(["arg1", "arg2"])
        .output()
        .expect("run 2 args");
    assert_eq!(run2.status.code(), Some(1), "expected exit 1 on trap");
    assert_eq!(String::from_utf8_lossy(&run2.stdout), "30%\n6\n");
    let stderr = String::from_utf8_lossy(&run2.stderr);
    assert!(
        stderr.contains("m5b_contracts.pk:29: trap: rule failed: hi >= lo (lo = 3, hi = 1)"),
        "unexpected trap output:\n{stderr}"
    );

    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-02, CHK-09
#[test]
fn m5b_cnt02_element_rules_widening_and_walk_count() {
    let dir = temp_dir("cnt02-elem");
    let src = dir.join("elem.pk");
    fs::write(
        &src,
        "\
use std.os

type CodeLen = u8 in 0..=15

fn first_as_len(xs: []CodeLen) -> u8 in 0..=15 {
    assert(xs.len > 0)
    return xs[0]
}

fn main() {
    mut cs := [..]CodeLen{}
    cs.push(5)
    cs.push(15)
    a := first_as_len(cs)
    w := int(a) + 1
    n := os.args().len
    raw := [u8(1), u8(n), u8(12)]
    b := first_as_len(raw)
    print(\"{a},{w},{b}\")
}
",
    )
    .expect("write elem.pk");

    let (san_bin, build_out) = compile_with_sanitizers(&src, &dir, "elem");
    assert!(
        build_out.contains("(1 walks a list)"),
        "expected unruled []u8 -> []CodeLen walk counted in build line:\n{build_out}"
    );

    let ok_run = Command::new(&san_bin).output().expect("run elem ok");
    assert!(
        ok_run.status.success(),
        "{}",
        String::from_utf8_lossy(&ok_run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&ok_run.stdout), "5,6,1\n");

    // Pass 16 arguments so `n = 17` exceeds `CodeLen` (`0..=15`) -> runtime trap!
    let args16: Vec<&str> = vec!["x"; 16];
    let bad_run = Command::new(&san_bin)
        .args(&args16)
        .output()
        .expect("run elem bad");
    assert_eq!(bad_run.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&bad_run.stderr);
    assert!(
        stderr.contains("rule failed:") && stderr.contains("elem = 17"),
        "expected element rule trap with elem = 17, got:\n{stderr}"
    );

    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-03
#[test]
fn m5b_cnt03_result_and_option_rules_only_cover_ok_and_some() {
    let dir = temp_dir("cnt03-res-opt");
    let src = dir.join("res_opt.pk");
    fs::write(
        &src,
        "\
enum ParseErr { Bad }

pub fn parse_prefix(xs: []int, want: int) -> Result[int in 0..=xs.len, ParseErr] {
    if want < 0 || want > xs.len {
        return Err(ParseErr.Bad)
    }
    return Ok(want)
}

fn find_first(xs: []int, target: int) -> Option[int in 0..xs.len] {
    for i in 0..xs.len {
        if xs[i] == target {
            return Some(i)
        }
    }
    return None
}

fn main() {
    arr := [10, 20, 30]
    // Err path must NOT trigger Ok rule check.
    bad := parse_prefix(arr, 99)
    bad_ok := switch bad {
        case Ok(_): false
        case Err(_): true
    }
    // Ok path proves `0 <= k <= arr.len`, so `arr[..k]` is proved!
    k := parse_prefix(arr, 2) or 0
    sub := arr[..k]
    // Some path proves `0 <= idx < arr.len`, so `arr[idx]` is proved!
    found := switch find_first(arr, 20) {
        case Some(idx): arr[idx]
        case None: -1
    }
    miss := switch find_first(arr, 999) {
        case Some(idx): arr[idx]
        case None: -1
    }
    print(\"{bad_ok},{sub.len},{found},{miss}\")
}
",
    )
    .expect("write res_opt.pk");

    let (san_bin, build_out) = compile_with_sanitizers(&src, &dir, "res_opt");
    assert!(
        build_out.contains("0 run at runtime"),
        "expected all Result/Option rule checks and caller bounds checks proved:\n{build_out}"
    );
    let run = Command::new(&san_bin).output().expect("run res_opt");
    assert!(
        run.status.success(),
        "{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout), "true,2,20,-1\n");

    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-04, CHK-09
#[test]
fn m5b_cnt04_top_contracts_pub_hint_and_blame() {
    let dir = temp_dir("cnt04-top");
    let src = dir.join("top.pk");
    fs::write(
        &src,
        "\
use std.os

pub fn below_top_hint(x: int) -> int {
    y := x + 1
    assert(x >= 0)
    return y
}

pub fn require_pos(x: int) -> int {
    assert(x > 0)
    return x
}

fn main() {
    n := os.args().len - 1
    print(\"{below_top_hint(5)}\")
    print(\"{require_pos(n)}\")
}
",
    )
    .expect("write top.pk");

    let proto = env!("CARGO_BIN_EXE_proto");
    let chk = Command::new(proto)
        .args(["check", src.to_str().unwrap()])
        .output()
        .expect("proto check top.pk");
    assert!(
        chk.status.success(),
        "{}",
        String::from_utf8_lossy(&chk.stderr)
    );
    let chk_stderr = String::from_utf8_lossy(&chk.stderr);
    assert!(
        chk_stderr.contains("hint:") && chk_stderr.contains("below the top"),
        "expected CNT-04 hint for assert right below top in pub fn:\n{chk_stderr}"
    );

    let (san_bin, _) = compile_with_sanitizers(&src, &dir, "top");
    // With 0 args: n = 0 -> caller line 17 fails requirement `x > 0`!
    let run_fail = Command::new(&san_bin).output().expect("run top fail");
    assert_eq!(run_fail.status.code(), Some(1));
    let err = String::from_utf8_lossy(&run_fail.stderr);
    assert!(
        err.contains("top.pk:17: trap: requirement failed: x > 0"),
        "expected caller blame on line 17, got:\n{err}"
    );
    // With 1 arg: n = 1 -> succeeds!
    let run_ok = Command::new(&san_bin)
        .arg("a")
        .output()
        .expect("run top ok");
    assert!(
        run_ok.status.success(),
        "{}",
        String::from_utf8_lossy(&run_ok.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run_ok.stdout), "6\n1\n");

    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-06, CHK-09
#[test]
fn m5b_cnt06_struct_invariants_incremental_pub_exit_and_walk_list_count() {
    let dir = temp_dir("cnt06-inv");
    let src = dir.join("sorted.pk");
    fs::write(
        &src,
        "\
use std.os

fn is_sorted(xs: []int) -> bool {
    for i in 1..xs.len {
        if xs[i - 1] > xs[i] {
            return false
        }
    }
    return true
}

pub struct SortedList {
    items: [..]int
    tag: int
    assert(is_sorted(items))
}

impl SortedList {
    pub fn set_tag(mut self, t: int) {
        // Mutates only `tag` (not `items`) -> incremental: 0 walk-list checks at exit!
        self.tag = t
    }

    fn break_and_fix(mut self) {
        // Private helper may temporarily break & restore invariant.
        self.items.push(100)
        _ := self.items.pop()
    }

    pub fn push_val(mut self, v: int) {
        self.break_and_fix()
        self.items.push(v)
    }
}

fn main() {
    mut raw := [..]int{}
    raw.push(1)
    raw.push(5)
    mut s := SortedList{ items: raw, tag: 0 }
    s.set_tag(7)
    n := os.args().len
    s.push_val(10 - n)
    print(\"{s.tag},{s.items.len}\")
}
",
    )
    .expect("write sorted.pk");

    let (san_bin, build_out) = compile_with_sanitizers(&src, &dir, "sorted");
    // Construction + `break_and_fix` exit + `push_val` exit = 3 checks walking a list (`set_tag` does NOT walk!).
    assert!(
        build_out.contains("(3 walk a list)"),
        "expected `(3 walk a list)` in build output:\n{build_out}"
    );

    // 0 args -> pushes 9 after [1, 5] -> sorted, succeeds!
    let ok = Command::new(&san_bin).output().expect("run sorted ok");
    assert!(
        ok.status.success(),
        "{}",
        String::from_utf8_lossy(&ok.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&ok.stdout), "7,3\n");

    // 6 args -> n = 7 -> pushes 3 after [1, 5] -> pub method exit traps!
    let args6: Vec<&str> = vec!["a"; 6];
    let bad = Command::new(&san_bin)
        .args(&args6)
        .output()
        .expect("run sorted bad");
    assert_eq!(bad.status.code(), Some(1));
    let err = String::from_utf8_lossy(&bad.stderr);
    assert!(
        err.contains("trap: rule failed: is_sorted(items)"),
        "expected pub method exit invariant trap, got:\n{err}"
    );

    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-08, CNT-10
#[test]
fn m5b_cnt08_pub_fn_requirement_error_and_proto_fix_never_applies() {
    let dir = temp_dir("cnt08-fix");
    let src = dir.join("first.pk");
    let orig =
        "pub fn first(xs: []int) -> int { return xs[0] }\nfn main() { print(\"{first([1])}\") }\n";
    fs::write(&src, orig).expect("write first.pk");

    let proto = env!("CARGO_BIN_EXE_proto");
    let chk = Command::new(proto)
        .args(["check", src.to_str().unwrap()])
        .output()
        .expect("proto check first.pk");
    assert!(!chk.status.success());
    let stderr = String::from_utf8_lossy(&chk.stderr);
    assert!(
        stderr.contains("`pub fn first` must require or check `xs.len > 0`")
            && stderr.contains("fix │ assert(xs.len > 0)")
            && stderr.contains("or │ if xs.len == 0 { return ... }"),
        "unexpected CNT-08 diagnostic:\n{stderr}"
    );

    // `proto fix` must NEVER auto-apply either of the two fixes!
    let _ = Command::new(proto)
        .args(["fix", src.to_str().unwrap()])
        .output()
        .expect("proto fix first.pk");
    assert_eq!(
        fs::read_to_string(&src).expect("read first.pk"),
        orig,
        "proto fix must not touch CNT-08 error"
    );

    // Private `fn first` does NOT get CNT-08 error (runs at runtime / uses private inference).
    let priv_src = dir.join("priv_first.pk");
    fs::write(
        &priv_src,
        "fn first(xs: []int) -> int { return xs[0] }\nfn main() { print(\"{first([7, 8])}\") }\n",
    )
    .expect("write priv_first.pk");
    let (san_bin, _) = compile_with_sanitizers(&priv_src, &dir, "priv_first");
    let run = Command::new(&san_bin).output().expect("run priv_first");
    assert!(run.status.success());
    assert_eq!(String::from_utf8_lossy(&run.stdout), "7\n");

    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-09, CNT-07
#[test]
fn m5b_cnt09_loop_top_assert_inductive_invariant_and_test_assert_soundness() {
    let dir = temp_dir("cnt09-loop");
    let src = dir.join("bsearch.pk");
    fs::write(
        &src,
        "\
fn find_ge(xs: []int, target: int) -> int {
    mut lo := 0
    mut hi := xs.len
    for lo < hi {
        assert(lo >= 0 && hi <= xs.len)
        mid := lo + (hi - lo) / 2
        if xs[mid] < target {
            lo = mid + 1
        } else {
            hi = mid
        }
    }
    return lo
}

fn main() {
    arr := [2, 4, 6, 8, 10]
    print(\"{find_ge(arr, 7)}\")
}
",
    )
    .expect("write bsearch.pk");

    let (san_bin, build_out) = compile_with_sanitizers(&src, &dir, "bsearch");
    assert!(
        build_out.contains("0 run at runtime"),
        "expected inductive loop invariant + midpoint + xs[mid] all proved:\n{build_out}"
    );
    let run = Command::new(&san_bin).output().expect("run bsearch");
    assert!(run.status.success());
    assert_eq!(String::from_utf8_lossy(&run.stdout), "3\n");

    // Verify `test assert` at top of a loop does NOT prove bounds (`CNT-07`).
    let ta_src = dir.join("loop_test_assert.pk");
    fs::write(
        &ta_src,
        "\
use std.os

fn bad_idx(xs: []int) -> int {
    mut i := os.args().len - 10
    for i < xs.len {
        test assert(i >= 0)
        return xs[i]
    }
    return 0
}

fn main() {
    print(\"{bad_idx([1, 2, 3])}\")
}
",
    )
    .expect("write loop_test_assert.pk");
    let (ta_bin, ta_build) = compile_with_sanitizers(&ta_src, &dir, "loop_ta");
    assert!(
        !ta_build.contains("0 run at runtime"),
        "test assert at top of loop must NEVER prove xs[i]:\n{ta_build}"
    );
    let ta_run = Command::new(&ta_bin).output().expect("run loop_ta");
    assert_eq!(
        ta_run.status.code(),
        Some(1),
        "expected runtime bounds trap"
    );

    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-06, TYP-25
#[test]
fn m5b_cnt06_struct_test_assert_and_cross_package_pub_type_and_readonly_field() {
    let dir = temp_dir("cnt06-pkg");
    let lib_dir = dir.join("libpkg");
    let app_dir = dir.join("app");
    fs::create_dir_all(&lib_dir).expect("mkdir libpkg");
    fs::create_dir_all(&app_dir).expect("mkdir app");

    fs::write(
        lib_dir.join("package.toml"),
        "[package]\nname = \"libpkg\"\nversion = \"0.1.0\"\n",
    )
    .expect("write libpkg manifest");
    fs::write(
        lib_dir.join("lib.pk"),
        "\
pub type Percent = int in 0..=100

pub struct Range {
    pub lo: int
    pub hi: int >= lo
}

pub fn make_range(lo: int, hi: int >= lo) -> Range {
    return Range{ lo: lo, hi: hi }
}

pub fn make_pct(p: Percent) -> int {
    return p
}
",
    )
    .expect("write libpkg/lib.pk");

    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n\n[deps]\nlibpkg = { path = \"../libpkg\" }\n",
    )
    .expect("write app manifest");
    // Attempt to mutate rule-named `pub` field `r.lo` from outside package -> rejected!
    fs::write(
        app_dir.join("main.pk"),
        "\
use libpkg

fn main() {
    mut r := libpkg.make_range(1, 5)
    r.lo = 10
    print(\"{libpkg.make_pct(50)},{r.lo}\")
}
",
    )
    .expect("write app/main.pk");

    let proto = env!("CARGO_BIN_EXE_proto");
    let bad = Command::new(proto)
        .args(["check", "."])
        .current_dir(&app_dir)
        .output()
        .expect("proto check cross-pkg");
    assert!(
        !bad.status.success(),
        "expected read-only rule-named field rejection"
    );
    let stderr = String::from_utf8_lossy(&bad.stderr);
    assert!(
        stderr.contains("read-only outside its package"),
        "expected read-only outside package error, got:\n{stderr}"
    );
    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-06, CNT-07
#[test]
fn m5b_cnt06_struct_test_assert_erased_in_build_and_enforced_in_proto_test() {
    let dir = temp_dir("cnt06-ta");
    let proto = env!("CARGO_BIN_EXE_proto");
    let ta_src = dir.join("struct_test_assert.pk");
    fs::write(
        &ta_src,
        "\
fn is_sorted(xs: []int) -> bool {
    for i in 1..xs.len {
        if xs[i - 1] > xs[i] { return false }
    }
    return true
}

struct FastSorted {
    items: [..]int
    test assert(is_sorted(items))
}

fn main() {
    mut xs := [..]int{}
    xs.push(5)
    xs.push(1)
    s := FastSorted{ items: xs }
    print(\"{s.items.len}\")
}

test \"catches unsorted in test\" {
    mut xs := [..]int{}
    xs.push(5)
    xs.push(1)
    s := FastSorted{ items: xs }
    assert(s.items.len == 2)
}
",
    )
    .expect("write struct_test_assert.pk");

    let (san_bin, build_out) = compile_with_sanitizers(&ta_src, &dir, "struct_ta");
    // Normal build erases `test assert`: succeeds at runtime even with unsorted `[5, 1]`!
    let run = Command::new(&san_bin).output().expect("run struct_ta");
    assert!(
        run.status.success(),
        "normal build should erase struct test assert:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout), "2\n");
    let _ = build_out;

    // `proto test` runs struct `test assert` and catches the unsorted `[5, 1]`!
    let test_run = Command::new(proto)
        .args(["test", ta_src.to_str().unwrap()])
        .output()
        .expect("proto test struct_ta");
    assert!(
        !test_run.status.success(),
        "expected proto test to fail on struct test assert"
    );

    let _ = fs::remove_dir_all(&dir);
}

// spec: STM-09
#[test]
fn g6_const_ptr_struct_params_sanitized_and_mut_closure_alias_rejected() {
    let dir = temp_dir("g6-const-ptr");
    let src = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/run/176_m5c_g6_const_ptr_struct_params.pk");
    let reject_src = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/reject/233_m5c_g6_const_ptr_mut_closure_alias.pk");

    let (c_text, run, san_run) = build_emit_and_run_san(&src, &dir, "g6");
    assert!(
        c_text.contains("const proto_ty_Big *p_b"),
        "expected large read-only struct param to pass as `const proto_ty_Big *p_b`"
    );
    let expected = "20\n20\n20\n100\n25\n";
    assert!(run.status.success(), "g6 binary failed");
    assert_eq!(String::from_utf8_lossy(&run.stdout), expected);
    assert!(san_run.status.success(), "san g6 failed");
    assert_eq!(String::from_utf8_lossy(&san_run.stdout), expected);

    let rej = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["check", reject_src.to_str().unwrap()])
        .output()
        .expect("proto check g6 reject");
    assert!(
        !rej.status.success(),
        "expected aliasing mut closure call rejected"
    );
    let stderr = String::from_utf8_lossy(&rej.stderr);
    assert!(
        stderr.contains("cannot read `b` while it is mutably borrowed by `f`")
            && stderr.contains("cannot both read and mutate `b` in the same call"),
        "unexpected reject diagnostic:\n{stderr}"
    );

    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-06, CHK-09
#[test]
fn g7_mut_struct_arg_in_loop_has_no_runtime_rule_check_and_field_still_traps() {
    let dir = temp_dir("g7-mut-struct");
    let proto = env!("CARGO_BIN_EXE_proto");

    // 1. Loop calling `step(mut c)` then `peek(c, xs)` has no runtime rule checks on `c`.
    let loop_src = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/run/177_m5c_g7_mut_struct_arg_not_dirty.pk");
    let report = Command::new(proto)
        .args(["report", "--short", loop_src.to_str().unwrap()])
        .output()
        .expect("proto report g7");
    assert!(report.status.success(), "proto report failed");
    let rep_out = String::from_utf8_lossy(&report.stdout);
    assert!(
        !rep_out.contains("rule could fail") && !rep_out.contains("fn run_loop"),
        "expected no runtime rule checks in `run_loop` after G7:\n{rep_out}"
    );
    let (_, run, san_run) = build_emit_and_run_san(&loop_src, &dir, "g7_loop");
    assert!(run.status.success() && san_run.status.success());
    assert_eq!(String::from_utf8_lossy(&san_run.stdout), "3\n");

    // 2. Passing a field struct `step(mut o.c)` still dirties enclosing `o` and traps.
    let outer_src = dir.join("g7_outer_trap.pk");
    fs::write(
        &outer_src,
        r#"
struct Counter {
    n: int in 0..=10
}
struct Outer {
    c: Counter
    limit: int in 0..=10
    assert(c.n <= limit)
}
fn step(mut c: Counter) {
    if c.n < 10 {
        c.n += 1
    }
}
fn peek_outer(o: Outer) -> int {
    return o.limit - o.c.n
}
fn main() {
    mut o := Outer{ c: Counter{ n: 0 }, limit: 1 }
    mut s := 0
    for _ in 0..3 {
        s += peek_outer(o)
        step(mut o.c)
    }
    print("{s}")
}
"#,
    )
    .expect("write g7_outer_trap.pk");
    let (_, _, orun) = build_emit_and_run_san(&outer_src, &dir, "g7_outer");
    assert!(!orun.status.success(), "expected broken Outer rule to trap");
    assert!(
        String::from_utf8_lossy(&orun.stderr).contains("rule failed: c.n <= limit"),
        "expected Outer rule trap, got:\n{}",
        String::from_utf8_lossy(&orun.stderr)
    );

    let _ = fs::remove_dir_all(&dir);
}

// spec: EXP-07
#[test]
fn h1_const_ptr_projected_args_snapshot_before_mut_arg() {
    let dir = temp_dir("h1-const-ptr");
    let list_src = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/run/178_m5c_h1_const_ptr_list_elem_and_mut_list.pk");
    let field_src = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/run/179_m5c_h1_const_ptr_field_and_mut_outer.pk");

    let (list_c, list_run, list_san) = build_emit_and_run_san(&list_src, &dir, "h1_list");
    assert!(
        list_c.contains("const proto_ty_Big *p_x"),
        "expected Big param to pass as `const proto_ty_Big *p_x`"
    );
    let list_expected = "10 20 30 40\n91 92 93 94\n";
    assert!(list_run.status.success(), "h1 list binary failed");
    assert_eq!(String::from_utf8_lossy(&list_run.stdout), list_expected);
    assert!(list_san.status.success(), "h1 list ASan/UBSan failed");
    assert_eq!(String::from_utf8_lossy(&list_san.stdout), list_expected);

    let (field_c, field_run, field_san) = build_emit_and_run_san(&field_src, &dir, "h1_field");
    assert!(
        field_c.contains("const proto_ty_Big *p_x"),
        "expected Big param to pass as `const proto_ty_Big *p_x`"
    );
    let field_expected = "11\n777\n";
    assert!(field_run.status.success(), "h1 field binary failed");
    assert_eq!(String::from_utf8_lossy(&field_run.stdout), field_expected);
    assert!(field_san.status.success(), "h1 field ASan/UBSan failed");
    assert_eq!(String::from_utf8_lossy(&field_san.stdout), field_expected);

    let _ = fs::remove_dir_all(&dir);
}

// spec: CHK-11, CHK-12
#[test]
fn m5c_ne_safe_div_after_if_eq_zero_return() {
    let dir = temp_dir("ne_safe_div");
    let src_path = dir.join("safe_div.pk");
    fs::write(
        &src_path,
        "\
fn safe_div(a: int, b: int) -> int {
    if b == 0 {
        return 0
    }
    if a < 0 {
        return 0
    }
    return a / b
}

fn main() {
    print(\"{safe_div(10, 2)} {safe_div(10, -2)} {safe_div(10, 0)}\")
}
",
    )
    .expect("write safe_div.pk");

    let (c_src, run_out, san_out) = build_emit_and_run_san(&src_path, &dir, "safe_div");
    assert!(
        !c_src.contains("proto_rt_check_div_zero"),
        "safe_div division-by-zero check must be certified and deleted:\n{c_src}"
    );
    assert_eq!(String::from_utf8_lossy(&run_out.stdout), "5 -5 0\n");
    assert_eq!(String::from_utf8_lossy(&san_out.stdout), "5 -5 0\n");

    let proto = env!("CARGO_BIN_EXE_proto");
    let rep = Command::new(proto)
        .current_dir(&dir)
        .args(["report", "safe_div.pk"])
        .output()
        .expect("proto report safe_div.pk");
    assert!(rep.status.success());
    assert!(
        String::from_utf8_lossy(&rep.stdout).contains("2 checks, 2 proved, 0 run at runtime"),
        "unexpected report:\n{}",
        String::from_utf8_lossy(&rep.stdout)
    );

    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-03, CHK-12
#[test]
fn tagged_return_rule_checked_before_wrap_proves_caller_and_traps_on_oob_under_san() {
    let dir = temp_dir("cnt03_prewrap_summary");
    let src_path = dir.join("tagged_ret.pk");
    fs::write(
        &src_path,
        r#"
use std.os

enum E { Bad }

fn bounded_idx(x: int) -> Result[int in 0..=3, E] {
    if x < -100 {
        return Err(E.Bad)
    }
    return Ok(x)
}

fn read_at(xs: [4]int, x: int) -> Result[int, E] {
    i := bounded_idx(x)?
    return Ok(xs[i])
}

fn main() {
    xs := [10, 20, 30, 40]
    n := os.args().len
    if n <= 1 {
        v := read_at(xs, 2) or { panic("err") }
        print("{v}")
    } else {
        v := read_at(xs, 99) or { panic("err") }
        print("{v}")
    }
}
"#,
    )
    .expect("write tagged_ret.pk");

    let proto = env!("CARGO_BIN_EXE_proto");
    let check = Command::new(proto)
        .env("PROTO_STRICT_CERTIFY", "1")
        .args(["report", "--short", src_path.to_str().unwrap()])
        .output()
        .expect("proto report");
    assert!(
        check.status.success(),
        "strict certify report failed:\n{}",
        String::from_utf8_lossy(&check.stderr)
    );
    let report = String::from_utf8_lossy(&check.stdout);
    assert!(
        !report.contains("fn read_at"),
        "caller `xs[i]` bounds check must be proved & certified from ResultOk return rule:\n{report}"
    );

    let (_, run, san_run) = build_emit_and_run_san(&src_path, &dir, "tagged_ret");
    assert!(run.status.success());
    assert!(san_run.status.success());
    assert_eq!(String::from_utf8_lossy(&san_run.stdout), "30\n");

    let san_bin = dir.join("tagged_ret_san");
    let trap = Command::new(&san_bin)
        .arg("trigger")
        .output()
        .expect("run san trap");
    assert!(!trap.status.success(), "expected return-rule trap");
    let trap_err = String::from_utf8_lossy(&trap.stderr);
    assert!(
        trap_err.contains("trap:") && trap_err.contains("0..=3"),
        "expected return-rule trap naming `0..=3`:\n{trap_err}"
    );

    let _ = fs::remove_dir_all(&dir);
}

const M5C_15B_COND_JUMPS_SRC: &str = r#"
use std.os

fn safe_if(xs: []int, i: int) -> int {
    if i >= 0 && i < xs.len {
        return xs[i]
    }
    return 0
}

fn safe_or_guard(xs: []int, i: int) -> int {
    if i < 0 || i >= xs.len {
        return 0
    }
    return xs[i]
}

fn safe_while(xs: []int) -> int {
    mut i := 0
    mut s := 0
    for i >= 0 && i < xs.len {
        s = xs[i]
        i += 1
    }
    return s
}

fn safe_value_and(xs: []int, i: int) -> int {
    ok := i >= 0 && i < xs.len
    if ok {
        return xs[i]
    }
    return 0
}

fn safe_or_assert(x: int) {
    assert(x <= 0 || x >= 1)
}

fn body_assert(xs: []int, i: int) -> int {
    _ := 0
    assert(i >= 0 && i < xs.len)
    return xs[i]
}

fn or_assert_trap(x: int) {
    _ := 0
    assert(x == 0 || x == 1)
}

fn main() {
    xs := [10, 20, 30]
    n := os.args().len
    safe_or_assert(n)
    if n == 1 {
        print("{safe_if(xs, 1)} {safe_or_guard(xs, 2)} {safe_while(xs)} {safe_value_and(xs, 0)}")
    } else if n == 2 {
        print("{body_assert(xs, -2)}")
    } else if n == 3 {
        print("{body_assert(xs, 5)}")
    } else {
        or_assert_trap(9)
    }
}
"#;

// spec: CHK-09, CHK-12, CNT-04, EXP-07
#[test]
fn m5c_15b_cond_jumps_and_split_assert_under_san_and_strict_certify() {
    let dir = temp_dir("m5c_15b_conds");
    let src_path = dir.join("cond_jumps.pk");
    fs::write(&src_path, M5C_15B_COND_JUMPS_SRC).expect("write cond_jumps.pk");

    let proto = env!("CARGO_BIN_EXE_proto");
    let rep = Command::new(proto)
        .env("PROTO_STRICT_CERTIFY", "1")
        .args(["report", "--short", src_path.to_str().unwrap()])
        .output()
        .expect("proto report");
    assert!(
        rep.status.success(),
        "strict certify report failed:\n{}",
        String::from_utf8_lossy(&rep.stderr)
    );
    let report = String::from_utf8_lossy(&rep.stdout);
    for proved_fn in [
        "fn safe_if",
        "fn safe_or_guard",
        "fn safe_while",
        "fn safe_value_and",
        "fn safe_or_assert",
    ] {
        assert!(
            !report.contains(proved_fn),
            "{proved_fn} should be 100% proved & certified:\n{report}"
        );
    }

    let (_, run, san_run) = build_emit_and_run_san(&src_path, &dir, "cond_jumps");
    assert!(run.status.success());
    assert!(san_run.status.success());
    assert_eq!(String::from_utf8_lossy(&san_run.stdout), "20 30 30 10\n");

    let san_bin = dir.join("cond_jumps_san");
    for (args, want) in [
        (vec!["a"], "assertion failed: i >= 0 (i = -2)"),
        (
            vec!["a", "b"],
            "assertion failed: i < xs.len (i = 5, xs.len = 3)",
        ),
        (
            vec!["a", "b", "c"],
            "assertion failed: x == 0 || x == 1 (x = 9)",
        ),
    ] {
        let trap = Command::new(&san_bin)
            .args(&args)
            .output()
            .expect("run trap");
        assert!(!trap.status.success(), "expected trap for {args:?}");
        let err = String::from_utf8_lossy(&trap.stderr);
        assert!(err.contains(want), "expected `{want}` in:\n{err}");
    }

    let _ = fs::remove_dir_all(&dir);
}

const M5C_17_PROOF_STORE_SRC: &str = "\
use std.os
fn safe_get(xs: []int, i: int) -> int {
    if i >= 0 && i < xs.len {
        return xs[i]
    }
    return 0
}
fn unchecked_add(x: int) -> int {
    return x + 1
}
fn main() {
    xs := [10, 20, 30]
    n := os.args().len
    print(\"{safe_get(xs[..], 1)} {unchecked_add(n)}\")
}
";

// spec: CHK-12
#[test]
fn m5c_17_proof_store_caches_and_rechecks_under_san() {
    let dir = temp_dir("m5c_17_proof_store_hit");
    let store_dir = dir.join("proof_store");
    let src_path = dir.join("cached.pk");
    fs::write(&src_path, M5C_17_PROOF_STORE_SRC).expect("write cached.pk");

    let proto = env!("CARGO_BIN_EXE_proto");
    let c1 = dir.join("out1.c");
    let c2 = dir.join("out2.c");

    // 1. Cold build populates the proof store under strict certify.
    let b1 = Command::new(proto)
        .env("PROTO_PROOF_STORE_DIR", &store_dir)
        .env("PROTO_STRICT_CERTIFY", "1")
        .args([
            "build",
            "--emit-c",
            c1.to_str().unwrap(),
            src_path.to_str().unwrap(),
            "-o",
            dir.join("bin1").to_str().unwrap(),
        ])
        .output()
        .expect("cold proto build");
    assert!(
        b1.status.success(),
        "cold build failed:\n{}",
        String::from_utf8_lossy(&b1.stderr)
    );
    let cert_count = fs::read_dir(&store_dir)
        .expect("read proof store")
        .flatten()
        .filter(|e| e.path().extension().and_then(|x| x.to_str()) == Some("cert"))
        .count();
    assert!(
        cert_count >= 3,
        "expected >= 3 cached certs, got {cert_count}"
    );

    // 2. Warm build hits the proof store, emits identical C, and runs clean under ASan/UBSan.
    let b2 = Command::new(proto)
        .env("PROTO_PROOF_STORE_DIR", &store_dir)
        .env("PROTO_STRICT_CERTIFY", "1")
        .args([
            "build",
            "--emit-c",
            c2.to_str().unwrap(),
            src_path.to_str().unwrap(),
            "-o",
            dir.join("bin2").to_str().unwrap(),
        ])
        .output()
        .expect("warm proto build");
    assert!(
        b2.status.success(),
        "warm build failed:\n{}",
        String::from_utf8_lossy(&b2.stderr)
    );
    assert_eq!(
        fs::read_to_string(&c1).expect("read out1.c"),
        fs::read_to_string(&c2).expect("read out2.c"),
        "cached build must emit identical C"
    );

    let san_bin = dir.join("cached_san");
    let cc = Command::new("clang")
        .args([
            "-std=c11",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-pedantic",
            "-fno-strict-aliasing",
            "-fsanitize=undefined,address",
            "-fno-omit-frame-pointer",
            c2.to_str().unwrap(),
            "-o",
            san_bin.to_str().unwrap(),
        ])
        .output()
        .expect("compile under san");
    assert!(
        cc.status.success(),
        "san compile failed:\n{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let san_run = Command::new(&san_bin).output().expect("run san binary");
    assert!(san_run.status.success());
    assert_eq!(String::from_utf8_lossy(&san_run.stdout), "20 2\n");

    let _ = fs::remove_dir_all(&dir);
}

// spec: CHK-12
#[test]
fn m5c_17_proof_store_tamper_recheck_and_size_cap() {
    let dir = temp_dir("m5c_17_proof_store_tamper");
    let store_dir = dir.join("proof_store");
    let src_path = dir.join("cached.pk");
    fs::write(&src_path, M5C_17_PROOF_STORE_SRC).expect("write cached.pk");

    let proto = env!("CARGO_BIN_EXE_proto");
    let chk_ok = Command::new(proto)
        .env("PROTO_PROOF_STORE_DIR", &store_dir)
        .args(["check", src_path.to_str().unwrap()])
        .output()
        .expect("cold proto check");
    assert!(chk_ok.status.success());
    let ok_line = String::from_utf8_lossy(&chk_ok.stdout).to_string();

    // Tamper with every cached certificate on disk; `certify_module` must reject on re-check.
    for entry in fs::read_dir(&store_dir)
        .expect("read proof store")
        .flatten()
    {
        let path = entry.path();
        if path.extension().and_then(|x| x.to_str()) != Some("cert") {
            continue;
        }
        let bytes = fs::read(&path).expect("read cached cert");
        let mut bundle =
            proto_prove::store::codec::decode_cert_bundle(&bytes).expect("decode cached cert");
        for fc in &mut bundle {
            for blk in &mut fc.blocks {
                if let proto_certify::linear::LinearBlockCert::Live(facts) = blk
                    && let Some(first) = facts.first_mut()
                {
                    first.body.rhs -= 1000;
                }
            }
        }
        fs::write(
            &path,
            proto_prove::store::codec::encode_cert_bundle(&bundle),
        )
        .expect("write tampered cert");
    }

    let strict_tampered = Command::new(proto)
        .env("PROTO_PROOF_STORE_DIR", &store_dir)
        .env("PROTO_STRICT_CERTIFY", "1")
        .args(["check", src_path.to_str().unwrap()])
        .output()
        .expect("strict check on tampered store");
    assert!(
        !strict_tampered.status.success(),
        "PROTO_STRICT_CERTIFY must reject tampered cached certificate"
    );

    let normal_tampered = Command::new(proto)
        .env("PROTO_PROOF_STORE_DIR", &store_dir)
        .args(["check", src_path.to_str().unwrap()])
        .output()
        .expect("normal check on tampered store");
    assert!(normal_tampered.status.success());
    let tampered_line = String::from_utf8_lossy(&normal_tampered.stdout).to_string();
    assert_ne!(
        ok_line, tampered_line,
        "tampered cached cert must restore checks to runtime:\nbefore: {ok_line}\nafter:  {tampered_line}"
    );

    // Size-capped store evicts older entries to stay within PROTO_PROOF_STORE_MAX_BYTES.
    let capped_dir = dir.join("capped_store");
    let cap: u64 = 1200;
    let capped = Command::new(proto)
        .env("PROTO_PROOF_STORE_DIR", &capped_dir)
        .env("PROTO_PROOF_STORE_MAX_BYTES", cap.to_string())
        .args(["check", src_path.to_str().unwrap()])
        .output()
        .expect("capped proto check");
    assert!(capped.status.success());
    let total_bytes: u64 = fs::read_dir(&capped_dir)
        .expect("read capped store")
        .flatten()
        .filter(|e| e.path().extension().and_then(|x| x.to_str()) == Some("cert"))
        .map(|e| e.metadata().expect("meta").len())
        .sum();
    assert!(
        total_bytes <= cap,
        "capped proof store size ({total_bytes} B) exceeded cap ({cap} B)"
    );

    let _ = fs::remove_dir_all(&dir);
}
