//! Contract rules in types and asserts: element, struct, loop and tagged-return rules, checked under sanitizers.

use crate::common::{CLANG_SAN_FLAGS, build_emit_and_run_san, denim_cmd, temp_dir};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn compile_with_sanitizers(src: &Path, dir: &Path, name: &str) -> (PathBuf, String) {
    let c_path = dir.join(format!("{name}.c"));
    let dbg_bin = dir.join(format!("{name}_dbg"));
    let build = denim_cmd()
        .args([
            "build",
            src.to_str().unwrap(),
            "--emit-c",
            c_path.to_str().unwrap(),
            "-o",
            dbg_bin.to_str().unwrap(),
        ])
        .output()
        .expect("denim build --emit-c");
    assert!(
        build.status.success(),
        "denim build failed:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let build_stdout = String::from_utf8_lossy(&build.stdout).into_owned();

    let san_bin = dir.join(format!("{name}_san"));
    let cc = Command::new("clang")
        .args(CLANG_SAN_FLAGS)
        .args([c_path.to_str().unwrap(), "-o", san_bin.to_str().unwrap()])
        .output()
        .expect("clang with sanitizers");
    assert!(
        cc.status.success(),
        "clang sanitizer build failed:\n{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    (san_bin, build_stdout)
}

#[test]
fn m5b_exit_test_contracts_both_runs_and_sanitizers() {
    let dir = temp_dir("exit-test");
    let src = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/run/m5b_contracts.den");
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
    assert_eq!(run2.status.code(), Some(70), "expected exit 70 on trap");
    assert_eq!(String::from_utf8_lossy(&run2.stdout), "30%\n6\n");
    let stderr = String::from_utf8_lossy(&run2.stderr);
    assert!(
        stderr.contains("m5b_contracts.den:28: trap: rule failed: hi >= lo (lo = 3, hi = 1)"),
        "unexpected trap output:\n{stderr}"
    );
}

#[test]
fn m5b_cnt02_element_rules_widening_and_walk_count() {
    let dir = temp_dir("cnt02-elem");
    let src = dir.join("elem.den");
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
    .expect("write elem.den");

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
    assert_eq!(bad_run.status.code(), Some(70));
    let stderr = String::from_utf8_lossy(&bad_run.stderr);
    assert!(
        stderr.contains("rule failed:") && stderr.contains("elem = 17"),
        "expected element rule trap with elem = 17, got:\n{stderr}"
    );
}

#[test]
fn m5b_cnt03_result_and_option_rules_only_cover_ok_and_some() {
    let dir = temp_dir("cnt03-res-opt");
    let src = dir.join("res_opt.den");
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

fn find_first(xs: []int, needle: int) -> Option[int in 0..xs.len] {
    for i in 0..xs.len {
        if xs[i] == needle {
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
    .expect("write res_opt.den");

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
}

#[test]
fn m5b_cnt04_top_contracts_pub_hint_and_blame() {
    let dir = temp_dir("cnt04-top");
    let src = dir.join("top.den");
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
    .expect("write top.den");

    let chk = crate::common::denim_cmd()
        .args(["check", src.to_str().unwrap()])
        .output()
        .expect("denim check top.den");
    assert!(
        chk.status.success(),
        "{}",
        String::from_utf8_lossy(&chk.stderr)
    );
    let chk_stderr = String::from_utf8_lossy(&chk.stderr);
    assert!(
        chk_stderr.contains("hint:") && chk_stderr.contains("below the top"),
        "expected hint for assert right below top in pub fn:\n{chk_stderr}"
    );

    let (san_bin, _) = compile_with_sanitizers(&src, &dir, "top");
    // With 0 args: n = 0 -> caller line 17 fails requirement `x > 0`!
    let run_fail = Command::new(&san_bin).output().expect("run top fail");
    assert_eq!(run_fail.status.code(), Some(70));
    let err = String::from_utf8_lossy(&run_fail.stderr);
    assert!(
        err.contains("top.den:17: trap: requirement failed: x > 0"),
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
}

#[test]
fn m5b_cnt06_struct_invariants_incremental_pub_exit_and_walk_list_count() {
    let dir = temp_dir("cnt06-inv");
    let src = dir.join("sorted.den");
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
    mut s := SortedList{ items: own raw, tag: 0 }
    s.set_tag(7)
    n := os.args().len
    s.push_val(10 - n)
    print(\"{s.tag},{s.items.len}\")
}
",
    )
    .expect("write sorted.den");

    let (san_bin, build_out) = compile_with_sanitizers(&src, &dir, "sorted");
    // Construction + shared `__check_rule_SortedList` (called by `break_and_fix` and `push_val`,
    // never by `set_tag`) = 2 checks walking a list.
    assert!(
        build_out.contains("(2 walk a list)"),
        "expected `(2 walk a list)` in build output:\n{build_out}"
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
    assert_eq!(bad.status.code(), Some(70));
    let err = String::from_utf8_lossy(&bad.stderr);
    assert!(
        err.contains("trap: rule failed: is_sorted(items)"),
        "expected pub method exit invariant trap, got:\n{err}"
    );
}

#[test]
fn m5b_cnt08_pub_fn_requirement_error_and_denim_fix_never_applies() {
    let dir = temp_dir("cnt08-fix");
    let src = dir.join("first.den");
    let orig =
        "pub fn first(xs: []int) -> int { return xs[0] }\nfn main() { print(\"{first([1])}\") }\n";
    fs::write(&src, orig).expect("write first.den");

    let chk = crate::common::denim_cmd()
        .args(["check", src.to_str().unwrap()])
        .output()
        .expect("denim check first.den");
    assert!(!chk.status.success());
    let stderr = String::from_utf8_lossy(&chk.stderr);
    assert!(
        stderr.contains("`pub fn first` must require or check `xs.len > 0`")
            && stderr.contains("assert(xs.len > 0)")
            && stderr.contains("if xs.len == 0 { return ... }")
            && !stderr.contains("fix │ assert(xs.len > 0)"),
        "unexpected missing-requirement diagnostic:\n{stderr}"
    );

    // `denim fix` must NEVER auto-apply either of the two fixes!
    let _ = crate::common::denim_cmd()
        .args(["fix", src.to_str().unwrap()])
        .output()
        .expect("denim fix first.den");
    assert_eq!(
        fs::read_to_string(&src).expect("read first.den"),
        orig,
        "denim fix must not touch missing-requirement error"
    );

    // Private `fn first` does NOT get a missing-requirement error (runs at runtime / uses private inference).
    let priv_src = dir.join("priv_first.den");
    fs::write(
        &priv_src,
        "fn first(xs: []int) -> int { return xs[0] }\nfn main() { print(\"{first([7, 8])}\") }\n",
    )
    .expect("write priv_first.den");
    let (san_bin, _) = compile_with_sanitizers(&priv_src, &dir, "priv_first");
    let run = Command::new(&san_bin).output().expect("run priv_first");
    assert!(run.status.success());
    assert_eq!(String::from_utf8_lossy(&run.stdout), "7\n");
}

#[test]
fn m5b_cnt09_loop_top_assert_inductive_invariant_and_test_assert_soundness() {
    let dir = temp_dir("cnt09-loop");
    let src = dir.join("bsearch.den");
    fs::write(
        &src,
        "\
fn find_ge(xs: []int, needle: int) -> int {
    mut lo := 0
    mut hi := xs.len
    for lo < hi {
        assert(lo >= 0 && hi <= xs.len)
        mid := lo + (hi - lo) / 2
        if xs[mid] < needle {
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
    .expect("write bsearch.den");

    let (san_bin, build_out) = compile_with_sanitizers(&src, &dir, "bsearch");
    assert!(
        build_out.contains("0 run at runtime"),
        "expected inductive loop invariant + midpoint + xs[mid] all proved:\n{build_out}"
    );
    let run = Command::new(&san_bin).output().expect("run bsearch");
    assert!(run.status.success());
    assert_eq!(String::from_utf8_lossy(&run.stdout), "3\n");

    // Verify `test assert` at top of a loop does NOT prove bounds.
    let ta_src = dir.join("loop_test_assert.den");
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
    .expect("write loop_test_assert.den");
    let (ta_bin, ta_build) = compile_with_sanitizers(&ta_src, &dir, "loop_ta");
    assert!(
        !ta_build.contains("0 run at runtime"),
        "test assert at top of loop must NEVER prove xs[i]:\n{ta_build}"
    );
    let ta_run = Command::new(&ta_bin).output().expect("run loop_ta");
    assert_eq!(
        ta_run.status.code(),
        Some(70),
        "expected runtime bounds trap"
    );
}

#[test]
fn m5b_cnt06_struct_test_assert_and_cross_package_pub_type_and_readonly_field() {
    let dir = temp_dir("cnt06-pkg");
    let lib_dir = dir.join("libpkg");
    let app_dir = dir.join("app");
    fs::create_dir_all(lib_dir.join("src")).expect("mkdir libpkg/src");
    fs::create_dir_all(app_dir.join("src")).expect("mkdir app/src");

    fs::write(
        lib_dir.join("package.toml"),
        "[package]\nname = \"libpkg\"\nversion = \"0.1.0\"\n",
    )
    .expect("write libpkg manifest");
    fs::write(
        lib_dir.join("src/lib.den"),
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
    .expect("write libpkg/lib.den");

    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n\n[deps]\nlibpkg = { path = \"../libpkg\" }\n",
    )
    .expect("write app manifest");
    // Attempt to mutate rule-named `pub` field `r.lo` from outside package -> rejected!
    fs::write(
        app_dir.join("src/main.den"),
        "\
use libpkg

fn main() {
    mut r := libpkg.make_range(1, 5)
    r.lo = 10
    print(\"{libpkg.make_pct(50)},{r.lo}\")
}
",
    )
    .expect("write app/main.den");

    let bad = crate::common::denim_cmd()
        .args(["check", "."])
        .current_dir(&app_dir)
        .output()
        .expect("denim check cross-pkg");
    assert!(
        !bad.status.success(),
        "expected read-only rule-named field rejection"
    );
    let stderr = String::from_utf8_lossy(&bad.stderr);
    assert!(
        stderr.contains("read-only outside its package"),
        "expected read-only outside package error, got:\n{stderr}"
    );
}

#[test]
fn m5b_cnt06_struct_test_assert_erased_in_build_and_enforced_in_denim_test() {
    let dir = temp_dir("cnt06-ta");
    let ta_src = dir.join("struct_test_assert.den");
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
    s := FastSorted{ items: own xs }
    print(\"{s.items.len}\")
}

test \"catches unsorted in test\" {
    mut xs := [..]int{}
    xs.push(5)
    xs.push(1)
    s := FastSorted{ items: own xs }
    assert(s.items.len == 2)
}
",
    )
    .expect("write struct_test_assert.den");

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

    // `denim test` runs struct `test assert` and catches the unsorted `[5, 1]`!
    let test_run = crate::common::denim_cmd()
        .args(["test", ta_src.to_str().unwrap()])
        .output()
        .expect("denim test struct_ta");
    assert!(
        !test_run.status.success(),
        "expected denim test to fail on struct test assert"
    );
}

#[test]
fn g6_const_ptr_struct_params_sanitized_and_mut_closure_alias_rejected() {
    let dir = temp_dir("g6-const-ptr");
    let src = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/run/176_m5c_g6_const_ptr_struct_params.den");
    let reject_src = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/reject/233_m5c_g6_const_ptr_mut_closure_alias.den");

    let (c_text, run, san_run) = build_emit_and_run_san(&src, &dir, "g6");
    assert!(
        c_text.contains("const denim_ty_Big *p_b"),
        "expected large read-only struct param to pass as `const denim_ty_Big *p_b`"
    );
    let expected = "20\n20\n20\n100\n25\n";
    assert!(run.status.success(), "g6 binary failed");
    assert_eq!(String::from_utf8_lossy(&run.stdout), expected);
    assert!(san_run.status.success(), "san g6 failed");
    assert_eq!(String::from_utf8_lossy(&san_run.stdout), expected);

    let rej = crate::common::denim_cmd()
        .args(["check", reject_src.to_str().unwrap()])
        .output()
        .expect("denim check g6 reject");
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
}

#[test]
fn g7_mut_struct_arg_in_loop_has_no_runtime_rule_check_and_field_still_traps() {
    let dir = temp_dir("g7-mut-struct");

    // 1. Loop calling `step(mut c)` then `peek(c, xs)` has no runtime rule checks on `c`.
    let loop_src = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/run/177_m5c_g7_mut_struct_arg_not_dirty.den");
    let report = crate::common::denim_cmd()
        .args(["report", "--short", loop_src.to_str().unwrap()])
        .output()
        .expect("denim report g7");
    assert!(report.status.success(), "denim report failed");
    let rep_out = String::from_utf8_lossy(&report.stdout);
    assert!(
        !rep_out.contains("rule could fail") && !rep_out.contains("fn run_loop"),
        "expected no runtime rule checks in `run_loop` after G7:\n{rep_out}"
    );
    let (_, run, san_run) = build_emit_and_run_san(&loop_src, &dir, "g7_loop");
    assert!(run.status.success() && san_run.status.success());
    assert_eq!(String::from_utf8_lossy(&san_run.stdout), "3\n");

    // 2. Passing a field struct `step(mut o.c)` still dirties enclosing `o` and traps.
    let outer_src = dir.join("g7_outer_trap.den");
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
    .expect("write g7_outer_trap.den");
    let (_, _, orun) = build_emit_and_run_san(&outer_src, &dir, "g7_outer");
    assert!(!orun.status.success(), "expected broken Outer rule to trap");
    assert!(
        String::from_utf8_lossy(&orun.stderr).contains("rule failed: c.n <= limit"),
        "expected Outer rule trap, got:\n{}",
        String::from_utf8_lossy(&orun.stderr)
    );
}

#[test]
fn h1_const_ptr_projected_args_snapshot_before_mut_arg() {
    let dir = temp_dir("h1-const-ptr");
    let list_src = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/run/178_m5c_h1_const_ptr_list_elem_and_mut_list.den");
    let field_src = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/run/179_m5c_h1_const_ptr_field_and_mut_outer.den");

    let (list_c, list_run, list_san) = build_emit_and_run_san(&list_src, &dir, "h1_list");
    assert!(
        list_c.contains("const denim_ty_Big *p_x"),
        "expected Big param to pass as `const denim_ty_Big *p_x`"
    );
    let list_expected = "10 20 30 40\n91 92 93 94\n";
    assert!(list_run.status.success(), "h1 list binary failed");
    assert_eq!(String::from_utf8_lossy(&list_run.stdout), list_expected);
    assert!(list_san.status.success(), "h1 list ASan/UBSan failed");
    assert_eq!(String::from_utf8_lossy(&list_san.stdout), list_expected);

    let (field_c, field_run, field_san) = build_emit_and_run_san(&field_src, &dir, "h1_field");
    assert!(
        field_c.contains("const denim_ty_Big *p_x"),
        "expected Big param to pass as `const denim_ty_Big *p_x`"
    );
    let field_expected = "11\n777\n";
    assert!(field_run.status.success(), "h1 field binary failed");
    assert_eq!(String::from_utf8_lossy(&field_run.stdout), field_expected);
    assert!(field_san.status.success(), "h1 field ASan/UBSan failed");
    assert_eq!(String::from_utf8_lossy(&field_san.stdout), field_expected);
}

#[test]
fn m5c_ne_safe_div_after_if_eq_zero_return() {
    let dir = temp_dir("ne_safe_div");
    let src_path = dir.join("safe_div.den");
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
    .expect("write safe_div.den");

    let (c_src, run_out, san_out) = build_emit_and_run_san(&src_path, &dir, "safe_div");
    assert!(
        !c_src.contains("denim_rt_check_div_zero"),
        "safe_div division-by-zero check must be certified and deleted:\n{c_src}"
    );
    assert_eq!(String::from_utf8_lossy(&run_out.stdout), "5 -5 0\n");
    assert_eq!(String::from_utf8_lossy(&san_out.stdout), "5 -5 0\n");

    let rep = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["report", "safe_div.den"])
        .output()
        .expect("denim report safe_div.den");
    assert!(rep.status.success());
    assert!(
        String::from_utf8_lossy(&rep.stdout).contains("2 checks, 2 proved, 0 run at runtime"),
        "unexpected report:\n{}",
        String::from_utf8_lossy(&rep.stdout)
    );
}

#[test]
fn tagged_return_rule_checked_before_wrap_proves_caller_and_traps_on_oob_under_san() {
    let dir = temp_dir("cnt03_prewrap_summary");
    let src_path = dir.join("tagged_ret.den");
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
    .expect("write tagged_ret.den");

    let check = crate::common::denim_cmd()
        .env("DENIM_STRICT_CERTIFY", "1")
        .args(["report", "--short", src_path.to_str().unwrap()])
        .output()
        .expect("denim report");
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

#[test]
fn m5c_15b_cond_jumps_and_split_assert_under_san_and_strict_certify() {
    let dir = temp_dir("m5c_15b_conds");
    let src_path = dir.join("cond_jumps.den");
    fs::write(&src_path, M5C_15B_COND_JUMPS_SRC).expect("write cond_jumps.den");

    let rep = crate::common::denim_cmd()
        .env("DENIM_STRICT_CERTIFY", "1")
        .args(["report", "--short", src_path.to_str().unwrap()])
        .output()
        .expect("denim report");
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

#[test]
fn m5c_17_proof_store_caches_and_rechecks_under_san() {
    let dir = temp_dir("m5c_17_proof_store_hit");
    let store_dir = dir.join("proof_store");
    let src_path = dir.join("cached.den");
    fs::write(&src_path, M5C_17_PROOF_STORE_SRC).expect("write cached.den");

    let denim = env!("CARGO_BIN_EXE_denim");
    let c1 = dir.join("out1.c");
    let c2 = dir.join("out2.c");

    // 1. Cold build populates the proof store under strict certify.
    let b1 = Command::new(denim)
        .env("DENIM_PROOF_STORE_DIR", &store_dir)
        .env("DENIM_STRICT_CERTIFY", "1")
        .args([
            "build",
            "--emit-c",
            c1.to_str().unwrap(),
            src_path.to_str().unwrap(),
            "-o",
            dir.join("bin1").to_str().unwrap(),
        ])
        .output()
        .expect("cold denim build");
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
    let b2 = Command::new(denim)
        .env("DENIM_PROOF_STORE_DIR", &store_dir)
        .env("DENIM_STRICT_CERTIFY", "1")
        .args([
            "build",
            "--emit-c",
            c2.to_str().unwrap(),
            src_path.to_str().unwrap(),
            "-o",
            dir.join("bin2").to_str().unwrap(),
        ])
        .output()
        .expect("warm denim build");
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
        .args(CLANG_SAN_FLAGS)
        .args([c2.to_str().unwrap(), "-o", san_bin.to_str().unwrap()])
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
}

#[test]
fn m5c_17_proof_store_tamper_recheck_and_size_cap() {
    let dir = temp_dir("m5c_17_proof_store_tamper");
    let store_dir = dir.join("proof_store");
    let src_path = dir.join("cached.den");
    fs::write(&src_path, M5C_17_PROOF_STORE_SRC).expect("write cached.den");

    let denim = env!("CARGO_BIN_EXE_denim");
    let chk_ok = Command::new(denim)
        .env("DENIM_PROOF_STORE_DIR", &store_dir)
        .args(["check", src_path.to_str().unwrap()])
        .output()
        .expect("cold denim check");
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
            denim_prove::store::codec::decode_cert_bundle(&bytes).expect("decode cached cert");
        for fc in &mut bundle {
            for blk in &mut fc.blocks {
                if let denim_certify::linear::LinearBlockCert::Live(facts) = blk
                    && let Some(first) = facts.first_mut()
                {
                    first.body.rhs -= 1000;
                }
            }
        }
        fs::write(
            &path,
            denim_prove::store::codec::encode_cert_bundle(&bundle),
        )
        .expect("write tampered cert");
    }

    let strict_tampered = Command::new(denim)
        .env("DENIM_PROOF_STORE_DIR", &store_dir)
        .env("DENIM_STRICT_CERTIFY", "1")
        .args(["check", src_path.to_str().unwrap()])
        .output()
        .expect("strict check on tampered store");
    assert!(
        !strict_tampered.status.success(),
        "DENIM_STRICT_CERTIFY must reject tampered cached certificate"
    );

    let normal_tampered = Command::new(denim)
        .env("DENIM_PROOF_STORE_DIR", &store_dir)
        .env_remove("DENIM_STRICT_CERTIFY")
        .args(["check", src_path.to_str().unwrap()])
        .output()
        .expect("normal check on tampered store");
    assert!(normal_tampered.status.success());
    let tampered_line = String::from_utf8_lossy(&normal_tampered.stdout).to_string();
    assert_ne!(
        ok_line, tampered_line,
        "tampered cached cert must restore checks to runtime:\nbefore: {ok_line}\nafter:  {tampered_line}"
    );

    // A run keeps its own proofs even over DENIM_PROOF_STORE_MAX_BYTES, and the next run of
    // another program removes them to get back within it.
    let capped_dir = dir.join("capped_store");
    let other_path = dir.join("other.den");
    fs::write(
        &other_path,
        "fn main() {\n    xs := [7]\n    print(\"{xs[0]}\")\n}\n",
    )
    .expect("write other program");
    let certs_after = |program: &std::path::Path, cap: u64| {
        let out = Command::new(denim)
            .env("DENIM_PROOF_STORE_DIR", &capped_dir)
            .env("DENIM_PROOF_STORE_MAX_BYTES", cap.to_string())
            .args(["check", program.to_str().unwrap()])
            .output()
            .expect("capped denim check");
        assert!(out.status.success());
        fs::read_dir(&capped_dir)
            .expect("read capped store")
            .flatten()
            .filter(|e| e.path().extension().and_then(|x| x.to_str()) == Some("cert"))
            .map(|e| (e.file_name(), e.metadata().expect("meta").len()))
            .collect::<std::collections::BTreeMap<_, _>>()
    };
    let cap: u64 = 1200;
    let first = certs_after(&src_path, cap);
    let first_bytes: u64 = first.values().sum();
    assert!(
        first_bytes > cap,
        "the run's own proofs must stay: {first_bytes} B, cap {cap} B"
    );
    let second = certs_after(&other_path, cap);
    let second_bytes: u64 = second.values().sum();
    assert!(
        second_bytes <= cap,
        "capped proof store size ({second_bytes} B) exceeded cap ({cap} B)"
    );
    assert!(second.keys().any(|name| !first.contains_key(name)));
}

#[test]
fn m5c_18_corrupt_cert_hook_returns_check_to_runtime_and_strict_fails() {
    let dir = temp_dir("m5c_18_corrupt_cert_hook");
    let src_path = dir.join("bounds.den");
    fs::write(
        &src_path,
        concat!(
            "fn first_or_zero(xs: []int) -> int {\n",
            "    if xs.len > 0 {\n",
            "        return xs[0]\n",
            "    }\n",
            "    return 0\n",
            "}\n",
            "fn main() {\n",
            "    xs := [42, 7]\n",
            "    print(\"{first_or_zero(xs)}\")\n",
            "}\n",
        ),
    )
    .expect("write bounds.den");

    // 1. Clean build with strict certification deletes the proved bounds check.
    let (clean_c, clean_run, clean_san) = build_emit_and_run_san(&src_path, &dir, "clean");
    assert!(clean_run.status.success());
    assert!(clean_san.status.success());
    assert_eq!(String::from_utf8_lossy(&clean_san.stdout), "42\n");
    assert!(
        !clean_c.contains("denim_rt_trap"),
        "expected proved bounds check to be deleted in clean C:\n{clean_c}"
    );

    // 2. Corrupting one fact without strict mode keeps the user's build succeeding
    //    and restores the check at runtime.
    let corrupt_c_path = dir.join("corrupt.c");
    let corrupt_bin = dir.join("corrupt");
    let corrupt_build = denim_cmd()
        .env_remove("DENIM_STRICT_CERTIFY")
        .env("DENIM_TEST_CORRUPT_CERT", "1")
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--emit-c",
            corrupt_c_path.to_str().unwrap(),
            "-o",
            corrupt_bin.to_str().unwrap(),
        ])
        .output()
        .expect("corrupt denim build");
    assert!(
        corrupt_build.status.success(),
        "non-strict build must succeed when cert is corrupted:\n{}",
        String::from_utf8_lossy(&corrupt_build.stderr)
    );
    let corrupt_stdout = String::from_utf8_lossy(&corrupt_build.stdout);
    assert!(
        corrupt_stdout.contains("0 proved, 1 runs at runtime"),
        "expected check to return at runtime after cert corruption, got: {corrupt_stdout}"
    );
    let corrupt_c = fs::read_to_string(&corrupt_c_path).expect("read corrupt.c");
    assert!(
        corrupt_c.contains("denim_rt_trap"),
        "expected restored runtime check (`denim_rt_trap`) in corrupted C:\n{corrupt_c}"
    );
    let corrupt_san_bin = dir.join("corrupt_san");
    let cc = Command::new("clang")
        .args(CLANG_SAN_FLAGS)
        .args([
            corrupt_c_path.to_str().unwrap(),
            "-o",
            corrupt_san_bin.to_str().unwrap(),
        ])
        .output()
        .expect("clang corrupt san");
    assert!(
        cc.status.success(),
        "clang san failed on corrupted C:\n{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let san_run = Command::new(&corrupt_san_bin)
        .output()
        .expect("run corrupt san");
    assert!(san_run.status.success());
    assert_eq!(String::from_utf8_lossy(&san_run.stdout), "42\n");

    // 3. With strict certification (the `cargo test` default via `denim_cmd`),
    //    the corrupted certificate fails the build.
    let strict_fail = denim_cmd()
        .env("DENIM_TEST_CORRUPT_CERT", "1")
        .args(["check", src_path.to_str().unwrap()])
        .output()
        .expect("strict corrupt denim check");
    assert!(
        !strict_fail.status.success(),
        "strict certification must fail on a corrupted certificate"
    );
    let strict_err = String::from_utf8_lossy(&strict_fail.stderr);
    assert!(
        strict_err.contains("internal error: certificate verifier rejected"),
        "expected certificate rejection error, got:\n{strict_err}"
    );
}

#[test]
fn indexed_write_checks_value_before_store_and_proves_const() {
    let dir = temp_dir("indexed_write_check_first");

    // 1. `lengths[s] = 8` into `[N]CodeLen` is proved (0 runtime checks).
    let ok_path = dir.join("ok.den");
    fs::write(
        &ok_path,
        concat!(
            "type CodeLen = u8 in 0..=15\n",
            "fn main() {\n",
            "    mut lengths := [4]CodeLen{}\n",
            "    for s in 0..4 {\n",
            "        lengths[s] = 8\n",
            "    }\n",
            "    print(\"{lengths[0]} {lengths[3]}\")\n",
            "}\n",
        ),
    )
    .expect("write ok.den");

    let rep = denim_cmd()
        .args(["report", "--short", ok_path.to_str().unwrap()])
        .output()
        .expect("denim report ok.den");
    assert!(rep.status.success());
    let rep_out = String::from_utf8_lossy(&rep.stdout);
    assert!(
        rep_out.contains("0 run at runtime"),
        "expected `lengths[s] = 8` into `[4]CodeLen` to be proved:\n{rep_out}"
    );
    let (ok_c, ok_run, ok_san) = build_emit_and_run_san(&ok_path, &dir, "ok");
    assert!(ok_run.status.success());
    assert!(ok_san.status.success());
    assert_eq!(String::from_utf8_lossy(&ok_san.stdout), "8 8\n");
    assert!(
        !ok_c.contains("denim_rt_trap"),
        "expected proved indexed write to emit no runtime trap:\n{ok_c}"
    );

    // 2. A bad value traps BEFORE storing into the element, leaving the old element untouched.
    let trap_path = dir.join("trap.den");
    fs::write(
        &trap_path,
        concat!(
            "type CodeLen = u8 in 0..=15\n",
            "fn write_bad(mut xs: []CodeLen, v: u8) {\n",
            "    if xs.len > 0 {\n",
            "        xs[0] = v\n",
            "    }\n",
            "}\n",
            "fn main() {\n",
            "    mut xs := [2]CodeLen{}\n",
            "    xs[0] = 5\n",
            "    write_bad(mut xs, 20)\n",
            "    print(\"{xs[0]}\")\n",
            "}\n",
        ),
    )
    .expect("write trap.den");

    let (san_bin, _) = compile_with_sanitizers(&trap_path, &dir, "trap");
    let trap_c = fs::read_to_string(dir.join("trap.c")).expect("read trap.c");
    let fn_start = trap_c
        .rfind("static void denim_fn_write_bad(")
        .expect("find denim_fn_write_bad definition in C");
    let fn_body = &trap_c[fn_start..];
    let trap_pos = fn_body
        .find("denim_rt_trap")
        .or_else(|| fn_body.find("denim_rt_ts_"))
        .expect("expected rule trap in denim_fn_write_bad");
    let store_pos = fn_body
        .find("->data[")
        .or_else(|| fn_body.find(".data["))
        .expect("expected indexed store in denim_fn_write_bad");
    assert!(
        trap_pos < store_pos,
        "expected element-rule check before store so old element stays unchanged:\n{fn_body}"
    );

    let trap_run = Command::new(&san_bin).output().expect("run trap san");
    assert!(
        !trap_run.status.success(),
        "expected bad indexed write to trap"
    );
    let trap_err = String::from_utf8_lossy(&trap_run.stderr);
    assert!(
        trap_err.contains("rule failed") && trap_err.contains("20"),
        "expected rule failure naming 20, got:\n{trap_err}"
    );
}

#[test]
fn alias_precision_sub_guards_and_shl_range_proved_under_san() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root");
    let dir = temp_dir("alias_sub_guards_shl");

    for (stem, rel, expected) in [
        (
            "k2_alias",
            "tests/run/218_k2_self_fact_survives_elem_mut_call.den",
            "1 65 7\n",
        ),
        (
            "k3e_sub_shl",
            "tests/run/219_k3e_pos_inc_and_sub_guards.den",
            "3 4 9 7\n",
        ),
    ] {
        let src_path = root.join(rel);
        let rep = denim_cmd()
            .args(["report", "--short", src_path.to_str().unwrap()])
            .output()
            .expect("denim report --short");
        assert!(
            rep.status.success(),
            "denim report failed on {rel}:\n{}",
            String::from_utf8_lossy(&rep.stderr)
        );
        let rep_out = String::from_utf8_lossy(&rep.stdout);
        assert!(
            rep_out.contains("0 run at runtime"),
            "expected all checks proved on {rel}, got:\n{rep_out}"
        );
        let (c_text, run, san_run) = build_emit_and_run_san(&src_path, &dir, stem);
        assert!(run.status.success());
        assert!(san_run.status.success());
        assert_eq!(String::from_utf8_lossy(&san_run.stdout), expected);
        assert!(
            !c_text.contains("denim_rt_trap"),
            "expected zero runtime traps in emitted C for {rel}"
        );
    }
}

#[test]
fn k2_indirect_struct_field_checks_before_store_and_mut_slice_forward_under_san() {
    let dir = temp_dir("k2_indirect_field_and_mut_fwd");
    let ok_src = dir.join("ok.den");
    fs::write(
        &ok_src,
        r#"struct Item {
    size: int >= 0
    end: int >= -1
}

fn inner(mut xs: []Item, n: int in 1..=xs.len, end_pos: int >= 0) -> int {
    xs[n - 1].end = end_pos
    return xs[n - 1].end
}

fn outer(mut xs: []Item, n: int) -> int {
    if n < 1 || n > xs.len {
        return -1
    }
    sz := xs[n - 1].size
    if sz < 0 || sz >= xs.len {
        return -1
    }
    xs[n - 1].size = sz + 1
    return inner(mut xs, n, 7)
}

fn main() {
    mut xs := [Item{ size: 0, end: -1 }, Item{ size: 0, end: -1 }]
    r := outer(mut xs, 1)
    print("{r} {xs[0].size} {xs[0].end}")
}
"#,
    )
    .unwrap();

    let rep = denim_cmd()
        .args(["report", "--short", ok_src.to_str().unwrap()])
        .output()
        .expect("denim report --short");
    assert!(
        rep.status.success(),
        "denim report failed:\n{}",
        String::from_utf8_lossy(&rep.stderr)
    );
    let rep_out = String::from_utf8_lossy(&rep.stdout);
    assert!(
        rep_out.contains("0 run at runtime"),
        "expected all checks proved on ok.den, got:\n{rep_out}"
    );
    let (c_text, run, san_run) = build_emit_and_run_san(&ok_src, &dir, "ok");
    assert!(run.status.success());
    assert!(san_run.status.success());
    assert_eq!(String::from_utf8_lossy(&san_run.stdout), "7 1 7\n");
    assert!(
        !c_text.contains("denim_rt_trap"),
        "expected zero runtime traps in ok.c"
    );

    let trap_src = dir.join("trap.den");
    fs::write(
        &trap_src,
        r#"struct Item {
    size: int >= 0
}

fn write_bad_field(mut xs: []Item, bad: int) {
    if xs.len > 0 {
        xs[0].size = bad
    }
}

fn main() {
    mut xs := [Item{ size: 3 }]
    write_bad_field(mut xs, -2)
}
"#,
    )
    .unwrap();

    let (san_bin, _build_out) = compile_with_sanitizers(&trap_src, &dir, "trap");
    let trap_c = fs::read_to_string(dir.join("trap.c")).unwrap();
    let fn_start = trap_c
        .rfind("static void denim_fn_write_bad_field(")
        .expect("write_bad_field in trap.c");
    let fn_body = &trap_c[fn_start..];
    let trap_pos = fn_body
        .find("denim_rt_trap")
        .or_else(|| fn_body.find("denim_rt_ts_"))
        .expect("rule trap in write_bad_field");
    let store_pos = fn_body
        .find("->data[")
        .or_else(|| fn_body.find(".data["))
        .expect("element field store in write_bad_field");
    assert!(
        trap_pos < store_pos,
        "field rule check must run before storing into xs[0].size:\n{fn_body}"
    );
    let out = Command::new(&san_bin).output().expect("run trap binary");
    assert!(
        !out.status.success(),
        "expected trap on negative size write"
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("rule failed: size >= 0"),
        "expected rule failed message, got:\n{stderr}"
    );
}

#[test]
fn const_args_narrow_private_fn_two_args_proved_under_san() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root");
    let src_path = root.join("tests/run/220_const_args_narrow_private_fn.den");
    let dir = temp_dir("const_args_narrow_two_args");

    let rep = denim_cmd()
        .args(["report", "--short", src_path.to_str().unwrap()])
        .output()
        .expect("denim report --short");
    assert!(
        rep.status.success(),
        "denim report failed:\n{}",
        String::from_utf8_lossy(&rep.stderr)
    );
    let rep_out = String::from_utf8_lossy(&rep.stdout);
    assert!(
        rep_out.contains("0 run at runtime"),
        "expected all checks proved on 220_const_args_narrow_private_fn.den, got:\n{rep_out}"
    );

    let (c_text, run, san_run) = build_emit_and_run_san(&src_path, &dir, "const_args");
    assert!(run.status.success());
    assert!(san_run.status.success());
    assert_eq!(String::from_utf8_lossy(&san_run.stdout), "9 7 13 0\n");
    assert!(
        !c_text.contains("denim_rt_trap"),
        "expected zero runtime traps in emitted C"
    );
}

#[test]
fn k3_prover_port_gaps_and_puff_baseline_under_san() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root");
    let dir = temp_dir("k3_port_gaps");

    for (stem, rel, expected, allow_trap) in [
        (
            "k3b_conv",
            "tests/run/221_k3b_convert_keeps_range.den",
            "12 12 7\n",
            false,
        ),
        (
            "k3c_const",
            "tests/run/222_k3c_const_table_elem_rules.den",
            "5 13 18\n",
            false,
        ),
        (
            "k3d_forall",
            "tests/run/223_k3d_forall_pure_fn_rules.den",
            "42 1\n",
            true,
        ),
    ] {
        let src_path = root.join(rel);
        let rep = denim_cmd()
            .args(["report", "--short", src_path.to_str().unwrap()])
            .output()
            .expect("denim report --short");
        assert!(
            rep.status.success(),
            "denim report failed on {rel}:\n{}",
            String::from_utf8_lossy(&rep.stderr)
        );
        let rep_out = String::from_utf8_lossy(&rep.stdout);
        if !allow_trap {
            assert!(
                rep_out.contains("0 run at runtime"),
                "expected all checks proved on {rel}, got:\n{rep_out}"
            );
        } else {
            // In 223, decode_slot and parent_of must have zero runtime checks (only construction
            // / call-site runtime checks of `fits` and `parents_before` in `main` may remain).
            assert!(
                !rep_out.contains("fn decode_slot") && !rep_out.contains("fn parent_of"),
                "expected decode_slot and parent_of fully proved in {rel}, got:\n{rep_out}"
            );
        }
        let (c_text, run, san_run) = build_emit_and_run_san(&src_path, &dir, stem);
        assert!(run.status.success());
        assert!(san_run.status.success());
        assert_eq!(String::from_utf8_lossy(&san_run.stdout), expected);
        if !allow_trap {
            assert!(
                !c_text.contains("denim_rt_trap"),
                "expected zero runtime traps in emitted C for {rel}"
            );
        }
    }

    // K3(f): every check listed in the honest port baseline as hidden by a mask reports proved
    // in `puff.den` under `DENIM_STRICT_CERTIFY=1` with no mask written.
    let puff_path = root.join("tests/ports/puff/puff.den");
    let puff_rep = denim_cmd()
        .args(["report", "--short", puff_path.to_str().unwrap()])
        .output()
        .expect("denim report --short puff.den");
    assert!(
        puff_rep.status.success(),
        "denim report failed on puff.den:\n{}",
        String::from_utf8_lossy(&puff_rep.stderr)
    );
    let puff_out = String::from_utf8_lossy(&puff_rep.stdout);
    for masked_check in [
        "84:9", "84:19", "338:30", "345:31", "379:20", "383:19", "383:27",
    ] {
        assert!(
            !puff_out.contains(&format!(" {masked_check} ")),
            "expected honest-port-baseline check `{masked_check}` to be proved in puff.den, got:\n{puff_out}"
        );
    }
}

#[test]
fn loop_invariants_multi_block_if_try_and_conjunct_dropping_under_san() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root");
    let dir = temp_dir("loop_inv_multiblock");

    // 1. Multi-block loop body with `if` and `?`: every check proved & certified, zero traps in C.
    let mb_path = root.join("tests/run/224_loop_invariant_multi_block_if_and_try.den");
    let mb_rep = denim_cmd()
        .args(["report", "--short", mb_path.to_str().unwrap()])
        .output()
        .expect("denim report --short 224");
    assert!(
        mb_rep.status.success(),
        "denim report failed on 224:\n{}",
        String::from_utf8_lossy(&mb_rep.stderr)
    );
    let mb_out = String::from_utf8_lossy(&mb_rep.stdout);
    assert!(
        mb_out.contains("0 run at runtime"),
        "expected all checks proved in 224 (multi-block if + ?), got:\n{mb_out}"
    );
    let (mb_c, run1, san1) = build_emit_and_run_san(&mb_path, &dir, "mb");
    assert!(run1.status.success());
    assert!(san1.status.success());
    assert_eq!(String::from_utf8_lossy(&san1.stdout), "1\n");
    assert!(
        !mb_c.contains("denim_rt_trap"),
        "expected zero runtime traps in 224 emitted C"
    );

    // 2. One non-inductive conjunct (`extra < 100`) alongside inductive conjuncts
    // (`toksuper < toknext`, `toksuper >= -1`): only `extra < 100` remains at runtime.
    let drop_path = root.join("tests/run/225_loop_invariant_keeps_inductive_conjuncts.den");
    let drop_rep = denim_cmd()
        .args(["report", "--short", drop_path.to_str().unwrap()])
        .output()
        .expect("denim report --short 225");
    assert!(
        drop_rep.status.success(),
        "denim report failed on 225:\n{}",
        String::from_utf8_lossy(&drop_rep.stderr)
    );
    let drop_out = String::from_utf8_lossy(&drop_rep.stdout);
    assert!(
        !drop_out.contains("toksuper < toknext")
            && !drop_out.contains("toksuper >= -1")
            && !drop_out.contains("code >= first"),
        "expected inductive conjuncts kept and proved in 225, got:\n{drop_out}"
    );
    assert!(
        drop_out.contains("extra < 100"),
        "expected non-inductive conjunct `extra < 100` to stay at runtime in 225, got:\n{drop_out}"
    );
    let (_drop_c, run2, san2) = build_emit_and_run_san(&drop_path, &dir, "drop");
    assert!(run2.status.success());
    assert!(san2.status.success());
    assert_eq!(String::from_utf8_lossy(&san2.stdout), "2 1\n");

    // 3. `jsmn.den` keeps all checks proved under strict certify.
    let jsmn_path = root.join("tests/ports/jsmn/jsmn.den");
    let jsmn_rep = denim_cmd()
        .args(["report", "--short", jsmn_path.to_str().unwrap()])
        .output()
        .expect("denim report --short jsmn.den");
    assert!(
        jsmn_rep.status.success(),
        "denim report failed on jsmn.den:\n{}",
        String::from_utf8_lossy(&jsmn_rep.stderr)
    );
    let jsmn_out = String::from_utf8_lossy(&jsmn_rep.stdout);
    assert!(
        jsmn_out.contains("197 checks, 197 proved, 0 run at runtime"),
        "expected 197/197 proved in jsmn.den, got:\n{jsmn_out}"
    );
}

const ASSUMPTION_REFUSAL_CASES: [(&str, &str, &str); 4] = [
    (
        "lent_with_mut",
        r#"
struct Node { parent: int >= -1 }
fn ok(nodes: []Node) -> bool {
    for i in 0..nodes.len { if nodes[i].parent >= i { return false } }
    return true
}
fn run(mut nodes: [..]Node, k: int in 0..nodes.len, v: int >= -1) -> int {
    assert(ok(nodes))
    with mut x := nodes[k] {
        x.parent = v
        p := x.parent
        assert(p < k)
        return p
    }
}
fn main() {
    mut nodes := [..]Node{}
    nodes.push(Node{ parent: -1 })
    nodes.push(Node{ parent: 0 })
    res := run(mut nodes, 1, 1)
    print("{res}")
}
"#,
        "assertion failed",
    ),
    (
        "lent_for_mut",
        r#"
struct Node { parent: int >= -1 }
fn ok(nodes: []Node) -> bool {
    for i in 0..nodes.len { if nodes[i].parent >= i { return false } }
    return true
}
fn run(mut nodes: [..]Node, v: int >= -1) -> int {
    assert(ok(nodes))
    mut idx := 0
    for mut x in nodes {
        x.parent = v
        p := x.parent
        assert(p < idx)
        idx += 1
    }
    return idx
}
fn main() {
    mut nodes := [..]Node{}
    nodes.push(Node{ parent: -1 })
    nodes.push(Node{ parent: 0 })
    res := run(mut nodes, 0)
    print("{res}")
}
"#,
        "assertion failed",
    ),
    (
        "lent_mut_slice",
        r#"
struct Node { parent: int >= -1 }
fn ok(nodes: []Node) -> bool {
    for i in 0..nodes.len { if nodes[i].parent >= i { return false } }
    return true
}
fn run(mut nodes: [..]Node, v: int >= -1) -> int {
    assert(ok(nodes))
    if nodes.len >= 2 {
        mut sub := nodes[0..2]
        sub[1].parent = v
        p := sub[1].parent
        assert(p < 1)
        return p
    }
    return 0
}
fn main() {
    mut nodes := [..]Node{}
    nodes.push(Node{ parent: -1 })
    nodes.push(Node{ parent: 0 })
    res := run(mut nodes, 5)
    print("{res}")
}
"#,
        "assertion failed",
    ),
    (
        "dirty_forall_and_elem",
        r#"
use std.os

struct Table {
    vals: [2]int
    n: int >= 0
    assert(fits(vals, n))
}
fn fits(vals: []int, n: int >= 0) -> bool {
    for i in 0..vals.len { if vals[i] >= n { return false } }
    return true
}
fn main() {
    mut t := Table{ vals: [0, 1], n: 3 }
    t.n = os.args().len - 1
    v := t.vals[1]
    assert(v < t.n)
    print("{v}")
}
"#,
        "assertion failed",
    ),
];

#[test]
fn assumption_sources_mut_dirty_lent_refusals_and_port_counts_under_san() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root");
    let dir = temp_dir("assumption_sources_refusals");

    for (name, src, trap_msg) in ASSUMPTION_REFUSAL_CASES {
        let src_path = dir.join(format!("{name}.den"));
        fs::write(&src_path, src).expect("write test case");
        let rep = denim_cmd()
            .args(["report", "--short", src_path.to_str().unwrap()])
            .output()
            .expect("denim report --short");
        assert!(
            rep.status.success(),
            "denim report failed on {name}:\n{}",
            String::from_utf8_lossy(&rep.stderr)
        );
        let (_c, run, san) = build_emit_and_run_san(&src_path, &dir, name);
        assert!(
            !run.status.success() && !san.status.success(),
            "expected {name} to trap under both plain and ASan/UBSan builds"
        );
        let san_err = String::from_utf8_lossy(&san.stderr);
        assert!(
            san_err.contains(trap_msg),
            "expected `{trap_msg}` in {name} stderr, got:\n{san_err}"
        );
    }

    // With DENIM_STRICT_CERTIFY=1 (set by denim_cmd), jsmn 194/196 (2 UTF-8 boundary checks in Token.text) and puff 187/194 must not drop.
    let jsmn_rep = denim_cmd()
        .args([
            "report",
            "--short",
            root.join("tests/ports/jsmn/jsmn.den").to_str().unwrap(),
        ])
        .output()
        .expect("denim report jsmn");
    assert!(jsmn_rep.status.success());
    let jsmn_out = String::from_utf8_lossy(&jsmn_rep.stdout);
    assert!(
        jsmn_out.contains("197 checks, 197 proved, 0 run at runtime"),
        "jsmn proof count changed:\n{jsmn_out}"
    );

    let puff_rep = denim_cmd()
        .args([
            "report",
            "--short",
            root.join("tests/ports/puff/puff.den").to_str().unwrap(),
        ])
        .output()
        .expect("denim report puff");
    assert!(puff_rep.status.success());
    let puff_out = String::from_utf8_lossy(&puff_rep.stdout);
    assert!(
        puff_out.contains("207 checks, 201 proved, 6 run at runtime"),
        "puff proof count changed:\n{puff_out}"
    );
}

#[test]
fn m5d_19_seven_inferences_and_puff_alias_fix_under_san() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root");
    let dir = temp_dir("m5d_19_seven_inferences");

    let cases: [(&str, &[&str], &str); 7] = [
        ("237_inf_measure.den", &["0 run at runtime"], "16 5 4\n"),
        (
            "238_inf_counter.den",
            &["!fn copy_backref", "!fn fill_lengths"],
            "7 11 9\n",
        ),
        (
            "239_inf_constants.den",
            &["0 run at runtime"],
            "18 1 5 13\n",
        ),
        ("240_inf_unroll.den", &["0 run at runtime"], "2 7\n"),
        ("241_inf_for_every.den", &["!fn decode_sym"], "99\n"),
        (
            "242_inf_bit_vector.den",
            &["0 run at runtime"],
            "5 7 513 10\n",
        ),
        ("243_inf_grows_by.den", &["0 run at runtime"], "43516171\n"),
    ];

    for (file, checks, expected_stdout) in cases {
        let path = root.join("tests/run").join(file);
        let rep = denim_cmd()
            .args(["report", "--short", path.to_str().unwrap()])
            .output()
            .expect("denim report --short");
        assert!(
            rep.status.success(),
            "denim report failed on {file}:\n{}",
            String::from_utf8_lossy(&rep.stderr)
        );
        let out = String::from_utf8_lossy(&rep.stdout);
        for pat in checks {
            if let Some(forbidden) = pat.strip_prefix('!') {
                assert!(
                    !out.contains(forbidden),
                    "expected `{forbidden}` to have 0 runtime checks in {file}, got:\n{out}"
                );
            } else {
                assert!(
                    out.contains(pat),
                    "expected `{pat}` in {file} report, got:\n{out}"
                );
            }
        }
        let stem = file.trim_end_matches(".den");
        let (_c, run, san) = build_emit_and_run_san(&path, &dir, stem);
        assert!(
            run.status.success() && san.status.success(),
            "{file} failed under run/san:\n{}\n{}",
            String::from_utf8_lossy(&run.stderr),
            String::from_utf8_lossy(&san.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&run.stdout), expected_stdout);
        assert_eq!(String::from_utf8_lossy(&san.stdout), expected_stdout);
    }

    // Verify puff.den lines 458, 460, 463 are now proved (`190/194`) and jsmn stays `194/194`.
    let puff_rep = denim_cmd()
        .args([
            "report",
            "--short",
            root.join("tests/ports/puff/puff.den").to_str().unwrap(),
        ])
        .output()
        .expect("denim report puff");
    assert!(puff_rep.status.success());
    let puff_out = String::from_utf8_lossy(&puff_rep.stdout);
    assert!(
        puff_out.contains("207 checks, 201 proved, 6 run at runtime"),
        "expected puff.den 201/207, got:\n{puff_out}"
    );
    assert!(
        !puff_out.contains("fn puff"),
        "puff.den lines 458/460/463 should be proved:\n{puff_out}"
    );
}

const M5E_26_SAFETY_NET_SRC: &str = "\
const WEIGHTS: [3]u8 = [1, 2, 3]

struct Node {
    parent: int >= -1
}

fn parents_before(nodes: []Node) -> bool {
    for i in 0..nodes.len {
        if nodes[i].parent >= i {
            return false
        }
    }
    return true
}

fn pick(nodes: []Node, i: int in 0..nodes.len, j: int in 0..3) -> int {
    assert(parents_before(nodes))
    p := nodes[i].parent
    assert(p < i)
    w := int(WEIGHTS[j])
    assert(w <= 3)
    return p + w
}

fn main() {
    nodes := [Node{ parent: -1 }, Node{ parent: 0 }, Node{ parent: 1 }]
    print(\"{pick(nodes, 2, 1)}\")
}

test \"pick ok\" {
    nodes := [Node{ parent: -1 }, Node{ parent: 0 }, Node{ parent: 1 }]
    assert(pick(nodes, 2, 2) == 4)
}
";

#[test]
fn m5e_26_safety_net_keeps_proved_checks_and_entry_assumes_under_san() {
    let dir = temp_dir("m5e_26_safety_net");
    let pk_path = dir.join("net.den");
    fs::write(&pk_path, M5E_26_SAFETY_NET_SRC).expect("write net.den");

    // 1. Normal build deletes proved checks and erases EntryAssume asserts.
    let (normal_c, normal_run, normal_san) = build_emit_and_run_san(&pk_path, &dir, "normal");
    assert!(normal_run.status.success() && normal_san.status.success());
    assert_eq!(String::from_utf8_lossy(&normal_san.stdout), "3\n");
    assert!(
        !normal_c.contains("assumption failed"),
        "normal build should erase EntryAssume checks"
    );
    assert!(
        !normal_c.contains("denim_rt_check_bounds"),
        "normal build should delete proved bounds checks"
    );

    // 2. Safety-net build keeps proved checks AND EntryAssume checks (`elems.rs` + `forall.rs`).
    let net_c_path = dir.join("net_safety.c");
    let net_bin = dir.join("net_safety");
    let build = denim_cmd()
        .env("DENIM_SAFETY_NET", "1")
        .args([
            "build",
            pk_path.to_str().unwrap(),
            "--emit-c",
            net_c_path.to_str().unwrap(),
            "-o",
            net_bin.to_str().unwrap(),
        ])
        .output()
        .expect("denim build safety net");
    assert!(
        build.status.success(),
        "safety-net build failed:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let net_c = fs::read_to_string(&net_c_path).expect("read net_safety.c");
    assert!(
        net_c.contains("assumption failed"),
        "safety-net build must emit EntryAssume runtime asserts"
    );
    assert!(
        net_c.contains("denim_rt_check_bounds"),
        "safety-net build must keep proved bounds checks as runtime checks"
    );

    let net_san_bin = dir.join("net_safety_san");
    let cc = Command::new("clang")
        .args(CLANG_SAN_FLAGS)
        .args([
            net_c_path.to_str().unwrap(),
            "-o",
            net_san_bin.to_str().unwrap(),
        ])
        .output()
        .expect("clang safety-net C");
    assert!(
        cc.status.success(),
        "clang failed on safety-net C:\n{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let net_san_run = Command::new(&net_san_bin)
        .output()
        .expect("run safety-net san binary");
    assert!(
        net_san_run.status.success(),
        "safety-net binary failed:\n{}",
        String::from_utf8_lossy(&net_san_run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&net_san_run.stdout), "3\n");

    let test_out = denim_cmd()
        .env("DENIM_SAFETY_NET", "1")
        .args(["test", pk_path.to_str().unwrap()])
        .output()
        .expect("denim test safety net");
    assert!(
        test_out.status.success(),
        "denim test under safety net failed:\n{}\n{}",
        String::from_utf8_lossy(&test_out.stdout),
        String::from_utf8_lossy(&test_out.stderr)
    );
}

#[test]
fn m5e_26_safety_net_traps_on_violated_entry_assume_under_san() {
    let dir = temp_dir("m5e_26_safety_net_trap");
    let bad_src = "fn main() {\n    print(\"ok\")\n}\n";
    let checked = denim_sema::check(bad_src);
    assert!(checked.errors.is_empty());
    let mut mir = denim_mir::lower("bad_assume.den", bad_src, &checked.module);
    let main_fn = &mut mir.functions[mir.entry_fn.unwrap().0];
    main_fn.blocks[0].stmts.insert(
        0,
        denim_mir::MirStmt::Check {
            kind: denim_mir::CheckKind::Assert,
            span: denim_sema::Span::new(0, 0),
            line: 2,
            fact: Box::new(denim_mir::CheckFact::Assert {
                cond: denim_mir::Operand::ConstBool(false),
                is_test: false,
                message: Vec::new(),
                walks_list: false,
                origin: denim_mir::AssertOrigin::EntryAssume,
            }),
            proved: true,
            certified: true,
            check_id: 0,
            template_check_idx: None,
        },
    );
    let mut mir_normal = mir.clone();
    denim_lower::insert_drops(&mut mir_normal);
    denim_lower::lower_module(
        &mut mir_normal,
        denim_lower::LowerOptions {
            is_test_build: false,
            ..denim_lower::LowerOptions::default()
        },
    );
    let mut mir_net = mir;
    denim_lower::insert_drops(&mut mir_net);
    denim_lower::lower_module_safety_net(
        &mut mir_net,
        denim_lower::LowerOptions {
            is_test_build: false,
            ..denim_lower::LowerOptions::default()
        },
    );
    let normal_bad_c = dir.join("bad_normal.c");
    let net_bad_c = dir.join("bad_net.c");
    fs::write(&normal_bad_c, denim_cgen::emit_c(&mir_normal)).unwrap();
    fs::write(&net_bad_c, denim_cgen::emit_c(&mir_net)).unwrap();
    let normal_bad_bin = dir.join("bad_normal");
    let net_bad_bin = dir.join("bad_net");
    for (c_p, b_p) in [(&normal_bad_c, &normal_bad_bin), (&net_bad_c, &net_bad_bin)] {
        let cc = Command::new("clang")
            .args(CLANG_SAN_FLAGS)
            .args([c_p.to_str().unwrap(), "-o", b_p.to_str().unwrap()])
            .output()
            .expect("clang bad_assume");
        assert!(
            cc.status.success(),
            "clang failed:\n{}",
            String::from_utf8_lossy(&cc.stderr)
        );
    }
    let out_norm = Command::new(&normal_bad_bin).output().unwrap();
    assert!(out_norm.status.success(), "normal build erases EntryAssume");
    let out_net = Command::new(&net_bad_bin).output().unwrap();
    assert!(
        !out_net.status.success(),
        "safety net must trap when an EntryAssume fails"
    );
    let net_err = String::from_utf8_lossy(&out_net.stderr);
    assert!(
        net_err.contains("assumption failed"),
        "expected `assumption failed` in stderr, got:\n{net_err}"
    );
}

const SORTED_LEND_HDR: &str = "\
fn is_sorted(xs: []int) -> bool {
    for i in 1..xs.len {
        if xs[i - 1] > xs[i] {
            return false
        }
    }
    return true
}
pub struct Sorted {
    items: [..]int
    assert(is_sorted(items))
}
fn scramble(mut xs: []int) {
    if xs.len > 1 {
        xs[0] = 99
    }
}
";

fn assert_mut_lend_trap(dir: &Path, name: &str, src: &str, expected: &str) {
    let pk = dir.join(format!("{name}.den"));
    fs::write(&pk, src).expect("write trap case");
    let (bin, _) = compile_with_sanitizers(&pk, dir, name);
    let out = Command::new(&bin).output().expect("run trap case");
    assert!(
        !out.status.success(),
        "{name} should have trapped, stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(
        err.contains(expected),
        "{name}: expected `{expected}` in stderr, got:\n{err}"
    );
}

#[test]
fn struct_rule_checked_when_mut_lend_of_rule_field_ends() {
    let dir = temp_dir("mut_lend_rule_field");
    let hdr = SORTED_LEND_HDR;
    let cases = [
        (
            "reslice",
            format!(
                "{hdr}fn main() {{\n    mut s := Sorted{{ items: [..]int{{1, 2, 3}} }}\n    mut sub := s.items[0..s.items.len]\n    mut sub2 := sub[0..2]\n    scramble(mut sub2)\n    print(\"{{s.items[0]}}\")\n}}\n"
            ),
            "trap: rule failed: is_sorted(items)",
        ),
        (
            "temp_view_coercion_arg",
            format!(
                "{hdr}fn main() {{\n    mut s := Sorted{{ items: [..]int{{1, 2, 3}} }}\n    scramble(mut s.items)\n    print(\"{{s.items[0]}}\")\n}}\n"
            ),
            "trap: rule failed: is_sorted(items)",
        ),
        (
            "with_mut_field",
            format!(
                "{hdr}fn main() {{\n    mut s := Sorted{{ items: [..]int{{1, 2, 3}} }}\n    with mut xs := s.items {{ scramble(mut xs) }}\n    print(\"{{s.items[0]}}\")\n}}\n"
            ),
            "trap: rule failed: is_sorted(items)",
        ),
        (
            "for_mut_field",
            format!(
                "{hdr}fn main() {{\n    mut s := Sorted{{ items: [..]int{{1, 2, 3}} }}\n    for mut x in s.items {{ x = 99 - x }}\n    print(\"{{s.items[0]}}\")\n}}\n"
            ),
            "trap: rule failed: is_sorted(items)",
        ),
        (
            "nested_struct",
            format!(
                "{hdr}struct Outer {{ inner: Sorted }}\nfn main() {{\n    mut o := Outer{{ inner: Sorted{{ items: [..]int{{1, 2, 3}} }} }}\n    mut sub := o.inner.items[0..o.inner.items.len]\n    scramble(mut sub)\n    print(\"{{o.inner.items[0]}}\")\n}}\n"
            ),
            "trap: rule failed: is_sorted(items)",
        ),
        (
            "indexed_container_mutated_index",
            format!(
                "{hdr}fn main() {{\n    mut arr := [..]Sorted{{Sorted{{ items: [..]int{{1, 2, 3}} }}, Sorted{{ items: [..]int{{4, 5, 6}} }}}}\n    mut i := 0\n    mut sub := arr[i].items[0..3]\n    i = 1\n    scramble(mut sub)\n    print(\"{{arr[0].items[0]}}\")\n}}\n"
            ),
            "trap: rule failed: is_sorted(items)",
        ),
        (
            "mut_param_struct",
            format!(
                "{hdr}fn bad(mut s: Sorted) {{\n    mut sub := s.items[0..s.items.len]\n    scramble(mut sub)\n    print(\"{{s.items[0]}}\")\n}}\nfn main() {{\n    mut s := Sorted{{ items: [..]int{{1, 2, 3}} }}\n    bad(mut s)\n}}\n"
            ),
            "trap: rule failed: is_sorted(items)",
        ),
        (
            "elem_rule_field",
            "type CodeLen = int in 0..=15\nstruct Codes { xs: [..]CodeLen }\nfn break_first(mut x: int) { x = 99 }\nfn main() {\n    mut c := Codes{ xs: [..]CodeLen{1, 2, 3} }\n    mut sub := c.xs[0..c.xs.len]\n    if sub.len > 0 { break_first(mut sub[0]) }\n    print(\"{c.xs[0]}\")\n}\n".to_string(),
            "trap: rule failed:",
        ),
    ];
    for (name, src, expected) in cases {
        assert_mut_lend_trap(&dir, name, &src, expected);
    }
}

#[test]
fn struct_rule_mut_lend_branches_and_non_rule_fields() {
    let dir = temp_dir("mut_lend_branches");
    let hdr = SORTED_LEND_HDR;

    let branch_pk = dir.join("branch_end.den");
    fs::write(
        &branch_pk,
        format!(
            "use std.os\n{hdr}fn fix_first(mut xs: []int) {{ if xs.len > 0 {{ xs[0] = 0 }} }}\nfn main() {{\n    mut s := Sorted{{ items: [..]int{{1, 2, 3}} }}\n    mut sub := s.items[0..s.items.len]\n    scramble(mut sub)\n    if os.args().len > 1 {{\n        fix_first(mut sub)\n        print(\"fixed={{s.items[0]}}\")\n    }} else {{\n        print(\"broken={{s.items[0]}}\")\n    }}\n}}\n"
        ),
    )
    .expect("write branch_end");
    let (branch_bin, _) = compile_with_sanitizers(&branch_pk, &dir, "branch_end");
    let ok_branch = Command::new(&branch_bin).arg("fix").output().unwrap();
    assert!(ok_branch.status.success());
    assert_eq!(String::from_utf8_lossy(&ok_branch.stdout), "fixed=0\n");
    let bad_branch = Command::new(&branch_bin).output().unwrap();
    assert!(!bad_branch.status.success());
    assert!(
        String::from_utf8_lossy(&bad_branch.stderr).contains("trap: rule failed: is_sorted(items)")
    );
    assert!(!String::from_utf8_lossy(&bad_branch.stdout).contains("broken="));

    let cond_idx_pk = dir.join("cond_idx.den");
    fs::write(
        &cond_idx_pk,
        format!(
            "use std.os\n{hdr}fn main() {{\n    mut arr := [..]Sorted{{}}\n    mut other := [..]int{{1, 2, 3}}\n    mut sub := other[0..3]\n    if os.args().len > 1 {{\n        arr.push(Sorted{{ items: [..]int{{1, 2, 3}} }})\n        sub = arr[0].items[0..3]\n    }}\n    scramble(mut sub)\n    print(\"ok={{other[0]}}\")\n}}\n"
        ),
    )
    .expect("write cond_idx");
    let (cond_idx_bin, _) = compile_with_sanitizers(&cond_idx_pk, &dir, "cond_idx");
    let cond_ok = Command::new(&cond_idx_bin).output().unwrap();
    assert!(cond_ok.status.success());
    assert_eq!(String::from_utf8_lossy(&cond_ok.stdout), "ok=99\n");
    let cond_trap = Command::new(&cond_idx_bin).arg("take").output().unwrap();
    assert!(!cond_trap.status.success());
    assert!(
        String::from_utf8_lossy(&cond_trap.stderr).contains("trap: rule failed: is_sorted(items)")
    );

    let non_rule_pk = dir.join("non_rule_field.den");
    fs::write(
        &non_rule_pk,
        format!(
            "{hdr}struct Mix {{\n    items: [..]int\n    tag: [..]int\n    assert(is_sorted(items))\n}}\nfn main() {{\n    mut m := Mix{{ items: [..]int{{1, 2, 3}}, tag: [..]int{{1, 2, 3}} }}\n    m.items[0] = 50\n    mut t := m.tag[0..m.tag.len]\n    scramble(mut t)\n    m.items[0] = 1\n    print(\"{{m.items[0]}},{{m.tag[0]}}\")\n}}\n"
        ),
    )
    .expect("write non_rule_field");
    let (non_rule_bin, _) = compile_with_sanitizers(&non_rule_pk, &dir, "non_rule_field");
    let non_rule_out = Command::new(&non_rule_bin).output().unwrap();
    assert!(non_rule_out.status.success());
    assert_eq!(String::from_utf8_lossy(&non_rule_out.stdout), "1,99\n");
}

const BIND_ELSE_RULES_SRC: &str = "\
type Digit = u8 in 0..=9

struct Range {
    lo: u8
    hi: u8 >= lo
}

struct Wide {
    lo: u16
    hi: u16 >= lo
}

struct Bag {
    items: [..]u8
    assert(items.len < 3)
}

fn make(n: u8) -> [..]u8 {
    mut xs := [..]u8{}
    mut i := u8(0)
    for i < n {
        xs.push(i)
        i = i + u8(1)
    }
    return xs
}

fn direct_value(raw: u8) -> u8 {
    d := Digit(raw) else Digit(0)
    return u8(d)
}

fn direct_block(raw: u16) -> u8 {
    d := u8(raw) else {
        print(\"narrow failed\")
        return 255
    }
    return d
}

fn invariant(lo: u8, hi: u8) -> u8 {
    r := Range { lo: lo, hi: hi } else {
        print(\"range bad\")
        return 9
    }
    return r.hi
}

fn field_value(lo: u8, hi: u8) -> u8 {
    r := Range { lo: lo, hi: hi } else Range { lo: 0, hi: 0 }
    return r.hi
}

fn owned(n: u8) -> int {
    b := Bag { items: make(n) } else {
        print(\"bag bad\")
        return 99
    }
    return b.items.len
}

fn proved_field(x: u8) -> u16 {
    r := Wide { lo: u16(x), hi: u16(x) } else {
        return 0
    }
    return r.hi
}

fn mutable(raw: u16) -> u8 {
    mut x := u8(raw) else 7
    x = u8(3)
    return x
}

fn main() {
    a := int(direct_value(u8(12)))
    b := int(direct_value(u8(5)))
    db1 := int(direct_block(u16(300)))
    db2 := int(direct_block(u16(5)))
    c := int(invariant(u8(5), u8(1)))
    d := int(invariant(u8(1), u8(5)))
    e := int(field_value(u8(5), u8(1)))
    f := int(field_value(u8(1), u8(5)))
    g := owned(u8(1))
    h := owned(u8(9))
    i := int(proved_field(u8(4)))
    j := int(mutable(u16(1)))
    k := int(mutable(u16(300)))
    print(\"{a} {b} {db1} {db2}\")
    print(\"{c} {d} {e} {f}\")
    print(\"{g} {h} {i} {j} {k}\")
}
";

#[test]
fn bind_else_rule_fallbacks_run_under_sanitizers() {
    let dir = temp_dir("bind-else-rules");
    let pkg = dir.join("bind_else_rules");
    fs::create_dir_all(pkg.join("src")).expect("mkdir src");
    fs::write(
        pkg.join("package.toml"),
        "[package]\nname = \"bind_else_rules\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n",
    )
    .expect("write package.toml");
    fs::write(pkg.join("src/main.den"), BIND_ELSE_RULES_SRC).expect("write src/main.den");

    let checked = denim_cmd()
        .args(["check", pkg.to_str().unwrap()])
        .output()
        .expect("denim check");
    assert!(
        checked.status.success(),
        "binding `else` fallbacks must pass under unproved = \"error\":\n{}",
        String::from_utf8_lossy(&checked.stderr)
    );

    let (_, run, san_run) =
        build_emit_and_run_san(&pkg.join("src/main.den"), &dir, "bind_else_rules_bin");
    let want = "narrow failed\nrange bad\nbag bad\n0 5 255 5\n9 5 0 5\n1 99 4 3 3\n";
    assert!(
        run.status.success(),
        "plain run failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout), want);
    assert!(
        san_run.status.success(),
        "sanitized run failed:\n{}",
        String::from_utf8_lossy(&san_run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&san_run.stdout), want);
}

#[test]
fn bind_else_struct_literal_leaves_closure_bodies_to_hints() {
    let dir = temp_dir("bind-else-closure");
    let closure = dir.join("closure.den");
    fs::write(
        &closure,
        "\
struct Holder {
    f: fn(u16) -> u8
    assert(true)
}
fn make() -> int {
    h := Holder { f: x => u8(x) } else {
        return 0
    }
    _ := h
    return 1
}
fn main() {
    a := make()
    print(\"{a}\")
}
",
    )
    .expect("write closure.den");
    let checked = denim_cmd()
        .args(["check", closure.to_str().unwrap()])
        .output()
        .expect("denim check closure");
    assert!(
        checked.status.success(),
        "an unproved conversion in a closure body is not part of the `else`:\n{}",
        String::from_utf8_lossy(&checked.stderr)
    );
    assert!(
        !String::from_utf8_lossy(&checked.stderr)
            .contains("conversion inside an `else` struct literal"),
        "closure body conversion was wrongly flagged:\n{}",
        String::from_utf8_lossy(&checked.stderr)
    );

    let report = denim_cmd()
        .args(["report", closure.to_str().unwrap()])
        .output()
        .expect("denim report closure");
    assert!(
        String::from_utf8_lossy(&report.stdout).contains("could be outside u8"),
        "the closure body conversion should stay an unproved check:\n{}",
        String::from_utf8_lossy(&report.stdout)
    );
}

#[test]
fn bind_else_absent_keeps_struct_literal_conversion_as_hint() {
    let dir = temp_dir("bind-else-hint");
    let hint = dir.join("hint.den");
    fs::write(
        &hint,
        "\
struct Range {
    lo: u8
    hi: u8 >= lo
}
fn f(w: u16) -> u8 {
    print(\"\")
    r := Range { lo: u8(w), hi: 9 }
    return r.lo
}
fn main() {
    a := int(f(u16(1)))
    print(\"{a}\")
}
",
    )
    .expect("write hint.den");
    let checked = denim_cmd()
        .args(["check", hint.to_str().unwrap()])
        .output()
        .expect("denim check hint");
    assert!(
        checked.status.success(),
        "without `else` the unproved conversion stays a hint:\n{}",
        String::from_utf8_lossy(&checked.stderr)
    );
    let report = denim_cmd()
        .args(["report", hint.to_str().unwrap()])
        .output()
        .expect("denim report hint");
    let text = String::from_utf8_lossy(&report.stdout);
    assert!(
        text.contains("could be outside u8"),
        "missing hint:\n{text}"
    );
    assert!(
        !text.contains("conversion inside an `else` struct literal"),
        "non-`else` literal was flagged:\n{text}"
    );
}

#[test]
fn elem_rule_soundness_traps_on_clobber_and_lend_end() {
    let dir = temp_dir("elem_rule_soundness");
    let cases = [
        (
            "const_mut_copy",
            "use std.os\n\
             const U: [4]u8 = [1, 2, 3, 4]\n\
             fn big() -> u8 { if os.args().len > 0 { return u8(200) } else { return u8(0) } }\n\
             fn take(need: int in 0..=16) -> int { return need }\n\
             fn main() {\n\
                 mut v := U\n\
                 mut a := [u8(1), u8(2), u8(3), u8(4)]\n\
                 a[0] = big()\n\
                 v = a\n\
                 print(\"{take(int(v[0]))}\")\n\
             }\n",
        ),
        (
            "for_mut_elem",
            "use std.os\n\
             type ExtraBits = u8 in 0..=16\n\
             fn big() -> u8 { if os.args().len > 0 { return u8(200) } else { return u8(0) } }\n\
             fn take(need: int in 0..=16) -> int { return need }\n\
             fn main() {\n\
                 mut xs := [..]ExtraBits{}\n\
                 xs.push(ExtraBits(1))\n\
                 for mut x in xs { x = big() }\n\
                 print(\"{take(int(xs[0]))}\")\n\
             }\n",
        ),
        (
            "with_mut_elem",
            "use std.os\n\
             type ExtraBits = u8 in 0..=16\n\
             fn big() -> u8 { if os.args().len > 0 { return u8(200) } else { return u8(0) } }\n\
             fn take(need: int in 0..=16) -> int { return need }\n\
             fn main() {\n\
                 mut xs := [..]ExtraBits{}\n\
                 xs.push(ExtraBits(1))\n\
                 with mut x := xs[0] { x = big() }\n\
                 print(\"{take(int(xs[0]))}\")\n\
             }\n",
        ),
        (
            "mut_closure_elem",
            "use std.os\n\
             type ExtraBits = u8 in 0..=16\n\
             fn big() -> u8 { if os.args().len > 0 { return u8(200) } else { return u8(0) } }\n\
             fn take(need: int in 0..=16) -> int { return need }\n\
             fn main() {\n\
                 mut xs := [..]ExtraBits{}\n\
                 xs.push(ExtraBits(1))\n\
                 mut f := mut () => { xs[0] = big() }\n\
                 f()\n\
                 print(\"{take(int(xs[0]))}\")\n\
             }\n",
        ),
        (
            "field_lend_to_ruled_mut_param",
            "use std.os\n\
             type SmallNib = u8 in 0..=15\n\
             struct NibBag { xs: [..]SmallNib }\n\
             fn fill(mut xs: [..]SmallNib, v: u8) {\n\
                 for mut e in xs { e = v }\n\
             }\n\
             fn main() {\n\
                 mut bag := NibBag{ xs: [..]SmallNib{} }\n\
                 bag.xs.push(SmallNib(1))\n\
                 v := if os.args().len > 0 then u8(17) else u8(3)\n\
                 fill(mut bag.xs, v)\n\
                 print(\"{bag.xs[0]}\")\n\
             }\n",
        ),
        (
            "nested_for_mut_elem_trap",
            "use std.os\n\
             type Nib = u8 in 0..=15\n\
             fn big() -> u8 { if os.args().len > 0 { return u8(200) } else { return u8(0) } }\n\
             fn main() {\n\
                 mut g := [..][..]Nib{}\n\
                 mut row := [..]Nib{}\n\
                 row.push(Nib(1))\n\
                 g.push(own row)\n\
                 for mut r in g {\n\
                     for mut e in r {\n\
                         e = big()\n\
                     }\n\
                 }\n\
                 print(\"{g[0][0]}\")\n\
             }\n",
        ),
    ];
    for (name, src) in cases {
        assert_mut_lend_trap(&dir, name, src, "trap: rule failed:");
    }
}

#[test]
fn nested_for_mut_on_ruled_grid_builds_and_runs() {
    let dir = temp_dir("nested_for_mut_grid");
    for (name, def_line) in [
        ("alias", "type Nib = u8 in 0..=15"),
        ("distinct", "type Nib = distinct u8 in 0..=15"),
    ] {
        let pk = dir.join(format!("{name}.den"));
        let src = format!(
            "\
{def_line}
fn set_all(mut g: [..][..]Nib) {{
    for mut row in g {{
        for mut e in row {{
            e = Nib(3)
        }}
    }}
}}
fn main() {{
    mut g := [..][..]Nib{{}}
    mut row := [..]Nib{{}}
    row.push(Nib(1))
    row.push(Nib(2))
    g.push(own row)
    set_all(mut g)
    print(\"{{u8(g[0][0])}},{{u8(g[0][1])}}\")
}}
"
        );
        fs::write(&pk, src).expect("write nested grid test");
        let (_c_text, run, san_run) = build_emit_and_run_san(&pk, &dir, &format!("{name}_bin"));
        assert!(
            run.status.success(),
            "{name} run failed:\n{}",
            String::from_utf8_lossy(&run.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&run.stdout), "3,3\n");
        assert!(
            san_run.status.success(),
            "{name} san run failed:\n{}",
            String::from_utf8_lossy(&san_run.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&san_run.stdout), "3,3\n");
    }
}

#[test]
fn fresh_ruled_list_push_builds_and_runs() {
    let dir = temp_dir("fresh_ruled_list_push");
    for (name, def_line) in [
        ("alias", "type Nib = u8 in 0..=15"),
        ("distinct", "type Nib = distinct u8 in 0..=15"),
    ] {
        let pk = dir.join(format!("{name}.den"));
        let src = format!(
            "\
{def_line}
fn main() {{
    mut g := [..][..]Nib{{}}
    g.push([..]Nib{{}})
    g.push([..]Nib{{Nib(1), Nib(2)}})
    print(\"{{g.len}},{{g[0].len}},{{u8(g[1][0])}},{{u8(g[1][1])}}\")
}}
"
        );
        fs::write(&pk, src).expect("write fresh ruled list push test");
        let (_c_text, run, san_run) = build_emit_and_run_san(&pk, &dir, &format!("{name}_bin"));
        assert!(
            run.status.success(),
            "{name} run failed:\n{}",
            String::from_utf8_lossy(&run.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&run.stdout), "2,0,1,2\n");
        assert!(
            san_run.status.success(),
            "{name} san run failed:\n{}",
            String::from_utf8_lossy(&san_run.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&san_run.stdout), "2,0,1,2\n");
    }

    let trap_src = "\
use std.os
type Nib = u8 in 0..=15
fn big() -> u8 { if os.args().len > 0 { return u8(200) } else { return u8(0) } }
fn main() {
    mut g := [..][..]Nib{}
    g.push([..]Nib{Nib(1), big()})
    print(\"{g[0][1]}\")
}
";
    assert_mut_lend_trap(
        &dir,
        "fresh_list_push_trap",
        trap_src,
        "trap: rule failed: Nib in 0..=15 (elem = 200)",
    );
}

#[test]
fn append_unruled_list_into_ruled_list_passes_and_traps() {
    let dir = temp_dir("append_unruled_to_ruled");
    let pk = dir.join("ok.den");
    let ok_src = "\
type Nib = u8 in 0..=15
fn main() {
    mut xs := [..]Nib{}
    ys := [..]u8{1, 2}
    xs.append(ys)
    xs.append([..]u8{3, 4})
    print(\"{xs.len},{xs[0]},{xs[1]},{xs[2]},{xs[3]}\")
}
";
    fs::write(&pk, ok_src).expect("write append ok test");
    let (_c_text, run, san_run) = build_emit_and_run_san(&pk, &dir, "ok_bin");
    assert!(
        run.status.success(),
        "append ok run failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout), "4,1,2,3,4\n");
    assert!(
        san_run.status.success(),
        "append ok san run failed:\n{}",
        String::from_utf8_lossy(&san_run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&san_run.stdout), "4,1,2,3,4\n");

    let trap_local = "\
type Nib = u8 in 0..=15
fn main() {
    mut xs := [..]Nib{}
    ys := [..]u8{1, 200}
    xs.append(ys)
    print(\"{xs.len}\")
}
";
    assert_mut_lend_trap(
        &dir,
        "append_local_trap",
        trap_local,
        "trap: rule failed: Nib in 0..=15 (elem = 200)",
    );

    let trap_lit = "\
type Nib = u8 in 0..=15
fn main() {
    mut xs := [..]Nib{}
    xs.append([..]u8{3, 200})
    print(\"{xs.len}\")
}
";
    assert_mut_lend_trap(
        &dir,
        "append_lit_trap",
        trap_lit,
        "trap: rule failed: Nib in 0..=15 (elem = 200)",
    );
}

#[test]
fn elem_rule_rejects_unruled_mut_slice_lend_and_rebind() {
    let dir = temp_dir("elem_rule_reject_lend");
    let cases = [
        (
            "call_list_as_unruled_slice",
            "type ExtraBits = u8 in 0..=16\n\
             fn clobber(mut s: []u8) { if s.len > 0 { s[0] = u8(200) } }\n\
             fn main() {\n\
                 mut xs := [..]ExtraBits{}\n\
                 xs.push(ExtraBits(1))\n\
                 clobber(mut xs)\n\
             }\n",
            "[]ExtraBits",
        ),
        (
            "call_subslice_as_unruled_slice",
            "type CodeLen = int in 0..=15\n\
             struct Codes { xs: [..]CodeLen }\n\
             fn break_first(mut xs: []int) { if xs.len > 0 { xs[0] = 99 } }\n\
             fn main() {\n\
                 mut c := Codes{ xs: [..]CodeLen{1, 2, 3} }\n\
                 mut sub := c.xs[0..c.xs.len]\n\
                 break_first(mut sub)\n\
             }\n",
            "[]CodeLen",
        ),
        (
            "closure_lends_captured_as_unruled_slice",
            "type ExtraBits = u8 in 0..=16\n\
             fn clobber(mut s: []u8) { if s.len > 0 { s[0] = u8(200) } }\n\
             fn main() {\n\
                 mut xs := [..]ExtraBits{}\n\
                 xs.push(ExtraBits(1))\n\
                 mut f := mut () => { clobber(mut xs) }\n\
                 f()\n\
             }\n",
            "[]ExtraBits",
        ),
        (
            "call_array_slice_expr_as_unruled_slice",
            "type Nib = u8 in 0..=15\n\
             fn clob(mut s: []u8) { if s.len > 0 { s[0] = u8(200) } }\n\
             fn main() {\n\
                 mut a := [4]Nib{}\n\
                 clob(mut a[1..3])\n\
             }\n",
            "[]Nib",
        ),
    ];
    for (name, src, expected_fix) in cases {
        let pk = dir.join(format!("{name}.den"));
        fs::write(&pk, src).expect("write probe");
        let out = denim_cmd()
            .args(["check", pk.to_str().unwrap()])
            .output()
            .expect("denim check");
        assert!(
            !out.status.success(),
            "{name}: expected compile error, got success"
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("cannot lend ruled") && stderr.contains(expected_fix),
            "{name}: expected `cannot lend ruled` and `{expected_fix}`, got:\n{stderr}"
        );
        assert!(
            !stderr.contains("cannot assign to this expression"),
            "{name}: must not also emit `cannot assign to this expression`, got:\n{stderr}"
        );
    }
}

#[test]
fn struct_rule_check_fn_static_inline_and_weighted_summary() {
    let dir = temp_dir("struct-rule-check-fn");
    let pk = dir.join("weighted.den");
    let src = "\
use std.os

struct Half {
    a: int >= 0
    b: int >= 0
    assert(2 * a <= b)
}

fn main() {
    mut h := Half{ a: 1, b: 10 }
    with mut x := h.a {
        x = os.args().len
    }
    assert(2 * h.a <= h.b)
    print(\"{h.a},{h.b}\")
}
";
    fs::write(&pk, src).expect("write weighted.den");

    let report = denim_cmd()
        .args(["report", pk.to_str().unwrap()])
        .output()
        .expect("denim report");
    assert!(report.status.success());
    let rep_text = String::from_utf8_lossy(&report.stdout);
    assert!(
        !rep_text.contains("weighted.den:14"),
        "post-check assert(2 * h.a <= h.b) must be proved via __check_rule_Half summary:\n{rep_text}"
    );

    let (c_text, run, san_run) = build_emit_and_run_san(&pk, &dir, "weighted_bin");
    assert!(
        c_text.contains("static inline void denim_fn___check_rule_Half"),
        "expected static inline __check_rule_Half in emitted C"
    );
    assert!(
        run.status.success(),
        "run failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout), "1,10\n");
    assert!(
        san_run.status.success(),
        "san run failed:\n{}",
        String::from_utf8_lossy(&san_run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&san_run.stdout), "1,10\n");

    let bad_args: Vec<&str> = vec!["x"; 6];
    let bad = Command::new(dir.join("weighted_bin"))
        .args(&bad_args)
        .output()
        .expect("run bad weighted");
    assert_eq!(bad.status.code(), Some(70));
    assert!(
        String::from_utf8_lossy(&bad.stderr).contains("trap: rule failed: 2 * a <= b"),
        "expected trap in __check_rule_Half, got:\n{}",
        String::from_utf8_lossy(&bad.stderr)
    );
}

#[test]
fn kcgen_guard_proves_scaled_index_in_bounds() {
    let dir = temp_dir("kcgen-guard");
    let pk = dir.join("kcgen_probe.den");
    let src = "\
fn read_entries(b: []u8, off: u32, n: u32) -> u8 {
    if u64(off) + u64(n) * u64(16) > u64(b.len) {
        return u8(0)
    }
    mut acc := u8(0)
    for i in 0..int(n) {
        acc = b[int(off) + i * 16 + 4]
    }
    return acc
}

fn main() {
    mut buf := [..]u8{}
    for i in 0..48 {
        buf.push(u8(i))
    }
    v := int(read_entries(buf[..], u32(8), u32(2)))
    print(\"{v}\")
}
";
    fs::write(&pk, src).expect("write kcgen_probe.den");

    let report = denim_cmd()
        .args(["report", pk.to_str().unwrap()])
        .output()
        .expect("denim report");
    assert!(report.status.success());
    let rep_text = String::from_utf8_lossy(&report.stdout);
    for line in [6, 7] {
        assert!(
            !rep_text.contains(&format!("kcgen_probe.den:{line}:")),
            "expected every check on line {line} to be proved after kcgen guard:\n{rep_text}"
        );
    }

    let (_, run, san_run) = build_emit_and_run_san(&pk, &dir, "kcgen_probe_bin");
    assert!(run.status.success());
    assert_eq!(String::from_utf8_lossy(&run.stdout), "28\n");
    assert!(san_run.status.success());
    assert_eq!(String::from_utf8_lossy(&san_run.stdout), "28\n");
}

#[test]
fn dep_result_ruled_keeps_rule_through_try() {
    let dir = temp_dir("dep_result_ruled_try");
    let app = dir.join("app");
    let dep = app.join("deps/cfg_loader");
    fs::create_dir_all(app.join("src")).expect("mkdir app/src");
    fs::create_dir_all(dep.join("src")).expect("mkdir dep/src");

    fs::write(
        app.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n\n[deps]\ncfg_loader = { path = \"deps/cfg_loader\", allow = [\"fs\"] }\n\n[checks]\nunproved = \"error\"\n",
    )
    .expect("write app package.toml");
    fs::write(
        dep.join("package.toml"),
        "[package]\nname = \"cfg_loader\"\nversion = \"0.1.0\"\n",
    )
    .expect("write dep package.toml");
    fs::write(
        dep.join("src/lib.den"),
        "\
use std.fs
use std.strings

pub type Quota = int in 1..=64

pub fn load_quota(path: string) -> Result[Quota, fs.Error] {
    raw := fs.read(path)?
    trimmed := raw.trim()
    parsed := strings.parse_int(trimmed) or 16
    if parsed < 1 {
        return 1
    }
    if parsed > 64 {
        return 64
    }
    return parsed
}
",
    )
    .expect("write dep lib.den");
    fs::write(
        app.join("src/main.den"),
        "\
use cfg_loader
use std.sim

fn accept_quota(q: int in 1..=64) -> int {
    return q
}

fn main() -> Result[void, _] {
    mut disk := sim.Disk.new()
    disk.add(\"server.conf\", \"12\\n\")
    with Fs = disk.fs() {
        q := cfg_loader.load_quota(\"server.conf\")?
        v := accept_quota(q)
        print(\"{v}\")
    }
}
",
    )
    .expect("write app main.den");

    let check = denim_cmd()
        .current_dir(&app)
        .args(["check", "."])
        .output()
        .expect("denim check app");
    assert!(
        check.status.success(),
        "expected dep Result[Quota, fs.Error] to keep rule through `?`:\n{}",
        String::from_utf8_lossy(&check.stderr)
    );

    let run = denim_cmd()
        .current_dir(&app)
        .args(["run", "."])
        .output()
        .expect("denim run app");
    assert!(
        run.status.success(),
        "denim run failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "12");
}

#[test]
fn mut_self_cursor_loop_proves_termination() {
    let dir = temp_dir("mut_self_cursor_loop");
    let ok_pkg = dir.join("ok_pkg");
    fs::create_dir_all(ok_pkg.join("src")).expect("mkdir ok_pkg/src");
    fs::write(
        ok_pkg.join("package.toml"),
        "[package]\nname = \"lex_ok\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n",
    )
    .expect("write ok package.toml");
    fs::write(
        ok_pkg.join("src/main.den"),
        "\
struct Lexer {
    src: []u8
    pos: int in 0..=src.len
    out: [..]u8

    fn skip_spaces(mut self) {
        for self.pos < self.src.len {
            if self.src[self.pos] == ' ' {
                self.pos += 1
            } else {
                break
            }
        }
    }

    fn copy_rest(mut self) {
        for self.pos < self.src.len {
            self.out.push(self.src[self.pos])
            self.pos += 1
        }
    }

    fn skip_to_end(mut self) {
        for {
            if self.pos >= self.src.len {
                break
            }
            self.pos += 1
        }
    }
}

fn main() {
    b := [u8(' '), u8(' '), u8('a'), u8('b')]
    mut lx := Lexer{src: b[..], pos: 0, out: [..]u8{}}
    lx.skip_spaces()
    p1 := lx.pos
    lx.copy_rest()
    lx.pos = 1
    lx.skip_to_end()
    print(\"{p1} {lx.out.len} {lx.pos}\")
}
",
    )
    .expect("write ok main.den");

    let check = denim_cmd()
        .current_dir(&ok_pkg)
        .args(["check", "."])
        .output()
        .expect("denim check ok_pkg");
    assert!(
        check.status.success(),
        "expected mut self cursor loops to prove termination:\n{}",
        String::from_utf8_lossy(&check.stderr)
    );
    let (_, run, san_run) = build_emit_and_run_san(&ok_pkg.join("src/main.den"), &dir, "lex_ok");
    assert!(run.status.success());
    assert!(san_run.status.success());
    assert_eq!(String::from_utf8_lossy(&san_run.stdout).trim(), "2 2 4");
}

#[test]
fn mut_self_cursor_stalling_loop_is_rejected() {
    let dir = temp_dir("mut_self_cursor_loop_stall");
    let bad_pkg = dir.join("bad_pkg");
    fs::create_dir_all(bad_pkg.join("src")).expect("mkdir bad_pkg/src");
    fs::write(
        bad_pkg.join("package.toml"),
        "[package]\nname = \"lex_bad\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n",
    )
    .expect("write bad package.toml");
    fs::write(
        bad_pkg.join("src/main.den"),
        "\
struct Lexer {
    src: []u8
    pos: int in 0..=src.len

    fn stall(mut self) {
        for self.pos < self.src.len {
            if self.src[self.pos] == ' ' {
                self.pos += 1
            }
        }
    }
}

fn main() {
    b := [u8('a')]
    mut lx := Lexer{src: b[..], pos: 0}
    lx.stall()
}
",
    )
    .expect("write bad main.den");
    let bad_check = denim_cmd()
        .current_dir(&bad_pkg)
        .args(["check", "."])
        .output()
        .expect("denim check bad_pkg");
    assert!(
        !bad_check.status.success(),
        "stalling loop must be rejected"
    );
    let bad_err = String::from_utf8_lossy(&bad_check.stderr);
    assert!(
        bad_err.contains("loop may not end"),
        "expected loop termination error, got:\n{bad_err}"
    );
}

#[test]
fn div_guards_neq_branch_facts_and_unproved_report() {
    let dir = temp_dir("div_guards_neq");
    let pkg = dir.join("div_ok");
    fs::create_dir_all(pkg.join("src")).expect("mkdir div_ok/src");
    fs::write(
        pkg.join("package.toml"),
        "[package]\nname = \"div_ok\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n",
    )
    .expect("write package.toml");
    fs::write(
        pkg.join("src/main.den"),
        "\
fn div_nested(a: int, b: int) -> int {
    if b == 0 {
        return 0
    }
    if b == -1 {
        return 0
    } else {
        return a / b
    }
}

fn div_or(a: int, b: int) -> int {
    if b == 0 || b == -1 {
        return 0
    }
    return a / b
}

fn div_and(a: int, b: int) -> int {
    if b != 0 && b != -1 {
        return a / b
    }
    return 0
}

fn div_i32(a: i32, b: i32) -> i32 {
    if b == 0 {
        return 0
    }
    if b == -1 {
        return 0
    }
    return a / b
}

fn main() {
    print(\"{div_nested(10, 2)} {div_or(10, -2)} {div_and(9, 3)} {div_i32(12, 4)}\")
}
",
    )
    .expect("write div_ok main.den");

    let check = denim_cmd()
        .current_dir(&pkg)
        .args(["check", "."])
        .output()
        .expect("denim check div_ok");
    assert!(
        check.status.success(),
        "expected guarded divisions to prove under unproved=error:\n{}",
        String::from_utf8_lossy(&check.stderr)
    );
    let (_, run, san_run) = build_emit_and_run_san(&pkg.join("src/main.den"), &dir, "div_ok_bin");
    assert!(run.status.success());
    assert!(san_run.status.success());
    assert_eq!(String::from_utf8_lossy(&san_run.stdout).trim(), "5 -5 3 3");
}

#[test]
fn unproved_report_always_includes_known_and_missing() {
    let dir = temp_dir("unproved_report_known_missing");
    let rep_pk = dir.join("unproved_div.den");
    fs::write(
        &rep_pk,
        "\
use std.os
use std.strings

fn unguarded() -> int {
    args := os.args()
    mut s := \"\"
    if args.len > 1 {
        s = args[1]
    }
    a := strings.parse_int(s) or 0
    b := strings.parse_int(s) or 0
    return a / b
}

struct Ring64[T: Int] {
    slots: [64]Option[T]
    head: int in 0..64
    len: int in 0..=64

    fn new(h: int) -> Ring64[T] {
        return Ring64[T]{slots: [64]Option[T]{}, head: h, len: 0}
    }
}

fn main() {
    r := Ring64[u16].new(unguarded())
    print(\"{unguarded()} {r.len}\")
}
",
    )
    .expect("write unproved_div.den");

    let rep = denim_cmd()
        .args(["report", rep_pk.to_str().unwrap()])
        .output()
        .expect("denim report unproved_div");
    assert!(rep.status.success());
    let rep_out = String::from_utf8_lossy(&rep.stdout);
    assert!(
        !rep_out.contains("could not be proved"),
        "report must not emit bare `could not be proved`:\n{rep_out}"
    );
    assert!(
        rep_out.contains("missing  b != 0"),
        "expected `missing  b != 0`:\n{rep_out}"
    );
    assert!(
        rep_out.contains("missing  a != MinInt or b != -1"),
        "expected `missing  a != MinInt or b != -1`:\n{rep_out}"
    );
    assert!(
        rep_out.contains("missing  head in 0..64"),
        "expected `missing  head in 0..64`:\n{rep_out}"
    );
}

#[test]
fn int_32_or_64_symbolic_max_int_proofs_and_static_assert() {
    let dir = temp_dir("int_32_or_64_symbolic");
    let ok_pkg = dir.join("ok_pkg");
    fs::create_dir_all(ok_pkg.join("src")).expect("mkdir ok_pkg/src");
    fs::write(
        ok_pkg.join("package.toml"),
        "[package]\nname = \"int_ok\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n",
    )
    .expect("write package.toml");
    fs::write(
        ok_pkg.join("src/main.den"),
        "\
pub fn widen_int(x: int) -> i64 {
    return i64(x)
}

pub fn len_to_u64(xs: []u8) -> u64 {
    return u64(xs.len)
}

pub fn shift_in_32(x: int, s: int in 0..32) -> int {
    return x >> s
}

fn main() {
    arr := [u8(1), u8(2), u8(3)]
    print(\"{widen_int(-7)} {len_to_u64(arr[..])} {shift_in_32(16, 2)}\")
}
",
    )
    .expect("write ok main.den");

    let check = denim_cmd()
        .current_dir(&ok_pkg)
        .args(["check", "."])
        .output()
        .expect("denim check ok_pkg");
    assert!(
        check.status.success(),
        "expected i64(x), u64(xs.len), and shift 0..32 to prove:\n{}",
        String::from_utf8_lossy(&check.stderr)
    );

    let (c_text, run, san_run) =
        build_emit_and_run_san(&ok_pkg.join("src/main.den"), &dir, "int_ok_bin");
    assert!(run.status.success());
    assert!(san_run.status.success());
    assert_eq!(String::from_utf8_lossy(&san_run.stdout).trim(), "-7 3 4");
    assert!(
        c_text.contains("_Static_assert(sizeof(intptr_t) == 4 || sizeof(intptr_t) == 8,"),
        "expected 32/64-bit _Static_assert in emitted C"
    );

    // i32(x), int(u: u32), and shift in 0..=32 must still need proof in portable mode.
    for (name, src, expect_err) in [
        (
            "narrow_i32.den",
            "pub fn f(x: int) -> i32 {\n    return i32(x)\n}\nfn main() { print(\"{f(1)}\") }\n",
            "must require or check",
        ),
        (
            "u32_to_int.den",
            "pub fn f(u: u32) -> int {\n    return int(u)\n}\nfn main() { print(\"{f(u32(1))}\") }\n",
            "must require or check",
        ),
        (
            "shift_32.den",
            "pub fn f(x: int, s: int in 0..=32) -> int {\n    return x >> s\n}\nfn main() { print(\"{f(8, 1)}\") }\n",
            "must require or check",
        ),
    ] {
        let p = dir.join(name);
        fs::write(&p, src).expect("write reject case");
        let out = denim_cmd()
            .args(["check", p.to_str().unwrap()])
            .output()
            .expect("denim check reject");
        assert!(!out.status.success(), "{name} should require proof");
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            err.contains(expect_err),
            "{name}: expected `{expect_err}` in:\n{err}"
        );
    }
}

#[test]
fn targets_64_bit_pins_int_and_static_assert() {
    let dir = temp_dir("targets_64_bit_pin");
    let pkg = dir.join("pin64");
    fs::create_dir_all(pkg.join("src")).expect("mkdir pin64/src");
    fs::write(
        pkg.join("package.toml"),
        "[package]\nname = \"pin64\"\nversion = \"0.1.0\"\ntargets = [\"64-bit\"]\n\n[checks]\nunproved = \"error\"\n",
    )
    .expect("write pin64 package.toml");
    fs::write(
        pkg.join("src/main.den"),
        "\
const BIG: int = 9223372036854775807
const MIN64: int = -9223372036854775808

pub fn from_u32(u: u32) -> int {
    return int(u)
}

pub fn from_i64(x: i64) -> int {
    return int(x)
}

pub fn shift_64(x: int, s: int in 0..64) -> int {
    return x >> s
}

pub fn high_bit() -> int {
    return 1 << 40
}

fn main() {
    a := from_u32(u32(4000000000))
    b := from_i64(i64(5000000000))
    c := shift_64(BIG, 60)
    d := high_bit()
    e := if MIN64 < 0 then 1 else 0
    print(\"{a} {b} {c} {d} {e}\")
}
",
    )
    .expect("write pin64 main.den");

    let check = denim_cmd()
        .current_dir(&pkg)
        .args(["check", "."])
        .output()
        .expect("denim check pin64");
    assert!(
        check.status.success(),
        "expected 64-bit pinned package to check cleanly:\n{}",
        String::from_utf8_lossy(&check.stderr)
    );

    let (c_text, run, san_run) =
        build_emit_and_run_san(&pkg.join("src/main.den"), &dir, "pin64_bin");
    assert!(run.status.success());
    assert!(san_run.status.success());
    assert_eq!(
        String::from_utf8_lossy(&san_run.stdout).trim(),
        "4000000000 5000000000 7 1099511627776 1"
    );
    assert!(
        c_text.contains("_Static_assert(sizeof(intptr_t) == 8,"),
        "expected 64-bit _Static_assert in emitted C"
    );
    assert!(
        !c_text.contains("sizeof(intptr_t) == 4 ||"),
        "pinned build must assert 8-byte intptr_t only"
    );

    // Conversions between `int` and `i64` stay explicit even when pinned to 64-bit.
    let mix = dir.join("mix64");
    fs::create_dir_all(mix.join("src")).expect("mkdir mix64/src");
    fs::write(
        mix.join("package.toml"),
        "[package]\nname = \"mix64\"\nversion = \"0.1.0\"\ntargets = [\"64-bit\"]\n",
    )
    .expect("write mix64 package.toml");
    fs::write(
        mix.join("src/main.den"),
        "fn main() {\n    x: i64 = 1\n    y: int = x\n    print(\"{y}\")\n}\n",
    )
    .expect("write mix64 main.den");
    let mix_out = denim_cmd()
        .current_dir(&mix)
        .args(["check", "."])
        .output()
        .expect("denim check mix64");
    assert!(
        !mix_out.status.success(),
        "implicit i64 -> int must still be rejected in 64-bit package"
    );
}

#[test]
fn targets_64_bit_manifest_and_cross_package_rules() {
    let dir = temp_dir("targets_64_bit_deps");

    // 1. Pinned root depending on portable dep works, while dep stays portable.
    let port_dep = dir.join("port_dep");
    fs::create_dir_all(port_dep.join("src")).expect("mkdir port_dep/src");
    fs::write(
        port_dep.join("package.toml"),
        "[package]\nname = \"port_dep\"\nversion = \"0.1.0\"\n",
    )
    .expect("write port_dep toml");
    fs::write(
        port_dep.join("src/lib.den"),
        "pub fn add1(x: int in 0..100) -> int {\n    return x + 1\n}\n",
    )
    .expect("write port_dep lib.den");

    let pin_app = dir.join("pin_app");
    fs::create_dir_all(pin_app.join("src")).expect("mkdir pin_app/src");
    fs::write(
        pin_app.join("package.toml"),
        "[package]\nname = \"pin_app\"\nversion = \"0.1.0\"\ntargets = [\"64-bit\"]\n\n[deps]\nport_dep = { path = \"../port_dep\" }\n\n[checks]\nunproved = \"error\"\n",
    )
    .expect("write pin_app toml");
    fs::write(
        pin_app.join("src/main.den"),
        "use port_dep\n\nfn main() {\n    big := int(u32(4000000000)) + port_dep.add1(5)\n    print(\"{big}\")\n}\n",
    )
    .expect("write pin_app main.den");
    let ok = denim_cmd()
        .current_dir(&pin_app)
        .args(["run", "."])
        .output()
        .expect("denim run pin_app");
    assert!(
        ok.status.success(),
        "pinned root depending on portable dep should succeed:\n{}",
        String::from_utf8_lossy(&ok.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&ok.stdout).trim(), "4000000006");

    // 2. Portable dep inside pinned root still enforces 32/64-bit `int` literals.
    fs::write(
        port_dep.join("src/lib.den"),
        "pub const TOO_BIG: int = 5000000000\npub fn add1(x: int in 0..100) -> int { return x + 1 }\n",
    )
    .expect("write port_dep huge const");
    let dep_reject = denim_cmd()
        .current_dir(&pin_app)
        .args(["check", "."])
        .output()
        .expect("denim check pin_app with non-portable dep");
    assert!(
        !dep_reject.status.success(),
        "portable dep must still reject 64-bit-only int literal"
    );

    // 3. Portable root depending on pinned dep is a manifest error.
    let pin_dep = dir.join("pin_dep");
    fs::create_dir_all(pin_dep.join("src")).expect("mkdir pin_dep/src");
    fs::write(
        pin_dep.join("package.toml"),
        "[package]\nname = \"pin_dep\"\nversion = \"0.1.0\"\ntargets = [\"64-bit\"]\n",
    )
    .expect("write pin_dep toml");
    fs::write(
        pin_dep.join("src/lib.den"),
        "pub fn k() -> int { return 5000000000 }\n",
    )
    .expect("write pin_dep lib.den");

    let port_app = dir.join("port_app");
    fs::create_dir_all(port_app.join("src")).expect("mkdir port_app/src");
    fs::write(
        port_app.join("package.toml"),
        "[package]\nname = \"port_app\"\nversion = \"0.1.0\"\n\n[deps]\npin_dep = { path = \"../pin_dep\" }\n",
    )
    .expect("write port_app toml");
    fs::write(
        port_app.join("src/main.den"),
        "use pin_dep\nfn main() { print(\"{pin_dep.k()}\") }\n",
    )
    .expect("write port_app main.den");
    let bad_dep = denim_cmd()
        .current_dir(&port_app)
        .args(["check", "."])
        .output()
        .expect("denim check port_app");
    assert!(
        !bad_dep.status.success(),
        "portable root depending on 64-bit dep must fail"
    );
    let stderr = String::from_utf8_lossy(&bad_dep.stderr);
    assert!(
        stderr.contains("portable package cannot depend on 64-bit package `pin_dep`"),
        "unexpected stderr:\n{stderr}"
    );
}

#[test]
fn variable_stride_products_prove_with_zero_runtime_checks_and_trap_when_unbounded() {
    let dir = temp_dir("var_stride_products");
    let pkg = dir.join("stride_pkg");
    fs::create_dir_all(pkg.join("src")).expect("mkdir src");
    fs::write(
        pkg.join("package.toml"),
        "[package]\nname = \"stride_pkg\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n",
    )
    .expect("write package.toml");
    let main_path = pkg.join("src/main.den");
    fs::write(
        &main_path,
        r#"fn probe2b_var_stride(buf: []u8, n: int, stride: int) -> w32 {
    if stride <= 0 || stride > 16 || n < 0 || n > 1024 || buf.len < n * stride {
        return w32(0)
    }
    mut acc := w32(0)
    for i in 0..n {
        acc = acc ^ w32(buf[i * stride])
    }
    return acc
}

fn var_stride_last_and_offset(buf: []u8, n: int, stride: int, off: int) -> w32 {
    if stride <= 0 || stride > 16 || n < 0 || n > 1024 || buf.len < n * stride {
        return w32(0)
    }
    if off < 0 || off >= stride {
        return w32(0)
    }
    mut acc := w32(0)
    for i in 0..n {
        acc = acc ^ w32(buf[i * stride + (stride - 1)])
        acc = acc ^ w32(buf[i * stride + off])
    }
    return acc
}

fn main() {
    sample := "ABCD1234EFGH5678"
    r1 := probe2b_var_stride(sample, 4, 4)
    r2 := var_stride_last_and_offset(sample, 4, 4, 1)
    print("{u32(r1)} {u32(r2)}")
}
"#,
    )
    .expect("write main.den");

    // Must pass strict `unproved = "error"` and report 0 runtime checks.
    let chk = denim_cmd()
        .args(["check", pkg.to_str().unwrap()])
        .output()
        .expect("denim check stride_pkg");
    assert!(
        chk.status.success(),
        "expected stride_pkg to pass unproved=error:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&chk.stdout),
        String::from_utf8_lossy(&chk.stderr)
    );
    let rep = denim_cmd()
        .args(["report", "--short", pkg.to_str().unwrap()])
        .output()
        .expect("denim report stride_pkg");
    assert!(
        rep.status.success(),
        "denim report failed:\n{}",
        String::from_utf8_lossy(&rep.stderr)
    );
    let rep_out = String::from_utf8_lossy(&rep.stdout);
    assert!(
        rep_out.contains("0 run at runtime"),
        "expected zero runtime checks for variable-stride products, got:\n{rep_out}"
    );

    let (c_text, run, san_run) = build_emit_and_run_san(&main_path, dir.path(), "stride_bin");
    assert!(
        run.status.success(),
        "run failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert!(
        san_run.status.success(),
        "san run failed:\n{}",
        String::from_utf8_lossy(&san_run.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&san_run.stdout)
    );
    assert!(
        !c_text.contains("denim_rt_trap"),
        "expected zero runtime traps in emitted C"
    );

    // Unbounded product must keep its overflow check and trap at runtime on overflow.
    let bad_path = dir.join("unbounded_mul.den");
    fs::write(
        &bad_path,
        r#"fn mul_checked(a: i32, b: i32) -> i32 {
    return a * b
}

fn main() {
    big := i32(100000)
    print("{mul_checked(big, big)}")
}
"#,
    )
    .expect("write unbounded_mul.den");
    let (_, bad_run, bad_san) = build_emit_and_run_san(&bad_path, dir.path(), "unbounded_mul");
    assert_eq!(bad_run.status.code(), Some(70));
    assert_eq!(bad_san.status.code(), Some(70));
    assert!(
        String::from_utf8_lossy(&bad_san.stderr).contains("overflow"),
        "expected overflow trap, got:\n{}",
        String::from_utf8_lossy(&bad_san.stderr)
    );
}

#[test]
fn omitted_zero_struct_fields_prove_rules_and_reject_certain_traps() {
    let dir = temp_dir("omitted_zero_struct_fields");
    let ok_path = dir.path().join("ok_ring.den");
    fs::write(
        &ok_path,
        r#"type CodeLen = u8 in 0..=15

struct Inner {
    tag: int in 0..=3
    lens: [4]CodeLen
}

struct Ring {
    data: [4]int
    head: int in 0..4
    count: int in 0..=4
    label: string
    inner: Inner
    assert(label.len == 0 || count >= 0)

    fn new() -> Ring {
        return Ring{}
    }

    fn pop(mut self) -> Option[int] {
        if self.count == 0 {
            return None
        }
        val := self.data[self.head]
        self.head = (self.head + 1) % 4
        self.count -= 1
        return val
    }
}

type Quota = int in 1..=64
struct Limiter {
    quota: Quota
}

fn main() {
    mut r := Ring.new()
    r.data[0] = 77
    r.count = 1
    got := r.pop() or -1
    lim := Limiter{} else Limiter{quota: Quota(8)}
    print("got={got} quota={lim.quota} tag={r.inner.tag}")
}
"#,
    )
    .expect("write ok_ring.den");

    let rep = denim_cmd()
        .env("DENIM_STRICT_CERTIFY", "1")
        .args(["report", ok_path.to_str().unwrap()])
        .output()
        .expect("denim report ok_ring.den");
    assert!(
        rep.status.success(),
        "denim report failed:\n{}",
        String::from_utf8_lossy(&rep.stderr)
    );
    let rep_out = String::from_utf8_lossy(&rep.stdout);
    assert!(
        rep_out.contains("0 run at runtime"),
        "expected zero runtime checks on omitted zero-value struct fields, got:\n{rep_out}"
    );

    let (_, run_out, san_out) = build_emit_and_run_san(&ok_path, dir.path(), "ok_ring");
    assert!(run_out.status.success());
    assert!(san_out.status.success());
    assert_eq!(
        String::from_utf8_lossy(&san_out.stdout).trim(),
        "got=77 quota=8 tag=0"
    );

    // Direct and nested omitted zero fields that violate a `1..=64` rule must fail at compile time.
    for (name, bad_src) in [
        (
            "bad_direct.den",
            "type Quota = int in 1..=64\nstruct Limiter { quota: Quota }\nfn main() {\n    _ := Limiter{}\n}\n",
        ),
        (
            "bad_nested.den",
            "struct Inner { x: int in 1..=4 }\nstruct Outer { inner: Inner }\nfn main() {\n    _ := Outer{}\n}\n",
        ),
        (
            "bad_elem.den",
            "type Pos = int in 1..=4\nstruct Arr { xs: [2]Pos }\nfn main() {\n    _ := Arr{}\n}\n",
        ),
    ] {
        let bad_path = dir.path().join(name);
        fs::write(&bad_path, bad_src).expect("write bad src");
        let chk = denim_cmd()
            .args(["check", bad_path.to_str().unwrap()])
            .output()
            .expect("denim check bad src");
        assert!(
            !chk.status.success(),
            "expected `{name}` to be rejected at compile time, stdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&chk.stdout),
            String::from_utf8_lossy(&chk.stderr)
        );
    }
}

#[test]
fn guarded_shrink_summary_proves_and_rejects_loop_termination() {
    let dir = temp_dir("guarded_shrink_summary");

    // 1. Positive: `for s.depth > 0 { s.pop() }` proves under `unproved = "error"` and
    //    `DENIM_STRICT_CERTIFY=1`, including across cold and warm proof store runs.
    let ok_pkg = dir.join("ok_pop");
    let store_dir = dir.join("proof_store");
    fs::create_dir_all(ok_pkg.join("src")).expect("mkdir ok_pop");
    fs::write(
        ok_pkg.join("package.toml"),
        "[package]\nname = \"ok_pop\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n",
    )
    .expect("write ok package.toml");
    fs::write(
        ok_pkg.join("src/main.den"),
        r#"struct Stack {
    depth: int >= 0

    fn pop(mut self) {
        if self.depth > 0 {
            self.depth -= 1
        }
    }
}

fn drain(mut s: Stack) -> int {
    for s.depth > 0 {
        s.pop()
    }
    return s.depth
}

fn main() {
    mut s := Stack{depth: 3}
    d := drain(mut s)
    print("{d}")
}
"#,
    )
    .expect("write ok main.den");
    for tag in ["cold", "warm"] {
        let out = denim_cmd()
            .current_dir(&ok_pkg)
            .env("DENIM_PROOF_STORE_DIR", &store_dir)
            .args(["run", "."])
            .output()
            .expect("denim run ok_pop");
        assert!(
            out.status.success() && String::from_utf8_lossy(&out.stdout).trim() == "0",
            "{tag}: expected guarded pop loop to prove and certify:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    // 2. Reject cases that MUST still report "loop may not end":
    //    (a) pop shrinks only on one branch under another condition
    //    (b) pop shrinks and then grows back
    //    (c) pop writes a different field
    //    (d) pop's guard is `depth > 1` while the loop runs on `depth > 0`
    let bad_cases = [
        (
            "bad_cond_branch",
            r#"struct Stack {
    depth: int >= 0

    fn pop(mut self, flag: bool) {
        if self.depth > 0 && flag {
            self.depth -= 1
        }
    }
}
fn drain(mut s: Stack, flag: bool) {
    for s.depth > 0 {
        s.pop(flag)
    }
}
fn main() {
    mut s := Stack{depth: 2}
    drain(mut s, true)
}
"#,
        ),
        (
            "bad_shrink_then_grow",
            r#"struct Stack {
    depth: int >= 0

    fn pop(mut self) {
        if self.depth > 0 {
            self.depth -= 1
            self.depth += 1
        }
    }
}
fn drain(mut s: Stack) {
    for s.depth > 0 {
        s.pop()
    }
}
fn main() {
    mut s := Stack{depth: 2}
    drain(mut s)
}
"#,
        ),
        (
            "bad_other_field",
            r#"struct Stack {
    depth: int >= 0
    other: int >= 0

    fn pop(mut self) {
        if self.depth > 0 && self.other > 0 {
            self.other -= 1
        }
    }
}
fn drain(mut s: Stack) {
    for s.depth > 0 {
        s.pop()
    }
}
fn main() {
    mut s := Stack{depth: 2, other: 2}
    drain(mut s)
}
"#,
        ),
        (
            "bad_guard_gt_one",
            r#"struct Stack {
    depth: int >= 0

    fn pop(mut self) {
        if self.depth > 1 {
            self.depth -= 1
        }
    }
}
fn drain(mut s: Stack) {
    for s.depth > 0 {
        s.pop()
    }
}
fn main() {
    mut s := Stack{depth: 2}
    drain(mut s)
}
"#,
        ),
    ];

    for (name, src) in bad_cases {
        let pkg = dir.join(name);
        fs::create_dir_all(pkg.join("src")).expect("mkdir bad pkg");
        fs::write(
            pkg.join("package.toml"),
            format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n"),
        )
        .expect("write bad package.toml");
        fs::write(pkg.join("src/main.den"), src).expect("write bad main.den");
        let chk = denim_cmd()
            .current_dir(&pkg)
            .args(["check", "."])
            .output()
            .expect("denim check bad");
        let err = String::from_utf8_lossy(&chk.stderr);
        assert!(
            !chk.status.success() && err.contains("loop may not end"),
            "{name}: expected `loop may not end`, got:\nstdout:\n{}\nstderr:\n{err}",
            String::from_utf8_lossy(&chk.stdout)
        );
    }
}

#[test]
fn rem_by_positive_const_bounds_signed_operand() {
    let dir = temp_dir("rem_signed_bounds");
    let pkg = dir.join("rem_ok");
    fs::create_dir_all(pkg.join("src")).expect("mkdir rem_ok");
    fs::write(
        pkg.join("package.toml"),
        "[package]\nname = \"rem_ok\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n",
    )
    .expect("write rem_ok package.toml");
    fs::write(
        pkg.join("src/main.den"),
        r#"pub fn sum_mod(a: int, b: int) -> int {
    return (a % 10) + (b % 10)
}

pub fn pick_mod(xs: [19]int, a: int) -> int {
    return xs[a % 10 + 9]
}

fn main() {
    xs := [19]int{}
    print("{sum_mod(-17, 23)} {pick_mod(xs, -9)}")
}
"#,
    )
    .expect("write rem_ok main.den");
    let out = denim_cmd()
        .current_dir(&pkg)
        .args(["run", "."])
        .output()
        .expect("denim run rem_ok");
    assert!(
        out.status.success() && String::from_utf8_lossy(&out.stdout).trim() == "-4 0",
        "expected signed remainder bounds to prove and certify:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn guarded_shrink_prioritises_loop_cond_field_past_four() {
    let dir = temp_dir("guarded_shrink_five_fields");
    let pkg = dir.join("wide_stack");
    fs::create_dir_all(pkg.join("src")).expect("mkdir wide_stack");
    fs::write(
        pkg.join("package.toml"),
        "[package]\nname = \"wide_stack\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n",
    )
    .expect("write package.toml");
    fs::write(
        pkg.join("src/main.den"),
        r#"struct Wide {
    a: int
    b: int
    c: int
    d: int
    e: int
    depth: int >= 0

    fn pop(mut self) {
        self.a = 1
        self.b = 2
        self.c = 3
        self.d = 4
        self.e = 5
        if self.depth > 0 {
            self.depth -= 1
        }
    }
}

fn drain(mut w: Wide) {
    for w.depth > 0 {
        w.pop()
    }
}

fn main() {
    mut w := Wide{a: 0, b: 0, c: 0, d: 0, e: 0, depth: 3}
    drain(mut w)
    print("{w.a} {w.e} {w.depth}")
}
"#,
    )
    .expect("write wide_stack main.den");
    let out = denim_cmd()
        .current_dir(&pkg)
        .args(["run", "."])
        .output()
        .expect("denim run wide_stack");
    assert!(
        out.status.success() && String::from_utf8_lossy(&out.stdout).trim() == "1 5 0",
        "expected loop over 6th field of Wide to prove termination and run:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn field_rules_of_elements_are_known_when_read() {
    let src =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/run/elem_field_rules_known.den");
    let out = denim_cmd()
        .env("DENIM_STRICT_CERTIFY", "1")
        .arg("check")
        .arg(&src)
        .output()
        .expect("denim check elem_field_rules_known");
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success() && text.contains(" 0 run at runtime"),
        "{text}{}",
        String::from_utf8_lossy(&out.stderr)
    );
}
