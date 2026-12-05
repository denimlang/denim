//! End-to-end and sanitizer-checked tests for M5b (`CNT-02`, `CNT-03`, `CNT-04`, `CNT-06`,
//! `CNT-08`, `CNT-09`, and the exit test `tests/run/m5b_contracts.pk`).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

static SEQ: AtomicUsize = AtomicUsize::new(0);

fn temp_dir(tag: &str) -> PathBuf {
    let seq = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("proto-m5b-{tag}-{}-{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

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

#[test]
fn m5b_exit_test_contracts_both_runs_and_sanitizers() {
    let dir = temp_dir("exit-test");
    let src = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/run/m5b_contracts.pk");
    let (san_bin, build_out) = compile_with_sanitizers(&src, &dir, "m5b_contracts");
    assert!(
        build_out.contains("7 checks, 5 proved, 2 run at runtime"),
        "expected Percent, clamp promise, get req, and xs[i] all proved; got:\n{build_out}"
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
        stderr.contains("m5b_contracts.pk:28: trap: rule failed: hi >= lo (lo = 3, hi = 1)"),
        "unexpected trap output:\n{stderr}"
    );

    let _ = fs::remove_dir_all(&dir);
}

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
    assert!(ok_run.status.success(), "{}", String::from_utf8_lossy(&ok_run.stderr));
    assert_eq!(String::from_utf8_lossy(&ok_run.stdout), "5,6,1\n");

    // Pass 16 arguments so `n = 17` exceeds `CodeLen` (`0..=15`) -> runtime trap!
    let args16: Vec<&str> = vec!["x"; 16];
    let bad_run = Command::new(&san_bin).args(&args16).output().expect("run elem bad");
    assert_eq!(bad_run.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&bad_run.stderr);
    assert!(
        stderr.contains("rule failed:") && stderr.contains("elem = 17"),
        "expected element rule trap with elem = 17, got:\n{stderr}"
    );

    let _ = fs::remove_dir_all(&dir);
}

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
    assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
    assert_eq!(String::from_utf8_lossy(&run.stdout), "true,2,20,-1\n");

    let _ = fs::remove_dir_all(&dir);
}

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
    assert!(chk.status.success(), "{}", String::from_utf8_lossy(&chk.stderr));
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
    let run_ok = Command::new(&san_bin).arg("a").output().expect("run top ok");
    assert!(run_ok.status.success(), "{}", String::from_utf8_lossy(&run_ok.stderr));
    assert_eq!(String::from_utf8_lossy(&run_ok.stdout), "6\n1\n");

    let _ = fs::remove_dir_all(&dir);
}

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
    // Construction + `push_val` exit = 2 checks walking a list (`set_tag` does NOT walk!).
    assert!(
        build_out.contains("(2 walk a list)"),
        "expected `(2 walk a list)` in build output:\n{build_out}"
    );

    // 0 args -> pushes 9 after [1, 5] -> sorted, succeeds!
    let ok = Command::new(&san_bin).output().expect("run sorted ok");
    assert!(ok.status.success(), "{}", String::from_utf8_lossy(&ok.stderr));
    assert_eq!(String::from_utf8_lossy(&ok.stdout), "7,3\n");

    // 6 args -> n = 7 -> pushes 3 after [1, 5] -> pub method exit traps!
    let args6: Vec<&str> = vec!["a"; 6];
    let bad = Command::new(&san_bin).args(&args6).output().expect("run sorted bad");
    assert_eq!(bad.status.code(), Some(1));
    let err = String::from_utf8_lossy(&bad.stderr);
    assert!(
        err.contains("trap: rule failed: is_sorted(items)"),
        "expected pub method exit invariant trap, got:\n{err}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn m5b_cnt08_pub_fn_requirement_error_and_proto_fix_never_applies() {
    let dir = temp_dir("cnt08-fix");
    let src = dir.join("first.pk");
    let orig = "pub fn first(xs: []int) -> int { return xs[0] }\nfn main() { print(\"{first([1])}\") }\n";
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
    assert_eq!(ta_run.status.code(), Some(1), "expected runtime bounds trap");

    let _ = fs::remove_dir_all(&dir);
}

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
    assert!(!bad.status.success(), "expected read-only rule-named field rejection");
    let stderr = String::from_utf8_lossy(&bad.stderr);
    assert!(
        stderr.contains("read-only outside its package"),
        "expected read-only outside package error, got:\n{stderr}"
    );
    let _ = fs::remove_dir_all(&dir);
}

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
    assert!(run.status.success(), "normal build should erase struct test assert:\n{}", String::from_utf8_lossy(&run.stderr));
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
