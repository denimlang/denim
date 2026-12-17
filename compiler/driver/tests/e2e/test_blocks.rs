//! `test` blocks and `denim test`: filtering, test-only dependencies, exit test.

use crate::common::{clang_available, compile_and_run_sanitized, temp_dir};
use std::fs;
use std::path::PathBuf;

const TEST_SUITE_SRC: &str = "\
use std.fs
use std.sim

enum E1 { Bad }

fn fail_if(b: bool) -> Result[int, E1] {
    if b { return Err(E1.Bad) }
    return Ok(42)
}

test \"passes silently\" {
    print(\"secret-pass-stdout\")
    mut d := sim.Disk.new()
    d.add(\"k.txt\", \"val\")
    with Fs = d.fs() {
        s := fs.read(\"k.txt\")?
        assert(s == \"val\")
    }
    v := fail_if(false)?
    assert(v == 42)
}

test \"fails via try\" {
    print(\"fail-stdout-marker\")
    _ := fail_if(true)?
}

test \"fails via assert\" {
    test assert(1 == 2)
}

fn main() {
    print(\"main-ran\")
}
";

#[test]
fn m4d_test_blocks_filter_capture_err_line_and_ignore_in_run() {
    if !clang_available() {
        return;
    }
    let dir = temp_dir("test-blocks");
    let src_path = dir.join("suite.den");
    fs::write(&src_path, TEST_SUITE_SRC).expect("write suite.den");

    // 1. denim check succeeds even though `std.fs` and `std.sim` are used only in test blocks.
    let chk = crate::common::denim_cmd()
        .args(["check", src_path.to_str().unwrap()])
        .output()
        .expect("denim check");
    assert!(
        chk.status.success(),
        "denim check must allow test-only imports:\n{}",
        String::from_utf8_lossy(&chk.stderr)
    );

    // 2. denim run ignores test blocks (including failing ones) and runs main().
    let run = crate::common::denim_cmd()
        .args(["run", src_path.to_str().unwrap()])
        .env("DENIM_CACHE_DIR", dir.join("cache"))
        .output()
        .expect("denim run");
    assert!(
        run.status.success(),
        "denim run failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "main-ran");

    // 3. denim test with substring filter runs only the passing test and hides its stdout.
    let filtered = crate::common::denim_cmd()
        .args(["test", src_path.to_str().unwrap(), "passes"])
        .output()
        .expect("denim test filtered");
    let f_out = String::from_utf8_lossy(&filtered.stdout);
    assert!(
        filtered.status.success(),
        "filtered denim test failed:\nstdout:\n{f_out}\nstderr:\n{}",
        String::from_utf8_lossy(&filtered.stderr)
    );
    assert!(f_out.contains("ok   passes silently"), "got:\n{f_out}");
    assert!(f_out.contains("1 passed, 0 failed"), "got:\n{f_out}");
    assert!(
        !f_out.contains("secret-pass-stdout"),
        "passing test stdout must stay hidden:\n{f_out}"
    );

    // 4. denim test (all) shows stdout + stderr + exact Err line (line 25) ONLY on failure.
    let all = crate::common::denim_cmd()
        .args(["test", src_path.to_str().unwrap()])
        .output()
        .expect("denim test all");
    assert_eq!(all.status.code(), Some(1));
    let a_out = String::from_utf8_lossy(&all.stdout);
    assert!(a_out.contains("ok   passes silently"), "got:\n{a_out}");
    assert!(a_out.contains("FAIL fails via try"), "got:\n{a_out}");
    assert!(a_out.contains("TRAP fails via assert"), "got:\n{a_out}");
    assert!(
        a_out.contains("1 passed, 1 failed, 1 trapped"),
        "got:\n{a_out}"
    );
    assert!(
        !a_out.contains("secret-pass-stdout"),
        "passing test stdout leaked:\n{a_out}"
    );
    assert!(
        a_out.contains("fail-stdout-marker"),
        "failing test stdout missing:\n{a_out}"
    );
    assert!(
        a_out.contains("failed at ") && a_out.contains(":25"),
        "expected failing Err line 25, got:\n{a_out}"
    );
    assert!(
        a_out.contains("error: E1.Bad"),
        "expected E1.Bad on failing test, got:\n{a_out}"
    );
}

#[test]
fn m4d_test_deps_available_only_in_test_blocks() {
    if !clang_available() {
        return;
    }
    let dir = temp_dir("test-deps");
    let mock_dir = dir.join("mock");
    let app_dir = dir.join("app");
    fs::create_dir_all(mock_dir.join("src")).expect("mkdir mock/src");
    fs::create_dir_all(app_dir.join("src")).expect("mkdir app/src");

    fs::write(
        mock_dir.join("package.toml"),
        "[package]\nname = \"mock\"\nversion = \"0.1.0\"\n",
    )
    .expect("write mock package.toml");
    fs::write(
        mock_dir.join("src/lib.den"),
        "pub fn magic() -> int {\n    return 99\n}\n",
    )
    .expect("write mock/lib.den");

    fs::write(
        app_dir.join("package.toml"),
        "\
[package]
name = \"app\"
version = \"0.1.0\"

[test-deps]
mock = { path = \"../mock\" }
",
    )
    .expect("write app package.toml");
    fs::write(
        app_dir.join("src/main.den"),
        "\
use mock

test \"uses test dep\" {
    assert(mock.magic() == 99)
}

fn main() {
    print(\"app-ok\")
}
",
    )
    .expect("write app/src/main.den");

    // denim run succeeds (test-only `use mock` is allowed and not unused).
    let run = crate::common::denim_cmd()
        .args(["run", app_dir.to_str().unwrap()])
        .env("DENIM_CACHE_DIR", dir.join("cache"))
        .output()
        .expect("denim run app");
    assert!(
        run.status.success(),
        "denim run failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "app-ok");

    // denim test succeeds using `[test-deps]`.
    let tst = crate::common::denim_cmd()
        .args(["test", app_dir.to_str().unwrap()])
        .output()
        .expect("denim test app");
    assert!(
        tst.status.success(),
        "denim test failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&tst.stdout),
        String::from_utf8_lossy(&tst.stderr)
    );
    assert!(
        String::from_utf8_lossy(&tst.stdout).contains("1 passed, 0 failed"),
        "got:\n{}",
        String::from_utf8_lossy(&tst.stdout)
    );

    // Using a `[test-deps]` package inside non-test code must be rejected in BOTH check and test.
    fs::write(
        app_dir.join("src/main.den"),
        "\
use mock

fn main() {
    print(\"{mock.magic()}\")
}
",
    )
    .expect("overwrite app/src/main.den");

    let chk_bad = crate::common::denim_cmd()
        .args(["check", app_dir.to_str().unwrap()])
        .output()
        .expect("denim check bad");
    assert!(!chk_bad.status.success(), "expected check failure");
    let chk_err = String::from_utf8_lossy(&chk_bad.stderr);
    assert!(
        chk_err.contains("only be used inside `test` blocks"),
        "expected test-deps error in check, got:\n{chk_err}"
    );

    let tst_bad = crate::common::denim_cmd()
        .args(["test", app_dir.to_str().unwrap()])
        .output()
        .expect("denim test bad");
    assert!(!tst_bad.status.success(), "expected test failure");
    let tst_err = String::from_utf8_lossy(&tst_bad.stderr);
    assert!(
        tst_err.contains("only be used inside `test` blocks"),
        "expected test-deps error in test, got:\n{tst_err}"
    );
}

#[test]
fn m4d_exit_test_runs_with_denim_test_denim_run_and_sanitizers() {
    if !clang_available() {
        return;
    }
    let exit_pk =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../tests/run/m4d_errors_and_tests.den");
    assert!(exit_pk.is_file(), "missing {}", exit_pk.display());
    let dir = temp_dir("exit-san");

    // 1. Run via `denim test`.
    let tst = crate::common::denim_cmd()
        .args(["test", exit_pk.to_str().unwrap()])
        .output()
        .expect("denim test exit");
    let tst_out = String::from_utf8_lossy(&tst.stdout);
    assert!(
        tst.status.success(),
        "denim test failed:\nstdout:\n{tst_out}\nstderr:\n{}",
        String::from_utf8_lossy(&tst.stderr)
    );
    assert!(
        tst_out.contains("ok   wraps and matches"),
        "got:\n{tst_out}"
    );
    assert!(tst_out.contains("1 passed, 0 failed"), "got:\n{tst_out}");

    // 2. Run via `denim run`.
    let run = crate::common::denim_cmd()
        .args(["run", exit_pk.to_str().unwrap()])
        .env("DENIM_CACHE_DIR", dir.join("cache"))
        .output()
        .expect("denim run exit");
    assert!(
        run.status.success(),
        "denim run failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "ok=5 one two");

    // 3. Compile & run both normal binary and test harness binary under ASan/UBSan + leak check.
    let src = fs::read_to_string(&exit_pk).expect("read m4d_errors_and_tests.den");
    let main_out = compile_and_run_sanitized(&dir, &src, false);
    assert_eq!(main_out, "ok=5 one two");
    let _ = compile_and_run_sanitized(&dir, &src, true);
}

#[test]
fn denim_test_honours_unproved_error_in_manifest() {
    let dir = temp_dir("test_unproved_error");
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::write(
        dir.join("package.toml"),
        "[package]\nname = \"p4_parser\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n",
    )
    .unwrap();
    fs::write(
        dir.join("src/main.den"),
        "\
pub fn parse_digits(s: []u8) -> int in 0..=999999999 {
    assert(s.len <= 10)
    mut n := 0
    for i in 0..s.len {
        c := s[i]
        if c < '0' || c > '9' {
            return 0
        }
        d := int(c - '0')
        n = n * 10 + d
    }
    return n
}
fn main() {
    a := \"407\"
    assert(a.len <= 10)
    print(\"v={parse_digits(a)}\")
}
test \"nine digits\" {
    s := \"999999999\"
    assert(s.len <= 10)
    n := parse_digits(s)
    test assert(n == 999999999)
}
",
    )
    .unwrap();
    let out = crate::common::denim_cmd()
        .args(["test", dir.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        !out.status.success(),
        "denim test must reject unproved checks under unproved = \"error\"; stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("unproved = \"error\""),
        "stderr:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );

    // Positive control: a proved package with `test assert(...)` still passes `denim test`.
    let ok_dir = temp_dir("test_unproved_error_ok");
    fs::create_dir_all(ok_dir.join("src")).unwrap();
    fs::write(
        ok_dir.join("package.toml"),
        "[package]\nname = \"proved_ok\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n",
    )
    .unwrap();
    fs::write(
        ok_dir.join("src/main.den"),
        "fn add1(x: int in 0..=10) -> int in 1..=11 { return x + 1 }\nfn main() { print(\"{add1(5)}\") }\ntest \"add1 ok\" { test assert(add1(5) == 6) }\n",
    )
    .unwrap();
    let ok_out = crate::common::denim_cmd()
        .args(["test", ok_dir.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        ok_out.status.success(),
        "proved package with test assert failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&ok_out.stdout),
        String::from_utf8_lossy(&ok_out.stderr)
    );
    assert!(String::from_utf8_lossy(&ok_out.stdout).contains("1 passed, 0 failed"));
}

#[test]
fn test_assert_reads_do_not_make_local_a_ghost() {
    let dir = temp_dir("test_assert_non_ghost");
    let pkg = dir.join("vm_pkg");
    fs::create_dir_all(pkg.join("src")).expect("mkdir src");
    fs::write(
        pkg.join("package.toml"),
        "[package]\nname = \"vm_pkg\"\nversion = \"0.1.0\"\n",
    )
    .expect("write package.toml");
    fs::write(
        pkg.join("src/main.den"),
        r#"enum VmErr {
    BadOp
}

struct Vm {
    steps: int
}

impl Vm {
    fn exec(mut self, code: int) -> Result[int, VmErr] {
        self.steps += 1
        if code < 0 {
            return Err(VmErr.BadOp)
        }
        return code + self.steps
    }
}

fn main() {
    mut vm := Vm{steps: 0}
    r := vm.exec(1) or 0
    print("{r}")
}

test "impure call result read only by test assert" {
    mut vm := Vm{steps: 0}
    r := vm.exec(-1)
    test assert(r.is_err())
}
"#,
    )
    .expect("write main.den");

    let out = crate::common::denim_cmd()
        .args(["test", pkg.to_str().unwrap()])
        .output()
        .expect("denim test vm_pkg");
    assert!(
        out.status.success(),
        "expected test assert local not to be rejected as an impure ghost:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        String::from_utf8_lossy(&out.stdout).contains("1 passed, 0 failed"),
        "unexpected test output:\n{}",
        String::from_utf8_lossy(&out.stdout)
    );

    // Non-test `denim build` + sanitizer run on a regular function whose local is read only by
    // `test assert` must also build cleanly (C11 `-Werror`) without classifying it as a ghost.
    let fn_ta_path = dir.join("fn_test_assert_non_ghost.den");
    fs::write(
        &fn_ta_path,
        r#"enum VmErr { BadOp }
struct Vm { steps: int }
impl Vm {
    fn exec(mut self, code: int) -> Result[int, VmErr] {
        self.steps += 1
        if code < 0 { return Err(VmErr.BadOp) }
        return code + self.steps
    }
}

fn run_step(mut vm: Vm) -> int {
    r := vm.exec(-1)
    test assert(r.is_err())
    return vm.steps
}

fn main() {
    mut vm := Vm{steps: 0}
    steps := run_step(mut vm)
    print("{steps}")
}
"#,
    )
    .expect("write fn_test_assert_non_ghost.den");
    let (_, run_fn, san_fn) =
        crate::common::build_emit_and_run_san(&fn_ta_path, dir.path(), "fn_test_assert_non_ghost");
    assert!(
        run_fn.status.success() && san_fn.status.success(),
        "expected non-test build with test assert to succeed:\n{}\n{}",
        String::from_utf8_lossy(&run_fn.stderr),
        String::from_utf8_lossy(&san_fn.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&san_fn.stdout).trim(), "1");

    // Plain `assert` reading an impure call result MUST still be rejected as an impure ghost.
    let bad_plain_assert = dir.join("plain_assert_impure_ghost.den");
    fs::write(
        &bad_plain_assert,
        r#"enum VmErr { BadOp }
struct Vm { steps: int }
impl Vm {
    fn exec(mut self, code: int) -> Result[int, VmErr] {
        self.steps += 1
        if code < 0 { return Err(VmErr.BadOp) }
        return code + self.steps
    }
}

fn run_bad(mut vm: Vm) -> int {
    r := vm.exec(-1)
    assert(r.is_err())
    return vm.steps
}

fn main() {
    mut vm := Vm{steps: 0}
    steps := run_bad(mut vm)
    print("{steps}")
}
"#,
    )
    .expect("write plain_assert_impure_ghost.den");
    let bad_out = crate::common::denim_cmd()
        .args(["check", bad_plain_assert.to_str().unwrap()])
        .output()
        .expect("check plain_assert_impure_ghost");
    let bad_stderr = String::from_utf8_lossy(&bad_out.stderr);
    assert!(
        !bad_out.status.success() && bad_stderr.contains("ghost variable"),
        "expected plain assert on impure call to remain a ghost error, got:\n{bad_stderr}"
    );
}

#[test]
fn test_assert_option_cmp_keeps_prior_facts_without_assuming_cond() {
    let dir = temp_dir("test_assert_opt_cmp_facts");

    // 1. Positive: `test assert(opt(x) == 1)` inside `for x in xs` and after `if xs.len != 2`
    //    must keep all earlier facts under `unproved = "error"` and `DENIM_STRICT_CERTIFY=1`.
    let ok_pkg = dir.join("ok_pkg");
    fs::create_dir_all(ok_pkg.join("src")).expect("mkdir ok_pkg");
    fs::write(
        ok_pkg.join("package.toml"),
        "[package]\nname = \"ok_pkg\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n",
    )
    .expect("write ok package.toml");
    fs::write(
        ok_pkg.join("src/main.den"),
        r#"fn opt(v: int) -> Option[int] {
    if v > 0 {
        return v
    }
    return None
}

fn loop_check(xs: []int) {
    for x in xs {
        test assert(opt(x) == 1)
    }
}

fn guard_check(xs: []int) -> int {
    if xs.len != 2 {
        return 0
    }
    test assert(opt(xs[0]) == 1)
    return xs[1]
}

fn main() {
    xs := [..]int{1, 1}
    loop_check(xs[..])
    print("{guard_check(xs[..])}")
}

test "opt cmp keeps prior facts" {
    xs := [..]int{1, 1}
    for x in xs {
        test assert(opt(x) == 1)
    }
    if xs.len != 2 {
        return
    }
    test assert(opt(xs[0]) == 1)
    v := xs[1]
    test assert(v == 1)
}
"#,
    )
    .expect("write ok main.den");
    let ok_test = crate::common::denim_cmd()
        .args(["test", ok_pkg.to_str().unwrap()])
        .output()
        .expect("denim test ok_pkg");
    assert!(
        ok_test.status.success(),
        "expected test assert with Option == T to keep prior facts:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&ok_test.stdout),
        String::from_utf8_lossy(&ok_test.stderr)
    );

    // 2. Reject: a plain `test assert` condition is still NEVER assumed afterwards.
    let bad_plain = dir.join("bad_plain");
    fs::create_dir_all(bad_plain.join("src")).expect("mkdir bad_plain");
    fs::write(
        bad_plain.join("package.toml"),
        "[package]\nname = \"bad_plain\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n",
    )
    .expect("write bad_plain package.toml");
    fs::write(
        bad_plain.join("src/main.den"),
        r#"use std.os

fn main() {
    x := os.args().len - 1
    test assert(x > 0)
    print("{10 / x}")
}
"#,
    )
    .expect("write bad_plain main.den");
    let bad_plain_out = crate::common::denim_cmd()
        .args(["check", bad_plain.to_str().unwrap()])
        .output()
        .expect("denim check bad_plain");
    assert!(
        !bad_plain_out.status.success()
            && String::from_utf8_lossy(&bad_plain_out.stderr).contains("unproved = \"error\""),
        "plain test assert condition must not be assumed afterwards, got:\n{}",
        String::from_utf8_lossy(&bad_plain_out.stderr)
    );

    // 3. Reject: multi-block `test assert(opt(x) == 1)` condition is STILL NEVER assumed afterwards.
    let bad_opt = dir.join("bad_opt");
    fs::create_dir_all(bad_opt.join("src")).expect("mkdir bad_opt");
    fs::write(
        bad_opt.join("package.toml"),
        "[package]\nname = \"bad_opt\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n",
    )
    .expect("write bad_opt package.toml");
    fs::write(
        bad_opt.join("src/main.den"),
        r#"use std.os

fn opt(v: int) -> Option[int] {
    if v > 0 {
        return v
    }
    return None
}

fn main() {
    xs := [..]int{10, 20}
    idx := os.args().len - 1
    test assert(opt(idx) == 1)
    print("{xs[idx]}")
}

test "opt test assert cond not assumed" {
    xs := [..]int{10, 20}
    idx := os.args().len - 1
    test assert(opt(idx) == 1)
    _ := xs[idx]
}
"#,
    )
    .expect("write bad_opt main.den");
    let bad_opt_out = crate::common::denim_cmd()
        .args(["test", bad_opt.to_str().unwrap()])
        .output()
        .expect("denim test bad_opt");
    assert!(
        !bad_opt_out.status.success()
            && String::from_utf8_lossy(&bad_opt_out.stderr).contains("unproved = \"error\""),
        "multi-block test assert(opt(x) == 1) condition must not be assumed afterwards, got:\n{}",
        String::from_utf8_lossy(&bad_opt_out.stderr)
    );

    // 4. Reject: `test assert(o == 1)` on an Option local does not assume `o` is Some afterwards.
    let bad_opt_local = dir.join("bad_opt_local");
    fs::create_dir_all(bad_opt_local.join("src")).expect("mkdir bad_opt_local");
    fs::write(
        bad_opt_local.join("package.toml"),
        "[package]\nname = \"bad_opt_local\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n",
    )
    .expect("write bad_opt_local package.toml");
    fs::write(
        bad_opt_local.join("src/main.den"),
        r#"use std.os

fn opt(v: int) -> Option[int] {
    if v > 0 {
        return v
    }
    return None
}

fn main() {
    o := opt(os.args().len - 1)
    test assert(o == 1)
    assert(o != None)
}
"#,
    )
    .expect("write bad_opt_local main.den");
    let bad_opt_local_out = crate::common::denim_cmd()
        .args(["check", bad_opt_local.to_str().unwrap()])
        .output()
        .expect("denim check bad_opt_local");
    assert!(
        !bad_opt_local_out.status.success()
            && String::from_utf8_lossy(&bad_opt_local_out.stderr).contains("unproved = \"error\""),
        "test assert(o == 1) must not assume o != None afterwards, got:\n{}",
        String::from_utf8_lossy(&bad_opt_local_out.stderr)
    );
}
