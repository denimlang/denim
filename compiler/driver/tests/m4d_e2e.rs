//! End-to-end tests for M4d inferred error sets (`TYP-14`), `?` wrapping (`EXP-10`), and `test` blocks (`CNT-12`).

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

static SEQ: AtomicUsize = AtomicUsize::new(0);

fn clang_available() -> bool {
    Command::new("clang")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

fn temp_dir(tag: &str) -> PathBuf {
    let seq = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("proto-m4d-{tag}-{}-{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

#[test]
fn m4d_inferred_error_sets_merge_via_try_and_match_exhaustively() {
    if !clang_available() {
        return;
    }
    let dir = temp_dir("errset-merge");
    let src_path = dir.join("errset.pk");
    fs::write(
        &src_path,
        "\
enum E1 { Bad }
enum E2 { Missing }
enum E3 { Timeout(ms: int) }

fn step1(x: int) -> Result[int, _] {
    if x == 0 { return Err(E1.Bad) }
    if x < 0 { return Err(E2.Missing) }
    return Ok(x)
}

fn step2(x: int) -> Result[int, _] {
    v := step1(x)?
    if v > 100 { return Err(E3.Timeout(v)) }
    return Ok(v * 2)
}

fn classify(x: int) -> string {
    return switch step2(x) {
        case Ok(n): \"ok:{n}\"
        case Err(E1.Bad): \"e1\"
        case Err(E2.Missing): \"e2\"
        case Err(E3.Timeout(ms)): \"e3:{ms}\"
    }
}

fn main() {
    print(\"{classify(5)} {classify(0)} {classify(-1)} {classify(200)}\")
}
",
    )
    .expect("write errset.pk");

    let run = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["run", src_path.to_str().unwrap()])
        .env("PROTO_CACHE_DIR", dir.join("cache"))
        .output()
        .expect("proto run");
    let _ = fs::remove_dir_all(&dir);
    assert!(
        run.status.success(),
        "proto run failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&run.stdout).trim(),
        "ok:10 e1 e2 e3:200"
    );
}

#[test]
fn m4d_main_inferred_err_prints_enum_name_and_never_fails_hint() {
    if !clang_available() {
        return;
    }
    let dir = temp_dir("main-err-hint");

    // 1. main() -> Result[void, _] prints `error: fs.Error.NotFound` on Err and exits 1.
    let err_pk = dir.join("main_err.pk");
    fs::write(
        &err_pk,
        "\
use std.fs
use std.fake

fn main() -> Result[void, _] {
    mut disk := fake.Disk.new()
    disk.add(\"a.txt\", \"hi\")
    with Fs(disk.fs()) {
        _ := fs.read(\"missing.txt\")?
    }
    return Ok()
}
",
    )
    .expect("write main_err.pk");
    let run = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["run", err_pk.to_str().unwrap()])
        .env("PROTO_CACHE_DIR", dir.join("cache"))
        .output()
        .expect("proto run main_err");
    assert_eq!(run.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&run.stderr).contains("error: fs.Error.NotFound"),
        "expected fs.Error.NotFound on stderr, got:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );

    // 2. Body that never fails compiles and emits the non-blocking hint.
    let hint_pk = dir.join("never_fails.pk");
    fs::write(
        &hint_pk,
        "\
fn load() -> Result[int, _] {
    return Ok(7)
}
fn main() {
    print(\"{load() or 0}\")
}
",
    )
    .expect("write never_fails.pk");
    let check = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["check", hint_pk.to_str().unwrap()])
        .output()
        .expect("proto check never_fails");
    assert!(
        check.status.success(),
        "never-failing Result[int, _] must still compile:\n{}",
        String::from_utf8_lossy(&check.stderr)
    );
    let stderr = String::from_utf8_lossy(&check.stderr);
    assert!(
        stderr.contains("`load` never fails; return `int`"),
        "expected never-fails hint, got:\n{stderr}"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn m4d_try_wraps_single_error_and_inferred_set_into_written_enum() {
    if !clang_available() {
        return;
    }
    let dir = temp_dir("try-wrap");
    let src_path = dir.join("wrap.pk");
    fs::write(
        &src_path,
        "\
use std.fs
use std.fake

enum E1 { Bad }
enum E2 { Missing(code: int) }

enum AppErr {
    One(err: E1)
    Two(err: E2)
    Disk(err: fs.Error)
}

fn inner(x: int) -> Result[int, _] {
    if x == 0 { return Err(E1.Bad) }
    if x < 0 { return Err(E2.Missing(-x)) }
    return Ok(x)
}

pub fn wrap_set(x: int) -> Result[int, AppErr] {
    return Ok(inner(x)?)
}

pub fn wrap_single(path: string) -> Result[string, AppErr] {
    return Ok(fs.read(path)?)
}

fn show(r: Result[int, AppErr]) -> string {
    return switch r {
        case Ok(v): \"ok:{v}\"
        case Err(AppErr.One(E1.Bad)): \"one\"
        case Err(AppErr.Two(E2.Missing(c))): \"two:{c}\"
        case Err(AppErr.Disk(_)): \"disk\"
    }
}

fn main() {
    mut d := fake.Disk.new()
    d.add(\"x.txt\", \"yes\")
    mut disk_res := \"\"
    with Fs(d.fs()) {
        disk_res = switch wrap_single(\"nope.txt\") {
            case Ok(s): s
            case Err(AppErr.Disk(fs.Error.NotFound)): \"notfound\"
            default: \"other\"
        }
    }
    print(\"{show(wrap_set(5))} {show(wrap_set(0))} {show(wrap_set(-9))} {disk_res}\")
}
",
    )
    .expect("write wrap.pk");

    let run = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["run", src_path.to_str().unwrap()])
        .env("PROTO_CACHE_DIR", dir.join("cache"))
        .output()
        .expect("proto run wrap");
    let _ = fs::remove_dir_all(&dir);
    assert!(
        run.status.success(),
        "proto run failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&run.stdout).trim(),
        "ok:5 one two:9 notfound"
    );
}

const TEST_SUITE_SRC: &str = "\
use std.fs
use std.fake

enum E1 { Bad }

fn fail_if(b: bool) -> Result[int, E1] {
    if b { return Err(E1.Bad) }
    return Ok(42)
}

test \"passes silently\" {
    print(\"secret-pass-stdout\")
    mut d := fake.Disk.new()
    d.add(\"k.txt\", \"val\")
    with Fs(d.fs()) {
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
    let src_path = dir.join("suite.pk");
    fs::write(&src_path, TEST_SUITE_SRC).expect("write suite.pk");

    // 1. proto check succeeds even though `std.fs` and `std.fake` are used only in test blocks.
    let chk = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["check", src_path.to_str().unwrap()])
        .output()
        .expect("proto check");
    assert!(
        chk.status.success(),
        "proto check must allow test-only imports:\n{}",
        String::from_utf8_lossy(&chk.stderr)
    );

    // 2. proto run ignores test blocks (including failing ones) and runs main().
    let run = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["run", src_path.to_str().unwrap()])
        .env("PROTO_CACHE_DIR", dir.join("cache"))
        .output()
        .expect("proto run");
    assert!(
        run.status.success(),
        "proto run failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "main-ran");

    // 3. proto test with substring filter runs only the passing test and hides its stdout.
    let filtered = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["test", src_path.to_str().unwrap(), "passes"])
        .output()
        .expect("proto test filtered");
    let f_out = String::from_utf8_lossy(&filtered.stdout);
    assert!(
        filtered.status.success(),
        "filtered proto test failed:\nstdout:\n{f_out}\nstderr:\n{}",
        String::from_utf8_lossy(&filtered.stderr)
    );
    assert!(f_out.contains("ok   passes silently"), "got:\n{f_out}");
    assert!(f_out.contains("1 passed, 0 failed"), "got:\n{f_out}");
    assert!(
        !f_out.contains("secret-pass-stdout"),
        "passing test stdout must stay hidden:\n{f_out}"
    );

    // 4. proto test (all) shows stdout + stderr + exact Err line (line 25) ONLY on failure.
    let all = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["test", src_path.to_str().unwrap()])
        .output()
        .expect("proto test all");
    let _ = fs::remove_dir_all(&dir);
    assert_eq!(all.status.code(), Some(1));
    let a_out = String::from_utf8_lossy(&all.stdout);
    assert!(a_out.contains("ok   passes silently"), "got:\n{a_out}");
    assert!(a_out.contains("FAIL fails via try"), "got:\n{a_out}");
    assert!(a_out.contains("FAIL fails via assert"), "got:\n{a_out}");
    assert!(a_out.contains("1 passed, 2 failed"), "got:\n{a_out}");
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
    fs::create_dir_all(&mock_dir).expect("mkdir mock");
    fs::create_dir_all(&app_dir).expect("mkdir app");

    fs::write(
        mock_dir.join("package.toml"),
        "[package]\nname = \"mock\"\nversion = \"0.1.0\"\n",
    )
    .expect("write mock package.toml");
    fs::write(
        mock_dir.join("lib.pk"),
        "pub fn magic() -> int {\n    return 99\n}\n",
    )
    .expect("write mock/lib.pk");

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
        app_dir.join("main.pk"),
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
    .expect("write app/main.pk");

    // proto run succeeds (test-only `use mock` is allowed and not unused).
    let run = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["run", app_dir.to_str().unwrap()])
        .env("PROTO_CACHE_DIR", dir.join("cache"))
        .output()
        .expect("proto run app");
    assert!(
        run.status.success(),
        "proto run failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "app-ok");

    // proto test succeeds using `[test-deps]`.
    let tst = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["test", app_dir.to_str().unwrap()])
        .output()
        .expect("proto test app");
    assert!(
        tst.status.success(),
        "proto test failed:\nstdout:\n{}\nstderr:\n{}",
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
        app_dir.join("main.pk"),
        "\
use mock

fn main() {
    print(\"{mock.magic()}\")
}
",
    )
    .expect("overwrite app/main.pk");

    let chk_bad = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["check", app_dir.to_str().unwrap()])
        .output()
        .expect("proto check bad");
    assert!(!chk_bad.status.success(), "expected check failure");
    let chk_err = String::from_utf8_lossy(&chk_bad.stderr);
    assert!(
        chk_err.contains("only be used inside `test` blocks"),
        "expected test-deps error in check, got:\n{chk_err}"
    );

    let tst_bad = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["test", app_dir.to_str().unwrap()])
        .output()
        .expect("proto test bad");
    let _ = fs::remove_dir_all(&dir);
    assert!(!tst_bad.status.success(), "expected test failure");
    let tst_err = String::from_utf8_lossy(&tst_bad.stderr);
    assert!(
        tst_err.contains("only be used inside `test` blocks"),
        "expected test-deps error in test, got:\n{tst_err}"
    );
}

fn compile_and_run_sanitized(dir: &std::path::Path, src: &str, is_test: bool) -> String {
    let checked = proto_sema::check_workspace_with_options(
        src,
        &[proto_sema::PackageInput {
            name: None,
            is_root: true,
            allowed: proto_sema::AllowedCaps::all(),
            dep_alias: None,
            dep_path: None,
            manifest_path: None,
            dep_line: None,
            deps: std::collections::HashMap::new(),
            test_deps: std::collections::HashMap::new(),
            files: vec![proto_syntax::parse(src).file],
        }],
        proto_sema::WorkspaceOptions {
            oom_error: false,
            is_test_build: is_test,
        },
    );
    assert!(
        checked.errors.is_empty(),
        "sema errors: {:?}",
        checked.errors
    );
    let mut mir = proto_mir::lower("m4d_errors_and_tests.pk", src, &checked.module);
    let check_errs = proto_check::check_module(src, &mut mir);
    assert!(check_errs.is_empty(), "check errors: {check_errs:?}");
    let _ = proto_prove::prove_module(&mut mir);
    proto_lower::lower_module(
        &mut mir,
        proto_lower::LowerOptions {
            is_test_build: is_test,
        },
    );
    mir.test_harness = is_test;
    let c_code = proto_cgen::emit_c(&mir);

    let tag = if is_test { "test" } else { "main" };
    let c_path = dir.join(format!("m4d_{tag}.c"));
    let bin_path = dir.join(format!("m4d_{tag}"));
    fs::write(&c_path, &c_code).expect("write c");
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
            "-DPROTO_CHECK_LEAKS",
        ])
        .arg(&c_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .expect("clang");
    assert!(
        cc.status.success(),
        "clang ({tag}) failed:\n{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let mut exec = Command::new(&bin_path);
    if is_test {
        exec.arg("0");
    }
    let out = exec.output().expect("exec");
    assert!(
        out.status.success(),
        "sanitized run ({tag}) failed:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

#[test]
fn m4d_exit_test_runs_with_proto_test_proto_run_and_sanitizers() {
    if !clang_available() {
        return;
    }
    let exit_pk = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/run/m4d_errors_and_tests.pk");
    assert!(exit_pk.is_file(), "missing {}", exit_pk.display());
    let dir = temp_dir("exit-san");

    // 1. Run via `proto test`.
    let tst = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["test", exit_pk.to_str().unwrap()])
        .output()
        .expect("proto test exit");
    let tst_out = String::from_utf8_lossy(&tst.stdout);
    assert!(
        tst.status.success(),
        "proto test failed:\nstdout:\n{tst_out}\nstderr:\n{}",
        String::from_utf8_lossy(&tst.stderr)
    );
    assert!(tst_out.contains("ok   wraps and matches"), "got:\n{tst_out}");
    assert!(tst_out.contains("1 passed, 0 failed"), "got:\n{tst_out}");

    // 2. Run via `proto run`.
    let run = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["run", exit_pk.to_str().unwrap()])
        .env("PROTO_CACHE_DIR", dir.join("cache"))
        .output()
        .expect("proto run exit");
    assert!(
        run.status.success(),
        "proto run failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "ok=5 one two");

    // 3. Compile & run both normal binary and test harness binary under ASan/UBSan + leak check.
    let src = fs::read_to_string(&exit_pk).expect("read m4d_errors_and_tests.pk");
    let main_out = compile_and_run_sanitized(&dir, &src, false);
    assert_eq!(main_out, "ok=5 one two");
    let _ = compile_and_run_sanitized(&dir, &src, true);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn m4d_return_result_directly_from_inferred_error_set_fn() {
    if !clang_available() {
        return;
    }
    let dir = temp_dir("return-result-inferred");
    let src = "\
use std.fake
use std.fs

enum E1 { Empty }
enum E2 { BadInput }

fn load_only() -> Result[string, _] {
    return fs.read(\"a.txt\")
}

fn load_merged(kind: int) -> Result[string, _] {
    if kind == 0 { return Err(E1.Empty) }
    if kind == 1 { return fs.read(\"missing.txt\") }
    if kind == 2 { return load_only() }
    return Err(E2.BadInput)
}

fn save_only() -> Result[void, _] {
    return fs.write(\"b.txt\", \"saved\")
}

fn describe(kind: int) -> string {
    return switch load_merged(kind) {
        case Ok(s): \"ok:{s}\"
        case Err(E1.Empty): \"empty\"
        case Err(E2.BadInput): \"bad\"
        case Err(fs.Error.NotFound): \"notfound\"
        case Err(fs.Error.PermissionDenied): \"denied\"
        case Err(fs.Error.Io): \"io\"
    }
}

fn main() {
    mut d := fake.Disk.new()
    d.add(\"a.txt\", \"hello\")
    with Fs(d.fs()) {
        _ := save_only()
        b := fs.read(\"b.txt\") or \"err\"
        print(\"{describe(0)} {describe(1)} {describe(2)} {describe(3)} {b}\")
    }
}
";
    let out = compile_and_run_sanitized(&dir, src, false);
    let _ = fs::remove_dir_all(&dir);
    assert_eq!(out, "empty notfound ok:hello bad saved");
}
