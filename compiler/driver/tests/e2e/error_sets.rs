//! Result error types: `main` returning `Err`, inferred error sets, and `?` wrapping.

use crate::common::{clang_available, compile_and_run_sanitized, temp_dir};
use std::fs;
use std::process::Command;

#[test]
fn m4a_main_result_err_prints_enum_name_to_stderr_and_exits_one() {
    if !clang_available() {
        return;
    }

    let dir = temp_dir("m4a-err");

    let src_path = dir.join("missing.den");
    let src = "\
use std.fs
use std.sim
fn main() -> Result[void, fs.Error] {
    mut disk := sim.Disk.new()
    disk.add(\"cfg.txt\", \"ok\")
    with Fs = disk.fs() {
        _ := fs.read(\"nope.txt\")?
    }
    return Ok()
}
";
    fs::write(&src_path, src).expect("write missing.den");

    let bin_path = dir.join("missing_bin");
    let build = crate::common::denim_cmd()
        .args([
            "build",
            src_path.to_str().unwrap(),
            "-o",
            bin_path.to_str().unwrap(),
        ])
        .output()
        .expect("denim build");
    assert!(
        build.status.success(),
        "denim build failed:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );

    let run = Command::new(&bin_path).output().expect("run binary");

    assert_eq!(run.status.code(), Some(1));
    assert_eq!(String::from_utf8_lossy(&run.stdout), "");
    assert_eq!(
        String::from_utf8_lossy(&run.stderr),
        "error: fs.Error.NotFound(path: \"nope.txt\")\n"
    );
}

#[test]
fn m4d_inferred_error_sets_merge_via_try_and_match_exhaustively() {
    if !clang_available() {
        return;
    }
    let dir = temp_dir("errset-merge");
    let src_path = dir.join("errset.den");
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
    .expect("write errset.den");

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
    let err_pk = dir.join("main_err.den");
    fs::write(
        &err_pk,
        "\
use std.fs
use std.sim

fn main() -> Result[void, _] {
    mut disk := sim.Disk.new()
    disk.add(\"a.txt\", \"hi\")
    with Fs = disk.fs() {
        _ := fs.read(\"missing.txt\")?
    }
    return Ok()
}
",
    )
    .expect("write main_err.den");
    let run = crate::common::denim_cmd()
        .args(["run", err_pk.to_str().unwrap()])
        .env("DENIM_CACHE_DIR", dir.join("cache"))
        .output()
        .expect("denim run main_err");
    assert_eq!(run.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&run.stderr).contains("error: fs.Error.NotFound"),
        "expected fs.Error.NotFound on stderr, got:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );

    // 2. Body that never fails compiles and emits the non-blocking hint.
    let hint_pk = dir.join("never_fails.den");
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
    .expect("write never_fails.den");
    let check = crate::common::denim_cmd()
        .args(["check", hint_pk.to_str().unwrap()])
        .output()
        .expect("denim check never_fails");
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
}

#[test]
fn m4d_try_wraps_single_error_and_inferred_set_into_written_enum() {
    if !clang_available() {
        return;
    }
    let dir = temp_dir("try-wrap");
    let src_path = dir.join("wrap.den");
    fs::write(
        &src_path,
        "\
use std.fs
use std.sim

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
    mut d := sim.Disk.new()
    d.add(\"x.txt\", \"yes\")
    mut disk_res := \"\"
    with Fs = d.fs() {
        disk_res = switch wrap_single(\"nope.txt\") {
            case Ok(s): own s
            case Err(AppErr.Disk(fs.Error.NotFound(p))): \"notfound:{p}\"
            default: \"other\"
        }
    }
    print(\"{show(wrap_set(5))} {show(wrap_set(0))} {show(wrap_set(-9))} {disk_res}\")
}
",
    )
    .expect("write wrap.den");

    let run = crate::common::denim_cmd()
        .args(["run", src_path.to_str().unwrap()])
        .env("DENIM_CACHE_DIR", dir.join("cache"))
        .output()
        .expect("denim run wrap");
    assert!(
        run.status.success(),
        "denim run failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&run.stdout).trim(),
        "ok:5 one two:9 notfound:nope.txt"
    );
}

#[test]
fn m4d_return_result_directly_from_inferred_error_set_fn() {
    if !clang_available() {
        return;
    }
    let dir = temp_dir("return-result-inferred");
    let src = "\
use std.sim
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
        case Err(fs.Error.NotFound(p)): \"notfound:{p}\"
        case Err(fs.Error.PermissionDenied(_)): \"denied\"
        case Err(fs.Error.Io(_, _)): \"io\"
        case Err(fs.Error.Busy(_)): \"busy\"
        case Err(fs.Error.Exists(_)): \"exists\"
    }
}

fn main() {
    mut d := sim.Disk.new()
    d.add(\"a.txt\", \"hello\")
    with Fs = d.fs() {
        _ := save_only()
        b := fs.read(\"b.txt\") or \"err\"
        d0 := describe(0)
        d1 := describe(1)
        d2 := describe(2)
        d3 := describe(3)
        print(\"{d0} {d1} {d2} {d3} {b}\")
    }
}
";
    let out = compile_and_run_sanitized(&dir, src, false);
    assert_eq!(out, "empty notfound:missing.txt ok:hello bad saved");
}
