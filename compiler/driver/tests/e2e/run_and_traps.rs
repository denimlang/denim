//! Running programs: exit codes, output ordering, signal crashes, and trap messages.

use crate::common::{TempDir, build_emit_and_run_san, clang_available, temp_dir};
use std::fs;
use std::path::Path;
use std::process::Command;

#[test]
fn proto_run_builds_and_runs_m1_sum_program() {
    if !clang_available() {
        eprintln!("skipping `proto run` test: clang not found");
        return;
    }

    let dir = std::env::temp_dir().join(format!("proto-driver-e2e-{}", std::process::id()));
    fs::create_dir_all(&dir).expect("create temp dir");
    let src_path = dir.join("sum.pk");
    let src = "\
fn main() {
    mut total := 0
    for i in 0..10 {
        total += i
    }
    print(\"sum is {total}\")
}
";
    fs::write(&src_path, src).expect("write sum.pk");

    let output = crate::common::proto_cmd()
        .arg("run")
        .arg(&src_path)
        .output()
        .expect("invoke proto run");

    let _ = fs::remove_dir_all(&dir);

    assert!(
        output.status.success(),
        "proto run failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&output.stdout), "sum is 45\n");
}

// spec: CAP-07, CAP-04, STM-10
#[test]
fn m4a_main_int_exit_code_and_with_restore_and_os_var() {
    if !clang_available() {
        return;
    }

    let dir = std::env::temp_dir().join(format!("proto-m4a-int-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");

    let src_path = dir.join("ctx.pk");
    let src = "\
use std.fs
use std.io
use std.os
use std.fake

fn read_early(inner: Fs) -> Result[string, fs.Error] {
    with Fs(inner) {
        return Ok(fs.read(\"a.txt\")?)
    }
}

fn main() -> int {
    mut outer := fake.Disk.new()
    outer.add(\"a.txt\", \"outer\")
    mut inner := fake.Disk.new()
    inner.add(\"a.txt\", \"inner\")
    with Fs(outer.fs()) {
        r1 := read_early(inner.fs()) or \"bad\"
        r2 := fs.read(\"a.txt\") or \"bad\"
        v := os.var(\"PROTO_M4A_TEST_VAR\") or \"none\"
        m := os.var(\"PROTO_M4A_MISSING_VAR\") or \"none\"
        print(\"{r1} {r2} {v} {m}\")
        _ := io.stdout().write(\"out-ok\\n\")
        _ := io.stderr().write(\"err-ok\\n\")
    }
    return 7
}
";
    fs::write(&src_path, src).expect("write ctx.pk");

    let bin_path = dir.join("ctx_bin");
    let build = crate::common::proto_cmd()
        .args([
            "build",
            src_path.to_str().unwrap(),
            "-o",
            bin_path.to_str().unwrap(),
        ])
        .output()
        .expect("proto build");
    assert!(
        build.status.success(),
        "proto build failed:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );

    let run = Command::new(&bin_path)
        .env("PROTO_M4A_TEST_VAR", "hello")
        .env_remove("PROTO_M4A_MISSING_VAR")
        .output()
        .expect("run binary");
    let _ = fs::remove_dir_all(&dir);

    assert_eq!(run.status.code(), Some(7));
    assert_eq!(
        String::from_utf8_lossy(&run.stdout),
        "inner outer hello none\nout-ok\n"
    );
    assert_eq!(String::from_utf8_lossy(&run.stderr), "err-ok\n");
}

// spec: CAP-07
#[test]
fn m4a_stdout_flushed_before_stderr_when_piped() {
    if !clang_available() {
        return;
    }

    let dir = std::env::temp_dir().join(format!("proto-m4a-flush-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");

    // 1. print then io.stderr().write, then main Err: piped together via `2>&1`.
    let src1 = "\
use std.fs
use std.io
use std.fake
fn main() -> Result[void, fs.Error] {
    print(\"first\")
    _ := io.stderr().write(\"second\\n\")
    print(\"third\")
    disk := fake.Disk.new()
    with Fs(disk.fs()) {
        _ := fs.read(\"missing.txt\")?
    }
    return Ok()
}
";
    let p1 = dir.join("order_err.pk");
    let b1 = dir.join("order_err_bin");
    fs::write(&p1, src1).expect("write order_err.pk");
    let build1 = crate::common::proto_cmd()
        .args(["build", p1.to_str().unwrap(), "-o", b1.to_str().unwrap()])
        .output()
        .expect("build order_err");
    assert!(
        build1.status.success(),
        "{}",
        String::from_utf8_lossy(&build1.stderr)
    );

    let combined1 = Command::new("/bin/sh")
        .args(["-c", &format!("\"{}\" 2>&1", b1.display())])
        .output()
        .expect("run combined 1");
    assert_eq!(combined1.status.code(), Some(1));
    assert_eq!(
        String::from_utf8_lossy(&combined1.stdout),
        "first\nsecond\nthird\nerror: fs.Error.NotFound\n"
    );

    // 2. print then panic trap: piped together via `2>&1`.
    let src2 = "\
fn main() {
    print(\"before-trap\")
    panic(\"boom\")
}
";
    let p2 = dir.join("order_trap.pk");
    let b2 = dir.join("order_trap_bin");
    fs::write(&p2, src2).expect("write order_trap.pk");
    let build2 = crate::common::proto_cmd()
        .args(["build", p2.to_str().unwrap(), "-o", b2.to_str().unwrap()])
        .output()
        .expect("build order_trap");
    assert!(
        build2.status.success(),
        "{}",
        String::from_utf8_lossy(&build2.stderr)
    );

    let combined2 = Command::new("/bin/sh")
        .args(["-c", &format!("\"{}\" 2>&1", b2.display())])
        .output()
        .expect("run combined 2");
    assert_eq!(combined2.status.code(), Some(1));
    let out2 = String::from_utf8_lossy(&combined2.stdout);
    assert!(
        out2.starts_with("before-trap\n") && out2.contains("trap: boom\n"),
        "expected stdout before trap stderr:\n{out2}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[cfg(unix)]
#[test]
fn proto_run_reports_signal_crash_and_exits_128_plus_sig() {
    let source = "fn main() {}\n";
    let tmp = TempDir::new("sigsegv");
    let cache_dir = tmp.0.join("cache");
    let pk = tmp.0.join("sig.pk");
    fs::write(&pk, source).expect("write pk");

    let warm = crate::common::proto_cmd()
        .env("PROTO_CACHE_DIR", &cache_dir)
        .args(["run", pk.to_str().unwrap()])
        .output()
        .expect("warm run");
    assert!(warm.status.success());

    let crash_c = tmp.0.join("crash.c");
    let crash_bin = tmp.0.join("crash_bin");
    fs::write(
        &crash_c,
        "#include <signal.h>\nint main(void) { raise(SIGSEGV); return 0; }\n",
    )
    .expect("write crash.c");
    let cc = Command::new("clang")
        .arg(&crash_c)
        .arg("-o")
        .arg(&crash_bin)
        .status()
        .expect("clang crash");
    assert!(cc.success());

    let mut replaced = false;
    for entry in fs::read_dir(&cache_dir).expect("read cache dir").flatten() {
        let path = entry.path();
        if path.extension().is_none() && path.is_file() {
            fs::copy(&crash_bin, &path).expect("overwrite cached binary");
            replaced = true;
            break;
        }
    }
    assert!(
        replaced,
        "expected cached binary in {}",
        cache_dir.display()
    );

    let crashed = crate::common::proto_cmd()
        .env("PROTO_CACHE_DIR", &cache_dir)
        .args(["run", pk.to_str().unwrap()])
        .output()
        .expect("run crashed");
    assert_eq!(crashed.status.code(), Some(128 + 11));
    let stderr = String::from_utf8_lossy(&crashed.stderr);
    assert!(
        stderr.contains("program crashed: segmentation fault (signal 11)"),
        "unexpected crash stderr:\n{stderr}"
    );
}

// spec: CHK-09, CNT-02, CNT-06
#[test]
fn g2_failed_rule_traps_show_all_referenced_values_under_sanitizers() {
    let dir = temp_dir("g2-rule-values");

    // 1. Parameter Cmp rule: `hi >= lo` shows both `hi` and `lo`.
    let corpus_src = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/run/185_m5c_g2_trap_rule_both_values.pk");
    let (_, run1, san1) = build_emit_and_run_san(&corpus_src, &dir, "g2_param_cmp");
    assert_eq!(run1.status.code(), Some(1));
    assert_eq!(san1.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&san1.stderr).contains("rule failed: hi >= lo (hi = 0, lo = 10)"),
        "expected both param values in trap:\n{}",
        String::from_utf8_lossy(&san1.stderr)
    );

    // 2. Parameter Range rule: `x in lo..=hi` shows `x`, `lo`, and `hi`.
    let range_src = dir.join("g2_param_range.pk");
    fs::write(
        &range_src,
        "\
use std.os

fn pick(lo: int, hi: int >= lo, x: int in lo..=hi) -> int {
    return x
}

fn main() {
    n := os.args().len
    print(\"{pick(n * 10, n * 20, 5)}\")
}
",
    )
    .expect("write g2_param_range.pk");
    let (_, _, san2) = build_emit_and_run_san(&range_src, &dir, "g2_param_range");
    assert_eq!(san2.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&san2.stderr)
            .contains("rule failed: x in lo..=hi (x = 5, lo = 10, hi = 20)"),
        "expected range endpoint values in trap:\n{}",
        String::from_utf8_lossy(&san2.stderr)
    );

    // 3. Struct field rule referencing sibling scalar & sibling `.len`.
    let struct_src = dir.join("g2_struct_field.pk");
    fs::write(
        &struct_src,
        "\
use std.os

struct Slice {
    items: []int
    pos: int <= items.len
}

fn main() {
    n := os.args().len
    arr := [10, 20]
    with s := Slice{ items: arr, pos: n * 5 } {
        print(\"{s.pos}\")
    }
}
",
    )
    .expect("write g2_struct_field.pk");
    let (_, _, san3) = build_emit_and_run_san(&struct_src, &dir, "g2_struct_field");
    assert_eq!(san3.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&san3.stderr)
            .contains("rule failed: pos <= items.len (pos = 5, items.len = 2)"),
        "expected field and `.len` values in trap:\n{}",
        String::from_utf8_lossy(&san3.stderr)
    );

    // 4. Return Range rule referencing parameter bounds.
    let ret_src = dir.join("g2_ret_range.pk");
    fs::write(
        &ret_src,
        "\
use std.os

fn broken(x: int, lo: int, hi: int >= lo) -> int in lo..=hi {
    return x
}

fn main() {
    n := os.args().len
    print(\"{broken(n * 99, 0, n * 10)}\")
}
",
    )
    .expect("write g2_ret_range.pk");
    let (_, _, san4) = build_emit_and_run_san(&ret_src, &dir, "g2_ret_range");
    assert_eq!(san4.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&san4.stderr)
            .contains("rule failed: result in lo..=hi (result = 99, lo = 0, hi = 10)"),
        "expected return rule values in trap:\n{}",
        String::from_utf8_lossy(&san4.stderr)
    );

    let _ = fs::remove_dir_all(&dir);
}

// spec: CHK-04
#[test]
fn trap_dependency_package_three_frames_mark_and_known_missing() {
    let dir = temp_dir("trap_dep_stack");
    let dep_dir = dir.join("dep");
    let app_dir = dir.join("app");
    fs::create_dir_all(&dep_dir).expect("mkdir dep");
    fs::create_dir_all(&app_dir).expect("mkdir app");

    fs::write(
        dep_dir.join("package.toml"),
        "[package]\nname = \"dep\"\nversion = \"0.4.1\"\n",
    )
    .expect("write dep package.toml");
    fs::write(
        dep_dir.join("tokens.pk"),
        "pub fn token_at(tokens: []int, i: int) -> int {\n    if i < 0 {\n        return 0\n    }\n    return tokens[i]\n}\n",
    )
    .expect("write dep/tokens.pk");
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n\n[deps]\ndep = { path = \"../dep\" }\n",
    )
    .expect("write app package.toml");
    fs::write(
        app_dir.join("main.pk"),
        "use dep\n\nfn load_config(i: int) -> int {\n    xs := [10, 20, 30]\n    return dep.token_at(xs, i)\n}\n\nfn main() {\n    print(\"{load_config(8)}\")\n}\n",
    )
    .expect("write app/main.pk");

    let run = crate::common::proto_cmd()
        .current_dir(&app_dir)
        .args(["run", "."])
        .output()
        .expect("proto run .");
    assert!(!run.status.success(), "expected runtime bounds trap");
    let stderr = String::from_utf8_lossy(&run.stderr);
    let lines: Vec<&str> = stderr.lines().collect();

    assert!(
        lines[0].contains("tokens.pk:5: trap: index 8 is out of bounds for length 3"),
        "unexpected first trap line:\n{stderr}"
    );
    assert!(
        !stderr.contains("proto-trap-frames:"),
        "internal frame marker must be stripped:\n{stderr}"
    );
    let frame_lines: Vec<&str> = lines
        .iter()
        .copied()
        .filter(|l| l.starts_with("  in "))
        .collect();
    assert_eq!(frame_lines.len(), 3, "expected 3 frames:\n{stderr}");
    assert!(
        frame_lines[0].contains("in dep.token_at")
            && frame_lines[0].contains("tokens.pk:5")
            && frame_lines[0].contains("package dep 0.4.1"),
        "unexpected frame 0:\n{stderr}"
    );
    assert!(
        frame_lines[1].contains("in load_config")
            && frame_lines[1].contains("main.pk:5")
            && frame_lines[1].contains("← called from your code"),
        "unexpected frame 1:\n{stderr}"
    );
    assert!(
        frame_lines[2].contains("in main")
            && frame_lines[2].contains("main.pk:9")
            && !frame_lines[2].contains("← called from your code")
            && !frame_lines[2].contains("package "),
        "unexpected frame 2:\n{stderr}"
    );
    assert!(
        stderr.contains("  known    ") && stderr.contains("i >= 0"),
        "expected known line:\n{stderr}"
    );
    assert!(
        stderr.contains("  missing  ")
            && stderr.contains("i < tokens.len")
            && stderr.contains("(unproved in dep 0.4.1)"),
        "expected missing line with dep package attribution:\n{stderr}"
    );

    // No symbolizer found (empty PATH): prints the first line only.
    let no_sym = crate::common::proto_cmd()
        .current_dir(&app_dir)
        .env("PATH", "")
        .args(["run", "."])
        .output()
        .expect("proto run . with empty PATH");
    assert!(!no_sym.status.success());
    let no_sym_stderr = String::from_utf8_lossy(&no_sym.stderr);
    assert_eq!(
        no_sym_stderr.lines().count(),
        1,
        "without a symbolizer, trap must print first line only:\n{no_sym_stderr}"
    );
    assert!(no_sym_stderr.contains("tokens.pk:5: trap: index 8 is out of bounds for length 3"));

    let _ = fs::remove_dir_all(&dir);
}

// spec: CHK-04
#[test]
fn trap_binary_run_directly_prints_one_line_only() {
    let dir = temp_dir("trap_direct_bin");
    let src_path = dir.join("oob.pk");
    let bin_path = dir.join("oob_bin");
    fs::write(
        &src_path,
        "fn at(xs: []int, i: int) -> int {\n    return xs[i]\n}\n\nfn main() {\n    xs := [10, 20, 30]\n    print(\"{at(xs, 8)}\")\n}\n",
    )
    .expect("write oob.pk");

    let build = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["build", "oob.pk", "-o", "oob_bin"])
        .output()
        .expect("proto build");
    assert!(
        build.status.success(),
        "proto build failed:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );

    let direct = Command::new(&bin_path)
        .env_remove("PROTO_TRAP_FRAMES")
        .output()
        .expect("run compiled binary directly");
    assert!(!direct.status.success(), "expected trap exit");
    let stderr = String::from_utf8_lossy(&direct.stderr);
    assert_eq!(
        stderr.lines().count(),
        1,
        "binary run directly must print only one line:\n{stderr}"
    );
    assert_eq!(
        stderr.trim(),
        "oob.pk:2: trap: index 8 is out of bounds for length 3"
    );

    let _ = fs::remove_dir_all(&dir);
}

// spec: CHK-01
#[test]
fn trap_overflow_shows_both_operands() {
    let dir = temp_dir("trap_ovf_operands");
    let src_path = dir.join("ovf.pk");
    fs::write(
        &src_path,
        "fn add(a: i64, b: i64) -> i64 {\n    return a + b\n}\n\nfn main() {\n    print(\"{add(i64(7), i64(9223372036854775807))}\")\n}\n",
    )
    .expect("write ovf.pk");

    let run = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["run", "ovf.pk"])
        .output()
        .expect("proto run ovf.pk");
    assert!(!run.status.success(), "expected overflow trap");
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(
        stderr.contains("ovf.pk:2: trap: 7 + 9223372036854775807 overflows i64"),
        "expected overflow trap showing both operands:\n{stderr}"
    );

    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-04, CNT-10, CHK-09
#[test]
fn r7_split_assert_and_req_trap_frame_line_and_missing_match_second_part() {
    let dir = temp_dir("r7_split_trap");

    // 1. Body `assert(i >= 0 && i < xs.len)` with both parts unproved, failing part 2.
    let body_pk = dir.join("body_assert.pk");
    fs::write(
        &body_pk,
        "use std.os\n\
         fn main() {\n\
             xs := [10, 20, 30]\n\
             i := 7 - os.args().len\n\
             assert(i >= 0 && i < xs.len)\n\
             print(\"{xs[i]}\")\n\
         }\n",
    )
    .expect("write body_assert.pk");

    let run_body = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["run", "body_assert.pk"])
        .output()
        .expect("proto run body_assert.pk");
    assert!(!run_body.status.success(), "expected assert trap");
    let stderr = String::from_utf8_lossy(&run_body.stderr);
    assert!(
        stderr.contains("body_assert.pk:5: trap: assertion failed: i < xs.len (i = 6, xs.len = 3)"),
        "expected part-2 assert trap on line 5:\n{stderr}"
    );
    assert!(
        stderr.contains("in main") && stderr.contains("body_assert.pk:5\n"),
        "expected frame on assert's exact line 5 (not 6):\n{stderr}"
    );
    assert!(
        stderr.contains("missing  i < xs.len") && !stderr.contains("missing  i >= 0"),
        "expected missing line for failing part 2 (`i < xs.len`):\n{stderr}"
    );

    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-04, CNT-10, CHK-09
#[test]
fn r7_nested_call_trap_checks_every_frame_line() {
    let dir = temp_dir("r7_nested_trap");

    // 1. Nested call where `mid` breaks `get`'s split requirement on part 2 (both parts unproved).
    let req_pk = dir.join("nested_req.pk");
    fs::write(
        &req_pk,
        "use std.os\n\
         pub fn get(xs: []int, i: int) -> int {\n\
             assert(i >= 0 && i < xs.len)\n\
             return xs[i]\n\
         }\n\
         fn mid(i: int) -> int {\n\
             arr := [10, 20, 30]\n\
             v := get(arr[..], i)\n\
             return v\n\
         }\n\
         fn main() {\n\
             i := 7 - os.args().len\n\
             print(\"{mid(i)}\")\n\
         }\n",
    )
    .expect("write nested_req.pk");

    let run_req = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["run", "nested_req.pk"])
        .output()
        .expect("proto run nested_req.pk");
    assert!(!run_req.status.success(), "expected requirement trap");
    let stderr = String::from_utf8_lossy(&run_req.stderr);
    assert!(
        stderr
            .contains("nested_req.pk:8: trap: requirement failed: i < xs.len (i = 6, xs.len = 3)"),
        "expected part-2 requirement trap on line 8:\n{stderr}"
    );
    assert!(
        stderr.contains("in mid") && stderr.contains("nested_req.pk:8\n"),
        "expected `mid` frame on call line 8 (not 9):\n{stderr}"
    );
    assert!(
        stderr.contains("in main") && stderr.contains("nested_req.pk:13\n"),
        "expected `main` frame on call line 13:\n{stderr}"
    );
    assert!(
        stderr.contains("missing  i < xs.len") && !stderr.contains("missing  i >= 0"),
        "expected missing line for failing part 2 (`i < xs.len`):\n{stderr}"
    );

    // 2. Deeper nested call trapping inside callee body `assert`: check all three frame lines.
    let deep_pk = dir.join("deep_nested.pk");
    fs::write(
        &deep_pk,
        "use std.os\n\
         fn inner(n: int) -> int {\n\
             x := n\n\
             assert(x > 5)\n\
             return x\n\
         }\n\
         fn outer(n: int) -> int {\n\
             r := inner(n)\n\
             return r + 1\n\
         }\n\
         fn main() {\n\
             k := os.args().len\n\
             print(\"{outer(k)}\")\n\
         }\n",
    )
    .expect("write deep_nested.pk");

    let run_deep = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["run", "deep_nested.pk"])
        .output()
        .expect("proto run deep_nested.pk");
    assert!(!run_deep.status.success(), "expected deep assert trap");
    let stderr = String::from_utf8_lossy(&run_deep.stderr);
    assert!(
        stderr.contains("deep_nested.pk:4: trap: assertion failed: x > 5 (x = 1)"),
        "expected inner assert trap on line 4:\n{stderr}"
    );
    assert!(
        stderr.contains("in inner") && stderr.contains("deep_nested.pk:4\n"),
        "expected `inner` frame on line 4:\n{stderr}"
    );
    assert!(
        stderr.contains("in outer") && stderr.contains("deep_nested.pk:8\n"),
        "expected `outer` frame on line 8:\n{stderr}"
    );
    assert!(
        stderr.contains("in main") && stderr.contains("deep_nested.pk:13\n"),
        "expected `main` frame on line 13:\n{stderr}"
    );

    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-04, EXP-14, CNT-10
#[test]
fn r7_refuted_split_req_and_struct_double_move_diagnostics() {
    let dir = temp_dir("r7_reject_diags");

    let req_pk = dir.join("bad_req.pk");
    fs::write(
        &req_pk,
        "pub fn get(xs: []int, i: int) -> int {\n\
             assert(i >= 0 && i < xs.len)\n\
             return xs[i]\n\
         }\n\
         fn main() {\n\
             print(\"{get([1, 2], 5)}\")\n\
         }\n",
    )
    .expect("write bad_req.pk");
    let req_out = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["check", "bad_req.pk"])
        .output()
        .expect("proto check bad_req.pk");
    assert!(!req_out.status.success(), "expected refuted req error");
    let req_err = String::from_utf8_lossy(&req_out.stderr);
    assert!(
        req_err.contains("call violates requirement of `get`: `i < xs.len`"),
        "expected failing split requirement part in error:\n{req_err}"
    );

    let mv_pk = dir.join("double_move_struct.pk");
    fs::write(
        &mv_pk,
        "struct P {\n\
             a: [..]int\n\
             b: [..]int\n\
         }\n\
         fn main() {\n\
             a := list(1, 2)\n\
             p := P{a: a, b: a}\n\
             print(\"{p.a.len}\")\n\
         }\n",
    )
    .expect("write double_move_struct.pk");
    let mv_out = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["check", "double_move_struct.pk"])
        .output()
        .expect("proto check double_move_struct.pk");
    assert!(!mv_out.status.success(), "expected double move error");
    let mv_err = String::from_utf8_lossy(&mv_out.stderr);
    assert!(
        mv_err.contains("`a` is moved twice in this expression")
            && !mv_err.contains("in this call"),
        "expected `in this expression` for struct double move:\n{mv_err}"
    );

    let _ = fs::remove_dir_all(&dir);
}

fn s2_proc_run_source(sub_str: &str) -> String {
    format!(
        "\
use std.proc

fn main() {{
    r1 := proc.run(proc.Cmd{{
        bin: \"/bin/echo\",
        args: list(\"hello\", \"proto\"),
        dir: None,
        input: \"\",
    }}) or e {{
        print(\"r1 err {{e}}\")
        return
    }}
    print(\"r1:{{r1.status}}:{{r1.stdout}}|{{r1.stderr}}\")

    r2 := proc.run(proc.Cmd{{
        bin: \"/bin/cat\",
        args: [..]string{{}},
        dir: None,
        input: \"line1\\nline2\",
    }}) or e {{
        print(\"r2 err {{e}}\")
        return
    }}
    print(\"r2:{{r2.status}}:{{r2.stdout}}\")

    r3 := proc.run(proc.Cmd{{
        bin: \"/bin/cat\",
        args: list(\"note.txt\"),
        dir: Some(\"{sub_str}\"),
        input: \"\",
    }}) or e {{
        print(\"r3 err {{e}}\")
        return
    }}
    print(\"r3:{{r3.status}}:{{r3.stdout}}\")

    r4 := proc.run(proc.Cmd{{
        bin: \"/bin/test\",
        args: list(\"a\", \"=\", \"b\"),
        dir: None,
        input: \"\",
    }}) or e {{
        print(\"r4 err {{e}}\")
        return
    }}
    print(\"r4:{{r4.status}}\")

    r5 := proc.run(proc.Cmd{{
        bin: \"/bin/cat\",
        args: list(\"/nonexistent_proto_proc_file_xyz\"),
        dir: None,
        input: \"\",
    }}) or e {{
        print(\"r5 err {{e}}\")
        return
    }}
    has_err := r5.stderr.len > 0
    print(\"r5:{{r5.status}}:{{has_err}}\")

    switch proc.run(proc.Cmd{{
        bin: \"/nonexistent_proto_proc_binary_xyz\",
        args: [..]string{{}},
        dir: None,
        input: \"\",
    }}) {{
    case Ok(_):
        print(\"r6:unexpected_ok\")
    case Err(proc.Error.NotFound):
        print(\"r6:NotFound\")
    case Err(_):
        print(\"r6:other_err\")
    }}
}}
"
    )
}

// spec: CAP-03, CAP-02
#[test]
fn s2_proc_run_args_input_dir_status_missing_under_san() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("s2_proc_run");
    let sub = dir.0.join("workdir");
    fs::create_dir_all(&sub).expect("create workdir");
    fs::write(sub.join("note.txt"), "inside workdir\n").expect("write note.txt");

    let src = s2_proc_run_source(&sub.to_string_lossy());
    let src_path = dir.0.join("proc_test.pk");
    fs::write(&src_path, src).expect("write proc_test.pk");

    let (_, run, san_run) = build_emit_and_run_san(&src_path, &dir.0, "s2_proc_run");
    for (label, out) in [("normal", run), ("san", san_run)] {
        assert!(
            out.status.success(),
            "s2_proc_run ({label}) failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let stdout = String::from_utf8_lossy(&out.stdout);
        let expected = "\
r1:0:hello proto
|
r2:0:line1
line2
r3:0:inside workdir

r4:1
r5:1:true
r6:NotFound
";
        assert_eq!(stdout, expected, "mismatch in {label} run");
    }
}

// spec: CAP-02
#[test]
fn s3_fs_list_sorted_files_subdir_and_missing_under_san() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("s3_fs_list");
    let target_dir = dir.0.join("sample");
    let sub_dir = target_dir.join("m_dir");
    fs::create_dir_all(&sub_dir).expect("create sample/m_dir");
    fs::write(target_dir.join("z.txt"), "z").expect("write z.txt");
    fs::write(target_dir.join("a.txt"), "a").expect("write a.txt");
    fs::write(target_dir.join("b.txt"), "b").expect("write b.txt");

    let target_str = target_dir.to_string_lossy();
    let sub_str = sub_dir.to_string_lossy();
    let missing_str = dir.0.join("no_such_dir").to_string_lossy().into_owned();

    let src = format!(
        "\
use std.fs

fn main() {{
    entries := fs.list(\"{target_str}\") or e {{
        print(\"err {{e}}\")
        return
    }}
    print(\"count={{entries.len}}\")
    for e in entries {{
        print(\"{{e.name}}:{{e.is_dir}}\")
    }}

    empty := fs.list(\"{sub_str}\") or e {{
        print(\"empty err {{e}}\")
        return
    }}
    print(\"empty={{empty.len}}\")

    switch fs.list(\"{missing_str}\") {{
    case Ok(_):
        print(\"missing:unexpected_ok\")
    case Err(fs.Error.NotFound):
        print(\"missing:NotFound\")
    case Err(_):
        print(\"missing:other_err\")
    }}
}}
"
    );
    let src_path = dir.0.join("list_test.pk");
    fs::write(&src_path, src).expect("write list_test.pk");

    let (_, run, san_run) = build_emit_and_run_san(&src_path, &dir.0, "s3_fs_list");
    for (label, out) in [("normal", run), ("san", san_run)] {
        assert!(
            out.status.success(),
            "s3_fs_list ({label}) failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let stdout = String::from_utf8_lossy(&out.stdout);
        let expected = "\
count=4
a.txt:false
b.txt:false
m_dir:true
z.txt:false
empty=0
missing:NotFound
";
        assert_eq!(stdout, expected, "mismatch in {label} run");
    }
}

// spec: CAP-05
#[test]
fn s4_proc_run_tight_limit_returns_out_of_memory_under_san() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("s4_proc_oom");
    let src_path = dir.0.join("proc_oom.pk");
    fs::write(
        &src_path,
        "\
use std.mem
use std.proc

fn main() {
    cmd := proc.Cmd{
        bin: \"/bin/echo\",
        args: list(\"a long line that will exceed the tiny allocator limit\"),
        dir: None,
        input: \"\",
    }
    mut lim := mem.Limit.new(8)
    with Alloc(lim.alloc()) {
        switch proc.run(cmd) {
        case Ok(_):
            print(\"unexpected_ok\")
        case Err(proc.Error.OutOfMemory):
            print(\"oom:OutOfMemory\")
        case Err(_):
            print(\"oom:other_err\")
        }
    }
    print(\"used={lim.used()}\")
}
",
    )
    .expect("write proc_oom.pk");

    let (_, run, san_run) = build_emit_and_run_san(&src_path, &dir.0, "s4_proc_oom");
    for (label, out) in [("normal", run), ("san", san_run)] {
        assert!(
            out.status.success(),
            "s4_proc_oom ({label}) failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(
            String::from_utf8_lossy(&out.stdout),
            "oom:OutOfMemory\nused=0\n",
            "mismatch in {label} run"
        );
    }
}

// spec: CAP-04
#[test]
fn s4_fs_list_on_fake_disk_under_san() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("s4_fake_fs_list");
    let src_path = dir.0.join("fake_list.pk");
    fs::write(
        &src_path,
        "\
use std.fake
use std.fs

fn main() {
    mut disk := fake.Disk.new()
    disk.add(\"root/z.txt\", \"z\")
    disk.add(\"root/sub/b.txt\", \"b\")
    disk.add(\"root/sub/a.txt\", \"a\")
    disk.add(\"root/a.txt\", \"a\")
    disk.add(\"other/x.txt\", \"x\")
    with Fs(disk.fs()) {
        entries := fs.list(\"root\") or e {
            print(\"err {e}\")
            return
        }
        print(\"root={entries.len}\")
        for e in entries {
            print(\"{e.name}:{e.is_dir}\")
        }
        sub := fs.list(\"root/sub/\") or e {
            print(\"sub err {e}\")
            return
        }
        print(\"sub={sub.len}\")
        for e in sub {
            print(\"{e.name}:{e.is_dir}\")
        }
        switch fs.list(\"missing\") {
        case Ok(_):
            print(\"missing:unexpected_ok\")
        case Err(fs.Error.NotFound):
            print(\"missing:NotFound\")
        case Err(_):
            print(\"missing:other_err\")
        }
    }
}
",
    )
    .expect("write fake_list.pk");

    let (_, run, san_run) = build_emit_and_run_san(&src_path, &dir.0, "s4_fake_fs_list");
    for (label, out) in [("normal", run), ("san", san_run)] {
        assert!(
            out.status.success(),
            "s4_fake_fs_list ({label}) failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let expected = "\
root=3
a.txt:false
sub:true
z.txt:false
sub=2
a.txt:false
b.txt:false
missing:NotFound
";
        assert_eq!(
            String::from_utf8_lossy(&out.stdout),
            expected,
            "mismatch in {label} run"
        );
    }
}

// spec: CNT-04, CNT-10, CHK-09
#[test]
fn r8_known_lines_trap_exact_text_no_temps_or_duplicates() {
    let dir = temp_dir("r8_known_trap");

    let req_pk = dir.join("req.pk");
    fs::write(
        &req_pk,
        "use std.os\n\
         pub fn get(xs: []int, i: int) -> int {\n\
             assert(i >= 0 && i < xs.len)\n\
             return xs[i]\n\
         }\n\
         fn mid(i: int) -> int {\n\
             arr := [10, 20, 30]\n\
             v := get(arr[..], i)\n\
             return v\n\
         }\n\
         fn main() {\n\
             i := 7 - os.args().len\n\
             print(\"{mid(i)}\")\n\
         }\n",
    )
    .expect("write req.pk");

    let run = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["run", "req.pk"])
        .output()
        .expect("proto run req.pk");
    assert!(!run.status.success(), "expected requirement trap");
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert_eq!(
        stderr,
        "\
req.pk:8: trap: requirement failed: i < xs.len (i = 6, xs.len = 3)
  in mid   req.pk:8
  in main  req.pk:13
  known    i >= 0 (line 8)
  known    xs.len == 3 (line 8)
  missing  i < xs.len
",
        "unexpected trap output:\n{stderr}"
    );

    let body_pk = dir.join("body.pk");
    fs::write(
        &body_pk,
        "use std.os\n\
         fn main() {\n\
             xs := [10, 20, 30]\n\
             i := 7 - os.args().len\n\
             assert(i >= 0 && i < xs.len)\n\
             print(\"{xs[i]}\")\n\
         }\n",
    )
    .expect("write body.pk");

    let run_body = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["run", "body.pk"])
        .output()
        .expect("proto run body.pk");
    assert!(!run_body.status.success(), "expected assert trap");
    let body_stderr = String::from_utf8_lossy(&run_body.stderr);
    assert_eq!(
        body_stderr,
        "\
body.pk:5: trap: assertion failed: i < xs.len (i = 6, xs.len = 3)
  in main  body.pk:5
  known    i in 0..=7 (line 5)
  known    xs.len == 3 (line 5)
  missing  i < xs.len
",
        "unexpected body trap output:\n{body_stderr}"
    );

    let _ = fs::remove_dir_all(&dir);
}

fn read_exact_with_timeout(
    rx: &std::sync::mpsc::Receiver<u8>,
    count: usize,
    timeout: std::time::Duration,
    child: &mut CommandChildGuard,
) -> Vec<u8> {
    let deadline = std::time::Instant::now() + timeout;
    let mut got = Vec::with_capacity(count);
    while got.len() < count {
        let rem = deadline.saturating_duration_since(std::time::Instant::now());
        match rx.recv_timeout(rem) {
            Ok(b) => got.push(b),
            Err(e) => {
                child.kill_and_wait();
                panic!(
                    "timed out waiting for {count} bytes from live pipe (got {} bytes: {:?}, err: {e:?})",
                    got.len(),
                    String::from_utf8_lossy(&got)
                );
            }
        }
    }
    got
}

struct CommandChildGuard(Option<std::process::Child>);

impl CommandChildGuard {
    fn kill_and_wait(&mut self) {
        if let Some(mut c) = self.0.take() {
            let _ = c.kill();
            let _ = c.wait();
        }
    }
}

impl Drop for CommandChildGuard {
    fn drop(&mut self) {
        self.kill_and_wait();
    }
}

fn build_r14_san_binary(
    src_path: &std::path::Path,
    dir: &std::path::Path,
    stem: &str,
) -> std::path::PathBuf {
    let bin = dir.join(stem);
    let c_path = dir.join(format!("{stem}.c"));
    let build = crate::common::proto_cmd()
        .args([
            "build",
            "--emit-c",
            c_path.to_str().unwrap(),
            "-o",
            bin.to_str().unwrap(),
            src_path.to_str().unwrap(),
        ])
        .output()
        .expect("proto build");
    assert!(
        build.status.success(),
        "proto build failed:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let san_bin = dir.join(format!("{stem}_san"));
    let cc = Command::new("clang")
        .args([
            "-std=c11",
            "-O1",
            "-g",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-pedantic",
            "-fno-strict-aliasing",
            "-fsanitize=address,undefined",
            "-fno-omit-frame-pointer",
            "-DPROTO_CHECK_LEAKS",
            c_path.to_str().unwrap(),
            "-o",
            san_bin.to_str().unwrap(),
        ])
        .output()
        .expect("clang san");
    assert!(
        cc.status.success(),
        "clang san failed:\n{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    san_bin
}

// spec: CAP-07, CNT-03, TYP-05
#[test]
fn r14_live_pipe_two_turn_interactive_and_read_buf_proved() {
    use std::io::{Read, Write};
    use std::process::Stdio;
    use std::sync::mpsc;
    use std::time::Duration;

    if !clang_available() {
        return;
    }
    let dir = TempDir::new("r14_live_pipe");
    let src_path = dir.0.join("pipe_echo.pk");
    fs::write(
        &src_path,
        "\
use std.io

fn main() -> Result[void, _] {
    mut buf := [64]u8{}
    for {
        n := io.stdin().read(mut buf)?
        if n == 0 {
            break
        }
        _ := io.stdout().write(buf[0..n])?
        print(\":{n}\")
    }
    return Ok()
}
",
    )
    .expect("write pipe_echo.pk");

    // Verify `buf[0..n]` after `read` is proved & certified with 0 runtime checks.
    let report = crate::common::proto_cmd()
        .env("PROTO_STRICT_CERTIFY", "1")
        .args(["report", "--short", src_path.to_str().unwrap()])
        .output()
        .expect("proto report");
    assert!(
        report.status.success(),
        "proto report failed:\n{}",
        String::from_utf8_lossy(&report.stderr)
    );
    let rep_out = String::from_utf8_lossy(&report.stdout);
    assert!(
        rep_out.contains("0 run at runtime"),
        "expected `buf[0..n]` after `read` to need no runtime check, got:\n{rep_out}"
    );

    let san_bin = build_r14_san_binary(&src_path, &dir.0, "pipe_echo");
    let mut child = Command::new(&san_bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn pipe_echo_san");
    let mut child_stdin = child.stdin.take().expect("child stdin");
    let mut child_stdout = child.stdout.take().expect("child stdout");
    let mut guard = CommandChildGuard(Some(child));

    let (tx, rx) = mpsc::channel::<u8>();
    let reader = std::thread::spawn(move || {
        let mut byte = [0u8; 1];
        while let Ok(1) = child_stdout.read(&mut byte) {
            if tx.send(byte[0]).is_err() {
                break;
            }
        }
    });

    // Turn 1: send 10 bytes into 64-byte read buffer while keeping stdin open.
    // Allow extra headroom on Turn 1 for ASan binary startup under heavy parallel test load.
    child_stdin.write_all(b"hello12345").expect("write turn 1");
    child_stdin.flush().expect("flush turn 1");
    let reply1 = read_exact_with_timeout(&rx, 14, Duration::from_secs(10), &mut guard);
    assert_eq!(reply1, b"hello12345:10\n");

    // Turn 2: second turn on the same open pipe.
    child_stdin.write_all(b"world67890").expect("write turn 2");
    child_stdin.flush().expect("flush turn 2");
    let reply2 = read_exact_with_timeout(&rx, 14, Duration::from_secs(5), &mut guard);
    assert_eq!(reply2, b"world67890:10\n");

    // Close stdin so `read` returns `Ok(0)` and the process exits cleanly.
    drop(child_stdin);
    let status = guard.0.take().unwrap().wait().expect("wait child");
    let _ = reader.join();
    assert!(status.success(), "child exited non-zero: {status:?}");
}

// spec: CAP-07, TYP-05
#[test]
fn r14_pipe_large_write_over_64kb_arrives_whole_under_san() {
    use std::io::Read;
    use std::process::Stdio;

    if !clang_available() {
        return;
    }
    let dir = TempDir::new("r14_large_write");
    let src_path = dir.0.join("large_write.pk");
    let long_chunk = "x".repeat(1500);
    fs::write(
        &src_path,
        format!(
            "\
use std.io

fn main() -> Result[void, _] {{
    mut data := [..]u8{{}}
    for i in 0..98304 {{
        b := u8(65 + (i % 26))
        data.push(b)
    }}
    n := io.stdout().write(data[..])?
    print(\"\\nDONE:{{n}}:{long_chunk}\")
    return Ok()
}}
"
        ),
    )
    .expect("write large_write.pk");

    let san_bin = build_r14_san_binary(&src_path, &dir.0, "large_write");
    let mut child = Command::new(&san_bin)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn large_write_san");
    let mut out_bytes = Vec::new();
    child
        .stdout
        .take()
        .unwrap()
        .read_to_end(&mut out_bytes)
        .expect("read stdout pipe");
    let status = child.wait().expect("wait large_write_san");
    assert!(status.success(), "large_write_san failed: {status:?}");

    let mut expected: Vec<u8> = (0..98304usize).map(|i| b'A' + (i % 26) as u8).collect();
    expected.extend_from_slice(format!("\nDONE:98304:{long_chunk}\n").as_bytes());
    assert_eq!(out_bytes.len(), expected.len());
    assert_eq!(out_bytes, expected);
}

// spec: CAP-07
#[test]
fn r14_trap_and_main_err_order_after_stdout_pipe() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("r14_err_order");
    let err_pk = dir.0.join("main_err.pk");
    fs::write(
        &err_pk,
        "\
use std.io
enum E { Boom }
fn main() -> Result[void, E] {
    print(\"stdout-1\")
    _ := io.stdout().write(\"stdout-2\\n\")
    return Err(E.Boom)
}
",
    )
    .expect("write main_err.pk");
    let err_bin = build_r14_san_binary(&err_pk, &dir.0, "main_err");
    let combined = Command::new("sh")
        .args(["-c", &format!("{} 2>&1", err_bin.display())])
        .output()
        .expect("run main_err piped");
    assert!(!combined.status.success());
    assert_eq!(
        String::from_utf8_lossy(&combined.stdout),
        "stdout-1\nstdout-2\nerror: E.Boom\n"
    );

    let trap_pk = dir.0.join("trap_order.pk");
    fs::write(
        &trap_pk,
        "\
use std.io
fn main() {
    print(\"before-trap\")
    _ := io.stdout().write(\"mid-trap\\n\")
    panic(\"kapow\")
}
",
    )
    .expect("write trap_order.pk");
    let trap_bin = build_r14_san_binary(&trap_pk, &dir.0, "trap_order");
    let trap_combined = Command::new("sh")
        .args(["-c", &format!("{} 2>&1", trap_bin.display())])
        .output()
        .expect("run trap_order piped");
    assert!(!trap_combined.status.success());
    let text = String::from_utf8_lossy(&trap_combined.stdout);
    assert!(
        text.starts_with("before-trap\nmid-trap\n") && text.contains("trap: kapow"),
        "expected stdout writes before trap stderr:\n{text}"
    );
}

// spec: CAP-07, CNT-04, CNT-10
#[test]
fn r14_stream_read_builds_with_no_hint_and_std_locations_name_std_file() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("r14_read_no_hint");
    let pk = dir.0.join("echo.pk");
    fs::write(
        &pk,
        "\
use std.io

fn main() -> Result[void, io.Error] {
    mut buf := [64]u8{}
    n := io.stdin().read(mut buf)?
    _ := io.stdout().write(buf[0..n])?
    return Ok()
}
",
    )
    .expect("write echo.pk");
    let out_bin = dir.0.join("echo");
    let out_c = dir.0.join("echo.c");

    let build = crate::common::proto_cmd()
        .current_dir(&dir.0)
        .args([
            "build",
            "echo.pk",
            "--emit-c",
            &out_c.to_string_lossy(),
            "-o",
            &out_bin.to_string_lossy(),
        ])
        .output()
        .expect("proto build echo.pk");
    assert!(
        build.status.success(),
        "proto build failed:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let build_err = String::from_utf8_lossy(&build.stderr);
    assert!(
        build_err.is_empty(),
        "expected no hint or stderr when building program calling Stream.read:\n{build_err}"
    );
    assert_eq!(
        String::from_utf8_lossy(&build.stdout),
        "built echo.pk: 1 check, 1 proved, 0 run at runtime\n"
    );

    let c_text = fs::read_to_string(&out_c).expect("read emitted echo.c");
    assert!(
        c_text.contains("proto_rt_trap(\"std/io/io.pk\", 20, \"assertion failed:"),
        "expected Stream.read assert trap to name std/io/io.pk:20:\n{c_text}"
    );
    assert!(
        !c_text.contains("proto_rt_trap(\"echo.pk\","),
        "Stream.read traps must never name the user's file:\n{c_text}"
    );

    let check = crate::common::proto_cmd()
        .current_dir(&dir.0)
        .args(["check", "echo.pk"])
        .output()
        .expect("proto check echo.pk");
    assert!(check.status.success());
    assert!(
        check.stderr.is_empty(),
        "expected no hint from proto check:\n{}",
        String::from_utf8_lossy(&check.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&check.stdout),
        "checked echo.pk: 1 check, 1 proved, 0 run at runtime\n"
    );

    let report = crate::common::proto_cmd()
        .current_dir(&dir.0)
        .args(["report", "echo.pk"])
        .output()
        .expect("proto report echo.pk");
    assert!(report.status.success());
    assert!(report.stderr.is_empty());
    assert_eq!(
        String::from_utf8_lossy(&report.stdout),
        "echo.pk: 1 check, 1 proved, 0 run at runtime\n"
    );

    let json = crate::common::proto_cmd()
        .current_dir(&dir.0)
        .args(["check", "--json", "echo.pk"])
        .output()
        .expect("proto check --json echo.pk");
    assert!(json.status.success());
    let json_text = String::from_utf8_lossy(&json.stdout);
    assert!(
        json_text.contains("\"diagnostics\": []"),
        "expected no hints in JSON output:\n{json_text}"
    );
}

// spec: CAP-07, TYP-05
#[test]
fn stdin_bytes_utf8_lines_and_reuse_buffer_under_san() {
    use std::io::{Read, Write};
    use std::process::Stdio;
    use std::sync::mpsc;
    use std::time::Duration;

    if !clang_available() {
        return;
    }
    let dir = TempDir::new("stdin_utf8_lines");
    let src_path = dir.0.join("pipe_lines.pk");
    fs::write(
        &src_path,
        "\
use std.io

fn main() -> Result[void, _] {
    mut buf := [64]u8{}
    for {
        n := io.stdin().read(mut buf)?
        if n == 0 {
            break
        }
        text := buf[0..n].utf8()?
        for line in text.lines() {
            print(\"[{line}]\")
        }
    }
    return Ok()
}
",
    )
    .expect("write pipe_lines.pk");

    let san_bin = build_r14_san_binary(&src_path, &dir.0, "pipe_lines");
    let mut child = Command::new(&san_bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn pipe_lines_san");
    let mut child_stdin = child.stdin.take().expect("child stdin");
    let mut child_stdout = child.stdout.take().expect("child stdout");
    let mut guard = CommandChildGuard(Some(child));

    let (tx, rx) = mpsc::channel::<u8>();
    let reader = std::thread::spawn(move || {
        let mut byte = [0u8; 1];
        while let Ok(1) = child_stdout.read(&mut byte) {
            if tx.send(byte[0]).is_err() {
                break;
            }
        }
    });

    child_stdin
        .write_all(b"alpha\nbeta\n")
        .expect("write turn 1");
    child_stdin.flush().expect("flush turn 1");
    let reply1 = read_exact_with_timeout(&rx, 15, Duration::from_secs(10), &mut guard);
    assert_eq!(reply1, b"[alpha]\n[beta]\n");

    child_stdin
        .write_all(b"gamma\r\ndelta\n")
        .expect("write turn 2");
    child_stdin.flush().expect("flush turn 2");
    let reply2 = read_exact_with_timeout(&rx, 16, Duration::from_secs(5), &mut guard);
    assert_eq!(reply2, b"[gamma]\n[delta]\n");

    drop(child_stdin);
    let status = guard.0.take().unwrap().wait().expect("wait child");
    let _ = reader.join();
    assert!(status.success(), "child exited non-zero: {status:?}");
}
