//! Running programs: exit codes, output ordering, signal crashes, and trap messages.

use crate::common::{TempDir, build_emit_and_run_san, clang_available, proto_bin, temp_dir};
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

    let output = Command::new(env!("CARGO_BIN_EXE_proto"))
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
    let build = Command::new(env!("CARGO_BIN_EXE_proto"))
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
    let build1 = Command::new(env!("CARGO_BIN_EXE_proto"))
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
    let build2 = Command::new(env!("CARGO_BIN_EXE_proto"))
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

    let warm = Command::new(proto_bin())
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

    let crashed = Command::new(proto_bin())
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
    with s := Slice{ items: [10, 20], pos: n * 5 } {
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

    let proto = env!("CARGO_BIN_EXE_proto");
    let run = Command::new(proto)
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
    let no_sym = Command::new(proto)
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

    let proto = env!("CARGO_BIN_EXE_proto");
    let build = Command::new(proto)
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

    let proto = env!("CARGO_BIN_EXE_proto");
    let run = Command::new(proto)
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
    let proto = env!("CARGO_BIN_EXE_proto");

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

    let run_body = Command::new(proto)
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
    let proto = env!("CARGO_BIN_EXE_proto");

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

    let run_req = Command::new(proto)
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

    let run_deep = Command::new(proto)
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
    let proto = env!("CARGO_BIN_EXE_proto");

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
    let req_out = Command::new(proto)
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
    let mv_out = Command::new(proto)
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

// spec: CAP-04, CAP-06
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
