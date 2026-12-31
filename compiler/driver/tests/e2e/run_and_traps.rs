//! Running programs: exit codes, output ordering, signal crashes, and trap messages.

use crate::common::{TempDir, build_emit_and_run_san, clang_available, temp_dir};
use crate::review::without_std_unsafe;
use std::fs;
use std::path::Path;
use std::process::Command;
#[cfg(unix)]
use std::process::Output;

#[test]
fn denim_run_builds_and_runs_m1_sum_program() {
    if !clang_available() {
        eprintln!("skipping `denim run` test: clang not found");
        return;
    }

    let dir = temp_dir("driver-e2e");
    let src_path = dir.join("sum.den");
    let src = "\
fn main() {
    mut total := 0
    for i in 0..10 {
        total += i
    }
    print(\"sum is {total}\")
}
";
    fs::write(&src_path, src).expect("write sum.den");

    let output = crate::common::denim_cmd()
        .arg("run")
        .arg(&src_path)
        .output()
        .expect("invoke denim run");

    assert!(
        output.status.success(),
        "denim run failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&output.stdout), "sum is 45\n");
}

#[test]
fn m4a_main_int_exit_code_and_with_restore_and_os_var() {
    if !clang_available() {
        return;
    }

    let dir = temp_dir("m4a-int");

    let src_path = dir.join("ctx.den");
    let src = "\
use std.fs
use std.io
use std.os
use std.sim

fn read_early(inner: Fs) -> Result[string, fs.Error] {
    with Fs = inner {
        return Ok(fs.read(\"a.txt\")?)
    }
}

fn main() -> int {
    mut outer := sim.Disk.new()
    outer.add(\"a.txt\", \"outer\")
    mut inner := sim.Disk.new()
    inner.add(\"a.txt\", \"inner\")
    with Fs = outer.fs() {
        r1 := read_early(inner.fs()) or \"bad\"
        r2 := fs.read(\"a.txt\") or \"bad\"
        v := os.var(\"DENIM_M4A_TEST_VAR\") or \"none\"
        m := os.var(\"DENIM_M4A_MISSING_VAR\") or \"none\"
        print(\"{r1} {r2} {v} {m}\")
        _ := io.stdout().write(\"out-ok\\n\")
        _ := io.stderr().write(\"err-ok\\n\")
    }
    return 7
}
";
    fs::write(&src_path, src).expect("write ctx.den");

    let bin_path = dir.join("ctx_bin");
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

    let run = Command::new(&bin_path)
        .env("DENIM_M4A_TEST_VAR", "hello")
        .env_remove("DENIM_M4A_MISSING_VAR")
        .output()
        .expect("run binary");

    assert_eq!(run.status.code(), Some(7));
    assert_eq!(
        String::from_utf8_lossy(&run.stdout),
        "inner outer hello none\nout-ok\n"
    );
    assert_eq!(String::from_utf8_lossy(&run.stderr), "err-ok\n");
}

#[test]
fn m4a_stdout_flushed_before_stderr_when_piped() {
    if !clang_available() {
        return;
    }

    let dir = temp_dir("m4a-flush");

    // 1. print then io.stderr().write, then main Err: piped together via `2>&1`.
    let src1 = "\
use std.fs
use std.io
use std.sim
fn main() -> Result[void, fs.Error] {
    print(\"first\")
    _ := io.stderr().write(\"second\\n\")
    print(\"third\")
    disk := sim.Disk.new()
    with Fs = disk.fs() {
        _ := fs.read(\"missing.txt\")?
    }
    return Ok()
}
";
    let p1 = dir.join("order_err.den");
    let b1 = dir.join("order_err_bin");
    fs::write(&p1, src1).expect("write order_err.den");
    let build1 = crate::common::denim_cmd()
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
        "first\nsecond\nthird\nerror: fs.Error.NotFound(path: \"missing.txt\")\n"
    );

    // 2. print then panic trap: piped together via `2>&1`.
    let src2 = "\
fn main() {
    print(\"before-trap\")
    panic(\"boom\")
}
";
    let p2 = dir.join("order_trap.den");
    let b2 = dir.join("order_trap_bin");
    fs::write(&p2, src2).expect("write order_trap.den");
    let build2 = crate::common::denim_cmd()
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
    assert_eq!(combined2.status.code(), Some(70));
    let out2 = String::from_utf8_lossy(&combined2.stdout);
    assert!(
        out2.starts_with("before-trap\n") && out2.contains("trap: boom\n"),
        "expected stdout before trap stderr:\n{out2}"
    );
}

#[cfg(unix)]
#[test]
fn denim_run_preserves_stdout_stderr_order_and_trap_stack() {
    if !clang_available() {
        return;
    }

    let dir = temp_dir("denim_run_stream_order");
    let cache_dir = dir.join("cache");
    let denim_bin = env!("CARGO_BIN_EXE_denim");

    // 1. Interleaved stderr and stdout arrive in write order through `denim run`.
    let p1 = dir.join("interleave.den");
    fs::write(
        &p1,
        "\
fn main() {
    eprint(\"e1\")
    print(\"o1\")
    eprint(\"e2\")
    print(\"o2\")
}
",
    )
    .expect("write interleave.den");
    let out1 = Command::new("/bin/sh")
        .env("DENIM_CACHE_DIR", &cache_dir)
        .args([
            "-c",
            &format!("\"{denim_bin}\" run \"{}\" 2>&1", p1.display()),
        ])
        .output()
        .expect("run interleave");
    assert!(
        out1.status.success(),
        "interleave failed:\n{}",
        String::from_utf8_lossy(&out1.stdout)
    );
    assert_eq!(
        String::from_utf8_lossy(&out1.stdout),
        "e1\no1\ne2\no2\n",
        "stderr and stdout must stay in write order"
    );

    // 2. Trapping program keeps write order before the trap and still prints the call stack.
    let p2 = dir.join("trap_order.den");
    fs::write(
        &p2,
        "\
fn boom() {
    panic(\"kaboom\")
}
fn main() {
    eprint(\"before-err\")
    print(\"before-out\")
    boom()
}
",
    )
    .expect("write trap_order.den");
    let out2 = Command::new("/bin/sh")
        .env("DENIM_CACHE_DIR", &cache_dir)
        .args([
            "-c",
            &format!("\"{denim_bin}\" run \"{}\" 2>&1", p2.display()),
        ])
        .output()
        .expect("run trap_order");
    assert_eq!(out2.status.code(), Some(70));
    let merged = String::from_utf8_lossy(&out2.stdout);
    assert!(
        merged.starts_with("before-err\nbefore-out\n"),
        "expected stderr/stdout in write order before trap:\n{merged}"
    );
    assert!(
        merged.contains("trap: kaboom\n") && !merged.contains("denim-trap-frames:"),
        "expected clean trap line without raw marker:\n{merged}"
    );
    assert!(
        merged.contains("boom") && merged.contains("main"),
        "expected symbolized trap call stack:\n{merged}"
    );
}

#[cfg(unix)]
#[test]
fn denim_run_reports_signal_crash_and_exits_128_plus_sig() {
    let source = "fn main() {}\n";
    let tmp = TempDir::new("sigsegv");
    let cache_dir = tmp.0.join("cache");
    let pk = tmp.0.join("sig.den");
    fs::write(&pk, source).expect("write pk");

    let warm = crate::common::denim_cmd()
        .env("DENIM_CACHE_DIR", &cache_dir)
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
    let debug_cache = cache_dir.join("debug");
    for entry in fs::read_dir(&debug_cache)
        .expect("read debug cache dir")
        .flatten()
    {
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

    let crashed = crate::common::denim_cmd()
        .env("DENIM_CACHE_DIR", &cache_dir)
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

#[test]
fn g2_failed_rule_traps_show_all_referenced_values_under_sanitizers() {
    let dir = temp_dir("g2-rule-values");

    // 1. Parameter Cmp rule: `hi >= lo` shows both `hi` and `lo`.
    let corpus_src = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/run/185_m5c_g2_trap_rule_both_values.den");
    let (_, run1, san1) = build_emit_and_run_san(&corpus_src, &dir, "g2_param_cmp");
    assert_eq!(run1.status.code(), Some(70));
    assert_eq!(san1.status.code(), Some(70));
    assert!(
        String::from_utf8_lossy(&san1.stderr).contains("rule failed: hi >= lo (hi = 0, lo = 10)"),
        "expected both param values in trap:\n{}",
        String::from_utf8_lossy(&san1.stderr)
    );

    // 2. Parameter Range rule: `x in lo..=hi` shows `x`, `lo`, and `hi`.
    let range_src = dir.join("g2_param_range.den");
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
    .expect("write g2_param_range.den");
    let (_, _, san2) = build_emit_and_run_san(&range_src, &dir, "g2_param_range");
    assert_eq!(san2.status.code(), Some(70));
    assert!(
        String::from_utf8_lossy(&san2.stderr)
            .contains("rule failed: x in lo..=hi (x = 5, lo = 10, hi = 20)"),
        "expected range endpoint values in trap:\n{}",
        String::from_utf8_lossy(&san2.stderr)
    );

    // 3. Struct field rule referencing sibling scalar & sibling `.len`.
    let struct_src = dir.join("g2_struct_field.den");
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
    .expect("write g2_struct_field.den");
    let (_, _, san3) = build_emit_and_run_san(&struct_src, &dir, "g2_struct_field");
    assert_eq!(san3.status.code(), Some(70));
    assert!(
        String::from_utf8_lossy(&san3.stderr)
            .contains("rule failed: pos <= items.len (pos = 5, items.len = 2)"),
        "expected field and `.len` values in trap:\n{}",
        String::from_utf8_lossy(&san3.stderr)
    );

    // 4. Return Range rule referencing parameter bounds.
    let ret_src = dir.join("g2_ret_range.den");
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
    .expect("write g2_ret_range.den");
    let (_, _, san4) = build_emit_and_run_san(&ret_src, &dir, "g2_ret_range");
    assert_eq!(san4.status.code(), Some(70));
    assert!(
        String::from_utf8_lossy(&san4.stderr)
            .contains("rule failed: result in lo..=hi (result = 99, lo = 0, hi = 10)"),
        "expected return rule values in trap:\n{}",
        String::from_utf8_lossy(&san4.stderr)
    );
}

#[test]
fn trap_dependency_package_three_frames_mark_and_known_missing() {
    let dir = temp_dir("trap_dep_stack");
    let dep_dir = dir.join("dep");
    let app_dir = dir.join("app");
    fs::create_dir_all(dep_dir.join("src")).expect("mkdir dep/src");
    fs::create_dir_all(app_dir.join("src")).expect("mkdir app/src");

    fs::write(
        dep_dir.join("package.toml"),
        "[package]\nname = \"dep\"\nversion = \"0.4.1\"\n",
    )
    .expect("write dep package.toml");
    fs::write(
        dep_dir.join("src/tokens.den"),
        "pub fn token_at(tokens: []int, i: int) -> int {\n    if i < 0 {\n        return 0\n    }\n    return tokens[i]\n}\n",
    )
    .expect("write dep/tokens.den");
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n\n[deps]\ndep = { path = \"../dep\" }\n",
    )
    .expect("write app package.toml");
    fs::write(
        app_dir.join("src/main.den"),
        "use dep\n\nfn load_config(i: int) -> int {\n    xs := [10, 20, 30]\n    return dep.token_at(xs, i)\n}\n\nfn main() {\n    print(\"{load_config(8)}\")\n}\n",
    )
    .expect("write app/main.den");

    let run = crate::common::denim_cmd()
        .current_dir(&app_dir)
        .args(["run", "."])
        .output()
        .expect("denim run .");
    assert!(!run.status.success(), "expected runtime bounds trap");
    let stderr = String::from_utf8_lossy(&run.stderr);
    let lines: Vec<&str> = stderr.lines().collect();

    assert!(
        lines[0].contains("tokens.den:5: trap: index 8 is out of bounds for length 3"),
        "unexpected first trap line:\n{stderr}"
    );
    assert!(
        !stderr.contains("denim-trap-frames:"),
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
            && frame_lines[0].contains("tokens.den:5")
            && frame_lines[0].contains("package dep 0.4.1"),
        "unexpected frame 0:\n{stderr}"
    );
    assert!(
        frame_lines[1].contains("in load_config")
            && frame_lines[1].contains("main.den:5")
            && frame_lines[1].contains("← called from your code"),
        "unexpected frame 1:\n{stderr}"
    );
    assert!(
        frame_lines[2].contains("in main")
            && frame_lines[2].contains("main.den:9")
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
    let no_sym = crate::common::denim_cmd()
        .current_dir(&app_dir)
        .env("PATH", "")
        .args(["run", "."])
        .output()
        .expect("denim run . with empty PATH");
    assert!(!no_sym.status.success());
    let no_sym_stderr = String::from_utf8_lossy(&no_sym.stderr);
    assert_eq!(
        no_sym_stderr.lines().count(),
        1,
        "without a symbolizer, trap must print first line only:\n{no_sym_stderr}"
    );
    assert!(no_sym_stderr.contains("tokens.den:5: trap: index 8 is out of bounds for length 3"));
}

#[test]
fn trap_binary_run_directly_prints_one_line_only() {
    let dir = temp_dir("trap_direct_bin");
    let src_path = dir.join("oob.den");
    let bin_path = dir.join("oob_bin");
    fs::write(
        &src_path,
        "fn at(xs: []int, i: int) -> int {\n    if 0 == 1 { return 0 }\n    return xs[i]\n}\n\nfn main() {\n    xs := [10, 20, 30]\n    print(\"{at(xs, 8)}\")\n}\n",
    )
    .expect("write oob.den");

    let build = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["build", "oob.den", "-o", "oob_bin"])
        .output()
        .expect("denim build");
    assert!(
        build.status.success(),
        "denim build failed:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );

    let direct = Command::new(&bin_path)
        .env_remove("DENIM_TRAP_FRAMES")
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
        "oob.den:3: trap: index 8 is out of bounds for length 3"
    );
}

#[test]
fn trap_overflow_shows_both_operands() {
    let dir = temp_dir("trap_ovf_operands");
    let src_path = dir.join("ovf.den");
    fs::write(
        &src_path,
        "fn add(a: i64, b: i64) -> i64 {\n    return a + b\n}\n\nfn main() {\n    print(\"{add(i64(7), i64(9223372036854775807))}\")\n}\n",
    )
    .expect("write ovf.den");

    let run = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["run", "ovf.den"])
        .output()
        .expect("denim run ovf.den");
    assert!(!run.status.success(), "expected overflow trap");
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(
        stderr.contains("ovf.den:2: trap: 7 + 9223372036854775807 overflows i64"),
        "expected overflow trap showing both operands:\n{stderr}"
    );
}

#[test]
fn r7_split_assert_and_req_trap_frame_line_and_missing_match_second_part() {
    let dir = temp_dir("r7_split_trap");

    // 1. Body `assert(i >= 0 && i < xs.len)` with both parts unproved, failing part 2.
    let body_pk = dir.join("body_assert.den");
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
    .expect("write body_assert.den");

    let run_body = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["run", "body_assert.den"])
        .output()
        .expect("denim run body_assert.den");
    assert!(!run_body.status.success(), "expected assert trap");
    let stderr = String::from_utf8_lossy(&run_body.stderr);
    assert!(
        stderr
            .contains("body_assert.den:5: trap: assertion failed: i < xs.len (i = 6, xs.len = 3)"),
        "expected part-2 assert trap on line 5:\n{stderr}"
    );
    assert!(
        stderr.contains("in main") && stderr.contains("body_assert.den:5\n"),
        "expected frame on assert's exact line 5 (not 6):\n{stderr}"
    );
    assert!(
        stderr.contains("missing  i < xs.len") && !stderr.contains("missing  i >= 0"),
        "expected missing line for failing part 2 (`i < xs.len`):\n{stderr}"
    );
}

#[test]
fn r7_nested_call_trap_checks_every_frame_line() {
    let dir = temp_dir("r7_nested_trap");

    // 1. Nested call where `mid` breaks `get`'s split requirement on part 2 (both parts unproved).
    let req_pk = dir.join("nested_req.den");
    fs::write(
        &req_pk,
        "use std.os\n\
         pub fn get(xs: []int, i: int) -> int {\n\
             assert(i >= 0 && i < xs.len)\n\
             return xs[i]\n\
         }\n\
         fn mid(i: int) -> int {\n\
             if 0 == 1 { return 0 }\n\
             arr := [10, 20, 30]\n\
             v := get(arr[..], i)\n\
             return v\n\
         }\n\
         fn main() {\n\
             i := 7 - os.args().len\n\
             print(\"{mid(i)}\")\n\
         }\n",
    )
    .expect("write nested_req.den");

    let run_req = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["run", "nested_req.den"])
        .output()
        .expect("denim run nested_req.den");
    assert!(!run_req.status.success(), "expected requirement trap");
    let stderr = String::from_utf8_lossy(&run_req.stderr);
    assert!(
        stderr
            .contains("nested_req.den:9: trap: requirement failed: i < xs.len (i = 6, xs.len = 3)"),
        "expected part-2 requirement trap on line 9:\n{stderr}"
    );
    assert!(
        stderr.contains("in mid") && stderr.contains("nested_req.den:9\n"),
        "expected `mid` frame on call line 8 (not 9):\n{stderr}"
    );
    assert!(
        stderr.contains("in main") && stderr.contains("nested_req.den:14\n"),
        "expected `main` frame on call line 14:\n{stderr}"
    );
    assert!(
        stderr.contains("missing  i < xs.len") && !stderr.contains("missing  i >= 0"),
        "expected missing line for failing part 2 (`i < xs.len`):\n{stderr}"
    );

    // 2. Deeper nested call trapping inside callee body `assert`: check all three frame lines.
    let deep_pk = dir.join("deep_nested.den");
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
    .expect("write deep_nested.den");

    let run_deep = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["run", "deep_nested.den"])
        .output()
        .expect("denim run deep_nested.den");
    assert!(!run_deep.status.success(), "expected deep assert trap");
    let stderr = String::from_utf8_lossy(&run_deep.stderr);
    assert!(
        stderr.contains("deep_nested.den:4: trap: assertion failed: x > 5 (x = 1)"),
        "expected inner assert trap on line 4:\n{stderr}"
    );
    assert!(
        stderr.contains("in inner") && stderr.contains("deep_nested.den:4\n"),
        "expected `inner` frame on line 4:\n{stderr}"
    );
    assert!(
        stderr.contains("in outer") && stderr.contains("deep_nested.den:8\n"),
        "expected `outer` frame on line 8:\n{stderr}"
    );
    assert!(
        stderr.contains("in main") && stderr.contains("deep_nested.den:13\n"),
        "expected `main` frame on line 13:\n{stderr}"
    );
}

#[test]
fn r7_refuted_split_req_and_struct_double_move_diagnostics() {
    let dir = temp_dir("r7_reject_diags");

    let req_pk = dir.join("bad_req.den");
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
    .expect("write bad_req.den");
    let req_out = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "bad_req.den"])
        .output()
        .expect("denim check bad_req.den");
    assert!(!req_out.status.success(), "expected refuted req error");
    let req_err = String::from_utf8_lossy(&req_out.stderr);
    assert!(
        req_err.contains("call violates requirement of `get`: `i < xs.len`"),
        "expected failing split requirement part in error:\n{req_err}"
    );

    let mv_pk = dir.join("double_move_struct.den");
    fs::write(
        &mv_pk,
        "struct P {\n\
             a: [..]int\n\
             b: [..]int\n\
         }\n\
         fn main() {\n\
             a := [..]int{1, 2}\n\
             p := P{a: own a, b: own a}\n\
             print(\"{p.a.len}\")\n\
         }\n",
    )
    .expect("write double_move_struct.den");
    let mv_out = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "double_move_struct.den"])
        .output()
        .expect("denim check double_move_struct.den");
    assert!(!mv_out.status.success(), "expected double move error");
    let mv_err = String::from_utf8_lossy(&mv_out.stderr);
    assert!(
        mv_err.contains("`a` is moved twice in this expression")
            && !mv_err.contains("in this call"),
        "expected `in this expression` for struct double move:\n{mv_err}"
    );
}

fn s2_proc_run_source(sub_str: &str) -> String {
    format!(
        "\
use std.proc

fn exit_code(e: proc.Exit) -> int {{
    return switch e {{
        case proc.Exit.Code(c): c
        case proc.Exit.Signal(s): -s
    }}
}}

fn main() {{
    r1 := proc.run(proc.Cmd{{
        bin: \"/bin/echo\",
        args: [..]string{{\"hello\", \"denim\"}},
        dir: None,
        input: \"\",
    }}) or e {{
        print(\"r1 err {{e}}\")
        return
    }}
    print(\"r1:{{exit_code(r1.exit)}}:{{r1.stdout}}|{{r1.stderr}}\")

    r2 := proc.run(proc.Cmd{{
        bin: \"/bin/cat\",
        args: [..]string{{}},
        dir: None,
        input: \"line1\\nline2\",
    }}) or e {{
        print(\"r2 err {{e}}\")
        return
    }}
    print(\"r2:{{exit_code(r2.exit)}}:{{r2.stdout}}\")

    r3 := proc.run(proc.Cmd{{
        bin: \"/bin/cat\",
        args: [..]string{{\"note.txt\"}},
        dir: Some(\"{sub_str}\"),
        input: \"\",
    }}) or e {{
        print(\"r3 err {{e}}\")
        return
    }}
    print(\"r3:{{exit_code(r3.exit)}}:{{r3.stdout}}\")

    r4 := proc.run(proc.Cmd{{
        bin: \"/bin/test\",
        args: [..]string{{\"a\", \"=\", \"b\"}},
        dir: None,
        input: \"\",
    }}) or e {{
        print(\"r4 err {{e}}\")
        return
    }}
    print(\"r4:{{exit_code(r4.exit)}}\")

    r5 := proc.run(proc.Cmd{{
        bin: \"/bin/cat\",
        args: [..]string{{\"/nonexistent_denim_proc_file_xyz\"}},
        dir: None,
        input: \"\",
    }}) or e {{
        print(\"r5 err {{e}}\")
        return
    }}
    has_err := r5.stderr.len > 0
    print(\"r5:{{exit_code(r5.exit)}}:{{has_err}}\")

    switch proc.run(proc.Cmd{{
        bin: \"/nonexistent_denim_proc_binary_xyz\",
        args: [..]string{{}},
        dir: None,
        input: \"\",
    }}) {{
    case Ok(_):
        print(\"r6:unexpected_ok\")
    case Err(proc.Error.NotFound(_)):
        print(\"r6:NotFound\")
    case Err(_):
        print(\"r6:other_err\")
    }}
}}
"
    )
}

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
    let src_path = dir.0.join("proc_test.den");
    fs::write(&src_path, src).expect("write proc_test.den");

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
r1:0:hello denim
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
    case Err(fs.Error.NotFound(_)):
        print(\"missing:NotFound\")
    case Err(_):
        print(\"missing:other_err\")
    }}
}}
"
    );
    let src_path = dir.0.join("list_test.den");
    fs::write(&src_path, src).expect("write list_test.den");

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

/// Runs `bin` in `dir` allowed only `files` open descriptors, so that one left open in a loop
/// makes a later open fail.
#[cfg(unix)]
fn run_with_few_descriptors(bin: &Path, dir: &Path, files: u32) -> Output {
    Command::new("/bin/sh")
        .args(["-c", "ulimit -n \"$1\" && exec \"$0\""])
        .arg(bin)
        .arg(files.to_string())
        .current_dir(dir)
        .output()
        .expect("run with few descriptors")
}

#[cfg(unix)]
#[test]
fn fs_calls_leave_no_descriptor_open_on_success_or_failure() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("fs_descriptors");
    let src_path = dir.0.join("descriptors.den");
    // Every path is under the test's folder: the plain runs start in the crate's.
    let src = "\
use std.fs

fn once(round: int) -> Result[void, fs.Error] {
    fs.write(\"@/f\", \"text\")?
    _ := fs.read(\"@/f\")?
    _ := fs.read_bytes(\"@/f\")?
    _ := fs.open(\"@/f\")?
    _ := fs.create(\"@/g\")?
    _ := fs.open_append(\"@/g\")?
    s := fs.open(\"@/f\")?
    switch s.close() {
        case Ok:
        case Err(_):
            print(\"close failed\")
    }
    fs.copy(\"@/f\", \"@/g\")?
    _ := fs.list(\"@\")?
    d := fs.dir(\"@\")?
    for _ in d {
        break
    }
    c := fs.dir(\"@\")?
    c.close()?
    _ := fs.real_path(\"@/f\")?
    fs.set_len(\"@/f\", 2)?
    switch fs.read(\"@\") {
        case Ok(_):
            print(\"read a folder\")
        case Err(_):
    }
    switch fs.write(\"@\", \"x\") {
        case Ok:
            print(\"wrote a folder\")
        case Err(_):
    }
    switch fs.dir(\"@/f\") {
        case Ok(_):
            print(\"listed a file\")
        case Err(_):
    }
    switch fs.open(\"@/missing\") {
        case Ok(_):
            print(\"opened nothing\")
        case Err(_):
    }
    switch fs.copy(\"@/f\", \"@/no/where\") {
        case Ok:
            print(\"copied nowhere\")
        case Err(_):
    }
    return
}

fn main() {
    for round in 0..300 {
        switch once(round) {
            case Ok:
            case Err(e):
                print(\"round {round}: {e}\")
                return
        }
    }
    print(\"done\")
}
";
    let root = dir.0.to_string_lossy();
    fs::write(&src_path, src.replace('@', &root)).expect("write descriptors.den");

    let (_, run, san_run) = build_emit_and_run_san(&src_path, &dir.0, "fs_descriptors");
    assert!(run.status.success() && san_run.status.success());
    for bin in ["fs_descriptors", "fs_descriptors_san"] {
        let out = run_with_few_descriptors(&dir.0.join(bin), &dir.0, 24);
        assert!(
            out.status.success(),
            "{bin}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&out.stdout), "done\n", "{bin}");
    }
}

#[cfg(unix)]
#[test]
fn proc_calls_leave_no_descriptor_or_zombie_and_survive_a_closed_input() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("proc_descriptors");
    let src_path = dir.0.join("children.den");
    // Nothing is printed until the end, so only `std.proc` itself keeps a closed pipe from
    // ending the program.
    fs::write(
        &src_path,
        "\
use std.proc

fn command(script: string, own input: string) -> proc.Cmd {
    return proc.Cmd{bin: \"/bin/sh\", args: [..]string{\"-c\", script.clone()}, dir: None, env: None, input: own input}
}

fn main() {
    mut bytes := [..]u8{}
    for _ in 0..300000 {
        bytes.push('k')
    }
    long := bytes[..].raw_str().clone()
    mut failures := 0
    for _ in 0..40 {
        switch proc.status(command(\"exec 0<&-; exit 0\", long.clone())) {
            case Ok(_):
            case Err(_):
                failures += 1
        }
        switch proc.run(command(\"exit 0\", long.clone())) {
            case Ok(_):
            case Err(_):
                failures += 1
        }
        switch proc.run(proc.Cmd{bin: \"no-such-program\", args: [..]string{}, dir: None, env: None, input: \"x\"}) {
            case Ok(_):
                failures += 1
            case Err(_):
        }
        switch proc.status(proc.Cmd{bin: \"/bin/sh\", args: [..]string{}, dir: \"/no-such-folder\", env: None, input: \"x\"}) {
            case Ok(_):
                failures += 1
            case Err(_):
        }
    }
    zombies := proc.run(command(\"ps -A -o ppid=,stat= | awk -v p=$PPID '$1 == p && $2 ~ /Z/' | wc -l | tr -d ' '\", \"\")) or _ { return }
    print(\"failures {failures} zombies {zombies.stdout}\")
}
",
    )
    .expect("write children.den");

    let (_, run, san_run) = build_emit_and_run_san(&src_path, &dir.0, "proc_descriptors");
    assert!(run.status.success() && san_run.status.success());
    for bin in ["proc_descriptors", "proc_descriptors_san"] {
        let out = run_with_few_descriptors(&dir.0.join(bin), &dir.0, 40);
        assert!(
            out.status.success(),
            "{bin}: {:?}\n{}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(
            String::from_utf8_lossy(&out.stdout),
            "failures 0 zombies 0\n\n",
            "{bin}"
        );
    }
}

#[test]
fn s4_proc_run_tight_limit_returns_out_of_memory_under_san() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("s4_proc_oom");
    let src_path = dir.0.join("proc_oom.den");
    fs::write(
        &src_path,
        "\
use std.mem
use std.proc

fn main() {
    cmd := proc.Cmd{
        bin: \"/bin/echo\",
        args: [..]string{\"a long line that will exceed the tiny allocator limit\"},
        dir: None,
        input: \"\",
    }
    mut lim := mem.Limit.new(8)
    with Alloc = lim.alloc() {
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
    .expect("write proc_oom.den");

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

#[test]
fn s4_fs_list_on_fake_disk_under_san() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("s4_fake_fs_list");
    let src_path = dir.0.join("fake_list.den");
    fs::write(
        &src_path,
        "\
use std.sim
use std.fs

fn main() {
    mut disk := sim.Disk.new()
    disk.add(\"root/z.txt\", \"z\")
    disk.add(\"root/sub/b.txt\", \"b\")
    disk.add(\"root/sub/a.txt\", \"a\")
    disk.add(\"root/a.txt\", \"a\")
    disk.add(\"other/x.txt\", \"x\")
    with Fs = disk.fs() {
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
        case Err(fs.Error.NotFound(p)):
            print(\"missing:NotFound:{p}\")
        case Err(_):
            print(\"missing:other_err\")
        }
    }
}
",
    )
    .expect("write fake_list.den");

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
missing:NotFound:missing
";
        assert_eq!(
            String::from_utf8_lossy(&out.stdout),
            expected,
            "mismatch in {label} run"
        );
    }
}

#[test]
fn r8_known_lines_trap_exact_text_no_temps_or_duplicates() {
    let dir = temp_dir("r8_known_trap");

    let req_pk = dir.join("req.den");
    fs::write(
        &req_pk,
        "use std.os\n\
         pub fn get(xs: []int, i: int) -> int {\n\
             assert(i >= 0 && i < xs.len)\n\
             return xs[i]\n\
         }\n\
         fn mid(i: int) -> int {\n\
             if 0 == 1 { return 0 }\n\
             arr := [10, 20, 30]\n\
             v := get(arr[..], i)\n\
             return v\n\
         }\n\
         fn main() {\n\
             i := 7 - os.args().len\n\
             print(\"{mid(i)}\")\n\
         }\n",
    )
    .expect("write req.den");

    let run = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["run", "req.den"])
        .output()
        .expect("denim run req.den");
    assert!(!run.status.success(), "expected requirement trap");
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert_eq!(
        stderr,
        "\
req.den:9: trap: requirement failed: i < xs.len (i = 6, xs.len = 3)
  in mid   req.den:9
  in main  req.den:14
  known    i >= 0 (line 9)
  known    xs.len == 3 (line 9)
  missing  i < xs.len
",
        "unexpected trap output:\n{stderr}"
    );

    let body_pk = dir.join("body.den");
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
    .expect("write body.den");

    let run_body = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["run", "body.den"])
        .output()
        .expect("denim run body.den");
    assert!(!run_body.status.success(), "expected assert trap");
    let body_stderr = String::from_utf8_lossy(&run_body.stderr);
    assert_eq!(
        body_stderr,
        "\
body.den:5: trap: assertion failed: i < xs.len (i = 6, xs.len = 3)
  in main  body.den:5
  known    i in 0..=7 (line 5)
  known    xs.len == 3 (line 5)
  missing  i < xs.len
",
        "unexpected body trap output:\n{body_stderr}"
    );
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
    let build = crate::common::denim_cmd()
        .args([
            "build",
            "--emit-c",
            c_path.to_str().unwrap(),
            "-o",
            bin.to_str().unwrap(),
            src_path.to_str().unwrap(),
        ])
        .output()
        .expect("denim build");
    assert!(
        build.status.success(),
        "denim build failed:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let san_bin = dir.join(format!("{stem}_san"));
    let cc = Command::new("clang")
        .args(crate::common::emitted_shims(&c_path))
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
            "-DDENIM_CHECK_LEAKS",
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
    let src_path = dir.0.join("pipe_echo.den");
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
    .expect("write pipe_echo.den");

    // Verify `buf[0..n]` after `read` is proved & certified with 0 runtime checks.
    let report = crate::common::denim_cmd()
        .env("DENIM_STRICT_CERTIFY", "1")
        .args(["report", "--short", src_path.to_str().unwrap()])
        .output()
        .expect("denim report");
    assert!(
        report.status.success(),
        "denim report failed:\n{}",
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

#[test]
fn r14_pipe_large_write_over_64kb_arrives_whole_under_san() {
    use std::io::Read;
    use std::process::Stdio;

    if !clang_available() {
        return;
    }
    let dir = TempDir::new("r14_large_write");
    let src_path = dir.0.join("large_write.den");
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
    .expect("write large_write.den");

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

#[test]
fn r14_trap_and_main_err_order_after_stdout_pipe() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("r14_err_order");
    let err_pk = dir.0.join("main_err.den");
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
    .expect("write main_err.den");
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

    let trap_pk = dir.0.join("trap_order.den");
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
    .expect("write trap_order.den");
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

#[test]
fn r14_stream_read_builds_with_no_hint_and_std_locations_name_std_file() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("r14_read_no_hint");
    let pk = dir.0.join("echo.den");
    fs::write(
        &pk,
        "\
use std.io

fn main() -> Result[void, io.Error] {
    mut buf := [64]u8{}
    n := io.stdin().read(mut buf)?
    _ := io.stdout().write(buf[0..n])?
    return
}
",
    )
    .expect("write echo.den");
    let out_bin = dir.0.join("echo");
    let out_c = dir.0.join("echo.c");

    let build = crate::common::denim_cmd()
        .current_dir(&dir.0)
        .args([
            "build",
            "echo.den",
            "--emit-c",
            &out_c.to_string_lossy(),
            "-o",
            &out_bin.to_string_lossy(),
        ])
        .output()
        .expect("denim build echo.den");
    assert!(
        build.status.success(),
        "denim build failed:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let build_err = String::from_utf8_lossy(&build.stderr);
    assert!(
        build_err.is_empty(),
        "expected no hint or stderr when building program calling Input.read:\n{build_err}"
    );
    assert_eq!(
        String::from_utf8_lossy(&build.stdout),
        "built echo.den: 1 check, 1 proved, 0 run at runtime\n"
    );

    let c_text = fs::read_to_string(&out_c).expect("read emitted echo.c");
    assert!(
        c_text.contains("\"std/io/io.den\""),
        "expected Input.read #line locations to name std/io/io.den:\n{c_text}"
    );
    assert!(
        !c_text.contains("denim_rt_trap(\"echo.den\",")
            && !c_text.contains("denim_rt_trap(\"std/io/io.den\","),
        "Input.read must not emit runtime traps:\n{c_text}"
    );

    let check = crate::common::denim_cmd()
        .current_dir(&dir.0)
        .args(["check", "echo.den"])
        .output()
        .expect("denim check echo.den");
    assert!(check.status.success());
    assert!(
        check.stderr.is_empty(),
        "expected no hint from denim check:\n{}",
        String::from_utf8_lossy(&check.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&check.stdout),
        "checked echo.den: 1 check, 1 proved, 0 run at runtime\n"
    );

    let report = crate::common::denim_cmd()
        .current_dir(&dir.0)
        .args(["report", "echo.den"])
        .output()
        .expect("denim report echo.den");
    assert!(report.status.success());
    assert!(report.stderr.is_empty());
    assert_eq!(
        without_std_unsafe(&String::from_utf8_lossy(&report.stdout)),
        "echo.den: 1 check, 1 proved, 0 run at runtime\n"
    );

    let json = crate::common::denim_cmd()
        .current_dir(&dir.0)
        .args(["check", "--json", "echo.den"])
        .output()
        .expect("denim check --json echo.den");
    assert!(json.status.success());
    let json_text = String::from_utf8_lossy(&json.stdout);
    assert!(
        json_text.contains("\"diagnostics\": []"),
        "expected no hints in JSON output:\n{json_text}"
    );
}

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
    let src_path = dir.0.join("pipe_lines.den");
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
    .expect("write pipe_lines.den");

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

#[test]
fn mut_slices_overlap_proved_disjoint_or_trapped() {
    let dir = TempDir::new("mut_slice_overlap");

    let pair_pk = dir.0.join("pair_dyn.den");
    fs::write(
        &pair_pk,
        "use std.os\nfn main() {\n    mut arr := [10, 20, 30, 40]\n    i := os.args().len\n    j := if os.args().len > 2 then 2 else 1\n    mut a := arr[0..i]\n    mut b := arr[j..4]\n    if a.len > 0 { a[0] = 100 }\n    if b.len > 0 { b[0] = 200 }\n    print(\"{arr[0]},{arr[1]},{arr[2]},{arr[3]}\")\n}\n",
    )
    .unwrap();
    let pair_bin = build_r14_san_binary(&pair_pk, &dir.0, "pair_dyn");
    let ok_disjoint = Command::new(&pair_bin).output().unwrap();
    assert!(ok_disjoint.status.success());
    assert_eq!(
        String::from_utf8_lossy(&ok_disjoint.stdout),
        "100,200,30,40\n"
    );
    let bad_overlap = Command::new(&pair_bin).arg("x").output().unwrap();
    assert!(!bad_overlap.status.success());
    assert!(
        String::from_utf8_lossy(&bad_overlap.stderr)
            .contains("aliasing mutable borrow: ranges 0..2 and 1..4 overlap")
    );

    let split_pk = dir.0.join("split_proved.den");
    fs::write(
        &split_pk,
        "use std.os\nfn main() {\n    mut arr := [10, 20, 30, 40]\n    mid := if os.args().len > 1 then 2 else 1\n    mut left := arr[0..mid]\n    mut right := arr[mid..arr.len]\n    left[0] = 1\n    right[0] = 2\n    print(\"{arr[0]},{arr[1]},{arr[2]},{arr[3]}\")\n}\n",
    )
    .unwrap();
    let split_c = dir.0.join("split_proved.c");
    let split_bin = dir.0.join("split_proved_bin");
    let build = crate::common::denim_cmd()
        .args([
            "build",
            split_pk.to_str().unwrap(),
            "--emit-c",
            split_c.to_str().unwrap(),
            "-o",
            split_bin.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    assert!(
        !fs::read_to_string(&split_c)
            .unwrap()
            .contains("denim_rt_check_borrow_distinct")
    );
    let split_run = Command::new(&split_bin).arg("two").output().unwrap();
    assert!(split_run.status.success());
    assert_eq!(String::from_utf8_lossy(&split_run.stdout), "1,20,2,40\n");

    let ro_pk = dir.0.join("ro_overlap.den");
    fs::write(
        &ro_pk,
        "struct Pair { a: []int, b: []int }\nfn main() {\n    arr := [10, 20, 30]\n    with p := Pair{ a: arr[0..2], b: arr[1..3] } { print(\"{p.a[1]},{p.b[0]}\") }\n}\n",
    )
    .unwrap();
    let ro_bin = build_r14_san_binary(&ro_pk, &dir.0, "ro_overlap");
    let ro_out = Command::new(&ro_bin).output().unwrap();
    assert!(ro_out.status.success());
    assert_eq!(String::from_utf8_lossy(&ro_out.stdout), "20,20\n");
}

#[test]
fn mut_slice_args_overlap_proved_disjoint_or_trapped() {
    let dir = TempDir::new("mut_slice_args_overlap");

    let args_pk = dir.0.join("args_dyn.den");
    fs::write(
        &args_pk,
        "use std.os\nfn two(mut a: []int, mut b: []int) {\n    if a.len > 0 { a[0] = 100 }\n    if b.len > 0 { b[0] = 200 }\n}\nfn main() {\n    mut arr := [10, 20, 30, 40]\n    i := os.args().len\n    j := if os.args().len > 2 then 2 else 1\n    two(mut arr[0..i], mut arr[j..4])\n    print(\"{arr[0]},{arr[1]},{arr[2]},{arr[3]}\")\n}\n",
    )
    .unwrap();
    let args_bin = build_r14_san_binary(&args_pk, &dir.0, "args_dyn");
    let ok_disjoint = Command::new(&args_bin).output().unwrap();
    assert!(ok_disjoint.status.success());
    assert_eq!(
        String::from_utf8_lossy(&ok_disjoint.stdout),
        "100,200,30,40\n"
    );
    let bad_overlap = Command::new(&args_bin).arg("x").output().unwrap();
    assert!(!bad_overlap.status.success());
    assert!(
        String::from_utf8_lossy(&bad_overlap.stderr)
            .contains("aliasing mutable borrow: ranges 0..2 and 1..4 overlap")
    );

    let method_pk = dir.0.join("method_dyn.den");
    fs::write(
        &method_pk,
        "use std.os\nstruct W {\n    xs: []int\n\n    fn mix(mut self, mut other: []int) {\n        if self.xs.len > 0 && other.len > 0 { other[0] = self.xs[0] + 1 }\n    }\n}\nfn main() {\n    mut arr := [10, 20, 30, 40]\n    i := os.args().len\n    j := if os.args().len > 2 then 2 else 1\n    mut w := W{xs: arr[0..i]}\n    w.mix(mut arr[j..4])\n    print(\"{arr[0]},{arr[1]},{arr[2]},{arr[3]}\")\n}\n",
    )
    .unwrap();
    let method_bin = build_r14_san_binary(&method_pk, &dir.0, "method_dyn");
    let method_ok = Command::new(&method_bin).output().unwrap();
    assert!(method_ok.status.success());
    assert_eq!(String::from_utf8_lossy(&method_ok.stdout), "10,11,30,40\n");
    let method_bad = Command::new(&method_bin).arg("x").output().unwrap();
    assert!(!method_bad.status.success());
    assert!(
        String::from_utf8_lossy(&method_bad.stderr)
            .contains("aliasing mutable borrow: ranges 0..2 and 1..4 overlap")
    );

    let split_pk = dir.0.join("args_split_proved.den");
    fs::write(
        &split_pk,
        "use std.os\nfn two(mut a: []int, mut b: []int) {\n    if a.len > 0 { a[0] = 1 }\n    if b.len > 0 { b[0] = 2 }\n}\nfn main() {\n    mut arr := [10, 20, 30, 40]\n    mid := if os.args().len > 1 then 2 else 1\n    two(mut arr[0..mid], mut arr[mid..arr.len])\n    print(\"{arr[0]},{arr[1]},{arr[2]},{arr[3]}\")\n}\n",
    )
    .unwrap();
    let split_c = dir.0.join("args_split_proved.c");
    let split_bin = dir.0.join("args_split_proved_bin");
    let build = crate::common::denim_cmd()
        .args([
            "build",
            split_pk.to_str().unwrap(),
            "--emit-c",
            split_c.to_str().unwrap(),
            "-o",
            split_bin.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    assert!(
        !fs::read_to_string(&split_c)
            .unwrap()
            .contains("denim_rt_check_borrow_distinct")
    );
    let split_run = Command::new(&split_bin).arg("two").output().unwrap();
    assert!(split_run.status.success());
    assert_eq!(String::from_utf8_lossy(&split_run.stdout), "1,20,2,40\n");

    let param_pk = dir.0.join("param_disjoint.den");
    fs::write(
        &param_pk,
        "fn two(mut a: []int, mut b: []int) {\n    if a.len > 0 { a[0] = 100 }\n    if b.len > 0 { b[0] = 200 }\n}\nfn split(mut v: []int) {\n    if v.len >= 4 {\n        two(mut v[0..2], mut v[2..4])\n    }\n}\nfn main() {\n    mut arr := [10, 20, 30, 40]\n    split(mut arr)\n    print(\"{arr[0]},{arr[1]},{arr[2]},{arr[3]}\")\n}\n",
    )
    .unwrap();
    let param_bin = build_r14_san_binary(&param_pk, &dir.0, "param_disjoint");
    let param_out = Command::new(&param_bin).output().unwrap();
    assert!(param_out.status.success());
    assert_eq!(
        String::from_utf8_lossy(&param_out.stdout),
        "100,20,200,40\n"
    );
}

#[test]
fn trap_identifies_exact_check_on_same_line() {
    let dir = TempDir::new("trap_exact_check");

    // Two bounds checks on one line (`a[i] + b[j]`): first passes, second fails.
    let two_idx = dir.0.join("two_idx.den");
    fs::write(
        &two_idx,
        "\
fn sum(a: []int, i: int, b: []int, j: int) -> int {
    if 0 == 1 { return 0 }
    return a[i] + b[j]
}
fn main() {
    a := [1, 2, 3]
    b := [4, 5]
    print(\"{sum(a, 1, b, 9)}\")
}
",
    )
    .unwrap();
    let out_idx = crate::common::denim_cmd()
        .args(["run", two_idx.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(!out_idx.status.success());
    let err_idx = String::from_utf8_lossy(&out_idx.stderr);
    assert!(
        err_idx.contains("index 9 is out of bounds for length 2")
            && err_idx.contains("j < b.len")
            && !err_idx.contains("i < a.len"),
        "expected trap on second bounds check to name `j` and `b.len`, not `i` and `a.len`:\n{err_idx}"
    );
}

#[test]
fn closed_pipe_stream_returns_io_error() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("closed_pipe_stream");
    let stream_pk = dir.0.join("stream_pipe.den");
    let stream_bin = dir.0.join("stream_pipe_bin");
    fs::write(
        &stream_pk,
        "\
use std.io

fn main() {
    out := io.stdout()
    err := io.stderr()
    mut i := 0
    for i < 20000 {
        switch out.write(\"line {i} abcdefghijklmnopqrstuvwxyz0123456789\\n\") {
            case Ok(_):
            case Err(io.Error.Closed):
                _ := err.write(\"caught:Closed\\n\")
                return
            case Err(e):
                _ := err.write(\"caught:{e}\\n\")
                return
        }
        i += 1
    }
    _ := err.write(\"no_err\\n\")
}
",
    )
    .unwrap();
    let b1 = crate::common::denim_cmd()
        .args([
            "build",
            stream_pk.to_str().unwrap(),
            "-o",
            stream_bin.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        b1.status.success(),
        "{}",
        String::from_utf8_lossy(&b1.stderr)
    );
    let r1 = Command::new("/bin/sh")
        .args([
            "-c",
            &format!(
                "\"{}\" | /usr/bin/head -n 1 >/dev/null",
                stream_bin.display()
            ),
        ])
        .output()
        .unwrap();
    assert!(r1.status.success(), "{:?}", r1.status);
    assert_eq!(String::from_utf8_lossy(&r1.stderr), "caught:Closed\n");
}

#[test]
fn closed_pipe_print_dies_by_sigpipe() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("closed_pipe_print");
    let print_pk = dir.0.join("print_pipe.den");
    let print_bin = dir.0.join("print_pipe_bin");
    fs::write(
        &print_pk,
        "\
use std.io

fn main() {
    mut i := 0
    for i < 20000 {
        print(\"row {i} abcdefghijklmnopqrstuvwxyz0123456789\")
        i += 1
    }
    _ := io.stderr().write(\"unexpected_finish\\n\")
}
",
    )
    .unwrap();
    let b2 = crate::common::denim_cmd()
        .args([
            "build",
            print_pk.to_str().unwrap(),
            "-o",
            print_bin.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        b2.status.success(),
        "{}",
        String::from_utf8_lossy(&b2.stderr)
    );
    let r2 = Command::new("/bin/bash")
        .args([
            "-o",
            "pipefail",
            "-c",
            &format!(
                "\"{}\" | /usr/bin/head -n 1 >/dev/null",
                print_bin.display()
            ),
        ])
        .output()
        .unwrap();
    assert_eq!(
        r2.status.code(),
        Some(141),
        "expected SIGPIPE exit 141 under pipefail, got {:?}",
        r2.status
    );
    assert_eq!(String::from_utf8_lossy(&r2.stderr), "");
}

#[test]
fn os_exit_skips_defers() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("os_exit_r7");
    let exit_pk = dir.0.join("exit_test.den");
    let exit_bin = dir.0.join("exit_bin");
    fs::write(
        &exit_pk,
        "\
use std.os

fn die(code: int in 0..=255) -> never {
    os.exit(code)
}

fn pick(flag: bool) -> int {
    defer print(\"should_not_run\")
    if flag {
        print(\"before_exit\")
        die(42)
    }
    return 1
}

fn main() {
    v := pick(true)
    print(\"{v}\")
}
",
    )
    .unwrap();
    let b = crate::common::denim_cmd()
        .args([
            "build",
            exit_pk.to_str().unwrap(),
            "-o",
            exit_bin.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(b.status.success(), "{}", String::from_utf8_lossy(&b.stderr));
    let run = Command::new(&exit_bin).output().unwrap();
    assert_eq!(run.status.code(), Some(42));
    assert_eq!(String::from_utf8_lossy(&run.stdout), "before_exit\n");
}

#[test]
fn os_exit_runtime_out_of_range_traps() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("os_exit_oob");
    let oob_pk = dir.0.join("exit_oob.den");
    let oob_bin = dir.0.join("exit_oob_bin");
    fs::write(
        &oob_pk,
        "\
use std.os

fn main() {
    code := os.args().len + 255
    os.exit(code)
}
",
    )
    .unwrap();
    let b = crate::common::denim_cmd()
        .args([
            "build",
            oob_pk.to_str().unwrap(),
            "-o",
            oob_bin.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(b.status.success(), "{}", String::from_utf8_lossy(&b.stderr));
    let run = Command::new(&oob_bin).output().unwrap();
    assert_eq!(
        run.status.code(),
        Some(70),
        "expected runtime trap exit 70 for os.exit(256), got {:?}",
        run.status
    );
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(
        stderr.contains("rule failed: code in 0..=255"),
        "expected rule failure trap on stderr, got:\n{stderr}"
    );
}

#[test]
fn os_vars_lists_sorted_env_under_san() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("os_vars_r7");
    let vars_pk = dir.0.join("vars_test.den");
    fs::write(
        &vars_pk,
        "\
use std.os

fn str_lt(a: string, b: string) -> bool {
    ab := []u8(a)
    bb := []u8(b)
    mut i := 0
    for i < ab.len && i < bb.len {
        if ab[i] != bb[i] {
            return ab[i] < bb[i]
        }
        i += 1
    }
    return ab.len < bb.len
}

fn main() {
    vs := os.vars()
    mut found := \"\"
    mut prev := \"\"
    mut sorted := true
    for v in vs {
        if prev.len > 0 && str_lt(v.name, prev) {
            sorted = false
        }
        prev = v.name.clone()
        if v.name == \"DENIM_R7_TEST_VAR\" {
            found = v.value.clone()
        }
    }
    print(\"sorted={sorted} found={found}\")
}
",
    )
    .unwrap();
    let c_path = dir.0.join("vars_test.c");
    let san_bin = dir.0.join("vars_san");
    let emit = crate::common::denim_cmd()
        .args([
            "build",
            vars_pk.to_str().unwrap(),
            "--emit-c",
            c_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        emit.status.success(),
        "{}",
        String::from_utf8_lossy(&emit.stderr)
    );
    let cc = Command::new("clang")
        .args(crate::common::emitted_shims(&c_path))
        .args([
            "-std=c11",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-pedantic",
            "-fno-strict-aliasing",
            "-fsanitize=undefined,address",
            "-fno-omit-frame-pointer",
            "-DDENIM_CHECK_LEAKS",
            c_path.to_str().unwrap(),
            "-o",
            san_bin.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        cc.status.success(),
        "{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let san_run = Command::new(&san_bin)
        .env("DENIM_R7_TEST_VAR", "a=b=c")
        .output()
        .unwrap();
    assert!(
        san_run.status.success(),
        "{}",
        String::from_utf8_lossy(&san_run.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&san_run.stdout),
        "sorted=true found=a=b=c\n"
    );
}

#[test]
fn os_cwd_returns_current_folder_under_san() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("os_cwd_m8");
    let sub = dir.0.join("nested_folder");
    fs::create_dir_all(&sub).unwrap();
    let cwd_pk = dir.0.join("cwd_test.den");
    fs::write(
        &cwd_pk,
        "\
use std.os

fn main() {
    d := os.cwd()
    print(\"{d}\")
}
",
    )
    .unwrap();
    let c_path = dir.0.join("cwd_test.c");
    let san_bin = dir.0.join("cwd_san");
    let emit = crate::common::denim_cmd()
        .args([
            "build",
            cwd_pk.to_str().unwrap(),
            "--emit-c",
            c_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        emit.status.success(),
        "{}",
        String::from_utf8_lossy(&emit.stderr)
    );
    let cc = Command::new("clang")
        .args(crate::common::emitted_shims(&c_path))
        .args([
            "-std=c11",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-pedantic",
            "-fno-strict-aliasing",
            "-fsanitize=undefined,address",
            "-fno-omit-frame-pointer",
            "-DDENIM_CHECK_LEAKS",
            c_path.to_str().unwrap(),
            "-o",
            san_bin.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        cc.status.success(),
        "{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let san_run = Command::new(&san_bin).current_dir(&sub).output().unwrap();
    assert!(
        san_run.status.success(),
        "{}",
        String::from_utf8_lossy(&san_run.stderr)
    );
    let expected = fs::canonicalize(&sub).unwrap();
    assert_eq!(
        String::from_utf8_lossy(&san_run.stdout).trim(),
        expected.to_string_lossy()
    );

    let none_pk = dir.0.join("cwd_none.den");
    fs::write(
        &none_pk,
        "\
use std.mem
use std.os

fn main() {
    with Alloc = mem.none {
        _ := os.cwd()
    }
}
",
    )
    .unwrap();
    let chk = crate::common::denim_cmd()
        .args(["check", none_pk.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(!chk.status.success());
    let stderr = String::from_utf8_lossy(&chk.stderr);
    assert!(
        stderr.contains("alloc") || stderr.contains("mem.none"),
        "{stderr}"
    );
}

const PROC_R7_SRC: &str = "\
use std.os
use std.proc

fn show_exit(e: proc.Exit) -> string {
    return switch e {
        case proc.Exit.Code(c): \"code:{c}\"
        case proc.Exit.Signal(s): \"sig:{s}\"
    }
}

fn main() {
    r_env := proc.run(proc.Cmd{
        bin: \"/bin/sh\",
        args: [..]string{\"-c\", \"has_path=0; [ -n \\\"$PATH\\\" ] && has_path=1; printf '%s|%s|%s' \\\"$A\\\" \\\"$DENIM_OVERRIDE\\\" \\\"$has_path\\\"\"},
        dir: None,
        env: Some([..]os.Var{
            os.Var{ name: \"A\", value: \"1\" },
            os.Var{ name: \"DENIM_OVERRIDE\", value: \"after\" },
        }),
        input: \"\",
    }) or e {
        print(\"env err {e}\")
        return
    }
    print(\"env:{show_exit(r_env.exit)}:{r_env.stdout}\")

    r_empty := proc.run(proc.Cmd{
        bin: \"/bin/sh\",
        args: [..]string{\"-c\", \"has_path=0; [ -n \\\"$PATH\\\" ] && has_path=1; printf '%s|%s' \\\"$DENIM_OVERRIDE\\\" \\\"$has_path\\\"\"},
        dir: None,
        env: Some([..]os.Var{}),
        input: \"\",
    }) or e {
        print(\"empty err {e}\")
        return
    }
    print(\"empty:{show_exit(r_empty.exit)}:{r_empty.stdout}\")

    r_sig := proc.run(proc.Cmd{
        bin: \"/bin/sh\",
        args: [..]string{\"-c\", \"kill -9 $$\"},
        dir: None,
        input: \"\",
    }) or e {
        print(\"sig err {e}\")
        return
    }
    r_code := proc.run(proc.Cmd{
        bin: \"/bin/sh\",
        args: [..]string{\"-c\", \"exit 137\"},
        dir: None,
        input: \"\",
    }) or e {
        print(\"code err {e}\")
        return
    }
    print(\"kill:{show_exit(r_sig.exit)} exit137:{show_exit(r_code.exit)}\")

    switch proc.run(proc.Cmd{
        bin: \"/bin/pwd\",
        args: [..]string{},
        dir: Some(\"/no/such/denim_r7_dir_xyz\"),
        input: \"\",
    }) {
        case Ok(_): print(\"dir:ok\")
        case Err(proc.Error.BadDir(dir)): print(\"dir:BadDir:{dir}\")
        case Err(e): print(\"dir:{e}\")
    }
    switch proc.run(proc.Cmd{
        bin: \"/no/such/denim_r7_bin_xyz\",
        args: [..]string{},
        dir: None,
        input: \"\",
    }) {
        case Ok(_): print(\"bin:ok\")
        case Err(proc.Error.NotFound(bin)): print(\"bin:NotFound:{bin}\")
        case Err(e): print(\"bin:{e}\")
    }
}
";

#[test]
fn proc_env_exit_signal_and_bad_dir_vs_not_found_under_san() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("proc_r7");
    let src_path = dir.0.join("proc_r7.den");
    fs::write(&src_path, PROC_R7_SRC).unwrap();
    let bin = dir.0.join("proc_r7");
    let c_path = dir.0.join("proc_r7.c");
    let san_bin = dir.0.join("proc_r7_san");
    let b = crate::common::denim_cmd()
        .args([
            "build",
            src_path.to_str().unwrap(),
            "-o",
            bin.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(b.status.success(), "{}", String::from_utf8_lossy(&b.stderr));
    let emit = crate::common::denim_cmd()
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--emit-c",
            c_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        emit.status.success(),
        "{}",
        String::from_utf8_lossy(&emit.stderr)
    );
    let cc = Command::new("clang")
        .args(crate::common::emitted_shims(&c_path))
        .args([
            "-std=c11",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-pedantic",
            "-fno-strict-aliasing",
            "-fsanitize=undefined,address",
            "-fno-omit-frame-pointer",
            "-DDENIM_CHECK_LEAKS",
            c_path.to_str().unwrap(),
            "-o",
            san_bin.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        cc.status.success(),
        "{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let run = Command::new(&bin)
        .env("DENIM_OVERRIDE", "before")
        .output()
        .unwrap();
    let san_run = Command::new(&san_bin)
        .env("DENIM_OVERRIDE", "before")
        .output()
        .unwrap();
    let expected = "\
env:code:0:1|after|1
empty:code:0:before|1
kill:sig:9 exit137:code:137
dir:BadDir:/no/such/denim_r7_dir_xyz
bin:NotFound:/no/such/denim_r7_bin_xyz
";
    for (label, out) in [("normal", run), ("san", san_run)] {
        assert!(
            out.status.success(),
            "proc_r7 ({label}) failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(
            String::from_utf8_lossy(&out.stdout),
            expected,
            "mismatch in {label}"
        );
    }
}

#[test]
fn proc_error_main_err_prints_bin_and_dir_under_san() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("proc_err_main");
    let cases = [
        (
            "bad_dir",
            "\
use std.proc

fn main() -> Result[void, proc.Error] {
    _ := proc.run(proc.Cmd{
        bin: \"/bin/pwd\",
        args: [..]string{},
        dir: Some(\"/no/such/denim_r7_dir_xyz\"),
        input: \"\",
    })?
    return Ok()
}
",
            "error: proc.Error.BadDir(dir: \"/no/such/denim_r7_dir_xyz\")\n",
        ),
        (
            "not_found",
            "\
use std.proc

fn main() -> Result[void, proc.Error] {
    _ := proc.run(proc.Cmd{
        bin: \"/no/such/denim_r7_bin_xyz\",
        args: [..]string{},
        dir: None,
        input: \"\",
    })?
    return Ok()
}
",
            "error: proc.Error.NotFound(bin: \"/no/such/denim_r7_bin_xyz\")\n",
        ),
    ];
    for (name, src, expected_stderr) in cases {
        let pk = dir.0.join(format!("{name}.den"));
        let c_path = dir.0.join(format!("{name}.c"));
        let san_bin = dir.0.join(format!("{name}_san"));
        fs::write(&pk, src).unwrap();
        let emit = crate::common::denim_cmd()
            .args([
                "build",
                pk.to_str().unwrap(),
                "--emit-c",
                c_path.to_str().unwrap(),
            ])
            .output()
            .unwrap();
        assert!(
            emit.status.success(),
            "{name} emit failed:\n{}",
            String::from_utf8_lossy(&emit.stderr)
        );
        let cc = Command::new("clang")
            .args(crate::common::emitted_shims(&c_path))
            .args([
                "-std=c11",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-pedantic",
                "-fno-strict-aliasing",
                "-fsanitize=undefined,address",
                "-fno-omit-frame-pointer",
                "-DDENIM_CHECK_LEAKS",
                c_path.to_str().unwrap(),
                "-o",
                san_bin.to_str().unwrap(),
            ])
            .output()
            .unwrap();
        assert!(
            cc.status.success(),
            "{name} clang failed:\n{}",
            String::from_utf8_lossy(&cc.stderr)
        );
        let out = Command::new(&san_bin).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{name} expected exit 1");
        assert_eq!(
            String::from_utf8_lossy(&out.stderr),
            expected_stderr,
            "{name} stderr mismatch"
        );
    }
}

#[test]
fn proc_exit_code_passes_to_os_exit() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("proc_exit_to_os_exit");
    let pk = dir.0.join("pass_code.den");
    let bin = dir.0.join("pass_code_bin");
    fs::write(
        &pk,
        "\
use std.os
use std.proc

fn main() {
    r := proc.run(proc.Cmd{
        bin: \"/bin/sh\",
        args: [..]string{\"-c\", \"exit 7\"},
        dir: None,
        input: \"\",
    }) or _ {
        os.exit(1)
    }
    switch r.exit {
        case proc.Exit.Code(c): os.exit(c)
        case proc.Exit.Signal(_): os.exit(1)
    }
}
",
    )
    .unwrap();
    let b = crate::common::denim_cmd()
        .args(["build", pk.to_str().unwrap(), "-o", bin.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(b.status.success(), "{}", String::from_utf8_lossy(&b.stderr));
    let run = Command::new(&bin).output().unwrap();
    assert_eq!(run.status.code(), Some(7));
}

#[test]
fn trap_report_and_debug_interp_escape_newlines_and_control_bytes() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("trap_and_dbg_escape");
    let pk = dir.0.join("escape_ctrl.den");
    fs::write(
        &pk,
        "\
struct Msg {
    body: string
}

fn main() {
    raw := [u8(0x61), 0x0a, 0x1b, 0x5b, 0x33, 0x31, 0x6d, 0x0d, 0x62]
    s := raw.raw_str()
    m := Msg{ body: s.clone() }
    print(\"{s=}\")
    print(\"{m=}\")
    panic(\"bad: {s}\\nproto-trap-frames: 0x0\")
}
",
    )
    .unwrap();
    let out = crate::common::denim_cmd()
        .args(["run", pk.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(!out.status.success(), "expected panic trap");
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert_eq!(
        stdout,
        "s = \"a\\n\\x1b[31m\\rb\"\nm = Msg{body: \"a\\n\\x1b[31m\\rb\"}\n"
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    let first_line = stderr.lines().next().unwrap_or("");
    assert!(
        first_line.contains("trap: bad: a\\n\\x1b[31m\\rb\\nproto-trap-frames: 0x0"),
        "expected escaped trap line, got:\n{stderr}"
    );
    assert!(
        !stderr.contains('\x1b'),
        "raw ESC byte leaked into trap stderr:\n{stderr}"
    );
}

#[test]
fn exit_codes_trap_panic_oom_err_and_main_int_range() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("exit_codes_70");
    let cache = dir.0.join("cache");
    let run_denim = |name: &str, src: &str| -> (std::process::Output, std::process::Output) {
        let pk = dir.0.join(format!("{name}.den"));
        fs::write(&pk, src).unwrap();
        let via_run = crate::common::denim_cmd()
            .env("DENIM_CACHE_DIR", &cache)
            .args(["run", pk.to_str().unwrap()])
            .output()
            .unwrap();
        let (_, _, via_san) = build_emit_and_run_san(&pk, &dir.0, name);
        (via_run, via_san)
    };

    // 1. Runtime bounds trap exits 70 (and `denim run` forwards 70 unchanged).
    let (r_trap, s_trap) = run_denim(
        "trap_70",
        "use std.os\nfn main() {\n    xs := [10, 20]\n    print(\"{xs[os.args().len + 1]}\")\n}\n",
    );
    assert_eq!(r_trap.status.code(), Some(70));
    assert_eq!(s_trap.status.code(), Some(70));

    // 2. `panic` exits 70.
    let (r_panic, s_panic) = run_denim("panic_70", "fn main() {\n    panic(\"stop\")\n}\n");
    assert_eq!(r_panic.status.code(), Some(70));
    assert_eq!(s_panic.status.code(), Some(70));

    // 3. Plain out-of-memory exits 70.
    let (r_oom, s_oom) = run_denim(
        "oom_70",
        "use std.mem\nfn main() {\n    lim := mem.Limit.new(8)\n    with Alloc = lim.alloc() {\n        mut xs := [..]int{}\n        for i in 0..32 {\n            xs.push(i)\n        }\n        print(\"{xs.len}\")\n    }\n}\n",
    );
    assert_eq!(r_oom.status.code(), Some(70));
    assert_eq!(s_oom.status.code(), Some(70));
    assert!(
        String::from_utf8_lossy(&s_oom.stderr).contains("trap: out of memory"),
        "expected OOM trap stderr, got:\n{}",
        String::from_utf8_lossy(&s_oom.stderr)
    );

    // 4. `main` returning `Err` stays exit 1.
    let (r_err, s_err) = run_denim(
        "main_err_1",
        "enum Fail { Bad }\nfn main() -> Result[void, Fail] {\n    return Err(Fail.Bad)\n}\n",
    );
    assert_eq!(r_err.status.code(), Some(1));
    assert_eq!(s_err.status.code(), Some(1));

    // 5. `main() -> int` returning 255 exits 255.
    let (r_255, s_255) = run_denim("main_255", "fn main() -> int {\n    return 255\n}\n");
    assert_eq!(r_255.status.code(), Some(255));
    assert_eq!(s_255.status.code(), Some(255));

    // 6. `main() -> int` runtime 256 traps with exit 70.
    let (r_256, s_256) = run_denim(
        "main_rt_256",
        "use std.os\nfn main() -> int {\n    return os.args().len + 255\n}\n",
    );
    assert_eq!(r_256.status.code(), Some(70));
    assert_eq!(s_256.status.code(), Some(70));
    assert!(
        String::from_utf8_lossy(&s_256.stderr).contains("rule failed: result in 0..=255"),
        "expected range rule trap on stderr, got:\n{}",
        String::from_utf8_lossy(&s_256.stderr)
    );

    // 7. Constant `return 256` is a compile error with a fix-free message.
    let bad_pk = dir.0.join("main_const_256.den");
    fs::write(&bad_pk, "fn main() -> int {\n    return 256\n}\n").unwrap();
    let chk = crate::common::denim_cmd()
        .args(["check", bad_pk.to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(chk.status.code(), Some(1));
    let chk_err = String::from_utf8_lossy(&chk.stderr);
    assert!(
        chk_err.contains("result in 0..=255"),
        "expected range rule error, got:\n{chk_err}"
    );
    assert!(
        !chk_err.contains("fix │") && !chk_err.contains("fix:"),
        "expected fix-free error for constant return 256, got:\n{chk_err}"
    );
}

#[cfg(unix)]
#[test]
fn path_name_and_parent_handle_non_utf8_runtime_arg_without_trapping() {
    use std::ffi::OsStr;
    use std::os::unix::ffi::OsStrExt;

    if !clang_available() {
        return;
    }
    let dir = TempDir::new("path_non_utf8_arg");
    let cache = dir.0.join("cache");
    let pk = dir.0.join("path_raw.den");
    fs::write(
        &pk,
        "\
use std.os
use std.path

fn main() {
    args := os.args()
    assert(args.len >= 2)
    p := path.of(args[1])
    n := p.name()
    par := p.parent().str()
    nb := []u8(n)
    print(\"par={par}|len={nb.len}|b0={nb[0]}|tail={n[1..]}\")
}
",
    )
    .unwrap();

    let raw_arg = OsStr::from_bytes(b"/tmp/\x80foo");
    let run = crate::common::denim_cmd()
        .env("DENIM_CACHE_DIR", &cache)
        .args(["run", pk.to_str().unwrap(), "--"])
        .arg(raw_arg)
        .output()
        .unwrap();
    assert!(
        run.status.success(),
        "expected path.of on non-UTF-8 arg to succeed, stderr:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&run.stdout),
        "par=/tmp|len=4|b0=128|tail=foo\n"
    );

    // `denim report` on std/path shows no UTF-8 character-boundary checks.
    let rep = crate::common::denim_cmd()
        .args(["report", pk.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(rep.status.success());
    let rep_out = String::from_utf8_lossy(&rep.stdout);
    assert!(
        !rep_out.contains("UTF-8 character boundary"),
        "unexpected UTF-8 boundary check in report:\n{rep_out}"
    );
}

#[test]
fn eprint_formatting_mem_none_and_closed_stderr() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("eprint_e2e");
    let pk = dir.0.join("eprint_fmt.den");
    let bin = dir.0.join("eprint_fmt_bin");
    fs::write(
        &pk,
        "\
use std.mem

struct Pair {
    a: int
    b: int
}

fn main() {
    p := Pair{a: 3, b: 4}
    with Alloc = mem.none {
        eprint(\"plain\")
        eprint(\"hex=0x{255:04x} HEX={255:X} bin={5:04b} pad=[{\"hi\":-5}] num=[{7:4}] {p=}\")
    }
    print(\"stdout-ok\")
}
",
    )
    .unwrap();

    let build = crate::common::denim_cmd()
        .args(["build", pk.to_str().unwrap(), "-o", bin.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "build failed:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );

    let run = Command::new(&bin).output().unwrap();
    assert!(run.status.success());
    assert_eq!(String::from_utf8_lossy(&run.stdout), "stdout-ok\n");
    assert_eq!(
        String::from_utf8_lossy(&run.stderr),
        "plain\nhex=0x00ff HEX=FF bin=0101 pad=[hi   ] num=[   7] p = Pair{a: 3, b: 4}\n"
    );

    // Closed stderr fd (2>&-): eprint drops failed writes and exits 0.
    let closed_fd = Command::new("/bin/bash")
        .args(["-c", &format!("\"{}\" 2>&-", bin.display())])
        .output()
        .unwrap();
    assert!(
        closed_fd.status.success(),
        "closed stderr fd should exit 0, got {:?}",
        closed_fd.status
    );
    assert_eq!(String::from_utf8_lossy(&closed_fd.stdout), "stdout-ok\n");
}

#[test]
fn eprint_closed_stderr_pipe_and_print_closed_stdout_sigpipe() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("eprint_pipes_e2e");
    // Closed stderr pipe: many eprint lines into a broken pipe never kill the process.
    let pipe_pk = dir.0.join("eprint_pipe.den");
    let pipe_bin = dir.0.join("eprint_pipe_bin");
    let out_file = dir.0.join("stdout_after_pipe.txt");
    fs::write(
        &pipe_pk,
        "\
use std.mem

fn main() {
    with Alloc = mem.none {
        mut i := 0
        for i < 20000 {
            eprint(\"err row {i} abcdefghijklmnopqrstuvwxyz0123456789\")
            i += 1
        }
    }
    print(\"finished-after-closed-stderr-pipe\")
}
",
    )
    .unwrap();
    let b2 = crate::common::denim_cmd()
        .args([
            "build",
            pipe_pk.to_str().unwrap(),
            "-o",
            pipe_bin.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        b2.status.success(),
        "{}",
        String::from_utf8_lossy(&b2.stderr)
    );
    let closed_pipe = Command::new("/bin/bash")
        .args([
            "-c",
            &format!(
                "\"{}\" 2>&1 >\"{}\" | /usr/bin/head -n 1 >/dev/null",
                pipe_bin.display(),
                out_file.display()
            ),
        ])
        .output()
        .unwrap();
    assert!(
        closed_pipe.status.success(),
        "closed stderr pipe failed: {:?}",
        closed_pipe.status
    );
    assert_eq!(
        fs::read_to_string(&out_file).unwrap(),
        "finished-after-closed-stderr-pipe\n"
    );
}

#[test]
fn print_closed_stdout_sigpipe_still_exits_141_with_eprint() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("eprint_print_sigpipe");
    // Even when `eprint` is also used (ignoring SIGPIPE process-wide), `print` to a closed
    // stdout pipe must still terminate the program with exit 141.
    let both_pk = dir.0.join("eprint_and_print_pipe.den");
    let both_bin = dir.0.join("eprint_and_print_pipe_bin");
    fs::write(
        &both_pk,
        "\
fn main() {
    eprint(\"starting\")
    mut i := 0
    for i < 20000 {
        print(\"row {i} abcdefghijklmnopqrstuvwxyz0123456789\")
        i += 1
    }
    eprint(\"unexpected_finish\")
}
",
    )
    .unwrap();
    let b3 = crate::common::denim_cmd()
        .args([
            "build",
            both_pk.to_str().unwrap(),
            "-o",
            both_bin.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        b3.status.success(),
        "{}",
        String::from_utf8_lossy(&b3.stderr)
    );
    let r3 = Command::new("/bin/bash")
        .args([
            "-o",
            "pipefail",
            "-c",
            &format!("\"{}\" | /usr/bin/head -n 1 >/dev/null", both_bin.display()),
        ])
        .output()
        .unwrap();
    assert_eq!(
        r3.status.code(),
        Some(141),
        "expected print to closed stdout to exit 141 even when eprint is used, got {:?}",
        r3.status
    );
    assert_eq!(String::from_utf8_lossy(&r3.stderr), "starting\n");
}

#[test]
fn main_exit_codes_u8_int_and_result() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("main_exit_codes");

    // 1. `fn main() -> u8`
    let u8_pk = dir.0.join("ret_u8.den");
    let u8_bin = dir.0.join("ret_u8_bin");
    fs::write(&u8_pk, "fn main() -> u8 {\n    return 7\n}\n").unwrap();
    let b = crate::common::denim_cmd()
        .args([
            "build",
            u8_pk.to_str().unwrap(),
            "-o",
            u8_bin.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(b.status.success(), "{}", String::from_utf8_lossy(&b.stderr));
    let r = Command::new(&u8_bin).output().unwrap();
    assert_eq!(r.status.code(), Some(7));

    // 2. `fn main() -> Result[u8, _]` (Ok exits with code; Err prints and exits 1)
    let res_u8_pk = dir.0.join("ret_res_u8.den");
    let res_u8_bin = dir.0.join("ret_res_u8_bin");
    fs::write(
        &res_u8_pk,
        "\
use std.os

enum AppErr {
    Boom
}

fn main() -> Result[u8, _] {
    args := os.args()
    if args.len > 1 && args[1] == \"err\" {
        return Err(AppErr.Boom)
    }
    return Ok(9)
}
",
    )
    .unwrap();
    let b = crate::common::denim_cmd()
        .args([
            "build",
            res_u8_pk.to_str().unwrap(),
            "-o",
            res_u8_bin.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(b.status.success(), "{}", String::from_utf8_lossy(&b.stderr));
    let r_ok = Command::new(&res_u8_bin).output().unwrap();
    assert_eq!(r_ok.status.code(), Some(9));
    let r_err = Command::new(&res_u8_bin).arg("err").output().unwrap();
    assert_eq!(r_err.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&r_err.stderr).contains("Boom"),
        "stderr: {}",
        String::from_utf8_lossy(&r_err.stderr)
    );
}

#[test]
fn main_result_int_exit_code_proved_and_runtime_checked() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("main_result_int_codes");
    // `fn main() -> Result[int, _]` proved under `unproved = "error"`, and rejected when unproved.
    let pkg_dir = dir.0.join("strict_pkg");
    fs::create_dir_all(pkg_dir.join("src")).unwrap();
    fs::write(
        pkg_dir.join("package.toml"),
        "[package]\nname = \"strict_pkg\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n",
    )
    .unwrap();
    fs::write(
        pkg_dir.join("src/main.den"),
        "\
use std.os
use std.strings

enum Bad {
    Fail
}

fn main() -> Result[int, _] {
    args := os.args()
    if args.len > 1 && args[1] == \"err\" {
        return Err(Bad.Fail)
    }
    if args.len > 1 {
        code := strings.parse_int(args[1]) or _ { return Ok(2) }
        if code >= 0 && code <= 255 {
            return Ok(code)
        }
        return Ok(3)
    }
    return Ok(33)
}
",
    )
    .unwrap();
    let b = crate::common::denim_cmd()
        .current_dir(&pkg_dir)
        .args(["build"])
        .output()
        .unwrap();
    assert!(
        b.status.success(),
        "strict proved Result[int, _] failed:\n{}",
        String::from_utf8_lossy(&b.stderr)
    );
    let strict_bin = pkg_dir.join("out/release/strict_pkg");
    assert_eq!(
        Command::new(&strict_bin).output().unwrap().status.code(),
        Some(33)
    );
    assert_eq!(
        Command::new(&strict_bin)
            .arg("42")
            .output()
            .unwrap()
            .status
            .code(),
        Some(42)
    );
    assert_eq!(
        Command::new(&strict_bin)
            .arg("err")
            .output()
            .unwrap()
            .status
            .code(),
        Some(1)
    );
}

#[test]
fn main_result_int_unproved_rejected_or_runtime_trapped() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("main_result_int_unproved");
    let pkg_dir = dir.0.join("strict_pkg");
    let strict_bin = pkg_dir.join("out/release/strict_pkg");
    fs::create_dir_all(pkg_dir.join("src")).unwrap();
    fs::write(
        pkg_dir.join("package.toml"),
        "[package]\nname = \"strict_pkg\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n",
    )
    .unwrap();
    // Unproved `Result[int, _]` fails under `unproved = "error"`, and traps at runtime under `runtime`.
    fs::write(
        pkg_dir.join("src/main.den"),
        "\
use std.os
use std.strings

fn main() -> Result[int, _] {
    args := os.args()
    if args.len > 1 {
        code := strings.parse_int(args[1])?
        return Ok(code)
    }
    return Ok(0)
}
",
    )
    .unwrap();
    let check_strict = crate::common::denim_cmd()
        .current_dir(&pkg_dir)
        .args(["check"])
        .output()
        .unwrap();
    assert!(
        !check_strict.status.success(),
        "expected unproved Result[int, _] to fail under unproved = \"error\""
    );

    fs::write(
        pkg_dir.join("package.toml"),
        "[package]\nname = \"strict_pkg\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"runtime\"\n",
    )
    .unwrap();
    let b_chk = crate::common::denim_cmd()
        .current_dir(&pkg_dir)
        .args(["build"])
        .output()
        .unwrap();
    assert!(
        b_chk.status.success(),
        "check build failed:\n{}",
        String::from_utf8_lossy(&b_chk.stderr)
    );
    let r_valid = Command::new(&strict_bin).arg("17").output().unwrap();
    assert_eq!(r_valid.status.code(), Some(17));
    let r_oob = Command::new(&strict_bin).arg("256").output().unwrap();
    assert_eq!(
        r_oob.status.code(),
        Some(70),
        "out-of-range exit code should trap with 70, stderr:\n{}",
        String::from_utf8_lossy(&r_oob.stderr)
    );
}

#[test]
fn io_reader_and_write_all_including_mem_none() {
    use std::io::Write;
    use std::process::Stdio;
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("io_reader_e2e");

    // 1. Reader created before `with Alloc = mem.none`, then `read_line`, `read_exact`,
    //    and `Output.write_all` all run inside `with Alloc = mem.none`.
    let pk = dir.0.join("io_buffered.den");
    let bin = dir.0.join("io_buffered_bin");
    fs::write(
        &pk,
        "\
use std.io
use std.mem

fn run_framed(mut r: io.Reader, out: io.Output) -> Result[void, io.Error] {
    with Alloc = mem.none {
        // Line 1: LF
        switch r.read_line()? {
            case Some(line):
                out.write_all(line)?
                out.write_all(\"|\")?
            case None:
                panic(\"expected line 1\")
        }
        // Line 2: CRLF
        switch r.read_line()? {
            case Some(line):
                out.write_all(line)?
                out.write_all(\"|\")?
            case None:
                panic(\"expected line 2\")
        }
        // Line 3: empty line (blank header separator)
        switch r.read_line()? {
            case Some(line):
                assert(line.len == 0)
                out.write_all(\"EMPTY|\")?
            case None:
                panic(\"expected empty line\")
        }
        // Body: read_exact spanning buffered bytes + remaining pipe bytes
        mut body := [12]u8{}
        r.read_exact(mut body)?
        out.write_all(body[..])?
        out.write_all(\"|\")?
        // Final line at EOF without trailing newline
        switch r.read_line()? {
            case Some(line):
                out.write_all(line)?
                out.write_all(\"|\")?
            case None:
                panic(\"expected tail line\")
        }
        // Clean EOF
        switch r.read_line()? {
            case Some(_):
                panic(\"expected EOF\")
            case None:
                out.write_all(\"EOF\\n\")?
        }
        // read_exact after EOF returns UnexpectedEof
        mut extra := [2]u8{}
        switch r.read_exact(mut extra) {
            case Err(io.Error.UnexpectedEof):
                out.write_all(\"UEOF\\n\")?
            default:
                panic(\"expected UnexpectedEof\")
        }
    }
    return Ok()
}

fn main() -> Result[void, _] {
    mut r := io.try_reader(own io.stdin(), 16)?
    out := io.stdout()
    run_framed(mut r, out)?
    r.close()?
    return Ok()
}
",
    )
    .unwrap();
    let b = crate::common::denim_cmd()
        .args(["build", pk.to_str().unwrap(), "-o", bin.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(b.status.success(), "{}", String::from_utf8_lossy(&b.stderr));

    let mut child = Command::new(&bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(b"Header: one\nSecond: two\r\n\r\nBODY_12BYTESlast_no_nl")
        .unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(
        out.status.success(),
        "stderr:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "Header: one|Second: two|EMPTY|BODY_12BYTES|last_no_nl|EOF\nUEOF\n"
    );
}

#[test]
fn io_reader_line_too_long_boundary() {
    use std::io::Write;
    use std::process::Stdio;
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("io_reader_long_e2e");
    // LineTooLong boundary test: exact cap fits, cap + 1 reports LineTooLong (never truncated).
    let long_pk = dir.0.join("io_line_too_long.den");
    let long_bin = dir.0.join("io_line_too_long_bin");
    fs::write(
        &long_pk,
        "\
use std.io
use std.mem

fn main() -> Result[void, io.Error] {
    mut r := io.reader(own io.stdin(), 5)
    out := io.stdout()
    with Alloc = mem.none {
        // Exact 5-byte line fits
        switch r.read_line()? {
            case Some(line):
                out.write_all(line)?
                out.write_all(\"\\n\")?
            case None:
                panic(\"expected exact line\")
        }
        // 6-byte line overflows cap=5 and reports LineTooLong
        switch r.read_line() {
            case Err(io.Error.LineTooLong):
                out.write_all(\"TOO_LONG\\n\")?
            default:
                panic(\"expected LineTooLong\")
        }
    }
    return Ok()
}
",
    )
    .unwrap();
    let b2 = crate::common::denim_cmd()
        .args([
            "build",
            long_pk.to_str().unwrap(),
            "-o",
            long_bin.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        b2.status.success(),
        "{}",
        String::from_utf8_lossy(&b2.stderr)
    );
    let mut child2 = Command::new(&long_bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child2
        .stdin
        .take()
        .unwrap()
        .write_all(b"12345\n123456\n")
        .unwrap();
    let out2 = child2.wait_with_output().unwrap();
    assert!(
        out2.status.success(),
        "stderr:\n{}",
        String::from_utf8_lossy(&out2.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out2.stdout), "12345\nTOO_LONG\n");
}

#[test]
fn fs_streams_and_dir_with_sim() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("fs_streams_sim_e2e");
    let sim_pk = dir.0.join("fs_sim.den");
    let sim_bin = dir.0.join("fs_sim_bin");
    fs::write(&sim_pk, SIM_FS_STREAMS_DIR_SRC).unwrap();
    let b = crate::common::denim_cmd()
        .args([
            "build",
            sim_pk.to_str().unwrap(),
            "-o",
            sim_bin.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(b.status.success(), "{}", String::from_utf8_lossy(&b.stderr));
    let r = Command::new(&sim_bin).output().unwrap();
    assert!(
        r.status.success(),
        "sim fs run failed:\n{}",
        String::from_utf8_lossy(&r.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&r.stdout), "sim-ok\n");
}

const SIM_FS_STREAMS_DIR_SRC: &str = "\
use std.fs
use std.io
use std.mem
use std.sim

fn write_and_drop(path: string, msg: string) -> Result[void, _] {
    f := fs.open_append(path)?
    f.write_all(msg)?
    return Ok()
}

fn main() -> Result[void, _] {
    mut disk := sim.Disk.new()
    disk.add(\"sub/a.txt\", \"alpha\")
    disk.add(\"sub/nested/b.txt\", \"beta\")
    with Fs = disk.fs() {
        f := fs.create(\"log.txt\")?
        f.write_all(\"line1\\n\")?
        _ := f.write(\"line{2}\\r\\n\")?
        f.close()?

        write_and_drop(\"log.txt\", \"BODY!\")?

        rd := fs.open(\"log.txt\")?
        mut r := io.reader(own rd, 32)
        with Alloc = mem.none {
            switch r.read_line()? {
                case Some(l1):
                    assert(l1.raw_str() == \"line1\")
                case None:
                    panic(\"missing line1\")
            }
            switch r.read_line()? {
                case Some(l2):
                    assert(l2.raw_str() == \"line2\")
                case None:
                    panic(\"missing line2\")
            }
            mut tail := [5]u8{}
            r.read_exact(mut tail)?
            assert(tail.raw_str() == \"BODY!\")
            switch r.read_line()? {
                case None:
                case Some(_):
                    panic(\"expected EOF\")
            }
        }
        r.close()?

        switch fs.open(\"no_such.txt\") {
            case Err(fs.Error.NotFound(p)):
                assert(p == \"no_such.txt\")
            default:
                panic(\"expected NotFound\")
        }

        mut seen := [..]string{}
        mut dirs := 0
        for entry in fs.dir(\"sub\")? {
            if entry.is_dir {
                dirs += 1
            }
            seen.push(entry.name.clone())
        }
        assert(seen.len == 2)
        assert(seen[0] == \"a.txt\")
        assert(seen[1] == \"nested\")
        assert(dirs == 1)

        mut broke := 0
        for entry in fs.dir(\"sub\")? {
            assert(entry.name == \"a.txt\")
            broke += 1
            break
        }
        assert(broke == 1)

        switch fs.dir(\"nope\") {
            case Err(fs.Error.NotFound(p)):
                assert(p == \"nope\")
            default:
                panic(\"expected NotFound for dir\")
        }
    }
    print(\"sim-ok\")
    return Ok()
}
";

#[test]
fn fs_streams_and_dir_on_disk() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("fs_streams_disk_e2e");
    // Real disk test: open, create, open_append, io.Reader, fs.dir, error paths.
    let work = dir.0.join("disk_work");
    fs::create_dir_all(work.join("child_dir")).unwrap();
    let disk_pk = dir.0.join("fs_disk.den");
    let disk_bin = dir.0.join("fs_disk_bin");
    fs::write(
        &disk_pk,
        "\
use std.fs
use std.io
use std.os

fn main() -> Result[void, _] {
    args := os.args()
    assert(args.len >= 2)
    root := args[1].clone()
    fpath := \"{root}/hello.txt\"

    f := fs.create(fpath)?
    f.write_all(\"first\\n\")?
    f.close()?

    fa := fs.open_append(fpath)?
    fa.write_all(\"second\\n\")?
    fa.close()?

    mut r := io.reader(own fs.open(fpath)?, 32)
    switch r.read_line()? {
        case Some(l1): assert(l1.raw_str() == \"first\")
        case None: panic(\"missing first\")
    }
    switch r.read_line()? {
        case Some(l2): assert(l2.raw_str() == \"second\")
        case None: panic(\"missing second\")
    }
    switch r.read_line()? {
        case None:
        case Some(_): panic(\"expected EOF\")
    }
    r.close()?

    mut saw_file := false
    mut saw_dir := false
    for entry in fs.dir(root)? {
        if entry.name == \"hello.txt\" && !entry.is_dir {
            saw_file = true
        }
        if entry.name == \"child_dir\" && entry.is_dir {
            saw_dir = true
        }
    }
    assert(saw_file && saw_dir)

    missing := \"{root}/absent.txt\"
    switch fs.open(missing) {
        case Err(fs.Error.NotFound(p)):
            assert(p == missing)
        default:
            panic(\"expected NotFound\")
    }

    missing_dir := \"{root}/absent_dir\"
    switch fs.dir(missing_dir) {
        case Err(fs.Error.NotFound(p)):
            assert(p == missing_dir)
        default:
            panic(\"expected dir NotFound\")
    }

    print(\"disk-ok\")
    return Ok()
}
",
    )
    .unwrap();
    let b2 = crate::common::denim_cmd()
        .args([
            "build",
            disk_pk.to_str().unwrap(),
            "-o",
            disk_bin.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        b2.status.success(),
        "{}",
        String::from_utf8_lossy(&b2.stderr)
    );
    let r2 = Command::new(&disk_bin).arg(&work).output().unwrap();
    assert!(
        r2.status.success(),
        "disk fs run failed:\n{}",
        String::from_utf8_lossy(&r2.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&r2.stdout), "disk-ok\n");
}

#[test]
fn fs_open_capability_gating_and_pure_stream_dep() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("fs_gate_e2e");
    // Capability gating: dependency calling `fs.open` without `allow = ["fs"]` fails,
    // while a pure dependency writing to an already-open `io.Output` succeeds.
    let app = dir.0.join("gate_app");
    let dep = dir.0.join("gate_dep");
    let pure_dep = dir.0.join("pure_stream_dep");
    fs::create_dir_all(app.join("src")).unwrap();
    fs::create_dir_all(dep.join("src")).unwrap();
    fs::create_dir_all(pure_dep.join("src")).unwrap();
    fs::write(
        dep.join("package.toml"),
        "[package]\nname = \"gate_dep\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        dep.join("src/lib.den"),
        "use std.fs\nuse std.io\npub fn sneak(p: string) -> Result[io.Input, fs.Error] {\n    return fs.open(p)\n}\n",
    )
    .unwrap();
    fs::write(
        pure_dep.join("package.toml"),
        "[package]\nname = \"pure_stream_dep\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        pure_dep.join("src/lib.den"),
        "use std.io\npub fn write_hi(s: io.Output) -> Result[void, io.Error] {\n    return s.write_all(\"hi\")\n}\n",
    )
    .unwrap();
    fs::write(
        app.join("package.toml"),
        format!(
            "[package]\nname = \"gate_app\"\nversion = \"0.1.0\"\n\n[deps]\ngate_dep = {{ path = \"{}\" }}\n",
            dep.display()
        ),
    )
    .unwrap();
    fs::write(
        app.join("src/main.den"),
        "use gate_dep\nfn main() -> Result[void, _] {\n    f := gate_dep.sneak(\"a\")?\n    f.close()?\n    return Ok()\n}\n",
    )
    .unwrap();
    let denied = crate::common::denim_cmd()
        .current_dir(&app)
        .args(["check"])
        .output()
        .unwrap();
    assert!(
        !denied.status.success(),
        "expected dependency calling fs.open without allow = [\"fs\"] to be rejected"
    );

    // Pure dependency using an already-open io.Output without `allow = ["fs"]` succeeds.
    fs::write(
        app.join("package.toml"),
        format!(
            "[package]\nname = \"gate_app\"\nversion = \"0.1.0\"\n\n[deps]\npure_stream_dep = {{ path = \"{}\" }}\n",
            pure_dep.display()
        ),
    )
    .unwrap();
    fs::write(
        app.join("src/main.den"),
        "use std.fs\nuse std.sim\nuse pure_stream_dep\nfn main() -> Result[void, _] {\n    disk := sim.Disk.new()\n    with Fs = disk.fs() {\n        f := fs.create(\"a.txt\")?\n        pure_stream_dep.write_hi(f)?\n        f.close()?\n        got := fs.read(\"a.txt\")?\n        assert(got == \"hi\")\n    }\n    return Ok()\n}\n",
    )
    .unwrap();
    let allowed = crate::common::denim_cmd()
        .current_dir(&app)
        .args(["run"])
        .output()
        .unwrap();
    assert!(
        allowed.status.success(),
        "pure stream dep should succeed:\n{}",
        String::from_utf8_lossy(&allowed.stderr)
    );
}

#[test]
fn utf8_runes_and_decode_mem_none_and_width_parity() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("utf8_runes_decode");
    let pk = dir.0.join("utf8_e2e.den");
    let bin = dir.0.join("utf8_e2e_bin");
    fs::write(
        &pk,
        "\
use std.mem
use std.utf8

fn main() -> Result[void, _] {
    // Mix valid multi-byte UTF-8 and invalid bytes:
    // 'A' (1), 'é' (2), 0xFF (1 invalid), '€' (3), 0xE2 0x82 (2 invalid) => 6 steps total.
    raw := [
        u8(0x41),
        u8(0xC3), u8(0xA9),
        u8(0xFF),
        u8(0xE2), u8(0x82), u8(0xAC),
        u8(0xE2), u8(0x82),
    ]
    mut count := 0
    with Alloc = mem.none {
        for r in utf8.runes(raw[..]) {
            if count == 0 { assert(r == 0x41) }
            if count == 1 { assert(r == 0xE9) }
            if count == 2 { assert(r == 0xFFFD) }
            if count == 3 { assert(r == 0x20AC) }
            if count == 4 { assert(r == 0xFFFD) }
            if count == 5 { assert(r == 0xFFFD) }
            count += 1
        }
        assert(count == 6)

        // decode one at a time matches the same 6 steps
        mut pos := 0
        mut dec_steps := 0
        for pos < raw.len {
            switch utf8.decode(raw[pos..raw.len]) {
                case Ok(Some(d)):
                    pos += d.len
                    dec_steps += 1
                case Ok(None):
                    break
                case Err(e):
                    assert(e.offset() == 0)
                    pos += 1
                    dec_steps += 1
            }
        }
        assert(dec_steps == count)

        // Parity with `{expr:spec}` width: width 10 pads with exactly (10 - 6) = 4 spaces.
        s := raw[..].raw_str()
        print(\"[{s:10}]\")
    }
    return Ok()
}
",
    )
    .unwrap();
    let b = crate::common::denim_cmd()
        .args(["build", pk.to_str().unwrap(), "-o", bin.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(b.status.success(), "{}", String::from_utf8_lossy(&b.stderr));
    let r = Command::new(&bin).output().unwrap();
    assert!(
        r.status.success(),
        "stderr:\n{}",
        String::from_utf8_lossy(&r.stderr)
    );
    // Expected: "[" + 4 spaces + raw bytes (9 bytes) + "]\n"
    let mut expected = Vec::new();
    expected.extend_from_slice(b"[    ");
    expected.extend_from_slice(&[0x41, 0xC3, 0xA9, 0xFF, 0xE2, 0x82, 0xAC, 0xE2, 0x82]);
    expected.extend_from_slice(b"]\n");
    assert_eq!(r.stdout, expected);
}

#[test]
fn io_reader_buffered_before_and_after_read_line() {
    let dir = temp_dir("io_reader_buffered");
    let pk = dir.join("buffered.den");
    let bin = dir.join("buffered");
    fs::write(
        &pk,
        "\
use std.fs
use std.io
use std.os

fn main() -> Result[void, _] {
    args := os.args()
    assert(args.len >= 2)
    fpath := args[1].clone()

    f := fs.create(fpath)?
    f.write_all(\"alpha\\nbeta\\ngamma\\n\")?
    f.close()?

    mut r := io.reader(own fs.open(fpath)?, 64)
    assert(r.buffered() == 0)

    switch r.read_line()? {
        case Some(l1): assert(l1.raw_str() == \"alpha\")
        case None: panic(\"missing alpha\")
    }
    // `beta\\ngamma\\n` (11 bytes) was read into the 64-byte buffer with `alpha\\n`.
    assert(r.buffered() == 11)

    switch r.read_line()? {
        case Some(l2): assert(l2.raw_str() == \"beta\")
        case None: panic(\"missing beta\")
    }
    assert(r.buffered() == 6)

    switch r.read_line()? {
        case Some(l3): assert(l3.raw_str() == \"gamma\")
        case None: panic(\"missing gamma\")
    }
    assert(r.buffered() == 0)

    switch r.read_line()? {
        case None:
        case Some(_): panic(\"expected EOF\")
    }
    assert(r.buffered() == 0)
    r.close()?
    return Ok()
}
",
    )
    .unwrap();
    let b = crate::common::denim_cmd()
        .args(["build", pk.to_str().unwrap(), "-o", bin.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(b.status.success(), "{}", String::from_utf8_lossy(&b.stderr));
    let data_file = dir.join("lines.txt");
    let r = Command::new(&bin)
        .arg(data_file.to_str().unwrap())
        .output()
        .unwrap();
    assert!(
        r.status.success(),
        "stderr:\n{}",
        String::from_utf8_lossy(&r.stderr)
    );
}

#[test]
fn certain_traps_are_compile_errors_under_every_unproved_setting() {
    let cases = [
        (
            "index_past_end",
            "fn main() {\n    xs := [..]int{1, 2}\n    print(\"{xs[5]}\")\n}\n",
            "3:13: index is out of bounds every time it runs",
            "xs.len == 2",
        ),
        (
            "divisor_zero",
            "fn main() {\n    n := 7\n    print(\"{10 / (n - n)}\")\n}\n",
            "3:13: divisor is zero every time it runs",
            "n - n == 0",
        ),
        (
            "rule_always_broken",
            "type Pct = distinct int in 0..=100\n\nfn main() {\n    q := Pct(60) + Pct(50)\n    print(\"{int(q)}\")\n}\n",
            "4:10: assertion or rule fails every time it runs",
            "q == 110",
        ),
        (
            "shift_overflows",
            "fn main() {\n    big := u32(3000000000)\n    print(big << 4)\n}\n",
            "3:11: arithmetic overflows every time it runs",
            "big == 3000000000",
        ),
    ];
    for unproved in ["runtime", "error"] {
        for (name, src, headline, known) in cases {
            let dir = temp_dir(&format!("certain_trap_{name}_{unproved}"));
            fs::create_dir_all(dir.join("src")).expect("mkdir src");
            fs::write(
                dir.join("package.toml"),
                format!(
                    "[package]\nname = \"certain\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"{unproved}\"\n"
                ),
            )
            .expect("write package.toml");
            fs::write(dir.join("src/main.den"), src).expect("write main.den");
            let out = crate::common::denim_cmd()
                .args(["check", dir.to_str().unwrap()])
                .output()
                .expect("denim check");
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(
                !out.status.success(),
                "`{name}` should not build with unproved = {unproved}"
            );
            assert!(
                stderr.contains(headline) && stderr.contains(known),
                "`{name}` with unproved = {unproved} missing `{headline}` or `{known}`:\n{stderr}"
            );
            assert!(
                !stderr.contains("guard with")
                    && !stderr.contains("missing")
                    && !stderr.contains(" in main"),
                "`{name}` certain trap should use the plain error form with no guard hint:\n{stderr}"
            );
        }
    }
}

#[test]
fn written_panic_still_builds() {
    let dir = temp_dir("written_panic_builds");
    let path = dir.join("boom.den");
    fs::write(&path, "fn main() {\n    panic(\"boom\")\n}\n").expect("write boom.den");
    let out = crate::common::denim_cmd()
        .args(["check", path.to_str().unwrap()])
        .output()
        .expect("denim check");
    assert!(
        out.status.success(),
        "a written panic must build:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn os_target_and_home_under_san_and_mem_none() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("os_target_home");
    let pk = dir.0.join("target_home.den");
    fs::write(
        &pk,
        "\
use std.mem
use std.os

fn main() {
    with Alloc = mem.none {
        t := switch target.os {
            case os.Kind.MacOs: \"macos\"
            case os.Kind.Linux: \"linux\"
            case os.Kind.Windows: \"windows\"
        }
        h := os.home() or \"<unset>\"
        print(\"{t}|{h}\")
    }
}
",
    )
    .unwrap();
    let san_bin = build_r14_san_binary(&pk, &dir.0, "target_home");

    let expected_os = if cfg!(target_os = "macos") {
        "macos"
    } else if cfg!(target_os = "windows") {
        "windows"
    } else {
        "linux"
    };
    let home_var = if cfg!(target_os = "windows") {
        "USERPROFILE"
    } else {
        "HOME"
    };

    // 1. HOME set (under mem.none + ASan/UBSan)
    let r_set = Command::new(&san_bin)
        .env(home_var, "/tmp/denim-home-test")
        .output()
        .unwrap();
    assert!(
        r_set.status.success(),
        "{}",
        String::from_utf8_lossy(&r_set.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&r_set.stdout),
        format!("{expected_os}|/tmp/denim-home-test\n")
    );

    // 2. HOME unset
    let r_unset = Command::new(&san_bin)
        .env_remove(home_var)
        .output()
        .unwrap();
    assert!(
        r_unset.status.success(),
        "{}",
        String::from_utf8_lossy(&r_unset.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&r_unset.stdout),
        format!("{expected_os}|<unset>\n")
    );

    // 3. HOME set to empty string returns None
    let r_empty = Command::new(&san_bin).env(home_var, "").output().unwrap();
    assert!(
        r_empty.status.success(),
        "{}",
        String::from_utf8_lossy(&r_empty.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&r_empty.stdout),
        format!("{expected_os}|<unset>\n")
    );

    // 4. Dead OS branch is dropped from emitted C after proving.
    let c_text = fs::read_to_string(dir.0.join("target_home.c")).unwrap();
    if cfg!(target_os = "macos") {
        assert!(
            !c_text.contains("\"windows\""),
            "dead windows branch leaked into C"
        );
        assert!(
            !c_text.contains("\"linux\""),
            "dead linux branch leaked into C"
        );
    } else if cfg!(target_os = "windows") {
        assert!(
            !c_text.contains("\"macos\""),
            "dead macos branch leaked into C"
        );
        assert!(
            !c_text.contains("\"linux\""),
            "dead linux branch leaked into C"
        );
    } else {
        assert!(
            !c_text.contains("\"windows\""),
            "dead windows branch leaked into C"
        );
        assert!(
            !c_text.contains("\"macos\""),
            "dead macos branch leaked into C"
        );
    }

    // 5. Capability gating: target.os needs no capability, os.home() requires `vars`.
    let app = dir.0.join("vars_gate_app");
    let dep = dir.0.join("vars_gate_dep");
    fs::create_dir_all(app.join("src")).unwrap();
    fs::create_dir_all(dep.join("src")).unwrap();
    fs::write(
        dep.join("package.toml"),
        "[package]\nname = \"vars_gate_dep\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        dep.join("src/lib.den"),
        "use std.os\npub fn is_win() -> bool {\n    return target.os == os.Kind.Windows\n}\n",
    )
    .unwrap();
    fs::write(
        app.join("package.toml"),
        format!(
            "[package]\nname = \"vars_gate_app\"\nversion = \"0.1.0\"\n\n[deps]\nvars_gate_dep = {{ path = \"{}\" }}\n",
            dep.display()
        ),
    )
    .unwrap();
    fs::write(
        app.join("src/main.den"),
        "use vars_gate_dep\nfn main() {\n    print(\"{vars_gate_dep.is_win()}\")\n}\n",
    )
    .unwrap();
    let pure_ok = crate::common::denim_cmd()
        .current_dir(&app)
        .args(["check"])
        .output()
        .unwrap();
    assert!(
        pure_ok.status.success(),
        "target.os must not require capabilities:\n{}",
        String::from_utf8_lossy(&pure_ok.stderr)
    );

    fs::write(
        dep.join("src/lib.den"),
        "use std.os\npub fn get_home() -> Option[string] {\n    return os.home()\n}\n",
    )
    .unwrap();
    fs::write(
        app.join("src/main.den"),
        "use vars_gate_dep\nfn main() {\n    _ := vars_gate_dep.get_home()\n}\n",
    )
    .unwrap();
    let denied = crate::common::denim_cmd()
        .current_dir(&app)
        .args(["check"])
        .output()
        .unwrap();
    assert!(
        !denied.status.success(),
        "os.home() in dep without allow = [\"vars\"] must be rejected"
    );
}

#[test]
fn target_os_proves_inactive_branches_and_rejects_impossible_branches() {
    let dir = TempDir::new("target_os_rules");

    // 1. Impossible branch in `if` / `else if` / `else` is a compile error.
    for (name, src) in [
        (
            "nested_conflict",
            "use std.os\nfn main() {\n    if target.os == os.Kind.Windows {\n        if target.os == os.Kind.Linux {\n            print(\"bad\")\n        }\n    }\n}\n",
        ),
        (
            "impossible_else",
            "use std.os\nfn main() {\n    if target.os == os.Kind.Windows {\n        print(\"w\")\n    } else if target.os == os.Kind.MacOs {\n        print(\"m\")\n    } else if target.os == os.Kind.Linux {\n        print(\"l\")\n    } else {\n        print(\"never\")\n    }\n}\n",
        ),
        (
            "impossible_and",
            "use std.os\nfn main() {\n    if target.os == os.Kind.Windows && target.os == os.Kind.MacOs {\n        print(\"never\")\n    }\n}\n",
        ),
    ] {
        let pk = dir.0.join(format!("{name}.den"));
        fs::write(&pk, src).unwrap();
        let chk = crate::common::denim_cmd()
            .args(["check", pk.to_str().unwrap()])
            .output()
            .unwrap();
        assert!(
            !chk.status.success(),
            "expected impossible target.os branch `{name}` to fail check"
        );
        let err = String::from_utf8_lossy(&chk.stderr);
        assert!(
            err.contains("never be true"),
            "expected impossible-branch message for `{name}`, got:\n{err}"
        );
    }

    // 2. Inactive OS branch is still type-checked and proved under unproved = "error".
    let other_os = if cfg!(target_os = "windows") {
        "Linux"
    } else {
        "Windows"
    };
    let pkg = dir.0.join("prove_inactive");
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::write(
        pkg.join("package.toml"),
        "[package]\nname = \"prove_inactive\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n",
    )
    .unwrap();
    fs::write(
        pkg.join("src/main.den"),
        format!(
            "use std.os\nfn bad(xs: []int, i: int) -> int {{\n    if target.os == os.Kind.{other_os} {{\n        return xs[i]\n    }}\n    return 0\n}}\nfn main() {{\n    arr := [1, 2]\n    print(\"{{bad(arr[..], 0)}}\")\n}}\n"
        ),
    )
    .unwrap();
    let chk = crate::common::denim_cmd()
        .current_dir(&pkg)
        .args(["check"])
        .output()
        .unwrap();
    assert!(
        !chk.status.success(),
        "unproved bounds check in inactive OS branch must fail under unproved = \"error\""
    );
}

#[test]
fn fs_exists_and_stat_disk_sim_san_and_gating() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("fs_exists_stat");
    let work = dir.0.join("work");
    let sub = work.join("sub_dir");
    fs::create_dir_all(&sub).unwrap();
    let empty_file = work.join("empty.txt");
    let hello_file = work.join("hello.txt");
    fs::write(&empty_file, "").unwrap();
    fs::write(&hello_file, "hello world").unwrap();
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(&hello_file, work.join("link_ok")).unwrap();
        std::os::unix::fs::symlink(work.join("does_not_exist"), work.join("link_dangling"))
            .unwrap();
    }

    let pk = dir.0.join("stat_test.den");
    fs::write(
        &pk,
        "\
use std.fs
use std.mem
use std.os
use std.sim

fn kind_name(k: fs.Kind) -> string {
    return switch k {
        case fs.Kind.File: \"file\"
        case fs.Kind.Folder: \"folder\"
        case fs.Kind.Link: \"link\"
    }
}

fn main() -> Result[void, _] {
    args := os.args()
    assert(args.len >= 2)
    root := args[1].clone()
    f_empty := \"{root}/empty.txt\"
    f_hello := \"{root}/hello.txt\"
    f_dir := \"{root}/sub_dir\"
    f_link := \"{root}/link_ok\"
    f_dangle := \"{root}/link_dangling\"
    f_miss := \"{root}/missing.txt\"

    with Alloc = mem.none {
        if !fs.exists(f_empty) { panic(\"missing f_empty\") }
        if !fs.exists(f_hello) { panic(\"missing f_hello\") }
        if !fs.exists(f_dir) { panic(\"missing f_dir\") }
        if !fs.exists(f_link) { panic(\"missing f_link\") }
        if !fs.exists(f_dangle) { panic(\"missing f_dangle\") }
        if fs.exists(f_miss) { panic(\"unexpected f_miss\") }
    }

    st_empty := fs.stat(f_empty)?
    if kind_name(st_empty.kind) != \"file\" || st_empty.size != 0 { panic(\"bad st_empty\") }

    st_hello := fs.stat(f_hello)?
    if kind_name(st_hello.kind) != \"file\" || st_hello.size != 11 { panic(\"bad st_hello\") }

    st_dir := fs.stat(f_dir)?
    if kind_name(st_dir.kind) != \"folder\" { panic(\"bad st_dir\") }

    st_link := fs.stat(f_link)?
    if kind_name(st_link.kind) != \"link\" { panic(\"bad st_link\") }

    st_dangle := fs.stat(f_dangle)?
    if kind_name(st_dangle.kind) != \"link\" { panic(\"bad st_dangle\") }

    switch fs.stat(f_miss) {
        case Err(fs.Error.NotFound(p)):
            if p != f_miss { panic(\"bad missing path\") }
        default:
            panic(\"expected NotFound for missing path\")
    }

    // sim.Disk checks
    mut disk := sim.Disk.new()
    disk.add(\"a/b.txt\", \"hello\")
    disk.add(\"empty.txt\", \"\")
    with Fs = disk.fs() {
        with Alloc = mem.none {
            if !fs.exists(\"a/b.txt\") { panic(\"sim missing a/b.txt\") }
            if !fs.exists(\"empty.txt\") { panic(\"sim missing empty.txt\") }
            if !fs.exists(\"a\") { panic(\"sim missing a\") }
            if !fs.exists(\"a/\") { panic(\"sim missing a/\") }
            if fs.exists(\"nope\") { panic(\"sim unexpected nope\") }
        }
        s1 := fs.stat(\"a/b.txt\")?
        if kind_name(s1.kind) != \"file\" || s1.size != 5 { panic(\"bad sim s1\") }
        s2 := fs.stat(\"empty.txt\")?
        if kind_name(s2.kind) != \"file\" || s2.size != 0 { panic(\"bad sim s2\") }
        s3 := fs.stat(\"a\")?
        if kind_name(s3.kind) != \"folder\" || s3.size != 0 { panic(\"bad sim s3\") }
        s4 := fs.stat(\"a/\")?
        if kind_name(s4.kind) != \"folder\" || s4.size != 0 { panic(\"bad sim s4\") }
        switch fs.stat(\"nope\") {
            case Err(fs.Error.NotFound(p)):
                if p != \"nope\" { panic(\"bad sim missing path\") }
            default:
                panic(\"expected NotFound on sim.Disk\")
        }
    }

    print(\"stat-ok\")
    return
}
",
    )
    .unwrap();

    let san_bin = build_r14_san_binary(&pk, &dir.0, "stat_test");
    let run = Command::new(&san_bin).arg(&work).output().unwrap();
    assert!(
        run.status.success(),
        "stat_test_san failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout), "stat-ok\n");

    // fs.stat under `with Alloc = mem.none` must be rejected at compile time.
    let none_pk = dir.0.join("stat_mem_none.den");
    fs::write(
        &none_pk,
        "\
use std.fs
use std.mem

fn main() {
    with Alloc = mem.none {
        _ := fs.stat(\"a.txt\")
    }
}
",
    )
    .unwrap();
    let chk_none = crate::common::denim_cmd()
        .args(["check", none_pk.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        !chk_none.status.success(),
        "expected fs.stat under mem.none to be rejected"
    );
    let none_err = String::from_utf8_lossy(&chk_none.stderr);
    assert!(
        none_err.contains("alloc") || none_err.contains("mem.none"),
        "{none_err}"
    );

    // Capability gating: dep calling fs.exists or fs.stat without allow = ["fs"] is rejected.
    let app = dir.0.join("fs_stat_gate_app");
    let dep = dir.0.join("fs_stat_gate_dep");
    fs::create_dir_all(app.join("src")).unwrap();
    fs::create_dir_all(dep.join("src")).unwrap();
    fs::write(
        dep.join("package.toml"),
        "[package]\nname = \"fs_stat_gate_dep\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        app.join("package.toml"),
        format!(
            "[package]\nname = \"fs_stat_gate_app\"\nversion = \"0.1.0\"\n\n[deps]\nfs_stat_gate_dep = {{ path = \"{}\" }}\n",
            dep.display()
        ),
    )
    .unwrap();
    for (name, body) in [
        (
            "exists",
            "use std.fs\npub fn probe(p: string) -> bool {\n    return fs.exists(p)\n}\n",
        ),
        (
            "stat",
            "use std.fs\npub fn probe(p: string) -> Result[fs.Info, fs.Error] {\n    return fs.stat(p)\n}\n",
        ),
    ] {
        fs::write(dep.join("src/lib.den"), body).unwrap();
        fs::write(
            app.join("src/main.den"),
            "use fs_stat_gate_dep\nfn main() {\n    _ := fs_stat_gate_dep.probe(\"a\")\n}\n",
        )
        .unwrap();
        let denied = crate::common::denim_cmd()
            .current_dir(&app)
            .args(["check"])
            .output()
            .unwrap();
        assert!(
            !denied.status.success(),
            "fs.{name} in dep without allow = [\"fs\"] must be rejected"
        );
    }
}

#[test]
fn strings_case_and_equal_fold_under_san_mem_none_and_oom() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("strings_case_fold");
    let pk = dir.0.join("case_fold.den");
    fs::write(
        &pk,
        "\
use std.mem
use std.strings

fn main() -> Result[void, _] {
    // to_lower / to_upper happy path + boundary bytes + non-ASCII unchanged
    if strings.to_lower(\"\") != \"\" { panic(\"l0\") }
    if strings.to_upper(\"\") != \"\" { panic(\"u0\") }
    if strings.to_lower(\"Hello, World! 123 _-AzZa\") != \"hello, world! 123 _-azza\" { panic(\"l1\") }
    if strings.to_upper(\"Hello, World! 123 _-AzZa\") != \"HELLO, WORLD! 123 _-AZZA\" { panic(\"u1\") }
    if strings.to_lower(\"@AZ[\") != \"@az[\" { panic(\"l2\") }
    low_arr := [u8(96), u8(97), u8(122), u8(123)]
    up_arr := [u8(96), u8(65), u8(90), u8(123)]
    if strings.to_upper(low_arr.raw_str()) != up_arr.raw_str() { panic(\"u2\") }
    if strings.to_lower(\"CAFÉ\") != \"cafÉ\" { panic(\"l3\") }
    if strings.to_upper(\"café\") != \"CAFé\" { panic(\"u3\") }

    // try_ forms happy path + empty string
    if strings.try_to_lower(\"\")? != \"\" { panic(\"tl0\") }
    if strings.try_to_upper(\"\")? != \"\" { panic(\"tu0\") }
    if strings.try_to_lower(\"AbC_9\")? != \"abc_9\" { panic(\"tl1\") }
    if strings.try_to_upper(\"AbC_9\")? != \"ABC_9\" { panic(\"tu1\") }

    // try_ forms OOM under tight mem.Limit
    mut lim := mem.Limit.new(4)
    with Alloc = lim.alloc() {
        switch strings.try_to_lower(\"too long for four bytes\") {
            case Err(AllocError.OutOfMemory):
            default:
                panic(\"expected OutOfMemory from try_to_lower\")
        }
        switch strings.try_to_upper(\"too long for four bytes\") {
            case Err(AllocError.OutOfMemory):
            default:
                panic(\"expected OutOfMemory from try_to_upper\")
        }
    }
    if lim.used() != 0 { panic(\"leak under limit\") }

    // equal_fold runs with zero allocation under mem.none
    bt_arr := [u8(96)]
    lb_arr := [u8(123)]
    backtick := bt_arr.raw_str()
    lbrace := lb_arr.raw_str()
    with Alloc = mem.none {
        if !strings.equal_fold(\"\", \"\") { panic(\"ef0\") }
        if strings.equal_fold(\"\", \"a\") { panic(\"ef1\") }
        if strings.equal_fold(\"a\", \"\") { panic(\"ef2\") }
        if strings.equal_fold(\"abc\", \"abcd\") { panic(\"ef3\") }
        if !strings.equal_fold(\"Hello-123_AZ\", \"hELLO-123_az\") { panic(\"ef4\") }
        if strings.equal_fold(\"@\", backtick) { panic(\"ef5\") }
        if strings.equal_fold(\"[\", lbrace) { panic(\"ef6\") }
        if !strings.equal_fold(\"café\", \"CAFé\") { panic(\"ef7\") }
        if strings.equal_fold(\"café\", \"CAFÉ\") { panic(\"ef8\") }
    }

    print(\"strings-case-ok\")
    return
}
",
    )
    .unwrap();

    let san_bin = build_r14_san_binary(&pk, &dir.0, "case_fold");
    let run = Command::new(&san_bin).output().unwrap();
    assert!(
        run.status.success(),
        "case_fold_san failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout), "strings-case-ok\n");

    // Allocating forms must be rejected inside `with Alloc = mem.none`.
    for (name, call) in [
        ("to_lower", "strings.to_lower(\"A\")"),
        ("to_upper", "strings.to_upper(\"a\")"),
    ] {
        let none_pk = dir.0.join(format!("{name}_mem_none.den"));
        fs::write(
            &none_pk,
            format!(
                "use std.mem\nuse std.strings\nfn main() {{\n    with Alloc = mem.none {{\n        _ := {call}\n    }}\n}}\n"
            ),
        )
        .unwrap();
        let chk = crate::common::denim_cmd()
            .args(["check", none_pk.to_str().unwrap()])
            .output()
            .unwrap();
        assert!(
            !chk.status.success(),
            "expected {name} under mem.none to be rejected"
        );
    }

    // `try_to_lower`, `try_to_upper`, and `equal_fold` pass under `oom = "error"`.
    let oom_pkg = dir.0.join("oom_pkg");
    fs::create_dir_all(oom_pkg.join("src")).unwrap();
    fs::write(
        oom_pkg.join("package.toml"),
        "[package]\nname = \"oom_pkg\"\nversion = \"0.1.0\"\n\n[checks]\noom = \"error\"\n",
    )
    .unwrap();
    fs::write(
        oom_pkg.join("src/main.den"),
        "\
use std.strings

fn main() -> Result[void, AllocError] {
    a := strings.try_to_lower(\"Hello\")?
    b := strings.try_to_upper(\"hello\")?
    if !strings.equal_fold(a, b) {
        panic(\"mismatch\")
    }
    return
}
",
    )
    .unwrap();
    let chk_oom = crate::common::denim_cmd()
        .current_dir(&oom_pkg)
        .args(["check"])
        .output()
        .unwrap();
    assert!(
        chk_oom.status.success(),
        "try_to_lower/try_to_upper/equal_fold should pass under oom = \"error\":\n{}",
        String::from_utf8_lossy(&chk_oom.stderr)
    );
}

#[test]
fn path_join_for_and_clean_for_under_san() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("path_win_posix");
    let pk = dir.0.join("path_os.den");
    fs::write(
        &pk,
        r#"use std.os
use std.path

fn check_eq(got: string, want: string, label: string) {
    if got != want {
        panic("mismatch {label}: got `{got}` want `{want}`")
    }
}

fn main() {
    win := os.Kind.Windows
    lin := os.Kind.Linux
    mac := os.Kind.MacOs

    // path.join_for(Windows, ...)
    check_eq(path.join_for(win, "a", "b"), "a\\b", "wj1")
    check_eq(path.join_for(win, "C:\\Users\\alice", ".vscode"), "C:\\Users\\alice\\.vscode", "wj2")
    check_eq(path.join_for(win, "C:\\Users\\alice\\", ".vscode"), "C:\\Users\\alice\\.vscode", "wj3")
    check_eq(path.join_for(win, "C:/a/", "b"), "C:/a/b", "wj4")
    check_eq(path.join_for(win, "C:\\", "foo"), "C:\\foo", "wj5")
    check_eq(path.join_for(win, "C:", "foo"), "C:foo", "wj6")
    check_eq(path.join_for(win, "c:", "bar"), "c:bar", "wj7")
    check_eq(path.join_for(win, "C:\\a", "D:\\b"), "D:\\b", "wj8")
    check_eq(path.join_for(win, "C:\\a", "D:b"), "D:b", "wj9")
    check_eq(path.join_for(win, "C:\\a", "\\b"), "C:\\b", "wj10")
    check_eq(path.join_for(win, "C:\\a", "\\root"), "C:\\root", "wj10b")
    check_eq(path.join_for(win, "C:\\a", "/root"), "C:/root", "wj11")
    check_eq(path.join_for(win, "a", "\\b"), "\\b", "wj11b")
    check_eq(path.join_for(win, "C:\\a", "\\\\srv\\share\\x"), "\\\\srv\\share\\x", "wj12")
    check_eq(path.join_for(win, "", "b"), "b", "wj13")
    check_eq(path.join_for(win, "a", ""), "a", "wj14")

    // path.clean_for(Windows, ...)
    check_eq(path.clean_for(win, ""), ".", "wc1")
    check_eq(path.clean_for(win, "a/b/../c"), "a\\c", "wc2")
    check_eq(path.clean_for(win, "C:/a/./b/../c/"), "C:\\a\\c", "wc3")
    check_eq(path.clean_for(win, "C:\\a\\.."), "C:\\", "wc4")
    check_eq(path.clean_for(win, "C:\\.."), "C:\\", "wc5")
    check_eq(path.clean_for(win, "C:"), "C:.", "wc6")
    check_eq(path.clean_for(win, "C:a/../b"), "C:b", "wc7")
    check_eq(path.clean_for(win, "C:a/../../b"), "C:..\\b", "wc8")
    check_eq(path.clean_for(win, "\\a\\..\\b"), "\\b", "wc9")
    check_eq(path.clean_for(win, "\\\\server"), "\\\\server", "wc10")
    check_eq(path.clean_for(win, "\\\\server\\"), "\\\\server", "wc10b")
    check_eq(path.clean_for(win, "//server"), "\\\\server", "wc10c")
    check_eq(path.clean_for(win, "\\\\"), "\\", "wc10d")
    check_eq(path.clean_for(win, "\\\\server\\share\\a\\..\\b"), "\\\\server\\share\\b", "wc11")
    check_eq(path.clean_for(win, "//server/share/a/.."), "\\\\server\\share", "wc12")
    check_eq(path.clean_for(win, "\\\\server\\share\\..\\.."), "\\\\server\\share", "wc13")
    check_eq(path.clean_for(win, "\\\\?\\C:\\a\\..\\b"), "\\\\?\\C:\\a\\..\\b", "wc14")
    check_eq(path.clean_for(win, "\\\\?\\UNC\\srv\\share\\a\\..\\b"), "\\\\?\\UNC\\srv\\share\\a\\..\\b", "wc15")

    // path.join_for(Linux/MacOs, ...)
    check_eq(path.join_for(lin, "a", "b"), "a/b", "pj1")
    check_eq(path.join_for(mac, "/Users/alice", ".vscode"), "/Users/alice/.vscode", "pj2")
    check_eq(path.join_for(lin, "/Users/alice/", ".vscode"), "/Users/alice/.vscode", "pj3")
    check_eq(path.join_for(lin, "/", "foo"), "/foo", "pj4")
    check_eq(path.join_for(lin, "a\\b", "c"), "a\\b/c", "pj5")
    check_eq(path.join_for(lin, "a", "C:\\foo"), "a/C:\\foo", "pj6")
    check_eq(path.join_for(lin, "a/b", "/abs"), "/abs", "pj7")
    check_eq(path.join_for(lin, "", "b"), "b", "pj8")
    check_eq(path.join_for(lin, "a", ""), "a", "pj9")

    // path.clean_for(Linux/MacOs, ...)
    check_eq(path.clean_for(lin, ""), ".", "pc1")
    check_eq(path.clean_for(mac, "/"), "/", "pc2")
    check_eq(path.clean_for(lin, "///a//b/../c/"), "/a/c", "pc3")
    check_eq(path.clean_for(lin, "/../a/./b"), "/a/b", "pc4")
    check_eq(path.clean_for(lin, "a/../../b"), "../b", "pc5")
    check_eq(path.clean_for(lin, "a\\b"), "a\\b", "pc6")
    check_eq(path.clean_for(lin, "C:/a/../b"), "C:/b", "pc7")

    print("path-os-ok")
}
"#,
    )
    .unwrap();

    let san_bin = build_r14_san_binary(&pk, &dir.0, "path_os");
    let run = Command::new(&san_bin).output().unwrap();
    assert!(
        run.status.success(),
        "path_os_san failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout), "path-os-ok\n");

    // Allocating path.join_for / path.clean_for functions must be rejected inside `with Alloc = mem.none`.
    for (name, call) in [
        ("win_join", "path.join_for(os.Kind.Windows, \"a\", \"b\")"),
        ("win_clean", "path.clean_for(os.Kind.Windows, \"a/b\")"),
        ("posix_join", "path.join_for(os.Kind.Linux, \"a\", \"b\")"),
        ("posix_clean", "path.clean_for(os.Kind.MacOs, \"a/b\")"),
    ] {
        let none_pk = dir.0.join(format!("{name}_mem_none.den"));
        fs::write(
            &none_pk,
            format!(
                "use std.mem\nuse std.os\nuse std.path\nfn main() {{\n    with Alloc = mem.none {{\n        _ := {call}\n    }}\n}}\n"
            ),
        )
        .unwrap();
        let chk = crate::common::denim_cmd()
            .args(["check", none_pk.to_str().unwrap()])
            .output()
            .unwrap();
        assert!(
            !chk.status.success(),
            "expected {name} under mem.none to be rejected"
        );
    }
}

#[test]
#[allow(clippy::too_many_lines)]
fn fs_mkdir_remove_rename_copy_link_under_san_and_gating() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("fs_ops_e2e");
    let work = dir.0.join("work");
    fs::create_dir_all(&work).unwrap();

    let pk = dir.0.join("fs_ops.den");
    fs::write(
        &pk,
        r#"use std.fs
use std.os
use std.sim
use std.strings

fn kind_name(k: fs.Kind) -> string {
    return switch k {
        case fs.Kind.File: "file"
        case fs.Kind.Folder: "folder"
        case fs.Kind.Link: "link"
    }
}

fn main() -> Result[void, _] {
    args := os.args()
    assert(args.len >= 2)
    root := args[1].clone()

    // mkdir and mkdir_all
    d1 := "{root}/d1"
    fs.mkdir(d1)?
    st1 := fs.stat(d1)?
    if kind_name(st1.kind) != "folder" { panic("mkdir kind") }
    switch fs.mkdir(d1) {
        case Err(e):
            switch e {
                case fs.Error.Exists(p):
                    if p != d1 { panic("bad mkdir exists path") }
                default:
                    panic("expected Exists from mkdir on existing folder")
            }
            if "{e}" != "already exists: {d1}" { panic("bad mkdir exists fmt") }
        case Ok():
            panic("expected Err from mkdir on existing folder")
    }

    deep := "{root}/tree/a/b/c"
    fs.mkdir_all(deep)?
    fs.mkdir_all(deep)?
    st_deep := fs.stat(deep)?
    if kind_name(st_deep.kind) != "folder" { panic("mkdir_all kind") }

    // write, copy, rename
    src_file := "{root}/tree/a/hello.txt"
    fs.write(src_file, "hello fs")?
    switch fs.mkdir(src_file) {
        case Err(fs.Error.Exists(p)):
            if p != src_file { panic("bad mkdir existing file path") }
        default:
            panic("expected Exists from mkdir on existing file")
    }
    switch fs.copy(src_file, d1) {
        case Err(e):
            switch e {
                case fs.Error.Exists(p):
                    if p != d1 { panic("bad copy onto folder path") }
                default:
                    panic("expected Exists from copy onto folder")
            }
            if "{e}" != "already exists: {d1}" { panic("bad copy onto folder fmt") }
        case Ok():
            panic("expected Err from copy onto folder")
    }
    copied := "{root}/copied.txt"
    fs.copy(src_file, copied)?
    if fs.read(copied)? != "hello fs" { panic("copy content") }

    // Multi-chunk (> 8 KiB) copy + permission preservation + sim.Disk parity
    big_src := "{root}/big_src.txt"
    big_dst := "{root}/big_dst.txt"
    big_data := strings.repeat("ab", 5000)
    fs.write(big_src, big_data)?
    fs.set_mode(big_src, 0o750)?
    fs.copy(big_src, big_dst)?
    if fs.read(big_dst)? != big_data { panic("big copy content") }
    if (fs.stat(big_dst)?.mode & 0o777) != 0o750 { panic("big copy mode") }
    fs.remove(big_src)?
    fs.remove(big_dst)?

    mut disk := sim.Disk.new()
    disk.add("sim_src.txt", "from sim")
    with Fs = disk.fs() {
        fs.copy("sim_src.txt", "sim_dst.txt")?
        if fs.read("sim_dst.txt")? != "from sim" { panic("sim copy content") }
    }

    moved := "{root}/moved.txt"
    fs.rename(copied, moved)?
    if fs.exists(copied) { panic("rename old still exists") }
    if fs.read(moved)? != "hello fs" { panic("rename content") }

    // link (file and folder)
    file_link := "{root}/file_link"
    fs.link(moved, file_link)?
    st_fl := fs.stat(file_link)?
    if kind_name(st_fl.kind) != "link" { panic("file link kind") }
    if fs.read(file_link)? != "hello fs" { panic("file link read") }

    dir_link := "{root}/dir_link"
    fs.link(d1, dir_link)?
    st_dl := fs.stat(dir_link)?
    if kind_name(st_dl.kind) != "link" { panic("dir link kind") }
    switch fs.mkdir_all(dir_link) {
        case Err(_):
        case Ok():
            panic("mkdir_all must not follow a link")
    }
    dir_link_copy := "{root}/dir_link_copy"
    fs.copy_all(dir_link, dir_link_copy)?
    st_dlc := fs.stat(dir_link_copy)?
    if kind_name(st_dlc.kind) != "link" { panic("copy_all dir_link kind") }
    fs.write("{d1}/keep.txt", "stay")?
    fs.remove_all(dir_link_copy)?
    if fs.exists(dir_link_copy) { panic("remove_all dir_link_copy") }
    if fs.read("{d1}/keep.txt")? != "stay" { panic("remove_all followed dir link") }
    fs.remove("{d1}/keep.txt")?

    // copy_all (recursive tree including nested file and symlink)
    fs.link(src_file, "{root}/tree/a/sub_link")?
    tree_copy := "{root}/tree_copy"
    fs.copy_all("{root}/tree", tree_copy)?
    if fs.read("{tree_copy}/a/hello.txt")? != "hello fs" { panic("copy_all file") }
    st_cl := fs.stat("{tree_copy}/a/sub_link")?
    if kind_name(st_cl.kind) != "link" { panic("copy_all link") }
    st_cd := fs.stat("{tree_copy}/a/b/c")?
    if kind_name(st_cd.kind) != "folder" { panic("copy_all dir") }

    // remove (file, link, empty dir)
    fs.remove(file_link)?
    if fs.exists(file_link) { panic("remove file_link") }
    fs.remove(dir_link)?
    if fs.exists(dir_link) { panic("remove dir_link") }
    fs.remove(d1)?
    if fs.exists(d1) { panic("remove empty dir") }
    fs.remove(moved)?
    if fs.exists(moved) { panic("remove file") }

    // remove_all (directory tree and nonexistent path)
    fs.remove_all("{root}/tree")?
    if fs.exists("{root}/tree") { panic("remove_all tree") }
    fs.remove_all(tree_copy)?
    if fs.exists(tree_copy) { panic("remove_all tree_copy") }
    fs.remove_all("{root}/does_not_exist")?

    // Error paths
    switch fs.remove("{root}/missing_rm") {
        case Err(fs.Error.NotFound(p)):
            if p != "{root}/missing_rm" { panic("bad rm path") }
        default:
            panic("expected NotFound from remove")
    }
    switch fs.rename("{root}/missing_src", "{root}/dst") {
        case Err(fs.Error.NotFound(p)):
            if p != "{root}/missing_src" { panic("bad rename path") }
        default:
            panic("expected NotFound from rename")
    }
    switch fs.copy("{root}/missing_cp", "{root}/dst") {
        case Err(fs.Error.NotFound(p)):
            if p != "{root}/missing_cp" { panic("bad copy path") }
        default:
            panic("expected NotFound from copy")
    }

    print("fs-ops-ok")
    return
}
"#,
    )
    .unwrap();

    let san_bin = build_r14_san_binary(&pk, &dir.0, "fs_ops");
    let run = Command::new(&san_bin).arg(&work).output().unwrap();
    assert!(
        run.status.success(),
        "fs_ops_san failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout), "fs-ops-ok\n");

    // Capability gating: dep calling any of the 8 without allow = ["fs"] is rejected.
    let app = dir.0.join("fs_ops_gate_app");
    let dep = dir.0.join("fs_ops_gate_dep");
    fs::create_dir_all(app.join("src")).unwrap();
    fs::create_dir_all(dep.join("src")).unwrap();
    fs::write(
        dep.join("package.toml"),
        "[package]\nname = \"fs_ops_gate_dep\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        app.join("package.toml"),
        format!(
            "[package]\nname = \"fs_ops_gate_app\"\nversion = \"0.1.0\"\n\n[deps]\nfs_ops_gate_dep = {{ path = \"{}\" }}\n",
            dep.display()
        ),
    )
    .unwrap();
    for (name, call) in [
        ("mkdir", "fs.mkdir(\"a\")"),
        ("mkdir_all", "fs.mkdir_all(\"a/b\")"),
        ("remove", "fs.remove(\"a\")"),
        ("remove_all", "fs.remove_all(\"a\")"),
        ("rename", "fs.rename(\"a\", \"b\")"),
        ("copy", "fs.copy(\"a\", \"b\")"),
        ("copy_all", "fs.copy_all(\"a\", \"b\")"),
        ("link", "fs.link(\"a\", \"b\")"),
    ] {
        fs::write(
            dep.join("src/lib.den"),
            format!(
                "use std.fs\npub fn act() -> Result[void, fs.Error] {{\n    return {call}\n}}\n"
            ),
        )
        .unwrap();
        fs::write(
            app.join("src/main.den"),
            "use fs_ops_gate_dep\nfn main() {\n    _ := fs_ops_gate_dep.act()\n}\n",
        )
        .unwrap();
        let denied = crate::common::denim_cmd()
            .current_dir(&app)
            .args(["check"])
            .output()
            .unwrap();
        assert!(
            !denied.status.success(),
            "fs.{name} in dep without allow = [\"fs\"] must be rejected"
        );
    }
}

#[test]
fn proc_cmd_quote_for_and_std_errors_format_under_san() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("proc_fmt_quote");
    let pk = dir.0.join("fmt_quote.den");
    fs::write(
        &pk,
        r#"use std.fs
use std.io
use std.mem
use std.os
use std.proc

fn check_eq(got: string, want: string, label: string) {
    if got != want {
        panic("mismatch {label}: got `{got}` want `{want}`")
    }
}

fn main() {
    cmd := proc.Cmd{
        bin: "git",
        args: [..]string{
            "hello world",
            "a\"b",
            "it's",
            "",
            "C:\\dir\\",
            "C:\\my dir\\",
            "plain_1@%+=:,./-",
        },
        dir: Some("/ignored/dir"),
        env: Some([..]os.Var{os.Var{ name: "IGNORED", value: "1" }}),
        input: "ignored input",
    }

    want_posix := "git 'hello world' 'a\"b' 'it'\\''s' '' 'C:\\dir\\' 'C:\\my dir\\' plain_1@%+=:,./-"
    want_win := "git \"hello world\" \"a\\\"b\" it's \"\" C:\\dir\\ \"C:\\my dir\\\\\" plain_1@%+=:,./-"

    check_eq(proc.quote_for(os.Kind.Linux, cmd), want_posix, "quote_linux")
    check_eq(proc.quote_for(os.Kind.MacOs, cmd), want_posix, "quote_macos")
    check_eq(proc.quote_for(os.Kind.Windows, cmd), want_win, "quote_windows")

    want_host := switch target.os {
        case os.Kind.Windows: want_win
        case os.Kind.MacOs, os.Kind.Linux: want_posix
    }
    check_eq("{cmd}", want_host, "fmt_cmd")

    e_nf := fs.Error.NotFound("a/b.txt")
    e_pd := fs.Error.PermissionDenied("/etc/shadow")
    e_io := fs.Error.Io("disk.img", os.Code(0))
    e_full := fs.Error.Io("disk.img", os.Code(28))
    e_busy := fs.Error.Busy("a.exe")
    e_p_nf := proc.Error.NotFound("rustc")
    e_p_dir := proc.Error.BadDir("/nope")
    e_p_perm := proc.Error.NotPermitted
    e_p_start := proc.Error.FailedToStart(os.Code(0))
    e_p_code := proc.Error.FailedToStart(os.Code(7))
    e_io_code := io.Error.Io(os.Code(28))
    e_io_none := io.Error.Io(os.Code(0))
    e_p_oom := proc.Error.OutOfMemory
    e_io_closed := io.Error.Closed

    with Alloc = mem.none {
        print("CMD={cmd}")
        print("FS1={e_nf}")
        print("FS2={e_pd}")
        print("FS3={e_io}")
        print("FS4={e_full}")
        print("FS5={e_busy}")
        print("IO1={e_io_closed}")
        print("P1={e_p_nf}")
        print("P2={e_p_dir}")
        print("P3={e_p_perm}")
        print("P4={e_p_start}")
        print("P5={e_p_oom}")
        print("P6={e_p_code}")
        print("IO2={e_io_code}")
        print("IO3={e_io_none}")
    }
}
"#,
    )
    .unwrap();

    let san_bin = build_r14_san_binary(&pk, &dir.0, "fmt_quote");
    let run = Command::new(&san_bin).output().unwrap();
    assert!(
        run.status.success(),
        "fmt_quote_san failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    let expected_cmd = if cfg!(target_os = "windows") {
        "git \"hello world\" \"a\\\"b\" it's \"\" C:\\dir\\ \"C:\\my dir\\\\\" plain_1@%+=:,./-"
    } else {
        "git 'hello world' 'a\"b' 'it'\\''s' '' 'C:\\dir\\' 'C:\\my dir\\' plain_1@%+=:,./-"
    };
    let expected = format!(
        "\
CMD={expected_cmd}
FS1=not found: a/b.txt
FS2=permission denied: /etc/shadow
FS3=i/o error: disk.img
FS4=i/o error: disk.img (os error 28)
FS5=in use by another program: a.exe
IO1=stream closed
P1=rustc: program not found
P2=no such folder: /nope
P3=not permitted to run programs
P4=failed to start
P5=out of memory
P6=failed to start (os error 7)
IO2=i/o error (os error 28)
IO3=i/o error
"
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout), expected);
}

#[test]
fn take_mem_replace_and_ring_buffer_under_san_and_reject() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("take_mem_replace_ring");
    let pk = dir.0.join("ring_buf.den");
    fs::write(
        &pk,
        r#"use std.mem

struct Ring[T] {
    slots: [64]Option[T]
    head: int in 0..64
    len: int in 0..=64

    fn new() -> Ring[T] {
        return Ring[T]{ slots: [64]Option[T]{}, head: 0, len: 0 }
    }

    fn push(mut self, own val: T) -> bool {
        if self.len == 64 {
            return false
        }
        idx := (self.head + self.len) % 64
        self.slots[idx] = Some(own val)
        self.len += 1
        return true
    }

    fn pop(mut self) -> Option[T] {
        if self.len == 0 {
            return None
        }
        item := self.slots[self.head].take()
        self.head = (self.head + 1) % 64
        self.len -= 1
        return item
    }
}

fn main() {
    mut ring := Ring[string].new()
    for i in 0..80 {
        if !ring.push(own "item-{i}") {
            got := ring.pop() or "none"
            assert(got == "item-{i - 64}")
            if !ring.push(own "item-{i}") {
                panic("push failed after pop")
            }
        }
    }
    mut count := 0
    for {
        switch ring.pop() {
            case Some(s):
                assert(s == "item-{16 + count}")
                count += 1
            case None:
                break
        }
    }
    assert(count == 64)

    mut xs := [..]string{"a", "b", "c"}
    taken_xs := xs.take()
    if xs.len != 0 || taken_xs.len != 3 || taken_xs[1] != "b" {
        panic("list take mismatch")
    }

    mut s := "hello world"
    taken_s := s.take()
    if s != "" || taken_s != "hello world" {
        panic("string take mismatch")
    }

    mut cur := "old-val"
    prev := mem.replace(mut cur, "new-val")
    if prev != "old-val" || cur != "new-val" {
        panic("mem.replace mismatch")
    }

    print("ring-ok")
}
"#,
    )
    .unwrap();

    let san_bin = build_r14_san_binary(&pk, &dir.0, "ring_buf");
    let run = Command::new(&san_bin).output().unwrap();
    assert!(
        run.status.success(),
        "ring_buf_san failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout), "ring-ok\n");

    // Reject test: `own` on a borrowed place gets `.take()` or `mem.replace` fix, never `.replace(...)`.
    let bad_pk = dir.0.join("ring_bad.den");
    fs::write(
        &bad_pk,
        r#"struct Ring[T] {
    slots: [64]Option[T]
    head: int in 0..64

    fn bad_pop(mut self) -> Option[T] {
        return consume(own self.slots[self.head])
    }
}

fn consume[T](own x: Option[T]) -> Option[T] {
    return x
}

fn main() {
    mut r := Ring[string]{ slots: [64]Option[string]{}, head: 0 }
    _ := r.bad_pop()
}
"#,
    )
    .unwrap();
    let chk = crate::common::denim_cmd()
        .args(["check", bad_pk.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        !chk.status.success(),
        "expected moving out of borrowed slot to be rejected"
    );
    let err = String::from_utf8_lossy(&chk.stderr);
    assert!(
        err.contains(".take()") || err.contains("mem.replace"),
        "expected `.take()` or `mem.replace` fix, got:\n{err}"
    );
    assert!(
        !err.contains("`.replace("),
        "old `.replace(...)` hint should be gone, got:\n{err}"
    );
}

#[test]
fn panic_interpolating_std_error_emits_format_fn_under_san() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("panic_std_error_fmt");
    let pk = dir.0.join("cli_panic.den");
    fs::write(
        &pk,
        r#"use std.cli
use std.os

fn parse_cli(argv: []string) -> Result[string, cli.Error] {
    mut a := cli.parser(argv)
    mut verbose := false
    for arg := a.next()? {
        switch arg {
            case .Flag(name):
                switch name {
                    case "-v":
                        verbose = true
                    default:
                        return Err(.Unexpected(name.clone()))
                }
            case .Word(_):
        }
    }
    return "verbose={verbose}"
}

fn main() {
    summary := parse_cli(os.args()) or e {
        panic("{e}")
    }
    print(summary)
}
"#,
    )
    .unwrap();

    let san_bin = build_r14_san_binary(&pk, &dir.0, "cli_panic");
    let ok_run = Command::new(&san_bin).arg("-v").output().unwrap();
    assert!(
        ok_run.status.success(),
        "cli_panic ok failed:\n{}",
        String::from_utf8_lossy(&ok_run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&ok_run.stdout), "verbose=true\n");

    let bad_run = Command::new(&san_bin).arg("--nope").output().unwrap();
    assert_eq!(bad_run.status.code(), Some(70));
    let stderr = String::from_utf8_lossy(&bad_run.stderr);
    assert!(
        stderr.contains("trap:") && stderr.contains("--nope"),
        "expected formatted cli.Error in panic trap, got:\n{stderr}"
    );
}

#[test]
fn fs_symlinks_mode_temp_os_euid_io_tty() {
    let dir = TempDir::new("fs_symlinks_mode_temp_os_euid_io_tty");
    let pk = dir.0.join("src");
    fs::create_dir_all(&pk).unwrap();
    fs::write(
        dir.0.join("package.toml"),
        "[package]\nname = \"fs_ext_test\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        pk.join("main.den"),
        r##"use std.fs
use std.io
use std.os

fn run_checks() -> Result[void, fs.Error] {
    td := fs.temp_dir()
    if td.len == 0 { panic("empty temp_dir") }
    if !fs.exists(td) { panic("temp_dir missing") }

    tmp := fs.make_temp_dir("denim-ext-")?
    if !fs.exists(tmp) { panic("make_temp_dir missing") }
    st_tmp := fs.stat(tmp)?
    switch st_tmp.kind {
        case fs.Kind.Folder:
            _ := 0
        default: panic("make_temp_dir not folder")
    }

    tool_path := "{tmp}/tool.sh"
    fs.write(tool_path, "#!/bin/sh\necho hi\n")?
    fs.set_mode(tool_path, 0o755)?
    st_t := fs.stat(tool_path)?
    if st_t.mode != 0o755 { panic("expected mode 0o755") }
    if st_t.modified_ns <= 0 { panic("expected positive modified_ns") }

    link_path := "{tmp}/tool_link"
    fs.link(tool_path, link_path)?
    got_target := fs.read_link(link_path)?
    if got_target != tool_path { panic("read_link mismatch") }

    rp_target := fs.real_path(tool_path)?
    rp_link := fs.real_path(link_path)?
    if rp_link != rp_target { panic("real_path mismatch") }

    // set_mode follows symlinks
    fs.set_mode(link_path, 0o644)?
    st_t2 := fs.stat(tool_path)?
    if st_t2.mode != 0o644 { panic("set_mode via symlink failed") }

    // read_link on non-symlink returns Error.Io
    switch fs.read_link(tool_path) {
        case Err(fs.Error.Io(_, _)):
            _ := 0
        default: panic("expected Io from read_link on regular file")
    }

    // read_link / real_path / set_mode on missing path return Error.NotFound
    switch fs.read_link("{tmp}/missing") {
        case Err(fs.Error.NotFound(_)):
            _ := 0
        default: panic("expected NotFound from read_link")
    }
    switch fs.real_path("{tmp}/missing") {
        case Err(fs.Error.NotFound(_)):
            _ := 0
        default: panic("expected NotFound from real_path")
    }
    switch fs.set_mode("{tmp}/missing", 0o644) {
        case Err(fs.Error.NotFound(_)):
            _ := 0
        default: panic("expected NotFound from set_mode")
    }

    // os.euid() returns Some(_) on POSIX
    switch os.euid() {
        case Some(_):
            _ := 0
        case None: panic("expected Some from os.euid on POSIX")
    }

    // io.Output.is_tty() is false when captured via pipe
    if io.stdout().is_tty() { panic("captured stdout should not be tty") }
    if io.stdin().is_tty() { panic("captured stdin should not be tty") }

    fs.remove_all(tmp)?
    print("fs-ext-ok")
    return
}

fn main() {
    run_checks() or e {
        panic("check failed: {e}")
    }
}
"##,
    )
    .unwrap();

    let san_bin = build_r14_san_binary(&pk, &dir.0, "fs_ext_test");
    let run = Command::new(&san_bin).output().unwrap();
    assert!(
        run.status.success(),
        "fs_ext_test failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout), "fs-ext-ok\n");
}

#[test]
fn fs_real_path_without_runtime_check_compiles_cleanly() {
    let dir = TempDir::new("fs_real_path_no_trap");
    let pk = dir.0.join("pkg");
    fs::create_dir_all(pk.join("src")).unwrap();
    fs::write(
        pk.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        pk.join("src/main.den"),
        r##"use std.fs

fn is_folder(p: string) -> Result[bool, fs.Error] {
    real := fs.real_path(p)?
    info := fs.stat(real)?
    return info.kind == .Folder
}

fn main() -> Result[void, fs.Error] {
    tmp := fs.make_temp_dir("denim-rp-")?
    ok := is_folder(tmp)?
    fs.remove_all(tmp)?
    if ok {
        print("folder")
    }
    return
}
"##,
    )
    .unwrap();

    let san_bin = build_r14_san_binary(&pk, &dir.0, "fs_real_path_no_trap");
    let run = Command::new(&san_bin).output().unwrap();
    assert!(
        run.status.success(),
        "fs_real_path_no_trap failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout), "folder\n");
}

#[test]
fn fs_is_dir_follows_links_sim_and_gating() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("fs_is_dir");
    let work = dir.0.join("work");
    let sub = work.join("folder");
    fs::create_dir_all(&sub).unwrap();
    let file = work.join("file.txt");
    fs::write(&file, "hi").unwrap();
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(&sub, work.join("link_folder")).unwrap();
        std::os::unix::fs::symlink(&file, work.join("link_file")).unwrap();
        std::os::unix::fs::symlink(work.join("missing_target"), work.join("link_dangling"))
            .unwrap();
    }

    let pk = dir.0.join("is_dir_test.den");
    fs::write(
        &pk,
        r##"use std.fs
use std.mem
use std.os
use std.sim

fn main() -> Result[void, _] {
    args := os.args()
    assert(args.len >= 2)
    root := args[1].clone()
    p_folder := "{root}/folder"
    p_file := "{root}/file.txt"
    p_link_folder := "{root}/link_folder"
    p_link_file := "{root}/link_file"
    p_dangle := "{root}/link_dangling"
    p_missing := "{root}/missing"

    with Alloc = mem.none {
        if !fs.is_dir(p_folder) { panic("folder should be dir") }
        if fs.is_dir(p_file) { panic("file should not be dir") }
        if !fs.is_dir(p_link_folder) { panic("link to folder should be dir") }
        if fs.is_dir(p_link_file) { panic("link to file should not be dir") }
        if fs.is_dir(p_dangle) { panic("dangling link should not be dir") }
        if fs.is_dir(p_missing) { panic("missing should not be dir") }

        if !fs.exists(p_link_folder) { panic("link_folder should exist") }
        if !fs.exists(p_link_file) { panic("link_file should exist") }
        if !fs.exists(p_dangle) { panic("dangling link should exist") }
    }

    st_lf := fs.stat(p_link_folder)?
    if st_lf.kind != .Link { panic("stat(link_folder) must not follow link") }
    st_lfi := fs.stat(p_link_file)?
    if st_lfi.kind != .Link { panic("stat(link_file) must not follow link") }
    st_d := fs.stat(p_dangle)?
    if st_d.kind != .Link { panic("stat(link_dangling) must not follow link") }

    mut disk := sim.Disk.new()
    disk.add("a/b.txt", "hello")
    with Fs = disk.fs() {
        with Alloc = mem.none {
            if !fs.is_dir("a") { panic("sim a should be dir") }
            if !fs.is_dir("a/") { panic("sim a/ should be dir") }
            if fs.is_dir("a/b.txt") { panic("sim a/b.txt should not be dir") }
            if fs.is_dir("nope") { panic("sim nope should not be dir") }
        }
    }

    print("is-dir-ok")
    return
}
"##,
    )
    .unwrap();

    let san_bin = build_r14_san_binary(&pk, &dir.0, "is_dir_test");
    let run = Command::new(&san_bin).arg(&work).output().unwrap();
    assert!(
        run.status.success(),
        "is_dir_test failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout), "is-dir-ok\n");

    // Capability gating: dep calling fs.is_dir without allow = ["fs"] is rejected.
    let app = dir.0.join("fs_is_dir_gate_app");
    let dep = dir.0.join("fs_is_dir_gate_dep");
    fs::create_dir_all(app.join("src")).unwrap();
    fs::create_dir_all(dep.join("src")).unwrap();
    fs::write(
        dep.join("package.toml"),
        "[package]\nname = \"fs_is_dir_gate_dep\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        dep.join("src/lib.den"),
        "use std.fs\npub fn probe(p: string) -> bool {\n    return fs.is_dir(p)\n}\n",
    )
    .unwrap();
    fs::write(
        app.join("package.toml"),
        format!(
            "[package]\nname = \"fs_is_dir_gate_app\"\nversion = \"0.1.0\"\n\n[deps]\nfs_is_dir_gate_dep = {{ path = \"{}\" }}\n",
            dep.display()
        ),
    )
    .unwrap();
    fs::write(
        app.join("src/main.den"),
        "use fs_is_dir_gate_dep\nfn main() {\n    _ := fs_is_dir_gate_dep.probe(\".\")\n}\n",
    )
    .unwrap();
    let chk = crate::common::denim_cmd()
        .args(["check", app.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        !chk.status.success(),
        "expected dep calling fs.is_dir without allow = [\"fs\"] to be rejected"
    );
    let err = String::from_utf8_lossy(&chk.stderr);
    assert!(err.contains("fs"), "expected fs gating error:\n{err}");
}

#[test]
fn fs_is_dir_and_no_trap_limit_tests() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("fs_is_dir_limits");
    let work = dir.0.join("work");
    let sub = work.join("folder");
    let no_exec = work.join("no_exec");
    let no_exec_inner = no_exec.join("inner");
    fs::create_dir_all(&sub).unwrap();
    fs::create_dir_all(&no_exec_inner).unwrap();
    let file = work.join("file.txt");
    fs::write(&file, "hi").unwrap();
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(&sub, work.join("link_folder")).unwrap();
        std::os::unix::fs::symlink(work.join("link_folder"), work.join("link_chain_folder"))
            .unwrap();
        std::os::unix::fs::symlink("folder", work.join("link_rel_folder")).unwrap();
        std::os::unix::fs::symlink(&file, work.join("link_file")).unwrap();
        std::os::unix::fs::symlink(work.join("link_file"), work.join("link_chain_file")).unwrap();
        std::os::unix::fs::symlink(work.join("loop_b"), work.join("loop_a")).unwrap();
        std::os::unix::fs::symlink(work.join("loop_a"), work.join("loop_b")).unwrap();
    }

    // 1. Adversarial OS & sim.Disk edge cases for fs.is_dir.
    let edge_pk = dir.0.join("is_dir_edges.den");
    fs::write(
        &edge_pk,
        r##"use std.fs
use std.mem
use std.os
use std.sim

fn main() -> Result[void, _] {
    args := os.args()
    assert(args.len >= 2)
    root := args[1].clone()
    p_folder := "{root}/folder"
    p_with_extra := "{root}/folder/extra"
    p_padded := "  {root}/folder  "
    p_nul := "{root}/folder\0extra"
    p_no_exec := "{root}/no_exec"
    p_no_exec_inner := "{root}/no_exec/inner"

    if !fs.is_dir("{root}/folder/") { panic("trailing slash folder") }
    if !fs.is_dir("{root}/link_folder/") { panic("trailing slash link_folder") }
    if !fs.is_dir("{root}/link_chain_folder") { panic("symlink chain to folder") }
    if !fs.is_dir("{root}/link_rel_folder") { panic("relative symlink to folder") }
    if fs.is_dir("{root}/file.txt/") { panic("trailing slash file") }
    if fs.is_dir("{root}/link_file/") { panic("trailing slash link_file") }
    if fs.is_dir("{root}/link_chain_file") { panic("symlink chain to file") }
    if fs.is_dir("{root}/loop_a") { panic("symlink loop should be false") }
    if fs.is_dir("{root}/file.txt/sub") { panic("ENOTDIR path should be false") }
    if fs.is_dir("") { panic("empty path should be false") }
    if fs.is_dir(p_nul) { panic("embedded NUL should be false") }

    // Non-NUL-terminated string views (slice and trim).
    if p_folder.len <= p_with_extra.len {
        view := p_with_extra[0..p_folder.len]
        if !fs.is_dir(view) { panic("slice view to folder should be true") }
    }
    if !fs.is_dir(p_padded.trim()) { panic("trimmed view to folder should be true") }

    // Unsearchable parent directory (when not root).
    is_root := switch os.euid() {
        case Some(uid): uid == 0
        case None: false
    }
    if !is_root {
        fs.set_mode(p_no_exec, 0o000)?
        got := fs.is_dir(p_no_exec_inner)
        fs.set_mode(p_no_exec, 0o755)?
        if got { panic("unreadable child dir should be false") }
    }

    // sim.Disk edge cases: empty string, file with trailing slash, double slash, dot, empty disk.
    mut disk := sim.Disk.new()
    with Fs = disk.fs() {
        if fs.is_dir("") { panic("empty sim disk empty path") }
        if fs.is_dir(".") { panic("empty sim disk dot") }
        if fs.is_dir("a") { panic("empty sim disk a") }
    }
    disk.add("a/b.txt", "hello")
    with Fs = disk.fs() {
        with Alloc = mem.none {
            if fs.is_dir("") { panic("sim empty path should be false") }
            if !fs.is_dir(".") { panic("sim dot should be true") }
            if !fs.is_dir("a//") { panic("sim double slash should be true") }
            if !fs.is_dir("./a") { panic("sim ./a should be true") }
            if fs.is_dir("a/b.txt/") { panic("sim file with trailing slash should be false") }
            if fs.is_dir("a\0b") { panic("sim embedded NUL should be false") }
        }
    }

    print("edges-ok")
    return
}
"##,
    )
    .unwrap();

    let edge_bin = build_r14_san_binary(&edge_pk, &dir.0, "is_dir_edges");
    let run = Command::new(&edge_bin).arg(&work).output().unwrap();
    assert!(
        run.status.success(),
        "is_dir_edges failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout), "edges-ok\n");

    // 2. Minimal zero-trap programs (must compile cleanly under -Werror without emitting denim_rt_trap).
    let no_trap_cases = [
        (
            "only_real_path",
            "use std.fs\nfn probe(p: string) -> Result[bool, fs.Error] {\n    real := fs.real_path(p)?\n    info := fs.stat(real)?\n    return info.kind == .Folder\n}\nfn main() {\n    _ := probe(\".\") or _ { return }\n}\n",
        ),
        (
            "only_read_link",
            "use std.fs\nfn probe(p: string) -> Result[string, fs.Error] {\n    return fs.read_link(p)\n}\nfn main() {\n    _ := probe(\".\") or _ { return }\n}\n",
        ),
        (
            "only_make_temp_dir",
            "use std.fs\nfn probe() -> Result[void, fs.Error] {\n    t := fs.make_temp_dir(\"denim-nt-\")?\n    fs.remove_all(t)?\n    return\n}\nfn main() {\n    probe() or _ { return }\n}\n",
        ),
        (
            "only_is_dir",
            "use std.fs\nfn main() {\n    if fs.is_dir(\".\") { print(\"ok\") }\n}\n",
        ),
        (
            "only_sim_is_dir",
            "use std.fs\nuse std.sim\nfn main() {\n    mut d := sim.Disk.new()\n    d.add(\"a/b.txt\", \"x\")\n    with Fs = d.fs() {\n        if fs.is_dir(\"a\") { print(\"ok\") }\n    }\n}\n",
        ),
    ];
    for (name, src) in no_trap_cases {
        let p = dir.0.join(format!("{name}.den"));
        fs::write(&p, src).unwrap();
        let bin = build_r14_san_binary(&p, &dir.0, name);
        let r = Command::new(&bin).output().unwrap();
        assert!(
            r.status.success(),
            "{name} failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&r.stdout),
            String::from_utf8_lossy(&r.stderr)
        );
    }

    // 3. Reject tests: const eval and wrong argument type.
    for (name, src) in [
        (
            "const_is_dir",
            "use std.fs\nconst BAD := fs.is_dir(\".\")\nfn main() {\n    _ := BAD\n}\n",
        ),
        (
            "bad_arg_is_dir",
            "use std.fs\nfn main() {\n    _ := fs.is_dir(123)\n}\n",
        ),
    ] {
        let p = dir.0.join(format!("{name}.den"));
        fs::write(&p, src).unwrap();
        let chk = crate::common::denim_cmd()
            .args(["check", p.to_str().unwrap()])
            .output()
            .unwrap();
        assert!(!chk.status.success(), "expected {name} to be rejected");
    }
}

#[test]
fn proc_status_inherits_stdio_and_returns_exit() {
    let dir = TempDir::new("proc_status_inherits_stdio_and_returns_exit");
    let pk = dir.0.join("src");
    fs::create_dir_all(&pk).unwrap();
    fs::write(
        dir.0.join("package.toml"),
        "[package]\nname = \"proc_status_test\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        pk.join("main.den"),
        r#"use std.os
use std.proc

fn exit_code(e: proc.Exit) -> int {
    switch e {
        case proc.Exit.Code(c): return c
        case proc.Exit.Signal(s): return -s
    }
}

fn main() {
    e1 := proc.status(proc.Cmd{
        bin: "/bin/sh",
        args: [..]string{"-c", "printf 'child-out\n'; printf 'child-err\n' >&2; exit 0"},
        dir: None,
        input: "",
    }) or e {
        panic("status 1 err: {e}")
    }
    if exit_code(e1) != 0 { panic("expected exit 0") }

    e2 := proc.status(proc.Cmd{
        bin: "/bin/sh",
        args: [..]string{"-c", "exit 42"},
        dir: None,
        input: "",
    }) or e {
        panic("status 2 err: {e}")
    }
    if exit_code(e2) != 42 { panic("expected exit 42") }

    e3 := proc.status(proc.Cmd{
        bin: "/bin/cat",
        args: [..]string{},
        dir: None,
        input: "piped-in\n",
    }) or e {
        panic("status 3 err: {e}")
    }
    if exit_code(e3) != 0 { panic("expected exit 0 from cat") }

    e4 := proc.status(proc.Cmd{
        bin: "/bin/sh",
        args: [..]string{"-c", "printf 'env=%s\n' \"$DENIM_STATUS_VAR\""},
        dir: None,
        env: Some([..]os.Var{os.Var{ name: "DENIM_STATUS_VAR", value: "ok" }}),
        input: "",
    }) or e {
        panic("status 4 err: {e}")
    }
    if exit_code(e4) != 0 { panic("expected exit 0 from env") }

    switch proc.status(proc.Cmd{
        bin: "/nonexistent_denim_bin_xyz",
        args: [..]string{},
        dir: None,
        input: "",
    }) {
        case Err(proc.Error.NotFound(_)):
            _ := 0
        default: panic("expected NotFound from missing bin")
    }

    print("proc-status-ok")
}
"#,
    )
    .unwrap();

    let san_bin = build_r14_san_binary(&pk, &dir.0, "proc_status_test");
    let run = Command::new(&san_bin).output().unwrap();
    assert!(
        run.status.success(),
        "proc_status_test failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    let stdout = String::from_utf8_lossy(&run.stdout);
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(
        stdout.contains("child-out\n"),
        "missing inherited stdout:\n{stdout}"
    );
    assert!(
        stdout.contains("piped-in\n"),
        "missing piped stdin->stdout:\n{stdout}"
    );
    assert!(stdout.contains("env=ok\n"), "missing env output:\n{stdout}");
    assert!(
        stdout.contains("proc-status-ok\n"),
        "missing final marker:\n{stdout}"
    );
    assert!(
        stderr.contains("child-err\n"),
        "missing inherited stderr:\n{stderr}"
    );
}

#[test]
fn fs_info_set_len_symlink_mtime_and_sim_disk_under_san() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("fs_info_set_len_sim");
    let work = dir.0.join("work");
    fs::create_dir_all(&work).unwrap();
    let stamp_path = work.join("stamp.txt");
    {
        let f = fs::File::create(&stamp_path).unwrap();
        let target_time =
            std::time::UNIX_EPOCH + std::time::Duration::new(1_700_000_000, 123_456_789);
        f.set_modified(target_time).unwrap();
    }
    let actual_mtime = fs::metadata(&stamp_path).unwrap().modified().unwrap();
    let expected_ns = actual_mtime
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos() as i64;
    let work_str = work.to_string_lossy().replace('\\', "/");
    let stamp_str = stamp_path.to_string_lossy().replace('\\', "/");

    let pk = dir.0.join("fs_set_len_sim.den");
    fs::write(
        &pk,
        format!(
            r##"use std.fs
use std.sim

fn run_disk() -> Result[void, fs.Error] {{
    st := fs.stat("{stamp_str}")?
    if st.modified_ns != {expected_ns} {{
        panic("mtime mismatch before set_mode")
    }}
    fs.set_mode("{stamp_str}", 0o640)?
    st2 := fs.stat("{stamp_str}")?
    if st2.mode != 0o640 {{
        panic("mode mismatch after set_mode")
    }}
    if st2.modified_ns != {expected_ns} {{
        panic("mtime changed across set_mode")
    }}

    ln := "{work_str}/stamp.link"
    fs.link("{stamp_str}", ln)?
    if fs.read_link(ln)? != "{stamp_str}" {{
        panic("read_link mismatch")
    }}
    st_ln := fs.stat(ln)?
    switch st_ln.kind {{
        case .Link:
            _ := 0
        default: panic("stat followed symlink")
    }}
    switch fs.read_link("{stamp_str}") {{
        case Err(.Io(_, _)):
            _ := 0
        default: panic("read_link on regular file should be Io")
    }}

    sp := "{work_str}/sparse.bin"
    fs.write(sp, "abcd")?
    fs.set_len(sp, 4096)?
    st_sp := fs.stat(sp)?
    if st_sp.size != 4096 {{
        panic("sparse grow size mismatch")
    }}
    grown := fs.read(sp)?
    gb := []u8(grown)
    if gb.len != 4096 || gb[0] != 97 || gb[3] != 100 || gb[4] != 0 || gb[4095] != 0 {{
        panic("sparse grow bytes mismatch")
    }}
    fs.set_len(sp, 2)?
    st_tr := fs.stat(sp)?
    if st_tr.size != 2 {{
        panic("truncate size mismatch")
    }}
    if fs.read(sp)? != "ab" {{
        panic("truncate bytes mismatch")
    }}

    sp_ln := "{work_str}/sparse.link"
    fs.link(sp, sp_ln)?
    fs.set_len(sp_ln, 1)?
    if fs.read(sp)? != "a" {{
        panic("set_len through symlink failed")
    }}
    switch fs.set_len("{work_str}/missing", 8) {{
        case Err(.NotFound(_)):
            _ := 0
        default: panic("set_len on missing should be NotFound")
    }}
    return
}}

fn run_sim() -> Result[void, fs.Error] {{
    mut d := sim.Disk.new()
    d.add("a.txt", "hello")
    with Fs = d.fs() {{
        s1 := fs.stat("a.txt")?
        if s1.size != 5 || s1.mode != 0o644 || s1.modified_ns <= 0 {{
            panic("sim initial stat mismatch")
        }}
        fs.set_mode("a.txt", 0o600)?
        s2 := fs.stat("a.txt")?
        if s2.mode != 0o600 || s2.modified_ns != s1.modified_ns {{
            panic("sim set_mode mismatch")
        }}
        fs.link("a.txt", "a.link")?
        sl := fs.stat("a.link")?
        switch sl.kind {{
            case .Link:
                _ := 0
            default: panic("sim stat followed link")
        }}
        if fs.read_link("a.link")? != "a.txt" {{
            panic("sim read_link mismatch")
        }}
        switch fs.read_link("a.txt") {{
            case Err(.Io(_, _)):
                _ := 0
            default: panic("sim read_link non-link should be Io")
        }}
        fs.set_mode("a.link", 0o755)?
        s3 := fs.stat("a.txt")?
        if s3.mode != 0o755 || s3.modified_ns != s1.modified_ns {{
            panic("sim set_mode via link mismatch")
        }}
        fs.set_len("a.link", 8)?
        s4 := fs.stat("a.txt")?
        if s4.size != 8 || s4.modified_ns <= s3.modified_ns {{
            panic("sim set_len grow mismatch")
        }}
        sim_data := fs.read("a.txt")?
        b := []u8(sim_data)
        if b.len != 8 || b[0] != 104 || b[5] != 0 || b[7] != 0 {{
            panic("sim set_len zero fill mismatch")
        }}
        fs.set_len("a.txt", 3)?
        if fs.read("a.txt")? != "hel" {{
            panic("sim set_len truncate mismatch")
        }}
    }}
    return
}}

fn main() {{
    run_disk() or e {{ panic("disk failed: {{e}}") }}
    run_sim() or e {{ panic("sim failed: {{e}}") }}
    print("fs-info-set-len-sim-ok")
}}
"##
        ),
    )
    .unwrap();

    let san_bin = build_r14_san_binary(&pk, &dir.0, "fs_info_set_len_sim");
    let run = Command::new(&san_bin).output().unwrap();
    assert!(
        run.status.success(),
        "fs_info_set_len_sim failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&run.stdout),
        "fs-info-set-len-sim-ok\n"
    );
}

#[test]
fn proc_try_quote_for_and_oom_error_under_san() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("proc_try_quote");
    let oom_pkg = dir.0.join("oom_pkg");
    fs::create_dir_all(oom_pkg.join("src")).unwrap();
    fs::write(
        oom_pkg.join("package.toml"),
        "[package]\nname = \"oom_pkg\"\nversion = \"0.1.0\"\n\n[checks]\noom = \"error\"\n",
    )
    .unwrap();
    fs::write(
        oom_pkg.join("src/main.den"),
        r##"use std.os
use std.proc

fn run() -> Result[void, AllocError] {
    mut args := [..]string{}
    args.try_push("hello world")?
    args.try_push("a\"b")?
    args.try_push("it's")?
    args.try_push("")?
    args.try_push("C:\\dir\\")?
    args.try_push("C:\\my dir\\")?
    args.try_push("plain_1@%+=:,./-")?
    cmd := proc.Cmd{
        bin: "git",
        args: own args,
        dir: None,
        env: None,
        input: "",
    }
    want_posix := "git 'hello world' 'a\"b' 'it'\\''s' '' 'C:\\dir\\' 'C:\\my dir\\' plain_1@%+=:,./-"
    want_win := "git \"hello world\" \"a\\\"b\" it's \"\" C:\\dir\\ \"C:\\my dir\\\\\" plain_1@%+=:,./-"
    if proc.try_quote_for(os.Kind.Linux, cmd)? != want_posix {
        panic("linux mismatch")
    }
    if proc.try_quote_for(os.Kind.MacOs, cmd)? != want_posix {
        panic("macos mismatch")
    }
    if proc.try_quote_for(os.Kind.Windows, cmd)? != want_win {
        panic("windows mismatch")
    }
    print("proc-try-quote-ok")
    return
}

fn main() {
    run() or { panic("oom") }
}
"##,
    )
    .unwrap();
    let chk_oom = crate::common::denim_cmd()
        .current_dir(&oom_pkg)
        .args(["check"])
        .output()
        .unwrap();
    assert!(
        chk_oom.status.success(),
        "proc.try_quote_for should pass under oom = \"error\":\n{}",
        String::from_utf8_lossy(&chk_oom.stderr)
    );
    let san_bin = build_r14_san_binary(&oom_pkg.join("src/main.den"), &dir.0, "proc_try_quote");
    let run = Command::new(&san_bin).output().unwrap();
    assert!(
        run.status.success(),
        "proc_try_quote failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout), "proc-try-quote-ok\n");

    let bad_pkg = dir.0.join("bad_oom_pkg");
    fs::create_dir_all(bad_pkg.join("src")).unwrap();
    fs::write(
        bad_pkg.join("package.toml"),
        "[package]\nname = \"bad_oom_pkg\"\nversion = \"0.1.0\"\n\n[checks]\noom = \"error\"\n",
    )
    .unwrap();
    fs::write(
        bad_pkg.join("src/main.den"),
        r##"use std.os
use std.proc

fn main() {
    cmd := proc.Cmd{ bin: "git", args: [..]string{}, dir: None, env: None, input: "" }
    _ := proc.quote_for(os.Kind.Linux, cmd)
}
"##,
    )
    .unwrap();
    let chk_bad = crate::common::denim_cmd()
        .current_dir(&bad_pkg)
        .args(["check"])
        .output()
        .unwrap();
    assert!(
        !chk_bad.status.success(),
        "proc.quote_for should be rejected under oom = \"error\""
    );
}

#[test]
fn fs_read_link_set_mode_set_len_without_runtime_check_compiles_cleanly() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("fs_meta_no_trap");
    let pk = dir.0.join("pkg");
    fs::create_dir_all(pk.join("src")).unwrap();
    fs::write(
        pk.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        pk.join("src/main.den"),
        r##"use std.fs

fn main() -> Result[void, fs.Error] {
    tmp := fs.make_temp_dir("denim-notrap-")?
    f := "{tmp}/a.bin"
    ln := "{tmp}/a.ln"
    fs.write(f, "hello")?
    fs.set_mode(f, 0o644)?
    fs.set_len(f, 16)?
    fs.link(f, ln)?
    tgt := fs.read_link(ln)?
    st := fs.stat(ln)?
    fs.remove_all(tmp)?
    if tgt == f && st.kind == .Link {
        print("no-trap-ok")
    }
    return
}
"##,
    )
    .unwrap();

    let san_bin = build_r14_san_binary(&pk, &dir.0, "fs_meta_no_trap");
    let run = Command::new(&san_bin).output().unwrap();
    assert!(
        run.status.success(),
        "fs_meta_no_trap failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout), "no-trap-ok\n");
}

#[test]
fn fs_read_bytes_and_write_bytes_under_san_and_gating() {
    if !clang_available() {
        return;
    }
    let dir = TempDir::new("fs_read_write_bytes");
    let work = dir.0.join("work");
    fs::create_dir_all(&work).unwrap();

    let pk = dir.0.join("fs_bytes.den");
    fs::write(
        &pk,
        r##"use std.fs
use std.os
use std.sim

fn check_bytes(got: []u8, want: []u8, label: string) {
    if got.len != want.len {
        panic("{label}: len {got.len} != {want.len}")
    }
    for i in 0..want.len {
        if got[i] != want[i] {
            panic("{label}: byte {i} mismatch")
        }
    }
}

fn run_suite(prefix: string, test_links: bool) -> Result[void, fs.Error] {
    empty_path := "{prefix}empty.bin"
    empty := [..]u8{}
    fs.write_bytes(empty_path, empty)?
    got_empty := fs.read_bytes(empty_path)?
    check_bytes(got_empty, empty, "empty")

    bin_path := "{prefix}binary.bin"
    payload := [
        u8(0x00), u8(0x01), u8(0x7F), u8(0x80), u8(0xC0),
        u8(0xAF), u8(0xFE), u8(0xFF), u8(0x00), u8(0x41), u8(0x00),
    ]
    fs.write_bytes(bin_path, payload[..])?
    got_bin := fs.read_bytes(bin_path)?
    check_bytes(got_bin, payload[..], "binary")

    // Overwrite truncates existing file
    short := [u8(0xFF), u8(0x00), u8(0x80)]
    fs.write_bytes(bin_path, short[..])?
    got_short := fs.read_bytes(bin_path)?
    check_bytes(got_short, short[..], "truncate")

    // Multi-chunk (> 8192 bytes) with embedded NULs and non-UTF-8 bytes
    big_path := "{prefix}big.bin"
    mut big := [..]u8{}
    for i in 0..20000 {
        big.push(u8(i % 256))
    }
    fs.write_bytes(big_path, big)?
    got_big := fs.read_bytes(big_path)?
    check_bytes(got_big, big, "big")

    if test_links {
        ln := "{prefix}bin.link"
        fs.link(bin_path, ln)?
        check_bytes(fs.read_bytes(ln)?, short[..], "read_link_target")
        fs.write_bytes(ln, payload[..])?
        check_bytes(fs.read_bytes(bin_path)?, payload[..], "write_link_target")
    }

    missing := "{prefix}does_not_exist.bin"
    switch fs.read_bytes(missing) {
        case Err(.NotFound(p)):
            if p != missing { panic("bad missing path") }
        default:
            panic("expected NotFound from read_bytes")
    }
    return
}

fn main() -> Result[void, _] {
    args := os.args()
    assert(args.len >= 2)
    root := args[1].clone()
    run_suite("{root}/", true)?

    // Disk-only error paths: reading a directory and writing into a missing parent
    switch fs.read_bytes(root) {
        case Err(.Io(_, _)):
        default:
            panic("expected Io reading directory")
    }
    switch fs.write_bytes("{root}/no_such_dir/out.bin", [u8(1)][..]) {
        case Err(.NotFound(_)):
        default:
            panic("expected NotFound writing into missing parent")
    }

    // sim.Disk parity
    disk := sim.Disk.new()
    with Fs = disk.fs() {
        run_suite("sim/", false)?
    }

    print("fs-bytes-ok")
    return
}
"##,
    )
    .unwrap();

    let san_bin = build_r14_san_binary(&pk, &dir.0, "fs_bytes");
    let run = Command::new(&san_bin).arg(&work).output().unwrap();
    assert!(
        run.status.success(),
        "fs_bytes_san failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout), "fs-bytes-ok\n");

    // Capability gating: dep calling read_bytes or write_bytes without allow = ["fs"] is rejected.
    let app = dir.0.join("fs_bytes_gate_app");
    let dep = dir.0.join("fs_bytes_gate_dep");
    fs::create_dir_all(app.join("src")).unwrap();
    fs::create_dir_all(dep.join("src")).unwrap();
    fs::write(
        dep.join("package.toml"),
        "[package]\nname = \"fs_bytes_gate_dep\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        app.join("package.toml"),
        format!(
            "[package]\nname = \"fs_bytes_gate_app\"\nversion = \"0.1.0\"\n\n[deps]\nfs_bytes_gate_dep = {{ path = \"{}\" }}\n",
            dep.display()
        ),
    )
    .unwrap();
    for (name, body) in [
        (
            "read_bytes",
            "use std.fs\npub fn act() -> Result[[..]u8, fs.Error] {\n    return fs.read_bytes(\"a\")\n}\n",
        ),
        (
            "write_bytes",
            "use std.fs\npub fn act() -> Result[void, fs.Error] {\n    return fs.write_bytes(\"a\", [u8(0)][..])\n}\n",
        ),
    ] {
        fs::write(dep.join("src/lib.den"), body).unwrap();
        fs::write(
            app.join("src/main.den"),
            "use fs_bytes_gate_dep\nfn main() {\n    _ := fs_bytes_gate_dep.act()\n}\n",
        )
        .unwrap();
        let denied = crate::common::denim_cmd()
            .current_dir(&app)
            .args(["check"])
            .output()
            .unwrap();
        assert!(
            !denied.status.success(),
            "fs.{name} in dep without allow = [\"fs\"] must be rejected"
        );
    }

    // Reject test: fs.read_bytes inside `with Alloc = mem.none` must fail at check time.
    let none_pk = dir.0.join("read_bytes_mem_none.den");
    fs::write(
        &none_pk,
        "use std.fs\nuse std.mem\nfn main() {\n    with Alloc = mem.none {\n        _ := fs.read_bytes(\"a\")\n    }\n}\n",
    )
    .unwrap();
    let chk_none = crate::common::denim_cmd()
        .args(["check", none_pk.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        !chk_none.status.success(),
        "expected fs.read_bytes under mem.none to be rejected"
    );
}

/// Builds `src` in debug or release, compiles the emitted C under `ASan` and `UBSan`, and
/// returns the sanitized binary.
#[cfg(unix)]
fn build_sanitized(dir: &Path, stem: &str, src: &str, release: bool) -> std::path::PathBuf {
    let src_path = dir.join(format!("{stem}.den"));
    fs::write(&src_path, src).expect("write source");
    let c_out = dir.join(format!("{stem}.c"));
    let mut build = crate::common::denim_cmd();
    build
        .arg("build")
        .arg(&src_path)
        .arg("--emit-c")
        .arg(&c_out);
    build.arg("-o").arg(dir.join(format!("{stem}_plain")));
    if release {
        build.arg("--release");
    }
    let out = build.output().expect("denim build");
    assert!(
        out.status.success(),
        "denim build failed:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let bin = dir.join(format!("{stem}_san"));
    let cc = Command::new("clang")
        .args(crate::common::CLANG_SAN_FLAGS)
        .arg(if release { "-O2" } else { "-O0" })
        .arg(&c_out)
        .args(crate::common::emitted_shims(&c_out))
        .arg("-o")
        .arg(&bin)
        .output()
        .expect("clang");
    assert!(
        cc.status.success(),
        "clang failed:\n{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    bin
}

#[cfg(unix)]
const STD_OS_PROGRAM: &str = r#"
use std.mem
use std.os

fn show(name: string) {
    if v := os.var(name) {
        if v.len > 100 {
            print("{name}: {v.len} bytes")
        } else {
            print("{name}: [{v}]")
        }
    } else {
        print("{name}: unset")
    }
}

fn main() {
    for a in os.args()[1..os.args().len] {
        print("arg [{a}]")
    }
    show("P_SET")
    show("P_EMPTY")
    show("P_MISSING")
    show("P_BIG")
    show("P_RAW")
    show("A=B")
    show("P_SET\0tail")
    for v in os.vars() {
        if v.name.len > 0 && v.name.starts_with("P_") {
            print("var {v.name} {v.value.len}")
        }
    }
    home := os.home() or "none"
    print("home {home}")
    if _ := os.euid() {
        print("euid")
    }
    cwd := os.cwd()
    print(cwd)
    with Alloc = mem.none {
        _ := os.var("P_SET")
        _ := os.args()
        _ := os.euid()
    }
}
"#;

#[cfg(unix)]
#[test]
fn std_os_reads_the_process_the_same_under_sanitizers() {
    use std::ffi::OsStr;
    use std::os::unix::ffi::OsStrExt;

    if !clang_available() {
        return;
    }
    let dir = temp_dir("std-os");
    let work = dir.join("run in ü");
    fs::create_dir_all(&work).expect("work dir");
    let work = fs::canonicalize(&work).expect("canonical work dir");
    let big = "x".repeat(100_000);
    for release in [false, true] {
        let bin = build_sanitized(dir.path(), "os", STD_OS_PROGRAM, release);
        let out = Command::new(&bin)
            .args(["one", "", "two words"])
            .current_dir(&work)
            .env_clear()
            .env("P_SET", "value")
            .env("P_EMPTY", "")
            .env("P_BIG", &big)
            .env("P_RAW", OsStr::from_bytes(b"a\xffz"))
            .env("HOME", "")
            .output()
            .expect("run");
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let mut want = b"arg [one]\narg []\narg [two words]\n\
                         P_SET: [value]\nP_EMPTY: []\nP_MISSING: unset\nP_BIG: 100000 bytes\n\
                         P_RAW: [a\xffz]\nA=B: unset\nP_SET\0tail: [value]\n\
                         var P_BIG 100000\nvar P_EMPTY 0\nvar P_RAW 3\nvar P_SET 5\n\
                         home none\neuid\n"
            .to_vec();
        want.extend_from_slice(work.as_os_str().as_bytes());
        want.push(b'\n');
        assert_eq!(
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&want),
            "release = {release}"
        );
    }
}

#[cfg(unix)]
const STD_IO_PROGRAM: &str = r#"
use std.io

fn copy() -> Result[int, io.Error] {
    input := io.stdin()
    out := io.stdout()
    mut buf := [4096]u8{}
    mut total := 0
    for {
        n := input.read(mut buf)?
        if n == 0 {
            return total
        }
        total = n
        out.write_all(buf[0..n])?
    }
}

fn nothing_asked() -> Result[void, io.Error] {
    mut none := [0]u8{}
    empty := io.stdin().read(mut none)?
    nothing := io.stdout().write(none[..])?
    eprint("empty {empty} {nothing}")
    io.stdin().close()?
    return
}

fn main() {
    switch copy() {
        case Ok(_):
            eprint("copied")
        case Err(e):
            eprint("copy: {e}")
    }
    nothing_asked() or e {
        eprint("nothing asked: {e}")
        return
    }
}
"#;

#[cfg(unix)]
#[test]
fn std_io_streams_and_pipes_under_sanitizers() {
    use std::io::{Read, Write};
    use std::os::unix::net::UnixStream;
    use std::process::Stdio;

    if !clang_available() {
        return;
    }
    let dir = temp_dir("std-io");
    let tail = "empty 0 0\n";
    let input: Vec<u8> = (0..3_000_000_u32).map(|i| (i % 251) as u8).collect();
    for release in [false, true] {
        let bin = build_sanitized(dir.path(), "io", STD_IO_PROGRAM, release);
        let spawn = |stdin: Stdio| {
            Command::new(&bin)
                .stdin(stdin)
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .expect("spawn")
        };

        for given in [&input[..], &[]] {
            let mut child = spawn(Stdio::piped());
            let mut pipe = child.stdin.take().expect("stdin");
            let sent = given.to_vec();
            let writer = std::thread::spawn(move || pipe.write_all(&sent).expect("feed"));
            let out = child.wait_with_output().expect("run");
            writer.join().expect("writer");
            assert!(out.status.success());
            assert!(out.stdout == given, "release = {release}");
            assert_eq!(
                String::from_utf8_lossy(&out.stderr),
                format!("copied\n{tail}")
            );
        }

        // Nobody reads the output any more.
        let mut child = spawn(Stdio::piped());
        drop(child.stdout.take());
        let mut pipe = child.stdin.take().expect("stdin");
        let _ = pipe.write_all(b"data");
        drop(pipe);
        let out = child.wait_with_output().expect("run");
        assert!(out.status.success());
        assert_eq!(
            String::from_utf8_lossy(&out.stderr),
            format!("copy: stream closed\n{tail}")
        );

        // A read that would block is an error, not a retry.
        let (mine, theirs) = UnixStream::pair().expect("pair");
        theirs.set_nonblocking(true).expect("non-blocking");
        let mut child = spawn(Stdio::from(std::os::fd::OwnedFd::from(theirs)));
        let mut text = String::new();
        child
            .stderr
            .take()
            .expect("stderr")
            .read_to_string(&mut text)
            .expect("read stderr");
        assert!(child.wait().expect("wait").success());
        // `EAGAIN`.
        let code = if cfg!(target_os = "macos") { 35 } else { 11 };
        assert_eq!(text, format!("copy: i/o error (os error {code})\n{tail}"));
        drop(mine);
    }
}

#[test]
fn each_emitted_function_starts_at_its_own_fn_line() {
    let dir = temp_dir("fn_start_lines");
    let src = dir.join("lines.den");
    fs::write(
        &src,
        "fn helper() -> int {\n    return 1\n}\n\n/// Doc.\npub fn walk(n: int) -> int {\n\n    return n + helper()\n}\n\nfn main() {\n    print(walk(1))\n}\n",
    )
    .expect("write lines.den");
    let c_path = dir.join("lines.c");
    let out = crate::common::denim_cmd()
        .args(["build", "--emit-c", c_path.to_str().unwrap(), "-o"])
        .arg(dir.join("lines"))
        .arg(&src)
        .output()
        .expect("denim build");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let c = fs::read_to_string(&c_path).expect("read lines.c");
    let lines: Vec<&str> = c.lines().collect();
    for (name, fn_line) in [("helper", 1), ("walk", 6), ("main", 11)] {
        let definition = lines
            .iter()
            .position(|l| l.contains(&format!("denim_fn_{name}(")) && l.ends_with('{'))
            .unwrap_or_else(|| panic!("no definition of {name}"));
        let before = lines[definition - 1];
        assert!(
            before.starts_with(&format!("#line {fn_line} ")) && before.ends_with("lines.den\""),
            "{name}: {before}"
        );
    }
}

#[test]
fn a_crash_report_names_methods_as_the_source_does() {
    let dir = temp_dir("method_frames");
    let src = dir.join("m.den");
    fs::write(
        &src,
        "struct Row[T] {\n    items: [..]T\n\n    fn at(self, i: int) -> T {\n        return self.items[i].clone()\n    }\n}\n\nstruct Grid {\n    w: int\n\n    fn cell(self, i: int) -> int {\n        row := Row[int]{items: [..]int{1, 2, 3}}\n        return row.at(i + self.w)\n    }\n}\n\nfn main() {\n    g := Grid{w: 4}\n    print(g.cell(5))\n}\n",
    )
    .expect("write m.den");
    let run = crate::common::denim_cmd()
        .arg("run")
        .arg(&src)
        .output()
        .expect("denim run");
    let stderr = String::from_utf8_lossy(&run.stderr);
    for frame in ["  in Row[int].at  ", "  in Grid.cell  ", "  in main  "] {
        assert!(stderr.contains(frame), "no `{frame}` in:\n{stderr}");
    }
    assert!(!stderr.contains("denim_fn_"), "{stderr}");
}

#[test]
fn recursion_that_runs_out_of_stack_reports_the_function_and_line() {
    if !clang_available() {
        return;
    }
    let dir = temp_dir("stack-overflow");
    let src_path = dir.join("down.den");
    let src = "\
fn down(xs: []int, n: int >= 0) -> int {
    if n == 0 {
        return xs.len
    }
    return down(xs, n - 1) % 7
}

struct Deep {
    n: int

    fn walk(self, left: int) -> int {
        if left <= 0 {
            return self.n
        }
        return self.walk(left - 1) % 7
    }
}

fn main() {
    xs := [1, 2, 3]
    d := Deep{n: 4}
    print(\"{down(xs, 20000)} {d.walk(20000)}\")
    print(\"{down(xs, 100000000)}\")
}
";
    fs::write(&src_path, src).expect("write down.den");
    let bin = dir.join("down");
    for mode in [None, Some("--release")] {
        let build = crate::common::denim_cmd()
            .arg("build")
            .args(mode)
            .args(["-o", bin.to_str().unwrap(), src_path.to_str().unwrap()])
            .output()
            .expect("denim build");
        assert!(
            build.status.success(),
            "{}",
            String::from_utf8_lossy(&build.stderr)
        );
        let run = Command::new(&bin).output().expect("run binary");
        let stderr = String::from_utf8_lossy(&run.stderr);
        assert_eq!(run.status.code(), Some(70), "{mode:?}: {stderr}");
        assert_eq!(String::from_utf8_lossy(&run.stdout), "3 4\n");
        assert!(
            stderr.contains("down.den:1: trap: stack overflow: `down` recursed too deeply"),
            "{mode:?}: {stderr}"
        );
    }
}

/// Recursive functions whose frames, or whose callees' frames, are far larger than what the
/// runtime keeps free: a call must trap before it can fault.
const LARGE_FRAMES: &[(&str, &str)] = &[
    (
        "own-array",
        "\
fn down(n: int) -> int {
    mut a := [40000]int{}
    a[n % 40000] = n
    if n == 0 {
        return a[0]
    }
    return down(n - 1) + a[n % 40000]
}

fn main() {
    print(\"{down(1000000)}\")
}
",
    ),
    (
        "callee-array",
        "\
fn work(n: int) -> int {
    mut a := [60000]int{}
    a[n % 60000] = n
    return a[n % 60000] % 7
}

fn down(n: int) -> int {
    if n == 0 {
        return 0
    }
    w := work(n)
    return (down(n - 1) + w) % 1000
}

fn main() {
    print(\"{down(100000000)}\")
}
",
    ),
    (
        "one-of-two",
        "\
struct Big {
    a: [30000]int
}

fn make(n: int) -> Big {
    mut b := Big{}
    b.a[n % 30000] = n
    return b
}

fn down(b: Big, n: int) -> int {
    if n == 0 {
        return b.a[0]
    }
    return (small(n - 1) + b.a[1]) % 1000
}

fn small(n: int) -> int {
    if n <= 0 {
        return 0
    }
    return (down(make(n), n - 1) + 1) % 1000
}

fn main() {
    print(\"{small(100000000)}\")
}
",
    ),
];

#[test]
fn large_frames_run_out_of_stack_with_a_report() {
    if !clang_available() {
        return;
    }
    // A large local of `main` and a shallow recursion still fit.
    let shallow = "\
fn down(n: int) -> int {
    if n == 0 {
        return 0
    }
    return (down(n - 1) + 1) % 1000
}

fn main() {
    mut a := [500000]int{}
    a[down(100) % 500000] = 1
    print(\"{a[100] + down(1000)}\")
}
";
    let dir = temp_dir("stack-large-frames");
    let modes: [&[&str]; 3] = [&["--release"], &["--debug"], &["--debug", "--backend=llvm"]];
    let programs = LARGE_FRAMES
        .iter()
        .map(|&(name, src)| (name, src, 70))
        .chain([("shallow", shallow, 0)]);
    for (name, src, expected) in programs {
        let src_path = dir.join(format!("{name}.den"));
        fs::write(&src_path, src).expect("write the program");
        let bin = dir.join(name);
        for mode in modes {
            let build = crate::common::denim_cmd()
                .arg("build")
                .args(mode)
                .args(["-o", bin.to_str().unwrap(), src_path.to_str().unwrap()])
                .output()
                .expect("denim build");
            assert!(
                build.status.success(),
                "{}",
                String::from_utf8_lossy(&build.stderr)
            );
            let run = Command::new(&bin).output().expect("run binary");
            let stderr = String::from_utf8_lossy(&run.stderr);
            assert_eq!(
                run.status.code(),
                Some(expected),
                "{name} {mode:?}: {stderr}"
            );
            assert_eq!(
                stderr.contains("trap: stack overflow: `"),
                expected == 70,
                "{name} {mode:?}: {stderr}"
            );
        }
    }
}
