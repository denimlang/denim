//! Command-line surface: `check`/`build`/`run` flags, help, `fmt`, `--emit-c`, run caching, spec-tag lookup.

use crate::common::{clang_available, temp_dir};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

#[test]
fn denim_check_build_and_report_commands() {
    if !clang_available() {
        eprintln!("skipping `denim build` test: clang not found");
        return;
    }

    let dir = temp_dir("driver-cli");
    let src_path = dir.join("sample.den");
    let bin_path = dir.join("sample_bin");
    let src = "\
fn get_unchecked(a: []int, idx: int) -> int {
    if a.len == 999999 { return 0 }
    return a[idx]
}

fn sum_safe(a: []int) -> int {
    mut count := 0
    for i in 0..a.len {
        _ := a[i]
        count = i
    }
    return count
}

fn main() {
    arr := [10, 20, 30]
    print(\"{get_unchecked(arr, 1)} {sum_safe(arr)}\")
}
";
    fs::write(&src_path, src).expect("write sample.den");

    // 1. `denim check` prints one quiet line with check counts.
    let check_out = crate::common::denim_cmd()
        .arg("check")
        .arg(&src_path)
        .output()
        .expect("invoke denim check");
    assert!(
        check_out.status.success(),
        "denim check failed: {}",
        String::from_utf8_lossy(&check_out.stderr)
    );
    let check_stdout = String::from_utf8_lossy(&check_out.stdout);
    assert_eq!(
        check_stdout,
        "checked sample.den: 3 checks, 2 proved, 1 runs at runtime\n"
    );

    // 2. `denim build` produces a working executable and ends with the quiet summary line.
    let build_out = crate::common::denim_cmd()
        .arg("build")
        .arg(&src_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .expect("invoke denim build");
    assert!(
        build_out.status.success(),
        "denim build failed: {}",
        String::from_utf8_lossy(&build_out.stderr)
    );
    let build_stdout = String::from_utf8_lossy(&build_out.stdout);
    assert_eq!(
        build_stdout,
        "built sample.den: 3 checks, 2 proved, 1 runs at runtime\n"
    );
    assert_eq!(build_stdout.lines().count(), 1);

    let exec_out = Command::new(&bin_path).output().expect("run built binary");
    assert!(exec_out.status.success());
    assert_eq!(String::from_utf8_lossy(&exec_out.stdout), "20 2\n");

    // 3. `denim report` lists unproved checks in the diagnostic frame layout.
    let report_out = crate::common::denim_cmd()
        .arg("report")
        .arg(&src_path)
        .output()
        .expect("invoke denim report");
    assert!(
        report_out.status.success(),
        "denim report failed: {}",
        String::from_utf8_lossy(&report_out.stderr)
    );
    let report_stdout = String::from_utf8_lossy(&report_out.stdout);
    assert!(
        report_stdout.contains(
            "sample.den:3:12  in get_unchecked: index could be negative, or past the end"
        ) && report_stdout.contains("      missing  idx >= 0, and idx < a.len")
            && report_stdout.contains("sample.den: 3 checks, 2 proved, 1 runs at runtime"),
        "unexpected denim report output:\n{report_stdout}"
    );
    // The loop-guarded `a[i]` on line 8 must be proved, so it must NOT appear in unproved report.
    assert!(
        !report_stdout.contains("sample.den:8"),
        "proved check on line 8 should not appear in report:\n{report_stdout}"
    );
}

#[test]
fn m5a_help_lists_only_built_commands_and_unknown_rejects_unbuilt() {
    let out = crate::common::denim_cmd()
        .arg("--help")
        .output()
        .expect("denim --help");
    assert!(out.status.success(), "expected --help to succeed");
    let help = String::from_utf8_lossy(&out.stdout);
    for cmd in [
        "new", "build", "run", "test", "check", "report", "fmt", "fix",
    ] {
        assert!(
            help.contains(&format!("  {cmd} ")),
            "expected built command `{cmd}` in --help:\n{help}"
        );
    }
    assert!(
        help.contains("Write and run") && help.contains("Check and prove"),
        "expected task-grouped overview in --help:\n{help}"
    );
    assert!(
        help.contains("denim update") && help.contains("denim version"),
        "expected update/version in --help:\n{help}"
    );
    for unbuilt in ["  add ", "--sim", "--emit-c"] {
        assert!(
            !help.contains(unbuilt),
            "unexpected item `{unbuilt}` on overview --help:\n{help}"
        );
    }

    for removed in ["add", "remove"] {
        let bad = crate::common::denim_cmd()
            .arg(removed)
            .output()
            .expect("run removed command");
        assert_eq!(bad.status.code(), Some(2));
        let stderr = String::from_utf8_lossy(&bad.stderr);
        assert!(
            stderr.contains(&format!("unknown command `{removed}`")),
            "expected unknown command for `{removed}`, got:\n{stderr}"
        );
    }
}

#[test]
fn m5a_build_emit_c_writes_c_file_and_builds_runnable_binary() {
    let dir = temp_dir("emit-c");
    let src = dir.join("hello.den");
    let c_out = dir.join("hello.c");
    let bin_out = dir.join("hello");
    fs::write(
        &src,
        "fn add(a: int, b: int) -> int {\n    return a + b\n}\nfn main() {\n    print(\"{add(20, 22)}\")\n}\n",
    )
    .expect("write hello.den");

    let build = crate::common::denim_cmd()
        .args([
            "build",
            src.to_str().unwrap(),
            "--emit-c",
            c_out.to_str().unwrap(),
            "-o",
            bin_out.to_str().unwrap(),
        ])
        .output()
        .expect("denim build --emit-c");
    assert!(
        build.status.success(),
        "build failed:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );
    assert!(
        c_out.exists(),
        "expected emitted C file at {}",
        c_out.display()
    );
    let c_text = fs::read_to_string(&c_out).expect("read emitted C");
    assert!(
        c_text.contains("denim_fn_add") && c_text.contains("int main("),
        "unexpected emitted C contents:\n{c_text}"
    );

    let run = Command::new(&bin_out).output().expect("run built binary");
    assert!(run.status.success(), "built binary failed");
    assert_eq!(String::from_utf8_lossy(&run.stdout), "42\n");

    let missing_arg = crate::common::denim_cmd()
        .args(["build", src.to_str().unwrap(), "--emit-c"])
        .output()
        .expect("denim build --emit-c missing arg");
    assert_eq!(missing_arg.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&missing_arg.stderr)
            .contains("missing output path after `--emit-c`")
    );
}

#[test]
fn b1_denim_build_carries_debug_info_and_has_one_build_mode() {
    let dir = temp_dir("b1-debug-info");
    let src = dir.join("app.den");
    let bin = dir.join("app");
    fs::write(
        &src,
        r#"
fn compute(n: int) -> int {
    mut acc := 0
    for i in 0..n {
        acc += i
    }
    return acc
}

fn main() {
    print("{compute(10)}")
}

test "compute sum" {
    assert(compute(10) == 45)
}
"#,
    )
    .expect("write app.den");

    let build = crate::common::denim_cmd()
        .args(["build", src.to_str().unwrap(), "-o", bin.to_str().unwrap()])
        .output()
        .expect("denim build");
    assert!(
        build.status.success(),
        "denim build failed:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );

    let run = Command::new(&bin).output().expect("run built binary");
    assert!(run.status.success(), "built binary failed");
    assert_eq!(String::from_utf8_lossy(&run.stdout), "45\n");

    if cfg!(target_os = "macos") {
        let mut dsym_os = bin.as_os_str().to_os_string();
        dsym_os.push(".dSYM");
        let dsym = PathBuf::from(dsym_os);
        assert!(dsym.is_dir(), "expected .dSYM at {}", dsym.display());
        let dump = Command::new("dwarfdump")
            .arg(&dsym)
            .output()
            .expect("dwarfdump");
        assert!(dump.status.success(), "dwarfdump failed");
        let text = String::from_utf8_lossy(&dump.stdout);
        assert!(
            text.contains("DW_TAG_compile_unit")
                && text.contains("denim_fn_main")
                && text.contains("DW_AT_APPLE_optimized\t(true)"),
            "unexpected dwarfdump output:\n{text}"
        );
    } else {
        let bytes = fs::read(&bin).expect("read built binary");
        assert!(
            bytes
                .windows(b".debug_info".len())
                .any(|w| w == b".debug_info"),
            "expected .debug_info section in built binary"
        );
    }

    let debug_bin = dir.join("app-debug");
    let build_debug = crate::common::denim_cmd()
        .args([
            "build",
            "--debug",
            src.to_str().unwrap(),
            "-o",
            debug_bin.to_str().unwrap(),
        ])
        .output()
        .expect("denim build --debug");
    assert!(
        build_debug.status.success(),
        "denim build --debug failed:\n{}",
        String::from_utf8_lossy(&build_debug.stderr)
    );
    let run_debug = Command::new(&debug_bin).output().expect("run debug binary");
    assert!(run_debug.status.success(), "debug binary failed");
    assert_eq!(String::from_utf8_lossy(&run_debug.stdout), "45\n");
    if cfg!(target_os = "macos") {
        let otool = Command::new("otool")
            .args(["-L", debug_bin.to_str().unwrap()])
            .output()
            .expect("otool -L");
        assert!(otool.status.success(), "otool failed");
        let linked = String::from_utf8_lossy(&otool.stdout);
        assert!(
            !linked.contains("ubsan") && !linked.contains("asan"),
            "debug binary must not link a sanitizer runtime:\n{linked}"
        );
    }

    let test_out = crate::common::denim_cmd()
        .args(["test", src.to_str().unwrap()])
        .output()
        .expect("denim test");
    assert!(test_out.status.success(), "denim test failed");

    let test_rel = crate::common::denim_cmd()
        .args(["test", "--release", src.to_str().unwrap()])
        .output()
        .expect("denim test --release");
    assert!(test_rel.status.success(), "denim test --release failed");

    // Passing both --debug and --release fails with exit 2.
    for sub in ["build", "run", "test"] {
        let both = crate::common::denim_cmd()
            .args([sub, "--debug", "--release", src.to_str().unwrap()])
            .output()
            .expect("both mode flags");
        assert_eq!(
            both.status.code(),
            Some(2),
            "expected exit 2 for `{sub} --debug --release`"
        );
    }

    // Non-build/run/test commands reject --debug and --release with exit 2.
    for sub in ["check", "report", "fmt", "fix", "new", "update"] {
        for flag in ["--debug", "--release"] {
            let rejected = crate::common::denim_cmd()
                .args([sub, flag, src.to_str().unwrap()])
                .output()
                .expect("mode flag on non-build command");
            assert_eq!(
                rejected.status.code(),
                Some(2),
                "expected exit 2 for `{sub} {flag}`"
            );
        }
    }
}

#[test]
fn f3_denim_run_accepts_program_args_after_double_dash_and_rejects_without() {
    let dir = temp_dir("f3");

    let echo_src = dir.join("echo_args.den");
    fs::write(
        &echo_src,
        "\
use std.os

fn main() {
    args := os.args()
    print(\"{args.len}\")
    for i in 1..args.len {
        print(args[i])
    }
}
",
    )
    .expect("write echo_args.den");

    // Without `--`, extra arguments are rejected with exit code 2.
    let bad = crate::common::denim_cmd()
        .args(["run", echo_src.to_str().unwrap(), "a", "b"])
        .output()
        .expect("denim run without --");
    assert_eq!(bad.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&bad.stderr).contains("unexpected argument `a`"),
        "unexpected stderr:\n{}",
        String::from_utf8_lossy(&bad.stderr)
    );

    // With `--`, arguments are forwarded to the compiled program.
    let ok = crate::common::denim_cmd()
        .args(["run", echo_src.to_str().unwrap(), "--", "a", "b"])
        .output()
        .expect("denim run with --");
    assert!(
        ok.status.success(),
        "denim run -- failed:\n{}",
        String::from_utf8_lossy(&ok.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&ok.stdout), "3\na\nb\n");

    // Works directly on the M5b exit test too: `denim run m5b_contracts.den -- a b` traps on Range.
    let exit_pk = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("tests/run/m5b_contracts.den");
    let trap = crate::common::denim_cmd()
        .args(["run", exit_pk.to_str().unwrap(), "--", "a", "b"])
        .output()
        .expect("denim run m5b_contracts.den -- a b");
    assert!(!trap.status.success());
    let trap_err = String::from_utf8_lossy(&trap.stderr);
    assert!(
        trap_err.contains("rule failed: hi >= lo (lo = 3, hi = 1)"),
        "unexpected trap:\n{trap_err}"
    );
}

#[test]
fn g3_run_extra_args_hint_and_subcommand_help_flags() {
    let dir = temp_dir("g3-cli");

    let app_src = dir.join("echo.den");
    fs::write(
        &app_src,
        "\
use std.os

fn main() {
    args := os.args()
    for i in 1..args.len {
        print(args[i])
    }
}
",
    )
    .expect("write echo.den");

    // 1. `denim run file.den a b` suggests putting program args after `--`.
    let bad = crate::common::denim_cmd()
        .args(["run", app_src.to_str().unwrap(), "a", "b"])
        .output()
        .expect("denim run extra args");
    assert_eq!(bad.status.code(), Some(2));
    let bad_err = String::from_utf8_lossy(&bad.stderr);
    assert!(
        bad_err.contains("denim run: unexpected argument `a`")
            && bad_err.contains("hint: put program arguments after `--`"),
        "expected `--` hint on extra args, got:\n{bad_err}"
    );

    // 2. `denim run file.den -- --help` still forwards `--help` to the program.
    let fwd = crate::common::denim_cmd()
        .args(["run", app_src.to_str().unwrap(), "--", "--help"])
        .output()
        .expect("denim run forwarding --help");
    assert!(
        fwd.status.success(),
        "denim run -- --help failed:\n{}",
        String::from_utf8_lossy(&fwd.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&fwd.stdout), "--help\n");

    // 3. Every subcommand supports `--help`, `-h`, and `denim help <cmd>` with identical output.
    for cmd in [
        "new", "build", "run", "test", "check", "report", "fmt", "fix", "update", "version",
    ] {
        let via_help = crate::common::denim_cmd()
            .args(["help", cmd])
            .output()
            .expect("denim help <cmd>");
        assert!(via_help.status.success());
        let help_stdout = String::from_utf8_lossy(&via_help.stdout).into_owned();
        assert!(
            help_stdout.contains(&format!("denim {cmd}")),
            "expected usage for `denim help {cmd}`, got:\n{help_stdout}"
        );
        for flag in ["--help", "-h"] {
            if cmd == "version" {
                continue;
            }
            let out = crate::common::denim_cmd()
                .args([cmd, flag])
                .output()
                .expect("denim subcommand help");
            let stdout = String::from_utf8_lossy(&out.stdout);
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(
                out.status.success(),
                "`denim {cmd} {flag}` failed (code {:?}):\nstdout: {stdout}\nstderr: {stderr}",
                out.status.code()
            );
            assert_eq!(
                stdout, help_stdout,
                "`denim {cmd} {flag}` must match `denim help {cmd}`"
            );
            assert!(
                !stderr.contains("unknown flag"),
                "`denim {cmd} {flag}` unexpectedly complained about unknown flag:\n{stderr}"
            );
        }
    }
}

#[test]
fn denim_fmt_exp15_commas_preserves_layout_and_is_idempotent() {
    let dir = temp_dir("driver-fmt");

    let path = dir.join("fmt_demo.den");
    let before = "\
// Keep header comment

struct Point {
    x: int, // inline comment
    y: int,
}

enum Kind {
    Empty,
    Pair(
        a: int,
        b: int,
    ),
}

fn sum(
    a: int,
    b: int,
) -> int {
    return a + b
}

fn main() {
    p := Point{
        x: 1,
        y: 2 // keep comment
    }
    xs := [
        p.x,
        p.y
    ]
    res := sum(
        xs[0],
        xs[1]
    )
    k := Kind.Pair(1, 2)
    _ := k
    print(\"{res}\")
}
";
    let expected = "\
// Keep header comment

struct Point {
    x: int // inline comment
    y: int
}

enum Kind {
    Empty
    Pair(
        a: int
        b: int
    )
}

fn sum(
    a: int
    b: int
) -> int {
    return a + b
}

fn main() {
    p := Point{
        x: 1,
        y: 2, // keep comment
    }
    xs := [
        p.x,
        p.y,
    ]
    res := sum(
        xs[0],
        xs[1],
    )
    k := Kind.Pair(1, 2)
    _ := k
    print(\"{res}\")
}
";
    fs::write(&path, before).expect("write fmt_demo.den");

    let first = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["fmt", "fmt_demo.den"])
        .output()
        .expect("invoke denim fmt");
    assert!(
        first.status.success(),
        "denim fmt failed: {}",
        String::from_utf8_lossy(&first.stderr)
    );
    let after_first = fs::read_to_string(&path).expect("read formatted file");
    assert_eq!(after_first, expected);

    // Idempotency: running `denim fmt` a second time makes zero changes.
    let second = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["fmt", "fmt_demo.den"])
        .output()
        .expect("invoke denim fmt twice");
    assert!(second.status.success());
    let after_second = fs::read_to_string(&path).expect("read second formatted file");
    assert_eq!(after_second, after_first);
}

#[test]
fn denim_run_caches_one_binary_per_file_and_rebuilds_only_on_change() {
    if !clang_available() {
        eprintln!("skipping `denim run` cache test: clang not found");
        return;
    }

    let dir = temp_dir("driver-run-cache");
    let cache_dir = dir.join("cache");
    let empty_bin_dir = dir.join("no_clang_path");
    fs::create_dir_all(&cache_dir).expect("create cache dir");
    fs::create_dir_all(&empty_bin_dir).expect("create empty PATH dir");

    let src_path = dir.join("app.den");
    let write_ver = |tag: &str| {
        let src = format!("fn main() {{\n    print(\"{tag}\")\n}}\n");
        fs::write(&src_path, src).expect("write app.den");
    };
    let count_cached_in = |sub: &str| -> (usize, usize) {
        let dir = cache_dir.join(sub);
        if !dir.is_dir() {
            return (0, 0);
        }
        let mut bins = 0usize;
        let mut stamps = 0usize;
        for entry in fs::read_dir(&dir).expect("read mode cache dir") {
            let path = entry.expect("dir entry").path();
            if path.extension().and_then(|s| s.to_str()) == Some("hash") {
                stamps += 1;
            } else if matches!(
                path.extension().and_then(|s| s.to_str()),
                Some("dSYM" | "c" | "o")
            ) {
                // Companion debug bundle and kept C/object build artifacts live beside the binary.
            } else {
                bins += 1;
            }
        }
        (bins, stamps)
    };
    let count_cached_binaries = || count_cached_in("debug");

    // Run 1: builds binary and caches it.
    write_ver("v0");
    let run1 = crate::common::denim_cmd()
        .env("DENIM_CACHE_DIR", &cache_dir)
        .args(["run"])
        .arg(&src_path)
        .output()
        .expect("run 1");
    assert!(
        run1.status.success(),
        "run 1 failed: {}",
        String::from_utf8_lossy(&run1.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run1.stdout), "v0\n");
    assert_eq!(count_cached_binaries(), (1, 1));

    // Run 2 (unchanged): block `clang` via empty PATH to prove the cached binary runs directly.
    let run2 = crate::common::denim_cmd()
        .env("DENIM_CACHE_DIR", &cache_dir)
        .env("PATH", &empty_bin_dir)
        .args(["run"])
        .arg(&src_path)
        .output()
        .expect("run 2");
    assert!(
        run2.status.success(),
        "run 2 should reuse cached binary without invoking clang:\n{}",
        String::from_utf8_lossy(&run2.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run2.stdout), "v0\n");
    assert_eq!(count_cached_binaries(), (1, 1));

    // Edit the file three times: each edit rebuilds and replaces the old binary in place.
    for tag in ["v1", "v2", "v3"] {
        write_ver(tag);
        let out = crate::common::denim_cmd()
            .env("DENIM_CACHE_DIR", &cache_dir)
            .args(["run"])
            .arg(&src_path)
            .output()
            .expect("rebuild after edit");
        assert!(
            out.status.success(),
            "run for `{tag}` failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&out.stdout), format!("{tag}\n"));
        assert_eq!(
            count_cached_binaries(),
            (1, 1),
            "cache must keep at most one binary per source file after edit `{tag}`"
        );
    }

    // Release mode caches independently under `release/` without disturbing `debug/`.
    let rel = crate::common::denim_cmd()
        .env("DENIM_CACHE_DIR", &cache_dir)
        .args(["run", "--release"])
        .arg(&src_path)
        .output()
        .expect("run --release");
    assert!(
        rel.status.success(),
        "run --release failed: {}",
        String::from_utf8_lossy(&rel.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&rel.stdout), "v3\n");
    assert_eq!(count_cached_in("debug"), (1, 1));
    assert_eq!(count_cached_in("release"), (1, 1));
}

#[test]
fn cli_short_flag_renders_diff_form_for_check_build_and_run() {
    let dir = temp_dir("driver-short-flag");

    let src_path = dir.join("bad.den");
    let src = "\
fn inc(mut x: int) {
    x += 1
}
fn main() {
    mut n := 0
    inc(n)
}
";
    fs::write(&src_path, src).expect("write bad.den");

    for subcmd in ["check", "build", "run"] {
        let out = crate::common::denim_cmd()
            .current_dir(&dir)
            .args([subcmd, "--short", "bad.den"])
            .output()
            .expect("invoke denim with --short");
        assert!(
            !out.status.success(),
            "`denim {subcmd} --short` should fail on bad.den"
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(
            stderr,
            "\
bad.den:6:9: `inc` changes its argument `x`, so mark it `mut` here (parameter declared `mut` on line 1)
  - inc(n)
  + inc(mut n)
",
            "unexpected `denim {subcmd} --short` output"
        );
    }

    // Verify `Env` is removed (rejected cleanly as unknown type / `main` takes no params).
    let env_only_path = dir.join("env_only.den");
    fs::write(&env_only_path, "fn main(env: Env) {\n    _ := env\n}\n")
        .expect("write env_only.den");
    let env_out = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "env_only.den"])
        .output()
        .expect("invoke denim check env_only.den");
    assert!(!env_out.status.success());
    let env_stderr = String::from_utf8_lossy(&env_out.stderr);
    assert!(
        env_stderr.contains("unknown type `Env`")
            && env_stderr.contains("`main` takes no parameters"),
        "expected Env removal errors:\n{env_stderr}"
    );
}

fn run_denim_with_stdin(dir: &Path, args: &[&str], stdin_text: &str) -> std::process::Output {
    use std::io::Write as _;
    use std::process::Stdio;

    let mut child = crate::common::denim_cmd()
        .current_dir(dir)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn denim");
    child
        .stdin
        .take()
        .expect("stdin pipe")
        .write_all(stdin_text.as_bytes())
        .expect("write stdin");
    child.wait_with_output().expect("wait denim")
}

#[test]
fn s1_check_json_error_with_fix_and_utf8_byte_cols_snapshot() {
    let dir = temp_dir("s1_json_err_fix");
    let src_path = dir.join("err_fix.den");
    // Line 2 has a 2-byte UTF-8 char (`é`) before an expression on line 4 to verify UTF-8 byte columns.
    fs::write(
        &src_path,
        "\
fn main() {
    msg := \"héllo\"
    print(msg)
    x := 1
    x = 2
}
",
    )
    .expect("write err_fix.den");

    let out = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "--json", "err_fix.den"])
        .output()
        .expect("denim check --json");
    assert_eq!(out.status.code(), Some(1), "expected error exit code 1");
    assert!(
        out.stderr.is_empty(),
        "expected empty stderr in --json mode, got:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let json = String::from_utf8_lossy(&out.stdout);
    insta::assert_snapshot!(json, @r#"
    {
      "version": 1,
      "file": "err_fix.den",
      "diagnostics": [
        {
          "severity": "error",
          "file": "err_fix.den",
          "line": 5,
          "col": 5,
          "end_line": 5,
          "end_col": 6,
          "message": "`x` is fixed and cannot be changed",
          "context": null,
          "labels": [
            {"file": "err_fix.den", "line": 4, "col": 5, "end_line": 4, "end_col": 6, "text": "declared without `mut` here"}
          ],
          "fixes": [
            {"file": "err_fix.den", "line": 4, "text": "    mut x := 1"}
          ],
          "known": [],
          "missing": null,
          "hint": null
        }
      ],
      "checks": [],
      "bindings": [
        {"line": 2, "col": 5, "type": "string"},
        {"line": 4, "col": 5, "type": "int"}
      ],
      "outline": [
        {"file": "err_fix.den", "name": "main", "kind": "fn", "line": 1, "col": 1, "end_line": 6, "signature": "fn main()"}
      ]
    }
    "#);

    // Also verify 1-based UTF-8 byte columns on a line with a multi-byte character before the span.
    let utf8_out = run_denim_with_stdin(
        &dir,
        &["check", "--json", "--stdin", "utf8.den"],
        "fn main() {\n    _ := \"é\" + 1\n}\n",
    );
    assert_eq!(utf8_out.status.code(), Some(1));
    let utf8_json = String::from_utf8_lossy(&utf8_out.stdout);
    // `    _ := "é" + 1`: `"` is col 10 (1-based), `é` is 2 UTF-8 bytes, closing `"` ends at col 14 (char col would be 13).
    assert!(
        utf8_json.contains(
            "\"line\": 2,\n      \"col\": 10,\n      \"end_line\": 2,\n      \"end_col\": 14,"
        ),
        "expected 1-based UTF-8 byte columns (10..14), got:\n{utf8_json}"
    );
}

const S1_RICH_SRC: &str = "\
const LIMIT = 10
type Small = int in 0..=10
enum Mode { Fast, Slow }
struct Counter {
    pub n: int

    pub fn inc(mut self) { self.n += 1 }
}
pub fn check_later(x: int) -> int {
    y := x
    assert(x >= 0)
    return y
}
fn get_unchecked(a: []int, idx: int) -> int {
    return a[idx]
}
fn main() {
    xs := [1, 2, 3]
    _ := get_unchecked(xs, 1)
    for i in 0..xs.len {
        _ := xs[i]
    }
    _ := check_later(1)
}
test \"smoke\" {
    assert(LIMIT == 10)
}
";

const S1_RICH_EXPECTED_JSON: &str = r#"{
  "version": 1,
  "file": "rich.den",
  "diagnostics": [
    {
      "severity": "hint",
      "file": "rich.den",
      "line": 2,
      "col": 6,
      "end_line": 2,
      "end_col": 11,
      "message": "unused type `Small`",
      "context": null,
      "labels": [],
      "fixes": [],
      "known": [],
      "missing": null,
      "hint": null
    },
    {
      "severity": "hint",
      "file": "rich.den",
      "line": 3,
      "col": 6,
      "end_line": 3,
      "end_col": 10,
      "message": "unused enum `Mode`",
      "context": null,
      "labels": [],
      "fixes": [],
      "known": [],
      "missing": null,
      "hint": null
    },
    {
      "severity": "hint",
      "file": "rich.den",
      "line": 4,
      "col": 8,
      "end_line": 4,
      "end_col": 15,
      "message": "unused struct `Counter`",
      "context": null,
      "labels": [],
      "fixes": [],
      "known": [],
      "missing": null,
      "hint": null
    },
    {
      "severity": "hint",
      "file": "rich.den",
      "line": 11,
      "col": 5,
      "end_line": 11,
      "end_col": 19,
      "message": "this `assert` is below the top of the `pub fn`, so callers will not check it",
      "context": null,
      "labels": [],
      "fixes": [],
      "known": [],
      "missing": null,
      "hint": "move it to the top of the function to make it a caller requirement"
    }
  ],
  "checks": [
    {
      "file": "rich.den",
      "line": 11,
      "col": 5,
      "end_line": 11,
      "end_col": 19,
      "kind": "assert",
      "proved": false,
      "known": ["x == y (line 10)"],
      "missing": null,
      "reason": "assert could fail",
      "guard": null,
      "held_until": null,
      "raw_reachable": null,
      "cond": null
    },
    {
      "file": "rich.den",
      "line": 15,
      "col": 12,
      "end_line": 15,
      "end_col": 18,
      "kind": "bounds",
      "proved": true,
      "known": [],
      "missing": null,
      "reason": null,
      "guard": null,
      "held_until": null,
      "raw_reachable": null,
      "cond": null
    },
    {
      "file": "rich.den",
      "line": 19,
      "col": 10,
      "end_line": 19,
      "end_col": 30,
      "kind": "assert",
      "proved": true,
      "known": [],
      "missing": null,
      "reason": null,
      "guard": null,
      "held_until": null,
      "raw_reachable": null,
      "cond": null
    },
    {
      "file": "rich.den",
      "line": 19,
      "col": 10,
      "end_line": 19,
      "end_col": 30,
      "kind": "assert",
      "proved": true,
      "known": [],
      "missing": null,
      "reason": null,
      "guard": null,
      "held_until": null,
      "raw_reachable": null,
      "cond": null
    },
    {
      "file": "rich.den",
      "line": 20,
      "col": 5,
      "end_line": 22,
      "end_col": 6,
      "kind": "overflow",
      "proved": true,
      "known": [],
      "missing": null,
      "reason": null,
      "guard": null,
      "held_until": null,
      "raw_reachable": null,
      "cond": null
    },
    {
      "file": "rich.den",
      "line": 21,
      "col": 14,
      "end_line": 21,
      "end_col": 19,
      "kind": "bounds",
      "proved": true,
      "known": [],
      "missing": null,
      "reason": null,
      "guard": null,
      "held_until": null,
      "raw_reachable": null,
      "cond": null
    }
  ],
  "bindings": [
    {"line": 9, "col": 20, "type": "int"},
    {"line": 10, "col": 5, "type": "int"},
    {"line": 14, "col": 18, "type": "[]int"},
    {"line": 14, "col": 28, "type": "int"},
    {"line": 18, "col": 5, "type": "[3]int"},
    {"line": 19, "col": 5, "type": "int"},
    {"line": 20, "col": 9, "type": "int"},
    {"line": 21, "col": 9, "type": "int"},
    {"line": 23, "col": 5, "type": "int"}
  ],
  "outline": [
    {"file": "rich.den", "name": "LIMIT", "kind": "const", "line": 1, "col": 1, "end_line": 1, "signature": "const LIMIT = 10"},
    {"file": "rich.den", "name": "Small", "kind": "type", "line": 2, "col": 1, "end_line": 2, "signature": "type Small = int in 0..=10"},
    {"file": "rich.den", "name": "Mode", "kind": "enum", "line": 3, "col": 1, "end_line": 3, "signature": "enum Mode"},
    {"file": "rich.den", "name": "Counter", "kind": "struct", "line": 4, "col": 1, "end_line": 8, "signature": "struct Counter"},
    {"file": "rich.den", "name": "Counter.inc", "kind": "method", "line": 7, "col": 5, "end_line": 7, "signature": "pub fn inc(mut self)"},
    {"file": "rich.den", "name": "check_later", "kind": "fn", "line": 9, "col": 1, "end_line": 13, "signature": "pub fn check_later(x: int) -> int"},
    {"file": "rich.den", "name": "get_unchecked", "kind": "fn", "line": 14, "col": 1, "end_line": 16, "signature": "fn get_unchecked(a: []int, idx: int) -> int"},
    {"file": "rich.den", "name": "main", "kind": "fn", "line": 17, "col": 1, "end_line": 24, "signature": "fn main()"},
    {"file": "rich.den", "name": "smoke", "kind": "test", "line": 25, "col": 1, "end_line": 27, "signature": "test \"smoke\""}
  ]
}"#;

#[test]
fn s1_check_json_hint_unproved_check_and_outline_snapshot() {
    let dir = temp_dir("s1_json_rich");
    let src_path = dir.join("rich.den");
    fs::write(&src_path, S1_RICH_SRC).expect("write rich.den");

    let out = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "--json", "rich.den"])
        .output()
        .expect("denim check --json rich.den");
    assert!(
        out.status.success(),
        "expected exit 0 with hint only, got {:?}:\n{}",
        out.status.code(),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        out.stderr.is_empty(),
        "expected empty stderr in --json mode, got:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let json = String::from_utf8_lossy(&out.stdout);
    assert_eq!(json.trim_end(), S1_RICH_EXPECTED_JSON);
}

#[test]
fn s1_check_stdin_unsaved_standalone_and_package_and_fmt_stdin() {
    let dir = temp_dir("s1_stdin_and_fmt");

    // 1. Standalone `--stdin` reads unsaved text instead of the stale broken file on disk.
    let stale = dir.join("draft.den");
    fs::write(&stale, "fn main( {\n").expect("write broken draft.den");
    let unsaved = "fn add(a: int, b: int) -> int {\n    return a + b\n}\n\nfn main() {\n    print(\"{add(1, 2)}\")\n}\n";
    let out = run_denim_with_stdin(&dir, &["check", "--json", "--stdin", "draft.den"], unsaved);
    assert!(
        out.status.success(),
        "expected --stdin check to succeed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let json = String::from_utf8_lossy(&out.stdout);
    insta::assert_snapshot!(json, @r#"
    {
      "version": 1,
      "file": "draft.den",
      "diagnostics": [],
      "checks": [
        {
          "file": "draft.den",
          "line": 2,
          "col": 12,
          "end_line": 2,
          "end_col": 17,
          "kind": "overflow",
          "proved": false,
          "known": [],
          "missing": "a + b fits in int",
          "reason": "could overflow int",
          "guard": null,
          "held_until": null,
          "raw_reachable": null,
          "cond": null
        }
      ],
      "bindings": [
        {"line": 1, "col": 8, "type": "int"},
        {"line": 1, "col": 16, "type": "int"}
      ],
      "outline": [
        {"file": "draft.den", "name": "add", "kind": "fn", "line": 1, "col": 1, "end_line": 3, "signature": "fn add(a: int, b: int) -> int"},
        {"file": "draft.den", "name": "main", "kind": "fn", "line": 5, "col": 1, "end_line": 7, "signature": "fn main()"}
      ]
    }
    "#);

    // 2. `--stdin` inside a package `src/` still resolves sibling package files and does not write package.lock.
    let pkg_dir = dir.join("mypkg");
    fs::create_dir_all(pkg_dir.join("src")).expect("mkdir mypkg/src");
    fs::write(
        pkg_dir.join("package.toml"),
        "[package]\nname = \"mypkg\"\nversion = \"0.1.0\"\n",
    )
    .expect("write package.toml");
    fs::write(
        pkg_dir.join("src/helper.den"),
        "fn secret() -> int {\n    return 42\n}\n",
    )
    .expect("write src/helper.den");
    fs::write(pkg_dir.join("src/main.den"), "fn main() { bad_symbol }\n")
        .expect("write broken src/main.den");

    let pkg_stdin = "fn main() {\n    print(\"{secret()}\")\n}\n";
    let pkg_out = run_denim_with_stdin(
        &dir,
        &["check", "--json", "--stdin", "mypkg/src/main.den"],
        pkg_stdin,
    );
    assert!(
        pkg_out.status.success(),
        "expected package --stdin check to resolve src/helper.den:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&pkg_out.stdout),
        String::from_utf8_lossy(&pkg_out.stderr)
    );
    let pkg_json = String::from_utf8_lossy(&pkg_out.stdout);
    assert!(
        pkg_json.contains("\"file\": \"mypkg/src/main.den\""),
        "{pkg_json}"
    );
    assert!(pkg_json.contains("\"diagnostics\": []"), "{pkg_json}");
    assert!(
        !pkg_dir.join("package.lock").exists(),
        "--stdin should not write package.lock"
    );

    // 3. `denim fmt --stdin` prints formatted source to stdout and rejects syntax errors.
    let messy = "\tfn  main(){\n        x:=1+2\n        print(  \"{x}\"  )\n}\n";
    let expected_fmt = "fn main() {\n    x := 1 + 2\n    print(\"{x}\")\n}\n";
    let fmt_ok = run_denim_with_stdin(&dir, &["fmt", "--stdin"], messy);
    assert!(
        fmt_ok.status.success(),
        "denim fmt --stdin failed:\n{}",
        String::from_utf8_lossy(&fmt_ok.stderr)
    );
    let formatted = String::from_utf8_lossy(&fmt_ok.stdout);
    assert_eq!(formatted, expected_fmt);

    // 4. `denim check --stdin` works with no dummy path argument.
    let chk_stdin_only = run_denim_with_stdin(&dir, &["check", "--stdin"], expected_fmt);
    assert!(
        chk_stdin_only.status.success(),
        "denim check --stdin (no path) failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&chk_stdin_only.stdout),
        String::from_utf8_lossy(&chk_stdin_only.stderr)
    );

    let fmt_err = run_denim_with_stdin(&dir, &["fmt", "--stdin"], "fn main( {\n");
    assert_eq!(fmt_err.status.code(), Some(1));
    assert!(fmt_err.stdout.is_empty());
    assert!(String::from_utf8_lossy(&fmt_err.stderr).contains("<stdin>:1:"));
}

#[test]
fn s4_check_json_dep_proc_refused_shows_dep_file_and_manifest_fix_snapshot() {
    let dir = temp_dir("s4_dep_proc_json");
    let app_dir = dir.join("app");
    let runner_dir = dir.join("runner");
    fs::create_dir_all(app_dir.join("src")).expect("mkdir app/src");
    fs::create_dir_all(runner_dir.join("src")).expect("mkdir runner/src");

    fs::write(
        runner_dir.join("package.toml"),
        "[package]\nname = \"runner\"\nversion = \"0.1.0\"\n",
    )
    .expect("write runner package.toml");
    fs::write(
        runner_dir.join("src/runner.den"),
        "\
use std.proc

pub fn ping() -> Result[proc.Output, proc.Error] {
    return proc.run(proc.Cmd{
        bin: \"/bin/echo\",
        args: [..]string{\"ok\"},
        dir: None,
        input: \"\",
    })
}
",
    )
    .expect("write runner/src/runner.den");
    fs::write(
        app_dir.join("package.toml"),
        "\
[package]
name = \"app\"
version = \"0.1.0\"

[deps]
runner = { path = \"../runner\" }
",
    )
    .expect("write package.toml");
    fs::write(
        app_dir.join("src/main.den"),
        "\
use runner

fn main() {
    _ := runner.ping()
}
",
    )
    .expect("write app/src/main.den");

    let out = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "--json", "app/src/main.den"])
        .output()
        .expect("denim check --json app/src/main.den");
    assert_eq!(out.status.code(), Some(1));
    assert!(out.stderr.is_empty());
    let json = String::from_utf8_lossy(&out.stdout);
    insta::assert_snapshot!(json, @r#"
    {
      "version": 1,
      "file": "app/src/main.den",
      "diagnostics": [
        {
          "severity": "error",
          "file": "runner/src/runner.den",
          "line": 4,
          "col": 12,
          "end_line": 9,
          "end_col": 7,
          "message": "package `runner` uses `proc` (starts processes), which is not allowed by `app/package.toml`",
          "context": null,
          "labels": [],
          "fixes": [
            {"file": "app/package.toml", "line": 6, "text": "runner = { path = \"../runner\", allow = [\"proc\"] }"}
          ],
          "known": [],
          "missing": null,
          "hint": "dependencies must list `proc` in `allow` to use it"
        }
      ],
      "checks": [],
      "bindings": [
        {"line": 4, "col": 5, "type": "Result[proc.Output, proc.Error]"}
      ],
      "outline": [
        {"file": "app/src/main.den", "name": "main", "kind": "fn", "line": 3, "col": 1, "end_line": 5, "signature": "fn main()"}
      ]
    }
    "#);
}

#[test]
fn s4_check_json_sibling_broken_via_stdin_and_folder_target_snapshots() {
    let dir = temp_dir("s4_sibling_and_folder");
    let pkg_dir = dir.join("app");
    fs::create_dir_all(pkg_dir.join("src")).expect("mkdir app/src");
    fs::write(
        pkg_dir.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n",
    )
    .expect("write package.toml");
    fs::write(
        pkg_dir.join("src/helper.den"),
        "fn helper() -> int {\n    return 1\n}\n",
    )
    .expect("write src/helper.den");
    fs::write(
        pkg_dir.join("src/main.den"),
        "fn main() {\n    print(\"{helper()}\")\n}\n",
    )
    .expect("write src/main.den");

    // 1. Folder target: top-level `file` is the folder path; outline covers every file.
    let folder_out = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "--json", "app"])
        .output()
        .expect("denim check --json app");
    assert!(folder_out.status.success());
    let folder_json = String::from_utf8_lossy(&folder_out.stdout);
    insta::assert_snapshot!(folder_json, @r#"
    {
      "version": 1,
      "file": "app",
      "diagnostics": [],
      "checks": [],
      "bindings": [],
      "outline": [
        {"file": "app/src/helper.den", "name": "helper", "kind": "fn", "line": 1, "col": 1, "end_line": 3, "signature": "fn helper() -> int"},
        {"file": "app/src/main.den", "name": "main", "kind": "fn", "line": 1, "col": 1, "end_line": 3, "signature": "fn main()"}
      ]
    }
    "#);

    // 2. Sibling file broken when checking app/src/helper.den via --stdin: diagnostic points at app/src/main.den.
    let broken_helper = "fn helper(x: int) -> int {\n    return x\n}\n";
    let stdin_out = run_denim_with_stdin(
        &dir,
        &["check", "--json", "--stdin", "app/src/helper.den"],
        broken_helper,
    );
    assert_eq!(stdin_out.status.code(), Some(1));
    let stdin_json = String::from_utf8_lossy(&stdin_out.stdout);
    insta::assert_snapshot!(stdin_json, @r#"
    {
      "version": 1,
      "file": "app/src/helper.den",
      "diagnostics": [
        {
          "severity": "error",
          "file": "app/src/main.den",
          "line": 2,
          "col": 13,
          "end_line": 2,
          "end_col": 21,
          "message": "`helper` takes 1 argument, but got 0",
          "context": null,
          "labels": [],
          "fixes": [],
          "known": [],
          "missing": null,
          "hint": "pass 1 argument to `helper`"
        }
      ],
      "checks": [],
      "bindings": [
        {"line": 1, "col": 11, "type": "int"}
      ],
      "outline": [
        {"file": "app/src/helper.den", "name": "helper", "kind": "fn", "line": 1, "col": 1, "end_line": 3, "signature": "fn helper(x: int) -> int"},
        {"file": "app/src/main.den", "name": "main", "kind": "fn", "line": 1, "col": 1, "end_line": 3, "signature": "fn main()"}
      ]
    }
    "#);
}

#[test]
fn s4_check_json_unused_use_delete_fix_snapshot() {
    let dir = temp_dir("s4_unused_use_json");
    let unused_path = dir.join("unused.den");
    fs::write(&unused_path, "use std.fs\n\nfn main() {}\n").expect("write unused.den");
    let unused_out = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "--json", "unused.den"])
        .output()
        .expect("denim check --json unused.den");
    assert_eq!(unused_out.status.code(), Some(0));
    let unused_json = String::from_utf8_lossy(&unused_out.stdout);
    insta::assert_snapshot!(unused_json, @r#"
    {
      "version": 1,
      "file": "unused.den",
      "diagnostics": [
        {
          "severity": "hint",
          "file": "unused.den",
          "line": 1,
          "col": 1,
          "end_line": 1,
          "end_col": 11,
          "message": "unused import `std.fs`",
          "context": null,
          "labels": [],
          "fixes": [
            {"file": "unused.den", "line": 1, "text": null}
          ],
          "known": [],
          "missing": null,
          "hint": null
        }
      ],
      "checks": [],
      "bindings": [],
      "outline": [
        {"file": "unused.den", "name": "main", "kind": "fn", "line": 3, "col": 1, "end_line": 3, "signature": "fn main()"}
      ]
    }
    "#);
}

#[test]
fn s4_check_json_unproved_error_context_known_missing_snapshot() {
    let dir = temp_dir("s4_unproved_error_json");
    let strict_dir = dir.join("strict");
    fs::create_dir_all(strict_dir.join("src")).expect("mkdir strict/src");
    fs::write(
        strict_dir.join("package.toml"),
        "[package]\nname = \"strict\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n",
    )
    .expect("write package.toml");
    fs::write(
        strict_dir.join("src/main.den"),
        "\
fn get(a: []int, idx: int) -> int {
    print(\"\")
    return a[idx]
}

fn main() {
    xs := [1, 2, 3]
    _ := get(xs, 1)
}
",
    )
    .expect("write src/main.den");

    let strict_out = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "--json", "strict/src/main.den"])
        .output()
        .expect("denim check --json strict/src/main.den");
    assert_eq!(strict_out.status.code(), Some(1));
    let strict_json = String::from_utf8_lossy(&strict_out.stdout);
    insta::assert_snapshot!(strict_json, @r#"
    {
      "version": 1,
      "file": "strict/src/main.den",
      "diagnostics": [
        {
          "severity": "error",
          "file": "strict/src/main.den",
          "line": 3,
          "col": 12,
          "end_line": 3,
          "end_col": 18,
          "message": "index could be negative, or past the end (`[checks] unproved = \"error\"`)",
          "context": "in get",
          "labels": [],
          "fixes": [],
          "known": ["a.len >= 0"],
          "missing": "idx >= 0, and idx < a.len",
          "hint": "guard with `if idx >= 0 && idx < a.len { ... }`"
        }
      ],
      "checks": [
        {
          "file": "strict/src/main.den",
          "line": 3,
          "col": 12,
          "end_line": 3,
          "end_col": 18,
          "kind": "bounds",
          "proved": false,
          "known": ["a.len >= 0"],
          "missing": "idx >= 0, and idx < a.len",
          "reason": "index could be negative, or past the end",
          "guard": "idx >= 0 && idx < a.len",
          "held_until": null,
          "raw_reachable": null,
          "cond": null
        }
      ],
      "bindings": [
        {"line": 1, "col": 8, "type": "[]int"},
        {"line": 1, "col": 18, "type": "int"},
        {"line": 7, "col": 5, "type": "[3]int"},
        {"line": 8, "col": 5, "type": "int"}
      ],
      "outline": [
        {"file": "strict/src/main.den", "name": "get", "kind": "fn", "line": 1, "col": 1, "end_line": 4, "signature": "fn get(a: []int, idx: int) -> int"},
        {"file": "strict/src/main.den", "name": "main", "kind": "fn", "line": 6, "col": 1, "end_line": 9, "signature": "fn main()"}
      ]
    }
    "#);
}

#[test]
fn s4_hint_plus_move_error_printed_in_both_text_and_json() {
    let dir = temp_dir("s4_hint_and_move");
    let src_path = dir.join("both.den");
    fs::write(
        &src_path,
        "\
pub fn check_later(x: int) -> int {
    y := x
    assert(x >= 0)
    return y
}

fn consume(own xs: [..]int) {
    _ := xs.len
}

fn main() {
    _ := check_later(1)
    xs := [..]int{1, 2}
    consume(own xs)
    _ := xs.len
}
",
    )
    .expect("write both.den");

    // Text mode prints BOTH the sema hint and the later move error.
    let text_out = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "both.den"])
        .output()
        .expect("denim check both.den");
    assert_eq!(text_out.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&text_out.stderr);
    assert!(
        stderr.contains("hint: this `assert` is below the top of the `pub fn`"),
        "expected sema hint in text stderr, got:\n{stderr}"
    );
    assert!(
        stderr.contains("use of moved value `xs`"),
        "expected move error in text stderr, got:\n{stderr}"
    );

    // JSON mode uses the exact same rule and includes both diagnostics.
    let json_out = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "--json", "both.den"])
        .output()
        .expect("denim check --json both.den");
    assert_eq!(json_out.status.code(), Some(1));
    assert!(json_out.stderr.is_empty());
    let json = String::from_utf8_lossy(&json_out.stdout);
    insta::assert_snapshot!(json, @r#"
    {
      "version": 1,
      "file": "both.den",
      "diagnostics": [
        {
          "severity": "hint",
          "file": "both.den",
          "line": 3,
          "col": 5,
          "end_line": 3,
          "end_col": 19,
          "message": "this `assert` is below the top of the `pub fn`, so callers will not check it",
          "context": null,
          "labels": [],
          "fixes": [],
          "known": [],
          "missing": null,
          "hint": "move it to the top of the function to make it a caller requirement"
        },
        {
          "severity": "error",
          "file": "both.den",
          "line": 15,
          "col": 10,
          "end_line": 15,
          "end_col": 16,
          "message": "use of moved value `xs`",
          "context": null,
          "labels": [
            {"file": "both.den", "line": 15, "col": 10, "end_line": 15, "end_col": 16, "text": "`xs` was already moved"},
            {"file": "both.den", "line": 14, "col": 5, "end_line": 14, "end_col": 20, "text": "moved on line 14"}
          ],
          "fixes": [],
          "known": [],
          "missing": null,
          "hint": "call `xs.clone()` before moving it, or do not use `xs` after line 14"
        }
      ],
      "checks": [],
      "bindings": [
        {"line": 1, "col": 20, "type": "int"},
        {"line": 2, "col": 5, "type": "int"},
        {"line": 7, "col": 12, "type": "[..]int"},
        {"line": 8, "col": 5, "type": "int"},
        {"line": 12, "col": 5, "type": "int"},
        {"line": 13, "col": 5, "type": "[..]int"},
        {"line": 15, "col": 5, "type": "int"}
      ],
      "outline": [
        {"file": "both.den", "name": "check_later", "kind": "fn", "line": 1, "col": 1, "end_line": 5, "signature": "pub fn check_later(x: int) -> int"},
        {"file": "both.den", "name": "consume", "kind": "fn", "line": 7, "col": 1, "end_line": 9, "signature": "fn consume(own xs: [..]int)"},
        {"file": "both.den", "name": "main", "kind": "fn", "line": 11, "col": 1, "end_line": 16, "signature": "fn main()"}
      ]
    }
    "#);
}

#[test]
fn s4_check_json_proof_store_warm_preserves_known_and_missing() {
    let dir = temp_dir("s4_json_proof_store");
    let store_dir = dir.join("proof_store");
    let src_path = dir.join("unproved.den");
    fs::write(
        &src_path,
        "\
fn get(a: []int, idx: int) -> int {
    if idx >= 1 {
        return a[idx]
    }
    return 0
}

fn main() {
    xs := [1, 2, 3]
    _ := get(xs, 1)
}
",
    )
    .expect("write unproved.den");

    let run1 = Command::new(env!("CARGO_BIN_EXE_denim"))
        .current_dir(&dir)
        .env("DENIM_PROOF_STORE_DIR", &store_dir)
        .args(["check", "--json", "unproved.den"])
        .output()
        .expect("denim check --json run 1");
    assert!(
        run1.status.success(),
        "run 1 failed:\n{}",
        String::from_utf8_lossy(&run1.stderr)
    );
    let json1 = String::from_utf8_lossy(&run1.stdout);
    assert!(
        json1.contains("\"known\": [\"idx >= 1 (line 2)\"]")
            && json1.contains("\"missing\": \"idx < a.len\""),
        "expected path-sensitive known/missing in run 1:\n{json1}"
    );
    assert!(
        store_dir.is_dir()
            && fs::read_dir(&store_dir)
                .expect("read store dir")
                .next()
                .is_some(),
        "expected proof store to be populated after run 1"
    );

    let run2 = Command::new(env!("CARGO_BIN_EXE_denim"))
        .current_dir(&dir)
        .env("DENIM_PROOF_STORE_DIR", &store_dir)
        .args(["check", "--json", "unproved.den"])
        .output()
        .expect("denim check --json run 2");
    assert!(
        run2.status.success(),
        "run 2 failed:\n{}",
        String::from_utf8_lossy(&run2.stderr)
    );
    let json2 = String::from_utf8_lossy(&run2.stdout);
    assert_eq!(
        json2, json1,
        "warm proof-store JSON output must preserve exact known/missing"
    );
}

#[test]
fn r8_denim_cmd_disables_default_proof_store() {
    let dir = temp_dir("r8_no_store");
    let fake_home = dir.join("fake_home");
    let fake_xdg = dir.join("fake_xdg");
    fs::create_dir_all(&fake_home).expect("mkdir fake_home");
    fs::create_dir_all(&fake_xdg).expect("mkdir fake_xdg");
    let src = dir.join("p.den");
    fs::write(
        &src,
        "fn main() {\n    xs := [1, 2, 3]\n    print(\"{xs[1]}\")\n}\n",
    )
    .expect("write p.den");

    let out = crate::common::denim_cmd()
        .env("HOME", &fake_home)
        .env("XDG_CACHE_HOME", &fake_xdg)
        .args(["check", src.to_str().unwrap()])
        .output()
        .expect("denim check via denim_cmd");
    assert!(
        out.status.success(),
        "denim check failed:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        fs::read_dir(&fake_home)
            .expect("read fake_home")
            .next()
            .is_none()
            && fs::read_dir(&fake_xdg)
                .expect("read fake_xdg")
                .next()
                .is_none(),
        "denim_cmd() must use the shared proof store and write nothing to user cache dirs"
    );
}

/// The proof of a generic function that comes from the store still gives its callers what it
/// proves of the result: a second program is accepted as with an empty store.
#[test]
fn a_stored_proof_of_a_generic_function_still_serves_its_callers() {
    let dir = temp_dir("stored_generic_proof");
    let pkg = dir.join("strict");
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::write(
        pkg.join("package.toml"),
        "[package]\nname = \"strict\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n",
    )
    .unwrap();
    fs::write(
        pkg.join("src/main.den"),
        "\
fn find(xs: []int, x: int) -> int {
    if i := binary_search(xs, x) {
        return xs[i]
    }
    return -1
}

fn main() {
    print(find([1, 2, 3], 2))
}
",
    )
    .unwrap();
    let first = dir.join("first.den");
    fs::write(
        &first,
        "fn main() {\n    mut xs := [..]int{3, 1, 2}\n    sort_stable_alloc_by(mut xs, (a, b) => a < b)\n}\n",
    )
    .unwrap();
    let store = dir.join("proofs");
    for target in [&first, &pkg] {
        let out = crate::common::denim_cmd()
            .env("DENIM_PROOF_STORE_DIR", &store)
            .arg("check")
            .arg(target)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{}: {}",
            target.display(),
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

#[test]
fn denim_help_version_unknown_command_and_closing_line_no_color_piped() {
    // 1. Bare `denim`, `denim help`, `--help`, and `-h` print the same 80-col grouped overview.
    let bare = crate::common::denim_cmd().output().expect("denim");
    assert!(bare.status.success());
    let overview = String::from_utf8_lossy(&bare.stdout).into_owned();
    assert!(!overview.contains('\x1b'), "piped help must emit no ANSI");
    for line in overview.lines() {
        assert!(line.chars().count() <= 80, "line > 80 cols: {line}");
    }
    for args in [&["help"][..], &["--help"], &["-h"]] {
        let out = crate::common::denim_cmd()
            .args(args)
            .output()
            .expect("help");
        assert!(out.status.success());
        assert_eq!(String::from_utf8_lossy(&out.stdout), overview);
    }

    // 2. `denim version` prints version, commit hash (+dirty if dirty), and runtime mtime.
    let ver = crate::common::denim_cmd()
        .arg("version")
        .output()
        .expect("denim version");
    assert!(ver.status.success());
    let ver_out = String::from_utf8_lossy(&ver.stdout);
    let ver_line = ver_out.trim_end();
    assert!(
        ver_line.starts_with("denim ") && ver_line.contains(", built ") && ver_line.ends_with(')'),
        "unexpected version output: {ver_out}"
    );
    let built_ts = ver_line
        .split(", built ")
        .nth(1)
        .and_then(|s| s.strip_suffix(')'))
        .expect("built timestamp");
    assert_eq!(
        built_ts.len(),
        20,
        "expected YYYY-MM-DD HH:MM UTC, got `{built_ts}`"
    );
    assert!(
        built_ts.ends_with(" UTC"),
        "expected UTC suffix, got `{built_ts}`"
    );
    assert_eq!(&built_ts[4..5], "-");
    assert_eq!(&built_ts[7..8], "-");
    assert_eq!(&built_ts[10..11], " ");
    assert_eq!(&built_ts[13..14], ":");

    // 3. Unknown command suggests nearest command as `fix │`.
    let typo = crate::common::denim_cmd()
        .args(["buld", "test.den"])
        .output()
        .expect("denim buld");
    assert_eq!(typo.status.code(), Some(2));
    let typo_err = String::from_utf8_lossy(&typo.stderr);
    assert!(
        typo_err.contains("denim: unknown command `buld`")
            && typo_err.contains("  fix │ denim build test.den"),
        "unexpected typo output:\n{typo_err}"
    );

    // 4. Multi-error build output has leading/trailing blank line, 2 blank lines between messages,
    //    closing `not built` line, and zero ANSI escapes when piped or under NO_COLOR.
    let dir = temp_dir("closing-line");
    let bad_pk = dir.join("bad.den");
    fs::write(&bad_pk, "fn main() {\n    let x = 1\n    y := 2;\n}\n").expect("write bad.den");
    let built = crate::common::denim_cmd()
        .env("NO_COLOR", "1")
        .args(["build", bad_pk.to_str().unwrap()])
        .output()
        .expect("denim build bad.den");
    assert_eq!(built.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&built.stderr);
    assert!(!stderr.contains('\x1b'), "must emit no ANSI:\n{stderr}");
    assert!(
        stderr.starts_with('\n'),
        "must start with blank line:\n{stderr}"
    );
    assert!(
        stderr.ends_with("\n\n"),
        "must end with blank line:\n{stderr}"
    );
    assert!(
        stderr.contains("\n\n\n"),
        "two blank lines between errors:\n{stderr}"
    );
    assert!(
        stderr.contains("\nbad.den: 2 errors, not built\n\n"),
        "expected closing line:\n{stderr}"
    );
}

#[test]
fn denim_new_output_for_named_dir_and_dot() {
    let dir = temp_dir("new-output");

    let out1 = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["new", "my_app"])
        .output()
        .expect("denim new my_app");
    assert!(
        out1.status.success(),
        "{}",
        String::from_utf8_lossy(&out1.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out1.stdout),
        "created  my_app/package.toml\ncreated  my_app/src/main.den\n\n  cd my_app\n  denim run\n"
    );

    let dot_dir = dir.join("dot_app");
    fs::create_dir_all(&dot_dir).expect("mkdir dot_app");
    let out2 = crate::common::denim_cmd()
        .current_dir(&dot_dir)
        .args(["new", "."])
        .output()
        .expect("denim new .");
    assert!(
        out2.status.success(),
        "{}",
        String::from_utf8_lossy(&out2.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out2.stdout),
        "created  package.toml\ncreated  src/main.den\n\n  denim run\n"
    );
    let toml = fs::read_to_string(dot_dir.join("package.toml")).expect("read package.toml");
    assert!(toml.contains("name = \"dot_app\""), "got:\n{toml}");
}

#[test]
fn check_json_complete_std_module_type_and_value_members() {
    let dir = temp_dir("check_complete");

    // 1. `use std.` lists real stdlib packages (excluding internal `core`).
    let use_out = run_denim_with_stdin(
        &dir,
        &["check", "--json", "--complete", "1:9", "--stdin", "a.den"],
        "use std.\n\nfn main() {}\n",
    );
    assert!(use_out.status.success());
    let use_json = String::from_utf8_lossy(&use_out.stdout);
    assert!(
        use_json.contains("\"label\":\"io\"")
            && use_json.contains("\"label\":\"sim\"")
            && use_json.contains("\"label\":\"strings\"")
            && !use_json.contains("\"label\":\"core\""),
        "unexpected use std. completions:\n{use_json}"
    );

    // 2. Value dot completion infers receiver type (`io.Input`) and lists methods.
    let val_src = "use std.io\nfn main() {\n    s := io.stdin()\n    s.\n}\n";
    let val_out = run_denim_with_stdin(
        &dir,
        &["check", "--json", "--complete", "4:7", "--stdin", "a.den"],
        val_src,
    );
    assert!(val_out.status.success());
    let val_json = String::from_utf8_lossy(&val_out.stdout);
    assert!(
        val_json.contains("\"label\":\"read\"")
            && !val_json.contains("\"label\":\"write\"")
            && val_json.contains("\"label\":\"close\"")
            && val_json.contains(" · std.io\""),
        "unexpected io.Input completions:\n{val_json}"
    );
}

const COMPLETE_HELPER_SRC: &str = "\
pub struct Token {
    pub pos: int
}
pub enum Kind {
    Ident
    Num
}
pub type Pos = distinct int
pub const VERSION: int = 1
// Scan input bytes and return their length.
pub fn scan(src: string) -> int {
    return src.len
}
";

const COMPLETE_LSP_SRC: &str = "\
use helper
use std.fs
use std.proc

struct OpenDoc {
    uri: string
}

enum Mode {
    Fast
}

type DocId = distinct int
const MAX_DOCS: int = 8

// Handle an open document.
fn handle(doc: OpenDoc) -> int {
    return doc.uri.len
}

fn main() {
    PLACEHOLDER
}
";

fn setup_complete_pkg_workspace(name: &str) -> (crate::common::TestDir, PathBuf, PathBuf) {
    let dir = temp_dir(name);
    let dep_dir = dir.join("helper");
    fs::create_dir_all(dep_dir.join("src")).unwrap();
    fs::write(
        dep_dir.join("package.toml"),
        "[package]\nname = \"helper\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(dep_dir.join("src/lib.den"), COMPLETE_HELPER_SRC).unwrap();

    let root_dir = dir.join("lsp");
    fs::create_dir_all(root_dir.join("src")).unwrap();
    fs::write(
        root_dir.join("package.toml"),
        "[package]\nname = \"lsp\"\nversion = \"0.1.0\"\n\n[deps]\nhelper = { path = \"../helper\" }\n",
    )
    .unwrap();
    let main_pk = root_dir.join("src/main.den");
    fs::write(
        &main_pk,
        COMPLETE_LSP_SRC.replace("PLACEHOLDER", "_ := MAX_DOCS"),
    )
    .unwrap();
    (dir, root_dir, main_pk)
}

#[test]
fn check_json_complete_details_use_package_names_never_paths() {
    let (dir, root_dir, main_pk) = setup_complete_pkg_workspace("complete_pkg_details");
    let temp_folder_name = dir
        .file_name()
        .and_then(|s| s.to_str())
        .expect("temp folder name");
    let home = std::env::var("HOME").unwrap_or_default();

    let run_comp = |line_text: &str, col: usize| -> String {
        let src = COMPLETE_LSP_SRC.replace("PLACEHOLDER", line_text);
        let out = run_denim_with_stdin(
            &root_dir,
            &[
                "check",
                "--json",
                "--complete",
                &format!("22:{col}"),
                "--stdin",
                main_pk.to_str().unwrap(),
            ],
            &src,
        );
        assert!(
            out.status.success(),
            "complete failed for `{line_text}`:\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let json = String::from_utf8_lossy(&out.stdout).into_owned();
        assert!(
            !json.contains('/') && !json.contains('\\'),
            "completion JSON must never contain path separators (`{line_text}`):\n{json}"
        );
        assert!(
            !json.contains(temp_folder_name) && (home.is_empty() || !json.contains(&home)),
            "completion JSON must never contain temp folder or home path (`{line_text}`):\n{json}"
        );
        json
    };

    // 1. Items from the edited file's own package carry no `· lsp`, and carry their doc comments.
    let root_json = run_comp("", 5);
    assert!(
        !root_json.contains("· lsp"),
        "own-package completions must omit `· lsp`:\n{root_json}"
    );
    for expected in [
        "\"detail\":\"struct OpenDoc\"",
        "\"detail\":\"enum Mode\"",
        "\"detail\":\"type DocId\"",
        "\"detail\":\"fn handle(doc: OpenDoc) -> int\",\"doc\":\"Handle an open document.\"",
    ] {
        assert!(
            root_json.contains(expected),
            "missing `{expected}` in root completions:\n{root_json}"
        );
    }

    // 2. Dependency package members and static enum variants name package `helper` and carry docs.
    let dep_json = run_comp("helper.", 12);
    for expected in [
        "\"detail\":\"struct Token · helper\"",
        "\"detail\":\"enum Kind · helper\"",
        "\"detail\":\"type Pos · helper\"",
        "\"detail\":\"const VERSION · helper\"",
        "\"detail\":\"fn scan(src: string) -> int · helper\",\"doc\":\"Scan input bytes and return their length.\"",
    ] {
        assert!(
            dep_json.contains(expected),
            "missing `{expected}` in dep completions:\n{dep_json}"
        );
    }
    let dep_enum_json = run_comp("helper.Kind.", 17);
    assert!(
        dep_enum_json.contains("\"detail\":\"Kind.Ident · helper\""),
        "missing enum variant package detail:\n{dep_enum_json}"
    );

    // 3. Std members name `std.<pkg>` with signatures kept on functions.
    let fs_json = run_comp("fs.", 8);
    assert!(
        fs_json.contains("\"detail\":\"fn read(path: string) -> Result[string, Error] · std.fs\""),
        "missing std.fs fn detail:\n{fs_json}"
    );
    let proc_json = run_comp("proc.", 10);
    assert!(
        proc_json.contains("\"detail\":\"enum Exit · std.proc\"")
            && proc_json.contains("\"detail\":\"struct Cmd · std.proc\""),
        "missing std.proc details:\n{proc_json}"
    );
}

#[test]
fn check_json_complete_offers_unimported_std_members() {
    let dir = temp_dir("complete_auto_import");
    let complete = |header: &str, line: &str| -> String {
        let src = format!("{header}fn main() {{\n{line}\n}}\n");
        let pos = format!("{}:{}", header.lines().count() + 2, line.len() + 1);
        let out = run_denim_with_stdin(
            &dir,
            &["check", "--json", "--complete", &pos, "--stdin", "a.den"],
            &src,
        );
        assert!(out.status.success());
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    let item = |json: &str, label: &str| -> Option<String> {
        let start = json.find(&format!("{{\"label\":\"{label}\","))?;
        let rest = &json[start + 1..];
        Some(rest[..rest.find("{\"label\"").unwrap_or(rest.len())].to_string())
    };
    let import = "\"import\":\"std.mem\"";

    let bare = complete("", "    x := none");
    assert!(item(&bare, "mem.none").unwrap().contains(import), "{bare}");

    let dotted = complete("", "    x := mem.no");
    assert!(item(&dotted, "none").unwrap().contains(import), "{dotted}");

    let imported = complete("use std.mem\n", "    x := none");
    assert!(
        !item(&imported, "mem.none").unwrap().contains(import),
        "{imported}"
    );

    let shadowed = complete("", "    mem := 1\n    x := none");
    assert!(item(&shadowed, "mem.none").is_none(), "{shadowed}");
}

/// Editors build their highlighting from `--meta`, so every keyword and built-in type the
/// lexer knows must be listed there.
#[test]
fn check_json_meta_lists_every_keyword_and_builtin() {
    let dir = temp_dir("meta_lists_builtins");
    let out = run_denim_with_stdin(&dir, &["check", "--json", "--meta"], "");
    assert!(out.status.success());
    let meta = String::from_utf8_lossy(&out.stdout).into_owned();

    let token_rs = include_str!("../../../syntax/src/token.rs");
    let quoted_in = |start: &str| -> Vec<&str> {
        let body = token_rs.split(start).nth(1).expect(start);
        let body = body.split("\n    }\n").next().unwrap();
        body.split('"').skip(1).step_by(2).collect()
    };
    let mut names = quoted_in("fn keyword_from_str(");
    let types = quoted_in("fn is_builtin_type_name(");
    assert!(
        names.len() >= 27 && types.len() >= 34,
        "{names:?} {types:?}"
    );
    names.extend(types);
    names.extend(["concept", "distinct", "test", "ref", "weak", "never"]);
    names.extend(["size_of", "align_of", "assert", "panic"]);
    for name in names {
        assert!(
            meta.contains(&format!("\"{name}\"")),
            "`{name}` is missing from --meta (META_* lists in complete.rs):\n{meta}"
        );
    }
}

#[test]
fn check_json_complete_raw_pointers() {
    let dir = temp_dir("complete_raw_pointers");
    let labels = |line: &str| -> String {
        let src = format!(
            "fn main() {{\n    mut xs := [1, 2]\n    s := \"hi\"\n    unsafe {{\n{line}\n    }}\n}}\n"
        );
        let pos = format!("5:{}", line.len() + 1);
        let out = run_denim_with_stdin(
            &dir,
            &["check", "--json", "--complete", &pos, "--stdin", "a.den"],
            &src,
        );
        assert!(out.status.success());
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    for (line, want) in [
        ("p := RawM", "RawMutPtr"),
        ("n := size_", "size_of"),
        ("n := align_", "align_of"),
        ("xs.as_", "as_mut_ptr"),
        ("s.as_", "as_ptr"),
        ("xs.as_mut_ptr().wr", "write"),
        ("xs.as_ptr().add(1).re", "read"),
    ] {
        let json = labels(line);
        assert!(
            json.contains(&format!("\"label\":\"{want}\"")),
            "missing {want} after `{line}`:\n{json}"
        );
    }
    assert!(!labels("s.as_").contains("as_mut_ptr"));
}

#[test]
fn check_json_complete_all_receivers_and_option_result_snippets() {
    let dir = temp_dir("complete_all_receivers");
    let query = |src: &str, line: usize, col: usize| -> String {
        let pos = format!("{line}:{col}");
        let out = run_denim_with_stdin(
            &dir,
            &["check", "--json", "--complete", &pos, "--stdin", "a.den"],
            src,
        );
        assert!(
            out.status.success(),
            "complete failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).into_owned()
    };

    // 1. Lists, views, arrays, numbers (int, f64), and enums.
    let base = "\
enum Color {
    Red
    Blue

    fn tag(self) -> int { return 1 }
}
fn main() {
    xs := [..]int{1, 2}
    arr := [10, 20]
    bs := []u8(\"hi\")
    n := 5
    f := 2.5
    c := Color.Red
    PLACEHOLDER
}
";
    let list_json = query(&base.replace("PLACEHOLDER", "xs."), 14, 8);
    for want in [
        "\"label\":\"len\"",
        "\"label\":\"cap\"",
        "\"label\":\"push\"",
        "\"label\":\"append\"",
        "\"label\":\"pop\"",
        "\"label\":\"clone\"",
    ] {
        assert!(
            list_json.contains(want),
            "missing {want} in list:\n{list_json}"
        );
    }
    let arr_json = query(&base.replace("PLACEHOLDER", "arr."), 14, 9);
    assert!(
        arr_json.contains("\"label\":\"len\"") && arr_json.contains("\"label\":\"clone\""),
        "array:\n{arr_json}"
    );
    let view_json = query(&base.replace("PLACEHOLDER", "bs."), 14, 8);
    for want in [
        "\"label\":\"len\"",
        "\"label\":\"clone\"",
        "\"label\":\"utf8\"",
        "\"label\":\"raw_str\"",
    ] {
        assert!(
            view_json.contains(want),
            "missing {want} in view:\n{view_json}"
        );
    }
    let int_json = query(&base.replace("PLACEHOLDER", "n."), 14, 7);
    assert!(
        !int_json.contains("\"label\":\"sat_add\"")
            && !int_json.contains("\"label\":\"checked_add\""),
        "int must not offer per-type math helpers:\n{int_json}"
    );
    let flt_json = query(&base.replace("PLACEHOLDER", "f."), 14, 7);
    for want in [
        "\"label\":\"sqrt\"",
        "\"label\":\"checked_int\"",
        "\"label\":\"to_bits\"",
        "\"label\":\"is_nan\"",
    ] {
        assert!(
            flt_json.contains(want),
            "missing {want} in f64:\n{flt_json}"
        );
    }
    let enum_json = query(&base.replace("PLACEHOLDER", "c."), 14, 7);
    assert!(
        enum_json.contains("\"label\":\"tag\"") && enum_json.contains("\"label\":\"clone\""),
        "enum:\n{enum_json}"
    );
}

#[test]
fn check_json_complete_list_lit_and_no_primitive_clone() {
    let dir = temp_dir("complete_list_lit_and_primitives");
    let query = |src: &str, line: usize, col: usize| -> String {
        let pos = format!("{line}:{col}");
        let out = run_denim_with_stdin(
            &dir,
            &["check", "--json", "--complete", &pos, "--stdin", "a.den"],
            src,
        );
        assert!(
            out.status.success(),
            "complete failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).into_owned()
    };

    let from_empty = query("fn main() {\n    xs := [..]int{}\n    xs.\n}\n", 3, 8);
    let from_lit = query("fn main() {\n    xs := [..]int{1}\n    xs.\n}\n", 3, 8);
    assert_eq!(
        from_lit, from_empty,
        "list literal `[..]int{{1}}` must complete identically to `[..]int{{}}`"
    );
    let check_lit = run_denim_with_stdin(
        &dir,
        &["check", "--stdin", "bad_list_lit.den"],
        "fn main() {\n    xs := [..]{1}\n    _ := xs\n}\n",
    );
    assert!(
        !check_lit.status.success(),
        "denim check must reject untyped `[..]{{1}}`"
    );

    let base = "fn main() {\n    n := 5\n    f := 2.5\n    b := true\n    PLACEHOLDER\n}\n";
    let int_json = query(&base.replace("PLACEHOLDER", "n."), 5, 7);
    let flt_json = query(&base.replace("PLACEHOLDER", "f."), 5, 7);
    let bool_json = query(&base.replace("PLACEHOLDER", "b."), 5, 7);
    for (kind, json) in [("int", &int_json), ("f64", &flt_json), ("bool", &bool_json)] {
        for forbidden in [
            "\"label\":\"clone\"",
            "\"label\":\"clone_in\"",
            "\"label\":\"try_clone\"",
            "\"label\":\"try_clone_in\"",
        ] {
            assert!(
                !json.contains(forbidden),
                "{kind} completion must omit {forbidden}:\n{json}"
            );
        }
    }
}

#[test]
fn check_json_complete_through_pointers() {
    let dir = temp_dir("complete_through_pointers");
    let base = "struct Counter {
    pub val: int

    pub fn peek(self) -> int { return self.val }
    pub fn bump(mut self) { self.val += 1 }
    pub fn reset(mut self) { self.val = 0 }
}

fn main() {
    mut c := Counter{val: 1}
    mut o := Some(1)
    p := PLACEHOLDER
    p.
}
";
    let query = |pointer: &str| -> String {
        let out = run_denim_with_stdin(
            &dir,
            &["check", "--json", "--complete", "13:7", "--stdin", "a.den"],
            &base.replace("PLACEHOLDER", pointer),
        );
        assert!(
            out.status.success(),
            "complete failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    let offers = |json: &str, label: &str| json.contains(&format!("\"label\":\"{label}\""));

    let mut_ptr = query("MutPtr(c)");
    for label in ["val", "peek", "bump", "reset"] {
        assert!(
            offers(&mut_ptr, label),
            "`MutPtr` must offer `{label}`:\n{mut_ptr}"
        );
    }

    // `bump` and `reset` are neighbours in the list, so a filter that skips an item
    // after removing one would leave `reset` behind.
    let ptr = query("Ptr(c)");
    for label in ["val", "peek"] {
        assert!(offers(&ptr, label), "`Ptr` must offer `{label}`:\n{ptr}");
    }
    for label in ["bump", "reset"] {
        assert!(
            !offers(&ptr, label),
            "`Ptr` is read-only and must not offer `{label}`:\n{ptr}"
        );
    }

    // `p or 0`, `if v := p` and `switch p` do not compile on a pointer to an `Option`.
    for pointer in ["Ptr(o)", "MutPtr(o)"] {
        let json = query(pointer);
        assert!(
            offers(&json, "clone"),
            "`{pointer}` must offer `clone`:\n{json}"
        );
        for label in ["or", "if", "switch"] {
            assert!(
                !offers(&json, label),
                "`{pointer}` must not offer `{label}`:\n{json}"
            );
        }
    }
}

#[test]
fn check_json_complete_option_result_snippets() {
    let dir = temp_dir("complete_opt_res_snippets");
    let query = |src: &str, line: usize, col: usize| -> String {
        let pos = format!("{line}:{col}");
        let out = run_denim_with_stdin(
            &dir,
            &["check", "--json", "--complete", &pos, "--stdin", "a.den"],
            src,
        );
        assert!(
            out.status.success(),
            "complete failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).into_owned()
    };

    // Option snippets: or, if, switch always; `?` only in Option-returning fn; no is_some/is_none.
    let opt_void = "\
fn f(x: Option[int]) {
    x.
}
";
    let opt_void_json = query(opt_void, 2, 7);
    for want in [
        "\"label\":\"or\",\"kind\":\"snippet\"",
        "\"snippet\":\"x or $0\"",
        "\"label\":\"if\",\"kind\":\"snippet\"",
        "\"label\":\"switch\",\"kind\":\"snippet\"",
        "\"replaceStart\":5",
    ] {
        assert!(
            opt_void_json.contains(want),
            "missing {want} in opt_void:\n{opt_void_json}"
        );
    }
    assert!(
        !opt_void_json.contains("\"label\":\"?\"")
            && !opt_void_json.contains("is_some")
            && !opt_void_json.contains("is_none"),
        "unexpected item in opt_void:\n{opt_void_json}"
    );

    let opt_ret = "\
fn f(x: Option[int]) -> Option[int] {
    x.
    return None
}
";
    let opt_ret_json = query(opt_ret, 2, 7);
    assert!(
        opt_ret_json.contains("\"label\":\"?\",\"kind\":\"snippet\"")
            && opt_ret_json.contains("\"snippet\":\"x?\""),
        "missing `?` snippet in Option fn:\n{opt_ret_json}"
    );

    // 3. Result snippets: is_ok, is_err, or, switch; `?` only when Result can propagate; no `if`.
    let res_void = "\
enum E { Bad }
fn f(r: Result[int, E]) {
    r.
}
";
    let res_void_json = query(res_void, 3, 7);
    for want in [
        "\"label\":\"is_ok\"",
        "\"label\":\"is_err\"",
        "\"label\":\"or\",\"kind\":\"snippet\"",
        "\"label\":\"switch\",\"kind\":\"snippet\"",
    ] {
        assert!(
            res_void_json.contains(want),
            "missing {want} in res_void:\n{res_void_json}"
        );
    }
    assert!(
        !res_void_json.contains("\"label\":\"?\"") && !res_void_json.contains("\"label\":\"if\""),
        "unexpected item in res_void:\n{res_void_json}"
    );

    let res_ret = "\
enum E { Bad }
fn f(r: Result[int, E]) -> Result[int, E] {
    r.
    return Err(E.Bad)
}
";
    let res_ret_json = query(res_ret, 3, 7);
    assert!(
        res_ret_json.contains("\"label\":\"?\",\"kind\":\"snippet\"")
            && res_ret_json.contains("\"snippet\":\"r?\""),
        "missing `?` snippet in Result fn:\n{res_ret_json}"
    );
}

const DEF_HELPER_SRC: &str = "\
pub struct Token {
    pub pos: int

    pub fn advance(self) -> int {
        return self.pos + 1
    }
}

pub enum Kind {
    Ident
    Num
}

pub const VERSION: int = 7

pub fn scan(s: string) -> int {
    return s.len
}
";

const DEF_MAIN_SRC: &str = "\
use helper
use std.fs
use std.proc

struct Doc {
    title: string

    fn title_len(self) -> int {
        return self.title.len
    }
}

enum Mode {
    Fast
    Slow
}

const LIMIT: int = 10

fn compute(arg: int) -> int {
    local := arg + LIMIT
    return local
}

fn main() {
    d := Doc{ title: \"hi\" }
    m := Mode.Fast
    t := helper.Token{ pos: 3 }
    k := helper.Kind.Ident
    n := helper.scan(d.title) + helper.VERSION + compute(1) + d.title_len() + t.advance()
    _ := fs.read(\"a\")
    ex := proc.Exit.Code(0)
    _ := m
    _ := k
    _ := n
    _ := ex
}
";

fn parse_def_json(json: &str) -> Option<(String, usize, usize, usize, usize)> {
    if json.contains("\"definition\": null") {
        return None;
    }
    let file_key = "\"file\": \"";
    let f_start = json.find(file_key)? + file_key.len();
    let f_end = f_start + json[f_start..].find('"')?;
    let file = json[f_start..f_end].to_string();
    let num = |key: &str| -> Option<usize> {
        let pos = json.find(key)? + key.len();
        let rest = &json[pos..];
        let digits: String = rest.chars().take_while(char::is_ascii_digit).collect();
        digits.parse().ok()
    };
    Some((
        file,
        num("\"line\": ")?,
        num("\"col\": ")?,
        num("\"end_line\": ")?,
        num("\"end_col\": ")?,
    ))
}

fn slice_line_col_range(
    src: &str,
    line: usize,
    col: usize,
    end_line: usize,
    end_col: usize,
) -> &str {
    assert_eq!(line, end_line, "expected single-line name span");
    let line_str = src.lines().nth(line - 1).expect("line in range");
    &line_str[col - 1..end_col - 1]
}

fn find_pos(src: &str, line_1: usize, needle: &str) -> (usize, usize) {
    let line_str = src.lines().nth(line_1 - 1).expect("needle line");
    let col_0 = line_str.find(needle).expect("needle on line");
    (line_1, col_0 + 1)
}

struct DefCase<'a> {
    query: (usize, usize),
    exp_file: &'a Path,
    exp_src: &'a str,
    exp_line: usize,
    exp_ident: &'a str,
}

fn setup_def_workspace(name: &str) -> (crate::common::TestDir, PathBuf, PathBuf, PathBuf) {
    let dir = temp_dir(name);
    let dep_dir = dir.join("helper");
    fs::create_dir_all(dep_dir.join("src")).unwrap();
    fs::write(
        dep_dir.join("package.toml"),
        "[package]\nname = \"helper\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    let dep_lib = dep_dir.join("src/lib.den");
    fs::write(&dep_lib, DEF_HELPER_SRC).unwrap();
    let dep_lib_abs = fs::canonicalize(&dep_lib).unwrap();

    let app_dir = dir.join("app");
    fs::create_dir_all(app_dir.join("src")).unwrap();
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n\n[deps]\nhelper = { path = \"../helper\" }\n",
    )
    .unwrap();
    let main_pk = app_dir.join("src/main.den");
    fs::write(&main_pk, DEF_MAIN_SRC).unwrap();
    let main_abs = fs::canonicalize(&main_pk).unwrap();
    (dir, app_dir, main_abs, dep_lib_abs)
}

fn query_def(app_dir: &Path, src: &str, line: usize, col: usize) -> String {
    let out = run_denim_with_stdin(
        app_dir,
        &[
            "check",
            "--json",
            "--definition",
            &format!("{line}:{col}"),
            "--stdin",
            "src/main.den",
        ],
        src,
    );
    assert!(
        out.status.success(),
        "definition failed at {line}:{col}:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn assert_def_cases(app_dir: &Path, main_abs: &Path, dep_lib_abs: &Path) {
    let c = |ql, needle, exp_file, exp_src, exp_line, exp_ident| DefCase {
        query: find_pos(DEF_MAIN_SRC, ql, needle),
        exp_file,
        exp_src,
        exp_line,
        exp_ident,
    };
    let cases = [
        c(22, "local", main_abs, DEF_MAIN_SRC, 21, "local"),
        c(21, "arg", main_abs, DEF_MAIN_SRC, 20, "arg"),
        c(21, "LIMIT", main_abs, DEF_MAIN_SRC, 18, "LIMIT"),
        c(26, "Doc", main_abs, DEF_MAIN_SRC, 5, "Doc"),
        c(26, "title", main_abs, DEF_MAIN_SRC, 6, "title"),
        c(27, "Mode", main_abs, DEF_MAIN_SRC, 13, "Mode"),
        c(27, "Fast", main_abs, DEF_MAIN_SRC, 14, "Fast"),
        c(30, "title", main_abs, DEF_MAIN_SRC, 6, "title"),
        c(30, "compute", main_abs, DEF_MAIN_SRC, 20, "compute"),
        c(30, "title_len", main_abs, DEF_MAIN_SRC, 8, "title_len"),
        c(28, "Token", dep_lib_abs, DEF_HELPER_SRC, 1, "Token"),
        c(28, "pos", dep_lib_abs, DEF_HELPER_SRC, 2, "pos"),
        c(29, "Kind", dep_lib_abs, DEF_HELPER_SRC, 9, "Kind"),
        c(29, "Ident", dep_lib_abs, DEF_HELPER_SRC, 10, "Ident"),
        c(30, "scan", dep_lib_abs, DEF_HELPER_SRC, 16, "scan"),
        c(30, "VERSION", dep_lib_abs, DEF_HELPER_SRC, 14, "VERSION"),
        c(30, "advance", dep_lib_abs, DEF_HELPER_SRC, 4, "advance"),
    ];
    for tc in &cases {
        let json = query_def(app_dir, DEF_MAIN_SRC, tc.query.0, tc.query.1);
        let (file, l, col, el, ec) = parse_def_json(&json)
            .unwrap_or_else(|| panic!("expected def for `{}`:\n{json}", tc.exp_ident));
        assert_eq!(Path::new(&file), tc.exp_file, "file `{}`", tc.exp_ident);
        assert_eq!(l, tc.exp_line, "line `{}`: {json}", tc.exp_ident);
        assert_eq!(
            slice_line_col_range(tc.exp_src, l, col, el, ec),
            tc.exp_ident
        );
    }
}

#[test]
fn check_json_definition_resolves_all_kinds_stdin_std_and_errors() {
    let (_dir, app_dir, main_abs, dep_lib_abs) = setup_def_workspace("check_definition");

    // 1. Locals, params, functions, structs, enums, variants, consts, fields, methods, dep members.
    assert_def_cases(&app_dir, &main_abs, &dep_lib_abs);

    // 2. Std members resolve to the real absolute std source file on disk.
    for ((ql, qc), suffix, ident) in [
        (find_pos(DEF_MAIN_SRC, 31, "read"), "std/fs/fs.den", "read"),
        (
            find_pos(DEF_MAIN_SRC, 32, "Exit"),
            "std/proc/proc.den",
            "Exit",
        ),
        (
            find_pos(DEF_MAIN_SRC, 32, "Code"),
            "std/proc/proc.den",
            "Code",
        ),
    ] {
        let json = query_def(&app_dir, DEF_MAIN_SRC, ql, qc);
        let (file, l, col, el, ec) = parse_def_json(&json)
            .unwrap_or_else(|| panic!("expected std def for `{ident}`:\n{json}"));
        let p = Path::new(&file);
        assert!(p.is_absolute() && p.is_file(), "std file missing: {file}");
        assert!(file.replace('\\', "/").ends_with(suffix));
        let disk_src = fs::read_to_string(p).unwrap();
        assert_eq!(slice_line_col_range(&disk_src, l, col, el, ec), ident);
    }

    // 3. Unsaved edit via stdin resolves to real path (never `<stdin>`) and unsaved line.
    let edited = DEF_MAIN_SRC.replace(
        "    return local",
        "    unsaved_val := local + 1\n    return unsaved_val",
    );
    let (ul, uc) = find_pos(&edited, 23, "unsaved_val");
    let (file, l, col, el, ec) =
        parse_def_json(&query_def(&app_dir, &edited, ul, uc)).expect("unsaved def");
    assert_eq!(Path::new(&file), main_abs.as_path());
    assert!(!file.contains("stdin") && l == 22);
    assert_eq!(slice_line_col_range(&edited, l, col, el, ec), "unsaved_val");

    // 4. Null cases: keyword, literal, whitespace, built-in type.
    for (ql, qc) in [
        find_pos(DEF_MAIN_SRC, 22, "return"),
        find_pos(DEF_MAIN_SRC, 18, "10"),
        (21, 1),
        find_pos(DEF_MAIN_SRC, 20, "int"),
    ] {
        assert_eq!(
            query_def(&app_dir, DEF_MAIN_SRC, ql, qc).trim(),
            "{\"version\": 1, \"definition\": null}"
        );
    }

    // 5. File with a type error elsewhere still resolves a local.
    let broken = format!("{DEF_MAIN_SRC}\nfn broken() -> int {{\n    return \"not an int\"\n}}\n");
    let (bl, bc) = find_pos(&broken, 22, "local");
    let (file, l, col, el, ec) =
        parse_def_json(&query_def(&app_dir, &broken, bl, bc)).expect("broken file def");
    assert_eq!(Path::new(&file), main_abs.as_path());
    assert_eq!(l, 21);
    assert_eq!(slice_line_col_range(&broken, l, col, el, ec), "local");
}

const HOVER_HELPER_SRC: &str = "\
// A public counter with a private internal limit.
pub struct Counter {
    pub cur: int in 0..=limit
    limit: int >= 0

    pub fn new(limit: int >= 0) -> Counter {
        return Counter{ cur: 0, limit: limit }
    }

    // Advance the counter when below limit.
    pub fn step(mut self, delta: int >= 0) -> int >= 0 {
        if self.cur + delta <= self.limit {
            self.cur += delta
        }
        return self.cur
    }
}

pub enum State {
    Idle
    Busy(code: int in 0..=255)
}
";

const HOVER_MAIN_SRC: &str = "\
use helper
use std.io
use std.rand
use std.utf8

// Separated by a blank line: not a doc comment.

// Local buffer with an inline field rule.
// Second doc line.
struct LocalBuf {
    pub filled: int >= 0
    pos: int in 0..=filled

    // Return remaining unread bytes.
    fn left(mut self, extra: int >= 0) -> int >= 0 {
        return (self.filled - self.pos) + extra
    }
}

enum Mode {
    Fast
    Slow(ms: int >= 0)
}

fn take_own(own s: io.Input, mut count: int) -> int {
    count += 1
    _ := s.close()
    return count
}

fn main() {
    // Plain comment inside function.
    mut i := 0
    i += 1
    mut rng := rand.Pcg64.new(u64(1))
    n := rng.range(0, 10)
    mut b := LocalBuf{ filled: 5, pos: 2 }
    rem := b.left(1)
    mut c := helper.Counter.new(10)
    cur := c.cur + c.step(1)
    st := helper.State.Busy(7)
    m := Mode.Fast
    dec := utf8.decode(\"a\")
    r := io.reader(own io.stdin(), 16)
    _ := take_own(own io.stdin(), mut i)
    _ := n + rem + cur + b.pos
    _ := st
    _ := m
    _ := dec
    _ := r
}
";

fn query_hover(cwd: &Path, path_arg: &str, src: &str, line: usize, col: usize) -> String {
    let out = run_denim_with_stdin(
        cwd,
        &[
            "check",
            "--json",
            "--hover",
            &format!("{line}:{col}"),
            "--stdin",
            path_arg,
        ],
        src,
    );
    assert!(
        out.status.success(),
        "hover failed at {line}:{col}:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn assert_hover_contains(json: &str, label: &str, needles: &[&str], forbidden: &[&str]) {
    for n in needles {
        assert!(json.contains(n), "{label}: missing `{n}` in:\n{json}");
    }
    for f in forbidden {
        assert!(!json.contains(f), "{label}: unexpected `{f}` in:\n{json}");
    }
}

fn setup_hover_workspace(name: &str) -> (crate::common::TestDir, PathBuf) {
    let dir = temp_dir(name);
    let dep_dir = dir.join("helper");
    fs::create_dir_all(dep_dir.join("src")).unwrap();
    fs::write(
        dep_dir.join("package.toml"),
        "[package]\nname = \"helper\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(dep_dir.join("src/lib.den"), HOVER_HELPER_SRC).unwrap();

    let app_dir = dir.join("app");
    fs::create_dir_all(app_dir.join("src")).unwrap();
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n\n[deps]\nhelper = { path = \"../helper\" }\n",
    )
    .unwrap();
    fs::write(app_dir.join("src/main.den"), HOVER_MAIN_SRC).unwrap();
    (dir, app_dir)
}

fn assert_hover_types_and_exprs(app_dir: &Path) {
    let hover = |line: usize, needle: &str| {
        let (l, c) = find_pos(HOVER_MAIN_SRC, line, needle);
        query_hover(app_dir, "src/main.den", HOVER_MAIN_SRC, l, c)
    };
    assert_hover_contains(
        &hover(37, "LocalBuf"),
        "own struct",
        &[
            "\"code\": \"struct LocalBuf {\\n    pub filled: int >= 0\\n    pos: int in 0..=filled\\n}\"",
            "\"doc\": \"Local buffer with an inline field rule.\\nSecond doc line.\"",
        ],
        &["\"package\":", "Separated by a blank line"],
    );
    assert_hover_contains(
        &hover(39, "Counter"),
        "external struct hides private fields",
        &[
            "\"code\": \"struct Counter {\\n    pub cur: int in 0..=limit\\n}\"",
            "\"doc\": \"A public counter with a private internal limit.\"",
            "\"package\": \"helper\"",
        ],
        &["limit: int"],
    );
    assert_hover_contains(
        &hover(42, "Mode"),
        "own enum",
        &["\"code\": \"enum Mode {\\n    Fast\\n    Slow(ms: int >= 0)\\n}\""],
        &["\"package\":"],
    );
    assert_hover_contains(
        &hover(42, "Fast"),
        "own unit variant",
        &["\"code\": \"Mode.Fast\""],
        &["\"package\":"],
    );
    assert_hover_contains(
        &hover(41, "Busy"),
        "dep payload variant",
        &[
            "\"code\": \"State.Busy(code: int in 0..=255)\"",
            "\"package\": \"helper\"",
        ],
        &[],
    );
    assert_hover_contains(
        &hover(44, "io.reader"),
        "std package name",
        &["\"code\": \"use std.io\""],
        &["\"package\":"],
    );
    assert_hover_contains(
        &hover(39, "helper.Counter"),
        "dep package name",
        &["\"code\": \"use helper\""],
        &["\"package\":"],
    );
    assert_hover_contains(
        &hover(46, "+ rem"),
        "operator expression type",
        &["\"code\": \"int\""],
        &["\"package\":", "\"doc\":"],
    );
    assert_hover_contains(
        &hover(43, "\"a\""),
        "string literal expression type",
        &["\"code\": \"string\""],
        &["\"package\":"],
    );
    for (ql, qc) in [
        find_pos(HOVER_MAIN_SRC, 28, "return"),
        find_pos(HOVER_MAIN_SRC, 32, "Plain"),
        (33, 1),
    ] {
        assert_eq!(
            query_hover(app_dir, "src/main.den", HOVER_MAIN_SRC, ql, qc).trim(),
            "{\"version\": 1, \"hover\": null}"
        );
    }
}

#[test]
fn check_json_hover_covers_all_kinds_packages_docs_and_nulls() {
    let (_dir, app_dir) = setup_hover_workspace("check_hover");
    let hover = |line: usize, needle: &str| {
        let (l, c) = find_pos(HOVER_MAIN_SRC, line, needle);
        query_hover(&app_dir, "src/main.den", HOVER_MAIN_SRC, l, c)
    };

    assert_hover_contains(
        &hover(36, "range"),
        "std method with rules",
        &[
            "\"code\": \"fn Pcg64.range(mut self, lo: int, hi: int > lo) -> int in lo..hi\"",
            "\"package\": \"std.rand\"",
            "\"facts\": []",
        ],
        &[],
    );
    assert_hover_contains(
        &hover(38, "left"),
        "own method with doc",
        &[
            "\"code\": \"fn LocalBuf.left(mut self, extra: int >= 0) -> int >= 0\"",
            "\"doc\": \"Return remaining unread bytes.\"",
        ],
        &["\"package\":"],
    );
    assert_hover_contains(
        &hover(16, "self.filled"),
        "mut self receiver",
        &["\"code\": \"mut self: LocalBuf\""],
        &["\"package\":"],
    );
    assert_hover_contains(
        &hover(34, "i +="),
        "mut local",
        &["\"code\": \"mut i: int\""],
        &["\"package\":", "\"doc\":"],
    );
    assert_hover_contains(
        &hover(27, "s.close"),
        "own param with std.io alias",
        &["\"code\": \"own s: io.Input\""],
        &["\"package\":"],
    );
    assert_hover_contains(
        &hover(26, "count += 1"),
        "mut param",
        &["\"code\": \"mut count: int\""],
        &["\"package\":"],
    );
    assert_hover_contains(
        &hover(46, "pos"),
        "own field with rule",
        &["\"code\": \"LocalBuf.pos: int in 0..=filled\""],
        &["\"package\":"],
    );
    assert_hover_contains(
        &hover(40, "cur +"),
        "dep field with rule",
        &[
            "\"code\": \"Counter.cur: int in 0..=limit\"",
            "\"package\": \"helper\"",
        ],
        &[],
    );
    assert_hover_types_and_exprs(&app_dir);
}

#[test]
fn check_json_package_name_uses_the_file_named_after_the_package() {
    let (_dir, app_dir) = setup_hover_workspace("check_package_file");
    let helper_src = app_dir.join("../helper/src");
    let main_src = "use helper\nuse std.cli\n\nfn main() {\n    _ := cli.parser([])\n    _ := helper.State.Idle\n}\n";
    let hover = |line: usize, needle: &str| {
        let (l, c) = find_pos(main_src, line, needle);
        query_hover(&app_dir, "src/main.den", main_src, l, c)
    };
    let definition = |line: usize, needle: &str| {
        let (l, c) = find_pos(main_src, line, needle);
        let json = query_def(&app_dir, main_src, l, c);
        parse_def_json(&json).unwrap_or_else(|| panic!("expected a definition:\n{json}"))
    };

    // Every part of `use std.cli`, and the name in code, shows the header of `cli.den`.
    let std_doc = "\"doc\": \"Command-line argument cursor";
    for (line, needle) in [(2, "std"), (2, "cli"), (5, "cli")] {
        assert_hover_contains(
            &hover(line, needle),
            "std package",
            &["\"code\": \"use std.cli\"", std_doc],
            &[],
        );
        let (file, l, col, _, _) = definition(line, needle);
        assert!(file.replace('\\', "/").ends_with("std/cli/cli.den"));
        assert_eq!((l, col), (1, 1));
    }

    // `lib.den` does not speak for `helper`: no doc, and the definition stays on the `use`.
    fs::write(
        helper_src.join("lib.den"),
        format!("// Notes on this file.\n\n{HOVER_HELPER_SRC}"),
    )
    .unwrap();
    assert_hover_contains(&hover(6, "helper"), "no helper.den", &[], &["\"doc\":"]);
    let (file, l, col, _, _) = definition(6, "helper");
    assert!(file.replace('\\', "/").ends_with("app/src/main.den"));
    assert_eq!((l, col), (1, 5));

    // `helper.den` does, whatever other files the package has.
    fs::write(
        helper_src.join("helper.den"),
        "// Counts things.\n\npub const VERSION: int = 1\n",
    )
    .unwrap();
    for line in [1, 6] {
        assert_hover_contains(
            &hover(line, "helper"),
            "helper.den",
            &["\"doc\": \"Counts things.\""],
            &["Notes on this file"],
        );
        let (file, l, col, _, _) = definition(line, "helper");
        assert!(file.replace('\\', "/").ends_with("helper/src/helper.den"));
        assert_eq!((l, col), (1, 1));
    }
}

#[test]
fn check_json_hover_qualifies_std_types_and_method_owners() {
    let dir = temp_dir("hover_std_qual");
    let src = "\
use std.io

fn main() {
    stream := io.stdout()
    _ := stream.write_all(\"hi\")
    r := io.reader(own io.stdin(), 16)
    _ := r
}
";
    let hover = |line: usize, needle: &str| {
        let (l, c) = find_pos(src, line, needle);
        query_hover(dir.path(), "main.den", src, l, c)
    };
    assert_hover_contains(
        &hover(5, "write_all"),
        "std method with owner and qualified error type",
        &[
            "\"code\": \"fn Output.write_all(self, data: []u8) -> Result[void, io.Error]\"",
            "\"package\": \"std.io\"",
        ],
        &[],
    );
    assert_hover_contains(
        &hover(4, "stream :="),
        "local with a stream type of std.io",
        &["\"code\": \"stream: io.Output\""],
        &["\"package\":"],
    );
    assert_hover_contains(
        &hover(6, "r :="),
        "local with std.io.Reader type",
        &["\"code\": \"r: io.Reader\""],
        &["\"package\":"],
    );
    assert_hover_contains(
        &hover(6, "reader("),
        "std free function with qualified param and return types",
        &[
            "\"code\": \"fn reader(own stream: io.Input, cap: int) -> io.Reader\"",
            "\"package\": \"std.io\"",
        ],
        &[],
    );
}

#[test]
fn check_json_hover_prover_facts_and_profile_row() {
    let dir = temp_dir("hover_facts");
    let src = "\
struct Buf {
    filled: int >= 0
    pos: int in 0..=filled
}

fn demo(items: []int, x: int, unconstrained: int, b: Buf) -> int {
    mut acc := 0
    for i in 0..items.len {
        acc = items[i]
    }
    a := x
    mut v := 1
    _ := v
    v = 10
    _ := v
    _ := a
    _ := unconstrained
    _ := b.pos
    return acc
}

fn main() {}
";
    let hover = |line: usize, needle: &str| {
        let (l, c) = find_pos(src, line, needle);
        query_hover(dir.path(), "facts.den", src, l, c)
    };

    // 1. Loop index combines `i >= 0` and `i < items.len` into `i in 0..items.len`.
    assert_hover_contains(
        &hover(9, "i]"),
        "loop index facts",
        &["\"code\": \"i: int\"", "\"facts\": [\"i in 0..items.len\"]"],
        &[],
    );
    // 2. Equality fact (`a == x`), with no always-true `a == a` or `x == x`.
    assert_hover_contains(
        &hover(16, "a"),
        "equality fact",
        &["\"code\": \"a: int\"", "\"facts\": [\"a == x\"]"],
        &["a == a", "x == x", "a <= a"],
    );
    // 3. Reassigned local shows only facts at the hovered point (never stale pre-assignment facts).
    assert_hover_contains(
        &hover(13, "v"),
        "before reassignment",
        &["\"code\": \"mut v: int\"", "\"facts\": [\"v == 1\"]"],
        &["v == 10"],
    );
    assert_hover_contains(
        &hover(15, "v"),
        "after reassignment",
        &["\"code\": \"mut v: int\"", "\"facts\": [\"v == 10\"]"],
        &["v == 1\""],
    );
    // 4. Local with no prover facts shows an empty facts array.
    assert_hover_contains(
        &hover(17, "unconstrained"),
        "no facts",
        &["\"code\": \"unconstrained: int\"", "\"facts\": []"],
        &[],
    );
    // 5. `local.field` combines `b.pos >= 0` and `b.pos <= b.filled` into `b.pos in 0..=b.filled`.
    assert_hover_contains(
        &hover(18, "pos"),
        "local.field facts",
        &[
            "\"code\": \"Buf.pos: int in 0..=filled\"",
            "\"facts\": [\"b.pos in 0..=b.filled\"]",
        ],
        &[],
    );
    // 6. `--profile` prints a `hover` row to stderr while keeping stdout valid JSON.
    let (pl, pc) = find_pos(src, 9, "i]");
    let prof = run_denim_with_stdin(
        dir.path(),
        &[
            "check",
            "--json",
            "--profile",
            "--hover",
            &format!("{pl}:{pc}"),
            "--stdin",
            "facts.den",
        ],
        src,
    );
    assert!(prof.status.success());
    let stdout = String::from_utf8_lossy(&prof.stdout);
    let stderr = String::from_utf8_lossy(&prof.stderr);
    assert!(
        stdout.contains("\"i in 0..items.len\""),
        "stdout:\n{stdout}"
    );
    assert!(
        stderr.contains("hover"),
        "missing `hover` row in profile:\n{stderr}"
    );
}

#[cfg(unix)]
#[test]
fn check_json_definition_and_hover_keep_symlinked_caller_paths() {
    use std::os::unix::fs::symlink;

    let dir = temp_dir("symlink_paths");
    let real = dir.path().join("real");
    let link = dir.path().join("link");

    let dep_dir = real.join("helper");
    fs::create_dir_all(dep_dir.join("src")).unwrap();
    fs::write(
        dep_dir.join("package.toml"),
        "[package]\nname = \"helper\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(dep_dir.join("src/lib.den"), DEF_HELPER_SRC).unwrap();

    let app_dir = real.join("app");
    fs::create_dir_all(app_dir.join("src")).unwrap();
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n\n[deps]\nhelper = { path = \"../helper\" }\n",
    )
    .unwrap();
    let other_src = "fn sibling_val() -> int {\n    return 7\n}\n";
    let main_src =
        "use helper\n\nfn main() {\n    x := sibling_val() + helper.VERSION\n    _ := x\n}\n";
    fs::write(app_dir.join("src/other.den"), other_src).unwrap();
    fs::write(app_dir.join("src/main.den"), main_src).unwrap();
    symlink(&real, &link).unwrap();

    let caller_main = link.join("app/src/main.den");
    let caller_other = link.join("app/src/other.den");
    let caller_dep = link.join("helper/src/lib.den");
    let caller_main_s = caller_main.to_str().unwrap();

    let def_at = |line: usize, needle: &str| {
        let (l, c) = find_pos(main_src, line, needle);
        let out = run_denim_with_stdin(
            dir.path(),
            &[
                "check",
                "--json",
                "--definition",
                &format!("{l}:{c}"),
                "--stdin",
                caller_main_s,
            ],
            main_src,
        );
        assert!(
            out.status.success(),
            "def failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let json = String::from_utf8_lossy(&out.stdout).into_owned();
        parse_def_json(&json).unwrap_or_else(|| panic!("expected def for `{needle}`:\n{json}"))
    };

    for (line, needle, exp_path) in [
        (5, "x", &caller_main),
        (4, "sibling_val", &caller_other),
        (4, "VERSION", &caller_dep),
    ] {
        let (file, _, _, _, _) = def_at(line, needle);
        assert!(
            !file.contains(".."),
            "path for `{needle}` contains `..`: {file}"
        );
        assert_eq!(Path::new(&file), exp_path.as_path(), "path for `{needle}`");
    }

    let (hl, hc) = find_pos(main_src, 4, "sibling_val");
    let h_json = query_hover(dir.path(), caller_main_s, main_src, hl, hc);
    assert_hover_contains(
        &h_json,
        "hover under symlink",
        &["\"code\": \"fn sibling_val() -> int\""],
        &["\"package\":"],
    );
}

#[cfg(unix)]
#[test]
fn non_utf8_args_after_dash_dash_reach_program_without_driver_panic() {
    use std::ffi::OsStr;
    use std::os::unix::ffi::OsStrExt;

    let dir = temp_dir("non_utf8_args");
    let pk = dir.join("envp.den");
    fs::write(
        &pk,
        "\
use std.os
fn main() {
    args := os.args()
    bs := []u8(args[1])
    print(\"{args.len}:{bs.len}:{bs[0]}:{bs[1]}\")
}
",
    )
    .unwrap();
    let bad_arg = OsStr::from_bytes(&[0xff, 0xfe]);
    let out = crate::common::denim_cmd()
        .arg("run")
        .arg(&pk)
        .arg("--")
        .arg(bad_arg)
        .env("DENIM_CACHE_DIR", dir.join("cache"))
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "denim run with non-UTF-8 arg failed:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout), "2:2:255:254\n");

    // Non-UTF-8 unknown command / flag must return clean error, never panic.
    let bad_cmd = crate::common::denim_cmd().arg(bad_arg).output().unwrap();
    assert!(!bad_cmd.status.success());
    let bad_stderr = String::from_utf8_lossy(&bad_cmd.stderr);
    assert!(
        !bad_stderr.contains("panicked"),
        "driver panicked on non-UTF-8 arg:\n{bad_stderr}"
    );
}

#[test]
fn round4_command_edges_stdin_outline_and_reproducible_binary() {
    let dir = temp_dir("round4_edges");
    let pkg = dir.join("app");
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::write(
        pkg.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        pkg.join("src/helper.den"),
        "pub fn greet(\n    x: int,\n    y: int,\n) -> int {\n    return x + y\n}\nfn unused_fn() -> int { return 1 }\n",
    )
    .unwrap();
    fs::write(
        pkg.join("src/main.den"),
        "fn main() {\n    print(\"{greet(2, 3)}\")\n}\ntest \"ok\" { assert(greet(1, 2) == 3) }\n",
    )
    .unwrap();

    // 1. `--emit-c` outside `c/` does not break later builds, and two builds give identical bytes.
    fs::create_dir_all(dir.join("r1")).unwrap();
    fs::create_dir_all(dir.join("r2")).unwrap();
    let bin1 = dir.join("r1/app");
    let bin2 = dir.join("r2/app");
    let b1 = crate::common::denim_cmd()
        .current_dir(&pkg)
        .args(["build", "--emit-c", "c1.c", "-o", bin1.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        b1.status.success(),
        "first build --emit-c failed:\n{}",
        String::from_utf8_lossy(&b1.stderr)
    );
    let b2 = crate::common::denim_cmd()
        .current_dir(&pkg)
        .args(["build", "-o", bin2.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        b2.status.success(),
        "second build after --emit-c failed:\n{}",
        String::from_utf8_lossy(&b2.stderr)
    );
    assert_eq!(
        fs::read(&bin1).unwrap(),
        fs::read(&bin2).unwrap(),
        "identical sources must produce identical binary bytes"
    );

    // 2. Explicit subdir (`app/src` and `.` in `src/`) ascends to package root.
    let run_sub = crate::common::denim_cmd()
        .current_dir(&dir)
        .env("DENIM_CACHE_DIR", dir.join("cache"))
        .args(["run", "app/src"])
        .output()
        .unwrap();
    assert!(
        run_sub.status.success(),
        "denim run app/src failed:\n{}",
        String::from_utf8_lossy(&run_sub.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run_sub.stdout), "5\n");

    // 3. `denim run` shows hints on both cold and cached runs, and `denim run src/helper.den` names package.
    let run_helper = crate::common::denim_cmd()
        .current_dir(&pkg)
        .env("DENIM_CACHE_DIR", dir.join("cache"))
        .args(["run", "src/helper.den"])
        .output()
        .unwrap();
    assert!(run_helper.status.success());
    let helper_err = String::from_utf8_lossy(&run_helper.stderr);
    assert!(
        helper_err.contains("belongs to package `app`")
            && helper_err.contains("unused function `unused_fn`"),
        "expected package note and cached hint:\n{helper_err}"
    );
    let run_cached = crate::common::denim_cmd()
        .current_dir(&pkg)
        .env("DENIM_CACHE_DIR", dir.join("cache"))
        .args(["run", "."])
        .output()
        .unwrap();
    assert!(run_cached.status.success());
    let cached_err = String::from_utf8_lossy(&run_cached.stderr);
    assert!(
        cached_err.contains("unused function `unused_fn`"),
        "expected cached run to still show hints:\n{cached_err}"
    );
}

#[test]
fn round4_test_filter_empty_new_report_line_and_stdin_outline() {
    let dir = temp_dir("round4_cli_misc");
    let pkg = dir.join("app");
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::write(
        pkg.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        pkg.join("src/helper.den"),
        "pub fn greet(x: int, y: int) -> int {\n    return x + y\n}\n",
    )
    .unwrap();
    fs::write(
        pkg.join("src/main.den"),
        "fn main() { print(\"{greet(2, 3)}\") }\ntest \"ok\" { assert(greet(1, 2) == 3) }\n",
    )
    .unwrap();

    // 4. `denim test nosuchfilter` exits 1.
    let bad_test = crate::common::denim_cmd()
        .current_dir(&pkg)
        .args(["test", "nosuchfilter"])
        .output()
        .unwrap();
    assert_eq!(bad_test.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&bad_test.stdout).contains("0 tests matched `nosuchfilter`"));

    // 5. `denim new ""` is refused.
    let empty_new = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["new", ""])
        .output()
        .unwrap();
    assert!(!empty_new.status.success());

    // 6. `denim report file:line` works without column.
    let rep = crate::common::denim_cmd()
        .current_dir(&pkg)
        .args(["report", "src/helper.den:2"])
        .output()
        .unwrap();
    assert!(
        rep.status.success(),
        "denim report file:line failed:\n{}",
        String::from_utf8_lossy(&rep.stderr)
    );
    assert!(String::from_utf8_lossy(&rep.stdout).contains("overflow"));

    // 7. `denim check --stdin` works without dummy path and outline has whole multi-line signature.
    let stdin_chk = run_denim_with_stdin(
        &dir,
        &["check", "--json", "--stdin"],
        "pub fn multi(\n    a: int,\n    b: int,\n) -> int {\n    return a + b\n}\nfn main() { print(\"{multi(1, 2)}\") }\n",
    );
    assert!(
        stdin_chk.status.success(),
        "check --stdin without path failed:\n{}",
        String::from_utf8_lossy(&stdin_chk.stderr)
    );
    let stdin_json = String::from_utf8_lossy(&stdin_chk.stdout);
    assert!(
        stdin_json.contains("\"signature\": \"pub fn multi(a: int, b: int,) -> int\""),
        "expected full multi-line signature in outline:\n{stdin_json}"
    );
}

#[test]
fn check_json_package_level_errors_emit_json_on_stdout() {
    let dir = temp_dir("check_json_pkg_errors");

    // 1. Misplaced file outside `src/` (repro: `walker/pathprobe.den`), via both folder and `--stdin` on `src/main.den`.
    let walker = dir.join("walker");
    fs::create_dir_all(walker.join("src")).unwrap();
    fs::write(
        walker.join("package.toml"),
        "[package]\nname = \"walker\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(walker.join("src/main.den"), "fn main() {}\n").unwrap();
    fs::write(walker.join("pathprobe.den"), "fn main() {}\n").unwrap();

    let misplaced_dir = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "--json", "walker"])
        .output()
        .unwrap();
    assert_eq!(misplaced_dir.status.code(), Some(1));
    assert!(
        misplaced_dir.stderr.is_empty(),
        "expected empty stderr on --json:\n{}",
        String::from_utf8_lossy(&misplaced_dir.stderr)
    );
    let m_json = String::from_utf8_lossy(&misplaced_dir.stdout);
    assert!(
        m_json.contains("\"version\": 1")
            && m_json.contains("\"file\": \"walker/pathprobe.den\"")
            && m_json.contains("\"line\": 1")
            && m_json.contains("belongs in `src/`")
            && m_json.contains("\"text\": \"move it to walker/src/pathprobe.den\""),
        "unexpected misplaced-file JSON:\n{m_json}"
    );

    let misplaced_stdin = run_denim_with_stdin(
        &dir,
        &["check", "--json", "--stdin", "walker/src/main.den"],
        "fn main() {}\n",
    );
    assert_eq!(misplaced_stdin.status.code(), Some(1));
    assert!(
        misplaced_stdin.stderr.is_empty(),
        "expected empty stderr on --json --stdin:\n{}",
        String::from_utf8_lossy(&misplaced_stdin.stderr)
    );
    let ms_json = String::from_utf8_lossy(&misplaced_stdin.stdout);
    assert!(
        ms_json.contains("\"file\": \"walker/pathprobe.den\"")
            && ms_json.contains("belongs in `src/`")
            && ms_json.contains("\"text\": \"move it to walker/src/pathprobe.den\""),
        "unexpected misplaced-file --stdin JSON:\n{ms_json}"
    );

    // 2. Bad `package.toml` (invalid `[checks]` value with exact line and code fix).
    let bad_toml = dir.join("bad_toml");
    fs::create_dir_all(bad_toml.join("src")).unwrap();
    fs::write(
        bad_toml.join("package.toml"),
        "[package]\nname = \"bad_toml\"\nversion = \"0.1.0\"\n[checks]\nunproved = \"warn\"\n",
    )
    .unwrap();
    fs::write(bad_toml.join("src/main.den"), "fn main() {}\n").unwrap();

    let toml_out = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "--json", "bad_toml"])
        .output()
        .unwrap();
    assert_eq!(toml_out.status.code(), Some(1));
    assert!(
        toml_out.stderr.is_empty(),
        "expected empty stderr on bad package.toml --json:\n{}",
        String::from_utf8_lossy(&toml_out.stderr)
    );
    let t_json = String::from_utf8_lossy(&toml_out.stdout);
    assert!(
        t_json.contains("\"file\": \"bad_toml/package.toml\"")
            && t_json.contains("\"line\": 5")
            && t_json.contains("[checks].unproved")
            && t_json.contains("\"text\": \"unproved = \\\"error\\\"\""),
        "unexpected bad package.toml JSON:\n{t_json}"
    );
}

#[test]
fn check_json_missing_dep_no_package_and_stale_lock_emit_json_on_stdout() {
    let dir = temp_dir("check_json_pkg_errors_2");

    // 3. Missing dependency (nonexistent path + existing dir without `package.toml`).
    let missing_dep = dir.join("missing_dep");
    fs::create_dir_all(missing_dep.join("src")).unwrap();
    fs::write(
        missing_dep.join("package.toml"),
        "[package]\nname = \"missing_dep\"\nversion = \"0.1.0\"\n[deps]\nhelper = { path = \"../nope\" }\n",
    )
    .unwrap();
    fs::write(missing_dep.join("src/main.den"), "fn main() {}\n").unwrap();

    let dep_out = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "--json", "missing_dep"])
        .output()
        .unwrap();
    assert_eq!(dep_out.status.code(), Some(1));
    assert!(
        dep_out.stderr.is_empty(),
        "expected empty stderr on missing dep --json:\n{}",
        String::from_utf8_lossy(&dep_out.stderr)
    );
    let d_json = String::from_utf8_lossy(&dep_out.stdout);
    assert!(
        d_json.contains("\"file\": \"missing_dep/package.toml\"")
            && d_json.contains("\"line\": 5")
            && d_json.contains("does not exist or is not a directory")
            && d_json.contains("\"text\": \"helper = { path = \\\"../helper\\\" }\""),
        "unexpected missing-dep JSON:\n{d_json}"
    );

    let empty_dep = dir.join("empty_dep");
    fs::create_dir_all(&empty_dep).unwrap();
    fs::write(
        missing_dep.join("package.toml"),
        "[package]\nname = \"missing_dep\"\nversion = \"0.1.0\"\n[deps]\nhelper = { path = \"../empty_dep\" }\n",
    )
    .unwrap();
    let dep_notoml = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "--json", "missing_dep"])
        .output()
        .unwrap();
    assert_eq!(dep_notoml.status.code(), Some(1));
    assert!(dep_notoml.stderr.is_empty());
    let dn_json = String::from_utf8_lossy(&dep_notoml.stdout);
    assert!(
        dn_json.contains("\"file\": \"missing_dep/package.toml\"")
            && dn_json.contains("\"line\": 5")
            && dn_json.contains("has no `package.toml`"),
        "unexpected dep-without-manifest JSON:\n{dn_json}"
    );
}

#[test]
fn check_json_no_package_and_stale_lock_emit_json_on_stdout() {
    let dir = temp_dir("check_json_pkg_errors_3");

    // 4. No package found (no path in empty cwd, and explicit empty folder).
    let no_pkg_dir = dir.join("empty_dir");
    fs::create_dir_all(&no_pkg_dir).unwrap();
    let nopkg_cwd = crate::common::denim_cmd()
        .current_dir(&no_pkg_dir)
        .args(["check", "--json"])
        .output()
        .unwrap();
    assert_eq!(nopkg_cwd.status.code(), Some(1));
    assert!(
        nopkg_cwd.stderr.is_empty(),
        "expected empty stderr on no-package --json:\n{}",
        String::from_utf8_lossy(&nopkg_cwd.stderr)
    );
    let np_json = String::from_utf8_lossy(&nopkg_cwd.stdout);
    assert!(
        np_json.contains("\"file\": \"package.toml\"")
            && np_json.contains("\"line\": 1")
            && np_json.contains("no `package.toml` found")
            && np_json.contains("\"text\": \"denim new <name>\""),
        "unexpected no-package JSON:\n{np_json}"
    );

    let nopkg_arg = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "--json", "empty_dir"])
        .output()
        .unwrap();
    assert_eq!(nopkg_arg.status.code(), Some(1));
    assert!(nopkg_arg.stderr.is_empty());
    let npa_json = String::from_utf8_lossy(&nopkg_arg.stdout);
    assert!(
        npa_json.contains("\"file\": \"empty_dir/package.toml\"")
            && npa_json.contains("\"line\": 1")
            && npa_json.contains("no `package.toml` found"),
        "unexpected explicit empty-dir JSON:\n{npa_json}"
    );

    // 5. Stale `package.lock` also emits JSON on stdout with `denim update` in `fixes`.
    let lock_pkg = dir.join("stale_lock");
    fs::create_dir_all(lock_pkg.join("src")).unwrap();
    fs::write(
        lock_pkg.join("package.toml"),
        "[package]\nname = \"stale_lock\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(lock_pkg.join("src/main.den"), "fn main() {}\n").unwrap();
    fs::write(
        lock_pkg.join("package.lock"),
        "[[package]]\nname = \"other\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    let lock_out = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "--json", "stale_lock"])
        .output()
        .unwrap();
    assert_eq!(lock_out.status.code(), Some(1));
    assert!(lock_out.stderr.is_empty());
    let lk_json = String::from_utf8_lossy(&lock_out.stdout);
    assert!(
        lk_json.contains("\"file\": \"stale_lock/package.lock\"")
            && lk_json.contains("\"line\": 1")
            && lk_json.contains(
                "\"message\": \"does not match `package.toml` (missing package `stale_lock`)\""
            )
            && lk_json.contains("\"text\": \"denim update\""),
        "unexpected stale-lock JSON:\n{lk_json}"
    );
}

#[test]
fn check_json_and_text_unparsable_lockfile_share_full_message_and_fix() {
    let dir = temp_dir("check_unparsable_lock");
    let pkg = dir.join("bad_lock");
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::write(
        pkg.join("package.toml"),
        "[package]\nname = \"bad_lock\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(pkg.join("src/main.den"), "fn main() {}\n").unwrap();
    fs::write(
        pkg.join("package.lock"),
        "\
toolchain = \"denim 0.0.0\"

[[package]]
name = \"bad_lock\"
version = \"0.1.0\"
hash = \"fnv1a:00000000000000000000000000000000\"
caps = []

bad = [oops]
",
    )
    .unwrap();

    let json_out = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "--json", "bad_lock"])
        .output()
        .unwrap();
    assert_eq!(json_out.status.code(), Some(1));
    assert!(
        json_out.stderr.is_empty(),
        "expected empty stderr on unparsable-lock --json:\n{}",
        String::from_utf8_lossy(&json_out.stderr)
    );
    let json_text = String::from_utf8_lossy(&json_out.stdout);
    assert!(
        json_text.contains("\"file\": \"bad_lock/package.lock\"")
            && json_text.contains("\"line\": 9")
            && json_text.contains("\"end_line\": 9")
            && json_text.contains("\"message\": \"not a valid lockfile\"")
            && json_text.contains("\"text\": \"denim update\""),
        "unexpected unparsable-lock JSON:\n{json_text}"
    );

    let text_out = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "bad_lock"])
        .output()
        .unwrap();
    assert_eq!(text_out.status.code(), Some(1));
    assert!(text_out.stdout.is_empty());
    let stderr = String::from_utf8_lossy(&text_out.stderr);
    assert_eq!(
        stderr, "bad_lock/package.lock:9: not a valid lockfile\n  fix │ denim update\n",
        "plain-text lockfile error must show file:line, message, and fix line"
    );
}

fn emit_single_file_c_for_fmt(file_name: &str, source: &str) -> String {
    let checked = denim_sema::check(source);
    assert!(
        checked.errors.is_empty(),
        "{file_name}: sema failed after fmt: {:?}",
        checked.errors
    );
    let mut mir = denim_mir::lower(file_name, source, &checked.module);
    denim_lower::insert_drops(&mut mir);
    let check_errs = denim_check::check_module(source, &mut mir);
    assert!(
        check_errs.is_empty(),
        "{file_name}: check failed after fmt: {check_errs:?}"
    );
    let (_, cert) = denim_prove::prove_module_with_cert(&mut mir);
    let cert_report = denim_certify::certify_module(&mut mir, &cert);
    assert_eq!(
        cert_report.rejected_checks, 0,
        "{file_name}: certify failed"
    );
    denim_lower::lower_module(&mut mir, denim_lower::LowerOptions::default());
    denim_cgen::emit_c(&mir)
}

fn copy_pkg_dir_for_fmt(src: &Path, dst: &Path) {
    fs::create_dir_all(dst).unwrap();
    for entry in fs::read_dir(src).unwrap() {
        let entry = entry.unwrap();
        let name = entry.file_name();
        if name == "out" || name == ".git" {
            continue;
        }
        let from = entry.path();
        let to = dst.join(&name);
        if from.is_dir() {
            copy_pkg_dir_for_fmt(&from, &to);
        } else {
            fs::copy(&from, &to).unwrap();
        }
    }
}

fn verify_pkg_fmt_idempotent_and_same_c(pkg_dir: &Path, label: &str) {
    let dir = temp_dir(&format!("fmt-pkg-{label}"));
    let copy = dir.join("pkg");
    copy_pkg_dir_for_fmt(pkg_dir, &copy);

    let try_emit_c = |out_c: &Path, out_bin: &Path| -> Result<String, String> {
        let out = crate::common::denim_cmd()
            .current_dir(&copy)
            .args([
                "build",
                "--emit-c",
                out_c.to_str().unwrap(),
                "-o",
                out_bin.to_str().unwrap(),
            ])
            .output()
            .unwrap();
        if out.status.success() {
            Ok(fs::read_to_string(out_c).unwrap())
        } else {
            Err(String::from_utf8_lossy(&out.stderr).into_owned())
        }
    };

    let mut pk_files = Vec::new();
    let mut stack = vec![copy.clone()];
    while let Some(d) = stack.pop() {
        for entry in fs::read_dir(&d).unwrap() {
            let p = entry.unwrap().path();
            if p.is_dir() {
                stack.push(p);
            } else if p.extension().and_then(|s| s.to_str()) == Some("den") {
                pk_files.push(p);
            }
        }
    }
    pk_files.sort();
    assert!(!pk_files.is_empty(), "{label}: no .den files found");

    let mut changed = Vec::new();
    for pk in &pk_files {
        let src = fs::read_to_string(pk).unwrap();
        let fmt1 = denim_syntax::format_source(&src)
            .unwrap_or_else(|e| panic!("{label}: {}: fmt1 failed: {e:?}", pk.display()));
        let fmt2 = denim_syntax::format_source(&fmt1)
            .unwrap_or_else(|e| panic!("{label}: {}: fmt2 failed: {e:?}", pk.display()));
        assert_eq!(fmt2, fmt1, "{label}: {}: fmt not idempotent", pk.display());
        if fmt1 != src {
            changed.push((pk.clone(), fmt1));
        }
    }
    if changed.is_empty() {
        return;
    }

    let before = try_emit_c(&dir.join("before.c"), &dir.join("before_bin"));
    for (pk, fmt1) in &changed {
        fs::write(pk, fmt1).unwrap();
    }
    let after = try_emit_c(&dir.join("after.c"), &dir.join("after_bin"));
    match (before, after) {
        (Ok(c_before), Ok(c_after)) => {
            assert_eq!(c_after, c_before, "{label}: emitted C changed after fmt");
        }
        (Ok(_), Err(err)) => panic!("{label}: fmt broke previously building package:\n{err}"),
        (Err(_), Ok(_)) => panic!("{label}: fmt unexpectedly changed build status"),
        (Err(e_before), Err(e_after)) => {
            assert_eq!(
                e_after.lines().count(),
                e_before.lines().count(),
                "{label}: diagnostics changed after fmt"
            );
        }
    }
}

#[test]
fn fmt_corpus_ports_and_lsp_idempotent_with_identical_c() {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut single_files: Vec<PathBuf> = fs::read_dir(manifest_dir.join("../../tests/run"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("den"))
        .collect();
    for port_dir in ["../../tests/ports/jsmn", "../../tests/ports/puff"] {
        for entry in fs::read_dir(manifest_dir.join(port_dir)).unwrap() {
            let p = entry.unwrap().path();
            if p.extension().and_then(|s| s.to_str()) == Some("den") {
                single_files.push(p);
            }
        }
    }
    single_files.sort();
    assert!(!single_files.is_empty());

    let failures = crate::common::run_in_parallel(&single_files, |path, failures| {
        let fname = path.file_name().unwrap().to_str().unwrap();
        let src = fs::read_to_string(path).unwrap();
        let fmt1 = match denim_syntax::format_source(&src) {
            Ok(s) => s,
            Err(e) => {
                failures.push(format!("{fname}: fmt1 failed: {e:?}"));
                return;
            }
        };
        let fmt2 = match denim_syntax::format_source(&fmt1) {
            Ok(s) => s,
            Err(e) => {
                failures.push(format!("{fname}: fmt2 failed: {e:?}"));
                return;
            }
        };
        if fmt2 != fmt1 {
            failures.push(format!("{fname}: fmt not idempotent"));
            return;
        }
        if fmt1 != src {
            let c_before = emit_single_file_c_for_fmt(fname, &src);
            let c_after = emit_single_file_c_for_fmt(fname, &fmt1);
            if c_after != c_before {
                failures.push(format!("{fname}: emitted C changed after fmt"));
            }
        }
    });
    assert!(
        failures.is_empty(),
        "{} of {} fmt corpus checks failed:\n\n{}",
        failures.len(),
        single_files.len(),
        failures.join("\n\n")
    );

    let lsp_dir = manifest_dir.join("../../../editor/lsp");
    if lsp_dir.is_dir() {
        verify_pkg_fmt_idempotent_and_same_c(&lsp_dir, "editor_lsp");
    }
}

#[test]
fn denim_fmt_check_lists_unformatted_files_and_exits_one() {
    let dir = temp_dir("fmt-check-flag");
    let sub = dir.join("sub");
    fs::create_dir_all(&sub).unwrap();
    let clean = dir.join("clean.den");
    let messy = sub.join("messy.den");
    let clean_src = "fn main() {\n    print(\"ok\")\n}\n";
    let messy_src = "fn main(){\nprint(\"hi\")\n}\n";
    fs::write(&clean, clean_src).unwrap();
    fs::write(&messy, messy_src).unwrap();

    // --check lists only unformatted files, exits 1, and does not edit disk.
    let chk = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["fmt", "--check", "."])
        .output()
        .unwrap();
    assert_eq!(chk.status.code(), Some(1));
    let stdout = String::from_utf8_lossy(&chk.stdout);
    assert!(
        stdout.contains("sub/messy.den") && !stdout.contains("clean.den"),
        "expected only sub/messy.den listed, got:\n{stdout}"
    );
    assert_eq!(fs::read_to_string(&messy).unwrap(), messy_src);

    // Combining --check and --stdin is a CLI usage error (exit 2).
    let bad = crate::common::denim_cmd()
        .args(["fmt", "--check", "--stdin"])
        .output()
        .unwrap();
    assert_eq!(bad.status.code(), Some(2));

    // Formatting in place makes --check exit 0 with empty output.
    let fmt = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["fmt", "."])
        .output()
        .unwrap();
    assert!(fmt.status.success());
    let chk_ok = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["fmt", "--check", "."])
        .output()
        .unwrap();
    assert!(chk_ok.status.success());
    assert!(chk_ok.stdout.is_empty());
}

fn make_verbose_sample_pkg(name: &str) -> (crate::common::TestDir, PathBuf) {
    let dir = temp_dir(name);
    let pkg = dir.join("hello");
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::write(
        pkg.join("package.toml"),
        "[package]\nname = \"hello\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        pkg.join("src/util.den"),
        concat!(
            "pub struct Pair {\n",
            "    pub a: int,\n",
            "    pub b: int,\n",
            "}\n",
            "pub fn safe_div(p: Pair) -> int {\n",
            "    return p.a / p.b\n",
            "}\n",
        ),
    )
    .unwrap();
    fs::write(
        pkg.join("src/main.den"),
        concat!(
            "fn main() {\n",
            "    p := Pair { a: 10, b: 2 }\n",
            "    print(\"{safe_div(p)}\")\n",
            "}\n",
            "test \"one\" {\n",
            "    assert(safe_div(Pair { a: 6, b: 2 }) == 3)\n",
            "}\n",
            "test \"two\" {\n",
            "    assert(safe_div(Pair { a: 8, b: 4 }) == 2)\n",
            "}\n",
        ),
    )
    .unwrap();
    (dir, pkg)
}

fn assert_verbose_common(stderr: &str, cmd: &str) {
    assert!(
        !stderr.contains('\x1b'),
        "{cmd} -v piped must emit no ANSI:\n{stderr}"
    );
    assert!(
        stderr.contains("  read      2 files in 1 package, "),
        "{cmd} -v missing read stage:\n{stderr}"
    );
    assert!(
        stderr.contains("  checked   ") && stderr.contains(" functions, "),
        "{cmd} -v missing checked stage:\n{stderr}"
    );
    assert!(
        stderr.contains("  lowered   ") && stderr.contains(" function"),
        "{cmd} -v missing lowered stage:\n{stderr}"
    );
    assert!(
        stderr.contains("  verified  lending in "),
        "{cmd} -v missing verified stage:\n{stderr}"
    );
    assert!(
        stderr.contains("  proved    ") && stderr.contains(" kept at runtime"),
        "{cmd} -v missing proved stage:\n{stderr}"
    );
}

#[test]
fn verbose_flag_on_check_report_and_build_preserves_stdout_and_help() {
    // Help overview and all five command pages document -v, --verbose.
    let overview = crate::common::denim_cmd().arg("help").output().unwrap();
    assert!(String::from_utf8_lossy(&overview.stdout).contains("-v, --verbose"));
    for cmd in ["build", "check", "report", "run", "test"] {
        let page = crate::common::denim_cmd()
            .args(["help", cmd])
            .output()
            .unwrap();
        assert!(
            String::from_utf8_lossy(&page.stdout).contains("-v, --verbose"),
            "missing -v, --verbose on `denim help {cmd}`"
        );
    }

    let (_dir, pkg) = make_verbose_sample_pkg("verbose-crb");

    // 1. denim check / check -v: single closing line on stdout, stages + blank line on stderr.
    let chk = crate::common::denim_cmd()
        .current_dir(&pkg)
        .arg("check")
        .output()
        .unwrap();
    let chk_v = crate::common::denim_cmd()
        .current_dir(&pkg)
        .args(["check", "-v"])
        .output()
        .unwrap();
    assert!(chk.status.success() && chk_v.status.success());
    assert_eq!(chk.stdout, chk_v.stdout, "check stdout must be unchanged");
    let chk_err = String::from_utf8_lossy(&chk_v.stderr);
    assert_verbose_common(&chk_err, "check");
    assert!(!chk_err.contains("  wrote     ") && !chk_err.contains("  compiled  "));
    assert!(
        !chk_err.contains("hello: no errors"),
        "extra closing line:\n{chk_err}"
    );
    assert!(
        chk_err.ends_with("\n\n"),
        "expected blank line before closing:\n{chk_err}"
    );

    // 2. denim report / report --verbose
    let rep = crate::common::denim_cmd()
        .current_dir(&pkg)
        .arg("report")
        .output()
        .unwrap();
    let rep_v = crate::common::denim_cmd()
        .current_dir(&pkg)
        .args(["report", "--verbose"])
        .output()
        .unwrap();
    assert!(rep.status.success() && rep_v.status.success());
    assert_eq!(rep.stdout, rep_v.stdout, "report stdout must be unchanged");
    let rep_err = String::from_utf8_lossy(&rep_v.stderr);
    assert_verbose_common(&rep_err, "report");
    assert!(
        rep_err.contains("  listed    ")
            && (rep_err.contains("that run at runtime")
                || rep_err.contains("that runs at runtime")),
        "got:\n{rep_err}"
    );
    assert!(
        !rep_err.contains("hello: "),
        "report -v must not add extra closing line:\n{rep_err}"
    );

    // 3. denim build / build -v: keeps C and objects under out/build/, no extra closing line.
    let bld = crate::common::denim_cmd()
        .current_dir(&pkg)
        .arg("build")
        .output()
        .unwrap();
    let bld_v = crate::common::denim_cmd()
        .current_dir(&pkg)
        .args(["build", "-v"])
        .output()
        .unwrap();
    assert!(bld.status.success() && bld_v.status.success());
    assert_eq!(bld.stdout, bld_v.stdout, "build stdout must be unchanged");
    let bld_err = String::from_utf8_lossy(&bld_v.stderr);
    assert_verbose_common(&bld_err, "build");
    assert!(
        bld_err.contains("  wrote     out/release/build/hello.c\n"),
        "got:\n{bld_err}"
    );
    assert!(pkg.join("out/release/build/hello.c").is_file());
    assert!(bld_err.contains("  compiled  clang ") && !bld_err.contains(" && "));
    assert!(
        !bld_err.contains("hello: built "),
        "build -v must not add extra closing line:\n{bld_err}"
    );
    assert!(
        bld_err.ends_with("\n\n"),
        "expected blank line before closing:\n{bld_err}"
    );
}

#[test]
fn verbose_flag_on_run_and_test_preserves_stdout_and_shows_cache_reuse() {
    let (_dir, pkg) = make_verbose_sample_pkg("verbose-rt");
    let cache_plain = pkg.parent().unwrap().join("cache-plain");
    let cache_verb = pkg.parent().unwrap().join("cache-verb");

    // 4. denim run / run -v (cold build keeps C in cache, cached reuse prints `reused`).
    let run_plain = crate::common::denim_cmd()
        .current_dir(&pkg)
        .env("DENIM_CACHE_DIR", &cache_plain)
        .arg("run")
        .output()
        .unwrap();
    let run_cold = crate::common::denim_cmd()
        .current_dir(&pkg)
        .env("DENIM_CACHE_DIR", &cache_verb)
        .args(["run", "-v"])
        .output()
        .unwrap();
    assert!(run_plain.status.success() && run_cold.status.success());
    assert_eq!(
        run_plain.stdout, run_cold.stdout,
        "run stdout must be unchanged"
    );
    let cold_err = String::from_utf8_lossy(&run_cold.stderr);
    assert_verbose_common(&cold_err, "run");
    assert!(cold_err.contains("  wrote     ") && cold_err.contains("  compiled  clang "));
    assert!(!cold_err.contains(" && "));
    assert!(cold_err.contains("  ran       ") && cold_err.contains(", exit 0\n"));
    assert!(
        !cold_err.contains("hello: exit 0"),
        "run -v must not add extra closing line:\n{cold_err}"
    );

    let run_cached = crate::common::denim_cmd()
        .current_dir(&pkg)
        .env("DENIM_CACHE_DIR", &cache_verb)
        .args(["run", "--verbose"])
        .output()
        .unwrap();
    assert!(run_cached.status.success());
    assert_eq!(run_plain.stdout, run_cached.stdout);
    let cached_err = String::from_utf8_lossy(&run_cached.stderr);
    assert!(!cached_err.contains('\x1b'));
    assert!(cached_err.contains("  read      2 files in 1 package, "));
    assert!(
        cached_err.contains("  reused    cached build, sources unchanged\n"),
        "expected cache-hit line:\n{cached_err}"
    );
    assert!(
        !cached_err.contains("  checked   ")
            && !cached_err.contains("  verified  ")
            && !cached_err.contains("  proved    ")
            && !cached_err.contains("  wrote     ")
            && !cached_err.contains("  compiled  "),
        "cached run must not print skipped build stages:\n{cached_err}"
    );
    assert!(cached_err.contains("  ran       ") && cached_err.contains(", exit 0\n"));
    assert!(!cached_err.contains("hello: exit 0"));

    // 5. denim test / test -v
    let tst = crate::common::denim_cmd()
        .current_dir(&pkg)
        .arg("test")
        .output()
        .unwrap();
    let tst_v = crate::common::denim_cmd()
        .current_dir(&pkg)
        .args(["test", "-v"])
        .output()
        .unwrap();
    assert!(tst.status.success() && tst_v.status.success());
    assert_eq!(tst.stdout, tst_v.stdout, "test stdout must be unchanged");
    let tst_err = String::from_utf8_lossy(&tst_v.stderr);
    assert_verbose_common(&tst_err, "test");
    assert!(
        tst_err.contains("  wrote     out/debug/build/hello-tests.c\n"),
        "got:\n{tst_err}"
    );
    assert!(pkg.join("out/debug/build/hello-tests.c").is_file());
    assert!(tst_err.contains("  compiled  clang ") && !tst_err.contains(" && "));
    assert!(
        tst_err.contains("  ran       2 tests, 2 passed\n"),
        "got:\n{tst_err}"
    );
    assert!(
        !tst_err.contains("hello: 2 passed"),
        "test -v must not add extra closing line:\n{tst_err}"
    );
}

#[test]
fn verbose_compiled_commands_reproduce_identical_binary_from_package_dir() {
    let (_dir, pkg) = make_verbose_sample_pkg("verbose-repro");
    let built = crate::common::denim_cmd()
        .current_dir(&pkg)
        .args(["build", "-v"])
        .output()
        .unwrap();
    assert!(
        built.status.success(),
        "denim build -v failed:\n{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let bin_path = pkg.join(if cfg!(windows) {
        "out/release/hello.exe"
    } else {
        "out/release/hello"
    });
    let original_bytes = fs::read(&bin_path).expect("read original binary");

    let stderr = String::from_utf8_lossy(&built.stderr);
    let cmds: Vec<&str> = stderr
        .lines()
        .filter_map(|line| line.strip_prefix("  compiled  "))
        .collect();
    assert!(!cmds.is_empty(), "expected compiled lines:\n{stderr}");
    for cmd in &cmds {
        assert!(
            !cmd.contains(" && "),
            "compiled line must be one command: {cmd}"
        );
    }

    fs::remove_file(&bin_path).unwrap();
    let _ = fs::remove_file(pkg.join("out/release/build/hello.o"));
    for cmd in &cmds {
        let status = if cfg!(windows) {
            Command::new("cmd")
                .args(["/C", cmd])
                .current_dir(&pkg)
                .status()
        } else {
            Command::new("sh")
                .args(["-c", cmd])
                .current_dir(&pkg)
                .status()
        }
        .expect("run compiled command");
        assert!(status.success(), "pasted command failed: {cmd}");
    }

    let rebuilt_bytes = fs::read(&bin_path).expect("read rebuilt binary");
    assert_eq!(
        rebuilt_bytes, original_bytes,
        "pasting printed compiled lines from package dir must reproduce identical binary bytes"
    );
}

#[test]
fn verbose_flag_on_failing_package_lists_completed_stages_before_diagnostics() {
    let dir = temp_dir("verbose-fail");
    let pkg = dir.join("broken");
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::write(
        pkg.join("package.toml"),
        "[package]\nname = \"broken\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        pkg.join("src/main.den"),
        "fn bad() -> int {\n    return \"not an int\"\n}\nfn main() {\n    print(\"{bad()}\")\n}\n",
    )
    .unwrap();

    let out = crate::common::denim_cmd()
        .current_dir(&pkg)
        .args(["build", "-v"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1));
    assert!(out.stdout.is_empty());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        !stderr.contains('\x1b'),
        "piped failure must emit no ANSI:\n{stderr}"
    );

    let read_pos = stderr.find("  read      1 file in 1 package, ");
    let checked_pos = stderr.find("  checked   ");
    let diag_pos = stderr.find("src/main.den:2:");
    let closing_pos = stderr.find("broken: 1 error, not built");
    assert!(
        read_pos.is_some() && checked_pos.is_some() && diag_pos.is_some() && closing_pos.is_some(),
        "expected read, checked, error diagnostic, and closing line:\n{stderr}"
    );
    assert!(read_pos < checked_pos && checked_pos < diag_pos && diag_pos < closing_pos);
    assert!(
        !stderr.contains("  verified  ")
            && !stderr.contains("  proved    ")
            && !stderr.contains("  wrote     ")
            && !stderr.contains("  compiled  "),
        "stages that did not run must not print:\n{stderr}"
    );
}

fn assert_profile_rows(stderr: &str, cmd: &str, expected: &[&str], forbidden: &[&str]) {
    assert!(
        !stderr.contains('\x1b'),
        "{cmd} --profile piped must emit no ANSI:\n{stderr}"
    );
    assert!(
        stderr.contains(" compiling\n"),
        "{cmd} --profile missing compile total:\n{stderr}"
    );
    for stage in expected {
        let prefix = format!("  {stage:<8}  ");
        assert!(
            stderr.contains(&prefix),
            "{cmd} --profile missing `{stage}` row:\n{stderr}"
        );
    }
    for stage in forbidden {
        let prefix = format!("  {stage:<8}  ");
        assert!(
            !stderr.contains(&prefix),
            "{cmd} --profile should not include `{stage}` row:\n{stderr}"
        );
    }
}

#[test]
fn profile_flag_on_check_report_and_build_preserves_stdout_and_combines_with_verbose() {
    let overview = crate::common::denim_cmd().arg("help").output().unwrap();
    assert!(String::from_utf8_lossy(&overview.stdout).contains("--profile"));
    for cmd in ["build", "check", "report", "run", "test"] {
        let page = crate::common::denim_cmd()
            .args(["help", cmd])
            .output()
            .unwrap();
        assert!(
            String::from_utf8_lossy(&page.stdout).contains("--profile"),
            "missing --profile on `denim help {cmd}`"
        );
    }

    let (_dir, pkg) = make_verbose_sample_pkg("profile-crb");
    let cold_proof_dir = pkg.parent().unwrap().join("proof-cold");

    // 1. check --profile (cold proof cache)
    let chk = crate::common::denim_cmd()
        .current_dir(&pkg)
        .env(
            "DENIM_PROOF_STORE_DIR",
            pkg.parent().unwrap().join("proof-plain"),
        )
        .arg("check")
        .output()
        .unwrap();
    let chk_p = crate::common::denim_cmd()
        .current_dir(&pkg)
        .env("DENIM_PROOF_STORE_DIR", &cold_proof_dir)
        .args(["check", "--profile"])
        .output()
        .unwrap();
    assert!(chk.status.success() && chk_p.status.success());
    assert_eq!(chk.stdout, chk_p.stdout);
    let chk_err = String::from_utf8_lossy(&chk_p.stderr);
    assert_profile_rows(
        &chk_err,
        "check",
        &["parse", "check", "lower", "lend", "prove"],
        &["clang", "report"],
    );
    assert!(
        chk_err.contains("            ") && chk_err.contains("safe_div"),
        "expected slowest proved functions under prove:\n{chk_err}"
    );

    // 2. report --profile
    let rep = crate::common::denim_cmd()
        .current_dir(&pkg)
        .arg("report")
        .output()
        .unwrap();
    let rep_p = crate::common::denim_cmd()
        .current_dir(&pkg)
        .args(["report", "--profile"])
        .output()
        .unwrap();
    assert!(rep.status.success() && rep_p.status.success());
    assert_eq!(rep.stdout, rep_p.stdout);
    assert_profile_rows(
        &String::from_utf8_lossy(&rep_p.stderr),
        "report",
        &["parse", "check", "lower", "lend", "prove", "report"],
        &["clang"],
    );

    // 3. build --profile and build -v --profile
    let bld = crate::common::denim_cmd()
        .current_dir(&pkg)
        .arg("build")
        .output()
        .unwrap();
    let bld_vp = crate::common::denim_cmd()
        .current_dir(&pkg)
        .args(["build", "-v", "--profile"])
        .output()
        .unwrap();
    assert!(bld.status.success() && bld_vp.status.success());
    assert_eq!(bld.stdout, bld_vp.stdout);
    let bld_err = String::from_utf8_lossy(&bld_vp.stderr);
    assert_profile_rows(
        &bld_err,
        "build",
        &["parse", "check", "lower", "lend", "prove", "clang"],
        &["report"],
    );
    let wrote_pos = bld_err.find("  wrote     out/release/build/hello.c\n");
    let prof_pos = bld_err.find(" compiling\n");
    assert!(
        wrote_pos.is_some() && prof_pos.is_some() && wrote_pos < prof_pos,
        "-v stages must precede --profile output:\n{bld_err}"
    );
}

#[test]
fn profile_flag_on_run_test_cache_hit_and_compile_failure() {
    let (_dir, pkg) = make_verbose_sample_pkg("profile-rt");
    let cache_dir = pkg.parent().unwrap().join("cache-prof");

    // 4. run --profile (cold + cache hit)
    let run_plain = crate::common::denim_cmd()
        .current_dir(&pkg)
        .env("DENIM_CACHE_DIR", pkg.parent().unwrap().join("cache-plain"))
        .arg("run")
        .output()
        .unwrap();
    let run_cold = crate::common::denim_cmd()
        .current_dir(&pkg)
        .env("DENIM_CACHE_DIR", &cache_dir)
        .args(["run", "--profile"])
        .output()
        .unwrap();
    assert!(run_plain.status.success() && run_cold.status.success());
    assert_eq!(run_plain.stdout, run_cold.stdout);
    let cold_err = String::from_utf8_lossy(&run_cold.stderr);
    assert_profile_rows(
        &cold_err,
        "run",
        &["parse", "check", "lower", "lend", "prove", "clang"],
        &["report"],
    );
    assert!(
        cold_err.contains(" running hello\n")
            && !cold_err.contains(cache_dir.to_string_lossy().as_ref()),
        "expected program name (not cache path) in --profile:\n{cold_err}"
    );

    let run_cached = crate::common::denim_cmd()
        .current_dir(&pkg)
        .env("DENIM_CACHE_DIR", &cache_dir)
        .args(["run", "--profile"])
        .output()
        .unwrap();
    assert!(run_cached.status.success());
    assert_eq!(run_plain.stdout, run_cached.stdout);
    let cached_err = String::from_utf8_lossy(&run_cached.stderr);
    assert!(!cached_err.contains('\x1b'));
    assert!(
        cached_err.contains("  cached build, 0 ms compiling\n\n")
            && cached_err.contains(" running hello\n")
            && !cached_err.contains("  clang     "),
        "expected cache-hit profile output:\n{cached_err}"
    );

    // 5. test --profile
    let tst = crate::common::denim_cmd()
        .current_dir(&pkg)
        .arg("test")
        .output()
        .unwrap();
    let tst_p = crate::common::denim_cmd()
        .current_dir(&pkg)
        .args(["test", "--profile"])
        .output()
        .unwrap();
    assert!(tst.status.success() && tst_p.status.success());
    assert_eq!(tst.stdout, tst_p.stdout);
    let tst_err = String::from_utf8_lossy(&tst_p.stderr);
    assert_profile_rows(
        &tst_err,
        "test",
        &["parse", "check", "lower", "lend", "prove", "clang"],
        &["report"],
    );
    assert!(
        tst_err.contains(" running 2 tests\n"),
        "expected test run time line:\n{tst_err}"
    );

    // 6. compile failure prints completed stages then diagnostics.
    let fail_pkg = pkg.parent().unwrap().join("broken");
    fs::create_dir_all(fail_pkg.join("src")).unwrap();
    fs::write(
        fail_pkg.join("package.toml"),
        "[package]\nname = \"broken\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        fail_pkg.join("src/main.den"),
        "fn bad() -> int {\n    return \"no\"\n}\nfn main() {\n    print(\"{bad()}\")\n}\n",
    )
    .unwrap();
    let failed = crate::common::denim_cmd()
        .current_dir(&fail_pkg)
        .args(["build", "--profile"])
        .output()
        .unwrap();
    assert_eq!(failed.status.code(), Some(1));
    let fail_err = String::from_utf8_lossy(&failed.stderr);
    assert_profile_rows(
        &fail_err,
        "failed build",
        &["parse", "check"],
        &["lend", "prove", "clang"],
    );
    assert!(fail_err.find(" compiling\n") < fail_err.find("src/main.den:2:"));
}

fn verbose_stage_set(stderr: &str) -> std::collections::BTreeSet<&'static str> {
    let mut set = std::collections::BTreeSet::new();
    for line in stderr.lines() {
        let Some(rest) = line.strip_prefix("  ") else {
            continue;
        };
        let Some(verb) = rest.split_whitespace().next() else {
            continue;
        };
        let mapped = match verb {
            "read" => "parse",
            "checked" => "check",
            "lowered" | "wrote" => "lower",
            "verified" => "lend",
            "proved" => "prove",
            "compiled" => "clang",
            "listed" => "report",
            _ => continue,
        };
        set.insert(mapped);
    }
    set
}

fn profile_stage_set(stderr: &str) -> std::collections::BTreeSet<&'static str> {
    let mut set = std::collections::BTreeSet::new();
    for line in stderr.lines() {
        let Some(rest) = line.strip_prefix("  ") else {
            continue;
        };
        let Some(stage) = rest.split_whitespace().next() else {
            continue;
        };
        let known = match stage {
            "parse" => "parse",
            "check" => "check",
            "lower" => "lower",
            "lend" => "lend",
            "prove" => "prove",
            "clang" => "clang",
            "report" => "report",
            _ => continue,
        };
        set.insert(known);
    }
    set
}

#[test]
fn profile_proof_cache_program_name_and_stage_parity() {
    let (_dir, pkg) = make_verbose_sample_pkg("profile-fixes");
    let proof_dir = pkg.parent().unwrap().join("proof-store");
    let run_cache_dir = pkg.parent().unwrap().join("run-cache");

    // 1. Cold proof cache: functions proved are listed, no `cached N of M` suffix.
    let cold = crate::common::denim_cmd()
        .current_dir(&pkg)
        .env("DENIM_PROOF_STORE_DIR", &proof_dir)
        .args(["check", "--profile"])
        .output()
        .unwrap();
    assert!(cold.status.success());
    let cold_err = String::from_utf8_lossy(&cold.stderr);
    assert!(
        !cold_err.contains("cached "),
        "cold proof cache should not show cached count:\n{cold_err}"
    );
    assert!(
        cold_err.contains("            ") && cold_err.contains("safe_div"),
        "cold proof cache should list proved functions:\n{cold_err}"
    );

    // 2. Warm proof cache: `cached N of M` shown on prove row, no slowest-functions line.
    let warm = crate::common::denim_cmd()
        .current_dir(&pkg)
        .env("DENIM_PROOF_STORE_DIR", &proof_dir)
        .args(["check", "--profile"])
        .output()
        .unwrap();
    assert!(warm.status.success());
    let warm_err = String::from_utf8_lossy(&warm.stderr);
    let prove_line = warm_err
        .lines()
        .find(|l| l.starts_with("  prove     "))
        .expect("missing prove row on warm cache");
    assert!(
        prove_line.contains("  cached ") && prove_line.contains(" of "),
        "warm proof cache should show `cached N of M` on prove row:\n{warm_err}"
    );
    assert!(
        !warm_err.contains("            "),
        "warm proof cache with nothing proved must omit slowest-functions line:\n{warm_err}"
    );

    // 3. Program line uses package/file name; -v `ran` line keeps full cache path.
    let run_pkg = crate::common::denim_cmd()
        .current_dir(&pkg)
        .env("DENIM_CACHE_DIR", &run_cache_dir)
        .env("DENIM_PROOF_STORE_DIR", &proof_dir)
        .args(["run", "-v", "--profile"])
        .output()
        .unwrap();
    assert!(run_pkg.status.success());
    let run_pkg_err = String::from_utf8_lossy(&run_pkg.stderr);
    let ran_line = run_pkg_err
        .lines()
        .find(|l| l.starts_with("  ran       "))
        .expect("missing -v ran line");
    assert!(
        ran_line.contains("run-cache"),
        "-v ran line should keep full cache path:\n{run_pkg_err}"
    );
    let last_line = run_pkg_err.lines().last().unwrap_or("");
    assert!(
        last_line.ends_with(" running hello") && !last_line.contains("run-cache"),
        "--profile program line should show package name, not cache path:\n{run_pkg_err}"
    );

    let single = pkg.parent().unwrap().join("solo.den");
    fs::write(&single, "fn main() {\n    print(\"hi\")\n}\n").unwrap();
    let run_file = crate::common::denim_cmd()
        .env("DENIM_CACHE_DIR", &run_cache_dir)
        .env("DENIM_PROOF_STORE_DIR", &proof_dir)
        .args(["run", "--profile", single.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(run_file.status.success());
    let run_file_err = String::from_utf8_lossy(&run_file.stderr);
    let file_last = run_file_err.lines().last().unwrap_or("");
    assert!(
        file_last.ends_with(" running solo.den") && !file_last.contains("run-cache"),
        "--profile program line should show file name:\n{run_file_err}"
    );

    // 4. -v and --profile list the same stages on check and build.
    for cmd in ["check", "build"] {
        let v_out = crate::common::denim_cmd()
            .current_dir(&pkg)
            .env("DENIM_PROOF_STORE_DIR", &proof_dir)
            .args([cmd, "-v"])
            .output()
            .unwrap();
        let p_out = crate::common::denim_cmd()
            .current_dir(&pkg)
            .env("DENIM_PROOF_STORE_DIR", &proof_dir)
            .args([cmd, "--profile"])
            .output()
            .unwrap();
        assert!(v_out.status.success() && p_out.status.success());
        let v_err = String::from_utf8_lossy(&v_out.stderr);
        let p_err = String::from_utf8_lossy(&p_out.stderr);
        let v_stages = verbose_stage_set(&v_err);
        let p_stages = profile_stage_set(&p_err);
        assert_eq!(
            v_stages, p_stages,
            "-v and --profile stage mismatch on `{cmd}`:\n-v:\n{v_err}\n--profile:\n{p_err}"
        );
    }
}

#[test]
fn std_value_intrinsics_shared_across_sema_complete_hover_and_definition() {
    let dir = temp_dir("std_value_intrinsics");
    let src = "use std.mem\n\nfn main() {\n    with Alloc = mem.heap {\n    }\n    with Alloc = mem.none {\n    }\n}\n";
    fs::write(dir.join("main.den"), src).unwrap();

    // 1. Completion on `mem.` offers both `heap` and `none` with docs, and `mem.n` filters to `none`.
    let comp = |src: &str, pos: &str| {
        let out = run_denim_with_stdin(
            dir.path(),
            &["check", "--json", "--complete", pos, "--stdin", "main.den"],
            src,
        );
        assert!(out.status.success());
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    let comp_json = comp(
        "use std.mem\nfn main() {\n    with Alloc = mem.\n}\n",
        "3:22",
    );
    for want in [
        "\"label\":\"heap\",\"kind\":\"const\",\"detail\":\"Alloc · std.mem\"",
        "\"label\":\"none\",\"kind\":\"const\",\"detail\":\"Alloc · std.mem\"",
        "\"doc\":\"The global heap allocator.\"",
        "\"doc\":\"Disallows heap allocation inside a `with Alloc = mem.none` block.\"",
    ] {
        assert!(comp_json.contains(want), "missing `{want}`:\n{comp_json}");
    }
    let pref_json = comp(
        "use std.mem\nfn main() {\n    with Alloc = mem.n\n}\n",
        "3:23",
    );
    assert!(
        pref_json.contains("\"label\":\"none\"") && !pref_json.contains("\"label\":\"heap\""),
        "prefix `mem.n` should only offer `none`:\n{pref_json}"
    );

    // 2. Hover on `heap`/`none` shows `const <name>: Alloc`, doc, `std.mem`, and member range.
    for (line, ident, doc) in [
        (4, "heap", "The global heap allocator."),
        (
            6,
            "none",
            "Disallows heap allocation inside a `with Alloc = mem.none` block.",
        ),
    ] {
        let (ql, qc) = find_pos(src, line, ident);
        let hovered = query_hover(dir.path(), "main.den", src, ql, qc);
        assert_hover_contains(
            &hovered,
            ident,
            &[
                &format!("\"code\": \"const {ident}: Alloc\""),
                &format!("\"doc\": \"{doc}\""),
                "\"package\": \"std.mem\"",
                &format!("\"line\": {line}, \"col\": 22, \"end_line\": {line}, \"end_col\": 26"),
            ],
            &[],
        );
    }
    let (ml, mc) = find_pos(src, 4, "mem");
    let mem_hover = query_hover(dir.path(), "main.den", src, ml, mc);
    assert_hover_contains(&mem_hover, "hover mem", &["\"code\": \"use std.mem\""], &[]);

    // 3. Go-to-definition on `heap` and `none` points to `std/mem/mem.den`.
    for (line, ident) in [(4, "heap"), (6, "none")] {
        let (ql, qc) = find_pos(src, line, ident);
        let out = run_denim_with_stdin(
            dir.path(),
            &[
                "check",
                "--json",
                "--definition",
                &format!("{ql}:{qc}"),
                "--stdin",
                "main.den",
            ],
            src,
        );
        assert!(out.status.success());
        let json = String::from_utf8_lossy(&out.stdout);
        let (file, l, col, _, _) = parse_def_json(&json)
            .unwrap_or_else(|| panic!("expected definition for `mem.{ident}`:\n{json}"));
        assert!(
            file.ends_with("std/mem/mem.den") && l == 1 && col == 1,
            "unexpected definition for `mem.{ident}`: {json}"
        );
    }
}

#[test]
fn alloc_none_retired_completion_and_fix() {
    let dir = temp_dir("alloc_none_retired");

    // 1. Completion after `Alloc.` no longer offers the retired `none` member.
    let comp_src = "fn main() {\n    with Alloc = Alloc.\n}\n";
    let comp_out = run_denim_with_stdin(
        dir.path(),
        &[
            "check",
            "--json",
            "--complete",
            "2:24",
            "--stdin",
            "main.den",
        ],
        comp_src,
    );
    assert!(comp_out.status.success());
    let comp_json = String::from_utf8_lossy(&comp_out.stdout);
    assert!(
        comp_json.contains("\"items\":[]"),
        "expected no completions after `Alloc.`, got:\n{comp_json}"
    );

    // 2. Writing `with Alloc = Alloc.none {` gives the `with Alloc = mem.none {` fix line.
    let retired_src = "use std.mem\nfn main() {\n    with Alloc = Alloc.none {\n    }\n}\n";
    let check_out =
        run_denim_with_stdin(dir.path(), &["check", "--stdin", "main.den"], retired_src);
    assert!(!check_out.status.success());
    let stderr = String::from_utf8_lossy(&check_out.stderr);
    assert!(
        stderr.contains("`Alloc.none` has been replaced by `mem.none`")
            && stderr.contains("fix │ with Alloc = mem.none {")
            && !stderr.contains("Alloc{...}"),
        "unexpected diagnostic for `with Alloc = Alloc.none {{`:\n{stderr}"
    );
}

#[test]
fn closure_number_difference_changes_binary_uuid_reproducibly() {
    if !crate::common::clang_runs() {
        return;
    }
    let dir = crate::common::TempDir::new("closure_uuid");
    let prog_a = "fn main() {\n    f := () => 42\n    print(f())\n}\n";
    let prog_b = "fn unused() {}\nfn main() {\n    f := () => 42\n    print(f())\n}\n";
    let path_a = dir.0.join("a.den");
    let path_b = dir.0.join("b.den");
    fs::write(&path_a, prog_a).expect("write a.den");
    fs::write(&path_b, prog_b).expect("write b.den");

    for sub in ["r1", "r2", "r3", "cache"] {
        fs::create_dir_all(dir.0.join(sub)).expect("create subdir");
    }
    let cache_dir = dir.0.join("cache");
    let bin_a1 = dir.0.join("r1/app");
    let bin_a2 = dir.0.join("r2/app");
    let bin_b = dir.0.join("r3/app");
    let c_a = dir.0.join("a.c");
    let c_b = dir.0.join("b.c");

    for (src, bin, emit_c) in [
        (&path_a, &bin_a1, Some(&c_a)),
        (&path_a, &bin_a2, None),
        (&path_b, &bin_b, Some(&c_b)),
    ] {
        let mut cmd = crate::common::denim_cmd();
        cmd.env("DENIM_CACHE_DIR", &cache_dir)
            .args(["build", "--release"])
            .arg(src)
            .arg("-o")
            .arg(bin);
        if let Some(c_out) = emit_c {
            cmd.arg("--emit-c").arg(c_out);
        }
        let out = cmd.output().expect("denim build --release");
        assert!(
            out.status.success(),
            "build failed for {}: {}",
            src.display(),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    let c_a_text = fs::read_to_string(&c_a).expect("read a.c");
    let c_b_text = fs::read_to_string(&c_b).expect("read b.c");
    let hash_a = c_a_text
        .lines()
        .find(|l| l.starts_with("const char denim_rt_c_hash[] = "))
        .expect("a.c missing denim_rt_c_hash");
    let hash_b = c_b_text
        .lines()
        .find(|l| l.starts_with("const char denim_rt_c_hash[] = "))
        .expect("b.c missing denim_rt_c_hash");
    assert_ne!(hash_a, hash_b, "expected distinct C hashes");

    if cfg!(target_os = "macos") {
        let read_uuid = |bin: &Path| -> String {
            let out = Command::new("dwarfdump")
                .args(["--uuid"])
                .arg(bin)
                .output()
                .expect("dwarfdump --uuid");
            assert!(out.status.success(), "dwarfdump --uuid failed");
            let text = String::from_utf8_lossy(&out.stdout);
            text.split_whitespace()
                .nth(1)
                .unwrap_or_else(|| panic!("unexpected dwarfdump output: {text}"))
                .to_string()
        };
        let uuid_a1 = read_uuid(&bin_a1);
        let uuid_a2 = read_uuid(&bin_a2);
        let uuid_b = read_uuid(&bin_b);
        assert_eq!(
            uuid_a1, uuid_a2,
            "same program must keep a reproducible UUID"
        );
        assert_ne!(
            uuid_a1, uuid_b,
            "programs differing only in closure numbers must get different UUIDs"
        );
    }
}

#[test]
fn quiet_prints_errors_only_and_keeps_exit_codes() {
    if !clang_available() {
        eprintln!("skipping `-q` test: clang not found");
        return;
    }
    let dir = temp_dir("quiet");
    // An unused variable is a hint, which `-q` leaves out.
    let hinted = dir.join("hinted.den");
    fs::write(
        &hinted,
        "fn main() {\n    spare := 1\n    print(\"out\")\n}\n",
    )
    .unwrap();
    let broken = dir.join("broken.den");
    fs::write(
        &broken,
        "fn main() {\n    spare := 1\n    print(\"{nope}\")\n}\n",
    )
    .unwrap();
    let tested = dir.join("tested.den");
    fs::write(
        &tested,
        "test \"good\" {\n    assert(true)\n}\n\ntest \"bad\" {\n    panic(\"no\")\n}\n",
    )
    .unwrap();
    let denim = |args: &[&str]| {
        let out = crate::common::denim_cmd()
            .args(args)
            .current_dir(&*dir)
            .output()
            .expect("invoke denim");
        (
            out.status.code(),
            String::from_utf8(out.stdout).unwrap(),
            String::from_utf8(out.stderr).unwrap(),
        )
    };

    let loud = denim(&["check", "hinted.den"]);
    assert!(loud.2.contains("hint:"), "{loud:?}");
    let quiet_ok = (Some(0), String::new(), String::new());
    for flag in ["-q", "--quiet"] {
        assert_eq!(denim(&["check", flag, "hinted.den"]), quiet_ok);
        assert_eq!(denim(&["build", flag, "hinted.den"]), quiet_ok);
        // The program's own output still shows, on a fresh build and on a cached one.
        let ran = (Some(0), "out\n".to_string(), String::new());
        assert_eq!(denim(&["run", flag, "hinted.den"]), ran);
        assert_eq!(denim(&["run", "hinted.den", flag]), ran);
    }
    // A quiet build still caches the hints for a later run that is not quiet.
    assert!(denim(&["run", "hinted.den"]).2.contains("hint:"));

    for command in ["check", "build", "run", "test"] {
        let (code, stdout, stderr) = denim(&[command, "-q", "broken.den"]);
        assert_eq!(code, Some(1), "{command}: {stderr}");
        assert_eq!(stdout, "", "{command}");
        assert!(stderr.contains("nope"), "{command}: {stderr}");
        assert!(!stderr.contains("hint: name it"), "{command}: {stderr}");

        for (flag, long) in [("-v", "--verbose"), ("--profile", "--profile")] {
            let (code, stdout, stderr) = denim(&[command, "-q", flag, "hinted.den"]);
            assert_eq!(code, Some(2), "{command} {flag}");
            assert_eq!(stdout, "");
            assert_eq!(
                stderr,
                format!(
                    "denim {command}: cannot pass both `--quiet` and `{long}`\n\n  hint: run `denim help {command}`\n"
                )
            );
        }
    }

    let (code, stdout, stderr) = denim(&["test", "-q", "tested.den"]);
    assert_eq!(code, Some(1), "{stderr}");
    assert!(stdout.starts_with("TRAP bad\n"), "{stdout}");
    assert!(!stdout.contains("good"), "{stdout}");
    assert!(!stdout.contains("passed"), "{stdout}");
    assert_eq!(denim(&["test", "-q", "tested.den", "good"]), quiet_ok);

    // `report` has no quiet form.
    let (code, _, stderr) = denim(&["report", "-q", "hinted.den"]);
    assert_eq!(code, Some(2));
    assert!(stderr.contains("unknown flag `-q`"), "{stderr}");
}

#[test]
fn quiet_after_double_dash_belongs_to_the_program() {
    if !clang_available() {
        eprintln!("skipping `-q` program argument test: clang not found");
        return;
    }
    let dir = temp_dir("quiet-args");
    let src = dir.join("args.den");
    fs::write(
        &src,
        "use std.os\n\nfn main() {\n    args := os.args()\n    for i in 1..args.len {\n        print(args[i])\n    }\n}\n",
    )
    .unwrap();
    let out = crate::common::denim_cmd()
        .arg("run")
        .arg(&src)
        .args(["--", "-q", "--quiet"])
        .output()
        .expect("invoke denim run");
    assert!(out.status.success());
    assert_eq!(String::from_utf8_lossy(&out.stdout), "-q\n--quiet\n");
}

/// On Windows `main` gets the arguments in the system's code page, which cannot hold these.
#[test]
fn arguments_outside_ascii_reach_the_program_unchanged() {
    if !clang_available() {
        eprintln!("skipping non-ASCII argument test: clang not found");
        return;
    }
    let dir = temp_dir("unicode-args");
    let src = dir.join("args.den");
    fs::write(
        &src,
        "use std.os\nuse std.fs\n\nfn main() -> Result[void, _] {\n    args := os.args()\n    text := fs.read(args[1])?\n    print(\"{args.len} {args[1]} {args[2]} {text}\")\n}\n",
    )
    .unwrap();
    let name = "फ़ाइल-é-🎉.txt";
    fs::write(dir.join(name), "found").unwrap();
    let bin = dir.join(format!("args{}", std::env::consts::EXE_SUFFIX));
    let built = crate::common::denim_cmd()
        .arg("build")
        .arg(&src)
        .arg("-o")
        .arg(&bin)
        .output()
        .expect("invoke denim build");
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let out = std::process::Command::new(&bin)
        .args([name, "a b\"c\\", ""])
        .current_dir(&*dir)
        .output()
        .expect("run the program");
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        format!("4 {name} a b\"c\\ found\n"),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn piped_output_has_no_progress_panel_or_escape_codes() {
    if !clang_available() {
        eprintln!("skipping piped output test: clang not found");
        return;
    }
    let dir = temp_dir("piped");
    fs::write(dir.join("p.den"), "fn main() {\n    print(\"out\")\n}\n").unwrap();
    let counts = "0 checks, 0 proved, 0 run at runtime";
    for (command, stdout) in [
        ("check", format!("checked p.den: {counts}\n")),
        ("build", format!("built p.den: {counts}\n")),
        ("run", "out\n".to_string()),
    ] {
        // Slow enough for a panel on a terminal, which a pipe must never get.
        let out = crate::common::denim_cmd()
            .args([command, "p.den"])
            .current_dir(&*dir)
            .env("TERM", "xterm")
            .env("DENIM_CACHE_DIR", dir.join("cache"))
            .output()
            .expect("invoke denim");
        assert!(out.status.success(), "{command}");
        assert_eq!(String::from_utf8_lossy(&out.stdout), stdout, "{command}");
        assert_eq!(String::from_utf8_lossy(&out.stderr), "", "{command}");
    }
}

/// Stands in for `clang` and `dsymutil`: writes down how it was called and does nothing.
#[cfg(unix)]
fn fake_tools(dir: &Path) -> PathBuf {
    use std::os::unix::fs::PermissionsExt;
    let bin = dir.join("tools");
    fs::create_dir_all(&bin).expect("create tools dir");
    for name in ["clang", "dsymutil"] {
        let tool = bin.join(name);
        let log = dir.join(format!("{name}.log"));
        let script = format!("#!/bin/sh\necho \"$@\" >> '{}'\n", log.display());
        fs::write(&tool, script).expect("write fake tool");
        fs::set_permissions(&tool, fs::Permissions::from_mode(0o755)).expect("chmod");
    }
    bin
}

#[cfg(unix)]
#[test]
fn denim_build_target_windows_emits_windows_c_and_asks_clang_for_it() {
    let dir = temp_dir("driver-target");
    let src = dir.join("prog.den");
    let program = "\
use std.fs
use std.io

fn main() {
    path := \"nowhere\"
    there := fs.exists(path)
    print(\"{there}\")
    switch io.stdout().write_all([]u8(\"x\")) {
        case Ok:
        case Err(e):
            print(\"{e}\")
    }
    if target.os == .Windows {
        print(\"built for Windows\")
    } else {
        print(\"built for something else\")
    }
}
";
    fs::write(&src, program).expect("write prog.den");
    let tools = fake_tools(&dir);
    for (name, triple) in [
        ("windows-x86_64", "--target=x86_64-w64-mingw32"),
        ("windows-arm64", "--target=aarch64-w64-mingw32"),
    ] {
        let _ = fs::remove_file(dir.join("clang.log"));
        let c_out = dir.join(format!("{name}.c"));
        let out = crate::common::denim_cmd()
            .args(["build", "--target", name, "--emit-c"])
            .arg(&c_out)
            .arg(&src)
            .env("PATH", &tools)
            .env("DENIM_CACHE_DIR", dir.join("cache"))
            .output()
            .expect("invoke denim build");
        assert!(out.status.success(), "{out:?}");

        let c = fs::read_to_string(&c_out).expect("read the C");
        assert!(c.contains("built for Windows"), "{c}");
        assert!(!c.contains("built for something else"), "{c}");
        assert!(c.contains("dwin_write(file, p + total"), "{c}");
        let shim = |pkg: &str| fs::read_to_string(c_out.with_extension(format!("ext_{pkg}.c")));
        assert!(shim("std_fs_windows").is_ok());
        assert!(shim("std_io_windows").is_ok_and(|s| s.contains("dwin_write")));
        assert!(shim("std_fs_macos").is_err() && shim("std_fs_posix").is_err());

        let log = fs::read_to_string(dir.join("clang.log")).expect("clang was called");
        assert!(log.lines().all(|line| line.contains(triple)), "{log}");
        assert!(log.contains("-lbcrypt"), "{log}");
        let program = format!("out/{name}/release/prog.exe");
        assert!(log.contains(&program), "{log}");
        assert!(!log.contains("-reproducible"), "{log}");
        assert!(!dir.join("dsymutil.log").exists());
    }
}

#[test]
fn denim_build_target_refuses_other_names() {
    for args in [&["--target", "linux-riscv64"][..], &["--target"][..]] {
        let out = crate::common::denim_cmd()
            .arg("build")
            .args(args)
            .output()
            .expect("invoke denim build");
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(err.contains("`--target`"), "{err}");
    }
}

/// The `clang` that `PATH` finds now, for a fake compiler to hand its work to.
#[cfg(unix)]
fn clang_on_path() -> PathBuf {
    let path = std::env::var_os("PATH").expect("PATH is set");
    std::env::split_paths(&path)
        .map(|dir| dir.join("clang"))
        .find(|file| file.is_file())
        .expect("clang on PATH")
}

/// Writes a C compiler that notes its use in `log` and then compiles with the real `clang`.
/// It drops the linker flags of a bundled toolchain, which has no real linker here.
#[cfg(unix)]
fn write_fake_cc(path: &Path, log: &Path) {
    use std::os::unix::fs::PermissionsExt;
    let script = format!(
        "#!/bin/sh\n\
         echo \"$*\" >> '{}'\n\
         n=$#\n\
         for a; do case $a in --ld-path=*|-fuse-ld=*) ;; *) set -- \"$@\" \"$a\";; esac; done\n\
         shift $n\n\
         exec '{}' \"$@\"\n",
        log.display(),
        clang_on_path().display()
    );
    fs::write(path, script).expect("write fake compiler");
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).expect("make it runnable");
}

#[cfg(unix)]
const HELLO: &str = "fn main() {\n    print(\"hello\")\n}\n";

#[cfg(unix)]
#[test]
fn denim_cc_names_the_compiler_and_changing_it_rebuilds() {
    if !clang_available() {
        eprintln!("skipping `DENIM_CC` test: clang not found");
        return;
    }
    let dir = temp_dir("denim-cc");
    let src = dir.join("hello.den");
    let cc = dir.join("my cc");
    let log = dir.join("cc.log");
    fs::write(&src, HELLO).expect("write hello.den");
    write_fake_cc(&cc, &log);
    let run = || {
        let out = crate::common::denim_cmd()
            .args(["run", "-v"])
            .arg(&src)
            .env("DENIM_CC", &cc)
            .env("DENIM_CACHE_DIR", dir.join("cache"))
            .output()
            .expect("invoke denim run");
        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(out.status.success(), "{stderr}");
        assert_eq!(String::from_utf8_lossy(&out.stdout), "hello\n");
        stderr
    };
    let uses = || fs::read_to_string(&log).map_or(0, |log| log.lines().count());

    let first = run();
    assert!(first.contains("my cc'"), "-v names the compiler: {first}");
    let built = uses();
    assert!(built > 0, "DENIM_CC was not used");
    run();
    assert_eq!(uses(), built, "a cached program is not built again");

    let mut script = fs::read_to_string(&cc).expect("read fake compiler");
    script.push_str("# a newer compiler\n");
    fs::write(&cc, script).expect("change fake compiler");
    run();
    assert!(uses() > built, "a changed compiler rebuilds");
}

// On Linux a bundle compiles its C runtime, which a fake one cannot; there
// `scripts/smoke_test.py` checks a real bundle.
#[cfg(target_os = "macos")]
#[test]
fn a_toolchain_beside_denim_wins_over_clang_on_path() {
    if !clang_available() {
        eprintln!("skipping bundled toolchain test: clang not found");
        return;
    }
    let dir = temp_dir("bundled-cc");
    let src = dir.join("hello.den");
    fs::write(&src, HELLO).expect("write hello.den");

    let bundle = dir.join("with space/denim");
    fs::create_dir_all(bundle.join("libexec")).expect("create the bundle");
    let denim = bundle.join("denim");
    fs::copy(crate::common::denim_bin(), &denim).expect("copy denim");
    let bundled_log = dir.join("bundled.log");
    write_fake_cc(&bundle.join("libexec/denim-cc"), &bundled_log);
    for linker in ["ld.lld", "ld64.lld"] {
        fs::write(bundle.join("libexec").join(linker), "").expect("write fake linker");
    }
    {
        use std::os::unix::fs::PermissionsExt;
        let fake_ar = bundle.join("libexec/llvm-ar");
        fs::write(&fake_ar, "#!/bin/sh\nshift\nexec /usr/bin/ar rcs \"$@\"\n")
            .expect("write fake llvm-ar");
        fs::set_permissions(&fake_ar, fs::Permissions::from_mode(0o755))
            .expect("chmod fake llvm-ar");
    }
    let tbd_dst = bundle.join("lib/targets/macos/libSystem.tbd");
    fs::create_dir_all(tbd_dst.parent().unwrap()).expect("create macos target dir");
    fs::copy(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib/targets/macos/libSystem.tbd"),
        &tbd_dst,
    )
    .expect("copy libSystem.tbd");
    let rt_dir = bundle.join("lib/compiler_rt");
    fs::create_dir_all(&rt_dir).expect("create compiler_rt dir");
    fs::write(
        rt_dir.join("stub.c"),
        "int denim_fake_builtin(void) { return 0; }\n",
    )
    .expect("write stub.c");
    fs::write(
        rt_dir.join(format!("sources-{}.txt", std::env::consts::ARCH)),
        "stub.c\n",
    )
    .expect("write sources list");

    let other = dir.join("on-path");
    fs::create_dir_all(&other).expect("create a PATH folder");
    let path_log = dir.join("path.log");
    write_fake_cc(&other.join("clang"), &path_log);
    let mut path = std::ffi::OsString::from(&other);
    path.push(":");
    path.push(std::env::var_os("PATH").expect("PATH is set"));

    let link = dir.join("denim-link");
    std::os::unix::fs::symlink(&denim, &link).expect("link to denim");
    let program = dir.join("hello");
    let mut cmd = Command::new(&link);
    let out = crate::common::share_proofs(&mut cmd)
        .args(["build", "-o"])
        .arg(&program)
        .arg(&src)
        .env("PATH", path)
        .env("DENIM_CACHE_DIR", dir.join("cache"))
        .env_remove("DENIM_CC")
        .output()
        .expect("invoke the copied denim");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let bundled = fs::read_to_string(&bundled_log).expect("the bundled compiler ran");
    assert!(bundled.contains("hello"), "{bundled}");
    assert!(!path_log.exists(), "`clang` on PATH was used");
}

/// Every header the C for Windows may include: C11's and the C library's that Microsoft
/// ships too, and the Windows SDK's. A POSIX header is not among them.
#[cfg(unix)]
const WINDOWS_HEADERS: &[&str] = &[
    "bcrypt.h",
    "errno.h",
    "inttypes.h",
    "io.h",
    "limits.h",
    "shellapi.h",
    "signal.h",
    "stdarg.h",
    "stdbool.h",
    "stddef.h",
    "stdint.h",
    "stdio.h",
    "stdlib.h",
    "string.h",
    "windows.h",
    "winioctl.h",
];

/// Programs in `tests/run` that between them reach every C file `std` has for Windows, a
/// stream that is closed, and an `Err` from `main`.
#[cfg(unix)]
const WINDOWS_PROGRAMS: &[&str] = &[
    "m4a_context_main_streams",
    "m8_set_basic",
    "proc_child_streams",
    "std_rand_fill",
];

/// The C of a Windows build, the runtime's and every shim, is preprocessed for Windows with
/// only empty stand-ins for the headers it may include, so any other include stops it. No
/// compiler for Windows is needed: `true` stands in for the one that would build the files.
#[cfg(unix)]
#[test]
fn c_for_windows_includes_no_posix_header() {
    if !clang_available() {
        eprintln!("skipping the Windows header test: clang not found");
        return;
    }
    let dir = temp_dir("windows-headers");
    let stubs = dir.join("stubs");
    fs::create_dir_all(&stubs).expect("stub folder");
    for header in WINDOWS_HEADERS {
        fs::write(stubs.join(header), "").expect("stub header");
    }
    for name in WINDOWS_PROGRAMS {
        let src = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/run")
            .join(format!("{name}.den"));
        let c_out = dir.join(format!("{name}.c"));
        let build = crate::common::denim_cmd()
            .env("DENIM_CC", "true")
            .env("DENIM_CACHE_DIR", dir.join("cache"))
            .args(["build", "--target", "windows-x86_64", "--emit-c"])
            .arg(&c_out)
            .arg("-o")
            .arg(dir.join(format!("{name}.exe")))
            .arg(&src)
            .output()
            .expect("denim build for Windows");
        let shims = crate::common::emitted_shims(&c_out);
        assert!(
            c_out.exists() && !shims.is_empty(),
            "{name}: expected the C and its shims:\n{}",
            String::from_utf8_lossy(&build.stderr)
        );
        for file in shims.iter().chain([&c_out]) {
            let out = Command::new("clang")
                .args(["--target=x86_64-w64-mingw32", "-E", "-nostdinc", "-isystem"])
                .arg(&stubs)
                .arg(file)
                .output()
                .expect("preprocess");
            assert!(
                out.status.success(),
                "{name}, {}:\n{}",
                file.display(),
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }
}

#[test]
fn denim_cc_compile_link_stdin_response_file_and_help() {
    let dir = temp_dir("denim_cc_e2e");

    // `denim help cc` prints Denim's help; `denim cc --help` goes to clang.
    let help = crate::common::denim_cmd()
        .args(["help", "cc"])
        .output()
        .expect("denim help cc");
    assert!(help.status.success());
    let help_out = String::from_utf8_lossy(&help.stdout);
    assert!(help_out.contains("denim cc"), "{help_out}");

    let cc_help = crate::common::denim_cmd()
        .args(["cc", "--help"])
        .output()
        .expect("denim cc --help");
    assert!(cc_help.status.success());
    let cc_help_out = String::from_utf8_lossy(&cc_help.stdout);
    assert!(
        cc_help_out.contains("OVERVIEW:") || cc_help_out.contains("USAGE:"),
        "expected clang --help output, got:\n{cc_help_out}"
    );

    // Compile and link in one step.
    let one_c = dir.join("one.c");
    fs::write(
        &one_c,
        "#include <stdio.h>\nint main(void) { printf(\"one=ok\\n\"); return 0; }\n",
    )
    .expect("write one.c");
    let one_bin = dir.join(if cfg!(windows) { "one.exe" } else { "one" });
    let out = crate::common::denim_cmd()
        .args([
            "cc",
            one_c.to_str().unwrap(),
            "-o",
            one_bin.to_str().unwrap(),
        ])
        .output()
        .expect("denim cc one.c");
    assert!(
        out.status.success(),
        "denim cc one.c failed:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let run = Command::new(&one_bin).output().expect("run one");
    assert!(run.status.success());
    assert_eq!(String::from_utf8_lossy(&run.stdout), "one=ok\n");

    // Compile with `-c` then link objects only.
    let a_c = dir.join("a.c");
    let b_c = dir.join("b.c");
    let a_o = dir.join("a.o");
    let b_o = dir.join("b.o");
    fs::write(&a_c, "int add(int x, int y) { return x + y; }\n").expect("write a.c");
    fs::write(
        &b_c,
        "#include <stdio.h>\nint add(int, int);\nint main(void) { printf(\"sum=%d\\n\", add(20, 22)); return 0; }\n",
    )
    .expect("write b.c");
    for (src, obj) in [(&a_c, &a_o), (&b_c, &b_o)] {
        let c = crate::common::denim_cmd()
            .args([
                "cc",
                "-c",
                src.to_str().unwrap(),
                "-o",
                obj.to_str().unwrap(),
            ])
            .output()
            .expect("denim cc -c");
        assert!(c.status.success(), "{}", String::from_utf8_lossy(&c.stderr));
    }
    let ab_bin = dir.join(if cfg!(windows) { "ab.exe" } else { "ab" });
    let link = crate::common::denim_cmd()
        .args([
            "cc",
            a_o.to_str().unwrap(),
            b_o.to_str().unwrap(),
            "-o",
            ab_bin.to_str().unwrap(),
        ])
        .output()
        .expect("denim cc objects");
    assert!(
        link.status.success(),
        "{}",
        String::from_utf8_lossy(&link.stderr)
    );
    let run_ab = Command::new(&ab_bin).output().expect("run ab");
    assert!(run_ab.status.success());
    assert_eq!(String::from_utf8_lossy(&run_ab.stdout), "sum=42\n");

    // `-x c -` from stdin.
    let stdin_bin = dir.join(if cfg!(windows) { "stdin.exe" } else { "stdin" });
    let stdin_out = run_denim_with_stdin(
        &dir,
        &["cc", "-x", "c", "-", "-o", stdin_bin.to_str().unwrap()],
        "#include <stdio.h>\nint main(void) { printf(\"stdin=ok\\n\"); return 0; }\n",
    );
    assert!(
        stdin_out.status.success(),
        "denim cc -x c - failed:\n{}",
        String::from_utf8_lossy(&stdin_out.stderr)
    );
    let run_stdin = Command::new(&stdin_bin).output().expect("run stdin");
    assert!(run_stdin.status.success());
    assert_eq!(String::from_utf8_lossy(&run_stdin.stdout), "stdin=ok\n");

    // `@file` response file.
    let rsp = dir.join("args.rsp");
    let rsp_bin = dir.join(if cfg!(windows) { "rsp.exe" } else { "rsp" });
    fs::write(
        &rsp,
        format!("\"{}\" -o \"{}\"\n", one_c.display(), rsp_bin.display()),
    )
    .expect("write rsp");
    let rsp_out = crate::common::denim_cmd()
        .args(["cc", &format!("@{}", rsp.display())])
        .output()
        .expect("denim cc @rsp");
    assert!(
        rsp_out.status.success(),
        "denim cc @rsp failed:\n{}",
        String::from_utf8_lossy(&rsp_out.stderr)
    );
    let run_rsp = Command::new(&rsp_bin).output().expect("run rsp");
    assert!(run_rsp.status.success());
    assert_eq!(String::from_utf8_lossy(&run_rsp.stdout), "one=ok\n");

    // Unknown `--target` gives the same hint as `denim build`.
    let bad_target = crate::common::denim_cmd()
        .args(["cc", "--target=bogus", one_c.to_str().unwrap()])
        .output()
        .expect("denim cc --target=bogus");
    assert_eq!(bad_target.status.code(), Some(2));
    let bad_err = String::from_utf8_lossy(&bad_target.stderr);
    assert!(
        bad_err.contains("unknown target `bogus`") && bad_err.contains("windows-x86_64"),
        "{bad_err}"
    );

    // Cross-target without a bundle gives the bundled-toolchain error.
    let cross = crate::common::denim_cmd()
        .args([
            "cc",
            "--target",
            "windows-x86_64",
            "-c",
            one_c.to_str().unwrap(),
        ])
        .output()
        .expect("denim cc --target windows-x86_64");
    assert!(!cross.status.success());
    let cross_err = String::from_utf8_lossy(&cross.stderr);
    assert!(
        cross_err.contains("ships with denim"),
        "expected bundled-toolchain error, got:\n{cross_err}"
    );
}
