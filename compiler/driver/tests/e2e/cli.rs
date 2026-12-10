//! Command-line surface: `check`/`build`/`run` flags, help, `fmt`, `--emit-c`, run caching, spec-tag lookup.

use crate::common::{clang_available, temp_dir};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

#[test]
fn proto_check_build_and_report_commands() {
    if !clang_available() {
        eprintln!("skipping `proto build` test: clang not found");
        return;
    }

    let dir = temp_dir("driver-cli");
    let src_path = dir.join("sample.pk");
    let bin_path = dir.join("sample_bin");
    let src = "\
fn get_unchecked(a: []int, idx: int) -> int {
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
    fs::write(&src_path, src).expect("write sample.pk");

    // 1. `proto check` prints one quiet line with check counts.
    let check_out = crate::common::proto_cmd()
        .arg("check")
        .arg(&src_path)
        .output()
        .expect("invoke proto check");
    assert!(
        check_out.status.success(),
        "proto check failed: {}",
        String::from_utf8_lossy(&check_out.stderr)
    );
    let check_stdout = String::from_utf8_lossy(&check_out.stdout);
    assert_eq!(
        check_stdout,
        "checked sample.pk: 3 checks, 2 proved, 1 runs at runtime\n"
    );

    // 2. `proto build` produces a working executable and ends with the quiet summary line.
    let build_out = crate::common::proto_cmd()
        .arg("build")
        .arg(&src_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .expect("invoke proto build");
    assert!(
        build_out.status.success(),
        "proto build failed: {}",
        String::from_utf8_lossy(&build_out.stderr)
    );
    let build_stdout = String::from_utf8_lossy(&build_out.stdout);
    assert_eq!(
        build_stdout,
        "built sample.pk: 3 checks, 2 proved, 1 runs at runtime\n"
    );
    assert_eq!(build_stdout.lines().count(), 1);

    let exec_out = Command::new(&bin_path).output().expect("run built binary");
    assert!(exec_out.status.success());
    assert_eq!(String::from_utf8_lossy(&exec_out.stdout), "20 2\n");

    // 3. `proto report` lists unproved checks in the diagnostic frame layout.
    let report_out = crate::common::proto_cmd()
        .arg("report")
        .arg(&src_path)
        .output()
        .expect("invoke proto report");
    assert!(
        report_out.status.success(),
        "proto report failed: {}",
        String::from_utf8_lossy(&report_out.stderr)
    );
    let report_stdout = String::from_utf8_lossy(&report_out.stdout);
    assert!(
        report_stdout
            .contains("sample.pk:2:12  in get_unchecked: index could be negative, or past the end")
            && report_stdout.contains("      missing  idx >= 0, and idx < a.len")
            && report_stdout.contains("sample.pk: 3 checks, 2 proved, 1 runs at runtime"),
        "unexpected proto report output:\n{report_stdout}"
    );
    // The loop-guarded `a[i]` on line 8 must be proved, so it must NOT appear in unproved report.
    assert!(
        !report_stdout.contains("sample.pk:8"),
        "proved check on line 8 should not appear in report:\n{report_stdout}"
    );
}

#[test]
fn m5a_help_lists_only_built_commands_and_unknown_rejects_unbuilt() {
    let out = crate::common::proto_cmd()
        .arg("--help")
        .output()
        .expect("proto --help");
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
        help.contains("proto update") && help.contains("proto version"),
        "expected update/version in --help:\n{help}"
    );
    for unbuilt in ["  add ", "--sim", "--emit-c"] {
        assert!(
            !help.contains(unbuilt),
            "unexpected item `{unbuilt}` on overview --help:\n{help}"
        );
    }

    for removed in ["add", "remove"] {
        let bad = crate::common::proto_cmd()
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
    let src = dir.join("hello.pk");
    let c_out = dir.join("hello.c");
    let bin_out = dir.join("hello");
    fs::write(
        &src,
        "fn add(a: int, b: int) -> int {\n    return a + b\n}\nfn main() {\n    print(\"{add(20, 22)}\")\n}\n",
    )
    .expect("write hello.pk");

    let build = crate::common::proto_cmd()
        .args([
            "build",
            src.to_str().unwrap(),
            "--emit-c",
            c_out.to_str().unwrap(),
            "-o",
            bin_out.to_str().unwrap(),
        ])
        .output()
        .expect("proto build --emit-c");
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
        c_text.contains("proto_fn_add") && c_text.contains("int main("),
        "unexpected emitted C contents:\n{c_text}"
    );

    let run = Command::new(&bin_out).output().expect("run built binary");
    assert!(run.status.success(), "built binary failed");
    assert_eq!(String::from_utf8_lossy(&run.stdout), "42\n");

    let missing_arg = crate::common::proto_cmd()
        .args(["build", src.to_str().unwrap(), "--emit-c"])
        .output()
        .expect("proto build --emit-c missing arg");
    assert_eq!(missing_arg.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&missing_arg.stderr)
            .contains("missing output path after `--emit-c`")
    );
}

#[test]
fn b1_proto_build_carries_debug_info_and_has_one_build_mode() {
    let dir = temp_dir("b1-debug-info");
    let src = dir.join("app.pk");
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
    .expect("write app.pk");

    let build = crate::common::proto_cmd()
        .args(["build", src.to_str().unwrap(), "-o", bin.to_str().unwrap()])
        .output()
        .expect("proto build");
    assert!(
        build.status.success(),
        "proto build failed:\n{}",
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
                && text.contains("proto_fn_main")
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

    let test_out = crate::common::proto_cmd()
        .args(["test", src.to_str().unwrap()])
        .output()
        .expect("proto test");
    assert!(test_out.status.success(), "proto test failed");

    for flag in ["--release", "--debug"] {
        let rejected = crate::common::proto_cmd()
            .args(["build", flag, src.to_str().unwrap()])
            .output()
            .expect("proto build unknown flag");
        assert!(!rejected.status.success(), "expected `{flag}` rejected");
    }
}

#[test]
fn f3_proto_run_accepts_program_args_after_double_dash_and_rejects_without() {
    let dir = temp_dir("f3");

    let echo_src = dir.join("echo_args.pk");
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
    .expect("write echo_args.pk");

    // Without `--`, extra arguments are rejected with exit code 2.
    let bad = crate::common::proto_cmd()
        .args(["run", echo_src.to_str().unwrap(), "a", "b"])
        .output()
        .expect("proto run without --");
    assert_eq!(bad.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&bad.stderr).contains("unexpected argument `a`"),
        "unexpected stderr:\n{}",
        String::from_utf8_lossy(&bad.stderr)
    );

    // With `--`, arguments are forwarded to the compiled program.
    let ok = crate::common::proto_cmd()
        .args(["run", echo_src.to_str().unwrap(), "--", "a", "b"])
        .output()
        .expect("proto run with --");
    assert!(
        ok.status.success(),
        "proto run -- failed:\n{}",
        String::from_utf8_lossy(&ok.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&ok.stdout), "3\na\nb\n");

    // Works directly on the M5b exit test too: `proto run m5b_contracts.pk -- a b` traps on Range.
    let exit_pk = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("tests/run/m5b_contracts.pk");
    let trap = crate::common::proto_cmd()
        .args(["run", exit_pk.to_str().unwrap(), "--", "a", "b"])
        .output()
        .expect("proto run m5b_contracts.pk -- a b");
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

    let app_src = dir.join("echo.pk");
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
    .expect("write echo.pk");

    // 1. `proto run file.pk a b` suggests putting program args after `--`.
    let bad = crate::common::proto_cmd()
        .args(["run", app_src.to_str().unwrap(), "a", "b"])
        .output()
        .expect("proto run extra args");
    assert_eq!(bad.status.code(), Some(2));
    let bad_err = String::from_utf8_lossy(&bad.stderr);
    assert!(
        bad_err.contains("proto run: unexpected argument `a`")
            && bad_err.contains("hint: put program arguments after `--`"),
        "expected `--` hint on extra args, got:\n{bad_err}"
    );

    // 2. `proto run file.pk -- --help` still forwards `--help` to the program.
    let fwd = crate::common::proto_cmd()
        .args(["run", app_src.to_str().unwrap(), "--", "--help"])
        .output()
        .expect("proto run forwarding --help");
    assert!(
        fwd.status.success(),
        "proto run -- --help failed:\n{}",
        String::from_utf8_lossy(&fwd.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&fwd.stdout), "--help\n");

    // 3. Every subcommand supports `--help`, `-h`, and `proto help <cmd>` with identical output.
    for cmd in [
        "new", "build", "run", "test", "check", "report", "fmt", "fix", "update", "version",
    ] {
        let via_help = crate::common::proto_cmd()
            .args(["help", cmd])
            .output()
            .expect("proto help <cmd>");
        assert!(via_help.status.success());
        let help_stdout = String::from_utf8_lossy(&via_help.stdout).into_owned();
        assert!(
            help_stdout.contains(&format!("proto {cmd}")),
            "expected usage for `proto help {cmd}`, got:\n{help_stdout}"
        );
        for flag in ["--help", "-h"] {
            if cmd == "version" {
                continue;
            }
            let out = crate::common::proto_cmd()
                .args([cmd, flag])
                .output()
                .expect("proto subcommand help");
            let stdout = String::from_utf8_lossy(&out.stdout);
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(
                out.status.success(),
                "`proto {cmd} {flag}` failed (code {:?}):\nstdout: {stdout}\nstderr: {stderr}",
                out.status.code()
            );
            assert_eq!(
                stdout, help_stdout,
                "`proto {cmd} {flag}` must match `proto help {cmd}`"
            );
            assert!(
                !stderr.contains("unknown flag"),
                "`proto {cmd} {flag}` unexpectedly complained about unknown flag:\n{stderr}"
            );
        }
    }
}

#[test]
fn proto_fmt_exp15_commas_preserves_layout_and_is_idempotent() {
    let dir = temp_dir("driver-fmt");

    let path = dir.join("fmt_demo.pk");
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
    fs::write(&path, before).expect("write fmt_demo.pk");

    let first = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["fmt", "fmt_demo.pk"])
        .output()
        .expect("invoke proto fmt");
    assert!(
        first.status.success(),
        "proto fmt failed: {}",
        String::from_utf8_lossy(&first.stderr)
    );
    let after_first = fs::read_to_string(&path).expect("read formatted file");
    assert_eq!(after_first, expected);

    // Idempotency: running `proto fmt` a second time makes zero changes.
    let second = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["fmt", "fmt_demo.pk"])
        .output()
        .expect("invoke proto fmt twice");
    assert!(second.status.success());
    let after_second = fs::read_to_string(&path).expect("read second formatted file");
    assert_eq!(after_second, after_first);
}

#[test]
fn proto_run_caches_one_binary_per_file_and_rebuilds_only_on_change() {
    if !clang_available() {
        eprintln!("skipping `proto run` cache test: clang not found");
        return;
    }

    let dir = temp_dir("driver-run-cache");
    let cache_dir = dir.join("cache");
    let empty_bin_dir = dir.join("no_clang_path");
    fs::create_dir_all(&cache_dir).expect("create cache dir");
    fs::create_dir_all(&empty_bin_dir).expect("create empty PATH dir");

    let src_path = dir.join("app.pk");
    let write_ver = |tag: &str| {
        let src = format!("fn main() {{\n    print(\"{tag}\")\n}}\n");
        fs::write(&src_path, src).expect("write app.pk");
    };
    let count_cached_binaries = || -> (usize, usize) {
        let mut bins = 0usize;
        let mut stamps = 0usize;
        for entry in fs::read_dir(&cache_dir).expect("read cache dir") {
            let path = entry.expect("dir entry").path();
            if path.extension().and_then(|s| s.to_str()) == Some("hash") {
                stamps += 1;
            } else if path.extension().and_then(|s| s.to_str()) == Some("dSYM") {
                // macOS `clang -g` writes a companion `.dSYM` bundle alongside the binary.
            } else {
                bins += 1;
            }
        }
        (bins, stamps)
    };

    // Run 1: builds binary and caches it.
    write_ver("v0");
    let run1 = crate::common::proto_cmd()
        .env("PROTO_CACHE_DIR", &cache_dir)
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
    let run2 = crate::common::proto_cmd()
        .env("PROTO_CACHE_DIR", &cache_dir)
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
        let out = crate::common::proto_cmd()
            .env("PROTO_CACHE_DIR", &cache_dir)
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
}

#[test]
fn cli_short_flag_renders_diff_form_for_check_build_and_run() {
    let dir = temp_dir("driver-short-flag");

    let src_path = dir.join("bad.pk");
    let src = "\
fn inc(mut x: int) {
    x += 1
}
fn main() {
    mut n := 0
    inc(n)
}
";
    fs::write(&src_path, src).expect("write bad.pk");

    for subcmd in ["check", "build", "run"] {
        let out = crate::common::proto_cmd()
            .current_dir(&dir)
            .args([subcmd, "--short", "bad.pk"])
            .output()
            .expect("invoke proto with --short");
        assert!(
            !out.status.success(),
            "`proto {subcmd} --short` should fail on bad.pk"
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(
            stderr,
            "\
bad.pk:6:9: `inc` changes its argument `x`, so mark it `mut` here (parameter declared `mut` on line 1)
  - inc(n)
  + inc(mut n)
",
            "unexpected `proto {subcmd} --short` output"
        );
    }

    // Verify `Env` is removed (rejected cleanly as unknown type / `main` takes no params).
    let env_only_path = dir.join("env_only.pk");
    fs::write(&env_only_path, "fn main(env: Env) {\n    _ := env\n}\n").expect("write env_only.pk");
    let env_out = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["check", "env_only.pk"])
        .output()
        .expect("invoke proto check env_only.pk");
    assert!(!env_out.status.success());
    let env_stderr = String::from_utf8_lossy(&env_out.stderr);
    assert!(
        env_stderr.contains("unknown type `Env`")
            && env_stderr.contains("`main` takes no parameters"),
        "expected Env removal errors:\n{env_stderr}"
    );
}

fn run_proto_with_stdin(dir: &Path, args: &[&str], stdin_text: &str) -> std::process::Output {
    use std::io::Write as _;
    use std::process::Stdio;

    let mut child = crate::common::proto_cmd()
        .current_dir(dir)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn proto");
    child
        .stdin
        .take()
        .expect("stdin pipe")
        .write_all(stdin_text.as_bytes())
        .expect("write stdin");
    child.wait_with_output().expect("wait proto")
}

#[test]
fn s1_check_json_error_with_fix_and_utf8_byte_cols_snapshot() {
    let dir = temp_dir("s1_json_err_fix");
    let src_path = dir.join("err_fix.pk");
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
    .expect("write err_fix.pk");

    let out = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["check", "--json", "err_fix.pk"])
        .output()
        .expect("proto check --json");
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
      "file": "err_fix.pk",
      "diagnostics": [
        {
          "severity": "error",
          "file": "err_fix.pk",
          "line": 5,
          "col": 5,
          "end_line": 5,
          "end_col": 6,
          "message": "`x` is fixed and cannot be changed",
          "context": null,
          "labels": [
            {"file": "err_fix.pk", "line": 4, "col": 5, "end_line": 4, "end_col": 6, "text": "declared without `mut` here"}
          ],
          "fixes": [
            {"file": "err_fix.pk", "line": 4, "text": "    mut x := 1"}
          ],
          "known": [],
          "missing": null,
          "hint": null
        }
      ],
      "checks": [],
      "outline": [
        {"file": "err_fix.pk", "name": "main", "kind": "fn", "line": 1, "col": 1, "end_line": 6, "signature": "fn main()"}
      ]
    }
    "#);

    // Also verify 1-based UTF-8 byte columns on a line with a multi-byte character before the span.
    let utf8_out = run_proto_with_stdin(
        &dir,
        &["check", "--json", "--stdin", "utf8.pk"],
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
struct Counter { pub n: int }
impl Counter {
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
  "file": "rich.pk",
  "diagnostics": [
    {
      "severity": "hint",
      "file": "rich.pk",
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
      "file": "rich.pk",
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
      "file": "rich.pk",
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
      "file": "rich.pk",
      "line": 10,
      "col": 5,
      "end_line": 10,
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
      "file": "rich.pk",
      "line": 10,
      "col": 5,
      "kind": "assert",
      "proved": false,
      "known": ["x == y (line 9)"],
      "missing": null
    },
    {
      "file": "rich.pk",
      "line": 14,
      "col": 12,
      "kind": "bounds",
      "proved": false,
      "known": ["a.len >= 0"],
      "missing": "idx >= 0, and idx < a.len"
    },
    {
      "file": "rich.pk",
      "line": 19,
      "col": 5,
      "kind": "overflow",
      "proved": true,
      "known": [],
      "missing": null
    },
    {
      "file": "rich.pk",
      "line": 20,
      "col": 14,
      "kind": "bounds",
      "proved": true,
      "known": [],
      "missing": null
    }
  ],
  "outline": [
    {"file": "rich.pk", "name": "LIMIT", "kind": "const", "line": 1, "col": 1, "end_line": 1, "signature": "const LIMIT = 10"},
    {"file": "rich.pk", "name": "Small", "kind": "type", "line": 2, "col": 1, "end_line": 2, "signature": "type Small = int in 0..=10"},
    {"file": "rich.pk", "name": "Mode", "kind": "enum", "line": 3, "col": 1, "end_line": 3, "signature": "enum Mode"},
    {"file": "rich.pk", "name": "Counter", "kind": "struct", "line": 4, "col": 1, "end_line": 4, "signature": "struct Counter"},
    {"file": "rich.pk", "name": "Counter.inc", "kind": "method", "line": 6, "col": 5, "end_line": 6, "signature": "pub fn inc(mut self)"},
    {"file": "rich.pk", "name": "check_later", "kind": "fn", "line": 8, "col": 1, "end_line": 12, "signature": "pub fn check_later(x: int) -> int"},
    {"file": "rich.pk", "name": "get_unchecked", "kind": "fn", "line": 13, "col": 1, "end_line": 15, "signature": "fn get_unchecked(a: []int, idx: int) -> int"},
    {"file": "rich.pk", "name": "main", "kind": "fn", "line": 16, "col": 1, "end_line": 23, "signature": "fn main()"},
    {"file": "rich.pk", "name": "smoke", "kind": "test", "line": 24, "col": 1, "end_line": 26, "signature": "test \"smoke\""}
  ]
}"#;

#[test]
fn s1_check_json_hint_unproved_check_and_outline_snapshot() {
    let dir = temp_dir("s1_json_rich");
    let src_path = dir.join("rich.pk");
    fs::write(&src_path, S1_RICH_SRC).expect("write rich.pk");

    let out = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["check", "--json", "rich.pk"])
        .output()
        .expect("proto check --json rich.pk");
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
    let stale = dir.join("draft.pk");
    fs::write(&stale, "fn main( {\n").expect("write broken draft.pk");
    let unsaved = "fn add(a: int, b: int) -> int {\n    return a + b\n}\n\nfn main() {\n    print(\"{add(1, 2)}\")\n}\n";
    let out = run_proto_with_stdin(&dir, &["check", "--json", "--stdin", "draft.pk"], unsaved);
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
      "file": "draft.pk",
      "diagnostics": [],
      "checks": [
        {
          "file": "draft.pk",
          "line": 2,
          "col": 12,
          "kind": "overflow",
          "proved": false,
          "known": [],
          "missing": "a + b fits in int"
        }
      ],
      "outline": [
        {"file": "draft.pk", "name": "add", "kind": "fn", "line": 1, "col": 1, "end_line": 3, "signature": "fn add(a: int, b: int) -> int"},
        {"file": "draft.pk", "name": "main", "kind": "fn", "line": 5, "col": 1, "end_line": 7, "signature": "fn main()"}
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
        pkg_dir.join("src/helper.pk"),
        "fn secret() -> int {\n    return 42\n}\n",
    )
    .expect("write src/helper.pk");
    fs::write(pkg_dir.join("src/main.pk"), "fn main() { bad_symbol }\n")
        .expect("write broken src/main.pk");

    let pkg_stdin = "fn main() {\n    print(\"{secret()}\")\n}\n";
    let pkg_out = run_proto_with_stdin(
        &dir,
        &["check", "--json", "--stdin", "mypkg/src/main.pk"],
        pkg_stdin,
    );
    assert!(
        pkg_out.status.success(),
        "expected package --stdin check to resolve src/helper.pk:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&pkg_out.stdout),
        String::from_utf8_lossy(&pkg_out.stderr)
    );
    let pkg_json = String::from_utf8_lossy(&pkg_out.stdout);
    assert!(
        pkg_json.contains("\"file\": \"mypkg/src/main.pk\""),
        "{pkg_json}"
    );
    assert!(pkg_json.contains("\"diagnostics\": []"), "{pkg_json}");
    assert!(
        !pkg_dir.join("package.lock").exists(),
        "--stdin should not write package.lock"
    );

    // 3. `proto fmt --stdin` prints formatted source to stdout and rejects syntax errors.
    let messy = "\tfn  main(){\n        x:=1+2\n        print(  \"{x}\"  )\n}\n";
    let expected_fmt = "fn main() {\n    x := 1 + 2\n    print(\"{x}\")\n}\n";
    let fmt_ok = run_proto_with_stdin(&dir, &["fmt", "--stdin"], messy);
    assert!(
        fmt_ok.status.success(),
        "proto fmt --stdin failed:\n{}",
        String::from_utf8_lossy(&fmt_ok.stderr)
    );
    let formatted = String::from_utf8_lossy(&fmt_ok.stdout);
    assert_eq!(formatted, expected_fmt);

    // 4. `proto check --stdin` works with no dummy path argument.
    let chk_stdin_only = run_proto_with_stdin(&dir, &["check", "--stdin"], expected_fmt);
    assert!(
        chk_stdin_only.status.success(),
        "proto check --stdin (no path) failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&chk_stdin_only.stdout),
        String::from_utf8_lossy(&chk_stdin_only.stderr)
    );

    let fmt_err = run_proto_with_stdin(&dir, &["fmt", "--stdin"], "fn main( {\n");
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
        runner_dir.join("src/runner.pk"),
        "\
use std.proc

pub fn ping() -> Result[proc.Output, proc.Error] {
    return proc.run(proc.Cmd{
        bin: \"/bin/echo\",
        args: list(\"ok\"),
        dir: None,
        input: \"\",
    })
}
",
    )
    .expect("write runner/src/runner.pk");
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
        app_dir.join("src/main.pk"),
        "\
use runner

fn main() {
    _ := runner.ping()
}
",
    )
    .expect("write app/src/main.pk");

    let out = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["check", "--json", "app/src/main.pk"])
        .output()
        .expect("proto check --json app/src/main.pk");
    assert_eq!(out.status.code(), Some(1));
    assert!(out.stderr.is_empty());
    let json = String::from_utf8_lossy(&out.stdout);
    insta::assert_snapshot!(json, @r#"
    {
      "version": 1,
      "file": "app/src/main.pk",
      "diagnostics": [
        {
          "severity": "error",
          "file": "runner/src/runner.pk",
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
      "outline": [
        {"file": "app/src/main.pk", "name": "main", "kind": "fn", "line": 3, "col": 1, "end_line": 5, "signature": "fn main()"}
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
        pkg_dir.join("src/helper.pk"),
        "fn helper() -> int {\n    return 1\n}\n",
    )
    .expect("write src/helper.pk");
    fs::write(
        pkg_dir.join("src/main.pk"),
        "fn main() {\n    print(\"{helper()}\")\n}\n",
    )
    .expect("write src/main.pk");

    // 1. Folder target: top-level `file` is the folder path; outline covers every file.
    let folder_out = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["check", "--json", "app"])
        .output()
        .expect("proto check --json app");
    assert!(folder_out.status.success());
    let folder_json = String::from_utf8_lossy(&folder_out.stdout);
    insta::assert_snapshot!(folder_json, @r#"
    {
      "version": 1,
      "file": "app",
      "diagnostics": [],
      "checks": [],
      "outline": [
        {"file": "app/src/helper.pk", "name": "helper", "kind": "fn", "line": 1, "col": 1, "end_line": 3, "signature": "fn helper() -> int"},
        {"file": "app/src/main.pk", "name": "main", "kind": "fn", "line": 1, "col": 1, "end_line": 3, "signature": "fn main()"}
      ]
    }
    "#);

    // 2. Sibling file broken when checking app/src/helper.pk via --stdin: diagnostic points at app/src/main.pk.
    let broken_helper = "fn helper(x: int) -> int {\n    return x\n}\n";
    let stdin_out = run_proto_with_stdin(
        &dir,
        &["check", "--json", "--stdin", "app/src/helper.pk"],
        broken_helper,
    );
    assert_eq!(stdin_out.status.code(), Some(1));
    let stdin_json = String::from_utf8_lossy(&stdin_out.stdout);
    insta::assert_snapshot!(stdin_json, @r#"
    {
      "version": 1,
      "file": "app/src/helper.pk",
      "diagnostics": [
        {
          "severity": "error",
          "file": "app/src/main.pk",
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
      "outline": [
        {"file": "app/src/helper.pk", "name": "helper", "kind": "fn", "line": 1, "col": 1, "end_line": 3, "signature": "fn helper(x: int) -> int"},
        {"file": "app/src/main.pk", "name": "main", "kind": "fn", "line": 1, "col": 1, "end_line": 3, "signature": "fn main()"}
      ]
    }
    "#);
}

#[test]
fn s4_check_json_unused_use_delete_fix_snapshot() {
    let dir = temp_dir("s4_unused_use_json");
    let unused_path = dir.join("unused.pk");
    fs::write(&unused_path, "use std.fs\n\nfn main() {}\n").expect("write unused.pk");
    let unused_out = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["check", "--json", "unused.pk"])
        .output()
        .expect("proto check --json unused.pk");
    assert_eq!(unused_out.status.code(), Some(0));
    let unused_json = String::from_utf8_lossy(&unused_out.stdout);
    insta::assert_snapshot!(unused_json, @r#"
    {
      "version": 1,
      "file": "unused.pk",
      "diagnostics": [
        {
          "severity": "hint",
          "file": "unused.pk",
          "line": 1,
          "col": 1,
          "end_line": 1,
          "end_col": 11,
          "message": "unused import `std.fs`",
          "context": null,
          "labels": [],
          "fixes": [
            {"file": "unused.pk", "line": 1, "text": null}
          ],
          "known": [],
          "missing": null,
          "hint": null
        }
      ],
      "checks": [],
      "outline": [
        {"file": "unused.pk", "name": "main", "kind": "fn", "line": 3, "col": 1, "end_line": 3, "signature": "fn main()"}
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
        strict_dir.join("src/main.pk"),
        "\
fn get(a: []int, idx: int) -> int {
    return a[idx]
}

fn main() {
    xs := [1, 2, 3]
    _ := get(xs, 1)
}
",
    )
    .expect("write src/main.pk");

    let strict_out = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["check", "--json", "strict/src/main.pk"])
        .output()
        .expect("proto check --json strict/src/main.pk");
    assert_eq!(strict_out.status.code(), Some(1));
    let strict_json = String::from_utf8_lossy(&strict_out.stdout);
    insta::assert_snapshot!(strict_json, @r#"
    {
      "version": 1,
      "file": "strict/src/main.pk",
      "diagnostics": [
        {
          "severity": "error",
          "file": "strict/src/main.pk",
          "line": 2,
          "col": 12,
          "end_line": 2,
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
          "file": "strict/src/main.pk",
          "line": 2,
          "col": 12,
          "kind": "bounds",
          "proved": false,
          "known": ["a.len >= 0"],
          "missing": "idx >= 0, and idx < a.len"
        }
      ],
      "outline": [
        {"file": "strict/src/main.pk", "name": "get", "kind": "fn", "line": 1, "col": 1, "end_line": 3, "signature": "fn get(a: []int, idx: int) -> int"},
        {"file": "strict/src/main.pk", "name": "main", "kind": "fn", "line": 5, "col": 1, "end_line": 8, "signature": "fn main()"}
      ]
    }
    "#);
}

#[test]
fn s4_hint_plus_move_error_printed_in_both_text_and_json() {
    let dir = temp_dir("s4_hint_and_move");
    let src_path = dir.join("both.pk");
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
    xs := list(1, 2)
    consume(own xs)
    _ := xs.len
}
",
    )
    .expect("write both.pk");

    // Text mode prints BOTH the sema hint and the later move error.
    let text_out = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["check", "both.pk"])
        .output()
        .expect("proto check both.pk");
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
    let json_out = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["check", "--json", "both.pk"])
        .output()
        .expect("proto check --json both.pk");
    assert_eq!(json_out.status.code(), Some(1));
    assert!(json_out.stderr.is_empty());
    let json = String::from_utf8_lossy(&json_out.stdout);
    insta::assert_snapshot!(json, @r#"
    {
      "version": 1,
      "file": "both.pk",
      "diagnostics": [
        {
          "severity": "hint",
          "file": "both.pk",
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
          "file": "both.pk",
          "line": 15,
          "col": 10,
          "end_line": 15,
          "end_col": 16,
          "message": "use of moved value `xs`",
          "context": null,
          "labels": [
            {"file": "both.pk", "line": 15, "col": 10, "end_line": 15, "end_col": 16, "text": "`xs` was already moved"},
            {"file": "both.pk", "line": 14, "col": 5, "end_line": 14, "end_col": 20, "text": "moved on line 14"}
          ],
          "fixes": [],
          "known": [],
          "missing": null,
          "hint": "call `xs.clone()` before moving it, or do not use `xs` after line 14"
        }
      ],
      "checks": [],
      "outline": [
        {"file": "both.pk", "name": "check_later", "kind": "fn", "line": 1, "col": 1, "end_line": 5, "signature": "pub fn check_later(x: int) -> int"},
        {"file": "both.pk", "name": "consume", "kind": "fn", "line": 7, "col": 1, "end_line": 9, "signature": "fn consume(own xs: [..]int)"},
        {"file": "both.pk", "name": "main", "kind": "fn", "line": 11, "col": 1, "end_line": 16, "signature": "fn main()"}
      ]
    }
    "#);
}

#[test]
fn s4_check_json_proof_store_warm_preserves_known_and_missing() {
    let dir = temp_dir("s4_json_proof_store");
    let store_dir = dir.join("proof_store");
    let src_path = dir.join("unproved.pk");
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
    .expect("write unproved.pk");

    let run1 = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .env("PROTO_PROOF_STORE_DIR", &store_dir)
        .args(["check", "--json", "unproved.pk"])
        .output()
        .expect("proto check --json run 1");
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

    let run2 = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .env("PROTO_PROOF_STORE_DIR", &store_dir)
        .args(["check", "--json", "unproved.pk"])
        .output()
        .expect("proto check --json run 2");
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
fn r8_proto_cmd_disables_default_proof_store() {
    let dir = temp_dir("r8_no_store");
    let fake_home = dir.join("fake_home");
    let fake_xdg = dir.join("fake_xdg");
    fs::create_dir_all(&fake_home).expect("mkdir fake_home");
    fs::create_dir_all(&fake_xdg).expect("mkdir fake_xdg");
    let src = dir.join("p.pk");
    fs::write(
        &src,
        "fn main() {\n    xs := [1, 2, 3]\n    print(\"{xs[1]}\")\n}\n",
    )
    .expect("write p.pk");

    let out = crate::common::proto_cmd()
        .env("HOME", &fake_home)
        .env("XDG_CACHE_HOME", &fake_xdg)
        .args(["check", src.to_str().unwrap()])
        .output()
        .expect("proto check via proto_cmd");
    assert!(
        out.status.success(),
        "proto check failed:\n{}",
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
        "proto_cmd() must set PROTO_PROOF_STORE_DIR=off and write nothing to user cache dirs"
    );
}

#[test]
fn proto_help_version_unknown_command_and_closing_line_no_color_piped() {
    // 1. Bare `proto`, `proto help`, `--help`, and `-h` print the same 80-col grouped overview.
    let bare = crate::common::proto_cmd().output().expect("proto");
    assert!(bare.status.success());
    let overview = String::from_utf8_lossy(&bare.stdout).into_owned();
    assert!(!overview.contains('\x1b'), "piped help must emit no ANSI");
    for line in overview.lines() {
        assert!(line.chars().count() <= 80, "line > 80 cols: {line}");
    }
    for args in [&["help"][..], &["--help"], &["-h"]] {
        let out = crate::common::proto_cmd()
            .args(args)
            .output()
            .expect("help");
        assert!(out.status.success());
        assert_eq!(String::from_utf8_lossy(&out.stdout), overview);
    }

    // 2. `proto version` prints version, commit hash (+dirty if dirty), and runtime mtime.
    let ver = crate::common::proto_cmd()
        .arg("version")
        .output()
        .expect("proto version");
    assert!(ver.status.success());
    let ver_out = String::from_utf8_lossy(&ver.stdout);
    let ver_line = ver_out.trim_end();
    assert!(
        ver_line.starts_with("proto ") && ver_line.contains(", built ") && ver_line.ends_with(')'),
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
    let typo = crate::common::proto_cmd()
        .args(["buld", "test.pk"])
        .output()
        .expect("proto buld");
    assert_eq!(typo.status.code(), Some(2));
    let typo_err = String::from_utf8_lossy(&typo.stderr);
    assert!(
        typo_err.contains("proto: unknown command `buld`")
            && typo_err.contains("  fix │ proto build test.pk"),
        "unexpected typo output:\n{typo_err}"
    );

    // 4. Multi-error build output has leading/trailing blank line, 2 blank lines between messages,
    //    closing `not built` line, and zero ANSI escapes when piped or under NO_COLOR.
    let dir = temp_dir("closing-line");
    let bad_pk = dir.join("bad.pk");
    fs::write(&bad_pk, "fn main() {\n    let x = 1\n    y := 2;\n}\n").expect("write bad.pk");
    let built = crate::common::proto_cmd()
        .env("NO_COLOR", "1")
        .args(["build", bad_pk.to_str().unwrap()])
        .output()
        .expect("proto build bad.pk");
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
        stderr.contains("\nbad.pk: 2 errors, not built\n\n"),
        "expected closing line:\n{stderr}"
    );
}

#[test]
fn proto_new_output_for_named_dir_and_dot() {
    let dir = temp_dir("new-output");

    let out1 = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["new", "my_app"])
        .output()
        .expect("proto new my_app");
    assert!(
        out1.status.success(),
        "{}",
        String::from_utf8_lossy(&out1.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out1.stdout),
        "created  my_app/package.toml\ncreated  my_app/src/main.pk\n\n  cd my_app\n  proto run\n"
    );

    let dot_dir = dir.join("dot_app");
    fs::create_dir_all(&dot_dir).expect("mkdir dot_app");
    let out2 = crate::common::proto_cmd()
        .current_dir(&dot_dir)
        .args(["new", "."])
        .output()
        .expect("proto new .");
    assert!(
        out2.status.success(),
        "{}",
        String::from_utf8_lossy(&out2.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out2.stdout),
        "created  package.toml\ncreated  src/main.pk\n\n  proto run\n"
    );
    let toml = fs::read_to_string(dot_dir.join("package.toml")).expect("read package.toml");
    assert!(toml.contains("name = \"dot_app\""), "got:\n{toml}");
}

#[test]
fn check_json_complete_std_module_type_and_value_members() {
    let dir = temp_dir("check_complete");

    // 1. `use std.` lists real stdlib packages (excluding internal `core`).
    let use_out = run_proto_with_stdin(
        &dir,
        &["check", "--json", "--complete", "1:9", "--stdin", "a.pk"],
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

    // 2. Value dot completion infers receiver type (`io.Stream`) and lists methods.
    let val_src = "use std.io\nfn main() {\n    s := io.stdout()\n    s.\n}\n";
    let val_out = run_proto_with_stdin(
        &dir,
        &["check", "--json", "--complete", "4:7", "--stdin", "a.pk"],
        val_src,
    );
    assert!(val_out.status.success());
    let val_json = String::from_utf8_lossy(&val_out.stdout);
    assert!(
        val_json.contains("\"label\":\"write\"")
            && val_json.contains("\"label\":\"read\"")
            && val_json.contains("\"label\":\"close\""),
        "unexpected Stream completions:\n{val_json}"
    );
}

#[cfg(unix)]
#[test]
fn non_utf8_args_after_dash_dash_reach_program_without_driver_panic() {
    use std::ffi::OsStr;
    use std::os::unix::ffi::OsStrExt;

    let dir = temp_dir("non_utf8_args");
    let pk = dir.join("envp.pk");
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
    let out = crate::common::proto_cmd()
        .arg("run")
        .arg(&pk)
        .arg("--")
        .arg(bad_arg)
        .env("PROTO_CACHE_DIR", dir.join("cache"))
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "proto run with non-UTF-8 arg failed:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout), "2:2:255:254\n");

    // Non-UTF-8 unknown command / flag must return clean error, never panic.
    let bad_cmd = crate::common::proto_cmd().arg(bad_arg).output().unwrap();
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
        pkg.join("src/helper.pk"),
        "pub fn greet(\n    x: int,\n    y: int,\n) -> int {\n    return x + y\n}\nfn unused_fn() -> int { return 1 }\n",
    )
    .unwrap();
    fs::write(
        pkg.join("src/main.pk"),
        "fn main() {\n    print(\"{greet(2, 3)}\")\n}\ntest \"ok\" { assert(greet(1, 2) == 3) }\n",
    )
    .unwrap();

    // 1. `--emit-c` outside `c/` does not break later builds, and two builds give identical bytes.
    let bin1 = dir.join("bin1");
    let bin2 = dir.join("bin2");
    let b1 = crate::common::proto_cmd()
        .current_dir(&pkg)
        .args(["build", "--emit-c", "c1.c", "-o", bin1.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        b1.status.success(),
        "first build --emit-c failed:\n{}",
        String::from_utf8_lossy(&b1.stderr)
    );
    let b2 = crate::common::proto_cmd()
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
    let run_sub = crate::common::proto_cmd()
        .current_dir(&dir)
        .env("PROTO_CACHE_DIR", dir.join("cache"))
        .args(["run", "app/src"])
        .output()
        .unwrap();
    assert!(
        run_sub.status.success(),
        "proto run app/src failed:\n{}",
        String::from_utf8_lossy(&run_sub.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run_sub.stdout), "5\n");

    // 3. `proto run` shows hints on both cold and cached runs, and `proto run src/helper.pk` names package.
    let run_helper = crate::common::proto_cmd()
        .current_dir(&pkg)
        .env("PROTO_CACHE_DIR", dir.join("cache"))
        .args(["run", "src/helper.pk"])
        .output()
        .unwrap();
    assert!(run_helper.status.success());
    let helper_err = String::from_utf8_lossy(&run_helper.stderr);
    assert!(
        helper_err.contains("belongs to package `app`")
            && helper_err.contains("unused function `unused_fn`"),
        "expected package note and cached hint:\n{helper_err}"
    );
    let run_cached = crate::common::proto_cmd()
        .current_dir(&pkg)
        .env("PROTO_CACHE_DIR", dir.join("cache"))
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
        pkg.join("src/helper.pk"),
        "pub fn greet(x: int, y: int) -> int {\n    return x + y\n}\n",
    )
    .unwrap();
    fs::write(
        pkg.join("src/main.pk"),
        "fn main() { print(\"{greet(2, 3)}\") }\ntest \"ok\" { assert(greet(1, 2) == 3) }\n",
    )
    .unwrap();

    // 4. `proto test nosuchfilter` exits 1.
    let bad_test = crate::common::proto_cmd()
        .current_dir(&pkg)
        .args(["test", "nosuchfilter"])
        .output()
        .unwrap();
    assert_eq!(bad_test.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&bad_test.stdout).contains("0 tests matched `nosuchfilter`"));

    // 5. `proto new ""` is refused.
    let empty_new = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["new", ""])
        .output()
        .unwrap();
    assert!(!empty_new.status.success());

    // 6. `proto report file:line` works without column.
    let rep = crate::common::proto_cmd()
        .current_dir(&pkg)
        .args(["report", "src/helper.pk:2"])
        .output()
        .unwrap();
    assert!(
        rep.status.success(),
        "proto report file:line failed:\n{}",
        String::from_utf8_lossy(&rep.stderr)
    );
    assert!(String::from_utf8_lossy(&rep.stdout).contains("overflow"));

    // 7. `proto check --stdin` works without dummy path and outline has whole multi-line signature.
    let stdin_chk = run_proto_with_stdin(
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

    // 1. Misplaced file outside `src/` (repro: `walker/pathprobe.pk`), via both folder and `--stdin` on `src/main.pk`.
    let walker = dir.join("walker");
    fs::create_dir_all(walker.join("src")).unwrap();
    fs::write(
        walker.join("package.toml"),
        "[package]\nname = \"walker\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(walker.join("src/main.pk"), "fn main() {}\n").unwrap();
    fs::write(walker.join("pathprobe.pk"), "fn main() {}\n").unwrap();

    let misplaced_dir = crate::common::proto_cmd()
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
            && m_json.contains("\"file\": \"walker/pathprobe.pk\"")
            && m_json.contains("\"line\": 1")
            && m_json.contains("belongs in `src/`")
            && m_json.contains("\"text\": \"move it to walker/src/pathprobe.pk\""),
        "unexpected misplaced-file JSON:\n{m_json}"
    );

    let misplaced_stdin = run_proto_with_stdin(
        &dir,
        &["check", "--json", "--stdin", "walker/src/main.pk"],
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
        ms_json.contains("\"file\": \"walker/pathprobe.pk\"")
            && ms_json.contains("belongs in `src/`")
            && ms_json.contains("\"text\": \"move it to walker/src/pathprobe.pk\""),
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
    fs::write(bad_toml.join("src/main.pk"), "fn main() {}\n").unwrap();

    let toml_out = crate::common::proto_cmd()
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
    fs::write(missing_dep.join("src/main.pk"), "fn main() {}\n").unwrap();

    let dep_out = crate::common::proto_cmd()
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
    let dep_notoml = crate::common::proto_cmd()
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
    let nopkg_cwd = crate::common::proto_cmd()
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
            && np_json.contains("\"text\": \"proto new <name>\""),
        "unexpected no-package JSON:\n{np_json}"
    );

    let nopkg_arg = crate::common::proto_cmd()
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

    // 5. Stale `package.lock` also emits JSON on stdout with `proto update` in `fixes`.
    let lock_pkg = dir.join("stale_lock");
    fs::create_dir_all(lock_pkg.join("src")).unwrap();
    fs::write(
        lock_pkg.join("package.toml"),
        "[package]\nname = \"stale_lock\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(lock_pkg.join("src/main.pk"), "fn main() {}\n").unwrap();
    fs::write(
        lock_pkg.join("package.lock"),
        "[[package]]\nname = \"other\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    let lock_out = crate::common::proto_cmd()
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
            && lk_json.contains("\"text\": \"proto update\""),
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
    fs::write(pkg.join("src/main.pk"), "fn main() {}\n").unwrap();
    fs::write(
        pkg.join("package.lock"),
        "\
toolchain = \"proto 0.0.0\"

[[package]]
name = \"bad_lock\"
version = \"0.1.0\"
hash = \"fnv1a:00000000000000000000000000000000\"
caps = []

bad = [oops]
",
    )
    .unwrap();

    let json_out = crate::common::proto_cmd()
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
            && json_text.contains("\"text\": \"proto update\""),
        "unexpected unparsable-lock JSON:\n{json_text}"
    );

    let text_out = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["check", "bad_lock"])
        .output()
        .unwrap();
    assert_eq!(text_out.status.code(), Some(1));
    assert!(text_out.stdout.is_empty());
    let stderr = String::from_utf8_lossy(&text_out.stderr);
    assert_eq!(
        stderr, "bad_lock/package.lock:9: not a valid lockfile\n  fix │ proto update\n",
        "plain-text lockfile error must show file:line, message, and fix line"
    );
}

fn emit_single_file_c_for_fmt(file_name: &str, source: &str) -> String {
    let checked = proto_sema::check(source);
    assert!(
        checked.errors.is_empty(),
        "{file_name}: sema failed after fmt: {:?}",
        checked.errors
    );
    let mut mir = proto_mir::lower(file_name, source, &checked.module);
    let check_errs = proto_check::check_module(source, &mut mir);
    assert!(
        check_errs.is_empty(),
        "{file_name}: check failed after fmt: {check_errs:?}"
    );
    let (_, cert) = proto_prove::prove_module_with_cert(&mut mir);
    let cert_report = proto_certify::certify_module(&mut mir, &cert);
    assert_eq!(
        cert_report.rejected_checks, 0,
        "{file_name}: certify failed"
    );
    proto_lower::lower_module(&mut mir, proto_lower::LowerOptions::default());
    proto_cgen::emit_c(&mir)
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
        let out = crate::common::proto_cmd()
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

    let before = try_emit_c(&dir.join("before.c"), &dir.join("before_bin"));
    let mut pk_files = Vec::new();
    let mut stack = vec![copy.clone()];
    while let Some(d) = stack.pop() {
        for entry in fs::read_dir(&d).unwrap() {
            let p = entry.unwrap().path();
            if p.is_dir() {
                stack.push(p);
            } else if p.extension().and_then(|s| s.to_str()) == Some("pk") {
                pk_files.push(p);
            }
        }
    }
    pk_files.sort();
    assert!(!pk_files.is_empty(), "{label}: no .pk files found");

    for pk in &pk_files {
        let src = fs::read_to_string(pk).unwrap();
        let fmt1 = proto_syntax::format_source(&src)
            .unwrap_or_else(|e| panic!("{label}: {}: fmt1 failed: {e:?}", pk.display()));
        let fmt2 = proto_syntax::format_source(&fmt1)
            .unwrap_or_else(|e| panic!("{label}: {}: fmt2 failed: {e:?}", pk.display()));
        assert_eq!(fmt2, fmt1, "{label}: {}: fmt not idempotent", pk.display());
        fs::write(pk, &fmt1).unwrap();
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
        .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("pk"))
        .collect();
    for port_dir in ["../../tests/ports/jsmn", "../../tests/ports/puff"] {
        for entry in fs::read_dir(manifest_dir.join(port_dir)).unwrap() {
            let p = entry.unwrap().path();
            if p.extension().and_then(|s| s.to_str()) == Some("pk") {
                single_files.push(p);
            }
        }
    }
    single_files.sort();
    assert!(!single_files.is_empty());

    for path in &single_files {
        let fname = path.file_name().unwrap().to_str().unwrap();
        let src = fs::read_to_string(path).unwrap();
        let fmt1 = proto_syntax::format_source(&src)
            .unwrap_or_else(|e| panic!("{fname}: fmt1 failed: {e:?}"));
        let fmt2 = proto_syntax::format_source(&fmt1)
            .unwrap_or_else(|e| panic!("{fname}: fmt2 failed: {e:?}"));
        assert_eq!(fmt2, fmt1, "{fname}: fmt not idempotent");
        if fmt1 != src {
            let c_before = emit_single_file_c_for_fmt(fname, &src);
            let c_after = emit_single_file_c_for_fmt(fname, &fmt1);
            assert_eq!(c_after, c_before, "{fname}: emitted C changed after fmt");
        }
    }

    let lsp_dir = manifest_dir.join("../../../editor/lsp");
    if lsp_dir.is_dir() {
        verify_pkg_fmt_idempotent_and_same_c(&lsp_dir, "editor_lsp");
    }
}

#[test]
fn proto_fmt_check_lists_unformatted_files_and_exits_one() {
    let dir = temp_dir("fmt-check-flag");
    let sub = dir.join("sub");
    fs::create_dir_all(&sub).unwrap();
    let clean = dir.join("clean.pk");
    let messy = sub.join("messy.pk");
    let clean_src = "fn main() {\n    print(\"ok\")\n}\n";
    let messy_src = "fn main(){\nprint(\"hi\")\n}\n";
    fs::write(&clean, clean_src).unwrap();
    fs::write(&messy, messy_src).unwrap();

    // --check lists only unformatted files, exits 1, and does not edit disk.
    let chk = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["fmt", "--check", "."])
        .output()
        .unwrap();
    assert_eq!(chk.status.code(), Some(1));
    let stdout = String::from_utf8_lossy(&chk.stdout);
    assert!(
        stdout.contains("sub/messy.pk") && !stdout.contains("clean.pk"),
        "expected only sub/messy.pk listed, got:\n{stdout}"
    );
    assert_eq!(fs::read_to_string(&messy).unwrap(), messy_src);

    // Combining --check and --stdin is a CLI usage error (exit 2).
    let bad = crate::common::proto_cmd()
        .args(["fmt", "--check", "--stdin"])
        .output()
        .unwrap();
    assert_eq!(bad.status.code(), Some(2));

    // Formatting in place makes --check exit 0 with empty output.
    let fmt = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["fmt", "."])
        .output()
        .unwrap();
    assert!(fmt.status.success());
    let chk_ok = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["fmt", "--check", "."])
        .output()
        .unwrap();
    assert!(chk_ok.status.success());
    assert!(chk_ok.stdout.is_empty());
}
