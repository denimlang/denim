//! Command-line surface: `check`/`build`/`run` flags, help, `fmt`, `--emit-c`, run caching, spec-tag lookup.

use crate::common;
use crate::common::{clang_available, temp_dir};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

// spec: CNT-10, CHK-11
#[test]
fn proto_check_build_and_report_commands() {
    if !clang_available() {
        eprintln!("skipping `proto build` test: clang not found");
        return;
    }

    let dir = std::env::temp_dir().join(format!("proto-driver-cli-{}", std::process::id()));
    fs::create_dir_all(&dir).expect("create temp dir");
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

    // 3. `proto report` lists unproved checks in the CNT-10 layout.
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

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn m5a_help_lists_only_built_commands_and_unknown_rejects_unbuilt() {
    common::install_e2e_spec_tag_panic_hook();
    let out = crate::common::proto_cmd()
        .arg("--help")
        .output()
        .expect("proto --help");
    assert!(out.status.success(), "expected --help to succeed");
    let help = String::from_utf8_lossy(&out.stdout);
    for cmd in ["build", "run", "test", "check", "report", "fmt", "fix"] {
        assert!(
            help.contains(&format!("  {cmd} ")),
            "expected built command `{cmd}` in --help:\n{help}"
        );
    }
    assert!(
        help.contains("--emit-c"),
        "expected `--emit-c` in --help:\n{help}"
    );
    for unbuilt in ["  new ", "  add ", "--sim"] {
        assert!(
            !help.contains(unbuilt),
            "unexpected unbuilt item `{unbuilt}` in --help:\n{help}"
        );
    }

    for removed in ["new", "add"] {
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

    let _ = fs::remove_dir_all(&dir);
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

    let _ = fs::remove_dir_all(&dir);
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

    let _ = fs::remove_dir_all(&dir);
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

    // 3. Every subcommand supports `--help` and `-h`, printing its usage and exiting 0.
    for cmd in ["build", "run", "test", "check", "report", "fmt", "fix"] {
        for flag in ["--help", "-h"] {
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
            assert!(
                stdout.contains(&format!("usage: proto {cmd}")),
                "expected usage for `proto {cmd} {flag}`, got:\n{stdout}"
            );
            assert!(
                !stderr.contains("unknown flag"),
                "`proto {cmd} {flag}` unexpectedly complained about unknown flag:\n{stderr}"
            );
        }
    }

    let _ = fs::remove_dir_all(&dir);
}

// spec: EXP-15
#[test]
fn proto_fmt_exp15_commas_preserves_layout_and_is_idempotent() {
    common::install_e2e_spec_tag_panic_hook();
    let dir = std::env::temp_dir().join(format!("proto-driver-fmt-{}", std::process::id()));
    fs::create_dir_all(&dir).expect("create temp dir");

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

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn proto_run_caches_one_binary_per_file_and_rebuilds_only_on_change() {
    if !clang_available() {
        eprintln!("skipping `proto run` cache test: clang not found");
        return;
    }

    let dir = std::env::temp_dir().join(format!("proto-driver-run-cache-{}", std::process::id()));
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

    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-10, EXP-09, CAP-07
#[test]
fn cli_short_flag_renders_diff_form_for_check_build_and_run() {
    common::install_e2e_spec_tag_panic_hook();
    let dir = std::env::temp_dir().join(format!("proto-driver-short-flag-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");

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

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn e2e_spec_tag_lookup_and_failure_format() {
    let sample = concat!(
        "// spec: CNT-06, CHK-09\n",
        "#[test]\n",
        "fn tagged_case() {}\n",
        "\n",
        "// spec: EXP-15\n",
        "#[cfg(unix)]\n",
        "#[test]\n",
        "fn tagged_with_attr() {}\n",
        "\n",
        "#[test]\n",
        "fn untagged_case() {}\n",
    );
    let tags = common::spec_tags_for_test(sample, "tagged_case");
    assert_eq!(tags, vec!["CNT-06", "CHK-09"]);
    assert_eq!(
        common::format_spec_tag_failure(&tags).as_deref(),
        Some("fails CNT-06, CHK-09")
    );

    let attr_tags = common::spec_tags_for_test(sample, "tagged_with_attr");
    assert_eq!(attr_tags, vec!["EXP-15"]);
    assert_eq!(
        common::format_spec_tag_failure(&attr_tags).as_deref(),
        Some("fails EXP-15")
    );

    let none_tags = common::spec_tags_for_test(sample, "untagged_case");
    assert!(none_tags.is_empty());
    assert_eq!(common::format_spec_tag_failure(&none_tags), None);

    let self_src = fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/e2e/cli.rs"),
    )
    .expect("read cli.rs");
    assert_eq!(
        common::spec_tags_for_test(
            &self_src,
            "proto_fmt_exp15_commas_preserves_layout_and_is_idempotent"
        ),
        vec!["EXP-15"]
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

// spec: CNT-10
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
        {"file": "err_fix.pk", "name": "main", "kind": "fn", "line": 1, "col": 1, "end_line": 6}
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

    let _ = fs::remove_dir_all(&dir);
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
    assert(y >= 0)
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

// spec: CNT-10, CNT-04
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
    insta::assert_snapshot!(json, @r#"
    {
      "version": 1,
      "file": "rich.pk",
      "diagnostics": [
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
          "known": ["y == x (line 9)"],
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
        {"file": "rich.pk", "name": "LIMIT", "kind": "const", "line": 1, "col": 1, "end_line": 1},
        {"file": "rich.pk", "name": "Small", "kind": "type", "line": 2, "col": 1, "end_line": 2},
        {"file": "rich.pk", "name": "Mode", "kind": "enum", "line": 3, "col": 1, "end_line": 3},
        {"file": "rich.pk", "name": "Counter", "kind": "struct", "line": 4, "col": 1, "end_line": 4},
        {"file": "rich.pk", "name": "Counter.inc", "kind": "method", "line": 6, "col": 5, "end_line": 6},
        {"file": "rich.pk", "name": "check_later", "kind": "fn", "line": 8, "col": 1, "end_line": 12},
        {"file": "rich.pk", "name": "get_unchecked", "kind": "fn", "line": 13, "col": 1, "end_line": 15},
        {"file": "rich.pk", "name": "main", "kind": "fn", "line": 16, "col": 1, "end_line": 23},
        {"file": "rich.pk", "name": "smoke", "kind": "test", "line": 24, "col": 1, "end_line": 26}
      ]
    }
    "#);

    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-10, EXP-15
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
        {"file": "draft.pk", "name": "add", "kind": "fn", "line": 1, "col": 1, "end_line": 3},
        {"file": "draft.pk", "name": "main", "kind": "fn", "line": 5, "col": 1, "end_line": 7}
      ]
    }
    "#);

    // 2. `--stdin` inside a package folder still resolves sibling package files and does not write package.lock.
    let pkg_dir = dir.join("mypkg");
    fs::create_dir_all(&pkg_dir).expect("mkdir mypkg");
    fs::write(
        pkg_dir.join("package.toml"),
        "[package]\nname = \"mypkg\"\nversion = \"0.1.0\"\n",
    )
    .expect("write package.toml");
    fs::write(
        pkg_dir.join("helper.pk"),
        "fn secret() -> int {\n    return 42\n}\n",
    )
    .expect("write helper.pk");
    fs::write(pkg_dir.join("main.pk"), "fn main() { bad_symbol }\n").expect("write broken main.pk");

    let pkg_stdin = "fn main() {\n    print(\"{secret()}\")\n}\n";
    let pkg_out = run_proto_with_stdin(
        &dir,
        &["check", "--json", "--stdin", "mypkg/main.pk"],
        pkg_stdin,
    );
    assert!(
        pkg_out.status.success(),
        "expected package --stdin check to resolve helper.pk:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&pkg_out.stdout),
        String::from_utf8_lossy(&pkg_out.stderr)
    );
    let pkg_json = String::from_utf8_lossy(&pkg_out.stdout);
    assert!(
        pkg_json.contains("\"file\": \"mypkg/main.pk\""),
        "{pkg_json}"
    );
    assert!(pkg_json.contains("\"diagnostics\": []"), "{pkg_json}");
    assert!(
        !pkg_dir.join("package.lock").exists(),
        "--stdin should not write package.lock"
    );

    // 3. `proto fmt --stdin` prints formatted source to stdout and rejects syntax errors.
    let messy = "fn  main(){\n  x:=1+2\n  print(\"{x}\")\n}\n";
    let fmt_ok = run_proto_with_stdin(&dir, &["fmt", "--stdin"], messy);
    assert!(
        fmt_ok.status.success(),
        "proto fmt --stdin failed:\n{}",
        String::from_utf8_lossy(&fmt_ok.stderr)
    );
    let formatted = String::from_utf8_lossy(&fmt_ok.stdout);
    assert_eq!(
        formatted,
        proto_syntax::format_source(messy).expect("format messy")
    );

    let fmt_err = run_proto_with_stdin(&dir, &["fmt", "--stdin"], "fn main( {\n");
    assert_eq!(fmt_err.status.code(), Some(1));
    assert!(fmt_err.stdout.is_empty());
    assert!(String::from_utf8_lossy(&fmt_err.stderr).contains("<stdin>:1:"));

    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-10, CAP-03
#[test]
fn s4_check_json_dep_proc_refused_shows_dep_file_and_manifest_fix_snapshot() {
    let dir = temp_dir("s4_dep_proc_json");
    let app_dir = dir.join("app");
    let runner_dir = dir.join("runner");
    fs::create_dir_all(&app_dir).expect("mkdir app");
    fs::create_dir_all(&runner_dir).expect("mkdir runner");

    fs::write(
        runner_dir.join("runner.pk"),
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
    .expect("write runner.pk");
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
        app_dir.join("main.pk"),
        "\
use runner

fn main() {
    _ := runner.ping()
}
",
    )
    .expect("write main.pk");

    let out = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["check", "--json", "app/main.pk"])
        .output()
        .expect("proto check --json app/main.pk");
    assert_eq!(out.status.code(), Some(1));
    assert!(out.stderr.is_empty());
    let json = String::from_utf8_lossy(&out.stdout);
    insta::assert_snapshot!(json, @r#"
    {
      "version": 1,
      "file": "app/main.pk",
      "diagnostics": [
        {
          "severity": "error",
          "file": "runner/runner.pk",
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
        {"file": "app/main.pk", "name": "main", "kind": "fn", "line": 3, "col": 1, "end_line": 5}
      ]
    }
    "#);

    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-10, TYP-25
#[test]
fn s4_check_json_sibling_broken_via_stdin_and_folder_target_snapshots() {
    let dir = temp_dir("s4_sibling_and_folder");
    let pkg_dir = dir.join("app");
    fs::create_dir_all(&pkg_dir).expect("mkdir app");
    fs::write(
        pkg_dir.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n",
    )
    .expect("write package.toml");
    fs::write(
        pkg_dir.join("helper.pk"),
        "fn helper() -> int {\n    return 1\n}\n",
    )
    .expect("write helper.pk");
    fs::write(
        pkg_dir.join("main.pk"),
        "fn main() {\n    print(\"{helper()}\")\n}\n",
    )
    .expect("write main.pk");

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
        {"file": "app/helper.pk", "name": "helper", "kind": "fn", "line": 1, "col": 1, "end_line": 3},
        {"file": "app/main.pk", "name": "main", "kind": "fn", "line": 1, "col": 1, "end_line": 3}
      ]
    }
    "#);

    // 2. Sibling file broken when checking app/helper.pk via --stdin: diagnostic points at app/main.pk.
    let broken_helper = "fn helper(x: int) -> int {\n    return x\n}\n";
    let stdin_out = run_proto_with_stdin(
        &dir,
        &["check", "--json", "--stdin", "app/helper.pk"],
        broken_helper,
    );
    assert_eq!(stdin_out.status.code(), Some(1));
    let stdin_json = String::from_utf8_lossy(&stdin_out.stdout);
    insta::assert_snapshot!(stdin_json, @r#"
    {
      "version": 1,
      "file": "app/helper.pk",
      "diagnostics": [
        {
          "severity": "error",
          "file": "app/main.pk",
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
        {"file": "app/helper.pk", "name": "helper", "kind": "fn", "line": 1, "col": 1, "end_line": 3},
        {"file": "app/main.pk", "name": "main", "kind": "fn", "line": 1, "col": 1, "end_line": 3}
      ]
    }
    "#);

    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-10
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
    assert_eq!(unused_out.status.code(), Some(1));
    let unused_json = String::from_utf8_lossy(&unused_out.stdout);
    insta::assert_snapshot!(unused_json, @r#"
    {
      "version": 1,
      "file": "unused.pk",
      "diagnostics": [
        {
          "severity": "error",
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
          "hint": "delete this line"
        }
      ],
      "checks": [],
      "outline": [
        {"file": "unused.pk", "name": "main", "kind": "fn", "line": 3, "col": 1, "end_line": 3}
      ]
    }
    "#);
    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-10, CNT-12
#[test]
fn s4_check_json_unproved_error_context_known_missing_snapshot() {
    let dir = temp_dir("s4_unproved_error_json");
    let strict_dir = dir.join("strict");
    fs::create_dir_all(&strict_dir).expect("mkdir strict");
    fs::write(
        strict_dir.join("package.toml"),
        "[package]\nname = \"strict\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n",
    )
    .expect("write package.toml");
    fs::write(
        strict_dir.join("main.pk"),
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
    .expect("write main.pk");

    let strict_out = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["check", "--json", "strict/main.pk"])
        .output()
        .expect("proto check --json strict/main.pk");
    assert_eq!(strict_out.status.code(), Some(1));
    let strict_json = String::from_utf8_lossy(&strict_out.stdout);
    insta::assert_snapshot!(strict_json, @r#"
    {
      "version": 1,
      "file": "strict/main.pk",
      "diagnostics": [
        {
          "severity": "error",
          "file": "strict/main.pk",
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
          "file": "strict/main.pk",
          "line": 2,
          "col": 12,
          "kind": "bounds",
          "proved": false,
          "known": ["a.len >= 0"],
          "missing": "idx >= 0, and idx < a.len"
        }
      ],
      "outline": [
        {"file": "strict/main.pk", "name": "get", "kind": "fn", "line": 1, "col": 1, "end_line": 3},
        {"file": "strict/main.pk", "name": "main", "kind": "fn", "line": 5, "col": 1, "end_line": 8}
      ]
    }
    "#);

    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-10, CNT-04
#[test]
fn s4_hint_plus_move_error_printed_in_both_text_and_json() {
    let dir = temp_dir("s4_hint_and_move");
    let src_path = dir.join("both.pk");
    fs::write(
        &src_path,
        "\
pub fn check_later(x: int) -> int {
    y := x
    assert(y >= 0)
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
        {"file": "both.pk", "name": "check_later", "kind": "fn", "line": 1, "col": 1, "end_line": 5},
        {"file": "both.pk", "name": "consume", "kind": "fn", "line": 7, "col": 1, "end_line": 9},
        {"file": "both.pk", "name": "main", "kind": "fn", "line": 11, "col": 1, "end_line": 16}
      ]
    }
    "#);

    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-10, CHK-12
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

    let _ = fs::remove_dir_all(&dir);
}

// spec: CHK-12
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

    let _ = fs::remove_dir_all(&dir);
}
