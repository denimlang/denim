use std::fs;
use std::process::Command;

fn clang_available() -> bool {
    Command::new("clang")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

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
fn main(env: Env) {
    mut total := 0
    for i in 0..10 {
        total += i
    }
    env.out.print(\"sum is {total}\")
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

fn main(env: Env) {
    arr := [10, 20, 30]
    env.out.print(\"{get_unchecked(arr, 1)} {sum_safe(arr)}\")
}
";
    fs::write(&src_path, src).expect("write sample.pk");

    // 1. `proto check` prints one quiet line with check counts.
    let check_out = Command::new(env!("CARGO_BIN_EXE_proto"))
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
    let build_out = Command::new(env!("CARGO_BIN_EXE_proto"))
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
    let report_out = Command::new(env!("CARGO_BIN_EXE_proto"))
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
        report_stdout.contains("sample.pk:2:12: `a[idx]` runs at runtime")
            && report_stdout.contains("missing │ idx >= 0, and idx < a.len")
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
fn golden_report_s13_full_short_and_single_location() {
    let dir = std::env::temp_dir().join(format!(
        "proto-driver-report-golden-s13-{}",
        std::process::id()
    ));
    fs::create_dir_all(&dir).expect("create temp dir");

    // Canonical s13.pk example from contracts.md §5 point 6.
    let s13_path = dir.join("s13.pk");
    let s13_src = "\
fn get(xs: []int, i: int) -> int {
    if i <= xs.len {
        return xs[i]
    }
    return 0
}
fn main() {
    a := [1, 2, 3]
    _ := get(a, 1)
}
";
    fs::write(&s13_path, s13_src).expect("write s13.pk");

    let full = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .args(["report", "s13.pk"])
        .output()
        .expect("invoke proto report s13.pk");
    assert!(full.status.success(), "{}", String::from_utf8_lossy(&full.stderr));
    assert_eq!(
        String::from_utf8_lossy(&full.stdout),
        "\
s13.pk:3:16: `xs[i]` runs at runtime
      3 │         return xs[i]
        │                ^^^^^ `i` could be negative, or equal to `xs.len`
  known │ i <= xs.len (line 2)
missing │ i >= 0, and i < xs.len
  hint: if i >= 0 && i < xs.len {

s13.pk: 1 check, 0 proved, 1 runs at runtime
"
    );

    let short = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .args(["report", "--short", "s13.pk"])
        .output()
        .expect("invoke proto report --short s13.pk");
    assert!(short.status.success(), "{}", String::from_utf8_lossy(&short.stderr));
    assert_eq!(
        String::from_utf8_lossy(&short.stdout),
        "\
s13.pk: 1 check, 0 proved, 1 runs at runtime

  fn get
    3:16  xs[i]   `i` could be negative, or equal to `xs.len`

details: proto report s13.pk:3:16
"
    );

    let single = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .args(["report", "s13.pk:3:16"])
        .output()
        .expect("invoke proto report s13.pk:3:16");
    assert!(single.status.success(), "{}", String::from_utf8_lossy(&single.stderr));
    assert_eq!(
        String::from_utf8_lossy(&single.stdout),
        "\
s13.pk:3:16: `xs[i]` runs at runtime
      3 │         return xs[i]
        │                ^^^^^ `i` could be negative, or equal to `xs.len`
  known │ i <= xs.len (line 2)
missing │ i >= 0, and i < xs.len
  hint: if i >= 0 && i < xs.len {
"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn golden_report_multi_check_plurals_and_omitted_fix() {
    let dir = std::env::temp_dir().join(format!(
        "proto-driver-report-golden-multi-{}",
        std::process::id()
    ));
    fs::create_dir_all(&dir).expect("create temp dir");

    // Multi-check file: plurals (`3 checks`, `3 run at runtime`), multi-fn `--short` grouping,
    // and omitting `fix:` when no obvious single fix exists (unbounded `a + b` overflow).
    let multi_path = dir.join("multi.pk");
    let multi_src = "\
fn add(a: int, b: int) -> int {
    return a + b
}

fn div(a: int, b: int) -> int {
    return a / b
}

fn main() {
    _ := add(1, 2)
    _ := div(10, 2)
}
";
    fs::write(&multi_path, multi_src).expect("write multi.pk");

    let multi_full = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .args(["report", "multi.pk"])
        .output()
        .expect("invoke proto report multi.pk");
    assert!(
        multi_full.status.success(),
        "{}",
        String::from_utf8_lossy(&multi_full.stderr)
    );
    let multi_full_out = String::from_utf8_lossy(&multi_full.stdout);
    assert!(
        multi_full_out.ends_with("multi.pk: 3 checks, 0 proved, 3 run at runtime\n"),
        "expected plural summary:\n{multi_full_out}"
    );
    assert!(
        multi_full_out.contains("  hint: if b != 0 {"),
        "expected obvious fix for div-by-zero:\n{multi_full_out}"
    );

    // Single-check on `a + b` (line 2:14) must omit `= fix:` (no single obvious fix).
    let multi_short = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .args(["report", "--short", "multi.pk"])
        .output()
        .expect("invoke proto report --short multi.pk");
    assert!(
        multi_short.status.success(),
        "{}",
        String::from_utf8_lossy(&multi_short.stderr)
    );
    let multi_short_out = String::from_utf8_lossy(&multi_short.stdout);
    assert!(
        multi_short_out.contains("\n  fn add\n")
            && multi_short_out.contains("\n  fn div\n")
            && multi_short_out.contains("\ndetails: proto report multi.pk:2:"),
        "unexpected multi --short output:\n{multi_short_out}"
    );

    let add_loc = multi_short_out
        .lines()
        .find_map(|l| l.strip_prefix("details: proto report "))
        .expect("details line in --short output");
    let add_single = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .args(["report", add_loc])
        .output()
        .expect("invoke proto report multi.pk:2:col");
    assert!(
        add_single.status.success(),
        "{}",
        String::from_utf8_lossy(&add_single.stderr)
    );
    let add_single_out = String::from_utf8_lossy(&add_single.stdout);
    assert!(
        add_single_out.contains("multi.pk:2:12: `a + b` runs at runtime")
            && !add_single_out.contains("fix │")
            && !add_single_out.contains("  hint:"),
        "unbounded overflow should omit fix:\n{add_single_out}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn golden_report_never_shows_compiler_temp_names() {
    let dir = std::env::temp_dir().join(format!(
        "proto-driver-report-no-temp-{}",
        std::process::id()
    ));
    fs::create_dir_all(&dir).expect("create temp dir");

    let path = dir.join("loop_idx.pk");
    let src = "\
fn main(env: Env) {
    a := [1, 2, 3, 4]
    mut i := 0
    for n in 0..6 {
        if i < 4 { env.out.print(\"{a[i]}\") }
        i = n * 2
        env.out.print(\"{a[i]}\")
    }
}
";
    fs::write(&path, src).expect("write loop_idx.pk");

    let out = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .args(["report", "loop_idx.pk"])
        .output()
        .expect("invoke proto report loop_idx.pk");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "\
loop_idx.pk:7:25: `a[i]` runs at runtime
      7 │         env.out.print(\"{a[i]}\")
        │                         ^^^^ `i` could be past the end (`>= 4`)
  known │ i in 0..=10 (line 6)
missing │ i < 4
  hint: if i < 4 {

loop_idx.pk: 4 checks, 3 proved, 1 runs at runtime
"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn proto_fmt_exp15_commas_preserves_layout_and_is_idempotent() {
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

fn main(env: Env) {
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
    env.out.print(\"{res}\")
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

fn main(env: Env) {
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
    env.out.print(\"{res}\")
}
";
    fs::write(&path, before).expect("write fmt_demo.pk");

    let first = Command::new(env!("CARGO_BIN_EXE_proto"))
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
    let second = Command::new(env!("CARGO_BIN_EXE_proto"))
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
fn proto_fix_applies_only_safe_single_fixes_and_preserves_run_output() {
    if !clang_available() {
        eprintln!("skipping `proto fix` e2e test: clang not found");
        return;
    }

    let dir = std::env::temp_dir().join(format!("proto-driver-fix-{}", std::process::id()));
    fs::create_dir_all(&dir).expect("create temp dir");

    // 1. Safe fixes: missing commas between values + unused local turned into `_`.
    let path = dir.join("fix_me.pk");
    let broken = "\
struct Pair {
    a: int
    b: int
}

fn add(x: int, y: int) -> int {
    return x + y
}

fn main(env: Env) {
    unused := 99
    p := Pair{
        a: 10
        b: 20
    }
    xs := [
        p.a
        p.b
    ]
    total := add(
        xs[0]
        xs[1]
    )
    env.out.print(\"{total}\")
}
";
    fs::write(&path, broken).expect("write fix_me.pk");

    let fix_out = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .args(["fix", "fix_me.pk"])
        .output()
        .expect("invoke proto fix");
    assert!(
        fix_out.status.success(),
        "proto fix failed: {}",
        String::from_utf8_lossy(&fix_out.stderr)
    );
    let stdout = String::from_utf8_lossy(&fix_out.stdout);
    assert!(stdout.contains("fix_me.pk:13: added \",\""), "{stdout}");
    assert!(stdout.contains("fix_me.pk:17: added \",\""), "{stdout}");
    assert!(stdout.contains("fix_me.pk:21: added \",\""), "{stdout}");
    assert!(stdout.contains("fix_me.pk:11: renamed `unused` to `_`"), "{stdout}");

    // Running the fixed program produces the exact expected output.
    let run_out = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .args(["run", "fix_me.pk"])
        .output()
        .expect("invoke proto run on fixed file");
    assert!(
        run_out.status.success(),
        "proto run after fix failed:\n{}",
        String::from_utf8_lossy(&run_out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run_out.stdout), "30\n");

    // Running `proto fix` again makes no further changes.
    let second = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .args(["fix", "fix_me.pk"])
        .output()
        .expect("invoke proto fix second time");
    assert!(second.status.success());
    assert_eq!(String::from_utf8_lossy(&second.stdout), "");

    // 2. Multi-option error (missing enum field) MUST NOT be auto-fixed.
    let multi_path = dir.join("multi_opt.pk");
    let multi_src = "\
enum Mode {
    Fast
    Slow
}
struct S {
    mode: Mode
}
fn main() {
    s := S{}
    _ := s
}
";
    fs::write(&multi_path, multi_src).expect("write multi_opt.pk");
    let multi_out = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .args(["fix", "multi_opt.pk"])
        .output()
        .expect("invoke proto fix on multi-option error");
    assert!(multi_out.status.success());
    assert_eq!(String::from_utf8_lossy(&multi_out.stdout), "");
    assert_eq!(
        fs::read_to_string(&multi_path).expect("read multi_opt.pk"),
        multi_src
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn stm14_switch_range_proves_all_checks() {
    let dir = std::env::temp_dir().join(format!("proto-driver-stm14-{}", std::process::id()));
    fs::create_dir_all(&dir).expect("create temp dir");

    let path = dir.join("digit.pk");
    let src = "\
fn lookup_digit(c: u8) -> int {
    table := [0, 10, 20, 30, 40, 50, 60, 70, 80, 90]
    switch c {
    case '0'..='9':
        idx := int(c - '0')
        return table[idx]
    default:
        return 0
    }
}

fn main(env: Env) {
    env.out.print(\"{lookup_digit('7')}\")
}
";
    fs::write(&path, src).expect("write digit.pk");

    let out = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .args(["check", "digit.pk"])
        .output()
        .expect("invoke proto check digit.pk");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout.contains("0 run at runtime"),
        "expected all checks proved inside case '0'..='9': {stdout}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn proto_fix_adds_missing_mut_to_mutating_closure() {
    let dir = std::env::temp_dir().join(format!(
        "proto-driver-fix-mut-closure-{}",
        std::process::id()
    ));
    fs::create_dir_all(&dir).expect("create temp dir");

    let path = dir.join("fix_mut.pk");
    let src = "\
fn run(f: mut fn()) {
    f()
}

fn main(env: Env) {
    mut x := 0
    run(() => {
        x = 7
    })
    env.out.print(\"{x}\")
}
";
    fs::write(&path, src).expect("write fix_mut.pk");

    let fix_out = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .args(["fix", "fix_mut.pk"])
        .output()
        .expect("invoke proto fix fix_mut.pk");
    assert!(
        fix_out.status.success(),
        "proto fix failed: {}",
        String::from_utf8_lossy(&fix_out.stderr)
    );
    let fixed = fs::read_to_string(&path).expect("read fixed fix_mut.pk");
    assert!(
        fixed.contains("run(mut () => {"),
        "expected proto fix to insert `mut ` before closure:\n{fixed}"
    );

    let check_out = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .args(["check", "fix_mut.pk"])
        .output()
        .expect("invoke proto check fix_mut.pk");
    assert!(
        check_out.status.success(),
        "fixed file failed proto check: {}",
        String::from_utf8_lossy(&check_out.stderr)
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn report_names_closures_by_line_not_internal_name() {
    let dir = std::env::temp_dir().join(format!(
        "proto-driver-report-closure-name-{}",
        std::process::id()
    ));
    fs::create_dir_all(&dir).expect("create temp dir");

    let path = dir.join("closure_report.pk");
    let src = "\
fn apply(x: int, f: fn(int) -> int) -> int {
    return f(x)
}

fn main(env: Env) {
    r := apply(10, (x: int) => x * x)
    env.out.print(\"{r}\")
}
";
    fs::write(&path, src).expect("write closure_report.pk");

    let short_out = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .args(["report", "--short", "closure_report.pk"])
        .output()
        .expect("invoke proto report --short");
    assert!(
        short_out.status.success(),
        "{}",
        String::from_utf8_lossy(&short_out.stderr)
    );
    let stdout = String::from_utf8_lossy(&short_out.stdout);
    assert!(
        stdout.contains("the closure on line 6"),
        "expected `the closure on line 6` in --short report:\n{stdout}"
    );
    assert!(
        !stdout.contains("__closure_"),
        "report leaked internal closure name:\n{stdout}"
    );
    assert!(
        !stdout.contains("fn the closure"),
        "closure heading should not have redundant `fn ` prefix:\n{stdout}"
    );

    let full_out = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .args(["report", "closure_report.pk"])
        .output()
        .expect("invoke proto report");
    assert!(full_out.status.success());
    let full_stdout = String::from_utf8_lossy(&full_out.stdout);
    assert!(
        !full_stdout.contains("__closure_"),
        "full report leaked internal closure name:\n{full_stdout}"
    );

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
        let src = format!("fn main(env: Env) {{\n    env.out.print(\"{tag}\")\n}}\n");
        fs::write(&src_path, src).expect("write app.pk");
    };
    let count_cached_binaries = || -> (usize, usize) {
        let mut bins = 0usize;
        let mut stamps = 0usize;
        for entry in fs::read_dir(&cache_dir).expect("read cache dir") {
            let path = entry.expect("dir entry").path();
            if path.extension().and_then(|s| s.to_str()) == Some("hash") {
                stamps += 1;
            } else {
                bins += 1;
            }
        }
        (bins, stamps)
    };

    // Run 1: builds binary and caches it.
    write_ver("v0");
    let run1 = Command::new(env!("CARGO_BIN_EXE_proto"))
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
    let run2 = Command::new(env!("CARGO_BIN_EXE_proto"))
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
        let out = Command::new(env!("CARGO_BIN_EXE_proto"))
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

#[test]
fn cli_short_flag_renders_diff_form_for_check_build_and_run() {
    let dir = std::env::temp_dir().join(format!(
        "proto-driver-short-flag-{}",
        std::process::id()
    ));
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
        let out = Command::new(env!("CARGO_BIN_EXE_proto"))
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

    // Verify `env.only` keeps the ordinary unknown-method error (rejected, not deferred).
    let env_only_path = dir.join("env_only.pk");
    fs::write(
        &env_only_path,
        "fn main(env: Env) {\n    _ := env.only()\n}\n",
    )
    .expect("write env_only.pk");
    let env_out = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .args(["check", "env_only.pk"])
        .output()
        .expect("invoke proto check env_only.pk");
    assert!(!env_out.status.success());
    let env_stderr = String::from_utf8_lossy(&env_out.stderr);
    assert!(
        env_stderr.contains("`Env` has no method `only`")
            && !env_stderr.contains("is not built yet"),
        "expected ordinary unknown-method error for `env.only`:\n{env_stderr}"
    );

    let _ = fs::remove_dir_all(&dir);
}
