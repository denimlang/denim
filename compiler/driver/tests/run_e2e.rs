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

    // 3. `proto report` lists unproved checks in the `check:` error frame.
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
        report_stdout.contains("check: `a[idx]` runs at runtime")
            && report_stdout.contains("sample.pk:2:12")
            && report_stdout.contains("= missing: idx >= 0, and idx < a.len")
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
fn golden_report_full_short_and_single_location() {
    let dir = std::env::temp_dir().join(format!("proto-driver-report-golden-{}", std::process::id()));
    fs::create_dir_all(&dir).expect("create temp dir");

    // 1. Canonical s13.pk example from contracts.md §5 point 6.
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

    // Full report
    let full = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .args(["report", "s13.pk"])
        .output()
        .expect("invoke proto report s13.pk");
    assert!(full.status.success(), "{}", String::from_utf8_lossy(&full.stderr));
    assert_eq!(
        String::from_utf8_lossy(&full.stdout),
        "\
check: `xs[i]` runs at runtime
  ┌─ s13.pk:3:16
  │
2 │     if i <= xs.len {
3 │         return xs[i]
  │                ^^^^^ `i` could be negative, or equal to `xs.len`
  │
  = known:   i <= xs.len   (line 2)
  = missing: i >= 0, and i < xs.len
  = fix:     if i >= 0 && i < xs.len {

s13.pk: 1 check, 0 proved, 1 runs at runtime
"
    );

    // `--short` report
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

    // Single-check `file.pk:line:col`
    let single = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .args(["report", "s13.pk:3:16"])
        .output()
        .expect("invoke proto report s13.pk:3:16");
    assert!(single.status.success(), "{}", String::from_utf8_lossy(&single.stderr));
    assert_eq!(
        String::from_utf8_lossy(&single.stdout),
        "\
check: `xs[i]` runs at runtime
  ┌─ s13.pk:3:16
  │
2 │     if i <= xs.len {
3 │         return xs[i]
  │                ^^^^^ `i` could be negative, or equal to `xs.len`
  │
  = known:   i <= xs.len   (line 2)
  = missing: i >= 0, and i < xs.len
  = fix:     if i >= 0 && i < xs.len {

"
    );

    // 2. Multi-check file: plurals (`2 checks`, `2 run at runtime`), multi-fn `--short` grouping,
    //    and omitting `fix:` when no obvious single fix exists (unbounded `a + b` overflow).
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
        multi_full_out.contains("= fix:     if b != 0 {"),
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
        add_single_out.contains("check: `a + b` runs at runtime")
            && !add_single_out.contains("= fix:"),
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
check: `a[i]` runs at runtime
  ┌─ loop_idx.pk:7:25
  │
6 │         i = n * 2
7 │         env.out.print(\"{a[i]}\")
  │                         ^^^^ `i` could be past the end (`>= 4`)
  │
  = known:   i in 0..=10   (line 6)
  = missing: i < 4
  = fix:     if i < 4 {

loop_idx.pk: 4 checks, 3 proved, 1 runs at runtime
"
    );

    let _ = fs::remove_dir_all(&dir);
}
