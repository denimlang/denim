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
    assert!(
        check_stdout.starts_with("checked sample.pk: ")
            && check_stdout.contains(" checks, ")
            && check_stdout.contains(" proved, ")
            && check_stdout.contains(" run at runtime\n"),
        "unexpected proto check output: {check_stdout:?}"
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
    assert!(
        build_stdout.starts_with("built sample.pk: ")
            && build_stdout.contains(" checks, ")
            && build_stdout.contains(" proved, ")
            && build_stdout.contains(" run at runtime\n"),
        "unexpected proto build output: {build_stdout:?}"
    );
    assert_eq!(build_stdout.lines().count(), 1);

    let exec_out = Command::new(&bin_path).output().expect("run built binary");
    assert!(exec_out.status.success());
    assert_eq!(String::from_utf8_lossy(&exec_out.stdout), "20 2\n");

    // 3. `proto report` lists unproved checks with line and plain-English reason.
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
        report_stdout.contains("sample.pk:2")
            && report_stdout.contains("checked, not proved")
            && report_stdout.contains("because "),
        "unexpected proto report output:\n{report_stdout}"
    );
    // The loop-guarded `a[i]` on line 8 must be proved, so it must NOT appear in unproved report.
    assert!(
        !report_stdout.contains("sample.pk:8"),
        "proved check on line 8 should not appear in report:\n{report_stdout}"
    );

    let _ = fs::remove_dir_all(&dir);
}
