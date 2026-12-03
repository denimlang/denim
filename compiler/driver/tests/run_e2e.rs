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
