use std::fs;
use std::process::Command;

fn clang_available() -> bool {
    Command::new("clang")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

#[test]
fn m4a_main_result_err_prints_enum_name_to_stderr_and_exits_one() {
    if !clang_available() {
        return;
    }

    let dir = std::env::temp_dir().join(format!("proto-m4a-err-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");

    let src_path = dir.join("missing.pk");
    let src = "\
use std.fs
use std.sim
fn main() -> Result[void, fs.Error] {
    sim_fs := sim.Fs.from_pair(\"cfg.txt\", \"ok\")
    with Fs(sim_fs) {
        _ := fs.read(\"nope.txt\")?
    }
    return Ok()
}
";
    fs::write(&src_path, src).expect("write missing.pk");

    let bin_path = dir.join("missing_bin");
    let build = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["build", src_path.to_str().unwrap(), "-o", bin_path.to_str().unwrap()])
        .output()
        .expect("proto build");
    assert!(
        build.status.success(),
        "proto build failed:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );

    let run = Command::new(&bin_path).output().expect("run binary");
    let _ = fs::remove_dir_all(&dir);

    assert_eq!(run.status.code(), Some(1));
    assert_eq!(String::from_utf8_lossy(&run.stdout), "");
    assert_eq!(
        String::from_utf8_lossy(&run.stderr),
        "fs.Error.NotFound\n"
    );
}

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
use std.sim

fn read_early(inner: Fs) -> Result[string, fs.Error] {
    with Fs(inner) {
        return Ok(fs.read(\"a.txt\")?)
    }
}

fn main() -> int {
    outer := sim.Fs.from_pair(\"a.txt\", \"outer\")
    inner := sim.Fs.from_pair(\"a.txt\", \"inner\")
    with Fs(outer) {
        r1 := read_early(inner) or \"bad\"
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
        .args(["build", src_path.to_str().unwrap(), "-o", bin_path.to_str().unwrap()])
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
