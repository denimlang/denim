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
use std.fake
fn main() -> Result[void, fs.Error] {
    mut disk := fake.Disk.new()
    disk.add(\"cfg.txt\", \"ok\")
    with Fs(disk.fs()) {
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
        "error: fs.Error.NotFound\n"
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
    assert!(build1.status.success(), "{}", String::from_utf8_lossy(&build1.stderr));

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
    assert!(build2.status.success(), "{}", String::from_utf8_lossy(&build2.stderr));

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

#[test]
fn m4a_proto_fix_deletes_unused_import_line() {
    let dir = std::env::temp_dir().join(format!("proto-m4a-fix-use-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");

    let path = dir.join("unused_use.pk");
    fs::write(&path, "use std.fs\nfn main() {\n    print(\"ok\")\n}\n")
        .expect("write unused_use.pk");

    let fix_out = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .args(["fix", "unused_use.pk"])
        .output()
        .expect("proto fix");
    assert!(
        fix_out.status.success(),
        "proto fix failed: {}",
        String::from_utf8_lossy(&fix_out.stderr)
    );
    let fixed = fs::read_to_string(&path).expect("read fixed file");
    assert_eq!(fixed, "fn main() {\n    print(\"ok\")\n}\n");

    let _ = fs::remove_dir_all(&dir);
}
