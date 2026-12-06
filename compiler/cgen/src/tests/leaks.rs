//! Leak-counter self-tests and release-mode codegen omission tests for `proto-cgen`.

use std::fs;
use std::process::Command;
use std::sync::atomic::Ordering;

use super::{TEST_COUNTER, build_and_run_c_mode, clang_available, compile_m3_to_c};

#[test]
fn leak_counter_intentional_leak_self_test_catches_unfreed_alloc() {
    if !clang_available() {
        return;
    }
    let src = "\
fn main() {
    mut xs := [..]int{}
    xs.push(1)
    r := ref 42
    _ := r.get()
}
";
    let c = compile_m3_to_c("leak_base.pk", src, false);
    // Sanity check: unmodified generated C exits 0 with zero leaks under -DPROTO_CHECK_LEAKS.
    let ok_out = build_and_run_c_mode("leak-clean", &c, true).expect("clang");
    assert!(
        ok_out.status.success(),
        "clean program failed leak check:\nstderr: {}\nC:\n{c}",
        String::from_utf8_lossy(&ok_out.stderr)
    );

    // Inject ONE intentional unfreed allocation into `proto_fn_main` and verify `-DPROTO_CHECK_LEAKS`
    // catches it and exits with status 99 + `"proto leak check failed"`.
    let leaked_c = c.replacen(
        "proto_fn_main();",
        "proto_fn_main();\n    { void *leaked = proto_rt_alloc(32); (void)leaked; }",
        1,
    );
    assert_ne!(
        leaked_c, c,
        "failed to inject intentional leak into main wrapper"
    );

    let pid = std::process::id();
    let seq = TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("proto-cgen-leak-selftest-{pid}-{seq}"));
    fs::create_dir_all(&dir).expect("create temp dir");
    let c_path = dir.join("leaked.c");
    let bin_path = dir.join("leaked");
    fs::write(&c_path, &leaked_c).expect("write C");

    // Compile without ASan leak-abort on exit so our own PROTO_CHECK_LEAKS check runs and reports.
    let compile = Command::new("clang")
        .args([
            "-std=c11",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-pedantic",
            "-fno-strict-aliasing",
            "-DPROTO_CHECK_LEAKS",
        ])
        .arg(&c_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .expect("run clang");
    assert!(
        compile.status.success(),
        "clang failed on leak self-test:\n{}",
        String::from_utf8_lossy(&compile.stderr)
    );

    let run = Command::new(&bin_path)
        .output()
        .expect("run leak self-test");
    let _ = fs::remove_dir_all(&dir);
    assert!(
        !run.status.success(),
        "expected leak self-test to exit non-zero"
    );
    assert_eq!(run.status.code(), Some(99));
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(
        stderr.contains("proto leak check failed: 1 allocation(s) not freed"),
        "expected leak check diagnostic, got stderr:\n{stderr}"
    );
}

#[test]
fn release_c_without_proto_check_leaks_has_zero_leak_counter_code() {
    if !clang_available() {
        return;
    }
    let src = "\
fn main() {
    mut xs := [..]int{}
    xs.push(10)
    r := ref 20
    print(\"{xs[0]} {r.get()}\")
}
";
    let c = compile_m3_to_c("release_no_leaks.pk", src, false);

    // Preprocess WITHOUT `-DPROTO_CHECK_LEAKS` and assert ZERO leak counter symbols/strings remain.
    let pid = std::process::id();
    let seq = TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("proto-cgen-release-pp-{pid}-{seq}"));
    fs::create_dir_all(&dir).expect("create temp dir");
    let c_path = dir.join("prog.c");
    fs::write(&c_path, &c).expect("write C");

    let pp = Command::new("clang")
        .args(["-std=c11", "-E", "-P"])
        .arg(&c_path)
        .output()
        .expect("run clang -E");
    let _ = fs::remove_dir_all(&dir);
    assert!(
        pp.status.success(),
        "clang -E failed:\n{}",
        String::from_utf8_lossy(&pp.stderr)
    );
    let preprocessed = String::from_utf8_lossy(&pp.stdout);
    assert!(
        !preprocessed.contains("proto_rt_live_allocs"),
        "release C must not contain `proto_rt_live_allocs`"
    );
    assert!(
        !preprocessed.contains("proto leak check failed"),
        "release C must not contain leak exit check"
    );

    // Also compile & run in release mode (without `-DPROTO_CHECK_LEAKS`).
    let out = build_and_run_c_mode("release-no-leaks", &c, false).expect("clang");
    assert!(
        out.status.success(),
        "release binary failed:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout), "10 20\n");
}
