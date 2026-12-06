//! `package.lock` contents and the `[checks]` policy table of `package.toml`.

use crate::common::temp_dir;
use std::fs;
use std::process::Command;

fn run_proto_check(app_dir: &std::path::Path) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["check", app_dir.to_str().unwrap()])
        .output()
        .expect("proto check")
}

// spec: CNT-12, CAP-03
#[test]
fn m4c_lockfile_records_caps_allocs_hash_and_reports_cap_changes_on_rebuild() {
    let dir = temp_dir("lockfile");
    let helper_dir = dir.join("helper");
    let app_dir = dir.join("app");
    fs::create_dir_all(&helper_dir).expect("helper");
    fs::create_dir_all(&app_dir).expect("app");

    fs::write(
        helper_dir.join("package.toml"),
        "[package]\nname = \"helper\"\nversion = \"0.3.0\"\n",
    )
    .expect("helper manifest");
    fs::write(
        helper_dir.join("lib.pk"),
        "use std.fs\npub fn pure_add(a: int, b: int) -> int { return a + b }\npub fn load(path: string) -> Result[string, fs.Error] { return fs.read(path) }\n",
    )
    .expect("helper lib v1");
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n[deps]\nhelper = { path = \"../helper\", allow = [\"fs\"] }\n",
    )
    .expect("app manifest");
    fs::write(
        app_dir.join("main.pk"),
        "use helper\nfn main() { _ := helper.pure_add(1, 2)\n _ := helper.load(\"a.txt\") }\n",
    )
    .expect("app main");

    let first = run_proto_check(&app_dir);
    assert!(
        first.status.success(),
        "{}",
        String::from_utf8_lossy(&first.stderr)
    );
    assert!(String::from_utf8_lossy(&first.stderr).trim().is_empty());

    let lock_path = app_dir.join("package.lock");
    let lock = proto_pkg::parse_lockfile(&fs::read_to_string(&lock_path).expect("lock 1"))
        .expect("valid TOML lockfile");
    assert!(lock.toolchain.starts_with("proto "));
    let h1 = lock
        .packages
        .iter()
        .find(|p| p.name == "helper")
        .expect("helper");
    assert_eq!(h1.version.as_deref(), Some("0.3.0"));
    assert_eq!(h1.path.as_deref(), Some("../helper"));
    assert!(h1.hash.starts_with("fnv1a:"));
    assert_eq!(h1.caps, vec!["fs:read".to_string()]);
    assert_eq!(h1.pub_fn_allocs.get("pure_add"), Some(&false));
    assert_eq!(h1.pub_fn_allocs.get("load"), Some(&true));

    // Helper now also writes files (still within allow = ["fs"]).
    fs::write(
        helper_dir.join("lib.pk"),
        "use std.fs\npub fn pure_add(a: int, b: int) -> int { return a + b }\npub fn load(path: string) -> Result[string, fs.Error] { _ := fs.write(\"audit.log\", path)\n return fs.read(path) }\n",
    )
    .expect("helper lib v2");

    let second = run_proto_check(&app_dir);
    assert!(
        second.status.success(),
        "{}",
        String::from_utf8_lossy(&second.stderr)
    );
    let stderr2 = String::from_utf8_lossy(&second.stderr);
    assert!(
        stderr2.contains("`helper` now writes files"),
        "expected capability change notice, got:\n{stderr2}"
    );

    let lock2 = proto_pkg::parse_lockfile(&fs::read_to_string(&lock_path).expect("lock 2"))
        .expect("valid updated lockfile");
    let h2 = lock2
        .packages
        .iter()
        .find(|p| p.name == "helper")
        .expect("helper 2");
    assert_eq!(h2.caps, vec!["fs:read".to_string(), "fs:write".to_string()]);
    assert_ne!(h2.hash, h1.hash);
    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-01, CNT-12
#[test]
fn m4c_checks_unproved_error_rejects_unproved_and_passes_when_proved() {
    let dir = temp_dir("checks-unproved");
    let app_dir = dir.join("app");
    fs::create_dir_all(&app_dir).expect("app");
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"strict\"\n[checks]\nunproved = \"error\"\n",
    )
    .expect("manifest");

    // 1. Unproved index + division must fail build and list both checks.
    fs::write(
        app_dir.join("main.pk"),
        "\
fn get_and_div(a: []int, i: int, d: int) -> int {
    return a[i] / d
}
fn main() {
    arr := [10, 20]
    print(\"{get_and_div(arr, 0, 2)}\")
}
",
    )
    .expect("unproved main");
    let bad = run_proto_check(&app_dir);
    assert!(!bad.status.success());
    let err = String::from_utf8_lossy(&bad.stderr);
    assert!(
        err.contains("a[i]"),
        "missing bounds check in error:\n{err}"
    );
    assert!(
        err.contains("a[i] / d"),
        "missing div check in error:\n{err}"
    );

    // 2. Proved version succeeds cleanly under unproved = "error".
    fs::write(
        app_dir.join("main.pk"),
        "\
fn get_and_div(a: []int, i: int, d: int) -> int {
    if i >= 0 && i < a.len && d > 0 {
        return a[i] / d
    }
    return 0
}
fn main() {
    arr := [10, 20]
    print(\"{get_and_div(arr, 0, 2)}\")
}
",
    )
    .expect("proved main");
    let ok = run_proto_check(&app_dir);
    let _ = fs::remove_dir_all(&dir);
    assert!(
        ok.status.success(),
        "proved program should pass under unproved=error:\n{}",
        String::from_utf8_lossy(&ok.stderr)
    );
}

// spec: CAP-05, CNT-12
#[test]
fn m4c_checks_oom_error_rejects_stopping_allocs_and_allows_try_forms() {
    let dir = temp_dir("checks-oom");
    let app_dir = dir.join("app");
    fs::create_dir_all(&app_dir).expect("app");
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"no_oom\"\n[checks]\noom = \"error\"\n",
    )
    .expect("manifest");

    // 1. Plain push, ref, clone, interp, and capturing own closure are all rejected with fixes.
    fs::write(
        app_dir.join("main.pk"),
        "\
fn main() {
    mut xs := [..]int{}
    xs.push(1)
    _ := xs.clone()
    _ := ref 42
    n := 5
    _ := \"n={n}\"
    f := own () => n
    print(\"{f()}\")
}
",
    )
    .expect("oom bad");
    let bad = run_proto_check(&app_dir);
    assert!(!bad.status.success());
    let err = String::from_utf8_lossy(&bad.stderr);
    assert!(
        err.contains(".try_push(...)?"),
        "missing try_push fix:\n{err}"
    );
    assert!(
        err.contains(".try_clone()?"),
        "missing try_clone fix:\n{err}"
    );
    assert!(
        err.contains("ref.try_new(...)?"),
        "missing ref.try_new fix:\n{err}"
    );
    assert!(
        err.contains("string interpolation"),
        "missing interp err:\n{err}"
    );
    assert!(
        err.contains("`own` closure"),
        "missing own closure err:\n{err}"
    );

    // 2. Fallible `try_` twins + allocation-free `print` / `stream.write` pass cleanly!
    fs::write(
        app_dir.join("main.pk"),
        "\
use std.io

fn work() -> Result[int, AllocError] {
    mut xs := [..]int{}
    xs.try_push(10)?
    ys := xs.try_clone()?
    r := ref.try_new(ys.len)?
    return Ok(r.get())
}

fn main() {
    n := work() or 0
    print(\"ok {n}\")
    _ := io.stdout().write(\"n={n}\\n\")
}
",
    )
    .expect("oom ok");
    let ok = run_proto_check(&app_dir);
    let _ = fs::remove_dir_all(&dir);
    assert!(
        ok.status.success(),
        "try_ forms should pass under oom=error:\n{}",
        String::from_utf8_lossy(&ok.stderr)
    );
}
