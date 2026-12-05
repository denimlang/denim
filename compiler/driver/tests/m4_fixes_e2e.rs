//! Regression tests for M4 review fixes: normalized diagnostic paths, CNT-10 manifest errors,
//! and single-line code fixes (cross-file manifest fixes & `pub fn` inferred error fixes).

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

static SEQ: AtomicUsize = AtomicUsize::new(0);

fn temp_dir(tag: &str) -> PathBuf {
    let seq = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("proto-m4fix-{tag}-{}-{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

#[test]
fn m4fix_diagnostic_paths_normalized_relative_to_cwd() {
    let dir = temp_dir("norm-paths");
    let helper_dir = dir.join("helper");
    let mid_dir = dir.join("mid");
    let app_dir = dir.join("app");
    fs::create_dir_all(&helper_dir).expect("mkdir helper");
    fs::create_dir_all(&mid_dir).expect("mkdir mid");
    fs::create_dir_all(&app_dir).expect("mkdir app");

    // 1. Error in ./main.pk shows `main.pk:`, not `./main.pk:`.
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n[deps]\nmid = { path = \"../mid\" }\n",
    )
    .expect("write app manifest");
    fs::write(
        mid_dir.join("package.toml"),
        "[package]\nname = \"mid\"\nversion = \"0.1.0\"\n[deps]\nhelper = { path = \"../helper\" }\n",
    )
    .expect("write mid manifest");
    fs::write(
        helper_dir.join("package.toml"),
        "[package]\nname = \"helper\"\nversion = \"0.1.0\"\n",
    )
    .expect("write helper manifest");
    fs::write(
        helper_dir.join("lib.pk"),
        "pub fn val() -> int { return 1 }\n",
    )
    .expect("write helper lib");
    fs::write(
        mid_dir.join("lib.pk"),
        "use helper\npub fn val() -> int { return helper.val() }\n",
    )
    .expect("write mid lib");
    fs::write(
        app_dir.join("main.pk"),
        "use mid\nfn main() {\n    x: int = \"bad\"\n    print(\"{mid.val()} {x}\")\n}\n",
    )
    .expect("write app main");

    let out1 = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["check", "."])
        .current_dir(&app_dir)
        .output()
        .expect("proto check .");
    assert!(!out1.status.success());
    let err1 = String::from_utf8_lossy(&out1.stderr);
    assert!(
        err1.starts_with("main.pk:3:"),
        "expected normalized `main.pk:3:`, got:\n{err1}"
    );
    assert!(
        !err1.contains("./main.pk"),
        "must not contain `./main.pk`, got:\n{err1}"
    );

    // 2. Error in ./../mid/../helper/lib.pk shows `../helper/lib.pk:`.
    fs::write(
        app_dir.join("main.pk"),
        "use mid\nfn main() {\n    print(\"{mid.val()}\")\n}\n",
    )
    .expect("fix app main");
    fs::write(
        helper_dir.join("lib.pk"),
        "pub fn val() -> int {\n    return \"nope\"\n}\n",
    )
    .expect("break helper lib");

    let out2 = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["check", "."])
        .current_dir(&app_dir)
        .output()
        .expect("proto check dep");
    let _ = fs::remove_dir_all(&dir);
    assert!(!out2.status.success());
    let err2 = String::from_utf8_lossy(&out2.stderr);
    assert!(
        err2.starts_with("../helper/lib.pk:2:"),
        "expected normalized `../helper/lib.pk:2:`, got:\n{err2}"
    );
    assert!(
        !err2.contains("./../mid"),
        "must not contain `./../mid`, got:\n{err2}"
    );
}

#[test]
fn m4fix_manifest_errors_use_standard_diagnostic_layout() {
    let dir = temp_dir("manifest-diag");
    let app_dir = dir.join("app");
    let mid_dir = dir.join("mid");
    let helper_dir = dir.join("helper");
    fs::create_dir_all(&app_dir).expect("mkdir app");
    fs::create_dir_all(&mid_dir).expect("mkdir mid");
    fs::create_dir_all(&helper_dir).expect("mkdir helper");
    fs::write(app_dir.join("main.pk"), "fn main() {}\n").expect("write app main");
    fs::write(mid_dir.join("lib.pk"), "pub fn f() -> int { return 1 }\n").expect("write mid");
    fs::write(helper_dir.join("lib.pk"), "pub fn g() -> int { return 1 }\n").expect("write helper");

    // 1. Unknown key in dep entry: location first, no `proto check:` prefix, code `fix │`.
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\n\n[deps]\nhelper = { path = \"../helper\", extra = 1 }\n",
    )
    .expect("write unknown key manifest");
    let out1 = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["check", "."])
        .current_dir(&app_dir)
        .output()
        .expect("proto check unknown key");
    assert!(!out1.status.success());
    let e1 = String::from_utf8_lossy(&out1.stderr);
    assert!(e1.starts_with("package.toml:5:"), "got:\n{e1}");
    assert!(!e1.contains("proto check:"), "got:\n{e1}");
    assert!(e1.contains("5 │ helper = { path = \"../helper\", extra = 1 }"), "got:\n{e1}");
    assert!(e1.contains("fix │ helper = { path = \"../helper\" }"), "got:\n{e1}");

    // 2. Bad value in `[checks]`: location first, source line, code `fix │`.
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\n\n[checks]\nunproved = \"warn\"\n",
    )
    .expect("write bad value manifest");
    let out2 = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["check", "."])
        .current_dir(&app_dir)
        .output()
        .expect("proto check bad val");
    assert!(!out2.status.success());
    let e2 = String::from_utf8_lossy(&out2.stderr);
    assert!(e2.starts_with("package.toml:5:"), "got:\n{e2}");
    assert!(e2.contains("5 │ unproved = \"warn\""), "got:\n{e2}");
    assert!(e2.contains("fix │ unproved = \"error\""), "got:\n{e2}");

    // 3. Missing dep path: location first, source line, code `fix │`.
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\n\n[deps]\nhelper = { path = \"../missing\" }\n",
    )
    .expect("write missing path manifest");
    let out3 = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["check", "."])
        .current_dir(&app_dir)
        .output()
        .expect("proto check missing path");
    assert!(!out3.status.success());
    let e3 = String::from_utf8_lossy(&out3.stderr);
    assert!(e3.starts_with("package.toml:5:"), "got:\n{e3}");
    assert!(!e3.contains("proto check:"), "got:\n{e3}");
    assert!(e3.contains("5 │ helper = { path = \"../missing\" }"), "got:\n{e3}");
    assert!(e3.contains("fix │ helper = { path = \"../helper\" }"), "got:\n{e3}");

    // 4. "cannot grant" error: exact parent manifest location, source line, code `fix │`.
    fs::write(
        helper_dir.join("package.toml"),
        "[package]\nname = \"helper\"\n",
    )
    .expect("write helper manifest");
    fs::write(
        mid_dir.join("package.toml"),
        "[package]\nname = \"mid\"\n\n[deps]\nhelper = { path = \"../helper\", allow = [\"fs\"] }\n",
    )
    .expect("write mid manifest");
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n\n[deps]\nmid = { path = \"../mid\" }\n",
    )
    .expect("write app manifest");
    let out4 = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["run", "."])
        .current_dir(&app_dir)
        .output()
        .expect("proto run cannot grant");
    let _ = fs::remove_dir_all(&dir);
    assert!(!out4.status.success());
    let e4 = String::from_utf8_lossy(&out4.stderr);
    assert!(
        e4.starts_with("package.toml:6:1: package `mid` cannot grant `fs` to `helper`: `mid` is not allowed `fs`"),
        "got:\n{e4}"
    );
    assert!(e4.contains("6 │ mid = { path = \"../mid\" }"), "got:\n{e4}");
    assert!(e4.contains("fix │ mid = { path = \"../mid\", allow = [\"fs\"] }"), "got:\n{e4}");
}

#[test]
fn m4fix_single_line_fixes_render_as_code_with_prose_in_hint() {
    let dir = temp_dir("code-fixes");
    let helper_dir = dir.join("helper");
    let app_dir = dir.join("app");
    fs::create_dir_all(&helper_dir).expect("mkdir helper");
    fs::create_dir_all(&app_dir).expect("mkdir app");

    // 1. Disallowed capability renders `fix package.toml:6 │ helper = { path = "../helper", allow = ["fs"] }` + `hint:`.
    fs::write(
        helper_dir.join("package.toml"),
        "[package]\nname = \"helper\"\n",
    )
    .expect("write helper manifest");
    fs::write(
        helper_dir.join("lib.pk"),
        "use std.fs\npub fn read_cfg() -> Result[string, fs.Error] {\n    return fs.read(\"cfg.txt\")\n}\n",
    )
    .expect("write helper lib");
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n\n[deps]\nhelper = { path = \"../helper\" }\n",
    )
    .expect("write app manifest");
    fs::write(
        app_dir.join("main.pk"),
        "use helper\nfn main() { _ := helper.read_cfg() }\n",
    )
    .expect("write app main");

    let out1 = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["check", "."])
        .current_dir(&app_dir)
        .output()
        .expect("proto check allow");
    assert!(!out1.status.success());
    let e1 = String::from_utf8_lossy(&out1.stderr);
    assert!(
        e1.contains("fix package.toml:6 │ helper = { path = \"../helper\", allow = [\"fs\"] }"),
        "expected cross-file code fix, got:\n{e1}"
    );
    assert!(
        e1.contains("hint: dependencies must list `fs` in `allow` to use it"),
        "expected prose hint, got:\n{e1}"
    );

    // 2. `pub fn` with `Result[int, _]` renders `fix │ pub fn one(x: int) -> Result[int, E1] {` + `hint:`.
    let pub_pk = dir.join("pub_inferred.pk");
    fs::write(
        &pub_pk,
        "enum E1 { Bad }\npub fn one(x: int) -> Result[int, _] {\n    if x == 0 { return Err(E1.Bad) }\n    return Ok(x)\n}\nfn main() {}\n",
    )
    .expect("write pub_inferred.pk");
    let out2 = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["check", pub_pk.to_str().unwrap()])
        .output()
        .expect("proto check pub inferred");
    let _ = fs::remove_dir_all(&dir);
    assert!(!out2.status.success());
    let e2 = String::from_utf8_lossy(&out2.stderr);
    assert!(
        e2.contains("fix │ pub fn one(x: int) -> Result[int, E1] {"),
        "expected code fix line, got:\n{e2}"
    );
    assert!(
        e2.contains("hint: public functions must name their error type"),
        "expected prose hint, got:\n{e2}"
    );
}
