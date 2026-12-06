//! Error message layout, paths, and hints as rendered by `check`/`build`.

use crate::common;
use crate::common::temp_dir;
use std::fs;
use std::path::Path;
use std::process::Command;

// spec: CNT-10, TYP-25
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

// spec: CNT-10, CAP-03, TYP-14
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

// spec: TYP-14, EXP-12, CNT-10
#[test]
fn g8_and_if_then_missing_return_cli_diagnostics() {
    common::install_e2e_spec_tag_panic_hook();
    let proto = env!("CARGO_BIN_EXE_proto");
    let cases = [
        (
            "../../tests/reject/234_m5c_g8_result_unit_type.pk",
            &[
                "the empty type is written `void`, not `()`",
                "fix │ fn f() -> Result[void, _] {",
            ][..],
        ),
        (
            "../../tests/reject/235_m5c_g8_ok_unit_value.pk",
            &["`Ok()` takes no value", "fix │ return Ok()"][..],
        ),
        (
            "../../tests/reject/236_m5c_g8_fn_arrow_unit.pk",
            &[
                "functions that return nothing omit `-> ()`",
                "fix │ fn f() {",
            ][..],
        ),
        (
            "../../tests/reject/237_m5c_g8_let_unit_var.pk",
            &[
                "there is no `()` type; `void` cannot be stored in a variable",
                "fix │ work()",
            ][..],
        ),
        (
            "../../tests/reject/238_m5c_g8_return_unit.pk",
            &["there is no `()` value; use bare `return`", "fix │ return"][..],
        ),
        (
            "../../tests/reject/239_m5c_g8_real_tuple_type.pk",
            &[
                "there are no tuples; use a struct",
                "hint: define a struct with named fields",
            ][..],
        ),
        (
            "../../tests/reject/240_m5c_if_then_missing_return.pk",
            &[
                "`if x == y then Err(\"SAME!\") else Ok(\"DIFF!\")` is computed but not returned",
                "fix │ return if x == y then Err(\"SAME!\") else Ok(\"DIFF!\")",
            ][..],
        ),
    ];

    for (rel, needles) in cases {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(rel);
        let out = Command::new(proto)
            .args(["check", path.to_str().unwrap()])
            .output()
            .expect("run proto check");
        assert!(!out.status.success(), "expected failure for {rel}");
        let stderr = String::from_utf8_lossy(&out.stderr);
        for needle in needles {
            assert!(
                stderr.contains(needle),
                "expected `{needle}` in stderr for {rel}:\n{stderr}"
            );
        }
    }
}
