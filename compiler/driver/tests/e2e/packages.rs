//! Packages: fixed-folder layout, manifests, `use` of dependencies, visibility, and dependency authority (`allow`).

use crate::c_ffi::{assert_ok, run_sanitized, write_tree};
use crate::common::{clang_available, temp_dir};
use std::fs;
use std::process::Command;

fn assert_check_rejects(app_dir: &std::path::Path, main_src: &str, expected: &str) {
    fs::create_dir_all(app_dir.join("src")).expect("mkdir src");
    fs::write(app_dir.join("src/main.den"), main_src).expect("write src/main.den");
    let out = crate::common::denim_cmd()
        .args(["check", app_dir.to_str().unwrap()])
        .output()
        .expect("denim check");
    assert!(!out.status.success(), "expected failure for:\n{main_src}");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains(expected),
        "expected `{expected}` in stderr, got:\n{stderr}"
    );
}

fn compile_and_run_c_under_sanitizers(dir: &std::path::Path, c_src: &str) -> String {
    let c_path = dir.join("exit_m4c.c");
    let bin_path = dir.join("exit_m4c_san");
    fs::write(&c_path, c_src).expect("write c");
    let cc = Command::new("clang")
        .args([
            "-std=c11",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-pedantic",
            "-fno-strict-aliasing",
            "-fsanitize=undefined,address",
            "-fno-omit-frame-pointer",
            "-DDENIM_CHECK_LEAKS",
            c_path.to_str().unwrap(),
            "-o",
            bin_path.to_str().unwrap(),
        ])
        .output()
        .expect("clang san");
    assert!(
        cc.status.success(),
        "clang sanitizer build failed:\n{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let san_run = Command::new(&bin_path).output().expect("run san bin");
    assert!(
        san_run.status.success(),
        "sanitizer run failed:\n{}",
        String::from_utf8_lossy(&san_run.stderr)
    );
    String::from_utf8_lossy(&san_run.stdout).into_owned()
}

#[test]
fn m4c_flat_folder_shares_private_items_across_files() {
    if !clang_available() {
        return;
    }
    let dir = temp_dir("pkg-src-files");
    let pkg_dir = dir.join("myapp");
    fs::create_dir_all(pkg_dir.join("src/sub")).expect("create pkg/src/sub");
    fs::write(
        pkg_dir.join("package.toml"),
        "[package]\nname = \"myapp\"\nversion = \"0.1.0\"\n",
    )
    .expect("write package.toml");

    // Non-pub struct, const, global, fn, and impl split across `src/` subfolders.
    fs::write(
        pkg_dir.join("src/sub/types.den"),
        "\
const BASE: int = 10

struct Pair {
    a: int
    b: int

    fn sum(self) -> int {
        return self.a + self.b
    }
}

fn make_pair(x: int) -> Pair {
    return Pair{a: x, b: BASE}
}
",
    )
    .expect("write src/sub/types.den");

    fs::write(
        pkg_dir.join("src/main.den"),
        "\
fn main() {
    p := make_pair(32)
    print(\"{p.sum()}\")
}
",
    )
    .expect("write src/main.den");

    let run = crate::common::denim_cmd()
        .args(["run", pkg_dir.to_str().unwrap()])
        .env("DENIM_CACHE_DIR", dir.join("cache"))
        .output()
        .expect("denim run folder");

    assert!(
        run.status.success(),
        "denim run failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "42");
}

#[test]
fn m4c_flat_folder_ignores_subdirectories() {
    let dir = temp_dir("pkg-ignores-testdata");
    let pkg_dir = dir.join("mypkg");
    fs::create_dir_all(pkg_dir.join("src")).expect("create src");
    fs::create_dir_all(pkg_dir.join("testdata")).expect("create testdata");
    fs::create_dir_all(pkg_dir.join("examples")).expect("create examples");
    fs::write(
        pkg_dir.join("package.toml"),
        "[package]\nname = \"mypkg\"\nversion = \"0.1.0\"\n",
    )
    .expect("write package.toml");

    fs::write(
        pkg_dir.join("testdata/hidden.den"),
        "fn hidden_fn() -> int { return 99 }\n",
    )
    .expect("write testdata/hidden.den");
    fs::write(
        pkg_dir.join("examples/demo.den"),
        "fn demo_fn() -> int { return 1 }\n",
    )
    .expect("write examples/demo.den");
    fs::write(
        pkg_dir.join("src/main.den"),
        "fn main() {\n    print(\"{hidden_fn()}\")\n}\n",
    )
    .expect("write src/main.den");

    let check = crate::common::denim_cmd()
        .args(["check", pkg_dir.to_str().unwrap()])
        .output()
        .expect("denim check");

    assert!(
        !check.status.success(),
        "testdata/*.den must not be included"
    );
    let stderr = String::from_utf8_lossy(&check.stderr);
    assert!(
        stderr.contains("unknown") || stderr.contains("hidden_fn"),
        "expected unknown function diagnostic, got:\n{stderr}"
    );
}

#[test]
fn m4c_multi_file_error_reports_exact_file_and_line() {
    let dir = temp_dir("multi-err");
    let pkg_dir = dir.join("errpkg");
    fs::create_dir_all(pkg_dir.join("src")).expect("create pkg/src dir");
    fs::write(
        pkg_dir.join("package.toml"),
        "[package]\nname = \"errpkg\"\nversion = \"0.1.0\"\n",
    )
    .expect("write package.toml");

    fs::write(
        pkg_dir.join("src/a.den"),
        "\
// line 1
// line 2
// line 3
fn ok_fn() -> int {
    return 1
}
",
    )
    .expect("write src/a.den");

    fs::write(
        pkg_dir.join("src/b.den"),
        "\
fn main() {
    x: int = \"bad\"
    print(\"{x}\")
}
",
    )
    .expect("write src/b.den");

    let check = crate::common::denim_cmd()
        .args(["check", pkg_dir.to_str().unwrap()])
        .output()
        .expect("denim check");

    assert!(!check.status.success());
    let stderr = String::from_utf8_lossy(&check.stderr);
    assert!(
        stderr.contains("src/b.den:2:"),
        "expected error localized to src/b.den:2, got:\n{stderr}"
    );
}

#[test]
fn m4c_c_symbols_prefixed_per_package() {
    let src_a = "\
const MAX: int = 7
mut COUNTER := Atomic.new(0)
struct Box {
    v: int

    fn get(self) -> int {
        return self.v
    }
}
fn make() -> Box {
    return Box{v: MAX}
}
";
    let src_b = "\
fn main() {
    b := make()
    COUNTER.store(b.get())
    print(\"{COUNTER.load()}\")
}
";
    let sm = denim_syntax::SourceMap::from_files(vec![
        ("a.den".to_string(), src_a.to_string()),
        ("b.den".to_string(), src_b.to_string()),
    ]);
    let mut asts = Vec::new();
    for entry in sm.entries() {
        let p = denim_syntax::parse_with_offset(sm.slice_entry(entry), entry.start);
        assert!(p.errors.is_empty(), "{:?}", p.errors);
        asts.push(p.file);
    }
    let checked = denim_sema::check_package_files(Some("my-pkg"), sm.combined(), &asts);
    assert!(checked.errors.is_empty(), "{:?}", checked.errors);

    let mut mir = denim_mir::lower("my-pkg", sm.combined(), &checked.module);
    denim_lower::insert_drops(&mut mir);
    let check_errs = denim_check::check_module(sm.combined(), &mut mir);
    assert!(check_errs.is_empty(), "{check_errs:?}");
    let (_, cert) = denim_prove::prove_module_with_cert(&mut mir);
    let report = denim_certify::certify_module(&mut mir, &cert);
    assert_eq!(report.rejected_checks, 0, "{:?}", report.rejections);
    denim_lower::lower_module(
        &mut mir,
        denim_lower::LowerOptions {
            is_test_build: false,
            ..denim_lower::LowerOptions::default()
        },
    );
    let c = denim_cgen::emit_c(&mir);

    assert!(
        c.contains("denim_ty_my_pkg_Box"),
        "missing prefixed struct:\n{c}"
    );
    assert!(
        c.contains("denim_fn_my_pkg_make"),
        "missing prefixed fn:\n{c}"
    );
    assert!(
        c.contains("denim_fn_my_pkg_3Box_3get"),
        "missing prefixed method:\n{c}"
    );
    assert!(
        c.contains("denim_c_my_pkg_MAX"),
        "missing prefixed const:\n{c}"
    );
    assert!(
        c.contains("denim_g_my_pkg_COUNTER"),
        "missing prefixed global:\n{c}"
    );
}

#[test]
fn m4c_single_file_without_manifest_still_works() {
    if !clang_available() {
        return;
    }
    let dir = temp_dir("single");
    let file = dir.join("solo.den");
    fs::write(&file, "fn main() {\n    print(\"solo ok\")\n}\n").expect("write solo.den");

    let run = crate::common::denim_cmd()
        .args(["run", file.to_str().unwrap()])
        .env("DENIM_CACHE_DIR", dir.join("cache"))
        .output()
        .expect("denim run single");

    assert!(
        run.status.success(),
        "denim run failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "solo ok");
}

#[test]
fn m4c_manifest_parsed_for_folder_and_file_in_folder() {
    if !clang_available() {
        return;
    }
    let dir = temp_dir("manifest-ok");
    let app_dir = dir.join("app");
    let helper_dir = dir.join("helper");
    fs::create_dir_all(app_dir.join("src")).expect("create app/src");
    fs::create_dir_all(helper_dir.join("src")).expect("create helper/src");
    fs::write(
        helper_dir.join("package.toml"),
        "[package]\nname = \"helper\"\nversion = \"0.1.0\"\n",
    )
    .expect("write helper manifest");
    fs::write(
        helper_dir.join("src/lib.den"),
        "pub fn ping() -> int { return 1 }\n",
    )
    .expect("write helper/src/lib.den");
    fs::write(
        app_dir.join("package.toml"),
        "\
[package]
name = \"demo_app\"
version = \"0.1.0\"

[deps]
helper = { path = \"../helper\", allow = [\"fs\"] }

[checks]
unproved = \"runtime\"
oom = \"stop\"
",
    )
    .expect("write package.toml");
    fs::write(
        app_dir.join("src/main.den"),
        "fn main() {\n    print(\"ok\")\n}\n",
    )
    .expect("write src/main.den");

    let check_dir = crate::common::denim_cmd()
        .args(["check", app_dir.to_str().unwrap()])
        .output()
        .expect("denim check dir");
    assert!(
        check_dir.status.success(),
        "denim check dir failed:\n{}",
        String::from_utf8_lossy(&check_dir.stderr)
    );
    assert!(
        String::from_utf8_lossy(&check_dir.stdout).contains("checked demo_app:"),
        "expected package name from manifest, got:\n{}",
        String::from_utf8_lossy(&check_dir.stdout)
    );

    let check_file = crate::common::denim_cmd()
        .args(["check", app_dir.join("src/main.den").to_str().unwrap()])
        .output()
        .expect("denim check src/main.den");
    assert!(
        check_file.status.success(),
        "denim check src/main.den failed:\n{}",
        String::from_utf8_lossy(&check_file.stderr)
    );
    assert!(String::from_utf8_lossy(&check_file.stdout).contains("checked demo_app:"));
}

#[test]
fn m4c_manifest_rejects_unknown_keys_and_missing_dep_path() {
    let dir = temp_dir("manifest-bad");
    let app_dir = dir.join("app");
    fs::create_dir_all(app_dir.join("src")).expect("create app/src");
    fs::write(app_dir.join("src/main.den"), "fn main() {}\n").expect("write src/main.den");

    // 1. Unknown key
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\nfoo = 123\n",
    )
    .expect("write bad key");
    let out1 = crate::common::denim_cmd()
        .args(["check", app_dir.to_str().unwrap()])
        .output()
        .expect("denim check");
    assert!(!out1.status.success());
    let err1 = String::from_utf8_lossy(&out1.stderr);
    assert!(err1.contains("unknown key `foo`"), "got:\n{err1}");

    // 2. Missing dep directory
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n[deps]\nmissing = { path = \"../does_not_exist\" }\n",
    )
    .expect("write missing dep");
    let out2 = crate::common::denim_cmd()
        .args(["check", app_dir.to_str().unwrap()])
        .output()
        .expect("denim check");
    assert!(!out2.status.success());
    let err2 = String::from_utf8_lossy(&out2.stderr);
    assert!(err2.contains("does not exist"), "got:\n{err2}");
}

#[test]
fn m4fix_manifest_errors_use_standard_diagnostic_layout() {
    let dir = temp_dir("manifest-diag");
    let app_dir = dir.join("app");
    let mid_dir = dir.join("mid");
    let helper_dir = dir.join("helper");
    fs::create_dir_all(app_dir.join("src")).expect("mkdir app/src");
    fs::create_dir_all(mid_dir.join("src")).expect("mkdir mid/src");
    fs::create_dir_all(helper_dir.join("src")).expect("mkdir helper/src");
    fs::write(app_dir.join("src/main.den"), "fn main() {}\n").expect("write app main");
    fs::write(
        mid_dir.join("src/lib.den"),
        "pub fn f() -> int { return 1 }\n",
    )
    .expect("write mid");
    fs::write(
        helper_dir.join("src/lib.den"),
        "pub fn g() -> int { return 1 }\n",
    )
    .expect("write helper");

    // 1. Unknown key in dep entry: location first, no `denim check:` prefix, code `fix │`.
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n[deps]\nhelper = { path = \"../helper\", extra = 1 }\n",
    )
    .expect("write unknown key manifest");
    let out1 = crate::common::denim_cmd()
        .args(["check", "."])
        .current_dir(&app_dir)
        .output()
        .expect("denim check unknown key");
    assert!(!out1.status.success());
    let e1 = String::from_utf8_lossy(&out1.stderr);
    assert!(e1.starts_with("\npackage.toml:5:"), "got:\n{e1}");
    assert!(!e1.contains("denim check:"), "got:\n{e1}");
    assert!(
        e1.contains("5 │ helper = { path = \"../helper\", extra = 1 }"),
        "got:\n{e1}"
    );
    assert!(
        e1.contains("fix │ helper = { path = \"../helper\" }"),
        "got:\n{e1}"
    );

    // 2. Bad value in `[checks]`: location first, source line, code `fix │`.
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n[checks]\nunproved = \"warn\"\n",
    )
    .expect("write bad value manifest");
    let out2 = crate::common::denim_cmd()
        .args(["check", "."])
        .current_dir(&app_dir)
        .output()
        .expect("denim check bad val");
    assert!(!out2.status.success());
    let e2 = String::from_utf8_lossy(&out2.stderr);
    assert!(e2.starts_with("\npackage.toml:5:"), "got:\n{e2}");
    assert!(e2.contains("5 │ unproved = \"warn\""), "got:\n{e2}");
    assert!(e2.contains("fix │ unproved = \"error\""), "got:\n{e2}");

    // 3. Missing dep path: location first, source line, code `fix │`.
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n[deps]\nhelper = { path = \"../missing\" }\n",
    )
    .expect("write missing path manifest");
    let out3 = crate::common::denim_cmd()
        .args(["check", "."])
        .current_dir(&app_dir)
        .output()
        .expect("denim check missing path");
    assert!(!out3.status.success());
    let e3 = String::from_utf8_lossy(&out3.stderr);
    assert!(e3.starts_with("\npackage.toml:5:"), "got:\n{e3}");
    assert!(!e3.contains("denim check:"), "got:\n{e3}");
    assert!(
        e3.contains("5 │ helper = { path = \"../missing\" }"),
        "got:\n{e3}"
    );
    assert!(
        e3.contains("fix │ helper = { path = \"../helper\" }"),
        "got:\n{e3}"
    );

    // 4. "cannot grant" error: exact parent manifest location, source line, code `fix │`.
    fs::write(
        helper_dir.join("package.toml"),
        "[package]\nname = \"helper\"\nversion = \"0.1.0\"\n",
    )
    .expect("write helper manifest");
    fs::write(
        mid_dir.join("package.toml"),
        "[package]\nname = \"mid\"\nversion = \"0.1.0\"\n[deps]\nhelper = { path = \"../helper\", allow = [\"fs\"] }\n",
    )
    .expect("write mid manifest");
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n\n[deps]\nmid = { path = \"../mid\" }\n",
    )
    .expect("write app manifest");
    let out4 = crate::common::denim_cmd()
        .args(["run", "."])
        .current_dir(&app_dir)
        .output()
        .expect("denim run cannot grant");
    assert!(!out4.status.success());
    let e4 = String::from_utf8_lossy(&out4.stderr);
    assert!(
        e4.starts_with("\npackage.toml:6:1: package `mid` cannot grant `fs` to `helper`: `mid` is not allowed `fs`"),
        "got:\n{e4}"
    );
    assert!(e4.contains("6 │ mid = { path = \"../mid\" }"), "got:\n{e4}");
    assert!(
        e4.contains("fix │ mid = { path = \"../mid\", allow = [\"fs\"] }"),
        "got:\n{e4}"
    );
}

#[test]
fn m4c_use_dep_qualified_calls_types_consts_and_struct_literals() {
    if !clang_available() {
        return;
    }
    let dir = temp_dir("use-dep");
    let helper_dir = dir.join("helper");
    let app_dir = dir.join("app");
    fs::create_dir_all(helper_dir.join("src")).expect("create helper/src");
    fs::create_dir_all(app_dir.join("src")).expect("create app/src");

    fs::write(
        helper_dir.join("package.toml"),
        "[package]\nname = \"helper\"\nversion = \"0.1.0\"\n",
    )
    .expect("write helper manifest");
    fs::write(
        helper_dir.join("src/lib.den"),
        "\
pub const OFFSET: int = 10

pub struct Point {
    pub x: int
    pub y: int

    pub fn sum(self) -> int {
        return self.x + self.y
    }
}

pub enum Status {
    Ok(v: int)
    Empty
}

pub fn make(x: int) -> Point {
    return Point{x: x, y: OFFSET}
}

pub fn wrap(p: Point) -> Status {
    return Status.Ok(p.sum())
}
",
    )
    .expect("write helper/lib.den");

    fs::write(
        app_dir.join("package.toml"),
        "\
[package]
name = \"app\"
version = \"0.1.0\"

[deps]
helper = { path = \"../helper\" }
",
    )
    .expect("write app manifest");
    fs::write(
        app_dir.join("src/main.den"),
        "\
use helper

fn main() {
    p1 := helper.make(5)
    p2 := helper.Point{x: 20, y: helper.OFFSET}
    s := helper.wrap(p2)
    mut out := 0
    switch s {
        case helper.Status.Ok(v):
            out = v
        case helper.Status.Empty:
            out = -1
    }
    print(\"{p1.sum()} {out}\")
}
",
    )
    .expect("write app/src/main.den");

    let run = crate::common::denim_cmd()
        .args(["run", app_dir.to_str().unwrap()])
        .env("DENIM_CACHE_DIR", dir.join("cache"))
        .output()
        .expect("denim run app");

    assert!(
        run.status.success(),
        "denim run failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "15 30");
}

#[test]
fn m4c_rejects_unqualified_private_unlisted_unused_and_cyclic_deps() {
    let dir = temp_dir("dep-rejects");
    let helper_dir = dir.join("helper");
    let app_dir = dir.join("app");
    fs::create_dir_all(helper_dir.join("src")).expect("create helper/src");
    fs::create_dir_all(app_dir.join("src")).expect("create app/src");

    fs::write(
        helper_dir.join("package.toml"),
        "[package]\nname = \"helper\"\nversion = \"0.1.0\"\n",
    )
    .expect("write helper manifest");
    fs::write(
        helper_dir.join("src/lib.den"),
        "\
fn secret_fn() -> int { return 1 }
pub fn public_fn() -> int { return secret_fn() }
",
    )
    .expect("write helper");
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n[deps]\nhelper = { path = \"../helper\" }\n",
    )
    .expect("write app manifest");

    // 1. Private function rejected
    fs::write(
        app_dir.join("src/main.den"),
        "use helper\nfn main() { _ := helper.secret_fn() }\n",
    )
    .expect("write private test");
    let out = crate::common::denim_cmd()
        .args(["check", app_dir.to_str().unwrap()])
        .output()
        .expect("denim check");
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("is private"));

    // 2. Unqualified call rejected (always qualified)
    fs::write(
        app_dir.join("src/main.den"),
        "use helper\nfn main() { _ := public_fn() }\n",
    )
    .expect("write unqualified test");
    let out = crate::common::denim_cmd()
        .args(["check", app_dir.to_str().unwrap()])
        .output()
        .expect("denim check");
    assert!(!out.status.success());

    // 3. Per-file use scoping: a.den imports helper, b.den does not
    fs::write(
        app_dir.join("src/main.den"),
        "use helper\nfn main() { print(\"{helper.public_fn()}\") }\n",
    )
    .expect("write main.den");
    fs::write(
        app_dir.join("src/other.den"),
        "fn other() -> int { return helper.public_fn() }\n",
    )
    .expect("write other.den");
    let out = crate::common::denim_cmd()
        .args(["check", app_dir.to_str().unwrap()])
        .output()
        .expect("denim check");
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("add `use helper`"));
    let _ = fs::remove_file(app_dir.join("src/other.den"));

    // 4. Unused `use helper` emits a non-blocking hint.
    fs::write(app_dir.join("src/main.den"), "use helper\nfn main() {}\n").expect("write unused");
    let out = crate::common::denim_cmd()
        .args(["check", app_dir.to_str().unwrap()])
        .output()
        .expect("denim check");
    assert!(
        out.status.success(),
        "unused import must be a hint, not an error:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(String::from_utf8_lossy(&out.stderr).contains("hint: unused import `helper`"));

    // 5. Dependency cycle detected
    fs::write(
        helper_dir.join("package.toml"),
        "[package]\nname = \"helper\"\nversion = \"0.1.0\"\n[deps]\napp = { path = \"../app\" }\n",
    )
    .expect("write cyclic helper");
    let out = crate::common::denim_cmd()
        .args(["check", app_dir.to_str().unwrap()])
        .output()
        .expect("denim check");
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("dependency cycle"));
}

#[test]
fn m4c_field_visibility_rule_readonly_external_lit_and_impl() {
    if !clang_available() {
        return;
    }
    let dir = temp_dir("field-vis");
    let helper_dir = dir.join("helper");
    let app_dir = dir.join("app");
    fs::create_dir_all(helper_dir.join("src")).expect("create helper/src");
    fs::create_dir_all(app_dir.join("src")).expect("create app/src");

    fs::write(
        helper_dir.join("package.toml"),
        "[package]\nname = \"helper\"\nversion = \"0.1.0\"\n",
    )
    .expect("write helper manifest");
    fs::write(
        helper_dir.join("src/lib.den"),
        "\
pub struct Box {
    pub val: int
    secret: int
}

pub fn make_box(v: int) -> Box {
    return Box{val: v, secret: v * 2}
}

pub struct Bounded {
    pub count: int
    pub tag: int
    assert(count >= 0)

    pub fn new(c: int, t: int) -> Bounded {
        return Bounded{count: c, tag: t}
    }

    pub fn inc(mut self) {
        self.count += 1
    }
}
",
    )
    .expect("write helper");

    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n[deps]\nhelper = { path = \"../helper\" }\n",
    )
    .expect("write app manifest");

    // 1. Valid: read pub field, mutate non-rule pub field, read rule-named pub field, update via method
    fs::write(
        app_dir.join("src/main.den"),
        "\
use helper
fn main() {
    b := helper.make_box(10)
    mut d := helper.Bounded.new(1, 2)
    d.tag = 5
    d.inc()
    print(\"{b.val} {d.count} {d.tag}\")
}
",
    )
    .expect("write valid main");
    let run = crate::common::denim_cmd()
        .args(["run", app_dir.to_str().unwrap()])
        .env("DENIM_CACHE_DIR", dir.join("cache"))
        .output()
        .expect("denim run");
    assert!(
        run.status.success(),
        "valid field vis failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "10 2 5");

    // 2-6. Reject private read, external lit with private field, rule-named write, rule lit, external impl
    assert_check_rejects(
        &app_dir,
        "use helper\nfn main() { b := helper.make_box(1)\n print(\"{b.secret}\") }\n",
        "field `secret` of `helper.Box` is private",
    );
    assert_check_rejects(
        &app_dir,
        "use helper\nfn main() { _ := helper.Box{val: 1, secret: 2} }\n",
        "cannot construct `helper.Box` outside its package",
    );
    assert_check_rejects(
        &app_dir,
        "use helper\nfn main() { mut d := helper.Bounded.new(1, 2)\n d.count = 99 }\n",
        "is read-only outside its package",
    );
    assert_check_rejects(
        &app_dir,
        "use helper\nfn main() { _ := helper.Bounded{count: -1, tag: 0} }\n",
        "has a struct rule",
    );
    assert_check_rejects(
        &app_dir,
        "use helper\nimpl helper.Box { fn extra(self) -> int { return self.val } }\nfn main() {}\n",
        "`impl` is gone: methods are written inside their type",
    );
}

#[test]
fn m4c_authority_allow_enforcement_and_fix_line() {
    if !clang_available() {
        return;
    }
    let dir = temp_dir("authority");
    let helper_dir = dir.join("helper");
    let app_dir = dir.join("app");
    fs::create_dir_all(helper_dir.join("src")).expect("create helper/src");
    fs::create_dir_all(app_dir.join("src")).expect("create app/src");

    fs::write(
        helper_dir.join("package.toml"),
        "[package]\nname = \"helper\"\nversion = \"0.1.0\"\n",
    )
    .expect("write helper manifest");
    fs::write(
        helper_dir.join("src/lib.den"),
        "use std.fs\npub fn load(path: string) -> Result[string, fs.Error] { return fs.read(path) }\n",
    )
    .expect("write helper");
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n[deps]\nhelper = { path = \"../helper\" }\n",
    )
    .expect("write app manifest without allow");
    fs::write(
        app_dir.join("src/main.den"),
        "\
use std.sim
use helper

fn main() {
    mut disk := sim.Disk.new()
    disk.add(\"msg.txt\", \"allowed!\")
    with Fs = disk.fs() {
        text := helper.load(\"msg.txt\") or \"missing\"
        print(text)
    }
}
",
    )
    .expect("write app main");

    let denied = crate::common::denim_cmd()
        .args(["check", app_dir.to_str().unwrap()])
        .output()
        .expect("denim check denied");
    assert!(!denied.status.success());
    let err = String::from_utf8_lossy(&denied.stderr);
    assert!(
        err.contains("helper = { path = \"../helper\", allow = [\"fs\"] }"),
        "expected exact manifest fix line, got:\n{err}"
    );

    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n[deps]\nhelper = { path = \"../helper\", allow = [\"fs\"] }\n",
    )
    .expect("write app manifest with allow");
    let run = crate::common::denim_cmd()
        .args(["run", app_dir.to_str().unwrap()])
        .env("DENIM_CACHE_DIR", dir.join("cache"))
        .output()
        .expect("denim run allowed");
    assert!(
        run.status.success(),
        "expected allowed run to succeed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "allowed!");
}

#[test]
fn m4c_authority_closure_delegation_needs_no_allow() {
    if !clang_available() {
        return;
    }
    let dir = temp_dir("authority-closure");
    let helper_dir = dir.join("helper");
    let app_dir = dir.join("app");
    fs::create_dir_all(helper_dir.join("src")).expect("create helper/src");
    fs::create_dir_all(app_dir.join("src")).expect("create app/src");

    fs::write(
        helper_dir.join("package.toml"),
        "[package]\nname = \"helper\"\nversion = \"0.1.0\"\n",
    )
    .expect("write helper manifest");
    fs::write(
        helper_dir.join("src/lib.den"),
        "pub fn run_cb(f: fn() -> string) -> string { return f() }\n",
    )
    .expect("write pure helper");
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n[deps]\nhelper = { path = \"../helper\" }\n",
    )
    .expect("write pure app manifest");
    fs::write(
        app_dir.join("src/main.den"),
        "\
use std.fs
use std.sim
use helper

fn main() {
    mut disk := sim.Disk.new()
    disk.add(\"a.txt\", \"delegated\")
    with Fs = disk.fs() {
        s := helper.run_cb(() => fs.read(\"a.txt\") or \"none\")
        print(s)
    }
}
",
    )
    .expect("write delegation main");
    let run_del = crate::common::denim_cmd()
        .args(["run", app_dir.to_str().unwrap()])
        .env("DENIM_CACHE_DIR", dir.join("cache"))
        .output()
        .expect("denim run delegation");
    assert!(
        run_del.status.success(),
        "closure delegation should succeed:\n{}",
        String::from_utf8_lossy(&run_del.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run_del.stdout).trim(), "delegated");
}

#[test]
fn m4c_authority_transitive_grant_rejected_unless_parent_holds_kind() {
    let dir = temp_dir("transitive-cap");
    let leaf_dir = dir.join("leaf");
    let mid_dir = dir.join("mid");
    let app_dir = dir.join("app");
    fs::create_dir_all(leaf_dir.join("src")).expect("leaf/src");
    fs::create_dir_all(mid_dir.join("src")).expect("mid/src");
    fs::create_dir_all(app_dir.join("src")).expect("app/src");

    fs::write(
        leaf_dir.join("package.toml"),
        "[package]\nname = \"leaf\"\nversion = \"0.1.0\"\n",
    )
    .expect("write leaf manifest");
    fs::write(
        leaf_dir.join("src/lib.den"),
        "use std.os\npub fn env_x() -> Option[string] { return os.var(\"X\") }\n",
    )
    .expect("write leaf");
    fs::write(
        mid_dir.join("package.toml"),
        "[package]\nname = \"mid\"\nversion = \"0.1.0\"\n[deps]\nleaf = { path = \"../leaf\", allow = [\"vars\"] }\n",
    )
    .expect("write mid manifest");
    fs::write(
        mid_dir.join("src/lib.den"),
        "use leaf\npub fn get_x() -> Option[string] { return leaf.env_x() }\n",
    )
    .expect("write mid lib");
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n[deps]\nmid = { path = \"../mid\" }\n",
    )
    .expect("write app manifest");
    fs::write(
        app_dir.join("src/main.den"),
        "use mid\nfn main() { _ := mid.get_x() }\n",
    )
    .expect("write app main");

    // Rejected: mid does not hold `vars` so it cannot pass `vars` to leaf
    let denied = crate::common::denim_cmd()
        .args(["check", app_dir.to_str().unwrap()])
        .output()
        .expect("denim check denied");
    assert!(!denied.status.success());
    let err = String::from_utf8_lossy(&denied.stderr);
    assert!(
        err.contains("cannot grant `vars` to `leaf`"),
        "expected transitive grant error, got:\n{err}"
    );

    // Allowed once app grants `vars` to mid
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n[deps]\nmid = { path = \"../mid\", allow = [\"vars\"] }\n",
    )
    .expect("write allowed app manifest");
    let ok = crate::common::denim_cmd()
        .args(["check", app_dir.to_str().unwrap()])
        .output()
        .expect("denim check ok");
    assert!(
        ok.status.success(),
        "expected transitive grant to succeed:\n{}",
        String::from_utf8_lossy(&ok.stderr)
    );
}

#[test]
fn m4c_exit_test_pkg_allow_under_sanitizers() {
    if !clang_available() {
        return;
    }
    let dir = temp_dir("exit-m4c");
    let helper_dir = dir.join("helper");
    let app_dir = dir.join("app");
    fs::create_dir_all(helper_dir.join("src")).expect("helper/src");
    fs::create_dir_all(app_dir.join("src")).expect("app/src");

    let helper_src = "\
pub struct Box {
    pub val: int
    secret: int
}

pub fn make(v: int) -> Box {
    return Box{ val: v, secret: 1 }
}
";
    let main_src = "\
use helper

fn main() {
    b := helper.make(7)
    print(\"{b.val}\")
}
";
    fs::write(
        helper_dir.join("package.toml"),
        "[package]\nname = \"helper\"\nversion = \"0.1.0\"\n",
    )
    .expect("helper toml");
    fs::write(helper_dir.join("src/lib.den"), helper_src).expect("helper lib");
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n[deps]\nhelper = { path = \"../helper\" }\n",
    )
    .expect("app toml");
    fs::write(app_dir.join("src/main.den"), main_src).expect("app main");

    let run = crate::common::denim_cmd()
        .args(["run", app_dir.to_str().unwrap()])
        .env("DENIM_CACHE_DIR", dir.join("cache"))
        .output()
        .expect("denim run exit test");
    assert!(
        run.status.success(),
        "{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "7");

    let lock = denim_pkg::parse_lockfile(
        &fs::read_to_string(app_dir.join("package.lock")).expect("read package.lock"),
    )
    .expect("parse package.lock");
    let helper_lock = lock
        .packages
        .iter()
        .find(|p| p.name == "helper")
        .expect("helper lock");
    assert!(helper_lock.caps.is_empty());
    assert_eq!(helper_lock.pub_fn_allocs.get("make"), Some(&false));

    let sm = denim_syntax::SourceMap::from_files(vec![
        ("helper/lib.den".to_string(), helper_src.to_string()),
        ("app/main.den".to_string(), main_src.to_string()),
    ]);
    let ast_helper =
        denim_syntax::parse_with_offset(sm.slice_entry(&sm.entries()[0]), sm.entries()[0].start);
    let ast_app =
        denim_syntax::parse_with_offset(sm.slice_entry(&sm.entries()[1]), sm.entries()[1].start);
    let pkgs = vec![
        denim_sema::PackageInput {
            name: Some("helper".to_string()),
            is_root: false,
            int_width: denim_sema::IntWidth::Portable32Or64,
            listed_os: denim_sema::ListedOs::ALL,
            allowed: denim_sema::AllowedCaps::default(),
            dep_alias: Some("helper".to_string()),
            dep_path: Some("../helper".to_string()),
            manifest_path: None,
            dep_line: None,
            deps: std::collections::HashMap::new(),
            test_deps: std::collections::HashMap::new(),
            files: vec![ast_helper.file],
        },
        denim_sema::PackageInput {
            name: Some("app".to_string()),
            is_root: true,
            int_width: denim_sema::IntWidth::Portable32Or64,
            listed_os: denim_sema::ListedOs::ALL,
            allowed: denim_sema::AllowedCaps::all(),
            dep_alias: None,
            dep_path: None,
            manifest_path: None,
            dep_line: None,
            deps: [("helper".to_string(), "helper".to_string())]
                .into_iter()
                .collect(),
            test_deps: std::collections::HashMap::new(),
            files: vec![ast_app.file],
        },
    ];
    let checked = denim_sema::check_workspace(sm.combined(), &pkgs);
    assert!(checked.errors.is_empty(), "{:?}", checked.errors);
    let mut mir = denim_mir::lower("app", sm.combined(), &checked.module);
    denim_lower::insert_drops(&mut mir);
    assert!(denim_check::check_module(sm.combined(), &mut mir).is_empty());
    let (_, cert) = denim_prove::prove_module_with_cert(&mut mir);
    let report = denim_certify::certify_module(&mut mir, &cert);
    assert_eq!(report.rejected_checks, 0, "{:?}", report.rejections);
    denim_lower::lower_module(
        &mut mir,
        denim_lower::LowerOptions {
            is_test_build: false,
            ..denim_lower::LowerOptions::default()
        },
    );
    let c_src = denim_cgen::emit_c(&mir);
    let out = compile_and_run_c_under_sanitizers(&dir, &c_src);
    assert_eq!(out.trim(), "7");
}

const S2_RUNNER_SRC: &str = "\
use std.proc

pub fn ping() -> Result[proc.Output, proc.Error] {
    return proc.run(proc.Cmd{
        bin: \"/bin/echo\",
        args: [..]string{\"ok\"},
        dir: None,
        input: \"\",
    })
}
";

const S3_LISTER_SRC: &str = "\
use std.fs

pub fn names(p: string) -> Result[[..]fs.DirEntry, fs.Error] {
    return fs.list(p)
}
";

#[test]
fn s2_s3_dep_proc_and_fs_list_require_manifest_allow() {
    let dir = temp_dir("s2_s3_dep_allow");
    let app_dir = dir.join("app");
    let runner_dir = dir.join("runner");
    let lister_dir = dir.join("lister");
    fs::create_dir_all(app_dir.join("src")).expect("mkdir app/src");
    fs::create_dir_all(runner_dir.join("src")).expect("mkdir runner/src");
    fs::create_dir_all(lister_dir.join("src")).expect("mkdir lister/src");

    fs::write(
        runner_dir.join("package.toml"),
        "[package]\nname = \"runner\"\nversion = \"0.1.0\"\n",
    )
    .expect("write runner manifest");
    fs::write(
        lister_dir.join("package.toml"),
        "[package]\nname = \"lister\"\nversion = \"0.1.0\"\n",
    )
    .expect("write lister manifest");
    fs::write(runner_dir.join("src/runner.den"), S2_RUNNER_SRC)
        .expect("write runner/src/runner.den");
    fs::write(lister_dir.join("src/lister.den"), S3_LISTER_SRC)
        .expect("write lister/src/lister.den");

    // 1. Without `allow = ["proc"]` or `allow = ["fs"]`, both dependencies are refused.
    fs::write(
        app_dir.join("package.toml"),
        "\
[package]
name = \"app\"
version = \"0.1.0\"

[deps]
runner = { path = \"../runner\" }
lister = { path = \"../lister\" }
",
    )
    .expect("write package.toml without allow");
    fs::write(
        app_dir.join("src/main.den"),
        "\
use runner
use lister

fn main() {
    _ := runner.ping()
    _ := lister.names(\".\")
}
",
    )
    .expect("write main.den");

    let denied = crate::common::denim_cmd()
        .args(["check", app_dir.to_str().unwrap()])
        .output()
        .expect("denim check denied");
    assert!(
        !denied.status.success(),
        "expected dep without allow to fail"
    );
    let stderr = String::from_utf8_lossy(&denied.stderr);
    assert!(
        stderr.contains("package `runner` uses `proc` (starts processes)"),
        "expected proc capability error, got:\n{stderr}"
    );
    assert!(
        stderr.contains("runner = { path = \"../runner\", allow = [\"proc\"] }"),
        "expected proc allow fix line, got:\n{stderr}"
    );
    assert!(
        stderr.contains("package `lister` uses `fs` (reads files)"),
        "expected fs.list capability error, got:\n{stderr}"
    );

    // 2. Granting `allow = ["proc"]` and `allow = ["fs"]` allows the build and records caps in lockfile.
    fs::write(
        app_dir.join("package.toml"),
        "\
[package]
name = \"app\"
version = \"0.1.0\"

[deps]
runner = { path = \"../runner\", allow = [\"proc\"] }
lister = { path = \"../lister\", allow = [\"fs\"] }
",
    )
    .expect("write package.toml with allow");

    let allowed = crate::common::denim_cmd()
        .args(["check", app_dir.to_str().unwrap()])
        .output()
        .expect("denim check allowed");
    assert!(
        allowed.status.success(),
        "expected check to pass with allow:\n{}",
        String::from_utf8_lossy(&allowed.stderr)
    );
    let lock = fs::read_to_string(app_dir.join("package.lock")).expect("read package.lock");
    assert!(
        lock.contains("\"proc\""),
        "expected lockfile to record proc capability:\n{lock}"
    );
    assert!(
        lock.contains("\"fs:read\""),
        "expected lockfile to record fs:read capability:\n{lock}"
    );
}

fn assert_pkg_misplaced_rejected(
    pkg_dir: &std::path::Path,
    rel_file: &str,
    content: &str,
    expected_headline: &str,
    expected_fix: &str,
) {
    let target = pkg_dir.join(rel_file);
    if let Some(parent) = target.parent() {
        fs::create_dir_all(parent).expect("mkdir parent");
    }
    fs::write(&target, content).expect("write misplaced file");
    let out = crate::common::denim_cmd()
        .current_dir(pkg_dir)
        .args(["build"])
        .output()
        .expect("denim build misplaced");
    let _ = fs::remove_file(&target);
    assert!(
        !out.status.success(),
        "expected misplaced `{rel_file}` to be rejected"
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains(expected_headline) && stderr.contains(expected_fix),
        "expected `{expected_headline}` and `{expected_fix}` for `{rel_file}`, got:\n{stderr}"
    );
}

fn assert_all_misplaced_cases(pkg: &std::path::Path) {
    let cases = [
        (
            "extra.den",
            "fn x() {}\n",
            "`extra.den` belongs in `src/`",
            "src/extra.den",
        ),
        (
            "stray.facts",
            "",
            "`stray.facts` belongs in `facts/`",
            "facts/stray.facts",
        ),
        ("stray.c", "", "`stray.c` belongs in `c/`", "c/stray.c"),
        ("stray.h", "", "`stray.h` belongs in `c/`", "c/stray.h"),
        ("src/bad.c", "", "`src/bad.c` belongs in `c/`", "c/bad.c"),
        ("src/bad.h", "", "`src/bad.h` belongs in `c/`", "c/bad.h"),
        (
            "src/bad.facts",
            "",
            "`src/bad.facts` belongs in `facts/`",
            "facts/bad.facts",
        ),
        (
            "facts/bad.den",
            "",
            "`facts/bad.den` belongs in `src/`",
            "src/bad.den",
        ),
        (
            "facts/bad.c",
            "",
            "`facts/bad.c` belongs in `c/`",
            "c/bad.c",
        ),
        (
            "c/bad.den",
            "",
            "`c/bad.den` belongs in `src/`",
            "src/bad.den",
        ),
        (
            "c/bad.facts",
            "",
            "`c/bad.facts` belongs in `facts/`",
            "facts/bad.facts",
        ),
    ];
    for (rel, body, headline_tail, dest) in cases {
        assert_pkg_misplaced_rejected(
            pkg,
            rel,
            body,
            &format!("denim build: {headline_tail}"),
            &format!("  fix │ move it to {dest}"),
        );
    }
    for folder in ["src", "facts", "c"] {
        assert_pkg_misplaced_rejected(
            pkg,
            &format!("{folder}/package.toml"),
            "",
            &format!("denim build: `{folder}/package.toml` cannot live inside `{folder}/`"),
            "  fix │ move it to its own package folder",
        );
    }
}

#[test]
fn pkg_fixed_folders_subfolders_skips_and_misplaced_files() {
    let dir = temp_dir("pkg-fixed-folders");
    let pkg = dir.join("app");
    fs::create_dir_all(pkg.join("src/a")).expect("mkdir src/a");
    fs::create_dir_all(pkg.join("src/.hidden")).expect("mkdir src/.hidden");
    fs::create_dir_all(pkg.join("facts")).expect("mkdir facts");
    fs::create_dir_all(pkg.join("c/posix")).expect("mkdir c/posix");
    fs::create_dir_all(pkg.join("testdata")).expect("mkdir testdata");
    fs::write(
        pkg.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n",
    )
    .expect("write package.toml");
    fs::write(pkg.join("README.md"), "# app\n").expect("write README");
    fs::write(
        pkg.join("src/main.den"),
        "fn main() { print(\"{val()}\") }\n",
    )
    .expect("main");
    fs::write(pkg.join("src/a/val.den"), "fn val() -> int { return 7 }\n").expect("val");
    fs::write(pkg.join("src/.hidden/ignored.den"), "fn main( {\n").expect("dotdir");
    fs::write(pkg.join("facts/sys.facts"), "// facts placeholder\n").expect("facts");
    fs::write(pkg.join("c/posix/sys.c"), "int x = 1;\n").expect("c file");
    fs::write(pkg.join("c/posix/sys.h"), "extern int x;\n").expect("h file");
    fs::write(pkg.join("testdata/broken.den"), "fn main( {\n").expect("testdata");

    #[cfg(unix)]
    {
        let linked = dir.join("linked_outside");
        fs::create_dir_all(&linked).expect("mkdir linked");
        fs::write(linked.join("bad.den"), "fn main( {\n").expect("write linked bad.den");
        std::os::unix::fs::symlink(&linked, pkg.join("src/symdir")).expect("symlink");
    }

    let ok = crate::common::denim_cmd()
        .args(["check", pkg.to_str().unwrap()])
        .output()
        .expect("denim check valid layout");
    assert!(
        ok.status.success(),
        "{}",
        String::from_utf8_lossy(&ok.stderr)
    );

    assert_all_misplaced_cases(&pkg);

    // Nested folder inside facts/ is rejected with a `fix │` line.
    fs::create_dir_all(pkg.join("facts/nested")).expect("mkdir facts/nested");
    let nested_out = crate::common::denim_cmd()
        .current_dir(&pkg)
        .args(["build"])
        .output()
        .expect("denim build nested facts");
    let _ = fs::remove_dir_all(pkg.join("facts/nested"));
    assert!(!nested_out.status.success());
    let nested_err = String::from_utf8_lossy(&nested_out.stderr);
    assert!(
        nested_err.contains("`facts/` is flat")
            && nested_err.contains("  fix │ move *.facts files directly into facts/"),
        "{nested_err}"
    );

    // Directory without package.toml is rejected.
    let no_toml = dir.join("no_manifest");
    fs::create_dir_all(&no_toml).expect("mkdir no_manifest");
    fs::write(no_toml.join("a.den"), "fn main() {}\n").expect("write a.den");
    let missing = crate::common::denim_cmd()
        .args(["check", no_toml.to_str().unwrap()])
        .output()
        .expect("denim check dir without package.toml");
    assert!(!missing.status.success());
    assert!(
        String::from_utf8_lossy(&missing.stderr).contains("no `package.toml`"),
        "{}",
        String::from_utf8_lossy(&missing.stderr)
    );
}

#[test]
fn pkg_file_ownership_nearest_manifest_and_standalone_files() {
    let dir = temp_dir("pkg-ownership");
    let outer = dir.join("outer");
    let inner = outer.join("subpkg");
    fs::create_dir_all(outer.join("src/deep")).expect("mkdir outer/src/deep");
    fs::create_dir_all(outer.join("testdata")).expect("mkdir outer/testdata");
    fs::create_dir_all(inner.join("src")).expect("mkdir inner/src");

    fs::write(
        outer.join("package.toml"),
        "[package]\nname = \"outer\"\nversion = \"0.1.0\"\n",
    )
    .expect("outer toml");
    fs::write(
        outer.join("src/helper.den"),
        "fn outer_val() -> int { return 1 }\n",
    )
    .expect("h");
    fs::write(
        outer.join("src/deep/entry.den"),
        "fn main() { print(\"{outer_val()}\") }\n",
    )
    .expect("entry");
    fs::write(
        outer.join("testdata/case.den"),
        "fn main() { print(\"standalone\") }\n",
    )
    .expect("case");
    fs::write(
        inner.join("package.toml"),
        "[package]\nname = \"inner\"\nversion = \"0.1.0\"\n",
    )
    .expect("inner toml");
    fs::write(
        inner.join("src/main.den"),
        "fn main() { print(\"inner\") }\n",
    )
    .expect("inner main");

    // 1. File under outer/src/deep/ belongs to `outer`.
    let out1 = crate::common::denim_cmd()
        .args(["check", outer.join("src/deep/entry.den").to_str().unwrap()])
        .output()
        .expect("check deep file");
    assert!(
        out1.status.success(),
        "{}",
        String::from_utf8_lossy(&out1.stderr)
    );
    assert!(String::from_utf8_lossy(&out1.stdout).contains("checked outer:"));

    // 2. File under outer/testdata/ compiles alone, not as `outer`.
    let out2 = crate::common::denim_cmd()
        .args(["check", outer.join("testdata/case.den").to_str().unwrap()])
        .output()
        .expect("check testdata file");
    assert!(
        out2.status.success(),
        "{}",
        String::from_utf8_lossy(&out2.stderr)
    );
    assert!(String::from_utf8_lossy(&out2.stdout).contains("checked case.den:"));

    // 3. File under outer/subpkg/src/ belongs to `inner`, not `outer`.
    let out3 = crate::common::denim_cmd()
        .args(["check", inner.join("src/main.den").to_str().unwrap()])
        .output()
        .expect("check inner file");
    assert!(
        out3.status.success(),
        "{}",
        String::from_utf8_lossy(&out3.stderr)
    );
    assert!(String::from_utf8_lossy(&out3.stdout).contains("checked inner:"));
}

#[test]
fn build_output_out_dir_gitignore_and_explicit_o() {
    if !clang_available() {
        return;
    }
    let dir = temp_dir("build-out-dir");
    let pkg = dir.join("myapp");
    fs::create_dir_all(pkg.join("src")).expect("mkdir src");
    fs::write(
        pkg.join("package.toml"),
        "[package]\nname = \"myapp\"\nversion = \"0.1.0\"\n",
    )
    .expect("toml");
    fs::write(
        pkg.join("src/main.den"),
        "fn main() { print(\"from-out\") }\ntest \"t\" { assert(1 == 1) }\n",
    )
    .expect("main");

    // `denim run` never creates `out/`; `denim test` defaults to debug (`out/debug/build/`).
    let run = crate::common::denim_cmd()
        .args(["run", pkg.to_str().unwrap()])
        .env("DENIM_CACHE_DIR", dir.join("cache"))
        .output()
        .expect("denim run");
    assert!(run.status.success());
    assert!(!pkg.join("out").exists(), "run must not create out/");
    let tst = crate::common::denim_cmd()
        .args(["test", pkg.to_str().unwrap()])
        .output()
        .expect("denim test");
    assert!(tst.status.success());
    assert!(pkg.join("out/debug/build/myapp-tests.c").is_file());

    // `denim build` defaults to release (`out/release/myapp`) and `out/.gitignore` containing `*`.
    let b1 = crate::common::denim_cmd()
        .args(["build", pkg.to_str().unwrap()])
        .output()
        .expect("denim build pkg");
    assert!(
        b1.status.success(),
        "{}",
        String::from_utf8_lossy(&b1.stderr)
    );
    let bin = pkg.join("out/release/myapp");
    assert!(bin.is_file(), "expected {}", bin.display());
    assert!(pkg.join("out/release/build/myapp.c").is_file());
    assert_eq!(
        fs::read_to_string(pkg.join("out/.gitignore")).expect("gitignore"),
        "*\n"
    );
    let exec = Command::new(&bin).output().expect("exec out/release/myapp");
    assert!(exec.status.success());
    assert_eq!(String::from_utf8_lossy(&exec.stdout).trim(), "from-out");

    // `denim build --debug` writes `out/debug/myapp` and `out/debug/build/myapp.c`.
    let b_dbg = crate::common::denim_cmd()
        .args(["build", "--debug", pkg.to_str().unwrap()])
        .output()
        .expect("denim build --debug pkg");
    assert!(
        b_dbg.status.success(),
        "{}",
        String::from_utf8_lossy(&b_dbg.stderr)
    );
    assert!(pkg.join("out/debug/myapp").is_file());
    assert!(pkg.join("out/debug/build/myapp.c").is_file());

    // Deleting `out/.gitignore` and rebuilding restores it.
    fs::remove_file(pkg.join("out/.gitignore")).expect("rm gitignore");
    let b2 = crate::common::denim_cmd()
        .args(["build", pkg.to_str().unwrap()])
        .output()
        .expect("denim build restore gitignore");
    assert!(b2.status.success());
    assert_eq!(
        fs::read_to_string(pkg.join("out/.gitignore")).expect("restored gitignore"),
        "*\n"
    );

    // Single file without `package.toml` writes `<parent>/out/release/<stem>` and `out/.gitignore`;
    // `-o` writes directly, uses user cache for `.c`/`.o`, and creates no `out/`.
    let single_dir = dir.join("single");
    fs::create_dir_all(&single_dir).expect("mkdir single");
    let solo = single_dir.join("solo.den");
    fs::write(&solo, "fn main() { print(\"solo\") }\n").expect("write solo.den");

    let custom_bin = dir.join("custom_solo");
    let b_o = crate::common::denim_cmd()
        .env("DENIM_CACHE_DIR", dir.join("cache"))
        .args([
            "build",
            solo.to_str().unwrap(),
            "-o",
            custom_bin.to_str().unwrap(),
        ])
        .output()
        .expect("denim build -o");
    assert!(
        b_o.status.success(),
        "{}",
        String::from_utf8_lossy(&b_o.stderr)
    );
    assert!(custom_bin.is_file());
    assert!(!single_dir.join("out").exists(), "-o must not create out/");

    let b_s = crate::common::denim_cmd()
        .args(["build", solo.to_str().unwrap()])
        .output()
        .expect("denim build single");
    assert!(
        b_s.status.success(),
        "{}",
        String::from_utf8_lossy(&b_s.stderr)
    );
    assert!(single_dir.join("out/release/solo").is_file());
    assert_eq!(
        fs::read_to_string(single_dir.join("out/.gitignore")).expect("single gitignore"),
        "*\n"
    );
}

fn write_simple_pkg(dir: &std::path::Path, name: &str, version: &str, src_rel: &str, code: &str) {
    let src_path = dir.join(src_rel);
    if let Some(parent) = src_path.parent() {
        fs::create_dir_all(parent).expect("mkdir pkg src");
    }
    fs::write(
        dir.join("package.toml"),
        format!("[package]\nname = \"{name}\"\nversion = \"{version}\"\n"),
    )
    .expect("write package.toml");
    fs::write(src_path, code).expect("write pkg source");
}

fn run_denim_ok(args: &[&str], cache_dir: Option<&std::path::Path>) {
    let mut cmd = crate::common::denim_cmd();
    cmd.args(args);
    if let Some(cache) = cache_dir {
        cmd.env("DENIM_CACHE_DIR", cache);
    }
    let out = cmd.output().expect("run denim");
    assert!(
        out.status.success(),
        "denim {:?} failed:\n{}",
        args,
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn lockfile_locked_by_default_relative_paths_and_denim_update() {
    if !clang_available() {
        return;
    }
    let dir = temp_dir("lock-strict");
    let dep_dir = dir.join("libs/helper");
    let extra_dir = dir.join("libs/extra");
    let app_dir = dir.join("app");
    let app_str = app_dir.to_str().unwrap();
    let cache = dir.join("cache");
    write_simple_pkg(
        &dep_dir,
        "helper",
        "0.1.0",
        "src/lib.den",
        "pub fn n() -> int { return 1 }\n",
    );
    write_simple_pkg(
        &extra_dir,
        "extra",
        "0.2.0",
        "src/lib.den",
        "pub fn m() -> int { return 2 }\n",
    );
    fs::create_dir_all(app_dir.join("src")).expect("app");

    // Deliberately write an absolute path in package.toml: lockfile must store relative `/` path.
    let abs_dep = dep_dir.canonicalize().expect("canon dep");
    fs::write(
        app_dir.join("package.toml"),
        format!(
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\n[deps]\nhelper = {{ path = \"{}\" }}\n",
            abs_dep.to_string_lossy().replace('\\', "/")
        ),
    )
    .expect("app toml");
    fs::write(
        app_dir.join("src/main.den"),
        "use helper\nfn main() { print(\"{helper.n()}\") }\ntest \"ok\" { assert(helper.n() == 1) }\n",
    )
    .expect("app src");

    // First `denim test` creates `package.lock` with a relative `/`-separated path.
    run_denim_ok(&["test", app_str], None);
    let lock_path = app_dir.join("package.lock");
    let lock1 = denim_pkg::parse_lockfile(&fs::read_to_string(&lock_path).expect("read lock"))
        .expect("parse lock");
    let h = lock1
        .packages
        .iter()
        .find(|p| p.name == "helper")
        .expect("helper");
    assert_eq!(h.path.as_deref(), Some("../libs/helper"));

    // Warm up `denim run` cache while lockfile matches.
    run_denim_ok(&["run", app_str], Some(&cache));

    // Add a dependency in `package.toml`: check/build/run/test must all fail with `denim update`.
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n[deps]\nhelper = { path = \"../libs/helper\" }\nextra = { path = \"../libs/extra\" }\n",
    )
    .expect("update app toml");
    for cmd in ["check", "build", "run", "test"] {
        let out = crate::common::denim_cmd()
            .args([cmd, app_str])
            .env("DENIM_CACHE_DIR", &cache)
            .output()
            .expect("stale lockfile command");
        assert!(
            !out.status.success(),
            "`denim {cmd}` must reject stale lockfile"
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains("fix │ denim update"), "{stderr}");
    }

    // `denim update` reconciles `package.lock`, and builds succeed again.
    run_denim_ok(&["update", app_str], None);
    let lock2 = denim_pkg::parse_lockfile(&fs::read_to_string(&lock_path).expect("read lock 2"))
        .expect("parse lock 2");
    assert!(
        lock2
            .packages
            .iter()
            .any(|p| p.name == "extra" && p.path.as_deref() == Some("../libs/extra"))
    );
    run_denim_ok(&["check", app_str], None);
}

#[test]
fn denim_new_scaffolds_package_and_validates_names() {
    if !clang_available() {
        return;
    }
    let dir = temp_dir("denim-new");

    // 1. Valid `denim new` writes only `package.toml` and `src/main.den`, and runs cleanly.
    let app = dir.join("my_app");
    let created = crate::common::denim_cmd()
        .args(["new", app.to_str().unwrap()])
        .output()
        .expect("denim new my_app");
    assert!(
        created.status.success(),
        "{}",
        String::from_utf8_lossy(&created.stderr)
    );

    let mut top_entries: Vec<String> = fs::read_dir(&app)
        .expect("read_dir my_app")
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    top_entries.sort();
    assert_eq!(top_entries, vec!["package.toml", "src"]);
    let mut src_entries: Vec<String> = fs::read_dir(app.join("src"))
        .expect("read_dir src")
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    src_entries.sort();
    assert_eq!(src_entries, vec!["main.den"]);

    let run = crate::common::denim_cmd()
        .args(["run", app.to_str().unwrap()])
        .env("DENIM_CACHE_DIR", dir.join("cache"))
        .output()
        .expect("denim run my_app");
    assert!(
        run.status.success(),
        "{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "hello, world");

    // 2. Existing non-empty directory is refused; existing empty directory is allowed.
    let non_empty = crate::common::denim_cmd()
        .args(["new", app.to_str().unwrap()])
        .output()
        .expect("denim new non-empty");
    assert!(!non_empty.status.success());
    assert!(String::from_utf8_lossy(&non_empty.stderr).contains("not empty"));

    let empty_dir = dir.join("empty_pkg");
    fs::create_dir_all(&empty_dir).expect("mkdir empty_pkg");
    let empty_ok = crate::common::denim_cmd()
        .args(["new", empty_dir.to_str().unwrap()])
        .output()
        .expect("denim new empty_pkg");
    assert!(
        empty_ok.status.success(),
        "{}",
        String::from_utf8_lossy(&empty_ok.stderr)
    );

    // 3. Invalid package names are refused with a `fix │` line and create no directory.
    for (bad, want_fix) in [
        ("my-pkg", "my_pkg"),
        ("std", "my_std"),
        ("fn", "fn_pkg"),
        ("int", "int_pkg"),
    ] {
        let bad_dir = dir.join(bad);
        let out = crate::common::denim_cmd()
            .args(["new", bad_dir.to_str().unwrap()])
            .output()
            .expect("denim new bad");
        assert!(!out.status.success(), "`{bad}` must be refused");
        assert!(!bad_dir.exists(), "`{bad}` must not create directory");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("fix │ denim new ") && stderr.contains(want_fix),
            "expected fix `{want_fix}` for `{bad}`, got:\n{stderr}"
        );
        if bad == "std" {
            assert!(
                stderr.contains("denim new: `std` is reserved\n")
                    && !stderr.contains("(`std` is reserved)"),
                "expected `std` reserved once, got:\n{stderr}"
            );
        }
    }
}

fn run_denim_in_dir(
    cwd: &std::path::Path,
    args: &[&str],
    cache: Option<&std::path::Path>,
) -> String {
    let mut cmd = crate::common::denim_cmd();
    cmd.current_dir(cwd).args(args);
    if let Some(c) = cache {
        cmd.env("DENIM_CACHE_DIR", c);
    }
    let out = cmd.output().expect("run denim");
    assert!(
        out.status.success(),
        "denim {:?} in {} failed:\n{}",
        args,
        cwd.display(),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

#[test]
fn pathless_commands_use_nearest_package_from_root_and_subfolder() {
    if !clang_available() {
        return;
    }
    let dir = temp_dir("pathless-pkg");
    let pkg = dir.join("my_app");
    let sub = pkg.join("src/sub");
    fs::create_dir_all(&sub).expect("mkdir src/sub");
    fs::write(
        pkg.join("package.toml"),
        "[package]\nname = \"my_app\"\nversion = \"0.1.0\"\n",
    )
    .expect("write package.toml");
    fs::write(
        sub.join("helper.den"),
        "fn pick(\n    a: []int,\n    i: int,\n) -> int {\n    return a[i]\n}\n",
    )
    .expect("write helper.den");
    fs::write(
        pkg.join("src/main.den"),
        "use std.os\nuse std.fs\nfn main() {\n    a := [1, 2, 3]\n    print(\"{pick(a, 1)}:{os.args().len}\")\n}\ntest \"pick ok\" {\n    a := [10, 20]\n    assert(pick(a, 1) == 20)\n}\n",
    )
    .expect("write main.den");

    let cache = dir.join("cache");
    run_denim_in_dir(&sub, &["fmt"], None);
    assert_eq!(
        fs::read_to_string(sub.join("helper.den")).expect("read helper"),
        "fn pick(\n    a: []int\n    i: int\n) -> int {\n    return a[i]\n}\n"
    );

    run_denim_in_dir(&sub, &["fix"], None);
    assert!(
        !fs::read_to_string(pkg.join("src/main.den"))
            .expect("read main")
            .contains("use std.fs"),
        "denim fix should remove unused import across package"
    );

    // Run check, report, build, run, test, update with no path from BOTH root and `src/sub/`.
    for cwd in [&pkg, &sub] {
        assert!(run_denim_in_dir(cwd, &["check"], None).contains("checked my_app:"));
        assert!(run_denim_in_dir(cwd, &["report", "--short"], None).contains("my_app:"));
        run_denim_in_dir(cwd, &["build"], None);
        assert!(pkg.join("out/release/my_app").is_file());
        assert_eq!(
            run_denim_in_dir(cwd, &["run", "--", "hi"], Some(&cache)).trim(),
            "2:2"
        );
        run_denim_in_dir(cwd, &["test"], None);
        run_denim_in_dir(cwd, &["update"], None);
    }

    // Outside any package, pathless `denim check` reports missing `package.toml`.
    let orphan = dir.join("orphan");
    fs::create_dir_all(&orphan).expect("mkdir orphan");
    let bad = crate::common::denim_cmd()
        .current_dir(&orphan)
        .arg("check")
        .output()
        .expect("denim check orphan");
    assert!(!bad.status.success());
    let bad_err = String::from_utf8_lossy(&bad.stderr);
    assert!(
        bad_err.contains("no `package.toml`")
            && bad_err.contains("fix │ denim new <name>")
            && bad_err.contains("or │ denim check <file.den>"),
        "unexpected missing-package diagnostic:\n{bad_err}"
    );
}

#[test]
fn duplicate_private_fn_across_files_names_both_places() {
    let dir = temp_dir("dup-private-two-files");
    let pkg = dir.join("app");
    fs::create_dir_all(pkg.join("src/sub")).expect("mkdir src/sub");
    fs::write(
        pkg.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n",
    )
    .expect("write package.toml");
    fs::write(pkg.join("src/a.den"), "fn dup() {}\nfn main() { dup() }\n").expect("write a.den");
    fs::write(pkg.join("src/sub/b.den"), "fn dup() {}\n").expect("write b.den");

    let out = crate::common::denim_cmd()
        .current_dir(&pkg)
        .args(["check"])
        .output()
        .expect("denim check dup");
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains(
            "\
src/sub/b.den:1:4: `dup` is already defined as a function
    1 │ fn dup() {}
      │    ───
src/a.den:1:4  first defined here
    1 │ fn dup() {}
      │    ───"
        ),
        "expected both definitions in layout, got:\n{stderr}"
    );
}

#[test]
fn combined_allow_fix_and_os_exit_counts_as_proc() {
    let dir = temp_dir("combined_allow_r7");
    let app_dir = dir.join("app");
    let caplib_dir = dir.join("caplib");
    let exitlib_dir = dir.join("exitlib");
    fs::create_dir_all(app_dir.join("src")).unwrap();
    fs::create_dir_all(caplib_dir.join("src")).unwrap();
    fs::create_dir_all(exitlib_dir.join("src")).unwrap();

    fs::write(
        caplib_dir.join("package.toml"),
        "[package]\nname = \"caplib\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        caplib_dir.join("src/main.den"),
        "\
use std.fs
use std.os
use std.proc

pub fn touch() {
    _ := fs.read(\"a.txt\")
    _ := os.vars()
    _ := proc.run(proc.Cmd{ bin: \"/bin/true\", args: [..]string{}, dir: None, input: \"\" })
}
",
    )
    .unwrap();

    fs::write(
        exitlib_dir.join("package.toml"),
        "[package]\nname = \"exitlib\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        exitlib_dir.join("src/main.den"),
        "use std.os\npub fn stop() -> never {\n    os.exit(1)\n}\n",
    )
    .unwrap();

    fs::write(
        app_dir.join("package.toml"),
        "\
[package]
name = \"app\"
version = \"0.1.0\"

[deps]
caplib = { path = \"../caplib\", allow = [\"fs\"] }
exitlib = { path = \"../exitlib\" }
",
    )
    .unwrap();
    fs::write(
        app_dir.join("src/main.den"),
        "use caplib\nuse exitlib\nfn main() {\n    caplib.touch()\n    exitlib.stop()\n}\n",
    )
    .unwrap();

    let out = crate::common::denim_cmd()
        .args(["check", app_dir.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("caplib = { path = \"../caplib\", allow = [\"fs\", \"proc\", \"vars\"] }"),
        "expected combined allow fix for caplib:\n{stderr}"
    );
    assert!(
        !stderr.contains("caplib = { path = \"../caplib\", allow = [\"fs\", \"proc\"] }")
            && !stderr.contains("caplib = { path = \"../caplib\", allow = [\"fs\", \"vars\"] }"),
        "should not split allow fixes for caplib:\n{stderr}"
    );
    assert!(
        stderr.contains("package `exitlib` uses `proc`")
            && stderr.contains("exitlib = { path = \"../exitlib\", allow = [\"proc\"] }"),
        "expected os.exit to count as proc:\n{stderr}"
    );
}

#[test]
fn unknown_capability_hint_lists_user() {
    let dir = temp_dir("user_cap_hint");
    let app_dir = dir.join("app");
    let lib_dir = dir.join("lib");
    fs::create_dir_all(app_dir.join("src")).unwrap();
    fs::create_dir_all(lib_dir.join("src")).unwrap();
    fs::write(
        lib_dir.join("package.toml"),
        "[package]\nname = \"lib\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(lib_dir.join("src/main.den"), "pub fn ping() {}\n").unwrap();
    fs::write(app_dir.join("src/main.den"), "fn main() {}\n").unwrap();

    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n[deps]\nlib = { path = \"../lib\", allow = [\"bogus\"] }\n",
    )
    .unwrap();
    let bad_cap = crate::common::denim_cmd()
        .args(["check", app_dir.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(!bad_cap.status.success());
    let bad_err = String::from_utf8_lossy(&bad_cap.stderr);
    assert!(
        bad_err.contains("\"user\""),
        "expected unknown capability hint to list `user`:\n{bad_err}"
    );

    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n[deps]\nlib = { path = \"../lib\", allow = [\"user\"] }\n",
    )
    .unwrap();
    let user_cap = crate::common::denim_cmd()
        .args(["check", app_dir.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(!user_cap.status.success());
    let user_err = String::from_utf8_lossy(&user_cap.stderr);
    assert!(
        user_err.contains("not built yet"),
        "expected `user` capability error to note not built yet:\n{user_err}"
    );
}

#[test]
fn dependency_concept_claimed_in_user_package_and_fmt_format_in_dep() {
    if !clang_available() {
        return;
    }
    let dir = temp_dir("pkg-concept-claims");
    let dep = dir.join("wire_dep");
    let app = dir.join("wire_app");
    fs::create_dir_all(dep.join("src")).expect("mkdir dep");
    fs::create_dir_all(app.join("src")).expect("mkdir app");
    fs::write(
        dep.join("package.toml"),
        "[package]\nname = \"wire_dep\"\nversion = \"0.1.0\"\n",
    )
    .expect("dep manifest");
    fs::write(
        dep.join("src/lib.den"),
        "use std.fmt\n\npub concept Serialize {\n    fn size(self) -> int\n}\n\npub fn total[T: Serialize](x: T) -> int {\n    return x.size() * 2\n}\n\npub fn shown[T: fmt.Format](x: T) {\n    print(\"[{x}]\")\n}\n",
    )
    .expect("dep source");
    fs::write(
        app.join("package.toml"),
        format!(
            "[package]\nname = \"wire_app\"\nversion = \"0.1.0\"\n\n[deps]\nwire_dep = {{ path = \"{}\" }}\n",
            dep.display()
        ),
    )
    .expect("app manifest");
    let main = "use std.fmt\nuse wire_dep\n\nstruct Config: wire_dep.Serialize, fmt.Format {\n    port: int\n\n    fn size(self) -> int {\n        return self.port\n    }\n\n    fn format(self, mut w: fmt.Writer) {\n        w.write(\"config\")\n    }\n}\n\nfn main() {\n    c := Config{port: 8}\n    print(\"{wire_dep.total(c)} {c}\")\n    wire_dep.shown(c)\n    wire_dep.shown(7)\n}\n";
    fs::write(app.join("src/main.den"), main).expect("app source");
    let (c_text, run, san) = crate::common::build_emit_and_run_san(&app, &dir, "claims_bin");
    assert!(!c_text.is_empty());
    for out in [&run, &san] {
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(
            String::from_utf8_lossy(&out.stdout),
            "16 config\n[config]\n[7]\n"
        );
    }

    // The same claim without the method is one error at the claim, naming the dependency's concept.
    let broken = main.replace("fn size", "fn sizeof");
    assert_check_rejects(
        &app,
        &broken,
        "`Config` does not satisfy `Serialize`: missing method `size`",
    );

    // `fmt.Format` claimed with the wrong shape fails the same way.
    let wrong_shape = main.replace("fn format(self, mut w", "fn format(self, w");
    assert_check_rejects(&app, &wrong_shape, "does not satisfy `Format`");
}

/// A dependency reads random bytes from the system only when `allow` says so, while the seed
/// its own `Map` takes needs nothing.
#[test]
fn random_bytes_in_a_dependency_need_random() {
    let dir = temp_dir("dep_random");
    let app = dir.join("app");
    let dep = dir.join("dep");
    let manifest = |allow: &str| {
        format!(
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\n\n[deps]\ndep = {{ path = \"../dep\"{allow} }}\n"
        )
    };
    let files = [
        (app.join("package.toml"), manifest("")),
        (
            app.join("src/main.den"),
            "use dep\n\nfn main() {\n    n := dep.token_len()\n    print(n)\n}\n".to_string(),
        ),
        (
            dep.join("package.toml"),
            "[package]\nname = \"dep\"\nversion = \"0.1.0\"\n".to_string(),
        ),
        (
            dep.join("src/dep.den"),
            "use std.rand\n\npub fn token_len() -> int {\n    mut seen := Set[int].new()\n    seen.add(1)\n    mut b := [32]u8{}\n    rand.fill(mut b)\n    return b.len + seen.len()\n}\n"
                .to_string(),
        ),
    ];
    for (path, text) in &files {
        fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
        fs::write(path, text).expect("write package file");
    }
    let run = || {
        crate::common::denim_cmd()
            .args(["run", app.to_str().unwrap()])
            .output()
            .expect("denim run")
    };

    let denied = run();
    let err = String::from_utf8_lossy(&denied.stderr);
    assert!(!denied.status.success(), "{err}");
    assert!(
        err.contains("package `dep` uses `random` (reads random bytes from the system)")
            && err.contains("allow = [\"random\"]"),
        "{err}"
    );

    fs::write(app.join("package.toml"), manifest(", allow = [\"random\"]")).expect("write allow");
    let allowed = run();
    assert!(allowed.status.success(), "{allowed:?}");
    assert_eq!(String::from_utf8_lossy(&allowed.stdout).trim(), "33");
    let lock = fs::read_to_string(app.join("package.lock")).expect("read lock");
    assert!(lock.contains("caps = [\"random\"]"), "{lock}");
}

const PROOF_MAIN: &str = r#"
use bare_bones_proof

fn queue(tag: string) {
    mut d := bare_bones_proof.Deque[string].new()
    for i in 0..4 {
        d.push_back("{tag}{i}")
    }
    _ := d.pop_front()
    _ := d.pop_front()
    // The ring wraps here, then grows while it is wrapped.
    for i in 4..9 {
        d.push_back("{tag}{i}")
    }
    d.push_front("{tag}front")
    show_copy(d)
    last := d.pop_back() or "none"
    print("{d.len()} {last}")
    mut line := ""
    for _ in 0..7 {
        s := d.pop_front() or "none"
        line = "{line} {s}"
    }
    print("{line} left={d.len()} empty={d.pop_front() == None}")
}

fn show_copy(d: bare_bones_proof.Deque[string]) {
    mut copy := d.clone()
    first := copy.pop_front() or "none"
    print("{copy.len()} {first} {copy.get(6) or "none"} {copy.get(7) or "none"} {d.len()}")
}

fn nested() {
    mut rows := bare_bones_proof.Deque[bare_bones_proof.Deque[string]].new()
    for i in 0..6 {
        mut row := bare_bones_proof.Deque[string].new()
        row.push_back("row {i}")
        rows.push_back(own row)
    }
    row := rows.get(5) or { return }
    print("{rows.len()} {row.get(0) or "none"}")
}

fn fill() -> int {
    mut xs := [..]int{}
    mut n := 0
    for n < 10000 {
        switch xs.try_push(n) {
            case Ok(): n += 1
            case Err(.OutOfMemory): break
        }
    }
    return n
}

fn main() {
    queue("heap")
    nested()
    mut b := bare_bones_proof.Bump.new()
    with Alloc = b.alloc() {
        queue("bump")
    }
    b.reset()
    with Alloc = b.alloc() {
        nested()
    }
    b.reset()
    first := filled(b)
    again := filled(b)
    b.reset()
    print("full={first > 0 && first < 1000} stays={again < first} reset={filled(b) == first}")

    hello := [..]u8{104, 101, 108, 108, 111}
    print("crc={bare_bones_proof.crc32(hello) or 0}")
    mut data := [..]u8{}
    for i in 0..5000 {
        data.push(u8(i % 7))
    }
    packed := bare_bones_proof.compress(data) or { return }
    plain := bare_bones_proof.decompress(packed, 5000) or { return }
    print("smaller={packed.len < 100} same={plain == data}")
    print("short={bare_bones_proof.decompress(packed, 4999) == None} damaged={bare_bones_proof.decompress(hello, 100) == None}")
    none := [..]u8{}
    packed_none := bare_bones_proof.compress(none) or { return }
    plain_none := bare_bones_proof.decompress(packed_none, 0) or { return }
    print("empty={plain_none.len}")
}

fn filled(b: bare_bones_proof.Bump) -> int {
    with Alloc = b.alloc() {
        return fill()
    }
}
"#;

const PROOF_OUTPUT: &str = "\
7 heapfront heap8 none 8
7 heap8
 heapfront heap2 heap3 heap4 heap5 heap6 heap7 left=0 empty=true
6 row 5
7 bumpfront bump8 none 8
7 bump8
 bumpfront bump2 bump3 bump4 bump5 bump6 bump7 left=0 empty=true
6 row 5
full=true stays=true reset=true
crc=907060870
smaller=true same=true
short=true damaged=true
empty=0
";

/// `tests/packages/bare_bones_proof` holds a container, an allocator and a binding to zlib,
/// written with what any package may use (principles.md, Constitution 15).
#[test]
fn bare_bones_proof_package_needs_nothing_from_the_compiler() {
    if !clang_available() {
        return;
    }
    let package = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/packages/bare_bones_proof");
    let read = |path: &str| fs::read_to_string(package.join(path)).expect("read package file");
    let tree = [
        "package.toml",
        "facts/zlib.facts",
        "src/deque.den",
        "src/bump.den",
        "src/zip.den",
    ]
    .map(|path| (format!("bare_bones_proof/{path}"), read(path)));
    let mut files: Vec<(&str, &str)> = tree
        .iter()
        .map(|(path, content)| (path.as_str(), content.as_str()))
        .collect();
    files.push((
        "app/package.toml",
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n\n\
         [deps]\nbare_bones_proof = { path = \"../bare_bones_proof\" }\n",
    ));
    files.push(("app/src/main.den", PROOF_MAIN));
    let dir = write_tree("bare_bones_proof", &files);

    assert_ok(&dir.path().join("bare_bones_proof"), &["check"]);
    assert_ok(&dir.path().join("bare_bones_proof"), &["fmt", "--check"]);
    let app = dir.path().join("app");
    for mode in ["--debug", "--release"] {
        assert_eq!(assert_ok(&app, &["run", mode]), PROOF_OUTPUT, "{mode}");
    }
    assert_eq!(run_sanitized(&app, &[], &["z"]), PROOF_OUTPUT);
}

#[test]
fn borrow_errors_give_the_line_in_their_own_file() {
    let dir = write_tree(
        "borrow-lines-two-files",
        &[
            (
                "package.toml",
                "[package]\nname = \"lines\"\nversion = \"0.1.0\"\n",
            ),
            (
                "src/aaa.den",
                "pub fn one() -> int {\n    return 1\n}\n\npub fn two() -> int { return 2 }\n",
            ),
            (
                "src/main.den",
                "// The file before this one has five lines.\n\n\
                 fn main() {\n    mut xs := [..]int{1}\n    s := xs[..]\n    xs.push(2)\n    \
                 print(s.len)\n    t := \"a\".clone()\n    u := own t\n    print(\"{t} {u}\")\n}\n",
            ),
        ],
    );
    let check = |dir: &std::path::Path| {
        let out = crate::common::denim_cmd()
            .arg("check")
            .current_dir(dir)
            .output()
            .expect("denim check");
        String::from_utf8_lossy(&out.stderr).into_owned()
    };
    let text = check(dir.path());
    for part in [
        "src/main.den:6:5",
        "borrowed by `s` on line 5",
        "`s` is still used on line 7",
        "moved on line 9",
        "do not use `t` after line 9",
    ] {
        assert!(text.contains(part), "missing `{part}` in:\n{text}");
    }

    let main = dir.path().join("src/main.den");
    fs::write(
        &main,
        "// Comment.\n\nfn main() {\n    a := 1\n    a := 2\n    print(a)\n}\n",
    )
    .expect("write main.den");
    let text = check(dir.path());
    assert!(text.contains("`a` is already declared on line 4"), "{text}");
}

/// The suggested `assert` must compile and be enough, whatever the type converted from.
#[test]
fn suggested_assert_for_a_conversion_compiles() {
    for (param, value, to, wanted) in [
        (
            "data: []u8",
            "data.len",
            "c_uint",
            "i64(data.len) <= 4294967295",
        ),
        ("data: []u8", "data.len", "u8", "data.len <= 255"),
        ("n: int", "n", "u32", "n >= 0 && i64(n) <= 4294967295"),
        ("n: int", "n", "u64", "n >= 0"),
        ("n: u64", "n", "u32", "n <= 4294967295"),
        ("n: i64", "n", "i32", "n >= -2147483648 && n <= 2147483647"),
        ("n: c_ulong", "n", "u8", "u64(n) <= 255"),
        ("n: c_long", "n", "u8", "i64(n) >= 0 && i64(n) <= 255"),
    ] {
        let write = |body: &str| {
            write_tree(
                "suggested-assert",
                &[
                    (
                        "package.toml",
                        "[package]\nname = \"conv\"\nversion = \"0.1.0\"\n",
                    ),
                    (
                        "src/lib.den",
                        &format!(
                            "pub fn f({param}) -> {to} {{\n{body}    return {to}({value})\n}}\n"
                        ),
                    ),
                ],
            )
        };
        let check = |dir: &std::path::Path| {
            crate::common::denim_cmd()
                .arg("check")
                .current_dir(dir)
                .output()
                .expect("denim check")
        };
        let without = check(write("").path());
        let text = String::from_utf8_lossy(&without.stderr);
        let suggested = format!("assert({wanted})");
        assert!(
            text.contains(&suggested),
            "missing `{suggested}` in:\n{text}"
        );

        let with = check(write(&format!("    {suggested}\n")).path());
        let text = String::from_utf8_lossy(&with.stdout);
        assert!(
            with.status.success() && text.contains(" 0 run at runtime"),
            "`{suggested}` is not enough:\n{text}{}",
            String::from_utf8_lossy(&with.stderr)
        );
    }
}
