//! Packages: flat-folder layout, manifests, `use` of dependencies, visibility, and dependency authority (`allow`).

use crate::common;
use crate::common::{clang_available, temp_dir};
use std::fs;
use std::process::Command;

fn assert_check_rejects(app_dir: &std::path::Path, main_src: &str, expected: &str) {
    fs::write(app_dir.join("main.pk"), main_src).expect("write main.pk");
    let out = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["check", app_dir.to_str().unwrap()])
        .output()
        .expect("proto check");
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
            "-DPROTO_CHECK_LEAKS",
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

// spec: TYP-25
#[test]
fn m4c_flat_folder_shares_private_items_across_files() {
    if !clang_available() {
        return;
    }
    let dir = temp_dir("flat-folder");
    let pkg_dir = dir.join("myapp");
    fs::create_dir_all(&pkg_dir).expect("create pkg dir");

    // Non-pub struct, const, global, fn, and impl split across two `.pk` files.
    fs::write(
        pkg_dir.join("types.pk"),
        "\
const BASE: int = 10

struct Pair {
    a: int
    b: int
}

impl Pair {
    fn sum(self) -> int {
        return self.a + self.b
    }
}

fn make_pair(x: int) -> Pair {
    return Pair{a: x, b: BASE}
}
",
    )
    .expect("write types.pk");

    fs::write(
        pkg_dir.join("main.pk"),
        "\
fn main() {
    p := make_pair(32)
    print(\"{p.sum()}\")
}
",
    )
    .expect("write main.pk");

    let run = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["run", pkg_dir.to_str().unwrap()])
        .env("PROTO_CACHE_DIR", dir.join("cache"))
        .output()
        .expect("proto run folder");
    let _ = fs::remove_dir_all(&dir);

    assert!(
        run.status.success(),
        "proto run failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "42");
}

// spec: TYP-25
#[test]
fn m4c_flat_folder_ignores_subdirectories() {
    let dir = temp_dir("flat-only");
    let pkg_dir = dir.join("flatpkg");
    let sub_dir = pkg_dir.join("sub");
    fs::create_dir_all(&sub_dir).expect("create sub dir");

    fs::write(
        sub_dir.join("hidden.pk"),
        "fn hidden_fn() -> int { return 99 }\n",
    )
    .expect("write sub/hidden.pk");
    fs::write(
        pkg_dir.join("main.pk"),
        "fn main() {\n    print(\"{hidden_fn()}\")\n}\n",
    )
    .expect("write main.pk");

    let check = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["check", pkg_dir.to_str().unwrap()])
        .output()
        .expect("proto check");
    let _ = fs::remove_dir_all(&dir);

    assert!(!check.status.success(), "sub/*.pk must not be included");
    let stderr = String::from_utf8_lossy(&check.stderr);
    assert!(
        stderr.contains("unknown") || stderr.contains("hidden_fn"),
        "expected unknown function diagnostic, got:\n{stderr}"
    );
}

// spec: TYP-25, CNT-10
#[test]
fn m4c_multi_file_error_reports_exact_file_and_line() {
    let dir = temp_dir("multi-err");
    let pkg_dir = dir.join("errpkg");
    fs::create_dir_all(&pkg_dir).expect("create pkg dir");

    fs::write(
        pkg_dir.join("a.pk"),
        "\
// line 1
// line 2
// line 3
fn ok_fn() -> int {
    return 1
}
",
    )
    .expect("write a.pk");

    fs::write(
        pkg_dir.join("b.pk"),
        "\
fn main() {
    x: int = \"bad\"
    print(\"{x}\")
}
",
    )
    .expect("write b.pk");

    let check = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["check", pkg_dir.to_str().unwrap()])
        .output()
        .expect("proto check");
    let _ = fs::remove_dir_all(&dir);

    assert!(!check.status.success());
    let stderr = String::from_utf8_lossy(&check.stderr);
    assert!(
        stderr.contains("b.pk:2:"),
        "expected error localized to b.pk:2, got:\n{stderr}"
    );
}

// spec: TYP-25
#[test]
fn m4c_c_symbols_prefixed_per_package() {
    common::install_e2e_spec_tag_panic_hook();
    let src_a = "\
const MAX: int = 7
mut COUNTER := Atomic.new(0)
struct Box {
    v: int
}
impl Box {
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
    let sm = proto_syntax::SourceMap::from_files(vec![
        ("a.pk".to_string(), src_a.to_string()),
        ("b.pk".to_string(), src_b.to_string()),
    ]);
    let mut asts = Vec::new();
    for entry in sm.entries() {
        let p = proto_syntax::parse_with_offset(sm.slice_entry(entry), entry.start);
        assert!(p.errors.is_empty(), "{:?}", p.errors);
        asts.push(p.file);
    }
    let checked = proto_sema::check_package_files(Some("my-pkg"), sm.combined(), &asts);
    assert!(checked.errors.is_empty(), "{:?}", checked.errors);

    let mut mir = proto_mir::lower("my-pkg", sm.combined(), &checked.module);
    let check_errs = proto_check::check_module(sm.combined(), &mut mir);
    assert!(check_errs.is_empty(), "{check_errs:?}");
    let (_, cert) = proto_prove::prove_module_with_cert(&mut mir);
    let report = proto_certify::certify_module(&mut mir, &cert);
    assert_eq!(report.rejected_checks, 0, "{:?}", report.rejections);
    proto_lower::lower_module(
        &mut mir,
        proto_lower::LowerOptions {
            is_test_build: false,
        },
    );
    let c = proto_cgen::emit_c(&mir);

    assert!(
        c.contains("proto_ty_my_pkg_Box"),
        "missing prefixed struct:\n{c}"
    );
    assert!(
        c.contains("proto_fn_my_pkg_make"),
        "missing prefixed fn:\n{c}"
    );
    assert!(
        c.contains("proto_fn_my_pkg_3Box_3get"),
        "missing prefixed method:\n{c}"
    );
    assert!(
        c.contains("proto_c_my_pkg_MAX"),
        "missing prefixed const:\n{c}"
    );
    assert!(
        c.contains("proto_g_my_pkg_COUNTER"),
        "missing prefixed global:\n{c}"
    );
}

// spec: TYP-25
#[test]
fn m4c_single_file_without_manifest_still_works() {
    if !clang_available() {
        return;
    }
    let dir = temp_dir("single");
    let file = dir.join("solo.pk");
    fs::write(&file, "fn main() {\n    print(\"solo ok\")\n}\n").expect("write solo.pk");

    let run = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["run", file.to_str().unwrap()])
        .env("PROTO_CACHE_DIR", dir.join("cache"))
        .output()
        .expect("proto run single");
    let _ = fs::remove_dir_all(&dir);

    assert!(
        run.status.success(),
        "proto run failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "solo ok");
}

// spec: CNT-12, TYP-25
#[test]
fn m4c_manifest_parsed_for_folder_and_file_in_folder() {
    if !clang_available() {
        return;
    }
    let dir = temp_dir("manifest-ok");
    let app_dir = dir.join("app");
    let helper_dir = dir.join("helper");
    fs::create_dir_all(&app_dir).expect("create app");
    fs::create_dir_all(&helper_dir).expect("create helper");
    fs::write(
        helper_dir.join("lib.pk"),
        "pub fn ping() -> int { return 1 }\n",
    )
    .expect("write helper/lib.pk");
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
        app_dir.join("main.pk"),
        "fn main() {\n    print(\"ok\")\n}\n",
    )
    .expect("write main");

    let check_dir = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["check", app_dir.to_str().unwrap()])
        .output()
        .expect("proto check dir");
    assert!(
        check_dir.status.success(),
        "proto check dir failed:\n{}",
        String::from_utf8_lossy(&check_dir.stderr)
    );
    assert!(
        String::from_utf8_lossy(&check_dir.stdout).contains("checked demo_app:"),
        "expected package name from manifest, got:\n{}",
        String::from_utf8_lossy(&check_dir.stdout)
    );

    let check_file = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["check", app_dir.join("main.pk").to_str().unwrap()])
        .output()
        .expect("proto check main.pk");
    let _ = fs::remove_dir_all(&dir);
    assert!(
        check_file.status.success(),
        "proto check main.pk failed:\n{}",
        String::from_utf8_lossy(&check_file.stderr)
    );
    assert!(String::from_utf8_lossy(&check_file.stdout).contains("checked demo_app:"));
}

// spec: CNT-12
#[test]
fn m4c_manifest_rejects_unknown_keys_and_missing_dep_path() {
    let dir = temp_dir("manifest-bad");
    let app_dir = dir.join("app");
    fs::create_dir_all(&app_dir).expect("create app");
    fs::write(app_dir.join("main.pk"), "fn main() {}\n").expect("write main");

    // 1. Unknown key
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\nfoo = 123\n",
    )
    .expect("write bad key");
    let out1 = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["check", app_dir.to_str().unwrap()])
        .output()
        .expect("proto check");
    assert!(!out1.status.success());
    let err1 = String::from_utf8_lossy(&out1.stderr);
    assert!(err1.contains("unknown key `foo`"), "got:\n{err1}");

    // 2. Missing dep directory
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\n[deps]\nmissing = { path = \"../does_not_exist\" }\n",
    )
    .expect("write missing dep");
    let out2 = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["check", app_dir.to_str().unwrap()])
        .output()
        .expect("proto check");
    let _ = fs::remove_dir_all(&dir);
    assert!(!out2.status.success());
    let err2 = String::from_utf8_lossy(&out2.stderr);
    assert!(err2.contains("does not exist"), "got:\n{err2}");
}

// spec: CNT-10, CNT-12, CAP-03
#[test]
#[allow(clippy::too_many_lines)]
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
    fs::write(
        helper_dir.join("lib.pk"),
        "pub fn g() -> int { return 1 }\n",
    )
    .expect("write helper");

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
    assert!(
        e4.contains("fix │ mid = { path = \"../mid\", allow = [\"fs\"] }"),
        "got:\n{e4}"
    );
}

// spec: TYP-25
#[test]
fn m4c_use_dep_qualified_calls_types_consts_and_struct_literals() {
    if !clang_available() {
        return;
    }
    let dir = temp_dir("use-dep");
    let helper_dir = dir.join("helper");
    let app_dir = dir.join("app");
    fs::create_dir_all(&helper_dir).expect("create helper");
    fs::create_dir_all(&app_dir).expect("create app");

    fs::write(
        helper_dir.join("package.toml"),
        "[package]\nname = \"helper\"\nversion = \"0.1.0\"\n",
    )
    .expect("write helper manifest");
    fs::write(
        helper_dir.join("lib.pk"),
        "\
pub const OFFSET: int = 10

pub struct Point {
    pub x: int
    pub y: int
}

impl Point {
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
    .expect("write helper/lib.pk");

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
        app_dir.join("main.pk"),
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
    .expect("write app/main.pk");

    let run = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["run", app_dir.to_str().unwrap()])
        .env("PROTO_CACHE_DIR", dir.join("cache"))
        .output()
        .expect("proto run app");
    let _ = fs::remove_dir_all(&dir);

    assert!(
        run.status.success(),
        "proto run failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "15 30");
}

// spec: TYP-25
#[test]
fn m4c_rejects_unqualified_private_unlisted_unused_and_cyclic_deps() {
    let dir = temp_dir("dep-rejects");
    let helper_dir = dir.join("helper");
    let app_dir = dir.join("app");
    fs::create_dir_all(&helper_dir).expect("create helper");
    fs::create_dir_all(&app_dir).expect("create app");

    fs::write(
        helper_dir.join("lib.pk"),
        "\
fn secret_fn() -> int { return 1 }
pub fn public_fn() -> int { return secret_fn() }
",
    )
    .expect("write helper");
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\n[deps]\nhelper = { path = \"../helper\" }\n",
    )
    .expect("write app manifest");

    // 1. Private function rejected
    fs::write(
        app_dir.join("main.pk"),
        "use helper\nfn main() { _ := helper.secret_fn() }\n",
    )
    .expect("write private test");
    let out = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["check", app_dir.to_str().unwrap()])
        .output()
        .expect("proto check");
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("is private"));

    // 2. Unqualified call rejected (always qualified)
    fs::write(
        app_dir.join("main.pk"),
        "use helper\nfn main() { _ := public_fn() }\n",
    )
    .expect("write unqualified test");
    let out = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["check", app_dir.to_str().unwrap()])
        .output()
        .expect("proto check");
    assert!(!out.status.success());

    // 3. Per-file use scoping: a.pk imports helper, b.pk does not
    fs::write(
        app_dir.join("main.pk"),
        "use helper\nfn main() { print(\"{helper.public_fn()}\") }\n",
    )
    .expect("write main.pk");
    fs::write(
        app_dir.join("other.pk"),
        "fn other() -> int { return helper.public_fn() }\n",
    )
    .expect("write other.pk");
    let out = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["check", app_dir.to_str().unwrap()])
        .output()
        .expect("proto check");
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("add `use helper`"));
    let _ = fs::remove_file(app_dir.join("other.pk"));

    // 4. Unused `use helper` rejected
    fs::write(app_dir.join("main.pk"), "use helper\nfn main() {}\n").expect("write unused");
    let out = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["check", app_dir.to_str().unwrap()])
        .output()
        .expect("proto check");
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("unused import `helper`"));

    // 5. Dependency cycle detected
    fs::write(
        helper_dir.join("package.toml"),
        "[package]\nname = \"helper\"\n[deps]\napp = { path = \"../app\" }\n",
    )
    .expect("write cyclic helper");
    let out = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["check", app_dir.to_str().unwrap()])
        .output()
        .expect("proto check");
    let _ = fs::remove_dir_all(&dir);
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("dependency cycle"));
}

// spec: TYP-25, CNT-06
#[test]
fn m4c_field_visibility_rule_readonly_external_lit_and_impl() {
    if !clang_available() {
        return;
    }
    let dir = temp_dir("field-vis");
    let helper_dir = dir.join("helper");
    let app_dir = dir.join("app");
    fs::create_dir_all(&helper_dir).expect("create helper");
    fs::create_dir_all(&app_dir).expect("create app");

    fs::write(
        helper_dir.join("lib.pk"),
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
}

impl Bounded {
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
        "[package]\nname = \"app\"\n[deps]\nhelper = { path = \"../helper\" }\n",
    )
    .expect("write app manifest");

    // 1. Valid: read pub field, mutate non-rule pub field, read rule-named pub field, update via method
    fs::write(
        app_dir.join("main.pk"),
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
    let run = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["run", app_dir.to_str().unwrap()])
        .env("PROTO_CACHE_DIR", dir.join("cache"))
        .output()
        .expect("proto run");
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
        "cannot add `impl` methods to external type `helper.Box`",
    );
    let _ = fs::remove_dir_all(&dir);
}

// spec: CAP-03
#[test]
fn m4c_authority_allow_enforcement_and_fix_line() {
    if !clang_available() {
        return;
    }
    let dir = temp_dir("authority");
    let helper_dir = dir.join("helper");
    let app_dir = dir.join("app");
    fs::create_dir_all(&helper_dir).expect("create helper");
    fs::create_dir_all(&app_dir).expect("create app");

    fs::write(
        helper_dir.join("lib.pk"),
        "use std.fs\npub fn load(path: string) -> Result[string, fs.Error] { return fs.read(path) }\n",
    )
    .expect("write helper");
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\n[deps]\nhelper = { path = \"../helper\" }\n",
    )
    .expect("write app manifest without allow");
    fs::write(
        app_dir.join("main.pk"),
        "\
use std.fake
use helper

fn main() {
    mut disk := fake.Disk.new()
    disk.add(\"msg.txt\", \"allowed!\")
    with Fs(disk.fs()) {
        text := helper.load(\"msg.txt\") or \"missing\"
        print(text)
    }
}
",
    )
    .expect("write app main");

    let denied = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["check", app_dir.to_str().unwrap()])
        .output()
        .expect("proto check denied");
    assert!(!denied.status.success());
    let err = String::from_utf8_lossy(&denied.stderr);
    assert!(
        err.contains("helper = { path = \"../helper\", allow = [\"fs\"] }"),
        "expected exact manifest fix line, got:\n{err}"
    );

    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\n[deps]\nhelper = { path = \"../helper\", allow = [\"fs\"] }\n",
    )
    .expect("write app manifest with allow");
    let run = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["run", app_dir.to_str().unwrap()])
        .env("PROTO_CACHE_DIR", dir.join("cache"))
        .output()
        .expect("proto run allowed");
    let _ = fs::remove_dir_all(&dir);
    assert!(
        run.status.success(),
        "expected allowed run to succeed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "allowed!");
}

// spec: CAP-03
#[test]
fn m4c_authority_closure_delegation_needs_no_allow() {
    if !clang_available() {
        return;
    }
    let dir = temp_dir("authority-closure");
    let helper_dir = dir.join("helper");
    let app_dir = dir.join("app");
    fs::create_dir_all(&helper_dir).expect("create helper");
    fs::create_dir_all(&app_dir).expect("create app");

    fs::write(
        helper_dir.join("lib.pk"),
        "pub fn run_cb(f: fn() -> string) -> string { return f() }\n",
    )
    .expect("write pure helper");
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\n[deps]\nhelper = { path = \"../helper\" }\n",
    )
    .expect("write pure app manifest");
    fs::write(
        app_dir.join("main.pk"),
        "\
use std.fs
use std.fake
use helper

fn main() {
    mut disk := fake.Disk.new()
    disk.add(\"a.txt\", \"delegated\")
    with Fs(disk.fs()) {
        s := helper.run_cb(() => fs.read(\"a.txt\") or \"none\")
        print(s)
    }
}
",
    )
    .expect("write delegation main");
    let run_del = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["run", app_dir.to_str().unwrap()])
        .env("PROTO_CACHE_DIR", dir.join("cache"))
        .output()
        .expect("proto run delegation");
    let _ = fs::remove_dir_all(&dir);
    assert!(
        run_del.status.success(),
        "closure delegation should succeed:\n{}",
        String::from_utf8_lossy(&run_del.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run_del.stdout).trim(), "delegated");
}

// spec: CAP-03
#[test]
fn m4c_authority_transitive_grant_rejected_unless_parent_holds_kind() {
    let dir = temp_dir("transitive-cap");
    let leaf_dir = dir.join("leaf");
    let mid_dir = dir.join("mid");
    let app_dir = dir.join("app");
    fs::create_dir_all(&leaf_dir).expect("leaf");
    fs::create_dir_all(&mid_dir).expect("mid");
    fs::create_dir_all(&app_dir).expect("app");

    fs::write(
        leaf_dir.join("lib.pk"),
        "use std.os\npub fn env_x() -> Option[string] { return os.var(\"X\") }\n",
    )
    .expect("write leaf");
    fs::write(
        mid_dir.join("package.toml"),
        "[package]\nname = \"mid\"\n[deps]\nleaf = { path = \"../leaf\", allow = [\"vars\"] }\n",
    )
    .expect("write mid manifest");
    fs::write(
        mid_dir.join("lib.pk"),
        "use leaf\npub fn get_x() -> Option[string] { return leaf.env_x() }\n",
    )
    .expect("write mid lib");
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\n[deps]\nmid = { path = \"../mid\" }\n",
    )
    .expect("write app manifest");
    fs::write(
        app_dir.join("main.pk"),
        "use mid\nfn main() { _ := mid.get_x() }\n",
    )
    .expect("write app main");

    // Rejected: mid does not hold `vars` so it cannot pass `vars` to leaf
    let denied = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["check", app_dir.to_str().unwrap()])
        .output()
        .expect("proto check denied");
    assert!(!denied.status.success());
    let err = String::from_utf8_lossy(&denied.stderr);
    assert!(
        err.contains("cannot grant `vars` to `leaf`"),
        "expected transitive grant error, got:\n{err}"
    );

    // Allowed once app grants `vars` to mid
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\n[deps]\nmid = { path = \"../mid\", allow = [\"vars\"] }\n",
    )
    .expect("write allowed app manifest");
    let ok = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["check", app_dir.to_str().unwrap()])
        .output()
        .expect("proto check ok");
    let _ = fs::remove_dir_all(&dir);
    assert!(
        ok.status.success(),
        "expected transitive grant to succeed:\n{}",
        String::from_utf8_lossy(&ok.stderr)
    );
}

// spec: TYP-25, CAP-03
#[test]
#[allow(clippy::too_many_lines)]
fn m4c_exit_test_pkg_allow_under_sanitizers() {
    if !clang_available() {
        return;
    }
    let dir = temp_dir("exit-m4c");
    let helper_dir = dir.join("helper");
    let app_dir = dir.join("app");
    fs::create_dir_all(&helper_dir).expect("helper");
    fs::create_dir_all(&app_dir).expect("app");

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
    fs::write(helper_dir.join("lib.pk"), helper_src).expect("helper lib");
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n[deps]\nhelper = { path = \"../helper\" }\n",
    )
    .expect("app toml");
    fs::write(app_dir.join("main.pk"), main_src).expect("app main");

    let run = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["run", app_dir.to_str().unwrap()])
        .env("PROTO_CACHE_DIR", dir.join("cache"))
        .output()
        .expect("proto run exit test");
    assert!(
        run.status.success(),
        "{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "7");

    let lock = proto_pkg::parse_lockfile(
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

    let sm = proto_syntax::SourceMap::from_files(vec![
        ("helper/lib.pk".to_string(), helper_src.to_string()),
        ("app/main.pk".to_string(), main_src.to_string()),
    ]);
    let ast_helper =
        proto_syntax::parse_with_offset(sm.slice_entry(&sm.entries()[0]), sm.entries()[0].start);
    let ast_app =
        proto_syntax::parse_with_offset(sm.slice_entry(&sm.entries()[1]), sm.entries()[1].start);
    let pkgs = vec![
        proto_sema::PackageInput {
            name: Some("helper".to_string()),
            is_root: false,
            allowed: proto_sema::AllowedCaps::default(),
            dep_alias: Some("helper".to_string()),
            dep_path: Some("../helper".to_string()),
            manifest_path: None,
            dep_line: None,
            deps: std::collections::HashMap::new(),
            test_deps: std::collections::HashMap::new(),
            files: vec![ast_helper.file],
        },
        proto_sema::PackageInput {
            name: Some("app".to_string()),
            is_root: true,
            allowed: proto_sema::AllowedCaps::all(),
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
    let checked = proto_sema::check_workspace(sm.combined(), &pkgs);
    assert!(checked.errors.is_empty(), "{:?}", checked.errors);
    let mut mir = proto_mir::lower("app", sm.combined(), &checked.module);
    assert!(proto_check::check_module(sm.combined(), &mut mir).is_empty());
    let (_, cert) = proto_prove::prove_module_with_cert(&mut mir);
    let report = proto_certify::certify_module(&mut mir, &cert);
    assert_eq!(report.rejected_checks, 0, "{:?}", report.rejections);
    proto_lower::lower_module(
        &mut mir,
        proto_lower::LowerOptions {
            is_test_build: false,
        },
    );
    let c_src = proto_cgen::emit_c(&mir);
    let out = compile_and_run_c_under_sanitizers(&dir, &c_src);
    let _ = fs::remove_dir_all(&dir);
    assert_eq!(out.trim(), "7");
}

const S2_RUNNER_SRC: &str = "\
use std.proc

pub fn ping() -> Result[proc.Output, proc.Error] {
    return proc.run(proc.Cmd{
        bin: \"/bin/echo\",
        args: list(\"ok\"),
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

// spec: CAP-03
#[test]
fn s2_s3_dep_proc_and_fs_list_require_manifest_allow() {
    let dir = temp_dir("s2_s3_dep_allow");
    let app_dir = dir.join("app");
    let runner_dir = dir.join("runner");
    let lister_dir = dir.join("lister");
    fs::create_dir_all(&app_dir).expect("mkdir app");
    fs::create_dir_all(&runner_dir).expect("mkdir runner");
    fs::create_dir_all(&lister_dir).expect("mkdir lister");

    fs::write(runner_dir.join("runner.pk"), S2_RUNNER_SRC).expect("write runner.pk");
    fs::write(lister_dir.join("lister.pk"), S3_LISTER_SRC).expect("write lister.pk");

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
        app_dir.join("main.pk"),
        "\
use runner
use lister

fn main() {
    _ := runner.ping()
    _ := lister.names(\".\")
}
",
    )
    .expect("write main.pk");

    let denied = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["check", app_dir.to_str().unwrap()])
        .output()
        .expect("proto check denied");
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

    let allowed = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["check", app_dir.to_str().unwrap()])
        .output()
        .expect("proto check allowed");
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

    let _ = fs::remove_dir_all(&dir);
}
