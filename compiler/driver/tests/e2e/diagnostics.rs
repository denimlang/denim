//! Error message layout, paths, and hints as rendered by `check`/`build`.

use crate::common::temp_dir;
use std::fs;
use std::path::Path;

#[test]
fn m4fix_diagnostic_paths_normalized_relative_to_cwd() {
    let dir = temp_dir("norm-paths");
    let helper_dir = dir.join("helper");
    let mid_dir = dir.join("mid");
    let app_dir = dir.join("app");
    fs::create_dir_all(helper_dir.join("src")).expect("mkdir helper/src");
    fs::create_dir_all(mid_dir.join("src")).expect("mkdir mid/src");
    fs::create_dir_all(app_dir.join("src")).expect("mkdir app/src");

    // 1. Error in ./src/main.den shows `src/main.den:`, not `./src/main.den:`.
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
        helper_dir.join("src/lib.den"),
        "pub fn val() -> int { return 1 }\n",
    )
    .expect("write helper lib");
    fs::write(
        mid_dir.join("src/lib.den"),
        "use helper\npub fn val() -> int { return helper.val() }\n",
    )
    .expect("write mid lib");
    fs::write(
        app_dir.join("src/main.den"),
        "use mid\nfn main() {\n    x: int = \"bad\"\n    print(\"{mid.val()} {x}\")\n}\n",
    )
    .expect("write app main");

    let out1 = crate::common::denim_cmd()
        .args(["check", "."])
        .current_dir(&app_dir)
        .output()
        .expect("denim check .");
    assert!(!out1.status.success());
    let err1 = String::from_utf8_lossy(&out1.stderr);
    assert!(
        err1.starts_with("\nsrc/main.den:3:"),
        "expected normalized `src/main.den:3:`, got:\n{err1}"
    );
    assert!(
        !err1.contains("./src/main.den"),
        "must not contain `./src/main.den`, got:\n{err1}"
    );

    // 2. Error in ./../mid/../helper/src/lib.den shows `../helper/src/lib.den:`.
    fs::write(
        app_dir.join("src/main.den"),
        "use mid\nfn main() {\n    print(\"{mid.val()}\")\n}\n",
    )
    .expect("fix app main");
    fs::write(
        helper_dir.join("src/lib.den"),
        "pub fn val() -> int {\n    return \"nope\"\n}\n",
    )
    .expect("break helper lib");

    let out2 = crate::common::denim_cmd()
        .args(["check", "."])
        .current_dir(&app_dir)
        .output()
        .expect("denim check dep");
    assert!(!out2.status.success());
    let err2 = String::from_utf8_lossy(&out2.stderr);
    assert!(
        err2.starts_with("\n../helper/src/lib.den:2:"),
        "expected normalized `../helper/src/lib.den:2:`, got:\n{err2}"
    );
    assert!(
        !err2.contains("./../mid"),
        "must not contain `./../mid`, got:\n{err2}"
    );
}

#[test]
fn m4fix_single_line_fixes_render_as_code_with_prose_in_hint() {
    let dir = temp_dir("code-fixes");
    let helper_dir = dir.join("helper");
    let app_dir = dir.join("app");
    fs::create_dir_all(helper_dir.join("src")).expect("mkdir helper/src");
    fs::create_dir_all(app_dir.join("src")).expect("mkdir app/src");

    // 1. Disallowed capability renders `fix package.toml:6 │ helper = { path = "../helper", allow = ["fs"] }` + `hint:`.
    fs::write(
        helper_dir.join("package.toml"),
        "[package]\nname = \"helper\"\nversion = \"0.1.0\"\n",
    )
    .expect("write helper manifest");
    fs::write(
        helper_dir.join("src/lib.den"),
        "use std.fs\npub fn read_cfg() -> Result[string, fs.Error] {\n    return fs.read(\"cfg.txt\")\n}\n",
    )
    .expect("write helper lib");
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n\n[deps]\nhelper = { path = \"../helper\" }\n",
    )
    .expect("write app manifest");
    fs::write(
        app_dir.join("src/main.den"),
        "use helper\nfn main() { _ := helper.read_cfg() }\n",
    )
    .expect("write app main");

    let out1 = crate::common::denim_cmd()
        .args(["check", "."])
        .current_dir(&app_dir)
        .output()
        .expect("denim check allow");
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
    let pub_pk = dir.join("pub_inferred.den");
    fs::write(
        &pub_pk,
        "enum E1 { Bad }\npub fn one(x: int) -> Result[int, _] {\n    if x == 0 { return Err(E1.Bad) }\n    return Ok(x)\n}\nfn main() {}\n",
    )
    .expect("write pub_inferred.den");
    let out2 = crate::common::denim_cmd()
        .args(["check", pub_pk.to_str().unwrap()])
        .output()
        .expect("denim check pub inferred");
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

#[test]
fn g8_and_if_then_missing_return_cli_diagnostics() {
    let cases = [
        (
            "../../tests/reject/234_m5c_g8_result_unit_type.den",
            &[
                "the empty type is written `void`, not `()`",
                "fix │ fn f() -> Result[void, _] {",
            ][..],
        ),
        (
            "../../tests/reject/235_m5c_g8_ok_unit_value.den",
            &["`Ok()` takes no value", "fix │ return Ok()"][..],
        ),
        (
            "../../tests/reject/236_m5c_g8_fn_arrow_unit.den",
            &[
                "functions that return nothing omit `-> ()`",
                "fix │ fn f() {",
            ][..],
        ),
        (
            "../../tests/reject/237_m5c_g8_let_unit_var.den",
            &[
                "there is no `()` type; `void` cannot be stored in a variable",
                "fix │ work()",
            ][..],
        ),
        (
            "../../tests/reject/238_m5c_g8_return_unit.den",
            &["there is no `()` value; use bare `return`", "fix │ return"][..],
        ),
        (
            "../../tests/reject/239_m5c_g8_real_tuple_type.den",
            &[
                "there are no tuples; use a struct",
                "hint: define a struct with named fields",
            ][..],
        ),
        (
            "../../tests/reject/240_m5c_if_then_missing_return.den",
            &[
                "`if x == y then Err(\"SAME!\") else Ok(\"DIFF!\")` is computed but not returned",
                "fix │ return if x == y then Err(\"SAME!\") else Ok(\"DIFF!\")",
            ][..],
        ),
    ];

    for (rel, needles) in cases {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(rel);
        let out = crate::common::denim_cmd()
            .args(["check", path.to_str().unwrap()])
            .output()
            .expect("run denim check");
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

#[test]
fn trailing_binary_op_before_void_call_renders_operator_underline() {
    let dir = temp_dir("trailing-binary-op");
    let file = dir.join("e.den");
    fs::write(
        &file,
        "fn main() {\n    x := 1\n    mut y := x\n    y = y +\n    print(\"{y}\")\n}\n",
    )
    .expect("write e.den");

    let out = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "e.den"])
        .output()
        .expect("denim check e.den");
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains(
            "\
e.den:4:11: `+` has no right side on this line
    4 │ y = y +
      │       ─ continues onto line 5, which gives no value"
        ),
        "unexpected diagnostic:\n{stderr}"
    );
}

#[test]
fn brackets_on_wrong_side_renders_type_message_and_fix() {
    let dir = temp_dir("brackets-wrong-side");
    let file = dir.join("a.den");
    fs::write(
        &file,
        "fn test() -> []int {\n    data := [..]int{}\n    return [..]data\n}\n",
    )
    .expect("write a.den");

    let out = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "a.den"])
        .output()
        .expect("denim check a.den");
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("a.den:3:12: `[..]data` is a list type; a view of `data` is `data[..]`")
            && stderr.contains("    3 │ return [..]data")
            && stderr.contains("  fix │ return data[..]"),
        "unexpected diagnostic:\n{stderr}"
    );
}

#[test]
fn return_view_of_local_list_gives_concrete_fix_only_for_whole_list_view() {
    let dir = temp_dir("return-local-view");

    // 1. Whole-list view `data[..]` gets expression column, underline, `fix │ return data`,
    //    and return-type hint.
    let whole_file = dir.join("b.den");
    fs::write(
        &whole_file,
        "fn test() -> []int {\n    data := [..]int{}\n    return data[..]\n}\n",
    )
    .expect("write b.den");
    let whole_out = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "b.den"])
        .output()
        .expect("denim check b.den");
    assert!(!whole_out.status.success());
    let whole_err = String::from_utf8_lossy(&whole_out.stderr);
    assert!(
        whole_err.contains(
            "\
b.den:3:12: `data[..]` borrows `data`, which is freed when `test` returns
    3 │ return data[..]
      │        ──────── `data` is declared on line 2
  fix │ return data

  hint: also change the return type to `[..]int`, so the list moves to the caller"
        ),
        "unexpected whole-list view diagnostic:\n{whole_err}"
    );

    // 2. Owned local list coerced directly to view `return data` points at the return type,
    //    with the fix directly under it and no hint.
    let coerced_file = dir.join("d.den");
    fs::write(
        &coerced_file,
        "fn test() -> []int {\n    data := [..]int{}\n    return data\n}\n",
    )
    .expect("write d.den");
    let coerced_out = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "d.den"])
        .output()
        .expect("denim check d.den");
    assert!(!coerced_out.status.success());
    let coerced_err = String::from_utf8_lossy(&coerced_out.stderr);
    assert!(
        coerced_err.contains(
            "\
d.den:1:14: `test` returns a view of `data`, which is freed when `test` returns
    1 │ fn test() -> []int {
      │              ───── `data` is returned on line 3
  fix │ fn test() -> [..]int {"
        ) && !coerced_err.contains("hint:"),
        "unexpected coerced local list diagnostic:\n{coerced_err}"
    );

    // 2b. Multiple `return data` lines in one function produce a single error naming every line.
    let multi_file = dir.join("m.den");
    fs::write(
        &multi_file,
        "fn test(flag: bool) -> []int {\n    data := [..]int{}\n    if flag {\n        return data\n    }\n    return data\n}\n",
    )
    .expect("write m.den");
    let multi_out = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "m.den"])
        .output()
        .expect("denim check m.den");
    assert!(!multi_out.status.success());
    let multi_err = String::from_utf8_lossy(&multi_out.stderr);
    let headline =
        "m.den:1:24: `test` returns a view of `data`, which is freed when `test` returns";
    assert_eq!(
        multi_err.matches(headline).count(),
        1,
        "expected one merged error:\n{multi_err}"
    );
    assert!(
        multi_err.contains(
            "\
m.den:1:24: `test` returns a view of `data`, which is freed when `test` returns
    1 │ fn test(flag: bool) -> []int {
      │                        ───── `data` is returned on lines 4 and 6
  fix │ fn test(flag: bool) -> [..]int {"
        ) && !multi_err.contains("hint:"),
        "unexpected multi-return local list diagnostic:\n{multi_err}"
    );

    // 3. Partial slice `data[0..2]` gets no `fix │` line and a concrete `.clone()` hint
    //    without repeating the headline.
    let partial_file = dir.join("p.den");
    fs::write(
        &partial_file,
        "fn test() -> []int {\n    mut data := [..]int{}\n    data.push(1)\n    data.push(2)\n    return data[0..2]\n}\n",
    )
    .expect("write p.den");
    let partial_out = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "p.den"])
        .output()
        .expect("denim check p.den");
    assert!(!partial_out.status.success());
    let partial_err = String::from_utf8_lossy(&partial_out.stderr);
    assert!(
        partial_err.contains(
            "p.den:5:12: `data[0..2]` borrows `data`, which is freed when `test` returns"
        ) && !partial_err.contains("fix │")
            && partial_err.contains(
                "  hint: return `data[0..2].clone()` and change the return type to `[..]int`"
            ),
        "unexpected partial slice diagnostic:\n{partial_err}"
    );
}

#[test]
fn unused_pure_call_emits_hint_without_fix() {
    let dir = temp_dir("unused-pure-call");
    let file = dir.join("g.den");
    fs::write(
        &file,
        "\
fn test() -> [..]int {
    data := [..]int{}
    return data
}

fn main() {
    test()
}
",
    )
    .expect("write g.den");

    let out = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "g.den"])
        .output()
        .expect("denim check g.den");
    assert!(out.status.success(), "hints must never fail a build");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains(
            "\
g.den:7:5: hint: the result of `test()` is never used
    7 │ test()"
        ) && !stderr.contains("fix │"),
        "unexpected pure-call hint:\n{stderr}"
    );
}

#[test]
fn same_type_conversion_hint_and_denim_fix() {
    let dir = temp_dir("same-type-conv");
    let file = dir.join("c.den");
    fs::write(
        &file,
        "\
fn main() {
    x := \"five\"
    y := string(x)
    _ := y
}
",
    )
    .expect("write c.den");

    let out = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "c.den"])
        .output()
        .expect("denim check c.den");
    assert!(out.status.success(), "hints must not fail check");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains(
            "\
c.den:3:10: hint: `x` already has type `string`
    3 │ y := string(x)
      │      ─────────
  fix │ y := x"
        ),
        "unexpected same-type conversion hint:\n{stderr}"
    );

    let fix_out = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["fix", "c.den"])
        .output()
        .expect("denim fix c.den");
    assert!(fix_out.status.success());
    let updated = fs::read_to_string(&file).expect("read fixed c.den");
    assert!(
        updated.contains("    y := x\n"),
        "expected `denim fix` to unwrap `string(x)`, got:\n{updated}"
    );
}

/// A hint never asks to delete code that shows cost, ownership or number width. `denim fix`
/// used to remove the `i32()` below, which made `n` an `int`.
#[test]
fn denim_fix_keeps_code_that_shows_width_or_a_pointer() {
    let dir = temp_dir("fix_keeps_width");
    let file = dir.join("a.den");
    let src = "\
struct View {
    c: Ptr[int]
}

fn main() {
    mut n := i32(2147483600)
    n += 1
    x := 5
    y := int(x) + int(n)
    v := View{c: Ptr(x)}
    z := *v.c + 1
    print(\"{n} {y} {z}\")
}
";
    fs::write(&file, src).expect("write a.den");
    for command in ["check", "fix"] {
        let out = crate::common::denim_cmd()
            .current_dir(&dir)
            .args([command, "a.den"])
            .output()
            .expect("denim a.den");
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!err.contains("hint:"), "{err}");
    }
    assert_eq!(fs::read_to_string(&file).expect("read a.den"), src);
}

#[test]
fn one_message_per_mistake_and_test_assert_hint() {
    let dir = temp_dir("one_msg_per_mistake");
    let check_case = |name: &str, src: &str| -> String {
        let p = dir.join(name);
        fs::write(&p, src).expect("write case");
        let out = crate::common::denim_cmd()
            .current_dir(&dir)
            .args(["check", name])
            .output()
            .expect("denim check");
        assert!(!out.status.success(), "expected {name} to fail");
        String::from_utf8_lossy(&out.stderr).into_owned()
    };

    // Stray `;` on a line with a second statement -> 1 error.
    let semi = check_case(
        "semi.den",
        "fn main() {\n    x := 1; y := 2\n    _ := x + y\n}\n",
    );
    assert!(
        semi.contains("semi.den: 1 error"),
        "expected 1 error:\n{semi}"
    );

    // Unknown `use` with multiple references -> 1 error.
    let bad_use = check_case(
        "bad_use.den",
        "use std.nope\nfn main() {\n    _ := nope.a()\n    _ := nope.b()\n}\n",
    );
    assert!(
        bad_use.contains("bad_use.den: 1 error") && !bad_use.contains("unknown variable"),
        "expected 1 error for bad use:\n{bad_use}"
    );

    // `own` closure capturing a string view -> 1 error, no bogus borrowing-closure/moved cascade.
    let own_view = check_case(
        "own_view.den",
        "fn make() -> fn() -> int {\n    s := \"hi{1}\"\n    v := s[..]\n    g := own () => v.len\n    print(v)\n    return g\n}\nfn main() { _ := make() }\n",
    );
    assert!(
        own_view.contains("own_view.den: 1 error")
            && own_view.contains("`own` closure cannot capture view `v`")
            && !own_view.contains("cannot return a borrowing closure")
            && !own_view.contains("use of moved value"),
        "expected 1 error for own closure view capture:\n{own_view}"
    );

    // Return view of `own` param -> no false `use of moved value` at call site.
    let ret_view = check_case(
        "ret_view.den",
        "fn bad(own xs: [..]int) -> []int {\n    return xs[..]\n}\nfn main() {\n    xs := [..]int{1, 2}\n    v := bad(own xs)\n    _ := v.len\n}\n",
    );
    assert!(
        ret_view.contains("ret_view.den: 1 error") && !ret_view.contains("use of moved value"),
        "expected no false moved error after return-view error:\n{ret_view}"
    );

    // `test assert` on impure call gives one working way (`if ... { panic(...) }`), not a ghost local.
    let ta = check_case(
        "ta.den",
        "use std.fs\nfn main() {\n    test assert(fs.read(\"x\").is_ok())\n}\n",
    );
    assert!(
        ta.contains("ta.den: 1 error")
            && ta.contains("if ... { panic(...) }")
            && !ta.contains("into a local variable before the `assert`"),
        "expected working test-assert hint:\n{ta}"
    );
    let ta_fixed = dir.join("ta_fixed.den");
    fs::write(
        &ta_fixed,
        "use std.fs\nfn main() {\n    r := fs.read(\"x\")\n    if !r.is_ok() { panic(\"fail\") }\n}\n",
    )
    .expect("write ta_fixed");
    let ok = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "ta_fixed.den"])
        .output()
        .expect("denim check ta_fixed");
    assert!(
        ok.status.success(),
        "suggested test-assert workaround must compile:\n{}",
        String::from_utf8_lossy(&ok.stderr)
    );
}

fn check_err_in(dir: &std::path::Path, name: &str, src: &str) -> String {
    let p = dir.join(name);
    fs::write(&p, src).expect("write case");
    let out = crate::common::denim_cmd()
        .current_dir(dir)
        .args(["check", name])
        .output()
        .expect("denim check");
    assert!(!out.status.success(), "expected {name} to fail");
    String::from_utf8_lossy(&out.stderr).into_owned()
}

#[test]
fn refusal_hints_and_with_issues() {
    let dir = temp_dir("refusal_hints_with");

    // Language refusal hints: string `+=`, `s[0]`, `d := ds[0]`, `for i in 10..0`.
    let str_add = check_err_in(
        &dir,
        "str_add.den",
        "fn main() {\n    mut s := \"a\"\n    s += \"b\"\n}\n",
    );
    assert!(
        str_add.contains("str_add.den:3:7:")
            && str_add.contains("    3 │ s += \"b\"\n      │   ──\n")
            && str_add.contains("strings.Builder"),
        "expected `+=` to be underlined with strings.Builder hint:\n{str_add}"
    );

    let str_idx = check_err_in(
        &dir,
        "str_idx.den",
        "fn main() {\n    s := \"hi\"\n    _ := s[0]\n}\n",
    );
    assert!(str_idx.contains("[]u8(s)[0]"), "{str_idx}");

    let move_elem = check_err_in(
        &dir,
        "move_elem.den",
        "fn main() {\n    ds := [..][..]int{[..]int{1}}\n    mut d := ds[0]\n    _ := d\n}\n",
    );
    assert!(
        move_elem.contains("with mut d := ds[0] { ... }"),
        "{move_elem}"
    );

    let empty_for_p = dir.join("empty_for.den");
    fs::write(
        &empty_for_p,
        "fn main() {\n    for i in 10..0 { _ := i }\n}\n",
    )
    .unwrap();
    let empty_for = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "empty_for.den"])
        .output()
        .unwrap();
    assert!(empty_for.status.success());
    let empty_for_err = String::from_utf8_lossy(&empty_for.stderr);
    assert!(empty_for_err.contains("runs zero times"), "{empty_for_err}");

    // I1, I2, I3, I4.
    let i1 = check_err_in(
        &dir,
        "i1.den",
        "use std.mem\nfn main() {\n    arena := mem.Arena.new(64)\n    with arena.alloc() { _ := 1 }\n}\n",
    );
    assert!(
        i1.contains("fix │ with Alloc = arena.alloc() { _ := 1 }"),
        "{i1}"
    );

    let i1b = check_err_in(
        &dir,
        "i1b.den",
        "fn main() {\n    x := 1\n    with x { _ := 1 }\n}\n",
    );
    assert!(
        i1b.contains("with x := expr { ... }") && i1b.contains("with Kind = value { ... }"),
        "{i1b}"
    );

    let i2 = check_err_in(
        &dir,
        "i2.den",
        "use std.mem\nfn main() {\n    arena := mem.Arena.new(64)\n    with Alloc arena { _ := 1 }\n}\n",
    );
    assert!(i2.contains("fix │ with Alloc = arena { _ := 1 }"), "{i2}");

    let i3 = check_err_in(
        &dir,
        "i3.den",
        "use std.mem\nfn main() {\n    arena := mem.Arena.new(64)\n    with alloc = arena { _ := 1 }\n}\n",
    );
    assert!(i3.contains("fix │ with Alloc = arena { _ := 1 }"), "{i3}");

    let i4 = check_err_in(
        &dir,
        "i4.den",
        "fn main() {\n    with Alloc = 5 { _ := 1 }\n}\n",
    );
    assert!(
        i4.contains("mem.heap") && i4.contains("mem.Arena") && !i4.contains("a `Alloc`"),
        "{i4}"
    );
}

#[test]
fn issues_arena_and_borrow_messages() {
    let dir = temp_dir("issues_arena_borrow");

    // I9, I10, I11.
    let i9_11 = check_err_in(
        &dir,
        "i9_11.den",
        "\
use std.mem
struct P { x: int }
enum Msg { Text(s: string), Empty }
type Ints = distinct [..]int
fn ret_ints() -> Ints {
    arena := mem.Arena.new(1024)
    with Alloc = arena.alloc() {
        xs := [..]int{1, 2}
        return Ints(own xs)
    }
}
fn main() {
    arena := mem.Arena.new(1024)
    mut saved := ref P{ x: 1 }
    mut words := [..]string{}
    mut m := Msg.Empty
    with Alloc = arena.alloc() {
        r2 := ref P{ x: 2 }
        saved = r2.clone()
        s := \"a{1}\"
        words.push(own s.clone())
        m = Msg.Text(\"x{1}\")
    }
    _ := saved
    _ := words
    _ := m
    _ := ret_ints()
}
",
    );
    assert!(
        i9_11.contains("fix │ saved = r2.clone_in(mem.heap)")
            && i9_11.contains("fix │ words.push(own s.clone_in(mem.heap))")
            && i9_11.contains("fix │ m = Msg.Text(\"x{1}\".clone_in(mem.heap))")
            && i9_11.contains("fix │ return Ints(own xs.clone_in(mem.heap))"),
        "{i9_11}"
    );

    // I12, I13, I14, I16, I17.
    let i12 = check_err_in(
        &dir,
        "i12.den",
        "fn main() {\n    mut xs := [..]int{1}\n    mut v := xs[..]\n    if true {\n        mut ys := [..]int{2}\n        v = ys[..]\n    }\n    _ := v\n}\n",
    );
    assert!(
        i12.contains("`ys` dies on line 7") && i12.contains("declare `ys` before `v`"),
        "{i12}"
    );

    let i13 = check_err_in(
        &dir,
        "i13.den",
        "struct P { x: int }\nfn bump(mut p: P) { p.x += 1 }\nfn main() {\n    mut a := ref P{ x: 1 }\n    bump(mut a)\n}\n",
    );
    assert!(
        i13.contains("with mut s := a.clone_mut() { bump(mut s) }"),
        "{i13}"
    );

    let i14_p = dir.join("i14.den");
    fs::write(
        &i14_p,
        "fn get(x: int) -> Result[int, string] { return Ok(x) }\npub fn pub_ok(x: int) -> Result[int, string] {\n    n := get(x)?\n    assert(n >= 0)\n    return Ok(n)\n}\nfn main() { _ := pub_ok(1) }\n",
    )
    .unwrap();
    let i14 = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "i14.den"])
        .output()
        .unwrap();
    assert!(i14.status.success());
    let i14_err = String::from_utf8_lossy(&i14.stderr);
    assert!(!i14_err.contains("move it to the top"), "{i14_err}");

    let i16 = check_err_in(
        &dir,
        "i16.den",
        "fn main() {\n    mut c := None\n    _ := c\n}\n",
    );
    assert!(i16.contains("fix │ mut c := Option[int](None)"), "{i16}");

    let i17 = check_err_in(
        &dir,
        "i17.den",
        "use std.mem\nfn run(cb: mut fn(s: string)) {\n    arena := mem.Arena.new(1024)\n    with Alloc = arena.alloc() {\n        cb(\"hi {1}\")\n    }\n}\nfn inner(mut dst: string, s: string) {\n    dst = s.clone()\n}\nfn main() {\n    mut saved := \"\"\n    run(mut own (s: string) => { inner(mut saved, s) })\n}\n",
    );
    assert!(
        i17.contains("(stored into `saved`)")
            && i17.contains("`saved` moved into `own` closure")
            && !i17.contains("_t0"),
        "{i17}"
    );
}

#[test]
fn issues_calls_loops_and_fix_order() {
    let dir = temp_dir("issues_calls_loops");

    let split_char = check_err_in(
        &dir,
        "split_char.den",
        "fn main() {\n    s := \"a,b\"\n    _ := s.split(',')\n}\n",
    );
    assert!(
        split_char.contains("one byte") && split_char.contains("fix │ _ := s.split(\",\")"),
        "{split_char}"
    );

    let borrow_call = check_err_in(
        &dir,
        "borrow_call.den",
        "\
struct Outer { inner: [..]int }
fn two(a: [..]int, b: int) -> int { return a.len + b }
fn reset(mut o: Outer) -> int {
    o.inner.clear()
    return 0
}
fn other(mut o: Outer) -> [..]int {
    o.inner.clear()
    return [..]int{1}
}
fn main() {
    mut o := Outer{ inner: [..]int{1, 2} }
    _ := two(o.inner, reset(mut o))
    _ := o.inner == other(mut o)
}
",
    );
    assert!(
        borrow_call.contains("lent here")
            && borrow_call.contains("changed here")
            && borrow_call.contains("borrowed by the comparison"),
        "{borrow_call}"
    );

    // Binary search under `unproved = "error"`: 1 message per loop, names failing arm.
    let bs_dir = dir.join("bs_pkg");
    fs::create_dir_all(bs_dir.join("src")).unwrap();
    fs::write(
        bs_dir.join("package.toml"),
        "[package]\nname = \"bs\"\nversion = \"0.1.0\"\n[checks]\nunproved = \"error\"\n",
    )
    .unwrap();
    fs::write(
        bs_dir.join("src/main.den"),
        "\
fn bsearch(xs: []int, needle: int) -> int {
    mut lo := 0
    mut hi := xs.len
    for lo < hi {
        mid := lo + (hi - lo) / 2
        if xs[mid] < needle {
            lo = mid
        } else {
            hi = mid
        }
    }
    return -1
}
fn main() { _ := bsearch([1, 2, 3], 2) }
",
    )
    .unwrap();
    let bs_out = crate::common::denim_cmd()
        .args(["check", bs_dir.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(!bs_out.status.success());
    let bs_err = String::from_utf8_lossy(&bs_out.stderr);
    assert_eq!(
        bs_err.matches("does not get smaller on every pass").count(),
        1,
        "expected exactly 1 loop termination error:\n{bs_err}"
    );
    assert!(
        bs_err.contains("does not shrink on this arm on line 6"),
        "{bs_err}"
    );

    // `denim fix` lists multiple fixes in line order.
    let fix_p = dir.join("order.den");
    fs::write(
        &fix_p,
        "fn main() {\n    a := 1;\n    b := 2;\n    c := 3;\n    d := 4;\n    _ := a + b + c + d\n}\n",
    )
    .unwrap();
    let fix_out = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["fix", "order.den"])
        .output()
        .unwrap();
    assert!(fix_out.status.success());
    let lines: Vec<u32> = String::from_utf8_lossy(&fix_out.stdout)
        .lines()
        .filter_map(|l| l.split(':').nth(1)?.parse().ok())
        .collect();
    assert_eq!(lines, vec![2, 3, 4, 5], "expected line-ordered fixes");
}

#[test]
fn quote_in_escaped_braces_and_interp_no_action_diagnostics() {
    let dir = temp_dir("m7_str_diags");

    // Unescaped `"` inside `\{ ... \}` gives 1 error naming where the string started, no `,` fix.
    let q_err = check_err_in(
        &dir,
        "quote_brace.den",
        "fn main() {\n    print(\"\\{\"a\": 1\\}\")\n}\n",
    );
    assert!(
        q_err.contains("1 error")
            && q_err.contains("string started here")
            && !q_err.contains("missing `,`")
            && !q_err.contains("fix │"),
        "unexpected quote-in-escaped-braces diagnostic:\n{q_err}"
    );

    // Valid pair of escaped braces still passes cleanly.
    let ok_p = dir.join("pair_braces.den");
    fs::write(
        &ok_p,
        "fn pair(a: string, b: string) -> string { return \"{a}{b}\" }\nfn main() { print(pair(\"\\{\", \"\\}\")) }\n",
    )
    .unwrap();
    let ok_out = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "pair_braces.den"])
        .output()
        .unwrap();
    assert!(
        ok_out.status.success(),
        "{}",
        String::from_utf8_lossy(&ok_out.stderr)
    );

    // `{}` rejects `?`, `or { }`, `mut` arguments, capability calls, and nested interpolation,
    // each naming the line-above fix.
    let cases = [
        (
            "interp_try.den",
            "enum E { Bad }\nfn get() -> Result[int, E] { return Ok(1) }\nfn f() -> Result[string, E] { return Ok(\"{get()?}\") }\nfn main() { _ := f() }\n",
            "`?` is not allowed inside string interpolation",
        ),
        (
            "interp_or_blk.den",
            "fn get() -> Option[int] { return Some(1) }\nfn main() { print(\"{get() or { return }}\") }\n",
            "`or { ... }` is not allowed inside string interpolation",
        ),
        (
            "interp_mut.den",
            "fn bump(mut x: int) -> int { x += 1\n return x }\nfn main() { mut n := 0\n print(\"{bump(mut n)}\") }\n",
            "`mut` argument is not allowed inside string interpolation",
        ),
        (
            "interp_cap.den",
            "use std.os\nfn main() { print(\"{os.var(\"HOME\") or \"\"}\") }\n",
            "capability call `var` is not allowed inside string interpolation",
        ),
        (
            "interp_nested.den",
            "fn main() { x := 1\n print(\"a {\"b {x}\"}\") }\n",
            "nested string interpolation is not allowed inside `{}`",
        ),
    ];
    for (file, src, expected_msg) in cases {
        let err = check_err_in(&dir, file, src);
        assert!(
            err.contains(expected_msg) && err.contains("line above"),
            "{file} expected `{expected_msg}` + line-above hint, got:\n{err}"
        );
    }
}

#[test]
fn format_spec_errors_and_fix_lines() {
    let dir = temp_dir("fmt-spec-errors");

    let with_fix = [
        (
            "zero_str.den",
            "fn main() {\n    name := \"hi\"\n    print(\"{name:04}\")\n}\n",
            "zero padding needs a number",
            "fix │ print(\"{name:4}\")",
        ),
        (
            "prec_str.den",
            "fn main() {\n    s := \"hello\"\n    print(\"{s:.3}\")\n}\n",
            "precision needs a float",
            "fix │ print(\"{s[..3]}\")",
        ),
        (
            "prec_int.den",
            "fn main() {\n    n := 7\n    print(\"{n:.3}\")\n}\n",
            "precision needs a float",
            "fix │ print(\"{n}\")",
        ),
        (
            "dbg_spec.den",
            "fn main() {\n    x := 7\n    print(\"{x=:7}\")\n}\n",
            "`{x=}` takes no spec",
            "fix │ print(\"{x=}\")",
        ),
        (
            "gt_align.den",
            "fn main() {\n    n := 7\n    print(\"{n:>7}\")\n}\n",
            "`>`",
            "fix │ print(\"{n:7}\")",
        ),
        (
            "lt_align.den",
            "fn main() {\n    n := 7\n    print(\"{n:<7}\")\n}\n",
            "`<`",
            "fix │ print(\"{n:-7}\")",
        ),
        (
            "hash_hex.den",
            "fn main() {\n    n := 7\n    print(\"{n:#x}\")\n}\n",
            "`#`",
            "fix │ print(\"0x{n:x}\")",
        ),
    ];
    for (file, src, expected_msg, expected_fix) in with_fix {
        let err = check_err_in(&dir, file, src);
        assert!(
            err.contains(expected_msg) && err.contains(expected_fix),
            "{file} expected `{expected_msg}` and `{expected_fix}`, got:\n{err}"
        );
    }

    let caret = check_err_in(
        &dir,
        "center.den",
        "fn main() {\n    n := 7\n    print(\"{n:^7}\")\n}\n",
    );
    assert!(
        caret.contains("centring") && !caret.contains("fix │"),
        "expected centring error with no fix line:\n{caret}"
    );

    for (file, src) in [
        (
            "minus_zero.den",
            "fn main() {\n    n := 7\n    print(\"{n:-07}\")\n}\n",
        ),
        (
            "unknown_letter.den",
            "fn main() {\n    n := 7\n    print(\"{n:q}\")\n}\n",
        ),
    ] {
        let err = check_err_in(&dir, file, src);
        assert!(
            err.contains("[-|0][width][.prec][x|X|o|b]"),
            "{file} expected spec shape in message:\n{err}"
        );
    }

    // `denim fmt` leaves format specs exactly as written.
    let fmt_file = dir.join("fmt_keep.den");
    let fmt_src = "fn main() {\n    n := 42\n    name := \"ada\"\n    print(\"{n:7} {name:-16} 0x{n:08x} {n:X} {n:b}\")\n}\n";
    fs::write(&fmt_file, fmt_src).unwrap();
    let fmt_out = crate::common::denim_cmd()
        .args(["fmt", "--check"])
        .arg(&fmt_file)
        .output()
        .unwrap();
    assert!(
        fmt_out.status.success(),
        "denim fmt --check failed:\n{}",
        String::from_utf8_lossy(&fmt_out.stderr)
    );
}

#[test]
fn with_call_form_and_arena_own_fix_lines_build() {
    let dir = temp_dir("batch1_fix_lines");
    let builds = |name: &str, src: &str| {
        let p = dir.join(name);
        fs::write(&p, src).expect("write fixed case");
        let out = crate::common::denim_cmd()
            .current_dir(&dir)
            .args(["check", name])
            .output()
            .expect("denim check");
        assert!(
            out.status.success(),
            "fix line does not build:\n{src}\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
    };

    // I3: a capability written like a function call gets the `with Kind = value` form.
    let with_src = "use std.mem\nfn main() {\n    arena := mem.Arena.new(64)\n    with alloc(arena) { _ := 1 }\n}\n";
    let i3 = check_err_in(&dir, "i3_call.den", with_src);
    assert!(
        i3.contains("fix │ with Alloc = arena.alloc() { _ := 1 }")
            && !i3.contains("unknown function"),
        "{i3}"
    );
    builds(
        "i3_fixed.den",
        &with_src.replace("with alloc(arena)", "with Alloc = arena.alloc()"),
    );

    // I11: `own` stays in an assignment as it does in a return.
    let own_src = "use std.mem\ntype Ints = distinct [..]int\nfn main() {\n    mut outer := Ints([..]int{0})\n    arena := mem.Arena.new(1024)\n    with Alloc = arena.alloc() {\n        xs := [..]int{1, 2}\n        outer = Ints(own xs)\n    }\n    _ := outer\n}\n";
    let i11 = check_err_in(&dir, "i11_assign.den", own_src);
    assert!(
        i11.contains("fix │ outer = Ints(own xs.clone_in(mem.heap))"),
        "{i11}"
    );
    builds(
        "i11_fixed.den",
        &own_src.replace("Ints(own xs)", "Ints(own xs.clone_in(mem.heap))"),
    );
}

#[test]
fn first_use_generic_sort_by_and_deciding_conv_hints() {
    let dir = temp_dir("first_use_sort_by_and_conv");

    // 1. `[..]int{}` with `mut i := 0; for i < n { o.try_push(i)... }` and `for i in 0..3 { o.push(i) }`
    //    followed by `sort_by` must build and run cleanly.
    let ok_lists = dir.join("lists_sort_by.den");
    fs::write(
        &ok_lists,
        r#"fn from_counter(n: int) -> [..]int {
    mut o := [..]int{}
    mut i := 0
    for i < n {
        o.try_push(i) or _ {
            break
        }
        i += 1
    }
    sort_stable_alloc_by(mut o, (a, b) => a < b)
    return o
}

fn from_range() -> [..]int {
    mut o := [..]int{}
    for i in 0..3 {
        o.push(i)
    }
    sort_stable_alloc_by(mut o, (a, b) => a < b)
    return o
}

fn main() {
    a := from_counter(3)
    b := from_range()
    print("{a.len} {b.len}")
}
"#,
    )
    .unwrap();
    let ok_lists_out = crate::common::denim_cmd()
        .args(["run", ok_lists.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        ok_lists_out.status.success()
            && String::from_utf8_lossy(&ok_lists_out.stdout).trim() == "3 3",
        "expected [..]int{{}} + sort_by to build and run cleanly:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&ok_lists_out.stdout),
        String::from_utf8_lossy(&ok_lists_out.stderr)
    );

    // 2. Undecided `list()` must error and ask for the element type,
    //    and `[..]int{}` in the same shape must emit no `write list()` hint.
    let undecided_err = check_err_in(
        &dir,
        "undecided_list.den",
        "fn f() {\n    mut o := list()\n    o.push(0)\n    _ := o.len\n}\nfn main() { f() }\n",
    );
    assert!(
        undecided_err.contains("`list()` is no longer built in")
            && undecided_err.contains("write the element type: `[..]T{}`"),
        "expected undecided list() error, got:\n{undecided_err}"
    );

    let no_hint_list = dir.join("no_hint_list.den");
    fs::write(
        &no_hint_list,
        "fn f() {\n    mut o := [..]int{}\n    mut i := 0\n    o.push(i)\n    sort_stable_alloc_by(mut o, (a, b) => a < b)\n    _ := o.len\n}\nfn main() { f() }\n",
    )
    .unwrap();
    let no_hint_out = crate::common::denim_cmd()
        .args(["check", no_hint_list.to_str().unwrap()])
        .output()
        .unwrap();
    let no_hint_err = String::from_utf8_lossy(&no_hint_out.stderr);
    assert!(
        no_hint_out.status.success() && !no_hint_err.contains("write `list()`"),
        "must not emit bogus `write list()` hint:\n{no_hint_err}"
    );

    // 3. No hint on the `w64(...)` conversions of an accumulator, which show its width.
    let conv_file = dir.join("acc_w64_hints.den");
    fs::write(
        &conv_file,
        r#"fn explicit_w64_zero(b: u8) -> u64 {
    mut acc := w64(0)
    if b >= '0' {
        acc = w64(10) * acc + w64(b - '0')
    }
    return u64(acc)
}

fn main() {
    print("{explicit_w64_zero('5')}")
}
"#,
    )
    .unwrap();
    let conv_out = crate::common::denim_cmd()
        .args(["check", conv_file.to_str().unwrap()])
        .output()
        .unwrap();
    let conv_err = String::from_utf8_lossy(&conv_out.stderr);
    assert!(
        conv_out.status.success() && !conv_err.contains("hint:"),
        "must not emit conversion hints on explicit w64 accumulators:\n{conv_err}"
    );
}

/// `denim fix` used to turn `Lock.new([2]u8([1, 2]))` into `Lock.new([1, 2])`, a `[2]int`.
#[test]
fn conversion_that_types_a_literal_is_not_redundant() {
    let src = include_str!("../../../../tests/run/m8_conversion_gives_literal_its_type.den");
    let dir = temp_dir("conversion_types_literal");
    let file = dir.join("a.den");
    std::fs::write(&file, src).unwrap();
    let check = crate::common::denim_cmd()
        .args(["check", file.to_str().unwrap()])
        .output()
        .unwrap();
    let err = String::from_utf8_lossy(&check.stderr);
    assert!(
        check.status.success()
            && !err.contains("already has type")
            && !err.contains("not needed here"),
        "{err}"
    );
    let fix = crate::common::denim_cmd()
        .args(["fix", file.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(fix.status.success());
    assert_eq!(std::fs::read_to_string(&file).unwrap(), src);

    std::fs::write(
        &file,
        "fn main() {\n    a := [2]u8([1, 2])\n    b := [2]u8(a)\n    print(\"{b[0]}\")\n}\n",
    )
    .unwrap();
    let real = crate::common::denim_cmd()
        .args(["check", file.to_str().unwrap()])
        .output()
        .unwrap();
    let err = String::from_utf8_lossy(&real.stderr);
    assert!(real.status.success() && !err.contains("hint:"), "{err}");
}

#[test]
fn a_conflict_caused_by_a_drop_at_block_end_is_reported_once_and_says_what_happens() {
    let dir = temp_dir("drop-at-block-end");
    let peek = "\
struct Peek {
    v: []int

    fn drop(mut self) {
        print(self.v[0])
    }
}
";
    let check = |name: &str, body: &str| {
        fs::write(dir.join(name), format!("{peek}\nfn main() {{\n{body}}}\n")).expect("write");
        let out = crate::common::denim_cmd()
            .current_dir(&dir)
            .args(["check", name])
            .output()
            .expect("denim check");
        assert!(!out.status.success());
        String::from_utf8_lossy(&out.stderr).into_owned()
    };

    // The escape error says it all, so the drop at the closing brace adds nothing.
    let once = check(
        "once.den",
        "    ys := [..]int{8}
    mut o := Peek{v: ys[..]}
    zs := [..]int{1}
    o.v = zs[..]
",
    );
    assert!(once.contains("once.den: 1 error"), "{once}");

    // `o` got `zs` through a list, which no escape error names.
    let through_list = check(
        "list.den",
        "    ys := [..]int{8}
    mut l := [..][]int{}
    mut o := Peek{v: ys[..]}
    zs := [..]int{1}
    l.push(zs[..])
    o.v = l[0]
",
    );
    assert!(
        through_list
            .contains("the drop of `o` uses `zs`, which is freed first at the end of the block"),
        "{through_list}"
    );
    assert!(
        !through_list.contains("cannot mutate `zs`"),
        "{through_list}"
    );

    // One change that two records of the same borrow forbid is one error.
    let twice = check(
        "twice.den",
        "    mut xs := [..]int{7}
    mut p := xs[..]
    p = p[0..1]
    xs.push(1)
    print(p[0])
",
    );
    assert!(twice.contains("twice.den: 1 error"), "{twice}");
}

#[test]
fn moving_out_of_a_slot_offers_take_only_where_the_type_has_it() {
    let dir = temp_dir("slot_move_hint");
    let without = check_err_in(
        &dir,
        "generic.den",
        "struct S[T] {\n    slots: [..]T\n\n    fn a(mut self) -> T {\n        out := own self.slots[0]\n        return out\n    }\n}\nfn main() {}\n",
    );
    assert!(
        without.contains("mem.replace") && !without.contains(".take()"),
        "{without}"
    );
    let with = check_err_in(
        &dir,
        "list.den",
        "struct S {\n    slots: [..][..]int\n\n    fn a(mut self) -> [..]int {\n        out := own self.slots[0]\n        return out\n    }\n}\nfn main() {}\n",
    );
    assert!(with.contains("use `.take()`"), "{with}");
}

#[test]
fn a_value_that_cannot_be_cloned_gets_no_clone_fix_at_the_arena_edge() {
    let dir = temp_dir("arena_no_clone");
    let out = check_err_in(
        &dir,
        "limit.den",
        "use std.mem\nfn main() {\n    mut arena := mem.Arena.new(1024)\n    mut out := Option[mem.Limit](None)\n    with Alloc = arena.alloc() {\n        l := mem.Limit.new(64)\n        out = Some(own l)\n    }\n    _ := out\n}\n",
    );
    assert!(
        out.contains("outside the arena block") && !out.contains("clone_in"),
        "{out}"
    );
}

#[test]
fn a_broken_element_rule_names_the_known_value() {
    let dir = temp_dir("elem_rule_known");
    let out = check_err_in(
        &dir,
        "nib.den",
        "type SmallNib = u8 in 0..=15\nfn r() -> u8 { return 200 }\nfn main() {\n    mut xs := [..]SmallNib{1}\n    for mut e in xs { e = r() }\n}\n",
    );
    assert!(out.contains("e == 200"), "{out}");
}

#[test]
fn a_distinct_string_printing_itself_gets_the_string_fix() {
    let dir = temp_dir("distinct_self_fix");
    let out = check_err_in(
        &dir,
        "secret.den",
        "use std.fmt\ntype Secret: fmt.Format = distinct string {\n    fn format(self, mut w: fmt.Writer) {\n        w.write(\"{self}\")\n    }\n}\nfn main() {\n    s := Secret(\"a\")\n    print(\"{s}\")\n}\n",
    );
    assert!(out.contains("fix │ w.write(string(self))"), "{out}");
}

#[test]
fn returning_a_view_of_a_temporary_string_gets_the_clone_fix() {
    let dir = temp_dir("temp_view_clone_fix");
    let out = check_err_in(
        &dir,
        "trim.den",
        "fn f() -> string {\n    b := \"  a  \".clone()\n    return b.trim()\n}\nfn h() -> string {\n    return \"  a  \".clone().trim()\n}\nfn main() {\n    print(f())\n    print(h())\n}\n",
    );
    assert!(
        out.contains("fix │ return b.trim().clone()")
            && out.contains("fix │ return \"  a  \".clone().trim().clone()"),
        "{out}"
    );
}

#[test]
fn own_on_what_for_iterates_is_one_error_with_a_hint_that_builds() {
    let dir = temp_dir("for_own");
    let message = "`for` borrows what it iterates and cannot take `own`";
    let list = check_err_in(
        &dir,
        "list.den",
        "fn main() {\n    mut names := [..]string{\"a\"}\n    mut out := [..]string{}\n    for s in own names {\n        out.push(own s)\n    }\n    print(out.len)\n}\n",
    );
    assert!(
        list.contains(message) && list.contains("1 error\n"),
        "{list}"
    );
    assert!(list.contains("for s in names {"), "{list}");
    assert!(
        list.contains("`s.take()`") && list.contains("`for s := names.pop()`"),
        "{list}"
    );

    let structs = check_err_in(
        &dir,
        "structs.den",
        "struct P {\n    name: string\n}\nfn main() {\n    mut ps := [..]P{P{name: \"a\"}}\n    for p in own ps {\n        print(p.name)\n    }\n}\n",
    );
    assert!(
        structs.contains("`for p := ps.pop()`") && !structs.contains("take()"),
        "{structs}"
    );

    // A temporary, a list that is not `mut`, a map and a user's cursor get no way to move out.
    for (file, source) in [
        (
            "temporary.den",
            "fn main() {\n    for s in own [..]string{\"a\"} {\n        print(s)\n    }\n}\n",
        ),
        (
            "fixed.den",
            "fn main() {\n    names := [..]string{\"a\"}\n    for s in own names {\n        print(s)\n    }\n}\n",
        ),
        (
            "map.den",
            "fn main() {\n    mut m := Map[string, int].new()\n    m.set(\"k\".clone(), 1)\n    for e in own m {\n        print(e.key.len)\n    }\n}\n",
        ),
        (
            "cursor.den",
            "struct Bag {\n    n: int\n\n    fn start(own self) -> Cur {\n        return Cur{left: self.n}\n    }\n}\nstruct Cur {\n    left: int\n\n    fn next(mut self) -> Option[int] {\n        if self.left == 0 {\n            return None\n        }\n        self.left -= 1\n        return self.left\n    }\n}\nfn main() {\n    bag := Bag{n: 2}\n    for i in own bag {\n        print(i)\n    }\n}\n",
        ),
    ] {
        let out = check_err_in(&dir, file, source);
        assert!(out.contains(message) && out.contains("1 error\n"), "{out}");
        assert!(!out.contains("move the elements out"), "{out}");
    }
}

/// Runs `check --short` on `source` and returns the messages as `line:column: message`.
fn short_errors(name: &str, source: &str) -> Vec<String> {
    let dir = temp_dir(name);
    fs::write(dir.join("main.den"), source).expect("write main.den");
    let out = crate::common::denim_cmd()
        .current_dir(dir.path())
        .args(["check", "--short", "main.den"])
        .output()
        .expect("denim check");
    assert!(!out.status.success(), "expected failure for:\n{source}");
    String::from_utf8_lossy(&out.stderr)
        .lines()
        .filter_map(|line| line.strip_prefix("main.den:"))
        .map(ToString::to_string)
        .collect()
}

#[test]
fn a_syntax_error_leaves_the_other_functions_checked() {
    let other = "fn t() -> int {\n    return \"s\"\n}\n";
    let index = "fn at(xs: []int) -> int {\n    xs[0] = 1\n    return 0\n}\n";
    let errors = short_errors(
        "syntax-others",
        &format!("fn a() {{\n    x := foo(\n}}\n{other}{index}fn main() {{\n    a()\n}}\n"),
    );
    assert_eq!(errors.len(), 3, "{errors:?}");
    assert!(
        errors[0].starts_with("3:1: expected an expression"),
        "{errors:?}"
    );
    assert!(errors[1].starts_with("5:12: expected `int`"), "{errors:?}");
    assert!(errors[2].starts_with("8:"), "{errors:?}");

    // A declaration left open is the one blamed for the error on the next one.
    let errors = short_errors(
        "syntax-open",
        &format!("fn a() {{\n    x := 1\n\n{other}fn main() {{\n    a()\n}}\n"),
    );
    assert_eq!(errors.len(), 2, "{errors:?}");
    assert!(errors[1].starts_with("5:12: expected `int`"), "{errors:?}");
}

/// Each of these uses something that the syntax error makes unreadable, directly or
/// through another function, so the only other error left is the one in `t`.
#[test]
fn errors_that_follow_from_a_syntax_error_are_left_out() {
    let other = "fn t() -> int {\n    return \"s\"\n}\n";
    let cases = [
        // The error set of `g` comes from the body of `f`, and `h` switches on it.
        "enum E {\n    A\n    B\n}\nfn f() -> Result[int, _] {\n    x := (\n    return Err(E.A)\n}\nfn g() -> Result[int, _] {\n    v := f()?\n    return Ok(v)\n}\nfn h() {\n    switch g() {\n    case Ok(v):\n        print(\"{v}\")\n    case Err(E.A):\n        print(\"a\")\n    }\n}\nfn main() {\n    h()\n}\n",
        "struct P {\n    x int int\n}\nfn make() -> P {\n    return P{x: 1}\n}\nfn main() {\n    p := make()\n    print(\"{p.x}\")\n}\n",
        "const N = = 3\nfn main() {\n    print(\"{N + 1}\")\n}\n",
        "fn name() -> string {\n    return (\n}\nfn main() {\n    print(\"{name()}\")\n}\n",
    ];
    for (i, case) in cases.iter().enumerate() {
        let source = format!("{other}const KEPT = 1\n{case}");
        let errors = short_errors("syntax-follow-on", &source);
        let type_errors: Vec<&String> = errors
            .iter()
            .filter(|e| e.starts_with("2:12: expected `int`"))
            .collect();
        assert_eq!(type_errors.len(), 1, "case {i}: {errors:?}");
        assert_eq!(errors.len(), 2, "case {i}: {errors:?}");
    }
}

/// When the syntax error is where a declaration gets its name, the name may be misread,
/// so nothing else is reported.
#[test]
fn a_syntax_error_in_a_header_leaves_only_the_syntax_errors() {
    let other = "fn t() -> int {\n    return \"s\"\n}\n";
    let cases = [
        "use std..fs\nfn a(f: Fs) {\n    x := fs.read(\"a\", mut f)\n}\n",
        "fnn helper() -> int {\n    return 1\n}\nfn b() -> int {\n    return helper()\n}\n",
        "strcut Foo {\n    n: int\n}\nfn b(f: Foo) -> int {\n    return f.n\n}\n",
        "fn pass,_through(n: int) -> int {\n    return n\n}\nfn b() -> int {\n    return pass_through(1)\n}\n",
    ];
    for (i, case) in cases.iter().enumerate() {
        let source = format!("{other}{case}fn main() {{\n}}\n");
        let errors = short_errors("syntax-header", &source);
        assert_eq!(errors.len(), 1, "case {i}: {errors:?}");
    }
}
