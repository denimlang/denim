//! Requirements enforced at function boundaries: function values, struct boundaries, loop pre-scan, `with mut` aliasing.

use crate::common::{CLANG_SAN_FLAGS, denim_cmd, temp_dir};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn compile_with_sanitizers(target: &Path, dir: &Path, name: &str) -> (PathBuf, String) {
    let c_path = dir.join(format!("{name}.c"));
    let plain_bin = dir.join(format!("{name}.plain"));
    let build = denim_cmd()
        .args([
            "build",
            target.to_str().unwrap(),
            "--emit-c",
            c_path.to_str().unwrap(),
            "-o",
            plain_bin.to_str().unwrap(),
        ])
        .output()
        .expect("denim build --emit-c");
    assert!(
        build.status.success(),
        "denim build failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );
    let build_stdout = String::from_utf8_lossy(&build.stdout).into_owned();

    let san_bin = dir.join(format!("{name}.san"));
    let cc = Command::new("clang")
        .args(CLANG_SAN_FLAGS)
        .args([
            "-O1",
            c_path.to_str().unwrap(),
            "-o",
            san_bin.to_str().unwrap(),
        ])
        .output()
        .expect("clang sanitizer compile");
    assert!(
        cc.status.success(),
        "clang sanitizer build failed:\n{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    (san_bin, build_stdout)
}

fn assert_san_traps(dir: &Path, name: &str, code: &str, expected_trap: &str) -> String {
    let src = dir.join(format!("{name}.den"));
    fs::write(&src, code).expect("write test src");
    let (san_bin, build_out) = compile_with_sanitizers(&src, dir, name);
    let out = Command::new(&san_bin).output().expect("run san binary");
    assert_eq!(out.status.code(), Some(70), "expected trap for {name}");
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(
        err.contains(expected_trap) && !err.contains("AddressSanitizer"),
        "{name}: expected `{expected_trap}` without ASan error, got:\n{err}"
    );
    build_out
}

#[test]
fn f1_function_value_closure_and_struct_field_enforce_requirements() {
    let dir = temp_dir("f1");

    // 1. Function value passed directly, via closure, and via struct field: all trap on bad index
    //    and succeed on valid index, under ASan/UBSan.
    let cases = [
        ("direct_val", "print(\"{call(get, [1, 2, 3], 1000)}\")"),
        (
            "closure_cap",
            "f := get\n    cb := () => f([1, 2, 3], 1000)\n    print(\"{cb()}\")",
        ),
        (
            "closure_arg",
            "apply := (f: fn([]int, int) -> int) => f([1, 2, 3], 1000)\n    print(\"{apply(get)}\")",
        ),
        (
            "struct_field",
            "h := Holder{ f: get }\n    print(\"{h.f([1, 2, 3], 1000)}\")",
        ),
    ];

    for (tag, body) in cases {
        let src = dir.join(format!("{tag}.den"));
        fs::write(
            &src,
            format!(
                "\
struct Holder {{
    f: fn([]int, int) -> int
}}

fn get(xs: []int, i: int) -> int {{
    assert(i >= 0 && i < xs.len)
    return xs[i]
}}

fn call(f: fn([]int, int) -> int, xs: []int, i: int) -> int {{
    return f(xs, i)
}}

fn main() {{
    {body}
}}
"
            ),
        )
        .expect("write src");
        let (san_bin, _) = compile_with_sanitizers(&src, &dir, tag);
        let run = Command::new(&san_bin).output().expect("run");
        assert!(!run.status.success(), "{tag} should trap on bad index");
        let stderr = String::from_utf8_lossy(&run.stderr);
        assert!(
            stderr.contains("requirement failed: i < xs.len (i = 1000, xs.len = 3)"),
            "{tag}: expected requirement trap, got:\n{stderr}"
        );
    }

    // 2. Valid call via function value succeeds; direct call stays proved with zero runtime checks.
    let ok_src = dir.join("ok_direct.den");
    fs::write(
        &ok_src,
        "\
fn get(xs: []int, i: int) -> int {
    assert(i >= 0 && i < xs.len)
    return xs[i]
}

fn main() {
    print(\"{get([4, 5, 6], 2)}\")
}
",
    )
    .expect("write ok_direct.den");
    let (ok_bin, build_line) = compile_with_sanitizers(&ok_src, &dir, "ok_direct");
    assert!(
        build_line.contains("0 run at runtime"),
        "direct call should stay proved:\n{build_line}"
    );
    let ok_run = Command::new(&ok_bin).output().expect("run ok_direct");
    assert!(ok_run.status.success());
    assert_eq!(String::from_utf8_lossy(&ok_run.stdout), "6\n");

    // 3. Parameter value rule and element rule are also enforced through a function value.
    let elem_src = dir.join("elem_val.den");
    fs::write(
        &elem_src,
        "\
type CodeLen = u8 in 0..=15

fn first_len(xs: []CodeLen) -> u8 {
    assert(xs.len > 0)
    return xs[0]
}

fn invoke(f: fn([]u8) -> u8, xs: []u8) -> u8 {
    return f(xs)
}

fn main() {
    bad := [u8(20)]
    print(\"{invoke(first_len, bad)}\")
}
",
    )
    .expect("write elem_val.den");
    let (elem_bin, _) = compile_with_sanitizers(&elem_src, &dir, "elem_val");
    let elem_run = Command::new(&elem_bin).output().expect("run elem_val");
    assert!(
        !elem_run.status.success(),
        "element rule via fn value must trap"
    );
    let elem_err = String::from_utf8_lossy(&elem_run.stderr);
    assert!(
        elem_err.contains("rule failed: CodeLen in 0..=15 (elem = 20)"),
        "unexpected elem rule trap:\n{elem_err}"
    );
}

#[test]
fn f2_cross_package_pub_fn_value_and_recursion_enforce_requirements() {
    let dir = temp_dir("f2");

    // 1. Cross-package `pub fn` taken directly as `helper.get` and returned as a function value.
    let helper_dir = dir.join("helper");
    let app_dir = dir.join("app");
    fs::create_dir_all(helper_dir.join("src")).expect("mkdir helper/src");
    fs::create_dir_all(app_dir.join("src")).expect("mkdir app/src");
    fs::write(
        helper_dir.join("package.toml"),
        "[package]\nname = \"helper\"\nversion = \"0.1.0\"\n",
    )
    .expect("write helper manifest");
    fs::write(
        helper_dir.join("src/lib.den"),
        "\
pub fn get(xs: []int, i: int) -> int {
    assert(i >= 0 && i < xs.len)
    return xs[i]
}

pub fn make_getter() -> fn([]int, int) -> int {
    return get
}
",
    )
    .expect("write helper/lib.den");
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n\n[deps]\nhelper = { path = \"../helper\" }\n",
    )
    .expect("write app manifest");

    for (tag, main_body) in [
        (
            "pkg_direct_val",
            "f := helper.get\n    print(\"{f([1, 2, 3], 99)}\")",
        ),
        (
            "pkg_returned_val",
            "f := helper.make_getter()\n    print(\"{f([1, 2, 3], 99)}\")",
        ),
    ] {
        fs::write(
            app_dir.join("src/main.den"),
            format!("use helper\n\nfn main() {{\n    {main_body}\n}}\n"),
        )
        .expect("write app/main.den");
        let (san_bin, _) = compile_with_sanitizers(&app_dir, &dir, tag);
        let run = Command::new(&san_bin).output().expect("run pkg test");
        assert!(!run.status.success(), "{tag} must trap");
        let stderr = String::from_utf8_lossy(&run.stderr);
        assert!(
            stderr.contains("requirement failed: i < xs.len (i = 99, xs.len = 3)"),
            "{tag}: expected requirement trap, got:\n{stderr}"
        );
    }

    // 2. Direct recursion and mutual recursion enforce call-site requirements on every step.
    let rec_src = dir.join("rec.den");
    fs::write(
        &rec_src,
        "\
fn step_a(xs: []int, i: int) -> int {
    assert(i >= 0 && i < xs.len)
    if i == 0 { return xs[0] }
    return step_b(xs, i - 10)
}

fn step_b(xs: []int, i: int) -> int {
    assert(i >= 0 && i < xs.len)
    return step_a(xs, i)
}

fn main() {
    print(\"{step_a([10, 20, 30], 2)}\")
}
",
    )
    .expect("write rec.den");
    let (rec_bin, _) = compile_with_sanitizers(&rec_src, &dir, "rec");
    let rec_run = Command::new(&rec_bin).output().expect("run rec");
    assert!(!rec_run.status.success(), "bad recursive call must trap");
    let rec_err = String::from_utf8_lossy(&rec_run.stderr);
    assert!(
        rec_err.contains("requirement failed: i >= 0 (i = -8)"),
        "expected recursive requirement trap, got:\n{rec_err}"
    );
}

#[test]
fn f6_broken_struct_never_reads_oob_and_checks_at_every_boundary() {
    let dir = temp_dir("f6-win");

    // 1. Direct read after breaking `self.n`: bounds check kept, traps without OOB read.
    let build_direct = assert_san_traps(
        &dir,
        "win_direct",
        "\
use std.os
pub struct Win {
    pub n: int in 0..=3

    pub fn bad(mut self, xs: [4]int, bad_n: int) -> int {
        self.n = bad_n
        v := xs[self.n]
        self.n = 0
        return v
    }
}
fn main() {
    mut w := Win{ n: 0 }
    print(\"{w.bad([10, 20, 30, 40], 1000 + os.args().len)}\")
}
",
        "index 1001 is out of bounds for length 4",
    );
    assert!(!build_direct.contains("0 run at runtime"), "{build_direct}");

    // 2. Method call `self.peek(xs)` while broken: traps naming the struct rule.
    assert_san_traps(
        &dir,
        "win_method",
        "\
use std.os
pub struct Win {
    pub n: int in 0..=3

    fn peek(self, xs: [4]int) -> int { return xs[self.n] }
    pub fn bad(mut self, xs: [4]int, bad_n: int) -> int {
        self.n = bad_n
        v := self.peek(xs)
        self.n = 0
        return v
    }
}
fn main() {
    mut w := Win{ n: 0 }
    print(\"{w.bad([10, 20, 30, 40], 1000 + os.args().len)}\")
}
",
        "trap: rule failed: n in 0..=3",
    );

    // 3. Free function `get(self, xs)` while broken: traps naming the struct rule.
    assert_san_traps(
        &dir,
        "win_free",
        "\
use std.os
pub struct Win {
    pub n: int in 0..=3

    pub fn bad(mut self, xs: [4]int, bad_n: int) -> int {
        self.n = bad_n
        v := get(self, xs)
        self.n = 0
        return v
    }
}
fn get(w: Win, xs: [4]int) -> int { return xs[w.n] }
fn main() {
    mut w := Win{ n: 0 }
    print(\"{w.bad([10, 20, 30, 40], 1000 + os.args().len)}\")
}
",
        "trap: rule failed: n in 0..=3",
    );

    // 4. Storing a broken local struct: constant rejected statically; runtime traps naming rule.
    let store_static = dir.join("win_store_static.den");
    fs::write(
        &store_static,
        "pub struct Win { pub n: int in 0..=3 }\nfn main() { mut w := Win{ n: 0 }\n w.n = 1000\n w2 := w\n print(\"{w2.n}\") }\n",
    )
    .expect("write win_store_static.den");
    let chk = crate::common::denim_cmd()
        .args(["check", store_static.to_str().unwrap()])
        .output()
        .expect("check win_store_static");
    assert!(!chk.status.success());
    assert!(String::from_utf8_lossy(&chk.stderr).contains("value violates rule on `Win`"));

    assert_san_traps(
        &dir,
        "win_store",
        "\
use std.os
pub struct Win { pub n: int in 0..=3 }
fn main() {
    mut w := Win{ n: 0 }
    w.n = os.args().len * 5
    w2 := w
    w.n = 0
    print(\"{w2.n}\")
}
",
        "trap: rule failed: n in 0..=3",
    );
}

#[test]
fn f6_range_shift_bag_push_and_list_ref_immediate_writes() {
    let dir = temp_dir("f6-ops");

    // 1. Range.shift, field helper fix_pair(mut self.lo, mut self.hi), and Bag.push_one succeed;
    //    leaving Bag broken on a private `mut self` method exit traps naming the invariant.
    let ok_src = dir.join("range_bag.den");
    fs::write(
        &ok_src,
        "\
use std.os
pub struct Range {
    pub lo: int
    pub hi: int >= lo

    pub fn shift(mut self, d: int) {
        self.lo += d
        self.hi += d
    }
    pub fn set_unordered(mut self, a: int, b: int) {
        self.lo = a
        self.hi = b
        fix_pair(mut self.lo, mut self.hi)
    }
}
fn fix_pair(mut a: int, mut b: int) {
    if a > b {
        t := a
        a = b
        b = t
    }
}
pub struct Bag {
    items: [..]int
    count: int
    assert(count == items.len)

    pub fn push_one(mut self, x: int) {
        self.items.push(x)
        self.count += 1
    }
    fn break_if(mut self, do_break: bool) {
        self.items.push(99)
        if !do_break { self.count += 1 }
    }
}
fn main() {
    mut r := Range{ lo: 2, hi: 5 }
    r.shift(10)
    r.shift(-3)
    r.set_unordered(30, 20)
    mut b := Bag{ items: [..]int{}, count: 0 }
    b.push_one(7)
    b.break_if(os.args().len > 1)
    print(\"{r.lo}..{r.hi},{b.count}\")
}
",
    )
    .expect("write range_bag.den");
    let (san_ok, _) = compile_with_sanitizers(&ok_src, &dir, "range_bag");
    let good = Command::new(&san_ok).output().expect("run range_bag ok");
    assert!(
        good.status.success(),
        "{}",
        String::from_utf8_lossy(&good.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&good.stdout), "20..30,2\n");

    let bad = Command::new(&san_ok)
        .arg("break")
        .output()
        .expect("run range_bag bad");
    assert_eq!(bad.status.code(), Some(70));
    assert!(String::from_utf8_lossy(&bad.stderr).contains("trap: rule failed: count == items.len"));

    // 2. Writing into a list element or `ref` traps immediately naming the rule.
    assert_san_traps(
        &dir,
        "list_write",
        "\
use std.os
pub struct Win { pub n: int in 0..=3 }
fn main() {
    mut ws := [..]Win{}
    ws.push(Win{ n: 1 })
    ws[0].n = os.args().len * 5
    ws[0].n = 0
    print(\"{ws[0].n}\")
}
",
        "trap: rule failed: n in 0..=3",
    );
    assert_san_traps(
        &dir,
        "ref_write",
        "\
use std.os
pub struct Win { pub n: int in 0..=3 }
fn main() {
    mut r := ref Win{ n: 1 }
    with mut s := r.clone_mut() {
        s.n = os.args().len * 5
    }
    print(\"{r.n}\")
}
",
        "trap: rule failed: n in 0..=3",
    );
}

#[test]
fn f7_loop_prescan_catches_nested_writes_and_traps_at_second_peek() {
    let dir = temp_dir("f7-loop");
    let prelude = "\
use std.os
pub struct Win { pub n: int in 0..=3 }
fn peek(w: Win, xs: [4]int) -> int { return xs[w.n] }
fn big() -> int { return os.args().len * 1000 }
fn setn(mut a: int) -> int {
    a = big()
    return 0
}
fn maybe() -> Option[int] { return None }
";
    let cases = [
        (
            "expr_mut_arg",
            "for _ in 0..2 {\n        s += peek(w, xs)\n        s += setn(mut w.n)\n    }",
        ),
        (
            "if_cond_mut_arg",
            "for _ in 0..2 {\n        s += peek(w, xs)\n        if setn(mut w.n) > 5 {\n            s += 1\n        }\n    }",
        ),
        (
            "or_block_assign",
            "for _ in 0..2 {\n        s += peek(w, xs)\n        k := maybe() or {\n            w.n = big()\n            continue\n        }\n        s += k\n    }",
        ),
    ];
    for (name, loop_code) in cases {
        let code = format!(
            "{prelude}fn main() {{\n    mut w := Win{{ n: 1 }}\n    xs := [1, 2, 3, 4]\n    mut s := 0\n    {loop_code}\n    print(\"{{s}}\")\n}}\n"
        );
        assert_san_traps(&dir, name, &code, "trap: rule failed: n in 0..=3");
    }
}

#[test]
fn f8_with_mut_container_writes_compile_and_trap_through_alias() {
    let dir = temp_dir("f8-with-mut");

    // 1. Valid writes through `with mut` on array and `[..]` list compile cleanly and print `3`.
    let ok_src = dir.join("with_mut_ok.den");
    fs::write(
        &ok_src,
        "\
pub struct Win { pub n: int in 0..=3 }
fn main() {
    mut arr := [Win{ n: 1 }, Win{ n: 2 }]
    with mut p := arr[1] {
        p.n = 3
    }
    mut ws := [..]Win{}
    ws.push(Win{ n: 1 })
    ws.push(Win{ n: 2 })
    with mut q := ws[1] {
        q.n = 3
    }
    print(\"{arr[1].n},{ws[1].n}\")
}
",
    )
    .expect("write with_mut_ok.den");
    let (san_ok, _) = compile_with_sanitizers(&ok_src, &dir, "with_mut_ok");
    let out = Command::new(&san_ok).output().expect("run with_mut_ok");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout), "3,3\n");

    // 2. Invalid writes `p.n = big()` through array and list `with mut` trap immediately at write.
    assert_san_traps(
        &dir,
        "with_mut_arr_trap",
        "\
use std.os
pub struct Win { pub n: int in 0..=3 }
fn big() -> int { return os.args().len * 1000 }
fn main() {
    mut arr := [Win{ n: 1 }, Win{ n: 2 }]
    with mut p := arr[1] {
        p.n = big()
        p.n = 0
    }
    print(\"{arr[1].n}\")
}
",
        "trap: rule failed: n in 0..=3",
    );
    assert_san_traps(
        &dir,
        "with_mut_list_trap",
        "\
use std.os
pub struct Win { pub n: int in 0..=3 }
fn big() -> int { return os.args().len * 1000 }
fn main() {
    mut ws := [..]Win{}
    ws.push(Win{ n: 1 })
    ws.push(Win{ n: 2 })
    with mut q := ws[1] {
        q.n = big()
        q.n = 0
    }
    print(\"{ws[1].n}\")
}
",
        "trap: rule failed: n in 0..=3",
    );
}

#[test]
fn private_fn_infers_requirements_proves_chain_and_recursion() {
    let dir = temp_dir("priv_infer_reqs");

    // 1. Direct call `at(b, off)` in bounds proves under `unproved = "error"` with no `assert`.
    let pkg_direct = dir.join("direct");
    fs::create_dir_all(pkg_direct.join("src")).expect("mkdir direct/src");
    fs::write(
        pkg_direct.join("package.toml"),
        "[package]\nname = \"direct\"\nversion = \"0.1.0\"\n[checks]\nunproved = \"error\"\n",
    )
    .expect("write package.toml");
    let direct_src = pkg_direct.join("src/main.den");
    fs::write(
        &direct_src,
        "\
fn at(b: []u8, off: int) -> u8 {
    return b[off]
}
fn main() {
    data := [u8(10), u8(20), u8(30)]
    v := at(data, 1)
    print(\"{v}\")
}
",
    )
    .expect("write direct/main.den");
    let out = denim_cmd()
        .args(["check", pkg_direct.to_str().unwrap()])
        .output()
        .expect("denim check direct");
    assert!(
        out.status.success(),
        "direct inferred req should prove:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );

    // 2. Two-deep chain (`outer -> mid -> at`) proves under `unproved = "error"`.
    let pkg_chain = dir.join("chain");
    fs::create_dir_all(pkg_chain.join("src")).expect("mkdir chain/src");
    fs::write(
        pkg_chain.join("package.toml"),
        "[package]\nname = \"chain\"\nversion = \"0.1.0\"\n[checks]\nunproved = \"error\"\n",
    )
    .expect("write package.toml");
    let chain_src = pkg_chain.join("src/main.den");
    fs::write(
        &chain_src,
        "\
fn at(b: []u8, off: int) -> u8 {
    return b[off]
}
fn mid(b: []u8, i: int) -> u8 {
    return at(b, i)
}
fn outer(b: []u8, k: int) -> u8 {
    return mid(b, k)
}
fn main() {
    data := [u8(1), u8(2), u8(3), u8(4)]
    v := outer(data, 2)
    print(\"{v}\")
}
",
    )
    .expect("write chain/main.den");
    let out = denim_cmd()
        .args(["check", pkg_chain.to_str().unwrap()])
        .output()
        .expect("denim check chain");
    assert!(
        out.status.success(),
        "two-deep chain should prove:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn private_fn_recursion_and_pub_branch_fix() {
    let dir = temp_dir("priv_infer_rec_pub");

    // 3. Unguarded recursive `walk(b, i + 1)` compiles and keeps its check at the call.
    let rec_src = dir.join("rec.den");
    fs::write(
        &rec_src,
        "\
fn walk(b: []u8, i: int) -> u8 {
    v := b[i]
    if v == 0 { return v }
    return walk(b, i + 1)
}
fn main() {
    data := [u8(1), u8(0), u8(2)]
    v := walk(data, 0)
    print(\"{v}\")
}
",
    )
    .expect("write rec.den");
    let out = denim_cmd()
        .args(["report", rec_src.to_str().unwrap()])
        .output()
        .expect("denim check rec");
    assert!(
        out.status.success(),
        "unguarded recursive walk should compile:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        report.contains(":4:") && report.contains("needed by `walk`"),
        "expected unproved check at recursive call line 4 naming walk, got:\n{report}"
    );

    // 4. `pub fn get(b, off, flag)` gets the in-branch fix, not a top assert.
    let pub_src = dir.join("pub_branch.den");
    fs::write(
        &pub_src,
        "\
pub fn get(b: []u8, off: int, flag: bool) -> u8 {
    if flag { return b[off] }
    return 0
}
fn main() {
    data := [u8(7), u8(8)]
    print(\"{get(data, 99, false)}\")
}
",
    )
    .expect("write pub_branch.den");
    let out = denim_cmd()
        .args(["check", pub_src.to_str().unwrap()])
        .output()
        .expect("denim check pub_branch");
    assert!(
        !out.status.success(),
        "pub fn get with unchecked param should still report missing check"
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("check before use:"),
        "expected in-branch check hint, got:\n{stderr}"
    );
    assert!(
        !stderr.contains("at the top of `get`"),
        "must not suggest adding a top assert for conditional check, got:\n{stderr}"
    );
}

#[test]
fn private_fn_inferred_req_traps_at_caller_and_closure_under_asan() {
    let dir = temp_dir("priv_infer_asan");

    // 1. Out-of-bounds call traps at the caller's line (line 7), naming `at`.
    let oob_src = dir.join("oob_caller_line.den");
    fs::write(
        &oob_src,
        "\
use std.os
fn at(b: []u8, off: int) -> u8 {
    return b[off]
}
fn main() {
    data := [u8(10), u8(20)]
    v := at(data, os.args().len * 5)
    print(\"{v}\")
}
",
    )
    .expect("write oob_caller_line.den");
    let (oob_bin, _) = compile_with_sanitizers(&oob_src, &dir, "oob_caller_line");
    let oob_out = Command::new(&oob_bin)
        .output()
        .expect("run oob_caller_line");
    assert_eq!(oob_out.status.code(), Some(70));
    let oob_err = String::from_utf8_lossy(&oob_out.stderr);
    assert!(
        oob_err.contains("oob_caller_line.den:7")
            && oob_err.contains("needed by at")
            && oob_err.contains("inferred from `b[off]` on line 3")
            && !oob_err.contains("AddressSanitizer"),
        "expected trap at caller line 7 naming at and origin check without ASan error, got:\n{oob_err}"
    );

    // 2. Function reached through a closure / function value checks inferred reqs at entry.
    assert_san_traps(
        &dir,
        "closure_fn_val_entry",
        "\
use std.os
fn at(b: []u8, off: int) -> u8 {
    return b[off]
}
fn apply(f: fn([]u8, int) -> u8, b: []u8, off: int) -> u8 {
    return f(b, off)
}
fn main() {
    data := [u8(10), u8(20)]
    v := apply(at, data, os.args().len * 5)
    print(\"{v}\")
}
",
        "needed by at",
    );

    assert_san_traps(
        &dir,
        "closure_lambda_entry",
        "\
use std.os
fn at(b: []u8, off: int) -> u8 {
    return b[off]
}
fn apply(f: fn([]u8, int) -> u8, b: []u8, off: int) -> u8 {
    return f(b, off)
}
fn main() {
    data := [u8(10), u8(20)]
    cb := (xs: []u8, idx: int) => at(xs, idx)
    v := apply(cb, data, os.args().len * 5)
    print(\"{v}\")
}
",
        "needed by at",
    );
}

#[test]
fn private_fn_inferred_req_order_and_message() {
    let dir = temp_dir("priv_infer_order_msg");

    // 1. Order: `10 / a` appears before `b[off]`, so calling with runtime `a = 0` and bad `off`
    //    must trap on `a != 0` inferred from `10 / a`, not on the index check.
    let order_src = dir.join("order.den");
    fs::write(
        &order_src,
        "\
use std.os
fn f(b: []u8, a: int, off: int) -> int {
    x := 10 / a
    return x + int(b[off])
}
fn main() {
    data := [u8(10), u8(20)]
    a := os.args().len - 1
    off := os.args().len * 5
    v := f(data, a, off)
    print(\"{v}\")
}
",
    )
    .expect("write order.den");
    let (order_bin, _) = compile_with_sanitizers(&order_src, &dir, "order");
    let order_out = Command::new(&order_bin).output().expect("run order");
    assert_eq!(order_out.status.code(), Some(70));
    let order_err = String::from_utf8_lossy(&order_out.stderr);
    assert!(
        order_err.contains("order.den:10")
            && order_err.contains("a != 0")
            && order_err.contains("inferred from `10 / a` on line 3")
            && !order_err.contains("b[off]")
            && !order_err.contains("data.len")
            && !order_err.contains("AddressSanitizer"),
        "expected division requirement trap before index check, got:\n{order_err}"
    );

    // 2. Compile error points at the originating check (`inferred from \`b[off]\` on line 2`),
    //    never saying `requirement declared`.
    let static_src = dir.join("static_oob.den");
    fs::write(
        &static_src,
        "\
fn at(b: []u8, off: int) -> u8 {
    return b[off]
}
fn main() {
    data := [u8(10), u8(20)]
    v := at(data, 10)
    print(\"{v}\")
}
",
    )
    .expect("write static_oob.den");
    let chk = denim_cmd()
        .args(["check", static_src.to_str().unwrap()])
        .output()
        .expect("denim check static_oob");
    assert!(
        !chk.status.success(),
        "constant out-of-bounds call should be rejected"
    );
    let chk_err = String::from_utf8_lossy(&chk.stderr);
    assert!(
        chk_err.contains("inferred from `b[off]` on line 2")
            && !chk_err.contains("requirement declared"),
        "expected inferred-from message without 'requirement declared', got:\n{chk_err}"
    );
}

#[test]
fn private_fn_inferred_req_stops_after_non_terminating_call() {
    let dir = temp_dir("priv_infer_nonterm");

    // 1. Recursive `down` before `b[off]` stops `g` from inferring any requirement:
    //    constant bad `off` with `n = -1` must not be rejected at compile time.
    let down_neg_src = dir.join("down_neg.den");
    fs::write(
        &down_neg_src,
        "\
fn down(n: int) -> int {
    if n == 0 { return 0 }
    return down(n - 1)
}
fn g(b: []u8, n: int, off: int) -> u8 {
    _ := down(n)
    return b[off]
}
fn main() {
    data := [u8(10), u8(20)]
    v := g(data, -1, 99)
    print(\"{v}\")
}
",
    )
    .expect("write down_neg.den");
    let chk = denim_cmd()
        .args(["check", down_neg_src.to_str().unwrap()])
        .output()
        .expect("denim check down_neg");
    assert!(
        chk.status.success(),
        "constant bad off after recursive call must not be rejected at compile time:\n{}",
        String::from_utf8_lossy(&chk.stderr)
    );
    let rep = denim_cmd()
        .args(["report", down_neg_src.to_str().unwrap()])
        .output()
        .expect("denim report down_neg");
    let rep_text = format!(
        "{}{}",
        String::from_utf8_lossy(&rep.stdout),
        String::from_utf8_lossy(&rep.stderr)
    );
    assert!(
        rep_text.contains("b[off]") && !rep_text.contains("needed by `g`"),
        "g must infer no requirement, got report:\n{rep_text}"
    );

    // 2. Calling `g(data, 0, 99)` compiles and traps inside `g` at `b[off]`, not at caller line.
    let down_zero_src = dir.join("down_zero.den");
    fs::write(
        &down_zero_src,
        "\
fn down(n: int) -> int {
    if n == 0 { return 0 }
    return down(n - 1)
}
fn g(b: []u8, n: int, off: int) -> u8 {
    _ := down(n)
    return b[off]
}
fn main() {
    data := [u8(10), u8(20)]
    v := g(data, 0, 99)
    print(\"{v}\")
}
",
    )
    .expect("write down_zero.den");
    let (dz_bin, _) = compile_with_sanitizers(&down_zero_src, &dir, "down_zero");
    let dz_out = Command::new(&dz_bin).output().expect("run down_zero");
    assert_eq!(dz_out.status.code(), Some(70));
    let dz_err = String::from_utf8_lossy(&dz_out.stderr);
    assert!(
        dz_err.contains("down_zero.den:7")
            && dz_err.contains("is out of bounds for length")
            && !dz_err.contains("requirement failed")
            && !dz_err.contains("AddressSanitizer"),
        "expected trap inside g on line 7 without inferred requirement, got:\n{dz_err}"
    );
}

#[test]
fn private_fn_inferred_req_stops_after_transitive_loop_call() {
    let dir = temp_dir("priv_infer_loop_call");
    let loop_call_src = dir.join("loop_call.den");
    fs::write(
        &loop_call_src,
        "\
fn spin(n: int) -> int {
    mut i := 0
    for i < n { i += 1 }
    return i
}
fn wrap_spin(n: int) -> int {
    return spin(n)
}
fn h(b: []u8, n: int, off: int) -> u8 {
    _ := wrap_spin(n)
    return b[off]
}
fn main() {
    data := [u8(10), u8(20)]
    v := h(data, 0, 99)
    print(\"{v}\")
}
",
    )
    .expect("write loop_call.den");
    let (lc_bin, _) = compile_with_sanitizers(&loop_call_src, &dir, "loop_call");
    let lc_out = Command::new(&lc_bin).output().expect("run loop_call");
    assert_eq!(lc_out.status.code(), Some(70));
    let lc_err = String::from_utf8_lossy(&lc_out.stderr);
    assert!(
        lc_err.contains("loop_call.den:11")
            && lc_err.contains("is out of bounds for length")
            && !lc_err.contains("requirement failed")
            && !lc_err.contains("AddressSanitizer"),
        "expected trap inside h on line 11 after transitive loop call, got:\n{lc_err}"
    );
}

#[test]
fn private_fn_inferred_req_blocked_by_staying_check_and_callee() {
    let dir = temp_dir("priv_infer_staying_check");

    let cases = [
        (
            "probe1",
            "\
use std.os
fn f(b: []u8, i: int, off: int) -> int {
    mut k := i
    k = k + 1
    x := 10 / k
    return x + int(b[off])
}
fn main() {
    data := [u8(10), u8(20)]
    v := f(data, 0 - os.args().len, os.args().len * 5)
    print(\"{v}\")
}
",
            "division by zero",
            "requirement failed",
        ),
        (
            "probe2",
            "\
use std.os
fn h(n: int) -> int {
    mut k := n
    k = k + 1
    return 10 / k
}
fn g(b: []u8, n: int, off: int) -> int {
    x := h(n)
    return x + int(b[off])
}
fn main() {
    data := [u8(10), u8(20)]
    v := g(data, 0 - os.args().len, os.args().len * 5)
    print(\"{v}\")
}
",
            "division by zero",
            "requirement failed",
        ),
        (
            "staying_call_req",
            "\
use std.os
fn h(a: int) -> int {
    return 10 / a
}
fn g(b: []u8, n: int, off: int) -> int {
    k := n & 1
    x := h(k)
    return x + int(b[off])
}
fn main() {
    data := [u8(10), u8(20)]
    v := g(data, os.args().len - 1, os.args().len * 5)
    print(\"{v}\")
}
",
            "needed by h",
            "needed by g",
        ),
    ];

    for (name, code, want, forbid) in cases {
        let src = dir.join(format!("{name}.den"));
        fs::write(&src, code).expect("write probe src");
        let (bin, _) = compile_with_sanitizers(&src, &dir, name);
        let out = Command::new(&bin).output().expect("run probe");
        assert_eq!(out.status.code(), Some(70), "{name} must trap");
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            err.contains(want)
                && !err.contains(forbid)
                && !err.contains("out of bounds")
                && !err.contains("AddressSanitizer"),
            "{name}: expected `{want}` without `{forbid}` or OOB/ASan, got:\n{err}"
        );
    }
}

#[test]
fn private_fn_inferred_req_ordering_cached_proof_store() {
    let dir = temp_dir("priv_infer_order_cached");
    let store_dir = dir.join("proof_store");
    let src_path = dir.join("probe2_cached.den");
    fs::write(
        &src_path,
        "\
use std.os
fn h(n: int) -> int {
    mut k := n
    k = k + 1
    return 10 / k
}
fn g(b: []u8, n: int, off: int) -> int {
    x := h(n)
    return x + int(b[off])
}
fn main() {
    data := [u8(10), u8(20)]
    v := g(data, 0 - os.args().len, os.args().len * 5)
    print(\"{v}\")
}
",
    )
    .expect("write probe2_cached.den");

    let denim = env!("CARGO_BIN_EXE_denim");
    for tag in ["cold", "warm"] {
        let c_path = dir.join(format!("{tag}.c"));
        let build = Command::new(denim)
            .env("DENIM_PROOF_STORE_DIR", &store_dir)
            .args([
                "build",
                "--emit-c",
                c_path.to_str().unwrap(),
                src_path.to_str().unwrap(),
                "-o",
                dir.join(format!("{tag}.plain")).to_str().unwrap(),
            ])
            .output()
            .expect("denim build with proof store");
        assert!(
            build.status.success(),
            "{tag} build failed:\n{}",
            String::from_utf8_lossy(&build.stderr)
        );
        if tag == "cold" {
            let cert_count = fs::read_dir(&store_dir)
                .expect("read proof store")
                .flatten()
                .filter(|e| e.path().extension().and_then(|x| x.to_str()) == Some("cert"))
                .count();
            assert!(
                cert_count >= 2,
                "expected cached certs after cold build, got {cert_count}"
            );
        }
        let san_bin = dir.join(format!("{tag}.san"));
        let cc = Command::new("clang")
            .args(CLANG_SAN_FLAGS)
            .args([
                "-O1",
                c_path.to_str().unwrap(),
                "-o",
                san_bin.to_str().unwrap(),
            ])
            .output()
            .expect("clang san compile");
        assert!(
            cc.status.success(),
            "{tag} clang failed:\n{}",
            String::from_utf8_lossy(&cc.stderr)
        );
        let run = Command::new(&san_bin).output().expect("run san binary");
        assert_eq!(run.status.code(), Some(70), "{tag} run must trap");
        let err = String::from_utf8_lossy(&run.stderr);
        assert!(
            err.contains("division by zero")
                && !err.contains("requirement failed")
                && !err.contains("out of bounds")
                && !err.contains("AddressSanitizer"),
            "{tag} run must trap with division by zero, got:\n{err}"
        );
    }

    // Also exercise the cached `need_evidence = true` path via `denim report`.
    let rep = Command::new(denim)
        .env("DENIM_PROOF_STORE_DIR", &store_dir)
        .args(["report", src_path.to_str().unwrap()])
        .output()
        .expect("warm denim report");
    assert!(rep.status.success());
    let rep_text = format!(
        "{}{}",
        String::from_utf8_lossy(&rep.stdout),
        String::from_utf8_lossy(&rep.stderr)
    );
    assert!(
        rep_text.contains("b[off]") && !rep_text.contains("needed by `g`"),
        "warm cached report must keep b[off] inside g, got:\n{rep_text}"
    );
}

#[test]
fn list_len_preserved_across_mut_call_and_recursion() {
    let dir = temp_dir("list_len_ge_old");

    let write_pkg = |name: &str, src: &str| {
        let pkg = dir.join(name);
        fs::create_dir_all(pkg.join("src")).expect("mkdir pkg/src");
        fs::write(
            pkg.join("package.toml"),
            format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\n[checks]\nunproved = \"error\"\n"),
        )
        .expect("write package.toml");
        fs::write(pkg.join("src/main.den"), src).expect("write src/main.den");
        pkg
    };

    // 1. Run + prove: acyclic growth, direct recursive growth, mutual recursive growth
    //    (exercising `<= -1` -> `<= 0` widening relaxation), and `pub fn` with a written promise.
    let ok_pkg = write_pkg(
        "grow_ok",
        "\
fn grow(mut xs: [..]int) {
    xs.push(42)
}

fn grow_rec(mut xs: [..]int, n: int) {
    if n <= 0 {
        return
    }
    xs.push(n)
    grow_rec(mut xs, n - 1)
}

fn grow_a(mut xs: [..]int, n: int) {
    if n <= 0 {
        xs.push(100)
        return
    }
    grow_b(mut xs, n - 1)
}

fn grow_b(mut xs: [..]int, n: int) {
    if n <= 0 {
        return
    }
    grow_a(mut xs, n - 1)
}

pub fn grow_pub(mut xs: [..]int) {
    old := xs.len
    defer assert(xs.len >= old)
    xs.push(7)
}

fn main() {
    mut xs := [..]int{}
    xs.push(10)
    i := xs.len - 1
    grow(mut xs)
    a := xs[i]
    j := xs.len - 1
    grow_rec(mut xs, 3)
    b := xs[j]
    k := xs.len - 1
    grow_a(mut xs, 2)
    c := xs[k]
    m := xs.len - 1
    grow_pub(mut xs)
    d := xs[m]
    print(\"{a},{b},{c},{d},{xs.len}\")
}
",
    );
    let chk = denim_cmd()
        .args(["check", ok_pkg.to_str().unwrap()])
        .output()
        .expect("denim check grow_ok");
    assert!(
        chk.status.success(),
        "grow_ok must prove and certify under unproved = \"error\":\n{}",
        String::from_utf8_lossy(&chk.stderr)
    );
    let run = denim_cmd()
        .args(["run", ok_pkg.to_str().unwrap()])
        .output()
        .expect("denim run grow_ok");
    assert!(
        run.status.success(),
        "grow_ok run failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "10,42,1,100,7");

    // 2. Reject under `unproved = "error"` when a callee may shrink the list.
    let shrink_pkg = write_pkg(
        "shrink_reject",
        "\
fn shrink(mut xs: [..]int) {
    _ := xs.pop()
}

fn main() {
    mut xs := [..]int{}
    xs.push(10)
    i := xs.len - 1
    shrink(mut xs)
    print(\"{xs[i]}\")
}
",
    );
    let shrink_chk = denim_cmd()
        .args(["check", shrink_pkg.to_str().unwrap()])
        .output()
        .expect("denim check shrink_reject");
    assert!(
        !shrink_chk.status.success(),
        "shrinking callee must be rejected under unproved = \"error\""
    );

    // 3. Reject under `unproved = "error"` across a `pub fn` without a written promise.
    let pub_unpromised_pkg = write_pkg(
        "pub_unpromised",
        "\
pub fn grow_pub_no_promise(mut xs: [..]int) {
    xs.push(1)
}

fn main() {
    mut xs := [..]int{}
    xs.push(10)
    i := xs.len - 1
    grow_pub_no_promise(mut xs)
    print(\"{xs[i]}\")
}
",
    );
    let pub_chk = denim_cmd()
        .args(["check", pub_unpromised_pkg.to_str().unwrap()])
        .output()
        .expect("denim check pub_unpromised");
    assert!(
        !pub_chk.status.success(),
        "pub fn without written len >= old promise must not preserve len across call"
    );
}

/// Nobody calls these functions, so without this error a library author would see a clean
/// report: nothing after the contradiction can be reached, and it all counts as proved.
#[test]
fn requirements_no_caller_can_meet_are_an_error_under_every_setting() {
    let dir = temp_dir("impossible_reqs");
    let src = "\
type Percent = int in 0..=100

struct Pair {
    a: int
    b: int
    assert(a < b)

    pub fn same(self) -> int {
        assert(self.a == self.b)
        return 1
    }
}

pub fn both(x: int) -> int {
    assert(x > 5 && x < 3)
    xs := [1, 2]
    return xs[x]
}

pub fn over(x: Percent, y: int > 200) -> int {
    assert(x > y)
    return x
}

pub fn alternatives(x: u8) -> int {
    assert(x > 5 || x == 2)
    assert(x < 1)
    return 1
}

pub fn every_int[T: Int](x: T) -> T {
    assert(x > 5)
    assert(x < 3)
    return x
}

pub fn only_signed[T: Int](x: T) -> T {
    assert(x < 0)
    return x
}

pub fn never() {
    assert(false)
}
";
    for unproved in ["runtime", "error"] {
        let pkg = dir.join(unproved);
        fs::create_dir_all(pkg.join("src")).expect("mkdir src");
        fs::write(
            pkg.join("package.toml"),
            format!(
                "[package]\nname = \"lib\"\nversion = \"0.1.0\"\n[checks]\nunproved = \"{unproved}\"\n"
            ),
        )
        .expect("write package.toml");
        fs::write(pkg.join("src/lib.den"), src).expect("write lib.den");
        // The second run reads the proof store, which must not hide the error.
        for _ in 0..2 {
            let out = denim_cmd()
                .args(["check", pkg.to_str().unwrap()])
                .output()
                .expect("denim check");
            let err = String::from_utf8_lossy(&out.stderr);
            assert!(!out.status.success(), "{unproved}: accepted:\n{err}");
            for line in [
                "requirement `self.a == self.b`",
                "requirement `x > 5 && x < 3`",
                "requirements `x: Percent` and `y: int > 200` and `x > y`",
                "requirements `x > 5 || x == 2` and `x < 1`",
                "requirements `x > 5` and `x < 3`",
            ] {
                assert!(err.contains(line), "{unproved}: no `{line}` in:\n{err}");
            }
            assert_eq!(err.matches("no caller can meet").count(), 5, "{err}");
        }
    }
}
