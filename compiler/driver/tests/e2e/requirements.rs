//! Requirements enforced at function boundaries: function values, struct boundaries, loop pre-scan, `with mut` aliasing.

use crate::common::temp_dir;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn compile_with_sanitizers(target: &Path, dir: &Path, name: &str) -> (PathBuf, String) {
    let proto = env!("CARGO_BIN_EXE_proto");
    let c_path = dir.join(format!("{name}.c"));
    let plain_bin = dir.join(format!("{name}.plain"));
    let build = Command::new(proto)
        .args([
            "build",
            target.to_str().unwrap(),
            "--emit-c",
            c_path.to_str().unwrap(),
            "-o",
            plain_bin.to_str().unwrap(),
        ])
        .output()
        .expect("proto build --emit-c");
    assert!(
        build.status.success(),
        "proto build failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );
    let build_stdout = String::from_utf8_lossy(&build.stdout).into_owned();

    let san_bin = dir.join(format!("{name}.san"));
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
    let src = dir.join(format!("{name}.pk"));
    fs::write(&src, code).expect("write test src");
    let (san_bin, build_out) = compile_with_sanitizers(&src, dir, name);
    let out = Command::new(&san_bin).output().expect("run san binary");
    assert_eq!(out.status.code(), Some(1), "expected trap for {name}");
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(
        err.contains(expected_trap) && !err.contains("AddressSanitizer"),
        "{name}: expected `{expected_trap}` without ASan error, got:\n{err}"
    );
    build_out
}

// spec: CNT-04, CNT-02, CHK-09
#[test]
#[allow(clippy::too_many_lines)]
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
        let src = dir.join(format!("{tag}.pk"));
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
    let ok_src = dir.join("ok_direct.pk");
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
    .expect("write ok_direct.pk");
    let (ok_bin, build_line) = compile_with_sanitizers(&ok_src, &dir, "ok_direct");
    assert!(
        build_line.contains("0 run at runtime"),
        "direct call should stay proved:\n{build_line}"
    );
    let ok_run = Command::new(&ok_bin).output().expect("run ok_direct");
    assert!(ok_run.status.success());
    assert_eq!(String::from_utf8_lossy(&ok_run.stdout), "6\n");

    // 3. Parameter value rule and element rule are also enforced through a function value.
    let elem_src = dir.join("elem_val.pk");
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
    .expect("write elem_val.pk");
    let (elem_bin, _) = compile_with_sanitizers(&elem_src, &dir, "elem_val");
    let elem_run = Command::new(&elem_bin).output().expect("run elem_val");
    assert!(
        !elem_run.status.success(),
        "element rule via fn value must trap"
    );
    let elem_err = String::from_utf8_lossy(&elem_run.stderr);
    assert!(
        elem_err.contains("rule failed: elem in 0..=15 (elem = 20)"),
        "unexpected elem rule trap:\n{elem_err}"
    );

    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-04, CHK-09
#[test]
fn f2_cross_package_pub_fn_value_and_recursion_enforce_requirements() {
    let dir = temp_dir("f2");

    // 1. Cross-package `pub fn` taken directly as `helper.get` and returned as a function value.
    let helper_dir = dir.join("helper");
    let app_dir = dir.join("app");
    fs::create_dir_all(&helper_dir).expect("mkdir helper");
    fs::create_dir_all(&app_dir).expect("mkdir app");
    fs::write(
        helper_dir.join("package.toml"),
        "[package]\nname = \"helper\"\nversion = \"0.1.0\"\n",
    )
    .expect("write helper manifest");
    fs::write(
        helper_dir.join("lib.pk"),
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
    .expect("write helper/lib.pk");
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
            app_dir.join("main.pk"),
            format!("use helper\n\nfn main() {{\n    {main_body}\n}}\n"),
        )
        .expect("write app/main.pk");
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
    let rec_src = dir.join("rec.pk");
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
    .expect("write rec.pk");
    let (rec_bin, _) = compile_with_sanitizers(&rec_src, &dir, "rec");
    let rec_run = Command::new(&rec_bin).output().expect("run rec");
    assert!(!rec_run.status.success(), "bad recursive call must trap");
    let rec_err = String::from_utf8_lossy(&rec_run.stderr);
    assert!(
        rec_err.contains("requirement failed: i >= 0 (i = -8)"),
        "expected recursive requirement trap, got:\n{rec_err}"
    );

    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-06, CHK-09
#[test]
fn f6_broken_struct_never_reads_oob_and_checks_at_every_boundary() {
    let dir = temp_dir("f6-win");

    // 1. Direct read after breaking `self.n`: bounds check kept, traps without OOB read.
    let build_direct = assert_san_traps(
        &dir,
        "win_direct",
        "\
use std.os
pub struct Win { pub n: int in 0..=3 }
impl Win {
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
pub struct Win { pub n: int in 0..=3 }
impl Win {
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
pub struct Win { pub n: int in 0..=3 }
fn get(w: Win, xs: [4]int) -> int { return xs[w.n] }
impl Win {
    pub fn bad(mut self, xs: [4]int, bad_n: int) -> int {
        self.n = bad_n
        v := get(self, xs)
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

    // 4. Storing a broken local struct: constant rejected statically; runtime traps naming rule.
    let store_static = dir.join("win_store_static.pk");
    fs::write(
        &store_static,
        "pub struct Win { pub n: int in 0..=3 }\nfn main() { mut w := Win{ n: 0 }\n w.n = 1000\n w2 := w\n print(\"{w2.n}\") }\n",
    )
    .expect("write win_store_static.pk");
    let chk = Command::new(env!("CARGO_BIN_EXE_proto"))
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

    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-06, CHK-09
#[test]
#[allow(clippy::too_many_lines)]
fn f6_range_shift_bag_push_and_list_ref_immediate_writes() {
    let dir = temp_dir("f6-ops");

    // 1. Range.shift, field helper fix_pair(mut self.lo, mut self.hi), and Bag.push_one succeed;
    //    leaving Bag broken on a private `mut self` method exit traps naming the invariant.
    let ok_src = dir.join("range_bag.pk");
    fs::write(
        &ok_src,
        "\
use std.os
pub struct Range {
    pub lo: int
    pub hi: int >= lo
}
fn fix_pair(mut a: int, mut b: int) {
    if a > b {
        t := a
        a = b
        b = t
    }
}
impl Range {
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
pub struct Bag {
    items: [..]int
    count: int
    assert(count == items.len)
}
impl Bag {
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
    .expect("write range_bag.pk");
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
    assert_eq!(bad.status.code(), Some(1));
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
    r.n = os.args().len * 5
    r.n = 0
    print(\"{r.n}\")
}
",
        "trap: rule failed: n in 0..=3",
    );

    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-06, CHK-09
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
    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-06, STM-09, CHK-09
#[test]
fn f8_with_mut_container_writes_compile_and_trap_through_alias() {
    let dir = temp_dir("f8-with-mut");

    // 1. Valid writes through `with mut` on array and `[..]` list compile cleanly and print `3`.
    let ok_src = dir.join("with_mut_ok.pk");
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
    .expect("write with_mut_ok.pk");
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

    let _ = fs::remove_dir_all(&dir);
}
