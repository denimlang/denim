//! End-to-end regression tests for `Ptr[T]` and `MutPtr[T]` soundness, proving, fixing, and diagnostics.

use std::fs;
use std::process::{Command, Output};

use crate::common::{
    CLANG_SAN_FLAGS, build_emit_and_run_san, clang_available, denim_cmd, temp_dir,
};

fn run_strict(name: &str, args: &[&str], source: &str) -> Output {
    let dir = temp_dir(name);
    let file = dir.path().join("main.den");
    fs::write(&file, source).expect("write source");
    let mut cmd = denim_cmd();
    cmd.env("DENIM_STRICT_CERTIFY", "1");
    for a in args {
        cmd.arg(a);
    }
    cmd.arg(&file);
    cmd.output().expect("run denim")
}

#[test]
fn ptr_mutptr_fn_param_enforces_struct_rules_and_cross_rules() {
    let single_rule = "\
struct Idx {
    v: int in 0..=1
}
fn smash(p: MutPtr[int]) {
    *p = 999999
}
fn read_unchecked(idx: Idx, xs: [2]int) -> int {
    return xs[idx.v]
}
fn main() {
    mut idx := Idx{v: 0}
    smash(mut idx.v)
    xs := [10, 20]
    print(read_unchecked(idx, xs))
}
";
    let out = run_strict("ptr_rule_single", &["run"], single_rule);
    assert_eq!(
        out.status.code(),
        Some(70),
        "expected rule trap, got: {out:?}"
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("rule failed: v in 0..=1"),
        "stderr: {stderr}"
    );

    let cross_rule = "\
struct Range {
    lo: int in 0..=50
    hi: int >= lo
}
fn lower(p: MutPtr[int]) {
    *p = 0
}
fn main() {
    mut r := Range{lo: 10, hi: 20}
    lower(mut r.hi)
    print(r.hi)
}
";
    let out2 = run_strict("ptr_rule_cross", &["run"], cross_rule);
    assert_eq!(
        out2.status.code(),
        Some(70),
        "expected cross-rule trap, got: {out2:?}"
    );
    let stderr2 = String::from_utf8_lossy(&out2.stderr);
    assert!(
        stderr2.contains("rule failed: hi >= lo"),
        "stderr: {stderr2}"
    );
}

#[test]
fn ptr_struct_literal_aliasing_rejected() {
    let cases = [
        (
            "ptr_lit_alias_list",
            "\
struct W { a: Ptr[int], b: MutPtr[[..]int] }
fn main() {
    mut xs := list(10, 20)
    mut w := W{a: xs[0], b: mut xs}
    for i in 0..10 {
        w.b.push(i)
    }
    print(*w.a)
}
",
        ),
        (
            "ptr_lit_two_mut",
            "\
struct W { a: MutPtr[int], b: MutPtr[int] }
fn main() {
    mut x := 1
    mut w := W{a: mut x, b: mut x}
    *w.a = 10
    *w.b = 20
    print(x)
}
",
        ),
        (
            "ptr_lit_ptr_and_mut",
            "\
struct W { a: Ptr[int], b: MutPtr[int] }
fn main() {
    mut x := 1
    mut w := W{a: x, b: mut x}
    *w.b = 20
    print(*w.a)
}
",
        ),
    ];
    for (name, src) in cases {
        let out = run_strict(name, &["check"], src);
        assert!(!out.status.success(), "{name} should be rejected");
    }
}

#[test]
fn ptr_closure_capturing_mutptr_holds_mutable_loan() {
    let cases = [
        (
            "ptr_closure_list",
            "\
fn main() {
    mut xs := list(10, 20)
    mp := MutPtr(xs)
    mut f := mut () => {
        mp.push(30)
    }
    p := Ptr(xs[0])
    f()
    print(*p)
}
",
        ),
        (
            "ptr_closure_slice",
            "\
fn main() {
    mut xs := list(10, 20)
    mp := MutPtr(xs)
    mut f := mut () => {
        mp.push(30)
    }
    sl := xs[0..2]
    f()
    print(sl[0])
}
",
        ),
        (
            "ptr_closure_int",
            "\
fn main() {
    mut x := 1
    mp := MutPtr(x)
    mut f := mut () => { *mp = 99 }
    p := Ptr(x)
    f()
    print(*p)
}
",
        ),
    ];
    for (name, src) in cases {
        let out = run_strict(name, &["check"], src);
        assert!(!out.status.success(), "{name} should be rejected");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("while it is mutably borrowed by `f`"),
            "{name}: {stderr}"
        );
    }
}

#[test]
fn ptr_option_mutptr_degrades_on_non_mut_and_tracks_borrows_on_mut() {
    let non_mut = "\
struct Database { count: int }
struct OptTx { db: Option[MutPtr[Database]] }
impl OptTx {
    fn smash(self) {
        if d := self.db {
            d.count = 0
        }
    }
}
fn main() {
    mut db := Database{count: 42}
    tx := OptTx{db: mut db}
    tx.smash()
    print(db.count)
}
";
    let out = run_strict("ptr_opt_non_mut", &["check"], non_mut);
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("Ptr` is read-only"), "stderr: {stderr}");

    let mut_uaf_local = "\
struct Box { xs: [..]int }
struct OptTx { b: Option[MutPtr[Box]] }
fn main() {
    mut b := Box{xs: list(10, 20)}
    mut tx := OptTx{b: mut b}
    if p1 := tx.b {
        elem := Ptr(p1.xs[0])
        if p2 := tx.b {
            p2.xs.push(30)
        }
        print(*elem)
    }
}
";
    let out2 = run_strict("ptr_opt_mut_uaf", &["check"], mut_uaf_local);
    assert!(
        !out2.status.success(),
        "mut OptTx overlapping reborrow must be rejected"
    );

    let mut_uaf_fn = "\
struct Box { xs: [..]int }
struct OptTx { b: Option[MutPtr[Box]] }
fn get_elem(tx: OptTx) -> Option[Ptr[int]] {
    if p := tx.b {
        return p.xs[0]
    }
    return None
}
fn main() {
    mut b := Box{xs: list(10, 20)}
    mut tx := OptTx{b: mut b}
    if e := get_elem(tx) {
        if p := tx.b {
            p.xs.push(30)
        }
        print(*e)
    }
}
";
    let out3 = run_strict("ptr_opt_mut_fn_uaf", &["check"], mut_uaf_fn);
    assert!(
        !out3.status.success(),
        "mut OptTx fn-returned elem must block push"
    );

    let seq_ok = "\
struct Box { xs: [..]int }
struct OptTx { b: Option[MutPtr[Box]] }
fn main() {
    mut b := Box{xs: list(10, 20)}
    mut tx := OptTx{b: mut b}
    if p1 := tx.b {
        p1.xs.push(30)
    }
    if p2 := tx.b {
        p2.xs.push(40)
    }
    print(b.xs.len)
}
";
    let out4 = run_strict("ptr_opt_mut_seq_ok", &["run"], seq_ok);
    assert!(
        out4.status.success(),
        "sequential mut OptTx should succeed: {out4:?}"
    );
    assert_eq!(String::from_utf8_lossy(&out4.stdout).trim(), "4");
}

#[test]
fn ptr_prover_invalidates_addr_taken_and_certifies_cleanly() {
    let stale_fact = "\
fn main() {
    mut i := 0
    xs := [10, 20]
    p := MutPtr(i)
    *p = 999
    print(xs[i])
}
";
    let out = run_strict("ptr_prover_stale", &["run"], stale_fact);
    assert_eq!(
        out.status.code(),
        Some(70),
        "expected OOB trap, got: {out:?}"
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("out of bounds"), "stderr: {stderr}");

    let two_mutptr = "\
fn main() {
    mut a := list(1, 2, 3)
    mut b := list(10, 20, 30)
    pa := MutPtr(a[0])
    pb := MutPtr(b[1])
    *pa = *pb
    print(a[0])
}
";
    let out2 = run_strict("ptr_prover_two_mutptr", &["run"], two_mutptr);
    assert!(out2.status.success(), "strict certify failed: {out2:?}");
    assert_eq!(String::from_utf8_lossy(&out2.stdout).trim(), "20");
}

#[test]
fn ptr_fix_does_not_rewrite_mutptr_in_return_or_assign_rhs() {
    let src = "\
struct Box { p: MutPtr[int] }
fn take(p: MutPtr[int]) { *p = 7 }
fn ret_mp(mut x: int) -> MutPtr[int] {
    return MutPtr(x)
}
fn ret_opt_mp(mut x: int) -> Option[MutPtr[int]] {
    return MutPtr(x)
}
fn main() {
    mut a := 1
    mut b := 2
    mut bx := Box{p: MutPtr(a)}
    bx.p = MutPtr(b)
    *bx.p = 9
    take(MutPtr(a))
    p := ret_mp(mut a)
    *p = 11
    if q := ret_opt_mp(mut b) {
        *q = 12
    }
    print(a)
    print(b)
}
";
    let dir = temp_dir("ptr_fix_safe");
    let file = dir.path().join("main.den");
    fs::write(&file, src).expect("write source");
    let fix_out = denim_cmd().arg("fix").arg(&file).output().expect("run fix");
    assert!(fix_out.status.success(), "fix failed: {fix_out:?}");

    let fixed = fs::read_to_string(&file).expect("read fixed");
    assert!(
        fixed.contains("return MutPtr(x)"),
        "return MutPtr should remain valid: {fixed}"
    );
    assert!(
        fixed.contains("bx.p = MutPtr(b)"),
        "assign RHS MutPtr should remain valid: {fixed}"
    );
    assert!(
        fixed.contains("Box{p: mut a}"),
        "struct field MutPtr should fix to mut a: {fixed}"
    );
    assert!(
        fixed.contains("take(mut a)"),
        "call arg MutPtr should fix to mut a: {fixed}"
    );

    let run_out = denim_cmd()
        .env("DENIM_STRICT_CERTIFY", "1")
        .arg("run")
        .arg(&file)
        .output()
        .expect("run fixed");
    assert!(
        run_out.status.success(),
        "fixed program failed to run: {run_out:?}"
    );
    assert_eq!(String::from_utf8_lossy(&run_out.stdout).trim(), "11\n12");
}

#[test]
fn ptr_some_mutptr_in_return_and_assign_list_push_generic_and_same() {
    let some_ret = "\
fn f(mut x: int) -> Option[MutPtr[int]] {
    return Some(MutPtr(x))
}
fn main() {
    mut n := 1
    if p := f(mut n) { *p = 2 }
    print(n)
}
";
    let out = run_strict("ptr_some_mutptr_ret", &["run"], some_ret);
    assert!(
        out.status.success(),
        "Some(MutPtr(x)) return failed: {out:?}"
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "2");

    let list_push_ok = "\
fn main() {
    x := 1
    y := 2
    mut ps := list(Ptr(y))
    p := Ptr(x)
    ps.push(p)
    ps.push(Ptr(x))
    ps.push(x)
    print(*ps[0])
    print(*ps[1])
    print(*ps[2])
    print(*ps[3])
}
";
    let out2 = run_strict("ptr_list_push_ok", &["run"], list_push_ok);
    assert!(out2.status.success(), "list push Ptr failed: {out2:?}");
    assert_eq!(String::from_utf8_lossy(&out2.stdout).trim(), "2\n1\n1\n1");

    let list_push_borrow_err = "\
fn main() {
    mut x := 1
    y := 2
    mut ps := list(Ptr(y))
    p := Ptr(x)
    ps.push(p)
    x = 99
    print(*ps[1])
}
";
    let out3 = run_strict("ptr_list_push_borrow_err", &["check"], list_push_borrow_err);
    assert!(!out3.status.success());
    let stderr3 = String::from_utf8_lossy(&out3.stderr);
    assert!(
        stderr3.contains("cannot mutate `x` while it is borrowed by `ps`"),
        "stderr: {stderr3}"
    );

    let generic_wrap = "\
struct Wrap[T] { p: Ptr[T] }
struct MutWrap[T] { p: MutPtr[T] }
fn read_wrap[T](w: Wrap[T]) -> Ptr[T] {
    return w.p
}
fn main() {
    mut x := 77
    w := Wrap[int]{p: x}
    p := read_wrap[int](w)
    print(*p)
    mut mw := MutWrap[int]{p: mut x}
    *mw.p = 88
    print(x)
}
";
    let out4 = run_strict("ptr_generic_wrap", &["run"], generic_wrap);
    assert!(out4.status.success(), "generic Wrap[T] failed: {out4:?}");
    assert_eq!(String::from_utf8_lossy(&out4.stdout).trim(), "77\n88");

    let ptr_same_self = "\
fn main() {
    a := 1
    b := 1
    pa := Ptr(a)
    pb := Ptr(b)
    print(Ptr.same(pa, pb))
    print(Ptr.same(pa, pa))
}
";
    let out5 = run_strict("ptr_same_self", &["run"], ptr_same_self);
    assert!(out5.status.success(), "Ptr.same(pa, pa) failed: {out5:?}");
    assert_eq!(String::from_utf8_lossy(&out5.stdout).trim(), "false\ntrue");
}

#[test]
fn ptr_mutptr_multi_field_struct_rule_defers_until_loan_end_and_diag_names_user_local() {
    let two_fields_ok = "\
struct Range {
    lo: int in 0..=50
    hi: int >= lo
}
fn bump(mp: MutPtr[Range]) {
    mp.lo = 30
    mp.hi = 35
}
fn main() {
    mut xs := list(Range{lo: 1, hi: 10}, Range{lo: 2, hi: 50})
    mp := MutPtr(xs[0])
    mp.lo = 30
    mp.hi = 35
    mut r := Range{lo: 1, hi: 10}
    mr := MutPtr(r)
    mr.lo = 30
    mr.hi = 35
    mut r2 := Range{lo: 1, hi: 10}
    bump(mut r2)
    print(xs[0].lo)
    print(r.hi)
    print(r2.lo)
}
";
    let out = run_strict("ptr_two_fields_ok", &["run"], two_fields_ok);
    assert!(
        out.status.success(),
        "multi-field MutPtr update failed: {out:?}"
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "30\n35\n30");

    let two_fields_unfixed = "\
struct Range {
    lo: int in 0..=50
    hi: int >= lo
}
fn main() {
    mut xs := list(Range{lo: 1, hi: 10})
    mp := MutPtr(xs[0])
    mp.lo = 30
    print(xs[0].lo)
}
";
    let out2 = run_strict("ptr_two_fields_unfixed", &["run"], two_fields_unfixed);
    assert_eq!(
        out2.status.code(),
        Some(70),
        "expected rule trap, got: {out2:?}"
    );

    let escape_diag = "\
struct S { s: string }
fn put_str(p: MutPtr[S], v: string) {
    p.s = v
}
fn main() {
    mut out := S{s: \"hi\"}
    if true {
        n := 42
        local_s := \"val={n}\"
        sub := local_s[0..3]
        put_str(mut out, sub)
    }
    print(out.s)
}
";
    let out3 = run_strict("ptr_escape_diag", &["check"], escape_diag);
    assert!(!out3.status.success());
    let stderr3 = String::from_utf8_lossy(&out3.stderr);
    assert!(
        stderr3.contains("`out` cannot hold a borrow of inner local `local_s`"),
        "stderr leaked temp name: {stderr3}"
    );
}

#[test]
fn view_returned_from_struct_or_array_param_proved_repro_debug_and_release() {
    if !clang_available() {
        return;
    }
    let pkg_dir = temp_dir("view_param_proved_pkg");
    fs::write(
        pkg_dir.path().join("package.toml"),
        "[package]\nname = \"view_param_repro\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n",
    )
    .expect("write package.toml");
    fs::create_dir_all(pkg_dir.path().join("src")).expect("mkdir src");
    let repro_src = "\
struct Buf {
    bytes: [4]u8
    len: int in 0..=4
}
impl Buf {
    fn as_bytes(self) -> []u8 {
        return self.bytes[0..self.len]
    }
}
fn main() {
    b := Buf{bytes: [u8(65), u8(66), u8(0), u8(0)], len: 2}
    s := b.as_bytes()
    print(int(s[0]))
    print(int(s[1]))
}
";
    fs::write(pkg_dir.path().join("src/main.den"), repro_src).expect("write main.den");
    for (tag, release) in [("debug", false), ("release", true)] {
        let c_out = pkg_dir.path().join(format!("repro_{tag}.c"));
        let bin = pkg_dir.path().join(format!("repro_{tag}"));
        let san_bin = pkg_dir.path().join(format!("repro_{tag}_san"));
        let mut build_cmd = denim_cmd();
        build_cmd.current_dir(pkg_dir.path()).arg("build");
        if release {
            build_cmd.arg("--release");
        }
        build_cmd.args([
            "--emit-c",
            c_out.to_str().unwrap(),
            "-o",
            bin.to_str().unwrap(),
        ]);
        let build = build_cmd.output().expect("denim build repro");
        assert!(
            build.status.success(),
            "repro {tag} build failed:\n{}",
            String::from_utf8_lossy(&build.stderr)
        );
        let run = Command::new(&bin).output().expect("run repro");
        assert!(run.status.success(), "repro {tag} run failed: {run:?}");
        assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "65\n66");

        let mut cc = Command::new("clang");
        cc.args(CLANG_SAN_FLAGS);
        if release {
            cc.arg("-O2");
        }
        let cc_out = cc
            .arg(&c_out)
            .arg("-o")
            .arg(&san_bin)
            .output()
            .expect("clang repro san");
        assert!(
            cc_out.status.success(),
            "repro {tag} clang san failed:\n{}",
            String::from_utf8_lossy(&cc_out.stderr)
        );
        let san_run = Command::new(&san_bin).output().expect("run repro san");
        assert!(
            san_run.status.success(),
            "repro {tag} san run failed:\n{}",
            String::from_utf8_lossy(&san_run.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&san_run.stdout).trim(), "65\n66");
    }
}

const VIEW_PARAM_MATRIX_SRC: &str = "\
struct Buf {
    bytes: [4]u8
    len: int in 0..=4
}
impl Buf {
    fn as_bytes(self) -> []u8 {
        return self.bytes[0..self.len]
    }
    fn first_ptr(self) -> Ptr[u8] {
        return Ptr(self.bytes[0])
    }
    fn opt_bytes(self) -> Option[[]u8] {
        if self.len == 0 {
            return None
        }
        return self.bytes[0..self.len]
    }
    fn as_span(self) -> Span {
        return Span{data: self.bytes[0..self.len]}
    }
}

struct Span {
    data: []u8
}

struct BigBuf {
    bytes: [4]u8
    len: int in 0..=4
    pad0: int
    pad1: int
    pad2: int
}
impl BigBuf {
    fn as_bytes(self) -> []u8 {
        return self.bytes[0..self.len]
    }
}

struct OwnBuf {
    bytes: [4]u8
    len: int in 0..=4
    tag: string
}
impl OwnBuf {
    fn as_bytes(self) -> []u8 {
        return self.bytes[0..self.len]
    }
    fn tag_prefix(self) -> string {
        return self.tag[0..2]
    }
}

struct Outer {
    inner: Buf
}

struct Pair {
    a: int
    b: int
}
impl Pair {
    fn ptr_a(self) -> Ptr[int] {
        return Ptr(self.a)
    }
    fn opt_a(self) -> Option[Ptr[int]] {
        return Ptr(self.a)
    }
}

struct SliceWrap {
    s: []u8
    n: int
}
fn wrap_n(w: SliceWrap) -> Ptr[int] {
    return Ptr(w.n)
}

struct GenBuf[T] {
    items: [4]T
    len: int in 0..=4
}
impl GenBuf[T] {
    fn as_slice(self) -> []T {
        return self.items[0..self.len]
    }
}

fn buf_slice_fn(b: Buf) -> []u8 {
    return b.bytes[0..b.len]
}

fn arr_slice(a: [4]u8) -> []u8 {
    return a[0..2]
}

fn arr_ptr(a: [4]u8) -> Ptr[u8] {
    return Ptr(a[1])
}

fn gen_arr_slice[T](a: [4]T) -> []T {
    return a[0..2]
}

fn gen_arr_ptr[T](a: [4]T) -> Ptr[T] {
    return Ptr(a[0])
}

fn pair_ptr_a(p: Pair) -> Ptr[int] {
    return Ptr(p.a)
}

fn call_buf_fn(f: fn(Buf) -> []u8, b: Buf) -> []u8 {
    return f(b)
}

fn call_arr_fn(f: fn([4]u8) -> []u8, a: [4]u8) -> []u8 {
    return f(a)
}

fn call_pair_fn(f: fn(Pair) -> Ptr[int], p: Pair) -> Ptr[int] {
    return f(p)
}

fn main() {
    b := Buf{bytes: [u8(65), u8(66), u8(0), u8(0)], len: 2}
    print(int(b.as_bytes()[0]))
    print(int(*b.first_ptr()))
    if ob := b.opt_bytes() {
        print(int(ob[1]))
    }
    sp := b.as_span()
    print(int(sp.data[0]))

    big := BigBuf{bytes: [u8(67), u8(68), u8(0), u8(0)], len: 2, pad0: 1, pad1: 2, pad2: 3}
    print(int(big.as_bytes()[0]))

    obuf := OwnBuf{bytes: [u8(69), u8(70), u8(0), u8(0)], len: 2, tag: \"own\"}
    print(int(obuf.as_bytes()[0]))
    print(obuf.tag_prefix())

    o := Outer{inner: b}
    print(int(o.inner.as_bytes()[0]))
    bufs := [b, Buf{bytes: [u8(71), u8(72), u8(0), u8(0)], len: 2}]
    print(int(bufs[1].as_bytes()[0]))

    a := [u8(73), u8(74), u8(0), u8(0)]
    print(int(arr_slice(a)[0]))
    print(int(*arr_ptr(a)))

    gb := GenBuf[int]{items: [101, 102, 0, 0], len: 2}
    print(gb.as_slice()[1])
    ga := [201, 202, 203, 204]
    print(gen_arr_slice[int](ga)[0])
    print(*gen_arr_ptr[int](ga))

    p := Pair{a: 75, b: 76}
    print(*p.ptr_a())
    if oa := p.opt_a() {
        print(*oa)
    }
    sw := SliceWrap{s: b.as_bytes(), n: 77}
    print(*wrap_n(sw))

    cl_buf := (x: Buf) -> []u8 => x.bytes[0..x.len]
    cl_arr := (x: [4]u8) -> []u8 => x[0..2]
    offset := 0
    cl_own := own (x: Buf) -> []u8 => x.bytes[offset..x.len]
    cl_pair := (x: Pair) -> Ptr[int] => Ptr(x.a)
    print(int(cl_buf(b)[0]))
    print(int(cl_arr(a)[1]))
    print(int(cl_own(b)[0]))
    print(*cl_pair(p))

    print(int(call_buf_fn(buf_slice_fn, b)[0]))
    print(int(call_buf_fn(cl_buf, b)[1]))
    print(int(call_arr_fn(arr_slice, a)[0]))
    print(int(call_arr_fn(cl_arr, a)[1]))
    print(*call_pair_fn(pair_ptr_a, p))
    print(*call_pair_fn(cl_pair, p))

    print(int(Buf{bytes: [u8(81), u8(82), u8(0), u8(0)], len: 2}.as_bytes()[0]))
    print(int(OwnBuf{bytes: [u8(83), u8(84), u8(0), u8(0)], len: 2, tag: \"t\"}.as_bytes()[0]))
    print(int(arr_slice([u8(85), u8(86), u8(0), u8(0)])[0]))
    print(*pair_ptr_a(Pair{a: 87, b: 88}))
}
";

#[test]
fn view_returned_from_struct_or_array_param_full_matrix_debug_and_release() {
    if !clang_available() {
        return;
    }
    let full_src = VIEW_PARAM_MATRIX_SRC;
    let expected = [
        "65", "65", "66", "65", "67", "69", "ow", "65", "71", "73", "74", "102", "201", "201",
        "75", "75", "77", "65", "74", "65", "75", "65", "66", "73", "74", "75", "75", "81", "83",
        "85", "87",
    ]
    .join("\n");

    let dir = temp_dir("view_param_full");
    let src_path = dir.path().join("main.den");
    fs::write(&src_path, full_src).expect("write full_src");

    let (_c_dbg, run_dbg, san_dbg) = build_emit_and_run_san(&src_path, dir.path(), "full_dbg");
    assert!(run_dbg.status.success(), "debug run failed: {run_dbg:?}");
    assert_eq!(String::from_utf8_lossy(&run_dbg.stdout).trim(), expected);
    assert!(
        san_dbg.status.success(),
        "debug san failed:\n{}",
        String::from_utf8_lossy(&san_dbg.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&san_dbg.stdout).trim(), expected);

    let c_rel = dir.path().join("full_rel.c");
    let bin_rel = dir.path().join("full_rel");
    let san_rel = dir.path().join("full_rel_san");
    let rel_build = denim_cmd()
        .args([
            "build",
            "--release",
            src_path.to_str().unwrap(),
            "--emit-c",
            c_rel.to_str().unwrap(),
            "-o",
            bin_rel.to_str().unwrap(),
        ])
        .output()
        .expect("denim build --release");
    assert!(
        rel_build.status.success(),
        "release build failed:\n{}",
        String::from_utf8_lossy(&rel_build.stderr)
    );
    let run_rel = Command::new(&bin_rel).output().expect("run release");
    assert!(run_rel.status.success(), "release run failed: {run_rel:?}");
    assert_eq!(String::from_utf8_lossy(&run_rel.stdout).trim(), expected);

    let cc_rel = Command::new("clang")
        .args(CLANG_SAN_FLAGS)
        .arg("-O2")
        .arg(&c_rel)
        .arg("-o")
        .arg(&san_rel)
        .output()
        .expect("clang release san");
    assert!(
        cc_rel.status.success(),
        "clang release san failed:\n{}",
        String::from_utf8_lossy(&cc_rel.stderr)
    );
    let run_san_rel = Command::new(&san_rel).output().expect("run release san");
    assert!(
        run_san_rel.status.success(),
        "release san failed:\n{}",
        String::from_utf8_lossy(&run_san_rel.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&run_san_rel.stdout).trim(),
        expected
    );
}

#[test]
fn view_returned_from_struct_or_array_param_rejects_escapes_temps_and_aliasing() {
    let cases = [
        (
            "escape_method_local_buf",
            "\
struct Buf { bytes: [4]u8, len: int in 0..=4 }
impl Buf {
    fn as_bytes(self) -> []u8 { return self.bytes[0..self.len] }
}
fn bad() -> []u8 {
    b := Buf{bytes: [u8(65), u8(66), u8(0), u8(0)], len: 2}
    return b.as_bytes()
}
fn main() { print(int(bad()[0])) }
",
        ),
        (
            "escape_plain_arr",
            "\
fn arr_slice(a: [4]u8) -> []u8 { return a[0..2] }
fn bad() -> []u8 {
    a := [u8(65), u8(66), u8(0), u8(0)]
    return arr_slice(a)
}
fn main() { print(int(bad()[0])) }
",
        ),
        (
            "escape_generic_buf",
            "\
struct GenBuf[T] { items: [4]T, len: int in 0..=4 }
impl GenBuf[T] {
    fn as_slice(self) -> []T { return self.items[0..self.len] }
}
fn bad() -> []int {
    g := GenBuf[int]{items: [1, 2, 3, 4], len: 2}
    return g.as_slice()
}
fn main() { print(bad()[0]) }
",
        ),
        (
            "escape_fn_val_pair_ptr",
            "\
struct Pair { a: int, b: int }
fn ptr_a(p: Pair) -> Ptr[int] { return Ptr(p.a) }
fn bad(f: fn(Pair) -> Ptr[int]) -> Ptr[int] {
    p := Pair{a: 1, b: 2}
    return f(p)
}
fn main() { print(*bad(ptr_a)) }
",
        ),
        (
            "escape_closure_local_buf",
            "\
struct Buf { bytes: [4]u8, len: int in 0..=4 }
fn bad() -> []u8 {
    cl := (x: Buf) -> []u8 => x.bytes[0..x.len]
    b := Buf{bytes: [u8(65), u8(66), u8(0), u8(0)], len: 2}
    return cl(b)
}
fn main() { print(int(bad()[0])) }
",
        ),
        (
            "escape_slice_wrap_n",
            "\
struct SliceWrap { s: []u8, n: int }
fn wrap_n(w: SliceWrap) -> Ptr[int] { return Ptr(w.n) }
fn bad(s: []u8) -> Ptr[int] {
    w := SliceWrap{s: s, n: 7}
    return wrap_n(w)
}
fn main() {
    a := [u8(1), u8(2)]
    print(*bad(a[0..2]))
}
",
        ),
        (
            "temp_arg_held_method",
            "\
struct Buf { bytes: [4]u8, len: int in 0..=4 }
impl Buf {
    fn as_bytes(self) -> []u8 { return self.bytes[0..self.len] }
}
fn main() {
    v := Buf{bytes: [u8(65), u8(66), u8(0), u8(0)], len: 2}.as_bytes()
    print(int(v[0]))
}
",
        ),
        (
            "temp_arg_returned_method",
            "\
struct Buf { bytes: [4]u8, len: int in 0..=4 }
impl Buf {
    fn as_bytes(self) -> []u8 { return self.bytes[0..self.len] }
}
fn bad() -> []u8 {
    return Buf{bytes: [u8(65), u8(66), u8(0), u8(0)], len: 2}.as_bytes()
}
fn main() { print(int(bad()[0])) }
",
        ),
        (
            "temp_arg_held_arr",
            "\
fn arr_slice(a: [4]u8) -> []u8 { return a[0..2] }
fn main() {
    v := arr_slice([u8(65), u8(66), u8(0), u8(0)])
    print(int(v[0]))
}
",
        ),
        (
            "temp_arg_held_ptr",
            "\
struct Pair { a: int, b: int }
fn ptr_a(p: Pair) -> Ptr[int] { return Ptr(p.a) }
fn main() {
    p := ptr_a(Pair{a: 65, b: 66})
    print(*p)
}
",
        ),
        (
            "mutate_copy_struct_while_ptr_live",
            "\
struct Pair { a: int, b: int }
impl Pair {
    fn ptr_a(self) -> Ptr[int] { return Ptr(self.a) }
}
fn main() {
    mut p := Pair{a: 1, b: 2}
    r := p.ptr_a()
    p.a = 9
    print(*r)
}
",
        ),
        (
            "mutate_copy_struct_while_slice_live",
            "\
struct Buf { bytes: [4]u8, len: int in 0..=4 }
impl Buf {
    fn as_bytes(self) -> []u8 { return self.bytes[0..self.len] }
}
fn main() {
    mut b := Buf{bytes: [u8(65), u8(66), u8(0), u8(0)], len: 2}
    s := b.as_bytes()
    b.bytes[0] = u8(90)
    print(int(s[0]))
}
",
        ),
        (
            "scalar_byval_param_ptr_still_rejected",
            "\
fn bad(x: int) -> Ptr[int] { return Ptr(x) }
fn main() {
    n := 1
    print(*bad(n))
}
",
        ),
    ];
    for (name, src) in cases {
        let out = run_strict(name, &["check"], src);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success(),
            "{name} should be rejected, stdout={}, stderr={stderr}",
            String::from_utf8_lossy(&out.stdout)
        );
        assert!(
            !stderr.contains("expected `"),
            "{name} failed with parse error instead of borrow/view error:\n{stderr}"
        );
    }
}

#[test]
fn view_param_round2_concept_and_borrowing_stash_debug_and_release() {
    if !clang_available() {
        return;
    }
    let src = "\
struct SmallBuf {
    bytes: [4]u8
    len: int in 0..=4
}
impl SmallBuf {
    fn as_bytes(self) -> []u8 {
        return self.bytes[0..self.len]
    }
}

struct Outer {
    inner: SmallBuf
}

struct HeapBuf {
    xs: [..]u8
}

struct Span {
    data: []u8
}

type Tag4 = distinct [4]u8
impl Tag4 {
    fn as_bytes(self) -> []u8 {
        return self[0..2]
    }
}

concept AsBytes {
    fn as_bytes(self) -> []u8
}

fn first_byte[T: AsBytes](x: T) -> u8 {
    return x.as_bytes()[0]
}

fn stash_ret(b: SmallBuf, mut out: Span) -> []u8 {
    out.data = b.bytes[0..b.len]
    return out.data
}

fn stash_list(h: HeapBuf, mut out: Span) {
    out.data = h.xs[0..h.xs.len]
}

fn main() {
    b := SmallBuf{bytes: [u8(65), u8(66), u8(0), u8(0)], len: 2}
    o := Outer{inner: SmallBuf{bytes: [u8(67), u8(68), u8(0), u8(0)], len: 2}}
    t := Tag4([u8(69), u8(70), u8(0), u8(0)])
    print(int(first_byte(b)))
    print(int(first_byte(t)))

    seed := [u8(1)]
    mut out1 := Span{data: seed[0..1]}
    r1 := stash_ret(b, mut out1)
    print(int(out1.data[0]))
    print(int(r1[1]))

    mut out2 := Span{data: seed[0..1]}
    r2 := stash_ret(o.inner, mut out2)
    print(int(out2.data[0]))
    print(int(r2[1]))

    hb := HeapBuf{xs: list(u8(71), u8(72))}
    mut out3 := Span{data: seed[0..1]}
    stash_list(hb, mut out3)
    print(int(out3.data[0]))
}
";
    let expected = ["65", "69", "65", "66", "67", "68", "71"].join("\n");
    let dir = temp_dir("view_param_round2_ok");
    let src_path = dir.path().join("main.den");
    fs::write(&src_path, src).expect("write src");

    let (_c_dbg, run_dbg, san_dbg) = build_emit_and_run_san(&src_path, dir.path(), "r2_dbg");
    assert!(run_dbg.status.success(), "debug run failed: {run_dbg:?}");
    assert_eq!(String::from_utf8_lossy(&run_dbg.stdout).trim(), expected);
    assert!(
        san_dbg.status.success(),
        "debug san failed:\n{}",
        String::from_utf8_lossy(&san_dbg.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&san_dbg.stdout).trim(), expected);

    let c_rel = dir.path().join("r2_rel.c");
    let bin_rel = dir.path().join("r2_rel");
    let san_rel = dir.path().join("r2_rel_san");
    let rel_build = denim_cmd()
        .args([
            "build",
            "--release",
            src_path.to_str().unwrap(),
            "--emit-c",
            c_rel.to_str().unwrap(),
            "-o",
            bin_rel.to_str().unwrap(),
        ])
        .output()
        .expect("denim build --release");
    assert!(
        rel_build.status.success(),
        "release build failed:\n{}",
        String::from_utf8_lossy(&rel_build.stderr)
    );
    let run_rel = Command::new(&bin_rel).output().expect("run release");
    assert!(run_rel.status.success(), "release run failed: {run_rel:?}");
    assert_eq!(String::from_utf8_lossy(&run_rel.stdout).trim(), expected);

    let cc_rel = Command::new("clang")
        .args(CLANG_SAN_FLAGS)
        .arg("-O2")
        .arg(&c_rel)
        .arg("-o")
        .arg(&san_rel)
        .output()
        .expect("clang release san");
    assert!(
        cc_rel.status.success(),
        "clang release san failed:\n{}",
        String::from_utf8_lossy(&cc_rel.stderr)
    );
    let run_san_rel = Command::new(&san_rel).output().expect("run release san");
    assert!(
        run_san_rel.status.success(),
        "release san failed:\n{}",
        String::from_utf8_lossy(&run_san_rel.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&run_san_rel.stdout).trim(),
        expected
    );
}

#[test]
#[allow(clippy::too_many_lines)]
fn view_param_round2_rejects_void_escapes_callbacks_string_and_aliasing() {
    let cases = [
        (
            "void_stash_buf_mut_out",
            "\
struct SmallBuf { bytes: [4]u8, len: int in 0..=4 }
struct Span { data: []u8 }
fn stash(b: SmallBuf, mut out: Span) {
    out.data = b.bytes[0..b.len]
}
fn main() {
    seed := [u8(0)]
    b := SmallBuf{bytes: [u8(65), u8(66), u8(0), u8(0)], len: 2}
    mut out := Span{data: seed[0..1]}
    stash(b, mut out)
    print(int(out.data[0]))
}
",
            "borrow",
        ),
        (
            "void_stash_projected_mut_out",
            "\
struct SmallBuf { bytes: [4]u8, len: int in 0..=4 }
struct Outer { inner: SmallBuf }
struct Span { data: []u8 }
fn stash(b: SmallBuf, mut out: Span) {
    out.data = b.bytes[0..b.len]
}
fn main() {
    seed := [u8(0)]
    o := Outer{inner: SmallBuf{bytes: [u8(65), u8(66), u8(0), u8(0)], len: 2}}
    mut out := Span{data: seed[0..1]}
    stash(o.inner, mut out)
    print(int(out.data[0]))
}
",
            "borrow",
        ),
        (
            "void_stash_ptr_mut_out",
            "\
struct SmallBuf { bytes: [4]u8, len: int in 0..=4 }
fn stash_ptr(b: SmallBuf, mut out: Option[Ptr[u8]]) {
    out = Some(Ptr(b.bytes[0]))
}
fn main() {
    b := SmallBuf{bytes: [u8(65), u8(66), u8(0), u8(0)], len: 2}
    mut out := Option[Ptr[u8]](None)
    stash_ptr(b, mut out)
    if p := out { print(int(*p)) }
}
",
            "borrow",
        ),
        (
            "void_stash_mutptr",
            "\
struct SmallBuf { bytes: [4]u8, len: int in 0..=4 }
struct Holder { s: string }
fn stash_mp(b: SmallBuf, out: MutPtr[Holder]) {
    out.s = b.bytes[0..b.len].raw_str()
}
fn main() {
    b := SmallBuf{bytes: [u8(65), u8(66), u8(0), u8(0)], len: 2}
    mut out := Holder{s: \"init\"}
    stash_mp(b, mut out)
    print(out.s)
}
",
            "borrow",
        ),
        (
            "void_mut_closure_capture_escape",
            "\
struct SmallBuf { bytes: [4]u8, len: int in 0..=4 }
struct Span { data: []u8 }
fn main() {
    seed := [u8(0)]
    b := SmallBuf{bytes: [u8(65), u8(66), u8(0), u8(0)], len: 2}
    mut out := Span{data: seed[0..1]}
    mut f := mut (x: SmallBuf) => {
        out.data = x.bytes[0..x.len]
    }
    f(b)
    print(int(out.data[0]))
}
",
            "borrow",
        ),
        (
            "callback_param_slot_escape_void",
            "\
struct Pair { a: int, b: int }
fn run_with_local(cb: mut fn(Pair)) {
    p := Pair{a: 1, b: 2}
    cb(p)
}
fn main() {
    mut escaped := Option[Ptr[int]](None)
    mut cb := mut (p: Pair) => {
        escaped = Some(Ptr(p.a))
    }
    run_with_local(cb)
    if r := escaped { print(*r) }
}
",
            "borrow",
        ),
        (
            "callback_param_slot_escape_borrowing_ret",
            "\
struct Pair { a: int, b: int }
fn run_with_local(cb: mut fn(Pair) -> Ptr[int]) -> int {
    p := Pair{a: 1, b: 2}
    _ := cb(p)
    return 0
}
fn main() {
    mut escaped := Option[Ptr[int]](None)
    mut cb := mut (p: Pair) -> Ptr[int] => {
        r := Ptr(p.a)
        escaped = Some(r)
        return r
    }
    _ := run_with_local(cb)
    if r := escaped { print(*r) }
}
",
            "borrow",
        ),
        (
            "callback_param_slot_escape_mut_param",
            "\
struct Pair { a: int, b: int }
fn stash_p(p: Pair, mut out: Option[Ptr[int]]) -> Ptr[int] {
    r := Ptr(p.a)
    out = Some(r)
    return r
}
fn run_with_local(cb: fn(Pair, mut Option[Ptr[int]]) -> Ptr[int], mut out: Option[Ptr[int]]) {
    p := Pair{a: 1, b: 2}
    _ := cb(p, mut out)
}
fn main() {
    mut out := Option[Ptr[int]](None)
    run_with_local(stash_p, mut out)
    if r := out { print(*r) }
}
",
            "callback cannot store",
        ),
        (
            "concept_param_slot_escape_mut_param",
            "\
struct Pair { a: int, b: int }
concept Stasher {
    fn stash(self, p: Pair, mut out: Option[Ptr[int]]) -> Ptr[int]
}
struct S {}
impl S {
    fn stash(self, p: Pair, mut out: Option[Ptr[int]]) -> Ptr[int] {
        r := Ptr(p.a)
        out = Some(r)
        return r
    }
}
fn run_generic[T: Stasher](s: T, mut out: Option[Ptr[int]]) {
    p := Pair{a: 1, b: 2}
    _ := s.stash(p, mut out)
}
fn main() {
    mut out := Option[Ptr[int]](None)
    run_generic(S{}, mut out)
    if r := out { print(*r) }
}
",
            "borrow",
        ),
        (
            "indirect_fn_returning_borrowed_string_blocks_mutation",
            "\
struct SmallBuf { bytes: [4]u8, len: int in 0..=4 }
fn as_str(b: SmallBuf) -> string {
    return b.bytes[0..b.len].raw_str()
}
fn main() {
    mut b := SmallBuf{bytes: [u8(65), u8(66), u8(0), u8(0)], len: 2}
    f := as_str
    s := f(b)
    b.bytes[0] = u8(90)
    print(s)
}
",
            "borrowed",
        ),
        (
            "same_call_alias_projected_struct_mut",
            "\
struct SmallBuf { bytes: [4]u8, len: int in 0..=4 }
struct Outer { inner: SmallBuf }
fn f(b: SmallBuf, mut o: Outer) -> []u8 {
    o.inner.bytes[0] = u8(90)
    return b.bytes[0..b.len]
}
fn main() {
    mut o := Outer{inner: SmallBuf{bytes: [u8(65), u8(66), u8(0), u8(0)], len: 2}}
    s := f(o.inner, mut o)
    print(int(s[0]))
}
",
            "mut",
        ),
        (
            "same_call_alias_projected_arr_mut",
            "\
struct SmallBuf { bytes: [4]u8, len: int in 0..=4 }
fn f(b: SmallBuf, mut arr: [2]SmallBuf) -> []u8 {
    arr[0].bytes[0] = u8(90)
    return b.bytes[0..b.len]
}
fn main() {
    b := SmallBuf{bytes: [u8(65), u8(66), u8(0), u8(0)], len: 2}
    mut arr := [b, b]
    s := f(arr[0], mut arr)
    print(int(s[0]))
}
",
            "mut",
        ),
        (
            "same_call_alias_mut_then_projected_arr",
            "\
struct SmallBuf { bytes: [4]u8, len: int in 0..=4 }
fn f(mut arr: [2]SmallBuf, b: SmallBuf) -> []u8 {
    arr[0].bytes[0] = u8(90)
    return b.bytes[0..b.len]
}
fn main() {
    b := SmallBuf{bytes: [u8(65), u8(66), u8(0), u8(0)], len: 2}
    mut arr := [b, b]
    s := f(mut arr, arr[0])
    print(int(s[0]))
}
",
            "mut",
        ),
        (
            "concept_as_bytes_escape_local",
            "\
concept AsBytes {
    fn as_bytes(self) -> []u8
}
struct SmallBuf { bytes: [4]u8, len: int in 0..=4 }
impl SmallBuf {
    fn as_bytes(self) -> []u8 { return self.bytes[0..self.len] }
}
fn bad[T: AsBytes](own x: T) -> []u8 {
    local := x
    return local.as_bytes()
}
fn main() {
    b := SmallBuf{bytes: [u8(65), u8(66), u8(0), u8(0)], len: 2}
    print(int(bad(b)[0]))
}
",
            "borrow",
        ),
    ];
    for (name, src, want) in cases {
        let out = run_strict(name, &["check"], src);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success(),
            "{name} should be rejected, stdout={}, stderr={stderr}",
            String::from_utf8_lossy(&out.stdout)
        );
        assert!(
            stderr.to_lowercase().contains(want),
            "{name} expected `{want}` in stderr, got:\n{stderr}"
        );
    }
}

#[test]
fn view_param_round3_rejects_transitive_two_hop_forwarding() {
    let cases = [
        (
            "transitive_forward_slice",
            "\
struct SmallBuf { bytes: [4]u8, len: int in 0..=4 }
struct SliceBox { s: []u8 }
fn as_bytes(b: SmallBuf) -> []u8 {
    return b.bytes[0..b.len]
}
fn forward_slice(b: SmallBuf, mut out: SliceBox) {
    out = SliceBox{s: as_bytes(b)}
}
fn main() {
    seed := [u8(0)]
    b := SmallBuf{bytes: [u8(65), u8(66), u8(0), u8(0)], len: 2}
    mut out := SliceBox{s: seed[0..1]}
    forward_slice(b, mut out)
    print(int(out.s[0]))
}
",
            "borrow",
        ),
        (
            "transitive_forward_ptr",
            "\
struct SmallBuf { bytes: [4]u8, len: int in 0..=4 }
fn first_ptr(b: SmallBuf) -> Option[Ptr[u8]] {
    return Some(Ptr(b.bytes[0]))
}
fn forward_ptr(b: SmallBuf, mut out: Option[Ptr[u8]]) {
    out = first_ptr(b)
}
fn main() {
    b := SmallBuf{bytes: [u8(65), u8(66), u8(0), u8(0)], len: 2}
    mut out := Option[Ptr[u8]](None)
    forward_ptr(b, mut out)
    if p := out { print(int(*p)) }
}
",
            "borrow",
        ),
        (
            "transitive_call_cb_mut_capture",
            "\
struct SmallBuf { bytes: [4]u8, len: int in 0..=4 }
struct SliceBox { s: []u8 }
fn as_bytes(b: SmallBuf) -> []u8 {
    return b.bytes[0..b.len]
}
fn call_cb(b: SmallBuf, mut cb: mut fn([]u8)) {
    cb(as_bytes(b))
}
fn main() {
    seed := [u8(0)]
    mut saved := SliceBox{s: seed[0..1]}
    mut cb := mut (s: []u8) => { saved = SliceBox{s: s} }
    b := SmallBuf{bytes: [u8(65), u8(66), u8(0), u8(0)], len: 2}
    call_cb(b, mut cb)
    print(int(saved.s[0]))
}
",
            "callback cannot store",
        ),
        (
            "transitive_forward_opaque_fn",
            "\
struct SmallBuf { bytes: [4]u8, len: int in 0..=4 }
struct SliceBox { s: []u8 }
fn as_bytes(b: SmallBuf) -> []u8 {
    return b.bytes[0..b.len]
}
fn forward_opaque(b: SmallBuf, f: fn(SmallBuf) -> []u8, mut out: SliceBox) {
    out = SliceBox{s: f(b)}
}
fn main() {
    seed := [u8(0)]
    b := SmallBuf{bytes: [u8(65), u8(66), u8(0), u8(0)], len: 2}
    mut out := SliceBox{s: seed[0..1]}
    forward_opaque(b, as_bytes, mut out)
    print(int(out.s[0]))
}
",
            "borrow",
        ),
        (
            "transitive_forward_concept",
            "\
concept BytesView {
    fn as_bytes(self) -> []u8
}
struct SmallBuf { bytes: [4]u8, len: int in 0..=4 }
impl SmallBuf {
    fn as_bytes(self) -> []u8 { return self.bytes[0..self.len] }
}
struct SliceBox { s: []u8 }
fn forward_concept[T: BytesView](b: T, mut out: SliceBox) {
    out = SliceBox{s: b.as_bytes()}
}
fn main() {
    seed := [u8(0)]
    b := SmallBuf{bytes: [u8(65), u8(66), u8(0), u8(0)], len: 2}
    mut out := SliceBox{s: seed[0..1]}
    forward_concept(b, mut out)
    print(int(out.s[0]))
}
",
            "borrow",
        ),
        (
            "transitive_opaque_stored_mut_arg",
            "\
struct SmallBuf { bytes: [4]u8, len: int in 0..=4 }
struct SliceBox { s: []u8 }
struct FnBox { f: fn(SmallBuf, mut SliceBox) -> []u8 }
fn stash(b: SmallBuf, mut out: SliceBox) -> []u8 {
    out = SliceBox{s: b.bytes[0..b.len]}
    return out.s
}
fn forward_stored(b: SmallBuf, fb: FnBox, mut out: SliceBox) {
    _ := fb.f(b, mut out)
}
fn main() {
    seed := [u8(0)]
    b := SmallBuf{bytes: [u8(65), u8(66), u8(0), u8(0)], len: 2}
    mut out := SliceBox{s: seed[0..1]}
    fb := FnBox{f: stash}
    forward_stored(b, fb, mut out)
    print(int(out.s[0]))
}
",
            "borrow",
        ),
    ];
    for (name, src, want) in cases {
        let out = run_strict(name, &["check"], src);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success(),
            "{name} should be rejected, stdout={}, stderr={stderr}",
            String::from_utf8_lossy(&out.stdout)
        );
        assert!(
            stderr.to_lowercase().contains(want),
            "{name} expected `{want}` in stderr, got:\n{stderr}"
        );
    }
}

#[test]
fn view_param_round3_heap_forwarding_debug_and_release() {
    if !clang_available() {
        return;
    }
    let src = "\
struct HeapHolder {
    xs: [..]u8
}

struct ViewHolder {
    xs: []u8
}

struct SliceBox {
    s: []u8
}

concept BytesView {
    fn as_bytes(self) -> []u8
}

struct SmallBuf {
    bytes: [4]u8
    len: int in 0..=4
}

impl SmallBuf {
    fn as_bytes(self) -> []u8 {
        return self.bytes[0..self.len]
    }
}

fn get_heap(h: HeapHolder) -> []u8 {
    return h.xs[0..h.xs.len]
}

fn get_view(h: ViewHolder) -> []u8 {
    return h.xs[0..h.xs.len]
}

fn forward_heap(h: HeapHolder, mut out: SliceBox) {
    out = SliceBox{s: h.xs[0..h.xs.len]}
}

fn forward_heap_via_fn(h: HeapHolder, mut out: SliceBox) {
    out = SliceBox{s: get_heap(h)}
}

fn forward_view(h: ViewHolder, mut out: SliceBox) {
    out = SliceBox{s: h.xs[0..h.xs.len]}
}

fn forward_view_via_fn(h: ViewHolder, mut out: SliceBox) {
    out = SliceBox{s: get_view(h)}
}

fn pass_through[T: BytesView](b: T) -> []u8 {
    return b.as_bytes()
}

fn main() {
    seed := [u8(0)]
    h := HeapHolder{xs: list(u8(65), u8(66))}
    mut out1 := SliceBox{s: seed[0..1]}
    forward_heap(h, mut out1)
    print(int(out1.s[0]))

    mut out2 := SliceBox{s: seed[0..1]}
    forward_heap_via_fn(h, mut out2)
    print(int(out2.s[1]))

    raw := [u8(67), u8(68)]
    vh := ViewHolder{xs: raw[0..2]}
    mut out3 := SliceBox{s: seed[0..1]}
    forward_view(vh, mut out3)
    print(int(out3.s[0]))

    mut out4 := SliceBox{s: seed[0..1]}
    forward_view_via_fn(vh, mut out4)
    print(int(out4.s[1]))

    sb := SmallBuf{bytes: [u8(69), u8(70), u8(0), u8(0)], len: 2}
    print(int(pass_through(sb)[0]))
}
";
    let expected = ["65", "66", "67", "68", "69"].join("\n");
    let dir = temp_dir("view_param_round3_heap");
    let src_path = dir.path().join("main.den");
    fs::write(&src_path, src).expect("write src");

    let (_c_dbg, run_dbg, san_dbg) = build_emit_and_run_san(&src_path, dir.path(), "r3_dbg");
    assert!(run_dbg.status.success(), "debug run failed: {run_dbg:?}");
    assert_eq!(String::from_utf8_lossy(&run_dbg.stdout).trim(), expected);
    assert!(
        san_dbg.status.success(),
        "debug san failed:\n{}",
        String::from_utf8_lossy(&san_dbg.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&san_dbg.stdout).trim(), expected);

    let c_dbg_path = dir.path().join("r3_dbg.c");
    let san_uar = dir.path().join("r3_dbg_uar");
    let cc_uar = Command::new("clang")
        .args(CLANG_SAN_FLAGS)
        .arg(&c_dbg_path)
        .arg("-o")
        .arg(&san_uar)
        .output()
        .expect("clang debug san uar");
    assert!(
        cc_uar.status.success(),
        "clang debug san uar failed:\n{}",
        String::from_utf8_lossy(&cc_uar.stderr)
    );
    let run_uar = Command::new(&san_uar)
        .env("ASAN_OPTIONS", "detect_stack_use_after_return=1")
        .output()
        .expect("run debug san uar");
    assert!(
        run_uar.status.success(),
        "debug san uar failed:\n{}",
        String::from_utf8_lossy(&run_uar.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run_uar.stdout).trim(), expected);

    let c_rel = dir.path().join("r3_rel.c");
    let bin_rel = dir.path().join("r3_rel");
    let san_rel = dir.path().join("r3_rel_san");
    let rel_build = denim_cmd()
        .args([
            "build",
            "--release",
            src_path.to_str().unwrap(),
            "--emit-c",
            c_rel.to_str().unwrap(),
            "-o",
            bin_rel.to_str().unwrap(),
        ])
        .output()
        .expect("denim build --release");
    assert!(
        rel_build.status.success(),
        "release build failed:\n{}",
        String::from_utf8_lossy(&rel_build.stderr)
    );
    let run_rel = Command::new(&bin_rel).output().expect("run release");
    assert!(run_rel.status.success(), "release run failed: {run_rel:?}");
    assert_eq!(String::from_utf8_lossy(&run_rel.stdout).trim(), expected);

    let cc_rel = Command::new("clang")
        .args(CLANG_SAN_FLAGS)
        .arg("-O2")
        .arg(&c_rel)
        .arg("-o")
        .arg(&san_rel)
        .output()
        .expect("clang release san");
    assert!(
        cc_rel.status.success(),
        "clang release san failed:\n{}",
        String::from_utf8_lossy(&cc_rel.stderr)
    );
    let run_san_rel = Command::new(&san_rel)
        .env("ASAN_OPTIONS", "detect_stack_use_after_return=1")
        .output()
        .expect("run release san");
    assert!(
        run_san_rel.status.success(),
        "release san failed:\n{}",
        String::from_utf8_lossy(&run_san_rel.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&run_san_rel.stdout).trim(),
        expected
    );
}
