//! End-to-end regression tests for `Ptr[T]` and `MutPtr[T]` soundness, proving, fixing, and diagnostics.

use std::fs;
use std::process::Output;

use crate::common::{denim_cmd, temp_dir};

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

fn run_asan_ubsan_debug_and_release(name: &str, source: &str, expected: &str) {
    use std::process::Command;

    let has_clang = Command::new("clang")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    assert!(has_clang, "clang must be available for sanitizer e2e tests");

    for (tag, flag, opt) in [("debug", "--debug", "-O0"), ("release", "--release", "-O2")] {
        let dir = temp_dir(&format!("{name}_{tag}"));
        let src_path = dir.path().join("main.den");
        let c_path = dir.path().join("main.c");
        let bin_path = dir.path().join("main_bin");
        let san_path = dir.path().join("main_san");
        fs::write(&src_path, source).expect("write source");

        let build = denim_cmd()
            .env("DENIM_STRICT_CERTIFY", "1")
            .args([
                "build",
                flag,
                "--emit-c",
                c_path.to_str().unwrap(),
                "-o",
                bin_path.to_str().unwrap(),
                src_path.to_str().unwrap(),
            ])
            .output()
            .expect("denim build");
        assert!(
            build.status.success(),
            "denim build ({tag}) failed:\n{}",
            String::from_utf8_lossy(&build.stderr)
        );

        let bin_run = Command::new(&bin_path).output().expect("run built bin");
        assert!(
            bin_run.status.success(),
            "built bin run ({tag}) failed: status={:?}\nstdout={}\nstderr={}",
            bin_run.status,
            String::from_utf8_lossy(&bin_run.stdout),
            String::from_utf8_lossy(&bin_run.stderr)
        );
        assert_eq!(
            String::from_utf8_lossy(&bin_run.stdout).trim(),
            expected,
            "unexpected built bin stdout ({tag})"
        );

        let cc = Command::new("clang")
            .args([
                "-std=c11",
                opt,
                "-g",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-pedantic",
                "-fno-strict-aliasing",
                "-fsanitize=address,undefined",
                "-fno-omit-frame-pointer",
                "-DDENIM_CHECK_LEAKS",
                c_path.to_str().unwrap(),
                "-o",
                san_path.to_str().unwrap(),
            ])
            .output()
            .expect("clang san");
        assert!(
            cc.status.success(),
            "clang san ({tag}) failed:\n{}",
            String::from_utf8_lossy(&cc.stderr)
        );

        let run = Command::new(&san_path)
            .env("ASAN_OPTIONS", "detect_stack_use_after_return=1")
            .output()
            .expect("run san bin");
        assert!(
            run.status.success(),
            "sanitized run ({tag}) failed: status={:?}\nstdout={}\nstderr={}",
            run.status,
            String::from_utf8_lossy(&run.stdout),
            String::from_utf8_lossy(&run.stderr)
        );
        assert_eq!(
            String::from_utf8_lossy(&run.stdout).trim(),
            expected,
            "unexpected stdout ({tag})"
        );
    }
}

#[test]
fn view_returned_from_struct_or_array_param_asan_debug_and_release() {
    let source = "\
struct SmallBuf {
    bytes: [8]u8
    len: int in 0..=8
}

struct LargeBuf {
    bytes: [32]u8
    len: int in 0..=32
}

struct Boxed[T] {
    item: T
    tag: int
}

struct SliceBox {
    s: []u8
}

struct PtrBox {
    p: Ptr[u8]
}

struct HeapHolder {
    xs: [..]u8
}

struct ViewHolder {
    xs: []u8
}

concept BytesView {
    fn as_bytes(self) -> []u8
}

impl SmallBuf {
    fn as_bytes(self) -> []u8 {
        return self.bytes[0..self.len]
    }
    fn as_str(self) -> string {
        return self.bytes[0..self.len].raw_str()
    }
}

impl LargeBuf {
    fn as_bytes(self) -> []u8 {
        return self.bytes[0..self.len]
    }
}

impl Boxed[T] {
    fn item_ptr(self) -> Ptr[T] {
        return self.item
    }
}

fn small_bytes(b: SmallBuf) -> []u8 {
    return b.bytes[0..b.len]
}

fn large_bytes(b: LargeBuf) -> []u8 {
    return b.bytes[0..b.len]
}

fn arr4_slice(a: [4]u8) -> []u8 {
    return a[1..3]
}

fn arr32_slice(a: [32]u8) -> []u8 {
    return a[0..4]
}

fn head_ptr(b: SmallBuf) -> Ptr[u8] {
    return b.bytes[0]
}

fn arr_head_ptr(a: [4]u8) -> Ptr[u8] {
    return a[2]
}

fn generic_ptr[T](w: Boxed[T]) -> Ptr[T] {
    return w.item
}

fn opt_bytes(b: SmallBuf) -> Option[[]u8] {
    if b.len > 0 {
        return b.as_bytes()
    }
    return None
}

fn res_bytes(b: SmallBuf) -> Result[[]u8, int] {
    if b.len > 0 {
        return b.as_bytes()
    }
    return Err(1)
}

fn box_bytes(b: SmallBuf) -> SliceBox {
    return SliceBox{s: b.as_bytes()}
}

fn box_ptr(b: SmallBuf) -> PtrBox {
    return PtrBox{p: head_ptr(b)}
}

fn via_concept[T: BytesView](x: T) -> []u8 {
    return x.as_bytes()
}

fn call_fn_val(f: fn(SmallBuf) -> []u8, b: SmallBuf) -> []u8 {
    return f(b)
}

fn call_arr_fn_val(f: fn([4]u8) -> []u8, a: [4]u8) -> []u8 {
    return f(a)
}

fn make_small() -> SmallBuf {
    return SmallBuf{bytes: [65, 66, 67, 0, 0, 0, 0, 0], len: 3}
}

fn heap_bytes(h: HeapHolder) -> []u8 {
    return h.xs[..]
}

fn forward_heap_one_hop(h: HeapHolder, mut out: SliceBox) {
    out = SliceBox{s: h.xs[..]}
}

fn forward_heap_two_hop(h: HeapHolder, mut out: SliceBox) {
    out = SliceBox{s: heap_bytes(h)}
}

fn forward_view_one_hop(v: ViewHolder, mut out: SliceBox) {
    out = SliceBox{s: v.xs[0..2]}
}

fn with_struct_closure(b: SmallBuf) -> []u8 {
    f := () => b.bytes[0]
    _ := f()
    return b.bytes[0..b.len]
}

fn with_array_closure(a: [4]u8) -> []u8 {
    f := () => a[0]
    _ := f()
    return a[1..3]
}

fn main() {
    sb := SmallBuf{bytes: [65, 66, 67, 68, 0, 0, 0, 0], len: 4}
    lb := LargeBuf{
        bytes: [10, 20, 30, 40, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        len: 4,
    }
    a4 := [u8(5), 6, 7, 8]
    a32 := [u8(1), 2, 3, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    bw := Boxed[int]{item: 77, tag: 1}

    s1 := sb.as_bytes()
    s2 := small_bytes(sb)
    l1 := lb.as_bytes()
    l2 := large_bytes(lb)
    as1 := arr4_slice(a4)
    as2 := arr32_slice(a32)
    p1 := head_ptr(sb)
    p2 := arr_head_ptr(a4)
    gp1 := generic_ptr[int](bw)
    gp2 := bw.item_ptr()
    st := sb.as_str()
    ob := opt_bytes(sb) or sb.as_bytes()
    rb := res_bytes(sb) or sb.as_bytes()
    bx := box_bytes(sb)
    pb := box_ptr(sb)
    cl := (x: SmallBuf) -> []u8 => x.as_bytes()
    cs := cl(sb)
    fv1 := call_fn_val(small_bytes, sb)
    fv2 := call_fn_val(cl, sb)
    fv3 := call_arr_fn_val(arr4_slice, a4)
    cv := via_concept(sb)
    tb := make_small().as_bytes()[1]
    tlen := SmallBuf{bytes: [9, 8, 0, 0, 0, 0, 0, 0], len: 2}.as_bytes().len
    ta := arr4_slice([u8(65), 66, 67, 68])[0]
    wcs := with_struct_closure(sb)
    wca := with_array_closure(a4)

    hh := HeapHolder{xs: list(11, 22, 33)}
    mut out1 := SliceBox{s: s1}
    forward_heap_one_hop(hh, mut out1)
    mut out2 := SliceBox{s: s1}
    forward_heap_two_hop(hh, mut out2)
    vh := ViewHolder{xs: hh.xs[..]}
    mut out3 := SliceBox{s: s1}
    forward_view_one_hop(vh, mut out3)

    print(s1[0])
    print(s2[3])
    print(l1[1])
    print(l2[3])
    print(as1[0])
    print(as2[3])
    print(*p1)
    print(*p2)
    print(*gp1)
    print(*gp2)
    print(st)
    print(ob.len)
    print(rb.len)
    print(bx.s[2])
    print(*pb.p)
    print(cs[1])
    print(fv1[2])
    print(fv2[3])
    print(fv3[1])
    print(cv[0])
    print(tb)
    print(tlen)
    print(ta)
    print(wcs[0])
    print(wca[1])
    print(out1.s[0])
    print(out2.s[2])
    print(out3.s[1])
}
";
    let expected = [
        "65", "68", "20", "40", "6", "4", "65", "7", "77", "77", "ABCD", "4", "4", "67", "65",
        "66", "67", "68", "7", "65", "66", "2", "66", "65", "7", "11", "33", "22",
    ]
    .join("\n");
    run_asan_ubsan_debug_and_release("view_from_struct_array_param", source, &expected);
}

#[test]
fn view_returned_from_struct_or_array_param_rejects_live_mut_and_escape() {
    let cases: &[(&str, &str)] = &[
        (
            "mut_struct_while_view_live",
            "\
struct SmallBuf { bytes: [8]u8, len: int in 0..=8 }
impl SmallBuf { fn as_bytes(self) -> []u8 { return self.bytes[0..self.len] } }
fn main() {
    mut b := SmallBuf{bytes: [1, 2, 3, 0, 0, 0, 0, 0], len: 3}
    s := b.as_bytes()
    b.bytes[0] = 9
    print(s[0])
}
",
        ),
        (
            "mut_struct_while_ptr_live",
            "\
struct Pair { a: int, b: int }
fn first_ptr(p: Pair) -> Ptr[int] { return Ptr(p.a) }
fn main() {
    mut p := Pair{a: 1, b: 2}
    q := first_ptr(p)
    p.a = 9
    print(*q)
}
",
        ),
        (
            "mut_struct_while_str_live",
            "\
struct SmallBuf { bytes: [8]u8, len: int in 0..=8 }
impl SmallBuf { fn as_str(self) -> string { return self.bytes[0..self.len].raw_str() } }
fn main() {
    mut b := SmallBuf{bytes: [65, 66, 0, 0, 0, 0, 0, 0], len: 2}
    s := b.as_str()
    b.bytes[0] = 67
    print(s)
}
",
        ),
        (
            "mut_struct_while_opt_view_live",
            "\
struct SmallBuf { bytes: [8]u8, len: int in 0..=8 }
fn opt_bytes(b: SmallBuf) -> Option[[]u8] { return b.bytes[0..b.len] }
fn main() {
    mut b := SmallBuf{bytes: [1, 2, 0, 0, 0, 0, 0, 0], len: 2}
    o := opt_bytes(b)
    b.bytes[0] = 9
    if s := o { print(s[0]) }
}
",
        ),
        (
            "mut_struct_while_box_view_live",
            "\
struct SmallBuf { bytes: [8]u8, len: int in 0..=8 }
struct SliceBox { s: []u8 }
fn box_bytes(b: SmallBuf) -> SliceBox { return SliceBox{s: b.bytes[0..b.len]} }
fn main() {
    mut b := SmallBuf{bytes: [1, 2, 0, 0, 0, 0, 0, 0], len: 2}
    bx := box_bytes(b)
    b.bytes[0] = 9
    print(bx.s[0])
}
",
        ),
        (
            "mut_array_while_view_live",
            "\
fn slice_arr(a: [4]u8) -> []u8 { return a[0..2] }
fn main() {
    mut a := [u8(1), u8(2), u8(3), u8(4)]
    s := slice_arr(a)
    a[0] = 9
    print(s[0])
}
",
        ),
        (
            "return_view_from_local_struct",
            "\
struct SmallBuf { bytes: [8]u8, len: int in 0..=8 }
impl SmallBuf { fn as_bytes(self) -> []u8 { return self.bytes[0..self.len] } }
fn bad() -> []u8 {
    b := SmallBuf{bytes: [1, 2, 0, 0, 0, 0, 0, 0], len: 2}
    return b.as_bytes()
}
fn main() { print(bad()[0]) }
",
        ),
        (
            "return_view_from_temp_arg",
            "\
struct SmallBuf { bytes: [8]u8, len: int in 0..=8 }
impl SmallBuf { fn as_bytes(self) -> []u8 { return self.bytes[0..self.len] } }
fn make_buf() -> SmallBuf { return SmallBuf{bytes: [1, 2, 0, 0, 0, 0, 0, 0], len: 2} }
fn bad() -> []u8 {
    return make_buf().as_bytes()
}
fn main() { print(bad()[0]) }
",
        ),
        (
            "generic_bad_ptr_type_param",
            "\
fn bad_ptr[T](x: T) -> Ptr[T] {
    return Ptr(x)
}
fn main() {
    n := 5
    p := bad_ptr(n)
    print(*p)
}
",
        ),
        (
            "overlap_read_and_mut_borrowing_call",
            "\
struct SmallBuf { bytes: [8]u8, len: int in 0..=8 }
fn alias_read_mut(b: SmallBuf, mut m: SmallBuf) -> []u8 {
    m.bytes[0] = 9
    return b.bytes[0..b.len]
}
fn main() {
    mut b := SmallBuf{bytes: [1, 2, 0, 0, 0, 0, 0, 0], len: 2}
    s := alias_read_mut(b, mut b)
    print(s[0])
}
",
        ),
    ];

    for (name, src) in cases {
        let out = run_strict(name, &["check"], src);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success(),
            "expected `{name}` to be rejected, but check succeeded"
        );
        assert!(
            !stderr.contains("expected ") && !stderr.contains("does not exist"),
            "`{name}` failed with syntax error instead of check error:\n{stderr}"
        );
    }
}

#[test]
fn view_returned_from_struct_or_array_param_rejects_temps_and_local_copies() {
    let cases: &[(&str, &str)] = &[
        (
            "bind_view_from_temp_arg",
            "\
struct SmallBuf { bytes: [8]u8, len: int in 0..=8 }
impl SmallBuf { fn as_bytes(self) -> []u8 { return self.bytes[0..self.len] } }
fn make_small() -> SmallBuf { return SmallBuf{bytes: [1, 2, 0, 0, 0, 0, 0, 0], len: 2} }
fn main() {
    s := make_small().as_bytes()
    print(s[0])
}
",
        ),
        (
            "return_view_from_temp_struct_lit",
            "\
struct SmallBuf { bytes: [8]u8, len: int in 0..=8 }
impl SmallBuf { fn as_bytes(self) -> []u8 { return self.bytes[0..self.len] } }
fn bad() -> []u8 {
    return SmallBuf{bytes: [1, 2, 0, 0, 0, 0, 0, 0], len: 2}.as_bytes()
}
fn main() { print(bad()[0]) }
",
        ),
        (
            "return_view_from_temp_array_lit",
            "\
fn arr4_slice(a: [4]u8) -> []u8 { return a[1..3] }
fn bad() -> []u8 {
    return arr4_slice([u8(65), 66, 67, 68])
}
fn main() { print(bad()[0]) }
",
        ),
        (
            "return_fixed_array_slice_from_read_local",
            "\
struct Holder { xs: [..]u8, bytes: [4]u8 }
fn via_read(h: Holder) -> []u8 {
    x := h
    return x.bytes[0..2]
}
fn main() {
    h := Holder{xs: list(1), bytes: [65, 66, 67, 68]}
    print(via_read(h)[0])
}
",
        ),
        (
            "return_fixed_array_slice_from_with_local",
            "\
struct SmallBuf { bytes: [8]u8, len: int in 0..=8 }
fn via_with(b: SmallBuf) -> []u8 {
    with x := b {
        return x.bytes[0..2]
    }
}
fn main() {
    b := SmallBuf{bytes: [65, 66, 0, 0, 0, 0, 0, 0], len: 2}
    print(via_with(b)[0])
}
",
        ),
        (
            "return_fixed_array_slice_from_for_local",
            "\
struct Holder { xs: [..]u8, bytes: [4]u8 }
fn via_for(xs: [..]Holder) -> Option[[]u8] {
    for x in xs {
        return x.bytes[0..2]
    }
    return None
}
fn main() {
    hs := list(Holder{xs: list(1), bytes: [65, 66, 67, 68]})
    if s := via_for(hs) { print(s[0]) }
}
",
        ),
    ];

    for (name, src) in cases {
        let out = run_strict(name, &["check"], src);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success(),
            "expected `{name}` to be rejected, but check succeeded"
        );
        assert!(
            !stderr.contains("expected ") && !stderr.contains("does not exist"),
            "`{name}` failed with syntax error instead of check error:\n{stderr}"
        );
    }
}

#[test]
fn view_returned_from_struct_or_array_param_rejects_non_borrowing_fn_escapes() {
    let cases: &[(&str, &str)] = &[
        (
            "one_hop_void_fn_struct_view_to_mut_param",
            "\
struct SmallBuf { bytes: [8]u8, len: int in 0..=8 }
struct SliceBox { s: []u8 }
fn bad(b: SmallBuf, mut out: SliceBox) {
    out = SliceBox{s: b.bytes[0..b.len]}
}
fn main() {
    b := SmallBuf{bytes: [1, 2, 0, 0, 0, 0, 0, 0], len: 2}
    mut out := SliceBox{s: b.bytes[0..1]}
    bad(b, mut out)
    print(out.s[0])
}
",
        ),
        (
            "one_hop_int_fn_array_view_to_mut_param",
            "\
struct SliceBox { s: []u8 }
fn bad(a: [4]u8, mut out: SliceBox) -> int {
    out = SliceBox{s: a[0..2]}
    return 1
}
fn main() {
    a := [u8(1), u8(2), u8(3), u8(4)]
    mut out := SliceBox{s: a[0..1]}
    _ := bad(a, mut out)
    print(out.s[0])
}
",
        ),
        (
            "one_hop_void_fn_ptr_to_mutptr_param",
            "\
struct SmallBuf { bytes: [8]u8, len: int in 0..=8 }
struct PtrBox { p: Ptr[u8] }
fn bad(b: SmallBuf, out: MutPtr[PtrBox]) {
    *out = PtrBox{p: Ptr(b.bytes[0])}
}
fn main() {
    b := SmallBuf{bytes: [1, 2, 0, 0, 0, 0, 0, 0], len: 2}
    mut out := PtrBox{p: Ptr(b.bytes[0])}
    bad(b, mut out)
    print(*out.p)
}
",
        ),
        (
            "two_hop_void_fn_via_as_bytes_to_mut_param",
            "\
struct SmallBuf { bytes: [8]u8, len: int in 0..=8 }
struct SliceBox { s: []u8 }
fn as_bytes(b: SmallBuf) -> []u8 { return b.bytes[0..b.len] }
fn forward(b: SmallBuf, mut out: SliceBox) {
    out = SliceBox{s: as_bytes(b)}
}
fn main() {
    b := SmallBuf{bytes: [1, 2, 0, 0, 0, 0, 0, 0], len: 2}
    mut out := SliceBox{s: b.bytes[0..1]}
    forward(b, mut out)
    print(out.s[0])
}
",
        ),
        (
            "two_hop_void_fn_via_first_ptr_to_mut_param",
            "\
struct SmallBuf { bytes: [8]u8, len: int in 0..=8 }
struct PtrBox { p: Ptr[u8] }
fn first_ptr(b: SmallBuf) -> Ptr[u8] { return Ptr(b.bytes[0]) }
fn forward(b: SmallBuf, mut out: PtrBox) {
    out = PtrBox{p: first_ptr(b)}
}
fn main() {
    b := SmallBuf{bytes: [1, 2, 0, 0, 0, 0, 0, 0], len: 2}
    mut out := PtrBox{p: Ptr(b.bytes[0])}
    forward(b, mut out)
    print(*out.p)
}
",
        ),
        (
            "two_hop_void_fn_via_mut_capturing_closure",
            "\
struct SmallBuf { bytes: [8]u8, len: int in 0..=8 }
struct SliceBox { s: []u8 }
fn as_bytes(b: SmallBuf) -> []u8 { return b.bytes[0..b.len] }
fn run_cb(b: SmallBuf, mut cb: mut fn([]u8)) {
    cb(as_bytes(b))
}
fn main() {
    b := SmallBuf{bytes: [1, 2, 0, 0, 0, 0, 0, 0], len: 2}
    mut saved := SliceBox{s: b.bytes[0..1]}
    mut cb := mut (s: []u8) => { saved = SliceBox{s: s} }
    run_cb(b, mut cb)
    print(saved.s[0])
}
",
        ),
        (
            "two_hop_void_fn_via_opaque_fn_param",
            "\
struct SmallBuf { bytes: [8]u8, len: int in 0..=8 }
struct SliceBox { s: []u8 }
fn forward_opaque(b: SmallBuf, f: fn(SmallBuf) -> []u8, mut out: SliceBox) {
    out = SliceBox{s: f(b)}
}
fn as_bytes(b: SmallBuf) -> []u8 { return b.bytes[0..b.len] }
fn main() {
    b := SmallBuf{bytes: [1, 2, 0, 0, 0, 0, 0, 0], len: 2}
    mut out := SliceBox{s: b.bytes[0..1]}
    forward_opaque(b, as_bytes, mut out)
    print(out.s[0])
}
",
        ),
        (
            "two_hop_void_fn_via_concept_method",
            "\
struct SmallBuf { bytes: [8]u8, len: int in 0..=8 }
struct SliceBox { s: []u8 }
concept BytesView { fn as_bytes(self) -> []u8 }
impl SmallBuf { fn as_bytes(self) -> []u8 { return self.bytes[0..self.len] } }
fn forward_concept[T: BytesView](b: T, mut out: SliceBox) {
    out = SliceBox{s: b.as_bytes()}
}
fn main() {
    b := SmallBuf{bytes: [1, 2, 0, 0, 0, 0, 0, 0], len: 2}
    mut out := SliceBox{s: b.bytes[0..1]}
    forward_concept(b, mut out)
    print(out.s[0])
}
",
        ),
    ];

    for (name, src) in cases {
        let out = run_strict(name, &["check"], src);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success(),
            "expected `{name}` to be rejected, but check succeeded"
        );
        assert!(
            !stderr.contains("expected ") && !stderr.contains("does not exist"),
            "`{name}` failed with syntax error instead of check error:\n{stderr}"
        );
    }
}
