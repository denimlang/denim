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
    mut xs := [..]int{10, 20}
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
    mut xs := [..]int{10, 20}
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
    mut xs := [..]int{10, 20}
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
    mut b := Box{xs: [..]int{10, 20}}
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
    mut b := Box{xs: [..]int{10, 20}}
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
    mut b := Box{xs: [..]int{10, 20}}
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
    mut a := [..]int{1, 2, 3}
    mut b := [..]int{10, 20, 30}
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
    mut ps := [..]Ptr[int]{Ptr(y)}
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
    mut ps := [..]Ptr[int]{Ptr(y)}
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
    mut xs := [..]Range{Range{lo: 1, hi: 10}, Range{lo: 2, hi: 50}}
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
    mut xs := [..]Range{Range{lo: 1, hi: 10}}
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
