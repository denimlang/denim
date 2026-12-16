//! Prover soundness tests for aliasing invalidation, wrapping arithmetic, slices, and nested loops.

use denim_mir::{CheckKind, MirStmt};

use super::{checks_in_fn, prove_src};

#[test]
fn mutation_and_aliasing_invalidation_is_sound() {
    let src = "\
fn bump(mut n: int) {
    n = 999
}

fn invalidated_by_call(a: []int) -> int {
    mut i := 0
    if i < a.len {
        bump(mut i)
        return a[i]
    }
    return 0
}

fn preserved_for_fixed_local_across_call(a: []int, i: int) -> int {
    mut dummy := 0
    if i >= 0 && i < a.len {
        bump(mut dummy)
        return a[i]
    }
    return 0
}

fn invalidated_by_mut_bool_stale(a: []int, mut i: int) -> int {
    ok := i >= 0 && i < a.len
    i = 100
    if ok {
        return a[i]
    }
    return 0
}

fn aliased_mut_params(mut x: int, mut y: int, a: []int) -> int {
    if x >= 0 && x < a.len {
        y = 999
        return a[x]
    }
    return 0
}
";
    let (_, summary) = prove_src("mutation.den", src);

    // `invalidated_by_call`: `bump(mut i)` invalidates `i` -> `a[i]` MUST NOT be proved!
    let ic = checks_in_fn(&summary, "invalidated_by_call");
    assert!(ic.iter().any(|e| e.kind == CheckKind::Bounds && !e.proved));

    // `preserved_for_fixed_local_across_call`: `i` is fixed and never addr-taken -> `a[i]` IS proved!
    let pf = checks_in_fn(&summary, "preserved_for_fixed_local_across_call");
    assert!(
        pf.iter().all(|e| e.proved),
        "fixed local should survive call: {pf:#?}"
    );

    // `invalidated_by_mut_bool_stale`: `i` changed after `ok` was computed -> `a[i]` MUST NOT be proved!
    let st = checks_in_fn(&summary, "invalidated_by_mut_bool_stale");
    assert!(st.iter().any(|e| e.kind == CheckKind::Bounds && !e.proved));

    // `aliased_mut_params`: writing `*y` when two Ptr params exist must invalidate `*x`!
    let am = checks_in_fn(&summary, "aliased_mut_params");
    assert!(am.iter().any(|e| e.kind == CheckKind::Bounds && !e.proved));
}

#[test]
fn proves_unreachable_panic_and_keeps_reachable_panic() {
    let src = "\
fn dead_panic(x: int) -> int {
    if x >= 0 {
        if x < 0 {
            panic(\"impossible\")
        }
        return x
    }
    return 0
}

fn live_panic(x: int) -> int {
    if x < 0 {
        panic(\"negative\")
    }
    return x
}

fn option_match_dead_panic() -> int {
    o := Some(42)
    return switch o {
    case Some(v): v
    case None: panic(\"never\")
    }
}
";
    let (_, summary) = prove_src("panic.den", src);

    let dp = checks_in_fn(&summary, "dead_panic");
    assert_eq!(dp.len(), 1);
    assert_eq!(dp[0].kind, CheckKind::Panic);
    assert!(dp[0].proved, "contradictory-branch panic should be proved");

    let lp = checks_in_fn(&summary, "live_panic");
    assert_eq!(lp.len(), 1);
    assert_eq!(lp[0].kind, CheckKind::Panic);
    assert!(!lp[0].proved, "reachable panic must NOT be proved");

    let op = checks_in_fn(&summary, "option_match_dead_panic");
    assert_eq!(op.len(), 1);
    assert_eq!(op[0].kind, CheckKind::Panic);
    assert!(
        op[0].proved,
        "Some(42) matching None branch should be proved unreachable"
    );
}

#[test]
fn mir_checks_are_marked_proved_in_place_and_reachable_counts_match() {
    let src = "\
fn unused_helper(a: []int, i: int) -> int {
    return a[i]
}

fn main() {
    arr := [1, 2, 3]
    for i in 0..arr.len {
        print(\"{arr[i]}\")
    }
}
";
    let (mir, summary) = prove_src("reach.den", src);

    // Module-wide includes `unused_helper`'s unproved check.
    assert!(summary.runtime_checks >= 1);
    // Reachable from `main` has 0 runtime checks (all proved!).
    let rc = summary.reachable_counts(&mir);
    assert_eq!(rc.runtime_checks, 0);
    assert!(rc.proved_checks >= 2);
    assert_eq!(rc.total_checks, rc.proved_checks);

    // Verify MIR statements in `main` actually have `proved: true`.
    let main_fn = mir.functions.iter().find(|f| f.name == "main").unwrap();
    for bb in &main_fn.blocks {
        for stmt in &bb.stmts {
            if let MirStmt::Check { proved, .. } = stmt {
                assert!(*proved, "expected main check to be marked proved in MIR");
            }
        }
    }
}

#[test]
fn proves_const_ref_and_struct_field_bounds() {
    let src = "\
const LIMIT = 4

struct Cursor {
    pos: int
}

fn use_const() -> int {
    arr := [10, 20, 30, 40]
    mut sum := 0
    for i in 0..LIMIT {
        _ := arr[i]
        sum = arr[i]
    }
    return sum
}

fn read_at(c: Cursor, buf: []u8) -> u8 {
    if c.pos >= 0 && c.pos < buf.len {
        return buf[c.pos]
    }
    return u8(0)
}
";
    let (_, summary) = prove_src("const_struct.den", src);
    assert_eq!(
        summary.runtime_checks, 0,
        "expected all const & struct field checks proved: {:#?}",
        summary.entries
    );
}

const WRAP_NEG_SHIFT_SRC: &str = "\
fn wrapping_loop_must_not_prove_unreachable_panic() -> w8 {
    mut x := w8(250)
    for _ in 0..10 {
        x += w8(1)
    }
    if x < w8(200) {
        panic(\"wrapped\")
    }
    return x
}

fn neg_min_i8_unsafe(x: i8) -> i8 {
    return -x
}

fn neg_min_i8_safe(x: i8) -> i8 {
    if x > i8(-128) {
        return -x
    }
    return i8(0)
}

fn neg_int_safe_gt_i32_min(x: int) -> int {
    if x > -2147483648 {
        return -x
    }
    return 0
}

fn neg_int_unsafe_ge_i32_min(x: int) -> int {
    if x >= -2147483648 {
        return -x
    }
    return 0
}

fn sub_u8_unsafe(a: u8, b: u8) -> u8 {
    return a - b
}

fn sub_u8_safe(a: u8, b: u8) -> u8 {
    if a >= b {
        return a - b
    }
    return u8(0)
}

fn shl_boundaries(a: i32, b: u8, s: int) -> i32 {
    mut r := i32(0)
    if a == i32(-1) && s == 31 {
        r = a << s
    }
    if b == u8(127) && s == 1 {
        _ := b << s
    }
    return r
}

fn shl_unsafe(a: i32, b: u8, s: int) -> i32 {
    mut r := i32(0)
    if a == i32(1) && s == 31 {
        r = a << s
    }
    if b == u8(200) && s == 1 {
        _ := b << s
    }
    return r
}
";

#[test]
fn soundness_wrapping_loops_negation_shifts_and_unsigned_sub() {
    let (_, summary) = prove_src("edge_soundness_arith.den", WRAP_NEG_SHIFT_SRC);

    let wl = checks_in_fn(&summary, "wrapping_loop_must_not_prove_unreachable_panic");
    assert!(
        wl.iter().any(|e| e.kind == CheckKind::Panic && !e.proved),
        "wrapping loop must NOT prove panic unreachable: {wl:#?}"
    );
    assert!(
        checks_in_fn(&summary, "neg_min_i8_unsafe")
            .iter()
            .all(|e| !e.proved)
    );
    assert!(
        checks_in_fn(&summary, "neg_min_i8_safe")
            .iter()
            .all(|e| e.proved)
    );
    assert!(
        checks_in_fn(&summary, "neg_int_safe_gt_i32_min")
            .iter()
            .all(|e| e.proved)
    );
    assert!(
        checks_in_fn(&summary, "neg_int_unsafe_ge_i32_min")
            .iter()
            .all(|e| !e.proved)
    );
    assert!(
        checks_in_fn(&summary, "sub_u8_unsafe")
            .iter()
            .all(|e| !e.proved)
    );
    assert!(
        checks_in_fn(&summary, "sub_u8_safe")
            .iter()
            .all(|e| e.proved)
    );
    let sb = checks_in_fn(&summary, "shl_boundaries");
    assert!(
        sb.iter()
            .filter(|e| e.kind == CheckKind::ShiftRange)
            .all(|e| e.proved),
        "shift-range checks in shl_boundaries should stay proved: {sb:#?}"
    );
    // Gap 4 (variable `<<`, M5d): ShlNoOverflow with a non-constant shift stays at runtime
    // until certify supports variable shift bounds.
    assert_eq!(
        sb.iter()
            .filter(|e| e.kind == CheckKind::Overflow && !e.proved)
            .count(),
        2,
        "variable-shift ShlNoOverflow checks must stay runtime until M5d: {sb:#?}"
    );
    let su = checks_in_fn(&summary, "shl_unsafe");
    assert_eq!(
        su.iter()
            .filter(|e| e.kind == CheckKind::Overflow && !e.proved)
            .count(),
        2,
        "both overflowing shifts must remain unproved: {su:#?}"
    );
}

#[test]
fn soundness_inclusive_slice_loops_and_alias_writes() {
    let src = "\
fn inclusive_slice_safe_and_unsafe(a: []int, n: int) -> int {
    mut res := 0
    if n >= 0 && n < a.len {
        sub := a[0..=n]
        res = sub[n]
    }
    if n >= 0 && n <= a.len {
        _ := a[0..=n]
    }
    return res
}

fn infinite_loop_with_break_and_continue(a: []int) -> w64 {
    mut s := w64(0)
    mut i := 0
    for {
        if i >= a.len {
            break
        }
        if a[i] == 0 {
            i += 1
            continue
        }
        _ := a[i]
        i += 1
        s += w64(1)
    }
    return s
}

fn mut_param_while_loop(mut i: int, n: int) {
    for i < n {
        i += 1
    }
}

fn for_mut_array_alias_write_invalidates_deref() -> int {
    mut arr := [1, 2, 3]
    mut out := 0
    for mut x in arr {
        if x > 0 {
            arr[0] = 0
            out = 10 / x
        }
    }
    return out
}
";
    let (_, summary) = prove_src("edge_soundness_loops.den", src);

    let is = checks_in_fn(&summary, "inclusive_slice_safe_and_unsafe");
    assert_eq!(is.len(), 3);
    assert!(
        is[0].proved,
        "a[0..=n] with 0 <= n < a.len should be proved"
    );
    assert!(is[1].proved, "sub[n] with sub = a[0..=n] should be proved");
    assert!(!is[2].proved, "a[0..=n] with n <= a.len must NOT be proved");
    assert!(
        checks_in_fn(&summary, "infinite_loop_with_break_and_continue")
            .iter()
            .all(|e| e.proved)
    );
    assert!(
        checks_in_fn(&summary, "mut_param_while_loop")
            .iter()
            .all(|e| e.proved)
    );

    let alias = checks_in_fn(&summary, "for_mut_array_alias_write_invalidates_deref");
    assert!(
        alias
            .iter()
            .any(|e| e.kind == CheckKind::DivZero && !e.proved),
        "arr[0] = 0 must invalidate Deref(x): {alias:#?}"
    );
}

#[test]
fn phase3_nested_loops_counters_mut_views_and_slice_soundness() {
    let src = "\
fn nested_matrix_bounds(a: [2][2]int) -> int {
    mut last := 0
    for i in 0..2 {
        for j in 0..2 {
            last = a[i][j]
        }
    }
    return last
}

fn loop_counter_dynamic_view(xs: []int) -> int {
    mut count := 0
    for i in 0..xs.len {
        if xs[i] > 0 {
            count += 1
        }
    }
    return count
}

fn mut_view_element_write_keeps_len(mut xs: []int) {
    for i in 0..xs.len {
        xs[i] = i
    }
}

fn reversed_inclusive_slice_not_proved(a: [3]int, lo: int, hi: int) -> int {
    if lo == 2 && hi == 1 {
        s := a[lo..=hi]
        return s.len
    }
    return 0
}

fn embedded_nul_string_len_sound(b: int) -> int {
    s := \"\\01\"
    if s.len == 2 {
        return 1
    }
    return 10 / b
}
";
    let (_, summary) = prove_src("phase3.den", src);

    assert!(
        checks_in_fn(&summary, "nested_matrix_bounds")
            .iter()
            .all(|e| e.proved),
        "all checks in nested_matrix_bounds should be proved: {:#?}",
        checks_in_fn(&summary, "nested_matrix_bounds")
    );
    assert!(
        checks_in_fn(&summary, "loop_counter_dynamic_view")
            .iter()
            .all(|e| e.proved),
        "all checks in loop_counter_dynamic_view should be proved: {:#?}",
        checks_in_fn(&summary, "loop_counter_dynamic_view")
    );
    assert!(
        checks_in_fn(&summary, "mut_view_element_write_keeps_len")
            .iter()
            .all(|e| e.proved),
        "all checks in mut_view_element_write_keeps_len should be proved: {:#?}",
        checks_in_fn(&summary, "mut_view_element_write_keeps_len")
    );
    let rev = checks_in_fn(&summary, "reversed_inclusive_slice_not_proved");
    assert_eq!(rev.len(), 1);
    assert!(!rev[0].proved, "a[2..=1] must NOT be proved safe: {rev:#?}");
    assert!(
        checks_in_fn(&summary, "embedded_nul_string_len_sound")
            .iter()
            .all(|e| e.proved),
        "prover must know \\01 has length 2: {:#?}",
        checks_in_fn(&summary, "embedded_nul_string_len_sound")
    );
}

#[test]
fn clean_loop_termination_certifies_without_rejections() {
    let src = r#"
fn is_sep(b: u8) -> bool {
    return b == 47
}

fn clean_loop(b: []u8) -> int {
    mut count := 0
    mut i := 0
    for i < b.len {
        for i < b.len && is_sep(b[i]) {
            i += 1
        }
        if i >= b.len {
            break
        }
        start := i
        for i < b.len && !is_sep(b[i]) {
            i += 1
        }
        end := i
        seg_len := end - start
        if seg_len == 1 && b[start] == 46 {
            continue
        }
        if seg_len == 2 && b[start] == 46 && b[start + 1] == 46 {
            continue
        }
        count += 1
    }
    return count
}
"#;
    let checked = denim_sema::check(src);
    assert!(checked.errors.is_empty(), "sema: {:?}", checked.errors);
    let mut mir = denim_mir::lower_with_options(
        "clean_repro.den",
        src,
        &checked.module,
        denim_mir::LowerOptions {
            check_termination: true,
            check_std_termination: false,
        },
    );
    let (_, cert) = crate::prove_module_with_cert(&mut mir);
    let report = denim_certify::certify_module(&mut mir, &cert);
    assert_eq!(
        report.rejected_checks, 0,
        "prover must not produce uncertified checks: {:?}",
        report.rejections
    );
}

#[test]
fn split_list_rem_guard_certifies_without_rejections() {
    let src = r#"
struct Sp {
    rest: string
    sep: string
}

pub fn find_pos(s: string, sub: string) -> Option[int in 0..=s.len - sub.len] {
    if sub.len == 0 {
        return Some(0)
    }
    if sub.len > s.len {
        return None
    }
    sb := []u8(s)
    nb := []u8(sub)
    limit := s.len - sub.len
    mut i := 0
    for i <= limit {
        if sb[i..i + nb.len] == nb {
            return Some(i)
        }
        i += 1
    }
    return None
}

fn sp_list(sp: Sp) -> [..]string {
    mut out := [..]string{}
    s := sp.rest[..]
    if sp.sep.len == 0 {
        return out
    }
    sep := sp.sep[..]
    mut pos := 0
    for pos < s.len {
        switch find_pos(s[pos..s.len], sep) {
            case Some(i):
                rem := s.len - pos
                if sep.len <= rem && i <= rem - sep.len {
                    out.push(s[pos..pos + i])
                    pos += i + sep.len
                } else {
                    break
                }
            case None:
                break
        }
    }
    out.push(s[pos..s.len])
    return out
}
"#;
    let checked = denim_sema::check(src);
    assert!(checked.errors.is_empty(), "sema: {:?}", checked.errors);
    let mut mir = denim_mir::lower_with_options(
        "split_repro.den",
        src,
        &checked.module,
        denim_mir::LowerOptions {
            check_termination: true,
            check_std_termination: false,
        },
    );
    let (_, cert) = crate::prove_module_with_cert(&mut mir);
    let report = denim_certify::certify_module(&mut mir, &cert);
    assert_eq!(
        report.rejected_checks, 0,
        "prover must not produce uncertified checks: {:?}",
        report.rejections
    );
}

#[test]
fn product_bounds_invalidate_on_factor_mutation_and_reject_off_by_one() {
    let src = "\
fn mutated_stride_must_not_prove(buf: []u8, n: int, stride_in: int) -> u8 {
    mut stride := stride_in
    if stride <= 0 || stride > 16 || n <= 0 || n > 1024 || buf.len < n * stride {
        return 0
    }
    stride = stride + 1
    return buf[(n - 1) * stride]
}

fn off_by_one_must_not_prove(buf: []u8, n: int, stride: int) -> u8 {
    if stride <= 0 || stride > 16 || n <= 0 || n > 1024 || buf.len < n * stride {
        return 0
    }
    return buf[n * stride]
}
";
    let (_, summary) = prove_src("product_soundness.den", src);
    for fn_name in ["mutated_stride_must_not_prove", "off_by_one_must_not_prove"] {
        let checks = checks_in_fn(&summary, fn_name);
        assert!(
            checks
                .iter()
                .any(|e| e.kind == CheckKind::Bounds && !e.proved),
            "expected out-of-bounds product index in `{fn_name}` to remain unproved: {checks:#?}"
        );
    }
}
