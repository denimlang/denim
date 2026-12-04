use proto_mir::{CheckKind, MirStmt, lower};
use proto_sema::{check, render_errors};

use crate::{FnSummary, ParamNeed, ParamWriteEffect, ProofSummary, prove_module, prove_module_with_summaries};

fn prove_src(file_name: &str, src: &str) -> (proto_mir::MirModule, ProofSummary) {
    let checked = check(src);
    assert!(
        checked.errors.is_empty(),
        "unexpected sema errors:\n{}",
        render_errors(file_name, src, &checked.errors)
    );
    let mut mir = lower(file_name, src, &checked.module);
    let summary = prove_module(&mut mir);
    (mir, summary)
}

fn checks_in_fn<'a>(summary: &'a ProofSummary, fn_name: &str) -> Vec<&'a crate::CheckReportEntry> {
    summary
        .entries
        .iter()
        .filter(|e| e.fn_name == fn_name)
        .collect()
}

#[test]
fn proves_for_range_over_view_len_indexing_and_step() {
    let src = "\
fn sum_indexed(a: []int) -> int {
    mut s := w64(0)
    for i in 0..a.len {
        _ := a[i]
        s += w64(1)
    }
    return int(s)
}
";
    let (_, summary) = prove_src("range_view.pk", src);
    let entries = checks_in_fn(&summary, "sum_indexed");
    // Bounds check on `a[i]` AND step `i + 1` overflow check must both be proved!
    assert!(
        entries
            .iter()
            .any(|e| e.kind == CheckKind::Bounds && e.proved),
        "expected a[i] bounds check proved: {entries:#?}"
    );
    assert!(
        entries
            .iter()
            .any(|e| e.kind == CheckKind::Overflow && e.proved),
        "expected loop step i + 1 overflow check proved: {entries:#?}"
    );
    // `int(s)` converts u64/w64 -> int; s is unknown after loop so conv check stays runtime.
    assert!(
        entries
            .iter()
            .any(|e| e.kind == CheckKind::ConvRange && !e.proved),
        "expected int(s) conv check to remain runtime: {entries:#?}"
    );
}

#[test]
fn proves_for_each_over_array_and_view_completely() {
    let src = "\
fn count_view(xs: []u8) -> w64 {
    mut n := w64(0)
    for x in xs {
        n += x
    }
    return n
}

fn count_arr() -> w64 {
    arr := [u8(1), u8(2), u8(3), u8(4)]
    mut n := w64(0)
    for x in arr {
        n += x
    }
    return n
}
";
    let (_, summary) = prove_src("foreach.pk", src);
    assert!(summary.total_checks >= 4);
    assert_eq!(
        summary.runtime_checks, 0,
        "expected all checks proved in for-each loops: {:#?}",
        summary.entries
    );
}

#[test]
fn proves_inclusive_and_exclusive_range_loop_steps_for_arbitrary_bounds() {
    let src = "\
fn loops(a: int, b: int) -> w64 {
    mut count := w64(0)
    for _ in a..b {
        count += w64(1)
    }
    for _ in a..=b {
        count += w64(1)
    }
    return count
}
";
    let (_, summary) = prove_src("inc_exc.pk", src);
    assert_eq!(summary.total_checks, 2);
    assert_eq!(
        summary.runtime_checks, 0,
        "expected both exclusive and inclusive loop step checks proved: {:#?}",
        summary.entries
    );
}

#[test]
fn proves_if_guarded_indexing_with_short_circuit_and_or_not() {
    let src = "\
fn get_and(a: []int, i: int) -> int {
    if i >= 0 && i < a.len {
        return a[i]
    }
    return 0
}

fn get_or_early(a: []int, i: int) -> int {
    if i < 0 || i >= a.len {
        return 0
    }
    return a[i]
}

fn get_not(a: []int, i: int) -> int {
    bad := i < 0 || i >= a.len
    if !bad {
        return a[i]
    }
    return 0
}

fn get_first_nonempty(a: []int) -> int {
    if a.len == 0 {
        return 0
    }
    return a[0]
}

fn get_div_and_index(a: []int, i: int, d: int) -> int {
    if d != 0 && i >= 0 && i < a.len {
        if d > 0 {
            return a[i] / d
        }
    }
    return 0
}
";
    let (_, summary) = prove_src("guards.pk", src);
    assert_eq!(
        summary.runtime_checks, 0,
        "expected all guarded checks proved: {:#?}",
        summary.entries
    );
}

#[test]
fn proves_div_zero_and_div_overflow_guards_and_rejects_unguarded() {
    let src = "\
fn safe_div(a: int, b: int) -> int {
    if b > 0 {
        return a / b
    }
    return 0
}

fn div_nonzero_only(a: int, b: int) -> int {
    if b != 0 {
        return a / b
    }
    return 0
}

fn div_branch_join_nonzero(a: int, flag: bool) -> int {
    mut d := 2
    if flag {
        d = -3
    }
    if a >= 0 {
        return a / d
    }
    return 0
}

fn unsafe_div(a: int, b: int) -> int {
    return a / b
}
";
    let (_, summary) = prove_src("div.pk", src);

    // `safe_div`: b > 0 proves BOTH NonZero and DivNoOverflow!
    for e in checks_in_fn(&summary, "safe_div") {
        assert!(e.proved, "safe_div check should be proved: {e:#?}");
    }

    // `div_nonzero_only`: b != 0 proves NonZero, but NOT DivNoOverflow (a could be INT_MIN, b could be -1)!
    let dno = checks_in_fn(&summary, "div_nonzero_only");
    assert!(dno.iter().any(|e| e.kind == CheckKind::DivZero && e.proved));
    assert!(dno.iter().any(|e| e.kind == CheckKind::Overflow && !e.proved));

    // `div_branch_join_nonzero`: d in {2, -3} -> nonzero, and a >= 0 -> no overflow!
    for e in checks_in_fn(&summary, "div_branch_join_nonzero") {
        assert!(
            e.proved,
            "div_branch_join_nonzero check should be proved: {e:#?}"
        );
    }

    // `unsafe_div`: neither check is proved.
    let ud = checks_in_fn(&summary, "unsafe_div");
    assert_eq!(ud.len(), 2);
    assert!(ud.iter().all(|e| !e.proved && e.reason.is_some()));
}

#[test]
fn int_target_independence_soundness_never_assumes_32bit_for_unknown_int() {
    let src = "\
fn int_to_i32_unknown(x: int) -> i32 {
    return i32(x)
}

fn int_to_i32_checked(x: int) -> i32 {
    if x >= -1000 && x <= 1000 {
        return i32(x)
    }
    return i32(0)
}

fn int_add_unknown(x: int) -> int {
    return x + 1
}

fn int_shift_30() -> int {
    a := 1
    return a << 30
}

fn int_shift_31_overflow(s: int) -> int {
    if s == 31 {
        return 1 << s
    }
    return 0
}

fn int_shift_post_check_does_not_assume_lt_32(x: int, s: int) -> i32 {
    _ := x >> s
    return i32(s)
}

fn int_conv_post_check_does_not_assume_i32(x: i64) -> i32 {
    y := int(x)
    return i32(y)
}
";
    let (_, summary) = prove_src("int_soundness.pk", src);

    // Unknown `int` -> `i32` MUST NOT be proved (on 64-bit targets, `x` can exceed `i32`).
    let u = checks_in_fn(&summary, "int_to_i32_unknown");
    assert_eq!(u.len(), 1);
    assert!(!u[0].proved, "unknown int -> i32 must NOT be proved");

    // Bounded `int` in -1000..=1000 -> `i32` MUST be proved.
    let c = checks_in_fn(&summary, "int_to_i32_checked");
    assert_eq!(c.len(), 1);
    assert!(c[0].proved, "bounded int -> i32 must be proved");

    // `x + 1` for unknown `int` MUST NOT be proved.
    let a = checks_in_fn(&summary, "int_add_unknown");
    assert_eq!(a.len(), 1);
    assert!(!a[0].proved, "unknown int + 1 must NOT be proved");

    // `1 << 30` fits in 32-bit `int` (and every wider `int`) -> BOTH ShiftRange and ShlNoOverflow proved!
    let s30 = checks_in_fn(&summary, "int_shift_30");
    assert!(s30.iter().all(|e| e.proved), "1 << 30 should be proved: {s30:#?}");

    // `1 << 31` overflows 32-bit `int` -> ShiftRange proved (31 < 32), ShlNoOverflow NOT proved!
    let s31 = checks_in_fn(&summary, "int_shift_31_overflow");
    assert!(s31.iter().any(|e| e.kind == CheckKind::ShiftRange && e.proved));
    assert!(s31.iter().any(|e| e.kind == CheckKind::Overflow && !e.proved));

    // After `x >> s` on `int`, `s` could be 40 on 64-bit, or actually wait: 40 still fits in i32,
    // wait: `s` is `int`, on 64-bit `s` could be 40 which fits in i32, what about `u8`? No, 40 fits in u8 too.
    // Wait: `s` has type `int`, ShiftInRange for `int` does NOT narrow `s` to `< 32` so `s` has `[0, +inf)`,
    // therefore `i32(s)` MUST NOT be proved (good!).
    let post_sh = checks_in_fn(&summary, "int_shift_post_check_does_not_assume_lt_32");
    assert!(
        post_sh
            .iter()
            .any(|e| e.kind == CheckKind::ConvRange && !e.proved),
        "ShiftInRange on int must not assume s < 32: {post_sh:#?}"
    );

    // After `y := int(x)` from `i64`, on 64-bit `y` can be 3_000_000_000 > i32::MAX, so `i32(y)` MUST NOT be proved!
    let post_cv = checks_in_fn(&summary, "int_conv_post_check_does_not_assume_i32");
    assert_eq!(post_cv.len(), 2);
    assert!(
        post_cv.iter().all(|e| !e.proved),
        "int(i64) followed by i32(int) must leave both checks unproved: {post_cv:#?}"
    );
}

#[test]
fn proves_binary_search_countdown_slice_modulo_and_mask_patterns() {
    let src = "\
fn bsearch(a: []int, target: int) -> int {
    mut lo := 0
    mut hi := a.len
    for lo < hi {
        mid := lo + (hi - lo) / 2
        v := a[mid]
        if v == target {
            return mid
        } else if v < target {
            lo = mid + 1
        } else {
            hi = mid
        }
    }
    return -1
}

fn countdown(a: []int) -> w64 {
    mut s := w64(0)
    mut i := a.len
    for i > 0 {
        i -= 1
        _ := a[i]
        s += w64(1)
    }
    return s
}

fn mod_index(a: []int, x: int) -> int {
    if a.len > 0 && x >= 0 {
        idx := x % a.len
        return a[idx]
    }
    return 0
}

fn mask_index(x: int) -> int {
    table := [10, 20, 30, 40, 50, 60, 70, 80]
    return table[x & 7]
}

fn safe_slice(a: []int, n: int) -> int {
    if n >= 1 && n <= a.len {
        sub := a[0..n]
        return sub[0]
    }
    return 0
}
";
    let (_, summary) = prove_src("patterns.pk", src);
    assert_eq!(
        summary.runtime_checks, 0,
        "expected every check in bsearch/countdown/mod/mask/slice to be proved: {:#?}",
        summary.entries
    );
}

#[test]
fn proves_post_check_reuse_and_narrowing_after_loop() {
    let src = "\
fn reuse_bounds(a: []int, i: int) -> int {
    x := a[i]
    y := a[i]
    return x ^ y
}

fn reuse_nonzero(a: int, b: int) -> int {
    if a >= 0 {
        q := a / b
        r := a % b
        return q ^ r
    }
    return 0
}

fn after_fixed_loop() -> int {
    arr := [10, 20, 30, 40, 50]
    mut i := 0
    for i < 5 {
        i += 1
    }
    return arr[i - 1]
}
";
    let (_, summary) = prove_src("reuse_narrow.pk", src);

    // `reuse_bounds`: first `a[i]` unproved, second `a[i]` proved!
    let rb = checks_in_fn(&summary, "reuse_bounds");
    assert_eq!(rb.len(), 2);
    assert!(!rb[0].proved);
    assert!(rb[1].proved);

    // `reuse_nonzero`: first DivZero unproved, second DivZero proved; both DivNoOverflow proved (a >= 0)!
    let rn = checks_in_fn(&summary, "reuse_nonzero");
    let div_zeros: Vec<_> = rn.iter().filter(|e| e.kind == CheckKind::DivZero).collect();
    assert_eq!(div_zeros.len(), 2);
    assert!(!div_zeros[0].proved);
    assert!(div_zeros[1].proved);
    assert!(
        rn.iter()
            .filter(|e| e.kind == CheckKind::Overflow)
            .all(|e| e.proved)
    );

    // `after_fixed_loop`: narrowing yields `i == 5`, proving `i - 1` and `arr[i - 1]`!
    let afl = checks_in_fn(&summary, "after_fixed_loop");
    assert!(
        afl.iter().all(|e| e.proved),
        "expected narrowing to prove post-loop index: {afl:#?}"
    );
}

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
    let (_, summary) = prove_src("mutation.pk", src);

    // `invalidated_by_call`: `bump(mut i)` invalidates `i` -> `a[i]` MUST NOT be proved!
    let ic = checks_in_fn(&summary, "invalidated_by_call");
    assert!(ic.iter().any(|e| e.kind == CheckKind::Bounds && !e.proved));

    // `preserved_for_fixed_local_across_call`: `i` is fixed and never addr-taken -> `a[i]` IS proved!
    let pf = checks_in_fn(&summary, "preserved_for_fixed_local_across_call");
    assert!(pf.iter().all(|e| e.proved), "fixed local should survive call: {pf:#?}");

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
    let (_, summary) = prove_src("panic.pk", src);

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
    assert!(op[0].proved, "Some(42) matching None branch should be proved unreachable");
}

#[test]
fn mir_checks_are_marked_proved_in_place_and_reachable_counts_match() {
    let src = "\
fn unused_helper(a: []int, i: int) -> int {
    return a[i]
}

fn main(env: Env) {
    arr := [1, 2, 3]
    for i in 0..arr.len {
        env.out.print(\"{arr[i]}\")
    }
}
";
    let (mir, summary) = prove_src("reach.pk", src);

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
    let (_, summary) = prove_src("const_struct.pk", src);
    assert_eq!(
        summary.runtime_checks, 0,
        "expected all const & struct field checks proved: {:#?}",
        summary.entries
    );
}

#[test]
fn soundness_wrapping_loops_negation_shifts_unsigned_sub_and_alias_writes() {
    let src = "\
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
    let (_, summary) = prove_src("edge_soundness.pk", src);

    // Wrapping loop: panic MUST stay unproved!
    let wl = checks_in_fn(&summary, "wrapping_loop_must_not_prove_unreachable_panic");
    assert!(
        wl.iter().any(|e| e.kind == CheckKind::Panic && !e.proved),
        "wrapping loop must NOT prove panic unreachable: {wl:#?}"
    );

    // Negation checks
    assert!(checks_in_fn(&summary, "neg_min_i8_unsafe").iter().all(|e| !e.proved));
    assert!(checks_in_fn(&summary, "neg_min_i8_safe").iter().all(|e| e.proved));
    assert!(checks_in_fn(&summary, "neg_int_safe_gt_i32_min").iter().all(|e| e.proved));
    assert!(checks_in_fn(&summary, "neg_int_unsafe_ge_i32_min").iter().all(|e| !e.proved));

    // Unsigned sub
    assert!(checks_in_fn(&summary, "sub_u8_unsafe").iter().all(|e| !e.proved));
    assert!(checks_in_fn(&summary, "sub_u8_safe").iter().all(|e| e.proved));

    // Shifts
    assert!(
        checks_in_fn(&summary, "shl_boundaries").iter().all(|e| e.proved),
        "valid shift boundaries should be proved"
    );
    let su = checks_in_fn(&summary, "shl_unsafe");
    assert_eq!(
        su.iter().filter(|e| e.kind == CheckKind::Overflow && !e.proved).count(),
        2,
        "both overflowing shifts must remain unproved: {su:#?}"
    );

    // Inclusive slice: first slice + `sub[n]` proved; second slice (`n <= a.len`) unproved!
    let is = checks_in_fn(&summary, "inclusive_slice_safe_and_unsafe");
    assert_eq!(is.len(), 3);
    assert!(is[0].proved, "a[0..=n] with 0 <= n < a.len should be proved");
    assert!(is[1].proved, "sub[n] with sub = a[0..=n] should be proved");
    assert!(!is[2].proved, "a[0..=n] with n <= a.len must NOT be proved");

    // Infinite loop with break/continue + mut param loop: all proved!
    assert!(
        checks_in_fn(&summary, "infinite_loop_with_break_and_continue")
            .iter()
            .all(|e| e.proved)
    );
    assert!(checks_in_fn(&summary, "mut_param_while_loop").iter().all(|e| e.proved));

    // `for mut x in arr` with `arr[0] = 0`: `10 / x` DivZero MUST stay unproved!
    let alias = checks_in_fn(&summary, "for_mut_array_alias_write_invalidates_deref");
    assert!(
        alias.iter().any(|e| e.kind == CheckKind::DivZero && !e.proved),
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
    let (_, summary) = prove_src("phase3.pk", src);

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
    assert!(
        !rev[0].proved,
        "a[2..=1] must NOT be proved safe: {rev:#?}"
    );
    assert!(
        checks_in_fn(&summary, "embedded_nul_string_len_sound")
            .iter()
            .all(|e| e.proved),
        "prover must know \\01 has length 2: {:#?}",
        checks_in_fn(&summary, "embedded_nul_string_len_sound")
    );
}

#[test]
fn chk13_return_intervals_and_param_relations() {
    let src = "\
fn clamp_byte(x: int) -> int {
    if x < 0 {
        return 0
    }
    if x > 255 {
        return 255
    }
    return x
}

fn safe_prefix_len(xs: []int, n: int) -> int {
    if n < 0 {
        return 0
    }
    if n > xs.len {
        return xs.len
    }
    return n
}

fn clamp_idx(xs: []int, i: int) -> int {
    if i >= 0 && i < xs.len {
        return i
    }
    if xs.len > 0 {
        return xs.len - 1
    }
    return -1
}

fn use_helpers(xs: []int, x: int) -> u8 {
    b := clamp_byte(x)
    out := u8(b)
    plen := safe_prefix_len(xs, x)
    _ := xs[0..plen]
    idx := clamp_idx(xs, x)
    if idx >= 0 {
        _ := xs[idx]
    }
    return out
}
";
    let (_, summary) = prove_src("chk13_ret.pk", src);
    assert_eq!(
        summary.runtime_checks, 0,
        "expected all checks proved via return interval & param-len relation: {:#?}",
        summary.entries
    );
}

#[test]
fn chk13_option_alloc_token_and_result_payload_facts() {
    let src = "\
struct Token {
    start: int
    end: int
}

struct Parser {
    pos: int
    toknext: int
}

enum ParseErr {
    NoMem
    BadInput
}

impl Parser {
    fn alloc_token(mut self, mut tokens: []Token) -> Option[int] {
        if self.toknext < 0 || self.toknext >= tokens.len {
            return None
        }
        idx := self.toknext
        self.toknext += 1
        return Some(idx)
    }

    fn parse_one(mut self, js: []u8, mut tokens: []Token) -> Result[int, ParseErr] {
        if self.pos < 0 || self.pos >= js.len {
            return Err(ParseErr.BadInput)
        }
        idx := self.alloc_token(mut tokens) or {
            return Err(ParseErr.NoMem)
        }
        _ := js[self.pos]
        tokens[idx].start = self.pos
        tokens[idx].end = self.pos
        return Ok(idx)
    }
}

fn use_parse_one(mut p: Parser, js: []u8, mut tokens: []Token) -> Result[int, ParseErr] {
    idx := p.parse_one(js, mut tokens)?
    return Ok(tokens[idx].start)
}

fn use_switch(mut p: Parser, mut tokens: []Token) -> int {
    return switch p.alloc_token(mut tokens) {
    case Some(idx): tokens[idx].start
    case None: -1
    }
}
";
    let (_, summary) = prove_src("chk13_alloc_token.pk", src);
    assert_eq!(
        summary.runtime_checks, 0,
        "expected alloc_token / parse_one / ? / or / switch checks all proved: {:#?}",
        summary.entries
    );
}

#[test]
fn chk13_option_partial_oob_must_not_prove() {
    let src = "\
fn maybe_bad_idx(xs: []int, flag: bool) -> Option[int] {
    if xs.len == 0 {
        return None
    }
    if flag {
        return Some(0)
    }
    return Some(xs.len)
}

fn caller(xs: []int, flag: bool) -> int {
    idx := maybe_bad_idx(xs, flag) or {
        return 0
    }
    return xs[idx]
}
";
    let (_, summary) = prove_src("chk13_partial_oob.pk", src);
    let c = checks_in_fn(&summary, "caller");
    assert!(
        c.iter().any(|e| e.kind == CheckKind::Bounds && !e.proved),
        "Some(xs.len) on one branch must NOT prove xs[idx]: {c:#?}"
    );
}

#[test]
fn chk13_mut_param_updates_preservation_and_aliasing_havoc() {
    let src = "\
struct Cursor {
    pos: int
    limit: int
}

fn bump_pos(mut c: Cursor) {
    if c.pos < c.limit {
        c.pos += 1
    }
}

fn clobber(mut x: int, v: int) {
    x = v
}

fn overwrite_second(mut a: int, mut b: int) {
    b = 999
}

fn swap(mut a: int, mut b: int) {
    t := a
    a = b
    b = t
}

fn safe_cursor(xs: []int) -> int {
    mut c := Cursor{ pos: 0, limit: xs.len }
    if c.pos < c.limit {
        bump_pos(mut c)
        // `c.limit` is unchanged (`== xs.len`) and `0 <= c.pos <= c.limit`.
        if c.pos < c.limit {
            return xs[c.pos]
        }
    }
    return 0
}

fn safe_swap(xs: []int) -> int {
    mut i := 0
    mut j := 999
    if xs.len > 0 {
        swap(mut i, mut j)
        return xs[j]
    }
    return 0
}

fn unsafe_after_clobber(xs: []int, v: int) -> int {
    mut i := 0
    if i < xs.len {
        clobber(mut i, v)
        return xs[i]
    }
    return 0
}

fn unsafe_aliased_mut_args(xs: []int) -> int {
    mut i := 0
    if i < xs.len {
        overwrite_second(mut i, mut i)
        return xs[i]
    }
    return 0
}
";
    let (mir, summary) = prove_src("chk13_mut.pk", src);
    assert!(
        checks_in_fn(&summary, "safe_cursor")
            .iter()
            .all(|e| e.proved),
        "safe_cursor should prove bounds via unchanged limit & pos >= old: {:#?}",
        checks_in_fn(&summary, "safe_cursor")
    );
    assert!(
        checks_in_fn(&summary, "safe_swap").iter().all(|e| e.proved),
        "safe_swap should prove xs[j] via swap summary: {:#?}",
        checks_in_fn(&summary, "safe_swap")
    );
    assert!(
        checks_in_fn(&summary, "unsafe_after_clobber")
            .iter()
            .any(|e| e.kind == CheckKind::Bounds && !e.proved),
        "clobber(mut i, v) must invalidate caller guard on i"
    );
    assert!(
        checks_in_fn(&summary, "unsafe_aliased_mut_args")
            .iter()
            .any(|e| e.kind == CheckKind::Bounds && !e.proved),
        "aliased mut args (mut i, mut i) must havoc i"
    );

    // Also inspect `bump_pos`'s `ParamWriteEffect`: only field 0 (`pos`) is written!
    let mut mir2 = mir;
    let (_, summaries) = prove_module_with_summaries(&mut mir2);
    let bump_id = mir2
        .functions
        .iter()
        .find(|f| f.name == "bump_pos")
        .unwrap()
        .id;
    match summaries.get(&bump_id.0) {
        Some(FnSummary::Reachable(rs)) => match &rs.mut_writes[0] {
            ParamWriteEffect::Partial { written_fields, .. } => {
                assert!(written_fields.contains(&vec![0]));
                assert!(!written_fields.contains(&vec![1]));
            }
            other => panic!("expected Partial write effect for bump_pos, got {other:?}"),
        },
        other => panic!("expected Reachable summary for bump_pos, got {other:?}"),
    }
}

#[test]
fn chk13_bool_predicate_and_enum_payload_summaries() {
    let src = "\
enum Span {
    Empty
    Range(lo: int, hi: int)
}

fn in_bounds(xs: []int, i: int) -> bool {
    return i >= 0 && i < xs.len
}

fn make_span(xs: []int, lo: int, hi: int) -> Span {
    if lo >= 0 && lo <= hi && hi <= xs.len {
        return Span.Range(lo, hi)
    }
    return Span.Empty
}

fn use_bool_and_enum(xs: []int, i: int, lo: int, hi: int) -> int {
    mut acc := 0
    if in_bounds(xs, i) {
        acc = xs[i]
    }
    switch make_span(xs, lo, hi) {
    case Span.Range(a, b):
        sub := xs[a..b]
        return sub.len
    case Span.Empty:
        return acc
    }
}
";
    let (_, summary) = prove_src("chk13_bool_enum.pk", src);
    assert_eq!(
        summary.runtime_checks, 0,
        "expected bool predicate & enum payload checks all proved: {:#?}",
        summary.entries
    );
}

#[test]
fn chk13_recursion_widening_inductive_and_soundness_fallback() {
    let src = "\
fn rec_nonneg(n: int) -> int {
    if n <= 0 {
        return 0
    }
    return rec_nonneg(n - 1) + 1
}

fn rec_delayed_neg(n: int) -> int {
    if n <= 0 {
        return 1
    }
    return rec_delayed_neg(n - 1) - 1
}

fn ping(n: int) -> int {
    if n <= 0 {
        return 0
    }
    return pong(n - 1)
}

fn pong(n: int) -> int {
    if n <= 0 {
        return -5
    }
    return ping(n - 1)
}

fn check_rec_nonneg(n: int) -> int {
    r := rec_nonneg(n)
    arr := [10, 20, 30]
    if r < 3 {
        return arr[r]
    }
    return 0
}

fn check_rec_delayed_neg(n: int) -> int {
    r := rec_delayed_neg(n)
    arr := [10, 20, 30]
    if r < 3 {
        return arr[r]
    }
    return 0
}

fn check_mutual_rec(n: int) -> int {
    r := ping(n)
    arr := [10, 20, 30]
    if r < 3 {
        return arr[r]
    }
    return 0
}
";
    let (_, summary) = prove_src("chk13_rec.pk", src);

    // `rec_nonneg` proves `r >= 0` inductively; with `r < 3`, `arr[r]` IS proved!
    assert!(
        checks_in_fn(&summary, "check_rec_nonneg")
            .iter()
            .all(|e| e.proved),
        "rec_nonneg >= 0 should prove arr[r] when r < 3: {:#?}",
        checks_in_fn(&summary, "check_rec_nonneg")
    );

    // `rec_delayed_neg` can return negative values -> `arr[r]` MUST NOT be proved!
    assert!(
        checks_in_fn(&summary, "check_rec_delayed_neg")
            .iter()
            .any(|e| e.kind == CheckKind::Bounds && !e.proved),
        "rec_delayed_neg can be negative; arr[r] must stay runtime"
    );

    // `ping`/`pong` can return -5 -> `arr[r]` MUST NOT be proved!
    assert!(
        checks_in_fn(&summary, "check_mutual_rec")
            .iter()
            .any(|e| e.kind == CheckKind::Bounds && !e.proved),
        "mutual recursion returning -5 must NOT prove arr[r]"
    );
}

#[test]
fn chk13_param_needs_and_two_call_sites_soundness() {
    let src = "\
fn at_unchecked(xs: []int, i: int) -> int {
    return xs[i]
}

fn main() {
    arr := [1, 2, 3]
    _ := at_unchecked(arr, 1)
    _ := at_unchecked(arr, 10)
}
";
    let checked = check(src);
    assert!(checked.errors.is_empty());
    let mut mir = lower("chk13_needs.pk", src, &checked.module);
    let (summary, fn_summaries) = prove_module_with_summaries(&mut mir);

    // `at_unchecked` MUST keep its bounds check unproved (called with 1 AND 10)!
    let au = checks_in_fn(&summary, "at_unchecked");
    assert_eq!(au.len(), 1);
    assert!(!au[0].proved, "at_unchecked must NOT be proved");

    // `FnSummary` of `at_unchecked` should record parameter needs `i >= 0` and `i < xs.len`.
    let au_id = mir
        .functions
        .iter()
        .find(|f| f.name == "at_unchecked")
        .unwrap()
        .id;
    match fn_summaries.get(&au_id.0) {
        Some(FnSummary::Reachable(rs)) => {
            assert!(
                rs.needs.iter().any(|n| matches!(n, ParamNeed::LowerBound { min: 0, .. })),
                "expected LowerBound(0) need in summary: {:?}",
                rs.needs
            );
            assert!(
                rs.needs.iter().any(|n| matches!(n, ParamNeed::Diff { bound: -1, .. })),
                "expected Diff(-1) need in summary: {:?}",
                rs.needs
            );
        }
        other => panic!("expected Reachable summary for at_unchecked, got {other:?}"),
    }
}

#[test]
fn chk13_dest_overlaps_mut_arg_does_not_contradict() {
    let src = "\
fn set_and_ret(mut x: int) -> int {
    x = 100
    return 1
}

fn caller(xs: []int) -> int {
    mut x := 0
    x = set_and_ret(mut x)
    if x == 1 {
        return xs[0]
    }
    return 0
}
";
    let (_, summary) = prove_src("chk13_overlap_dest.pk", src);
    // `x` becomes `1` (NOT contradictory `100 && 1` = Bottom!), so `xs[0]` on unknown `xs` MUST stay unproved!
    let c = checks_in_fn(&summary, "caller");
    assert_eq!(c.len(), 1);
    assert!(
        !c[0].proved,
        "x = set_and_ret(mut x) must NOT produce Bottom and falsely prove xs[0]: {c:#?}"
    );
}

#[test]
fn exp14_prover_keeps_facts_across_plain_fn_and_forgets_only_captured_vars() {
    let src = "\
fn call_plain(f: fn() -> int) -> int {
    return f()
}

fn call_mut(f: mut fn()) {
    f()
}

fn make_counter() -> mut fn() -> int {
    mut n := 0
    return mut own () => {
        n += 1
        return n
    }
}

fn plain_keeps_all() -> int {
    mut x := 0
    mut y := 1
    a := [10, 20, 30]
    _ := call_plain(() => x + y)
    return a[x] + a[y]
}

fn mut_forgets_only_captured() -> int {
    mut x := 0
    mut y := 1
    a := [10, 20, 30]
    call_mut(mut () => { x = 9999 })
    v := a[y]
    w := a[x]
    return v + w
}

fn own_mut_keeps_caller_vars() -> int {
    mut x := 0
    a := [10, 20, 30]
    mut c := make_counter()
    _ := c()
    return a[x]
}
";
    let (_, summary) = prove_src("exp14_narrow_havoc.pk", src);

    let plain_bounds: Vec<bool> = checks_in_fn(&summary, "plain_keeps_all")
        .into_iter()
        .filter(|c| c.kind == proto_mir::CheckKind::Bounds)
        .map(|c| c.proved)
        .collect();
    assert_eq!(
        plain_bounds,
        vec![true, true],
        "plain fn() call must keep all caller bounds facts"
    );

    let mut_bounds: Vec<bool> = checks_in_fn(&summary, "mut_forgets_only_captured")
        .into_iter()
        .filter(|c| c.kind == proto_mir::CheckKind::Bounds)
        .map(|c| c.proved)
        .collect();
    assert_eq!(
        mut_bounds,
        vec![true, false],
        "mut fn() must keep non-captured `y` proved and forget captured `x`"
    );

    let own_bounds: Vec<bool> = checks_in_fn(&summary, "own_mut_keeps_caller_vars")
        .into_iter()
        .filter(|c| c.kind == proto_mir::CheckKind::Bounds)
        .map(|c| c.proved)
        .collect();
    assert_eq!(
        own_bounds,
        vec![true],
        "calling an `own` mut closure must keep caller variable facts"
    );
}
