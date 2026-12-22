//! Core Layer 1 prover tests for loops, guards, division, target independence, and post-check narrowing.

use denim_mir::CheckKind;

use std::collections::{BTreeMap, HashSet};

use super::{checks_in_fn, prove_src};
use crate::domain::{CoreState, FnEnv, PlaceBaseKey, PlaceKey, Sym};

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
    let (_, summary) = prove_src("range_view.den", src);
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
    let (_, summary) = prove_src("foreach.den", src);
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
    let (_, summary) = prove_src("inc_exc.den", src);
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
    let (_, summary) = prove_src("guards.den", src);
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
    let (_, summary) = prove_src("div.den", src);

    // `safe_div`: b > 0 proves BOTH NonZero and DivNoOverflow!
    for e in checks_in_fn(&summary, "safe_div") {
        assert!(e.proved, "safe_div check should be proved: {e:#?}");
    }

    // `div_nonzero_only`: b != 0 proves NonZero, but NOT DivNoOverflow (a could be INT_MIN, b could be -1)!
    let dno = checks_in_fn(&summary, "div_nonzero_only");
    assert!(dno.iter().any(|e| e.kind == CheckKind::DivZero && e.proved));
    assert!(
        dno.iter()
            .any(|e| e.kind == CheckKind::Overflow && !e.proved)
    );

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
    assert!(ud.iter().all(|e| !e.proved && e.evidence.is_some()));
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
    let (_, summary) = prove_src("int_soundness.den", src);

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
    assert!(
        s30.iter().all(|e| e.proved),
        "1 << 30 should be proved: {s30:#?}"
    );

    // `1 << 31` overflows 32-bit `int` -> ShiftRange proved (31 < 32), ShlNoOverflow NOT proved!
    let s31 = checks_in_fn(&summary, "int_shift_31_overflow");
    assert!(
        s31.iter()
            .any(|e| e.kind == CheckKind::ShiftRange && e.proved)
    );
    assert!(
        s31.iter()
            .any(|e| e.kind == CheckKind::Overflow && !e.proved)
    );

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
fn bsearch(a: []int, needle: int) -> int {
    mut lo := 0
    mut hi := a.len
    for lo < hi {
        mid := lo + (hi - lo) / 2
        v := a[mid]
        if v == needle {
            return mid
        } else if v < needle {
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
    let (_, summary) = prove_src("patterns.den", src);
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
    let (_, summary) = prove_src("reuse_narrow.den", src);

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
fn string_slice_checks_byte_bounds_only() {
    let src = "\
fn full_slice(s: string) -> string {
    return s[..]
}

fn prefix_slice(s: string, n: int) -> string {
    assert(n >= 0 && n <= s.len)
    return s[0..n]
}

fn suffix_slice(s: string, n: int) -> string {
    assert(n >= 0 && n <= s.len)
    return s[n..s.len]
}

fn literal_mid() -> string {
    s := \"hello\"
    return s[1..3]
}
";
    let (_, summary) = prove_src("string_slice_bounds.den", src);

    for fn_name in ["full_slice", "prefix_slice", "suffix_slice", "literal_mid"] {
        let checks = checks_in_fn(&summary, fn_name);
        assert!(
            checks.iter().all(|e| e.proved),
            "expected byte-bounds-only slice checks in `{fn_name}` to be proved: {checks:#?}"
        );
    }
}

#[test]
fn prover_keeps_length_through_u8_view_and_list_in_field() {
    let src = "\
struct Bag {
    items: [..]int
}

fn first_byte(s: string) -> u8 {
    assert(s.len > 0)
    b := []u8(s)
    return b[0]
}

fn nth_byte(s: string, i: int) -> u8 {
    assert(i >= 0 && i < s.len)
    b := []u8(s)
    return b[i]
}

fn lit_bytes() -> u8 {
    b := []u8(\"hi\")
    return b[1]
}

fn field_list() -> int {
    bag := Bag{ items: [..]int{1, 2, 3} }
    return bag.items[0] + bag.items[2]
}
";
    let (_, summary) = prove_src("len_facts.den", src);

    for name in ["first_byte", "nth_byte", "lit_bytes", "field_list"] {
        let checks = checks_in_fn(&summary, name);
        let bounds_unproved: Vec<_> = checks
            .iter()
            .filter(|e| e.kind == CheckKind::Bounds && !e.proved)
            .collect();
        assert!(
            bounds_unproved.is_empty(),
            "expected all bounds checks proved in {name}: {checks:#?}"
        );
    }
}

#[test]
fn proves_variable_stride_products_and_rejects_unbounded_products() {
    let src = "\
fn probe2b_var_stride(buf: []u8, n: int, stride: int) -> w32 {
    if stride <= 0 || stride > 16 || n < 0 || n > 1024 || buf.len < n * stride {
        return w32(0)
    }
    mut acc := w32(0)
    for i in 0..n {
        acc = acc ^ w32(buf[i * stride])
    }
    return acc
}

fn var_stride_last_byte(buf: []u8, n: int, stride: int) -> w32 {
    if stride <= 0 || stride > 16 || n < 0 || n > 1024 || buf.len < n * stride {
        return w32(0)
    }
    mut acc := w32(0)
    for i in 0..n {
        acc = acc ^ w32(buf[i * stride + (stride - 1)])
    }
    return acc
}

fn signed_bounded_product(a: int, b: int) -> int {
    if a < -100 || a > 100 || b < -50 || b > 50 {
        return 0
    }
    return a * b
}

fn unbounded_product_not_proved(a: int, b: int) -> int {
    if a < 0 || b < 0 {
        return 0
    }
    return a * b
}
";
    let (_, summary) = prove_src("var_stride_products.den", src);

    for fn_name in [
        "probe2b_var_stride",
        "var_stride_last_byte",
        "signed_bounded_product",
    ] {
        let checks = checks_in_fn(&summary, fn_name);
        assert!(
            !checks.is_empty() && checks.iter().all(|e| e.proved),
            "expected every check in `{fn_name}` to be proved: {checks:#?}"
        );
    }

    let unbounded = checks_in_fn(&summary, "unbounded_product_not_proved");
    assert!(
        unbounded
            .iter()
            .any(|e| e.kind == CheckKind::Overflow && !e.proved),
        "expected unbounded `a * b` overflow check to remain unproved: {unbounded:#?}"
    );
}

#[test]
fn full_difference_map_still_derives_bounds_through_a_temporary() {
    const CHAIN: usize = 70;
    let names: Vec<String> = (0..CHAIN + 3).map(|i| format!("a{i}: int")).collect();
    let src = format!(
        "fn many({}) -> int {{\n    return a0\n}}\n",
        names.join(", ")
    );
    let (module, _) = prove_src("many.den", &src);
    let func = module.functions.iter().find(|f| f.name == "many").unwrap();
    let env = FnEnv {
        module: &module,
        func,
        addr_taken_locals: HashSet::new(),
        param_ptrs: HashSet::new(),
        ptr_local_count: 0,
        closure_mut_targets: BTreeMap::new(),
    };
    let sym = |i: usize| {
        Sym::Place(PlaceKey {
            base: PlaceBaseKey::Local(func.params[i].0),
            fields: Vec::new(),
        })
    };
    let mut state = CoreState::new();
    for i in 1..CHAIN {
        assert!(state.add_diff(sym(i - 1), sym(i), -1, &env));
    }
    assert!(state.diffs.len() >= 2048, "the chain must fill the map");

    // `t <= len`, then `i < t`: the loop guard of `for i in 0..xs.len`.
    let (i, t, len) = (sym(CHAIN), sym(CHAIN + 1), sym(CHAIN + 2));
    assert!(state.add_diff(t.clone(), len.clone(), 0, &env));
    assert!(state.add_diff(i.clone(), t.clone(), -1, &env));
    assert_eq!(state.diffs.get(&(i, len)), Some(&-1));

    // The other direction: `lo <= t` is known first, then `t < hi` arrives.
    let mut state = CoreState::new();
    for i in 1..CHAIN {
        assert!(state.add_diff(sym(i - 1), sym(i), -1, &env));
    }
    let (lo, t, hi) = (sym(CHAIN), sym(CHAIN + 1), sym(CHAIN + 2));
    assert!(state.add_diff(lo.clone(), t.clone(), 0, &env));
    assert!(state.add_diff(t, hi.clone(), -1, &env));
    assert_eq!(state.diffs.get(&(lo, hi)), Some(&-1));
}
