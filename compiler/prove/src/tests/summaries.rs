//! Function-summary prover tests: return ranges, mut params, recursion, and closures.

use denim_mir::{CheckKind, lower};
use denim_sema::check;

use super::{checks_in_fn, prove_src};
use crate::{FnSummary, ParamWriteEffect, prove_module_with_summaries};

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
    let (_, summary) = prove_src("chk13_ret.den", src);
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
    let (_, summary) = prove_src("chk13_alloc_token.den", src);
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
    let (_, summary) = prove_src("chk13_partial_oob.den", src);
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
    let (mir, summary) = prove_src("chk13_mut.den", src);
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
    let (_, summary) = prove_src("chk13_bool_enum.den", src);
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
    let (_, summary) = prove_src("chk13_rec.den", src);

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
    let mut mir = lower("chk13_needs.den", src, &checked.module);
    let (summary, fn_summaries) = prove_module_with_summaries(&mut mir);

    // `at_unchecked` infers `i >= 0` and `i < xs.len`, so its body check is proved via
    // `EntryAssume`, call site 1 (`at_unchecked(arr, 1)`) is proved, and call site 2
    // (`at_unchecked(arr, 10)`) is unproved and statically refuted.
    let au = checks_in_fn(&summary, "at_unchecked");
    assert_eq!(au.len(), 1);
    assert!(
        au[0].proved,
        "at_unchecked body check should be proved via inferred EntryAssume"
    );

    let main_checks = checks_in_fn(&summary, "main");
    let line7: Vec<_> = main_checks.iter().filter(|e| e.line == 7).collect();
    let line8: Vec<_> = main_checks.iter().filter(|e| e.line == 8).collect();
    assert!(
        !line7.is_empty() && line7.iter().all(|e| e.proved),
        "call site 1 (in bounds) must be proved: {line7:#?}"
    );
    assert!(
        line8.iter().any(|e| !e.proved && e.statically_refuted),
        "call site 2 (out of bounds) must be unproved and statically refuted: {line8:#?}"
    );

    let au_id = mir
        .functions
        .iter()
        .find(|f| f.name == "at_unchecked")
        .unwrap()
        .id;
    assert!(
        matches!(fn_summaries.get(&au_id.0), Some(FnSummary::Reachable(_))),
        "expected Reachable summary for at_unchecked"
    );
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
    let (_, summary) = prove_src("chk13_overlap_dest.den", src);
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
    let (_, summary) = prove_src("exp14_narrow_havoc.den", src);

    // Gap 5 (closure captures, M5d): `() => x + y` takes `AddrOf` of `mut` locals `x` and `y`,
    // which linear certify forgets until it tracks read-only closure captures in M5d.
    let plain_bounds: Vec<bool> = checks_in_fn(&summary, "plain_keeps_all")
        .into_iter()
        .filter(|c| c.kind == denim_mir::CheckKind::Bounds)
        .map(|c| c.proved)
        .collect();
    assert_eq!(
        plain_bounds,
        vec![false, false],
        "captured mut locals in plain fn() closure stay runtime until M5d (Gap 5)"
    );

    let mut_bounds: Vec<bool> = checks_in_fn(&summary, "mut_forgets_only_captured")
        .into_iter()
        .filter(|c| c.kind == denim_mir::CheckKind::Bounds)
        .map(|c| c.proved)
        .collect();
    assert_eq!(
        mut_bounds,
        vec![true, false],
        "mut fn() must keep non-captured `y` proved and forget captured `x`"
    );

    let own_bounds: Vec<bool> = checks_in_fn(&summary, "own_mut_keeps_caller_vars")
        .into_iter()
        .filter(|c| c.kind == denim_mir::CheckKind::Bounds)
        .map(|c| c.proved)
        .collect();
    assert_eq!(
        own_bounds,
        vec![true],
        "calling an `own` mut closure must keep caller variable facts"
    );
}

#[test]
fn runtime_checked_result_ok_and_option_some_rules_propagate_to_caller_summary() {
    let src = "\
enum E { Bad }

fn read_u16_bounded(x: int, fail: bool) -> Result[int in 0..=65535, E] {
    if fail {
        return Err(E.Bad)
    }
    return Ok(x)
}

fn read_small_idx(x: int, none: bool) -> Option[int in 0..=3] {
    if none {
        return None
    }
    return Some(x)
}

fn caller(x: int, fail: bool, xs: [4]int) -> Result[int, E] {
    v := read_u16_bounded(x, fail)?
    sum := v + 257
    switch read_small_idx(x, fail) {
        case Some(i): return Ok(xs[i] + sum)
        case None: return Ok(sum)
    }
}
";
    // `prove_src` runs `prove_module_with_cert` + `denim_certify::certify_module`
    // and asserts 0 certificate rejections.
    let (_, summary) = prove_src("cnt03_runtime_summary.den", src);

    let ok_checks = checks_in_fn(&summary, "read_u16_bounded");
    assert!(
        ok_checks.iter().any(|c| !c.proved),
        "callee ResultOk rule on unconstrained `x` must stay a runtime check: {ok_checks:#?}"
    );
    let some_checks = checks_in_fn(&summary, "read_small_idx");
    assert!(
        some_checks.iter().any(|c| !c.proved),
        "callee OptionSome rule on unconstrained `x` must stay a runtime check: {some_checks:#?}"
    );

    let caller_checks = checks_in_fn(&summary, "caller");
    assert!(
        caller_checks
            .iter()
            .any(|c| c.kind == CheckKind::Overflow && c.proved),
        "caller `v + 257` overflow check must be proved & certified from ResultOk rule: {caller_checks:#?}"
    );
    assert!(
        caller_checks
            .iter()
            .any(|c| c.kind == CheckKind::Bounds && c.proved),
        "caller `xs[i]` bounds check must be proved & certified from OptionSome rule: {caller_checks:#?}"
    );
}

#[test]
fn const_args_narrow_private_fn_bits_and_two_arg_fn() {
    let src = "\
enum E { Out }
type CodeLen = u8 in 0..=15
struct BitReader {
    input: []u8
    pos: int >= 0
    hold: w32
    count: int in 0..=7
    assert(pos <= input.len)
}
impl BitReader {
    fn bits(mut self, need: int in 0..=16) -> Result[int in 0..=65535, E] {
        mut val := self.hold
        mut count := self.count
        mut pos := self.pos
        for count < need {
            if pos >= self.input.len {
                return Err(E.Out)
            }
            val = val | (w32(self.input[pos]) << count)
            pos += 1
            count += 8
        }
        self.hold = val >> need
        self.count = count - need
        self.pos = pos
        mask := (w32(1) << need) - 1
        return Ok(int(u32(val & mask)))
    }
}
fn combine(a: int in 0..=10, b: int in 0..=10) -> int {
    return a * 2 + b
}
fn caller(mut r: BitReader) -> Result[int, E] {
    ncode := r.bits(4)? + 4
    arr := [19]u8{}
    mut sum := 0
    for i in 0..ncode {
        v := CodeLen(u8(r.bits(3)?))
        sum = int(arr[i]) + int(v)
    }
    x := combine(2, 3)
    assert(x == 7)
    return Ok(sum + x)
}
";
    let (_, summary) = prove_src("const_args_narrow.den", src);
    let caller_checks = checks_in_fn(&summary, "caller");
    assert!(
        caller_checks.iter().all(|c| c.proved),
        "expected all caller checks proved & certified, got:\n{caller_checks:#?}"
    );
}

#[test]
fn puff_caller_slice_bounds_certified() {
    let puff_src = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/ports/puff/puff.den"),
    )
    .expect("read puff.den");
    let src = format!(
        "{puff_src}\n\
fn run_case(input: []u8, cap: int in 1..=256) {{\n\
    mut out := [256]u8{{}}\n\
    mut slice := out[0..cap]\n\
    switch puff(mut slice, input) {{\n\
        case Ok(n):\n\
            mut sum := 0\n\
            for i in 0..n {{\n\
                sum = (sum * 31 + int(slice[i])) % 1000003\n\
            }}\n\
            print(\"ok:{{n}}:{{sum}}\")\n\
        case Err(_):\n\
            print(\"err\")\n\
    }}\n\
}}\n"
    );
    let checked = denim_sema::check(&src);
    assert!(checked.errors.is_empty());
    let mut mir = denim_mir::lower("puff_caller.den", &src, &checked.module);
    let (mut summary, cert) = crate::prove_module_with_cert(&mut mir);
    let report = denim_certify::certify_module(&mut mir, &cert);
    summary.sync_certified(&mir);
    assert!(
        report.rejections.is_empty(),
        "expected puff caller to certify cleanly, got: {:?}",
        report.rejections
    );
}

#[test]
fn list_len_ge_old_summaries_and_pub_promises_certified() {
    let src = "\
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

pub fn grow_pub_promised(mut xs: [..]int) {
    old := xs.len
    defer assert(xs.len >= old)
    xs.push(7)
}

pub fn grow_pub_unpromised(mut xs: [..]int) {
    xs.push(7)
}

fn shrink(mut xs: [..]int) {
    _ := xs.pop()
}

fn ok_caller(mut xs: [..]int) -> int {
    if xs.len == 0 {
        return 0
    }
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
    grow_pub_promised(mut xs)
    d := xs[m]
    return a + b + c + d
}

fn bad_shrink_caller(mut xs: [..]int) -> int {
    if xs.len == 0 {
        return 0
    }
    i := xs.len - 1
    shrink(mut xs)
    return xs[i]
}

fn bad_pub_caller(mut xs: [..]int) -> int {
    if xs.len == 0 {
        return 0
    }
    i := xs.len - 1
    grow_pub_unpromised(mut xs)
    return xs[i]
}
";
    let checked = denim_sema::check(src);
    assert!(
        checked.errors.is_empty(),
        "sema errors: {:?}",
        checked.errors
    );
    let mut mir = denim_mir::lower("list_len_ge_old.den", src, &checked.module);
    let (mut summary, cert) = crate::prove_module_with_cert(&mut mir);
    let report = denim_certify::certify_module(&mut mir, &cert);
    summary.sync_certified(&mir);
    assert!(
        report.rejections.is_empty(),
        "expected clean certification, got: {:?}",
        report.rejections
    );

    let ok_bounds: Vec<_> = checks_in_fn(&summary, "ok_caller")
        .into_iter()
        .filter(|e| e.kind == CheckKind::Bounds)
        .collect();
    assert_eq!(ok_bounds.len(), 4, "expected 4 bounds checks in ok_caller");
    assert!(
        ok_bounds.iter().all(|e| e.proved),
        "all 4 bounds checks in ok_caller must be proved and certified: {ok_bounds:#?}"
    );

    let pub_promise_checks = checks_in_fn(&summary, "grow_pub_promised");
    assert!(
        pub_promise_checks.iter().all(|e| e.proved),
        "grow_pub_promised defer assert must be proved and certified: {pub_promise_checks:#?}"
    );

    for bad_fn in ["bad_shrink_caller", "bad_pub_caller"] {
        let bad_bounds: Vec<_> = checks_in_fn(&summary, bad_fn)
            .into_iter()
            .filter(|e| e.kind == CheckKind::Bounds)
            .collect();
        assert!(
            bad_bounds.iter().any(|e| !e.proved),
            "expected bounds check in `{bad_fn}` to stay unproved: {bad_bounds:#?}"
        );
    }
}
