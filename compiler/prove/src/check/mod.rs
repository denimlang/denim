//! Safety obligation checking, post-check assumptions, and structured unproved evidence.

mod assume;

pub use assume::assume_check_fact;

use denim_mir::{BinaryOp, CheckFact, MirConstInit, Operand};
use denim_sema::IntKind;

use crate::domain::{AbsState, CoreState, ExprDef, FnEnv, Interval, PlaceKey, Sym};
use crate::{OperandFact, UnprovedEvidence};

/// Evaluated numeric view of a MIR `Operand` in a given `CoreState`.
#[derive(Debug, Clone)]
pub struct OperandVal {
    pub iv: Interval,
    pub sym: Option<Sym>,
    pub int_kind: Option<IntKind>,
}

/// Evaluates a MIR operand to its interval, canonical symbol (if addressable), and `IntKind`.
#[must_use]
pub fn eval_operand(core: &CoreState, op: &Operand, env: &FnEnv<'_>) -> OperandVal {
    match op {
        Operand::ConstInt(v, k) => OperandVal {
            iv: Interval::exact(*v),
            sym: None,
            int_kind: Some(*k),
        },
        Operand::ConstIntLimit { is_max, .. } => {
            let sym = if *is_max { Sym::MaxInt } else { Sym::MinInt };
            OperandVal {
                iv: env.sym_type_bounds(&sym),
                sym: Some(sym),
                int_kind: Some(IntKind::Int),
            }
        }
        Operand::ConstRef(cid) => {
            if let Some(c) = env.module.consts.get(cid.0)
                && let MirConstInit::Int(v, k) = c.init
            {
                return OperandVal {
                    iv: Interval::exact(v),
                    sym: None,
                    int_kind: Some(k),
                };
            }
            OperandVal {
                iv: Interval::TOP,
                sym: None,
                int_kind: None,
            }
        }
        Operand::Copy(place) | Operand::Move(place) => {
            let int_kind = place.ty.as_int();
            if let Some(pk) = PlaceKey::from_place(place) {
                let sym = Sym::Place(pk);
                let iv = core.interval_of(&sym, env);
                OperandVal {
                    iv,
                    sym: Some(sym),
                    int_kind,
                }
            } else {
                OperandVal {
                    iv: Interval::from_mir_type(&place.ty),
                    sym: None,
                    int_kind,
                }
            }
        }
        Operand::ConstBool(_)
        | Operand::ConstString(_)
        | Operand::AddrOf(_)
        | Operand::FnRef(_) => OperandVal {
            iv: Interval::TOP,
            sym: None,
            int_kind: None,
        },
    }
}

/// Returns an upper bound `c` such that `a - b <= c` holds in `core`.
#[must_use]
pub fn operand_diff_bound(
    core: &CoreState,
    a: &OperandVal,
    b: &OperandVal,
    env: &FnEnv<'_>,
) -> Option<i128> {
    let from_iv = a.iv.hi.zip(b.iv.lo).and_then(|(ah, bl)| ah.checked_sub(bl));
    let from_sym = a
        .sym
        .as_ref()
        .zip(b.sym.as_ref())
        .and_then(|(sa, sb)| core.diff_bound(sa, sb, env));
    match (from_iv, from_sym) {
        (Some(x), Some(y)) => Some(x.min(y)),
        (Some(x), None) | (None, Some(x)) => Some(x),
        (None, None) => None,
    }
}

/// Returns true iff every runtime value of `val` is guaranteed to fit in `[MIN_T, MAX_T]`
/// of `target` on every valid target (`int` width >= 32 bits).
#[must_use]
pub fn operand_is_target_valid(val: &OperandVal, target: IntKind, env: &FnEnv<'_>) -> bool {
    if val.iv.lo.is_some_and(|l| l >= env.int_min(target))
        && val.iv.hi.is_some_and(|h| h <= env.int_max(target))
    {
        return true;
    }
    if val.int_kind.is_some_and(|k| {
        k.can_widen_to(target)
            || (!target.is_wrapping()
                && k.possible_min_value() >= env.int_min(target)
                && k.possible_max_value() <= env.int_max(target))
    }) {
        return true;
    }
    val.sym
        .as_ref()
        .is_some_and(|s| env.is_target_valid_for(s, target))
}

/// Recognizes the midpoint addition pattern `lo + (hi - lo) / k` (with `k >= 2`)
/// when `lo <= hi`. Returns `Some((lo_sym, hi_sym, strict_upper))` where:
/// - `lo <= lo + half <= hi - 1` if `strict_upper` is true (`lo < hi`)
/// - `lo <= lo + half <= hi` if `strict_upper` is false (`lo <= hi`)
#[must_use]
pub fn match_midpoint_add(
    core: &CoreState,
    a: &OperandVal,
    b: &OperandVal,
    env: &FnEnv<'_>,
) -> Option<(Sym, Sym, bool)> {
    try_match_midpoint(core, a, b, env).or_else(|| try_match_midpoint(core, b, a, env))
}

fn try_match_midpoint(
    core: &CoreState,
    lo_op: &OperandVal,
    half_op: &OperandVal,
    env: &FnEnv<'_>,
) -> Option<(Sym, Sym, bool)> {
    let lo_sym = lo_op.sym.as_ref()?;
    let half_sym = half_op.sym.as_ref()?;
    let ExprDef::DivConst(diff_sym, k) = core.expr_defs.get(half_sym)? else {
        return None;
    };
    if *k < 2 {
        return None;
    }
    let ExprDef::Sub(hi_sym, sub_lo) = core.expr_defs.get(diff_sym)? else {
        return None;
    };
    if sub_lo != lo_sym && core.diff_bound(sub_lo, lo_sym, env) != Some(0) {
        return None;
    }
    if sub_lo != lo_sym && core.diff_bound(lo_sym, sub_lo, env) != Some(0) {
        return None;
    }
    let rel = core.diff_bound(lo_sym, hi_sym, env)?;
    if rel <= -1 {
        Some((lo_sym.clone(), hi_sym.clone(), true))
    } else if rel <= 0 {
        Some((lo_sym.clone(), hi_sym.clone(), false))
    } else {
        None
    }
}

/// Recognizes an addition `lo + delta` where `delta <= (hi - lo) + c` via a tracked
/// subtraction `tmp == hi - lo` (`ExprDef::Sub(hi, lo)`). Returns `Some((hi, c))`,
/// meaning `lo + delta <= hi + c`.
#[must_use]
pub fn match_sub_bounded_add(
    core: &CoreState,
    a: &OperandVal,
    b: &OperandVal,
    env: &FnEnv<'_>,
) -> Option<(Sym, i128)> {
    try_match_sub_bounded_add(core, a, b, env)
        .or_else(|| try_match_sub_bounded_add(core, b, a, env))
}

fn try_match_sub_bounded_add(
    core: &CoreState,
    lo_op: &OperandVal,
    delta_op: &OperandVal,
    env: &FnEnv<'_>,
) -> Option<(Sym, i128)> {
    let lo_sym = lo_op.sym.as_ref()?;
    let delta_sym = delta_op.sym.as_ref()?;
    let mut best: Option<(Sym, i128)> = None;
    for (tmp_sym, def) in &core.expr_defs {
        let ExprDef::Sub(hi_sym, sub_lo) = def else {
            continue;
        };
        if sub_lo != lo_sym
            && !(core.diff_bound(sub_lo, lo_sym, env) == Some(0)
                && core.diff_bound(lo_sym, sub_lo, env) == Some(0))
        {
            continue;
        }
        let Some(c) = core.diff_bound(delta_sym, tmp_sym, env) else {
            continue;
        };
        if best.as_ref().is_none_or(|(_, bc)| c < *bc) {
            best = Some((hi_sym.clone(), c));
        }
    }
    for ((sa, sb, hi_sym), &bound) in &core.sum_bounds {
        let other = if sa == lo_sym {
            sb
        } else if sb == lo_sym {
            sa
        } else {
            continue;
        };
        let Some(d) = core.diff_bound(delta_sym, other, env) else {
            continue;
        };
        let Some(c) = bound.checked_add(d) else {
            continue;
        };
        if best.as_ref().is_none_or(|(_, bc)| c < *bc) {
            best = Some((hi_sym.clone(), c));
        }
    }
    best
}

/// Returns true iff `fact` is provably satisfied in `state` across every valid target
/// (`int` width >= 32 bits).
#[must_use]
pub fn check_fact(state: &AbsState, fact: &CheckFact, env: &FnEnv<'_>) -> bool {
    let AbsState::Live { core, bools, .. } = state else {
        // Provably unreachable block: no concrete execution can reach this check.
        return true;
    };
    if let CheckFact::Assert { cond, .. } = fact {
        match cond {
            Operand::ConstBool(true) => return true,
            Operand::ConstBool(false) => return false,
            Operand::ConstRef(cid) => {
                return env
                    .module
                    .consts
                    .get(cid.0)
                    .is_some_and(|c| matches!(c.init, MirConstInit::Bool(true)));
            }
            Operand::Copy(p) | Operand::Move(p) if p.projections.is_empty() => {
                if let denim_mir::PlaceBase::Local(lid) = p.base
                    && let Some(bf) = bools.get(&lid)
                {
                    return match &bf.if_false {
                        None => true,
                        Some(fc) => {
                            let mut c = core.clone();
                            !c.meet_with(fc, env)
                        }
                    };
                }
                return false;
            }
            _ => return false,
        }
    }
    check_fact_core(core, fact, env)
}

fn check_fact_core(core: &CoreState, fact: &CheckFact, env: &FnEnv<'_>) -> bool {
    match fact {
        CheckFact::ArithNoOverflow { op, kind, lhs, rhs } => {
            check_arith_no_overflow(core, *op, *kind, lhs, rhs, env)
        }
        CheckFact::NegNoOverflow { kind, operand } => {
            let x = eval_operand(core, operand, env);
            can_negate_without_overflow(core, &x, *kind, env)
        }
        CheckFact::DivNoOverflow { kind, lhs, rhs } => {
            if !kind.is_signed() {
                return true;
            }
            let a = eval_operand(core, lhs, env);
            let b = eval_operand(core, rhs, env);
            let rhs_not_neg1 = !b.iv.contains(-1)
                || b.sym
                    .as_ref()
                    .is_some_and(|s| core.knows_neq_const(s, -1, env));
            rhs_not_neg1 || can_negate_without_overflow(core, &a, *kind, env)
        }
        CheckFact::ShlNoOverflow { kind, lhs, rhs } => {
            check_shl_no_overflow(core, *kind, lhs, rhs, env)
        }
        CheckFact::NonZero { divisor, .. } => {
            let d = eval_operand(core, divisor, env);
            !d.iv.contains(0)
                || d.sym
                    .as_ref()
                    .is_some_and(|s| core.knows_neq_const(s, 0, env))
        }
        CheckFact::ShiftInRange { kind, shift } => {
            let s = eval_operand(core, shift, env);
            s.iv.lo.is_some_and(|l| l >= 0)
                && s.iv
                    .hi
                    .is_some_and(|h| h < i128::from(env.int_bit_width(*kind)))
        }
        CheckFact::InBounds { index, len } => {
            let idx = eval_operand(core, index, env);
            let len_v = eval_operand(core, len, env);
            let non_neg = idx.iv.lo.is_some_and(|l| l >= 0);
            let lt_len = operand_diff_bound(core, &idx, &len_v, env).is_some_and(|c| c <= -1);
            non_neg && lt_len
        }
        CheckFact::SliceInBounds {
            start,
            end,
            len,
            inclusive,
        } => check_slice_in_bounds(core, start, end, len, *inclusive, env),
        CheckFact::InIntRange { value, to, .. } => {
            if to.is_wrapping() {
                return true;
            }
            let v = eval_operand(core, value, env);
            let to_min = env.int_min(*to);
            let to_max = env.int_max(*to);
            if operand_is_target_valid(&v, *to, env) {
                return true;
            }
            let lo_ok = v.iv.lo.is_some_and(|l| l >= to_min)
                || v.int_kind.is_some_and(|k| k.possible_min_value() >= to_min)
                || v.sym.as_ref().is_some_and(|s| {
                    env.sym_int_kind(s)
                        .is_some_and(|k| k.possible_min_value() >= to_min)
                });
            let hi_ok = v.iv.hi.is_some_and(|h| h <= to_max)
                || v.int_kind.is_some_and(|k| k.possible_max_value() <= to_max)
                || v.sym.as_ref().is_some_and(|s| {
                    env.sym_int_kind(s)
                        .is_some_and(|k| k.possible_max_value() <= to_max)
                        || has_target_valid_upper_bound(core, s, 0, *to, env)
                });
            lo_ok && hi_ok
        }
        CheckFact::Panic { .. } | CheckFact::Assert { .. } | CheckFact::StackDepth { .. } => false,
        CheckFact::DisjointRanges {
            a_start,
            a_end,
            a_incl,
            b_start,
            b_end,
            b_incl,
        } => {
            if let Some((lhs, rhs)) = fact.as_point_pair() {
                check_not_equal(core, lhs, rhs, env)
            } else {
                check_disjoint_ranges(core, a_start, a_end, *a_incl, b_start, b_end, *b_incl, env)
            }
        }
    }
}

/// True when `fact` fails on every execution that reaches it in `state`, judged only from
/// intervals and known differences: an index past the end, a zero divisor, a conversion or an
/// addition, subtraction or multiplication whose whole result is outside the type. `int` is
/// skipped for the two range checks because its width is 32 or 64 bits.
#[must_use]
pub fn check_fact_always_fails(state: &AbsState, fact: &CheckFact, env: &FnEnv<'_>) -> bool {
    let AbsState::Live { core, .. } = state else {
        return false;
    };
    match fact {
        CheckFact::InBounds { index, len } => {
            let idx = eval_operand(core, index, env);
            let len_v = eval_operand(core, len, env);
            let negative = idx.iv.hi.is_some_and(|h| h < 0);
            let past_end = operand_diff_bound(core, &len_v, &idx, env).is_some_and(|c| c <= 0);
            negative || past_end
        }
        CheckFact::NonZero { divisor, .. } => {
            eval_operand(core, divisor, env).iv.as_exact() == Some(0)
        }
        CheckFact::InIntRange { value, to, .. } if !to.is_wrapping() && env.is_int_pinned(*to) => {
            let v = eval_operand(core, value, env);
            lies_outside(v.iv, *to, env)
        }
        CheckFact::ArithNoOverflow { op, kind, lhs, rhs }
            if !kind.is_wrapping() && env.is_int_pinned(*kind) =>
        {
            let a = eval_operand(core, lhs, env).iv;
            let b = eval_operand(core, rhs, env).iv;
            let result = match op {
                BinaryOp::Add => a.add(b),
                BinaryOp::Sub => a.sub(b),
                BinaryOp::Mul => a.mul(b),
                _ => Interval::TOP,
            };
            lies_outside(result, *kind, env)
        }
        CheckFact::ShlNoOverflow { kind, lhs, rhs }
            if !kind.is_wrapping() && env.is_int_pinned(*kind) =>
        {
            let a = eval_operand(core, lhs, env).iv;
            let b = eval_operand(core, rhs, env).iv;
            let width = i128::from(env.int_bit_width(*kind));
            // A count outside `0..width` is another check, so only counts inside it matter here.
            let Some(low_count) = b.lo.filter(|&low| low >= 0 && low < width) else {
                return false;
            };
            let factor = Interval {
                lo: Some(1 << low_count),
                hi: b.hi.filter(|&high| high < width).map(|high| 1 << high),
            };
            lies_outside(a.mul(factor), *kind, env)
        }
        _ => false,
    }
}

fn lies_outside(iv: Interval, kind: IntKind, env: &FnEnv<'_>) -> bool {
    iv.hi.is_some_and(|h| h < env.int_min(kind)) || iv.lo.is_some_and(|l| l > env.int_max(kind))
}

fn check_slice_in_bounds(
    core: &CoreState,
    start: &Operand,
    end: &Operand,
    len: &Operand,
    inclusive: bool,
    env: &FnEnv<'_>,
) -> bool {
    let s = eval_operand(core, start, env);
    let e = eval_operand(core, end, env);
    let l = eval_operand(core, len, env);
    let s_non_neg = s.iv.lo.is_some_and(|v| v >= 0);
    let s_le_e = operand_diff_bound(core, &s, &e, env).is_some_and(|c| c <= 0);
    if inclusive {
        let e_non_neg = e.iv.lo.is_some_and(|v| v >= 0);
        let e_lt_l = operand_diff_bound(core, &e, &l, env).is_some_and(|c| c <= -1);
        s_non_neg && e_non_neg && s_le_e && e_lt_l
    } else {
        let e_le_l = operand_diff_bound(core, &e, &l, env).is_some_and(|c| c <= 0);
        s_non_neg && s_le_e && e_le_l
    }
}

#[allow(clippy::too_many_arguments)]
fn check_disjoint_ranges(
    core: &CoreState,
    a_start: &Operand,
    a_end: &Operand,
    a_incl: bool,
    b_start: &Operand,
    b_end: &Operand,
    b_incl: bool,
    env: &FnEnv<'_>,
) -> bool {
    let a0 = eval_operand(core, a_start, env);
    let a1 = eval_operand(core, a_end, env);
    let b0 = eval_operand(core, b_start, env);
    let b1 = eval_operand(core, b_end, env);
    let a_lim = if a_incl { -1 } else { 0 };
    let b_lim = if b_incl { -1 } else { 0 };
    let le_limit = |x: &OperandVal, y: &OperandVal, lim: i128| {
        x.iv.hi
            .zip(y.iv.lo)
            .is_some_and(|(xh, yl)| xh.checked_sub(yl).is_some_and(|d| d <= lim))
            || operand_diff_bound(core, x, y, env).is_some_and(|c| c <= lim)
    };
    le_limit(&a1, &b0, a_lim)
        || le_limit(&b1, &a0, b_lim)
        || le_limit(&a1, &a0, a_lim)
        || le_limit(&b1, &b0, b_lim)
}

fn check_not_equal(core: &CoreState, lhs: &Operand, rhs: &Operand, env: &FnEnv<'_>) -> bool {
    let a = eval_operand(core, lhs, env);
    let b = eval_operand(core, rhs, env);
    if a.iv.hi.zip(b.iv.lo).is_some_and(|(ah, bl)| ah < bl)
        || b.iv.hi.zip(a.iv.lo).is_some_and(|(bh, al)| bh < al)
    {
        return true;
    }
    if operand_diff_bound(core, &a, &b, env).is_some_and(|c| c <= -1)
        || operand_diff_bound(core, &b, &a, env).is_some_and(|c| c <= -1)
    {
        return true;
    }
    if let (Some(sa), Some(c)) = (&a.sym, b.iv.as_exact())
        && core.knows_neq_const(sa, c, env)
    {
        return true;
    }
    if let (Some(sb), Some(c)) = (&b.sym, a.iv.as_exact())
        && core.knows_neq_const(sb, c, env)
    {
        return true;
    }
    matches!((&a.sym, &b.sym), (Some(sa), Some(sb)) if core.knows_neq_sym(sa, sb, env))
}

/// Checks whether `-x` cannot overflow `kind` on any valid target (`int` >= 32 bits).
fn can_negate_without_overflow(
    core: &CoreState,
    x: &OperandVal,
    kind: IntKind,
    env: &FnEnv<'_>,
) -> bool {
    if kind.is_wrapping() {
        return true;
    }
    if kind.is_unsigned() {
        return x.iv.as_exact() == Some(0);
    }
    if !operand_is_target_valid(x, kind, env) {
        return false;
    }
    // For signed `kind`, `MIN_W <= kind.min_value()`. If `x >= kind.min_value() + 1`,
    // then `x > MIN_W` on EVERY target width `W >= 32`, so `-x` fits in `[MIN_W + 1, MAX_W]`.
    if x.iv.lo.is_some_and(|l| l > env.int_min(kind)) {
        return true;
    }
    // For fixed-width signed types (or 64-bit-pinned `int`), knowing `x != MIN` is sufficient.
    if env.is_int_pinned(kind)
        && x.sym
            .as_ref()
            .is_some_and(|s| core.knows_neq_const(s, env.int_min(kind), env))
    {
        return true;
    }
    // Symbolic strict lower bound: if there exists a target-valid `y` with `y < x`,
    // then `MIN_W <= y < x`, so `x != MIN_W` on every target width!
    if let Some(xs) = &x.sym
        && has_target_valid_lower_bound(core, xs, -1, kind, env)
    {
        return true;
    }
    false
}

/// Returns true iff there exists a symbol `y` target-valid for `kind` with `x - y <= max_diff`.
/// In particular, for `max_diff = -c` (`c > 0`), this proves `x + c <= y <= MAX_W` on every target.
fn has_target_valid_upper_bound(
    core: &CoreState,
    x: &Sym,
    max_diff: i128,
    kind: IntKind,
    env: &FnEnv<'_>,
) -> bool {
    core.diffs
        .iter()
        .any(|((u, v), &d)| u == x && d <= max_diff && env.is_target_valid_for(v, kind))
}

/// Returns true iff there exists a symbol `y` target-valid for `kind` with `y - x <= max_diff`.
/// In particular, for `max_diff = -c` (`c > 0`), this proves `MIN_W <= y <= x - c` on every target.
fn has_target_valid_lower_bound(
    core: &CoreState,
    x: &Sym,
    max_diff: i128,
    kind: IntKind,
    env: &FnEnv<'_>,
) -> bool {
    core.diffs
        .iter()
        .any(|((u, v), &d)| v == x && d <= max_diff && env.is_target_valid_for(u, kind))
}

/// Checks `x + c` overflow for a target-valid `x` and constant `c`.
fn check_add_const_no_overflow(
    core: &CoreState,
    x: &OperandVal,
    c: i128,
    kind: IntKind,
    env: &FnEnv<'_>,
) -> bool {
    if !operand_is_target_valid(x, kind, env) {
        return false;
    }
    if c == 0 {
        return true;
    }
    if c > 0 {
        // Lower bound: `x >= MIN_W` => `x + c > MIN_W` automatically!
        // Upper bound: either `x.hi + c <= GUAR_MAX` OR `exists target-valid y: x <= y - c`.
        if x.iv
            .hi
            .and_then(|h| h.checked_add(c))
            .is_some_and(|u| u <= env.int_max(kind))
        {
            return true;
        }
        if let Some(xs) = &x.sym
            && let Some(neg_c) = c.checked_neg()
            && has_target_valid_upper_bound(core, xs, neg_c, kind, env)
        {
            return true;
        }
        return false;
    }
    // c < 0:
    // Upper bound: `x <= MAX_W` => `x + c < MAX_W` automatically!
    // Lower bound: either `x.lo + c >= GUAR_MIN` OR `exists target-valid y: y <= x + c` (i.e. `y - x <= c`).
    if x.iv
        .lo
        .and_then(|l| l.checked_add(c))
        .is_some_and(|lo| lo >= env.int_min(kind))
    {
        return true;
    }
    if let Some(xs) = &x.sym
        && has_target_valid_lower_bound(core, xs, c, kind, env)
    {
        return true;
    }
    false
}

fn check_arith_no_overflow(
    core: &CoreState,
    op: BinaryOp,
    kind: IntKind,
    lhs: &Operand,
    rhs: &Operand,
    env: &FnEnv<'_>,
) -> bool {
    if kind.is_wrapping() {
        return true;
    }
    let a = eval_operand(core, lhs, env);
    let b = eval_operand(core, rhs, env);
    let guar_min = env.int_min(kind);
    let guar_max = env.int_max(kind);

    // 1. Concrete interval check (guaranteed to fit on every target >= 32 bits).
    let concrete_iv = match op {
        BinaryOp::Add => a.iv.add(b.iv),
        BinaryOp::Sub => a.iv.sub(b.iv),
        BinaryOp::Mul => a.iv.mul(b.iv),
        _ => Interval::TOP,
    };
    if concrete_iv.lo.is_some_and(|l| l >= guar_min)
        && concrete_iv.hi.is_some_and(|h| h <= guar_max)
    {
        return true;
    }

    // 2. Symbolic target-independent proofs (hold for every `int` width >= 32 bits).
    match op {
        BinaryOp::Add => check_add_no_overflow(core, &a, &b, kind, env),
        BinaryOp::Sub => check_sub_no_overflow(core, &a, &b, kind, env),
        BinaryOp::Mul => check_mul_no_overflow(core, &a, &b, kind, env),
        _ => false,
    }
}

fn check_add_no_overflow(
    core: &CoreState,
    a: &OperandVal,
    b: &OperandVal,
    kind: IntKind,
    env: &FnEnv<'_>,
) -> bool {
    if let Some(c) = b.iv.as_exact()
        && check_add_const_no_overflow(core, a, c, kind, env)
    {
        return true;
    }
    if let Some(c) = a.iv.as_exact()
        && check_add_const_no_overflow(core, b, c, kind, env)
    {
        return true;
    }
    if kind.is_signed()
        && operand_is_target_valid(a, kind, env)
        && operand_is_target_valid(b, kind, env)
        && ((a.iv.lo.is_some_and(|l| l >= 0) && b.iv.hi.is_some_and(|h| h <= 0))
            || (a.iv.hi.is_some_and(|h| h <= 0) && b.iv.lo.is_some_and(|l| l >= 0)))
    {
        return true;
    }
    if let Some((lo_s, hi_s, _)) = match_midpoint_add(core, a, b, env)
        && env.is_target_valid_for(&lo_s, kind)
        && env.is_target_valid_for(&hi_s, kind)
    {
        return true;
    }
    if a.iv.lo.is_some_and(|l| l >= 0)
        && b.iv.lo.is_some_and(|l| l >= 0)
        && let Some((hi_s, c)) = match_sub_bounded_add(core, a, b, env)
        && c <= 0
        && env.is_target_valid_for(&hi_s, kind)
    {
        return true;
    }
    if let (Some(sa), Some(sb)) = (a.sym.as_ref(), b.sym.as_ref()) {
        let guar_min = kind.min_value_for(env.int_width());
        let guar_max = kind.max_value_for(env.int_width());
        let a_valid = operand_is_target_valid(a, kind, env);
        let b_valid = operand_is_target_valid(b, kind, env);
        let lo_ok = (a_valid && b.iv.lo.is_some_and(|l| l >= 0))
            || (b_valid && a.iv.lo.is_some_and(|l| l >= 0))
            || add_bounded_below(core, sa, sb, kind, guar_min, env)
            || bounded_after_offset(core, a, b, kind, env, false);
        let hi_ok = (a_valid && b.iv.hi.is_some_and(|h| h <= 0))
            || (b_valid && a.iv.hi.is_some_and(|h| h <= 0))
            || add_bounded_above(core, sa, sb, kind, guar_max, env)
            || bounded_after_offset(core, a, b, kind, env, true);
        if lo_ok && hi_ok {
            return true;
        }
    }
    if a.iv.lo.is_some_and(|l| l >= 0)
        && b.iv.lo.is_some_and(|l| l >= 0)
        && let (Some(sa), Some(sb)) = (a.sym.as_ref(), b.sym.as_ref())
        && (weighted_add_bounded_by_valid(core, sa, sb, kind, env)
            || weighted_add_bounded_by_valid(core, sb, sa, kind, env))
    {
        return true;
    }
    false
}

/// `a + b` stays at or below (`above`), or at or above, some value of `kind`: one operand is that
/// far from it, and the interval of the other ends there. `off <= data.len - 64` and `d <= 60`
/// give `off + d <= data.len`.
fn bounded_after_offset(
    core: &CoreState,
    a: &OperandVal,
    b: &OperandVal,
    kind: IntKind,
    env: &FnEnv<'_>,
    above: bool,
) -> bool {
    [(a, b), (b, a)].into_iter().any(|(base, offset)| {
        let Some(sym) = base.sym.as_ref() else {
            return false;
        };
        if above {
            let slack = offset.iv.hi.and_then(i128::checked_neg);
            slack.is_some_and(|d| has_target_valid_upper_bound(core, sym, d, kind, env))
        } else {
            let slack = offset.iv.lo;
            slack.is_some_and(|d| has_target_valid_lower_bound(core, sym, d, kind, env))
        }
    })
}

fn weighted_add_bounded_by_valid(
    core: &CoreState,
    base_sym: &Sym,
    scaled_sym: &Sym,
    kind: IntKind,
    env: &FnEnv<'_>,
) -> bool {
    for (s_terms, &d1) in &core.lin_bounds {
        let [(s1, c1), (s2, c2)] = s_terms.as_slice() else {
            continue;
        };
        let (w, k) = if s1 == scaled_sym && *c1 == 1 && *c2 < 0 {
            (s2, -*c2)
        } else if s2 == scaled_sym && *c2 == 1 && *c1 < 0 {
            (s1, -*c1)
        } else {
            continue;
        };
        for (g_terms, &d2) in &core.lin_bounds {
            let [(g1, gc1), (g2, gc2), (g3, gc3)] = g_terms.as_slice() else {
                continue;
            };
            let triples = [
                (g1, *gc1, g2, *gc2, g3, *gc3),
                (g2, *gc2, g1, *gc1, g3, *gc3),
                (g3, *gc3, g1, *gc1, g2, *gc2),
            ];
            for (gw, gcw, gx, gcx, gz, gcz) in triples {
                if gw != w || gcw != k {
                    continue;
                }
                let (base_ref, z) = if gcx == 1 && gcz == -1 {
                    (gx, gz)
                } else if gcx == -1 && gcz == 1 {
                    (gz, gx)
                } else {
                    continue;
                };
                if env.is_target_valid_for(z, kind)
                    && let Some(d0) = core.diff_bound(base_sym, base_ref, env)
                    && d0
                        .checked_add(d1)
                        .and_then(|v| v.checked_add(d2))
                        .is_some_and(|bound| bound <= 0)
                {
                    return true;
                }
            }
        }
    }
    false
}

fn check_sub_no_overflow(
    core: &CoreState,
    a: &OperandVal,
    b: &OperandVal,
    kind: IntKind,
    env: &FnEnv<'_>,
) -> bool {
    if let Some(c) = b.iv.as_exact()
        && let Some(neg_c) = c.checked_neg()
        && check_add_const_no_overflow(core, a, neg_c, kind, env)
    {
        return true;
    }
    if a.sym.is_some() && a.sym == b.sym {
        return true;
    }
    if operand_is_target_valid(a, kind, env) && operand_is_target_valid(b, kind, env) {
        if kind.is_signed() {
            if a.iv.lo.is_some_and(|l| l >= 0) && b.iv.lo.is_some_and(|l| l >= 0) {
                return true;
            }
            if a.iv.hi.is_some_and(|h| h <= 0)
                && b.iv.hi.is_some_and(|h| h <= 0)
                && (can_negate_without_overflow(core, b, kind, env)
                    || a.iv.hi.is_some_and(|h| h <= -1))
            {
                return true;
            }
        } else if operand_diff_bound(core, b, a, env).is_some_and(|c| c <= 0) {
            return true;
        }
        let guar_min = kind.min_value_for(env.int_width());
        let guar_max = kind.max_value_for(env.int_width());
        let lo_ok = b.iv.hi.is_some_and(|h| h <= 0)
            || operand_diff_bound(core, b, a, env)
                .is_some_and(|d| guar_min.checked_neg().is_some_and(|m| d <= m))
            || (a.sym.is_some()
                && b.sym.is_some()
                && sub_bounded_below(
                    core,
                    a.sym.as_ref().unwrap(),
                    b.sym.as_ref().unwrap(),
                    kind,
                    env,
                ));
        let hi_ok = b.iv.lo.is_some_and(|l| l >= 0)
            || operand_diff_bound(core, a, b, env).is_some_and(|d| d <= guar_max)
            || (a.sym.is_some()
                && b.sym.is_some()
                && sub_bounded_above(
                    core,
                    a.sym.as_ref().unwrap(),
                    b.sym.as_ref().unwrap(),
                    kind,
                    env,
                ));
        if lo_ok && hi_ok {
            return true;
        }
    }
    false
}

fn add_bounded_above(
    core: &CoreState,
    sa: &Sym,
    sb: &Sym,
    kind: IntKind,
    guar_max: i128,
    env: &FnEnv<'_>,
) -> bool {
    let (x, y) = if sa <= sb { (sa, sb) } else { (sb, sa) };
    for ((a, b, c), &d) in &core.sum_bounds {
        if a == x && b == y && d <= 0 && env.is_target_valid_for(c, kind) {
            return true;
        }
    }
    for (terms, &rhs) in &core.lin_bounds {
        if let [(s1, c1), (s2, c2)] = terms.as_slice()
            && *c1 == 1
            && *c2 == 1
            && ((s1 == sa && s2 == sb) || (s1 == sb && s2 == sa))
            && rhs <= guar_max
        {
            return true;
        }
        if let [(s1, c1), (s2, c2), (s3, c3)] = terms.as_slice() {
            let triples = [
                (s1, *c1, s2, *c2, s3, *c3),
                (s1, *c1, s3, *c3, s2, *c2),
                (s2, *c2, s3, *c3, s1, *c1),
            ];
            for (u, cu, v, cv, z, cz) in triples {
                if cu == 1
                    && cv == 1
                    && cz == -1
                    && ((u == sa && v == sb) || (u == sb && v == sa))
                    && rhs <= 0
                    && env.is_target_valid_for(z, kind)
                {
                    return true;
                }
            }
        }
    }
    false
}

fn add_bounded_below(
    core: &CoreState,
    sa: &Sym,
    sb: &Sym,
    kind: IntKind,
    guar_min: i128,
    env: &FnEnv<'_>,
) -> bool {
    for (terms, &rhs) in &core.lin_bounds {
        if let [(s1, c1), (s2, c2)] = terms.as_slice()
            && *c1 == -1
            && *c2 == -1
            && ((s1 == sa && s2 == sb) || (s1 == sb && s2 == sa))
            && guar_min.checked_neg().is_some_and(|m| rhs <= m)
        {
            return true;
        }
        if let [(s1, c1), (s2, c2), (s3, c3)] = terms.as_slice() {
            let triples = [
                (s1, *c1, s2, *c2, s3, *c3),
                (s1, *c1, s3, *c3, s2, *c2),
                (s2, *c2, s3, *c3, s1, *c1),
            ];
            for (u, cu, v, cv, z, cz) in triples {
                if cu == -1
                    && cv == -1
                    && cz == 1
                    && ((u == sa && v == sb) || (u == sb && v == sa))
                    && rhs <= 0
                    && env.is_target_valid_for(z, kind)
                {
                    return true;
                }
            }
        }
    }
    false
}

fn sub_bounded_below(core: &CoreState, sa: &Sym, sb: &Sym, kind: IntKind, env: &FnEnv<'_>) -> bool {
    for ((u, v, c), &d) in &core.sum_bounds {
        if c == sa
            && d <= 0
            && ((u == sb && env.is_target_valid_for(v, kind))
                || (v == sb && env.is_target_valid_for(u, kind)))
        {
            return true;
        }
    }
    for (terms, &rhs) in &core.lin_bounds {
        if let [(s1, c1), (s2, c2), (s3, c3)] = terms.as_slice() {
            let triples = [
                (s1, *c1, s2, *c2, s3, *c3),
                (s2, *c2, s1, *c1, s3, *c3),
                (s3, *c3, s1, *c1, s2, *c2),
            ];
            for (a_s, ca, u, cu, v, cv) in triples {
                if a_s == sa
                    && ca == -1
                    && cu == 1
                    && cv == 1
                    && rhs <= 0
                    && ((u == sb && env.is_target_valid_for(v, kind))
                        || (v == sb && env.is_target_valid_for(u, kind)))
                {
                    return true;
                }
            }
        }
    }
    false
}

fn sub_bounded_above(core: &CoreState, sa: &Sym, sb: &Sym, kind: IntKind, env: &FnEnv<'_>) -> bool {
    for (terms, &rhs) in &core.lin_bounds {
        if let [(s1, c1), (s2, c2), (s3, c3)] = terms.as_slice() {
            let triples = [
                (s1, *c1, s2, *c2, s3, *c3),
                (s2, *c2, s1, *c1, s3, *c3),
                (s3, *c3, s1, *c1, s2, *c2),
            ];
            for (a_s, ca, u, cu, v, cv) in triples {
                if a_s == sa
                    && ca == 1
                    && cu == -1
                    && cv == -1
                    && rhs <= 0
                    && ((u == sb && env.is_target_valid_for(v, kind))
                        || (v == sb && env.is_target_valid_for(u, kind)))
                {
                    return true;
                }
            }
        }
    }
    false
}

fn check_mul_no_overflow(
    core: &CoreState,
    a: &OperandVal,
    b: &OperandVal,
    kind: IntKind,
    env: &FnEnv<'_>,
) -> bool {
    if a.iv.as_exact() == Some(0) || b.iv.as_exact() == Some(0) {
        return true;
    }
    if (a.iv.as_exact() == Some(1) && operand_is_target_valid(b, kind, env))
        || (b.iv.as_exact() == Some(1) && operand_is_target_valid(a, kind, env))
    {
        return true;
    }
    if kind.is_signed()
        && ((a.iv.as_exact() == Some(-1) && can_negate_without_overflow(core, b, kind, env))
            || (b.iv.as_exact() == Some(-1) && can_negate_without_overflow(core, a, kind, env)))
    {
        return true;
    }
    let scaled = if let Some(k) = b.iv.as_exact()
        && k >= 2
        && a.iv.lo.is_some_and(|l| l >= 0)
    {
        a.sym.as_ref().map(|s| (s, k))
    } else if let Some(k) = a.iv.as_exact()
        && k >= 2
        && b.iv.lo.is_some_and(|l| l >= 0)
    {
        b.sym.as_ref().map(|s| (s, k))
    } else {
        None
    };
    if let Some((sym, k)) = scaled {
        for (g_terms, &rhs) in &core.lin_bounds {
            if let [(g1, gc1), (g2, gc2)] = g_terms.as_slice() {
                let pair = if *gc1 == k && *gc2 == -1 {
                    Some((g1, g2))
                } else if *gc2 == k && *gc1 == -1 {
                    Some((g2, g1))
                } else {
                    None
                };
                if let Some((gw, dn)) = pair
                    && env.is_target_valid_for(dn, kind)
                    && let Some(d) = core.diff_bound(sym, gw, env)
                    && let Some(kd) = k.checked_mul(d)
                    && rhs.checked_add(kd).is_some_and(|bound| bound <= 0)
                {
                    return true;
                }
            }
            let [(g1, gc1), (g2, gc2), (g3, gc3)] = g_terms.as_slice() else {
                continue;
            };
            let triples = [
                (g1, *gc1, g2, *gc2, g3, *gc3),
                (g2, *gc2, g1, *gc1, g3, *gc3),
                (g3, *gc3, g1, *gc1, g2, *gc2),
            ];
            for (gw, gcw, gx, gcx, gz, gcz) in triples {
                if gcw != k {
                    continue;
                }
                let (dp, dn) = if gcx == 1 && gcz == -1 {
                    (gx, gz)
                } else if gcx == -1 && gcz == 1 {
                    (gz, gx)
                } else {
                    continue;
                };
                if env.is_target_valid_for(dn, kind)
                    && let Some(dplo) = core.interval_of(dp, env).lo
                    && let Some(d) = core.diff_bound(sym, gw, env)
                    && let Some(kd) = k.checked_mul(d)
                    && rhs
                        .checked_sub(dplo)
                        .and_then(|v| v.checked_add(kd))
                        .is_some_and(|bound| bound <= 0)
                {
                    return true;
                }
            }
        }
    }
    if let (Some(sa), Some(sb)) = (a.sym.as_ref(), b.sym.as_ref()) {
        let same_sign = (a.iv.lo.is_some_and(|l| l >= 0) && b.iv.lo.is_some_and(|l| l >= 0))
            || (a.iv.hi.is_some_and(|h| h <= 0) && b.iv.hi.is_some_and(|h| h <= 0));
        let opp_sign = (a.iv.lo.is_some_and(|l| l >= 0) && b.iv.hi.is_some_and(|h| h <= 0))
            || (a.iv.hi.is_some_and(|h| h <= 0) && b.iv.lo.is_some_and(|l| l >= 0));
        let guar_min = kind.min_value_for(env.int_width());
        let guar_max = kind.max_value_for(env.int_width());
        let lo_ok =
            same_sign || prod_bounded_by_valid(core, sa, sb, kind, guar_min, guar_max, true, env);
        let hi_ok =
            opp_sign || prod_bounded_by_valid(core, sa, sb, kind, guar_min, guar_max, false, env);
        if lo_ok && hi_ok {
            return true;
        }
    }
    false
}

#[allow(clippy::too_many_arguments)]
fn prod_bounded_by_valid(
    core: &CoreState,
    sa: &Sym,
    sb: &Sym,
    kind: IntKind,
    guar_min: i128,
    guar_max: i128,
    want_lower: bool,
    env: &FnEnv<'_>,
) -> bool {
    let ordered = if sa <= sb {
        (sa.clone(), sb.clone())
    } else {
        (sb.clone(), sa.clone())
    };
    for ((pa, pb, c_opt, is_lower), &d) in &core.prod_bounds {
        if *is_lower != want_lower {
            continue;
        }
        let target_slack = match c_opt {
            Some(c) => {
                if !env.is_target_valid_for(c, kind) {
                    continue;
                }
                0i128
            }
            None => {
                if want_lower {
                    let Some(neg_min) = guar_min.checked_neg() else {
                        continue;
                    };
                    neg_min
                } else {
                    guar_max
                }
            }
        };
        if *pa == ordered.0 && *pb == ordered.1 && d <= target_slack {
            return true;
        }
        for (changing, shared) in [(sa, sb), (sb, sa)] {
            let other = if shared == pa {
                pb
            } else if shared == pb {
                pa
            } else {
                continue;
            };
            let s_iv = core.interval_of(shared, env);
            if let Some(s_lo) = s_iv.lo
                && s_lo >= 0
            {
                let diff = if want_lower {
                    core.diff_bound(other, changing, env)
                } else {
                    core.diff_bound(changing, other, env)
                };
                if let Some(k) = diff
                    && k <= 0
                    && let Some(ks) = k.checked_mul(s_lo)
                    && d.checked_add(ks).is_some_and(|bound| bound <= target_slack)
                {
                    return true;
                }
            }
            if let Some(s_hi) = s_iv.hi
                && s_hi <= 0
            {
                let diff = if want_lower {
                    core.diff_bound(changing, other, env)
                } else {
                    core.diff_bound(other, changing, env)
                };
                if let Some(k) = diff
                    && k <= 0
                    && let Some(neg_s_hi) = s_hi.checked_neg()
                    && let Some(ks) = k.checked_mul(neg_s_hi)
                    && d.checked_add(ks).is_some_and(|bound| bound <= target_slack)
                {
                    return true;
                }
            }
        }
    }
    false
}

fn check_shl_no_overflow(
    core: &CoreState,
    kind: IntKind,
    lhs: &Operand,
    rhs: &Operand,
    env: &FnEnv<'_>,
) -> bool {
    if kind.is_wrapping() {
        return true;
    }
    let a = eval_operand(core, lhs, env);
    let b = eval_operand(core, rhs, env);
    if a.iv.as_exact() == Some(0) {
        return true;
    }
    if b.iv.as_exact() == Some(0) && operand_is_target_valid(&a, kind, env) {
        return true;
    }
    let (Some(al), Some(ah), Some(bl), Some(bh)) = (a.iv.lo, a.iv.hi, b.iv.lo, b.iv.hi) else {
        return false;
    };
    if bl < 0 || bh >= i128::from(env.int_bit_width(kind)) {
        return false;
    }
    let pow_lo = 1_i128 << (bl as u32);
    let pow_hi = 1_i128 << (bh as u32);
    let min_res = if al < 0 {
        al.checked_mul(pow_hi)
    } else {
        al.checked_mul(pow_lo)
    };
    let max_res = if ah >= 0 {
        ah.checked_mul(pow_hi)
    } else {
        ah.checked_mul(pow_lo)
    };
    min_res.is_some_and(|lo| lo >= env.int_min(kind))
        && max_res.is_some_and(|hi| hi <= env.int_max(kind))
}

/// Captures raw numeric data (intervals, type bounds, difference bounds, core state) at an
/// unproved check site without formatting any English text.
#[must_use]
pub fn collect_unproved_evidence(
    state: &AbsState,
    fact: &CheckFact,
    env: &FnEnv<'_>,
) -> Option<UnprovedEvidence> {
    let AbsState::Live { core, .. } = state else {
        return None;
    };
    let ops = fact.operands();
    let vals: Vec<OperandVal> = ops.iter().map(|op| eval_operand(core, op, env)).collect();
    let operands = vals
        .iter()
        .map(|v| OperandFact {
            sym: v.sym.clone(),
            interval: v.iv,
            type_bounds: v
                .sym
                .as_ref()
                .map_or(Interval::TOP, |s| env.sym_type_bounds(s)),
        })
        .collect();
    let mut diffs = Vec::new();
    for i in 0..vals.len() {
        for j in 0..vals.len() {
            if i != j
                && let Some(c) = operand_diff_bound(core, &vals[i], &vals[j], env)
            {
                diffs.push((i, j, c));
            }
        }
    }
    Some(UnprovedEvidence {
        core: core.clone(),
        operands,
        diffs,
        fact_limit_reached: false,
    })
}
