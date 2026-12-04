//! Safety obligation checking, post-check assumptions, and programmer-friendly
//! explanations for unproved checks.

use proto_mir::{BinaryOp, CheckFact, MirConstInit, Operand, Place};
use proto_sema::IntKind;

use crate::KnownFact;
use crate::domain::{AbsState, CoreState, ExprDef, FnEnv, Interval, PlaceKey, Sym};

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
    if val.iv.lo.is_some_and(|l| l >= target.min_value())
        && val.iv.hi.is_some_and(|h| h <= target.max_value())
    {
        return true;
    }
    if val.int_kind.is_some_and(|k| k.can_widen_to(target)) {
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
            Operand::Copy(p) | Operand::Move(p)
                if p.projections.is_empty() =>
            {
                if let proto_mir::PlaceBase::Local(lid) = p.base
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
            // `kind.bit_width()` is 32 for `IntKind::Int`, so `0 <= shift <= 31` holds
            // on every target with `int` width >= 32 bits.
            s.iv.lo.is_some_and(|l| l >= 0)
                && s.iv.hi.is_some_and(|h| h < i128::from(kind.bit_width()))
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
        } => {
            let s = eval_operand(core, start, env);
            let e = eval_operand(core, end, env);
            let l = eval_operand(core, len, env);
            let s_non_neg = s.iv.lo.is_some_and(|v| v >= 0);
            if *inclusive {
                let e_non_neg = e.iv.lo.is_some_and(|v| v >= 0);
                let s_le_e = operand_diff_bound(core, &s, &e, env).is_some_and(|c| c <= 0);
                let e_lt_l = operand_diff_bound(core, &e, &l, env).is_some_and(|c| c <= -1);
                s_non_neg && e_non_neg && s_le_e && e_lt_l
            } else {
                let s_le_e = operand_diff_bound(core, &s, &e, env).is_some_and(|c| c <= 0);
                let e_le_l = operand_diff_bound(core, &e, &l, env).is_some_and(|c| c <= 0);
                s_non_neg && s_le_e && e_le_l
            }
        }
        CheckFact::InIntRange { value, to, .. } => {
            if to.is_wrapping() {
                return true;
            }
            let v = eval_operand(core, value, env);
            if v.iv.lo.is_some_and(|l| l >= to.min_value())
                && v.iv.hi.is_some_and(|h| h <= to.max_value())
            {
                return true;
            }
            if operand_is_target_valid(&v, *to, env) {
                return true;
            }
            // Symbolic sandwich: `to.min_value() <= v <= y` where `y` is target-valid for `to`
            // (e.g. `i64` known to lie in `0..=a.len` converted to `int`).
            if v.iv.lo.is_some_and(|l| l >= to.min_value())
                && let Some(vs) = &v.sym
                && has_target_valid_upper_bound(core, vs, 0, *to, env)
            {
                return true;
            }
            false
        }
        CheckFact::Panic { .. } | CheckFact::Assert { .. } => {
            // Reachable `panic` cannot be proved away; `Assert` is handled in `check_fact`.
            false
        }
        CheckFact::NotEqual { lhs, rhs } => {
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
            if let (Some(sa), Some(sb)) = (&a.sym, &b.sym)
                && core.knows_neq_sym(sa, sb, env)
            {
                return true;
            }
            false
        }
    }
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
    if x.iv.lo.is_some_and(|l| l > kind.min_value()) {
        return true;
    }
    // For fixed-width signed types, knowing `x != MIN` explicitly is also sufficient.
    if kind != IntKind::Int
        && x.sym
            .as_ref()
            .is_some_and(|s| core.knows_neq_const(s, kind.min_value(), env))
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
    core.diffs.iter().any(|((u, v), &d)| {
        u == x && d <= max_diff && env.is_target_valid_for(v, kind)
    })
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
    core.diffs.iter().any(|((u, v), &d)| {
        v == x && d <= max_diff && env.is_target_valid_for(u, kind)
    })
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
            .is_some_and(|u| u <= kind.max_value())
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
        .is_some_and(|lo| lo >= kind.min_value())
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
    let guar_min = kind.min_value();
    let guar_max = kind.max_value();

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
        BinaryOp::Add => {
            if let Some(c) = b.iv.as_exact()
                && check_add_const_no_overflow(core, &a, c, kind, env)
            {
                return true;
            }
            if let Some(c) = a.iv.as_exact()
                && check_add_const_no_overflow(core, &b, c, kind, env)
            {
                return true;
            }
            // Signed addition of opposite-sign target-valid values never overflows:
            // if a >= 0 and b <= 0, then MIN_W <= b <= a + b <= a <= MAX_W.
            if kind.is_signed()
                && operand_is_target_valid(&a, kind, env)
                && operand_is_target_valid(&b, kind, env)
                && ((a.iv.lo.is_some_and(|l| l >= 0) && b.iv.hi.is_some_and(|h| h <= 0))
                    || (a.iv.hi.is_some_and(|h| h <= 0) && b.iv.lo.is_some_and(|l| l >= 0)))
            {
                return true;
            }
            // Binary search midpoint: `lo + (hi - lo) / k` with `lo <= hi`, `k >= 2`.
            if let Some((lo_s, hi_s, _)) = match_midpoint_add(core, &a, &b, env)
                && env.is_target_valid_for(&lo_s, kind)
                && env.is_target_valid_for(&hi_s, kind)
            {
                return true;
            }
            false
        }
        BinaryOp::Sub => {
            if let Some(c) = b.iv.as_exact()
                && let Some(neg_c) = c.checked_neg()
                && check_add_const_no_overflow(core, &a, neg_c, kind, env)
            {
                return true;
            }
            if a.sym.is_some() && a.sym == b.sym {
                // `x - x == 0` always fits in any integer type.
                return true;
            }
            if operand_is_target_valid(&a, kind, env) && operand_is_target_valid(&b, kind, env) {
                if kind.is_signed() {
                    // Subtracting two non-negative signed values of width W:
                    // `-MAX_W <= a - b <= MAX_W`, and `-MAX_W = MIN_W + 1 > MIN_W`.
                    if a.iv.lo.is_some_and(|l| l >= 0) && b.iv.lo.is_some_and(|l| l >= 0) {
                        return true;
                    }
                    // Subtracting two non-positive values when `-b` cannot overflow:
                    // `MIN_W <= a <= a - b <= -b <= MAX_W`.
                    if a.iv.hi.is_some_and(|h| h <= 0)
                        && b.iv.hi.is_some_and(|h| h <= 0)
                        && can_negate_without_overflow(core, &b, kind, env)
                    {
                        return true;
                    }
                } else {
                    // Unsigned subtraction `a - b` fits iff `b <= a`.
                    if operand_diff_bound(core, &b, &a, env).is_some_and(|c| c <= 0) {
                        return true;
                    }
                }
            }
            false
        }
        BinaryOp::Mul => {
            if a.iv.as_exact() == Some(0) || b.iv.as_exact() == Some(0) {
                return true;
            }
            if a.iv.as_exact() == Some(1) && operand_is_target_valid(&b, kind, env) {
                return true;
            }
            if b.iv.as_exact() == Some(1) && operand_is_target_valid(&a, kind, env) {
                return true;
            }
            if kind.is_signed() {
                if a.iv.as_exact() == Some(-1) && can_negate_without_overflow(core, &b, kind, env) {
                    return true;
                }
                if b.iv.as_exact() == Some(-1) && can_negate_without_overflow(core, &a, kind, env) {
                    return true;
                }
            }
            false
        }
        _ => false,
    }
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
    if bl < 0 || bh >= i128::from(kind.bit_width()) {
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
    min_res.is_some_and(|lo| lo >= kind.min_value())
        && max_res.is_some_and(|hi| hi <= kind.max_value())
}

/// Refines `state` assuming that `fact` passed (control continued past the check).
///
/// SOUNDNESS NOTE for `IntKind::Int`:
/// Never assume `IntKind::Int` is narrowed to 32-bit bounds after a runtime check passes,
/// because on 64-bit targets values outside `i32` pass `Int` runtime checks!
pub fn assume_check_fact(state: &mut AbsState, fact: &CheckFact, env: &FnEnv<'_>) {
    let AbsState::Live { core, .. } = state else {
        return;
    };
    let ok = match fact {
        CheckFact::InBounds { index, len } => {
            let idx = eval_operand(core, index, env);
            let len_v = eval_operand(core, len, env);
            let mut ok = true;
            if let Some(isym) = &idx.sym {
                ok &= core.tighten_interval(isym, Interval::at_least(0), env);
                if let Some(lsym) = &len_v.sym {
                    ok &= core.add_diff(isym.clone(), lsym.clone(), -1, env);
                } else if let Some(l_hi) = len_v.iv.hi
                    && let Some(max_i) = l_hi.checked_sub(1)
                {
                    ok &= core.tighten_interval(isym, Interval::at_most(max_i), env);
                }
            } else if idx.iv.hi.is_some_and(|h| h < 0) {
                ok = false;
            }
            if ok
                && let Some(lsym) = &len_v.sym
                && let Some(i_lo) = idx.iv.lo
                && let Some(min_l) = i_lo.max(0).checked_add(1)
            {
                ok &= core.tighten_interval(lsym, Interval::at_least(min_l), env);
            }
            if ok
                && let (Some(il), Some(lh)) = (idx.iv.lo, len_v.iv.hi)
                && il >= lh
            {
                ok = false;
            }
            ok
        }
        CheckFact::SliceInBounds {
            start,
            end,
            len,
            inclusive,
        } => {
            let s = eval_operand(core, start, env);
            let e = eval_operand(core, end, env);
            let l = eval_operand(core, len, env);
            let mut ok = true;
            if let Some(ss) = &s.sym {
                ok &= core.tighten_interval(ss, Interval::at_least(0), env);
            } else if s.iv.hi.is_some_and(|h| h < 0) {
                ok = false;
            }
            if ok && *inclusive {
                if let Some(es) = &e.sym {
                    ok &= core.tighten_interval(es, Interval::at_least(0), env);
                } else if e.iv.hi.is_some_and(|h| h < 0) {
                    ok = false;
                }
            }
            if ok {
                let se_bound = 0;
                if let (Some(ss), Some(es)) = (&s.sym, &e.sym) {
                    ok &= core.add_diff(ss.clone(), es.clone(), se_bound, env);
                } else if let (Some(ss), Some(eh)) = (&s.sym, e.iv.hi)
                    && let Some(max_s) = eh.checked_add(se_bound)
                {
                    ok &= core.tighten_interval(ss, Interval::at_most(max_s), env);
                } else if let (Some(sl), Some(es)) = (s.iv.lo, &e.sym)
                    && let Some(min_e) = sl.checked_sub(se_bound)
                {
                    ok &= core.tighten_interval(es, Interval::at_least(min_e), env);
                }
            }
            if ok {
                let el_bound = if *inclusive { -1 } else { 0 };
                if let (Some(es), Some(ls)) = (&e.sym, &l.sym) {
                    ok &= core.add_diff(es.clone(), ls.clone(), el_bound, env);
                } else if let (Some(es), Some(lh)) = (&e.sym, l.iv.hi)
                    && let Some(max_e) = lh.checked_add(el_bound)
                {
                    ok &= core.tighten_interval(es, Interval::at_most(max_e), env);
                } else if let (Some(el), Some(ls)) = (e.iv.lo, &l.sym)
                    && let Some(min_l) = el.checked_sub(el_bound)
                {
                    ok &= core.tighten_interval(ls, Interval::at_least(min_l), env);
                }
            }
            ok
        }
        CheckFact::NonZero { divisor, .. } => {
            let d = eval_operand(core, divisor, env);
            if d.iv.as_exact() == Some(0) {
                false
            } else if let Some(ds) = d.sym {
                core.add_neq_const(ds, 0, env)
            } else {
                true
            }
        }
        CheckFact::ShiftInRange { kind, shift } => {
            let s = eval_operand(core, shift, env);
            if let Some(ss) = s.sym {
                let mut ok = core.tighten_interval(&ss, Interval::at_least(0), env);
                // Only assume upper bound `< bit_width` for fixed-width types!
                // For `IntKind::Int`, a 64-bit target allows shifts 32..=63 at runtime.
                if ok && *kind != IntKind::Int {
                    ok &= core.tighten_interval(
                        &ss,
                        Interval::at_most(i128::from(kind.bit_width()) - 1),
                        env,
                    );
                }
                ok
            } else {
                !(s.iv.hi.is_some_and(|h| h < 0)
                    || (*kind != IntKind::Int
                        && s.iv.lo.is_some_and(|l| l >= i128::from(kind.bit_width()))))
            }
        }
        CheckFact::InIntRange { value, to, .. } => {
            // Only assume `[min_value, max_value]` for fixed-width non-wrapping targets!
            // For `IntKind::Int`, 64-bit targets allow values outside `i32`.
            if *to != IntKind::Int && !to.is_wrapping() {
                let v = eval_operand(core, value, env);
                let target_iv = Interval::range(to.min_value(), to.max_value());
                if let Some(vs) = v.sym {
                    core.tighten_interval(&vs, target_iv, env)
                } else {
                    v.iv.intersect(target_iv).is_some()
                }
            } else {
                true
            }
        }
        CheckFact::NegNoOverflow { kind, operand } => {
            if *kind != IntKind::Int && kind.is_signed() {
                let x = eval_operand(core, operand, env);
                let valid = Interval::at_least(kind.min_value() + 1);
                if let Some(xs) = x.sym {
                    core.tighten_interval(&xs, valid, env)
                } else {
                    x.iv.intersect(valid).is_some()
                }
            } else {
                true
            }
        }
        CheckFact::ArithNoOverflow { .. }
        | CheckFact::DivNoOverflow { .. }
        | CheckFact::ShlNoOverflow { .. }
        | CheckFact::Assert { .. } => true,
        CheckFact::NotEqual { lhs, rhs } => {
            let a = eval_operand(core, lhs, env);
            let b = eval_operand(core, rhs, env);
            if let (Some(va), Some(vb)) = (a.iv.as_exact(), b.iv.as_exact()) {
                va != vb
            } else if let (Some(sa), Some(sb)) = (a.sym.clone(), b.sym.clone()) {
                core.add_neq_sym(sa, sb, env)
            } else if let (Some(sa), Some(c)) = (a.sym, b.iv.as_exact()) {
                core.add_neq_const(sa, c, env)
            } else if let (Some(sb), Some(c)) = (b.sym, a.iv.as_exact()) {
                core.add_neq_const(sb, c, env)
            } else {
                true
            }
        }
        CheckFact::Panic { .. } => false,
    };
    if !ok {
        *state = AbsState::Bottom;
    }
}

/// Formats a `CheckFact` in readable form, resolving `.len` temporaries back to `a.len`.
#[must_use]
pub fn describe_fact(fact: &CheckFact, env: &FnEnv<'_>) -> String {
    match fact {
        CheckFact::ArithNoOverflow { op, kind, lhs, rhs } => format!(
            "{} {} {} in {}",
            fmt_operand(lhs, env),
            op.as_str(),
            fmt_operand(rhs, env),
            kind.name()
        ),
        CheckFact::NegNoOverflow { kind, operand } => {
            format!("-{} in {}", fmt_operand(operand, env), kind.name())
        }
        CheckFact::DivNoOverflow { kind, lhs, rhs } => format!(
            "{} / {} in {}",
            fmt_operand(lhs, env),
            fmt_operand(rhs, env),
            kind.name()
        ),
        CheckFact::ShlNoOverflow { kind, lhs, rhs } => format!(
            "{} << {} in {}",
            fmt_operand(lhs, env),
            fmt_operand(rhs, env),
            kind.name()
        ),
        CheckFact::NonZero { divisor, .. } => format!("{} != 0", fmt_operand(divisor, env)),
        CheckFact::ShiftInRange { kind, shift } => {
            format!("0 <= {} < {}", fmt_operand(shift, env), kind.bit_width())
        }
        CheckFact::InBounds { index, len } => {
            let i = fmt_operand(index, env);
            format!("0 <= {i} && {i} < {}", fmt_operand(len, env))
        }
        CheckFact::SliceInBounds {
            start,
            end,
            len,
            inclusive,
        } => {
            let s = fmt_operand(start, env);
            let e = fmt_operand(end, env);
            let l = fmt_operand(len, env);
            if *inclusive {
                format!("0 <= {s} && {s} <= {e} && {e} < {l}")
            } else {
                format!("0 <= {s} && {s} <= {e} && {e} <= {l}")
            }
        }
        CheckFact::InIntRange { value, to, .. } => {
            format!("{} in {}", fmt_operand(value, env), to.name())
        }
        CheckFact::Panic { .. } => "unreachable (panic)".to_string(),
        CheckFact::Assert { cond, is_test } => {
            if *is_test {
                format!("test assert({})", fmt_operand(cond, env))
            } else {
                format!("assert({})", fmt_operand(cond, env))
            }
        }
        CheckFact::NotEqual { lhs, rhs } => {
            format!("{} != {}", fmt_operand(lhs, env), fmt_operand(rhs, env))
        }
    }
}

/// Structured plain-English explanation of an unproved runtime check (`contracts.md` §5).
pub struct UnprovedReport {
    pub reason: String,
    pub known: Vec<KnownFact>,
    pub missing: Option<String>,
    pub fixes: Vec<String>,
}

/// Produces structured plain-English report details for why `fact` could not be proved in `state`.
#[must_use]
pub fn build_unproved_report(
    state: &AbsState,
    fact: &CheckFact,
    env: &FnEnv<'_>,
) -> UnprovedReport {
    let AbsState::Live { core, .. } = state else {
        return UnprovedReport {
            reason: "unreachable".to_string(),
            known: Vec::new(),
            missing: None,
            fixes: Vec::new(),
        };
    };
    match fact {
        CheckFact::InBounds { index, len } => {
            let (i_name, i_ok) = fmt_operand_report(index, env);
            let (l_name, l_ok) = fmt_operand_report(len, env);
            let idx = eval_operand(core, index, env);
            let len_v = eval_operand(core, len, env);
            let non_neg = idx.iv.lo.is_some_and(|l| l >= 0);
            let diff = operand_diff_bound(core, &idx, &len_v, env);
            let lt_len = diff.is_some_and(|c| c <= -1);
            let le_len = diff == Some(0);

            let reason = match (non_neg, lt_len, le_len) {
                (false, false, true) => {
                    format!("`{i_name}` could be negative, or equal to `{l_name}`")
                }
                (false, false, false) => {
                    format!("`{i_name}` could be negative, or past the end (`>= {l_name}`)")
                }
                (true, false, true) => format!("`{i_name}` could be equal to `{l_name}`"),
                (true, false, false) => format!("`{i_name}` could be past the end (`>= {l_name}`)"),
                (false, true, _) => format!("`{i_name}` could be negative"),
                (true, true, _) => format!("`{i_name}` may be out of bounds for `{l_name}`"),
            };

            let known = collect_known_facts(
                core,
                &[(&idx, &i_name, i_ok), (&len_v, &l_name, l_ok)],
                env,
            );

            let ic = expr_for_cmp(&i_name);
            let lc = expr_for_cmp(&l_name);
            let missing = match (non_neg, lt_len) {
                (false, false) => Some(format!("{ic} >= 0, and {ic} < {lc}")),
                (false, true) => Some(format!("{ic} >= 0")),
                (true, false) => Some(format!("{ic} < {lc}")),
                (true, true) => None,
            };

            let fixes = if i_ok && l_ok {
                match (non_neg, lt_len) {
                    (false, false) => vec![format!("if {ic} >= 0 && {ic} < {lc} {{")],
                    (false, true) => vec![format!("if {ic} >= 0 {{")],
                    (true, false) => vec![format!("if {ic} < {lc} {{")],
                    (true, true) => Vec::new(),
                }
            } else {
                Vec::new()
            };

            UnprovedReport {
                reason,
                known,
                missing,
                fixes,
            }
        }
        CheckFact::SliceInBounds {
            start,
            end,
            len,
            inclusive,
        } => {
            let (s_name, s_ok) = fmt_operand_report(start, env);
            let (e_name, e_ok) = fmt_operand_report(end, env);
            let (l_name, l_ok) = fmt_operand_report(len, env);
            let sc = expr_for_cmp(&s_name);
            let ec = expr_for_cmp(&e_name);
            let lc = expr_for_cmp(&l_name);
            let s = eval_operand(core, start, env);
            let e = eval_operand(core, end, env);
            let l = eval_operand(core, len, env);
            let mut missing_parts = Vec::new();
            let mut cond_parts = Vec::new();
            if !s.iv.lo.is_some_and(|v| v >= 0) {
                missing_parts.push(format!("{sc} >= 0"));
                cond_parts.push(format!("{sc} >= 0"));
            }
            if !operand_diff_bound(core, &s, &e, env).is_some_and(|c| c <= 0) {
                missing_parts.push(format!("{sc} <= {ec}"));
                cond_parts.push(format!("{sc} <= {ec}"));
            }
            if *inclusive {
                if !operand_diff_bound(core, &e, &l, env).is_some_and(|c| c <= -1) {
                    missing_parts.push(format!("{ec} < {lc}"));
                    cond_parts.push(format!("{ec} < {lc}"));
                }
            } else if !operand_diff_bound(core, &e, &l, env).is_some_and(|c| c <= 0) {
                missing_parts.push(format!("{ec} <= {lc}"));
                cond_parts.push(format!("{ec} <= {lc}"));
            }
            let known = collect_known_facts(
                core,
                &[(&s, &s_name, s_ok), (&e, &e_name, e_ok), (&l, &l_name, l_ok)],
                env,
            );
            let missing = (!missing_parts.is_empty()).then(|| join_with_and(&missing_parts));
            let fixes = if cond_parts.is_empty() || !(s_ok && e_ok && l_ok) {
                Vec::new()
            } else {
                vec![format!("if {} {{", cond_parts.join(" && "))]
            };
            UnprovedReport {
                reason: "slice bounds could be out of range".to_string(),
                known,
                missing,
                fixes,
            }
        }
        CheckFact::NonZero {
            divisor, is_rem, ..
        } => {
            let (d_name, d_ok) = fmt_operand_report(divisor, env);
            let dc = expr_for_cmp(&d_name);
            let d = eval_operand(core, divisor, env);
            let op_name = if *is_rem { "remainder" } else { "division" };
            let known = collect_known_facts(core, &[(&d, &d_name, d_ok)], env);
            let fixes = if d_ok {
                vec![format!("if {dc} != 0 {{")]
            } else {
                Vec::new()
            };
            UnprovedReport {
                reason: format!("`{d_name}` could be `0` in {op_name}"),
                known,
                missing: Some(format!("{dc} != 0")),
                fixes,
            }
        }
        CheckFact::ArithNoOverflow { op, kind, lhs, rhs } => {
            let (a_name, a_ok) = fmt_operand_report(lhs, env);
            let (b_name, b_ok) = fmt_operand_report(rhs, env);
            let a = eval_operand(core, lhs, env);
            let b = eval_operand(core, rhs, env);
            let known = collect_known_facts(core, &[(&a, &a_name, a_ok), (&b, &b_name, b_ok)], env);
            let expr_str = format!("{a_name} {} {b_name}", op.as_str());
            let missing = Some(format!(
                "{expr_str} in {} ({})",
                kind.name(),
                kind.range_desc()
            ));
            UnprovedReport {
                reason: format!("`{expr_str}` could overflow `{}`", kind.name()),
                known,
                missing,
                fixes: Vec::new(),
            }
        }
        CheckFact::NegNoOverflow { kind, operand } => {
            let (x_name, x_ok) = fmt_operand_report(operand, env);
            let xc = expr_for_cmp(&x_name);
            let x = eval_operand(core, operand, env);
            let known = collect_known_facts(core, &[(&x, &x_name, x_ok)], env);
            let min_v = kind.min_value();
            let fixes = if x_ok {
                vec![format!("if {xc} > {min_v} {{")]
            } else {
                Vec::new()
            };
            UnprovedReport {
                reason: format!(
                    "`-{x_name}` could overflow `{}` if `{x_name}` is the minimum value",
                    kind.name()
                ),
                known,
                missing: Some(format!("{xc} > {min_v}")),
                fixes,
            }
        }
        CheckFact::DivNoOverflow { kind, lhs, rhs } => {
            let (a_name, a_ok) = fmt_operand_report(lhs, env);
            let (b_name, b_ok) = fmt_operand_report(rhs, env);
            let ac = expr_for_cmp(&a_name);
            let bc = expr_for_cmp(&b_name);
            let a = eval_operand(core, lhs, env);
            let b = eval_operand(core, rhs, env);
            let known = collect_known_facts(core, &[(&a, &a_name, a_ok), (&b, &b_name, b_ok)], env);
            let min_v = kind.min_value();
            UnprovedReport {
                reason: format!(
                    "`{a_name} / {b_name}` could overflow `{}` if `{a_name}` is minimum and `{b_name}` is `-1`",
                    kind.name()
                ),
                known,
                missing: Some(format!("{bc} != -1, or {ac} > {min_v}")),
                fixes: Vec::new(),
            }
        }
        CheckFact::ShlNoOverflow { kind, lhs, rhs } => {
            let (a_name, a_ok) = fmt_operand_report(lhs, env);
            let (b_name, b_ok) = fmt_operand_report(rhs, env);
            let a = eval_operand(core, lhs, env);
            let b = eval_operand(core, rhs, env);
            let known = collect_known_facts(core, &[(&a, &a_name, a_ok), (&b, &b_name, b_ok)], env);
            UnprovedReport {
                reason: format!("`{a_name} << {b_name}` could overflow `{}`", kind.name()),
                known,
                missing: Some(format!(
                    "{a_name} << {b_name} in {} ({})",
                    kind.name(),
                    kind.range_desc()
                )),
                fixes: Vec::new(),
            }
        }
        CheckFact::ShiftInRange { kind, shift } => {
            let (s_name, s_ok) = fmt_operand_report(shift, env);
            let sc = expr_for_cmp(&s_name);
            let s = eval_operand(core, shift, env);
            let w = i128::from(kind.bit_width());
            let ge0 = s.iv.lo.is_some_and(|l| l >= 0);
            let ltw = s.iv.hi.is_some_and(|h| h < w);
            let reason = match (ge0, ltw) {
                (false, false) => format!("shift count `{s_name}` could be negative or `>= {w}`"),
                (true, false) => format!("shift count `{s_name}` could be `>= {w}`"),
                (false, true) => format!("shift count `{s_name}` could be negative"),
                (true, true) => format!("shift count `{s_name}` could be outside `0..{w}`"),
            };
            let missing = match (ge0, ltw) {
                (false, false) => Some(format!("{sc} >= 0, and {sc} < {w}")),
                (false, true) => Some(format!("{sc} >= 0")),
                (true, false) => Some(format!("{sc} < {w}")),
                (true, true) => None,
            };
            let fixes = if s_ok {
                match (ge0, ltw) {
                    (false, false) => vec![format!("if {sc} >= 0 && {sc} < {w} {{")],
                    (false, true) => vec![format!("if {sc} >= 0 {{")],
                    (true, false) => vec![format!("if {sc} < {w} {{")],
                    (true, true) => Vec::new(),
                }
            } else {
                Vec::new()
            };
            let known = collect_known_facts(core, &[(&s, &s_name, s_ok)], env);
            UnprovedReport {
                reason,
                known,
                missing,
                fixes,
            }
        }
        CheckFact::InIntRange { value, to, .. } => {
            let (v_name, v_ok) = fmt_operand_report(value, env);
            let vc = expr_for_cmp(&v_name);
            let v = eval_operand(core, value, env);
            let min_v = to.min_value();
            let max_v = to.max_value();
            let ge_min = v.iv.lo.is_some_and(|l| l >= min_v);
            let le_max = v.iv.hi.is_some_and(|h| h <= max_v);
            let missing = match (ge_min, le_max) {
                (false, false) => Some(format!("{vc} >= {min_v}, and {vc} <= {max_v}")),
                (false, true) => Some(format!("{vc} >= {min_v}")),
                (true, false) => Some(format!("{vc} <= {max_v}")),
                (true, true) => None,
            };
            let fixes = if v_ok {
                match (ge_min, le_max) {
                    (false, false) => vec![format!("if {vc} >= {min_v} && {vc} <= {max_v} {{")],
                    (false, true) => vec![format!("if {vc} >= {min_v} {{")],
                    (true, false) => vec![format!("if {vc} <= {max_v} {{")],
                    (true, true) => Vec::new(),
                }
            } else {
                Vec::new()
            };
            let known = collect_known_facts(core, &[(&v, &v_name, v_ok)], env);
            UnprovedReport {
                reason: format!(
                    "`{v_name}` could be outside `{}` ({})",
                    to.name(),
                    to.range_desc()
                ),
                known,
                missing,
                fixes,
            }
        }
        CheckFact::Panic { .. } => UnprovedReport {
            reason: "reachable `panic`".to_string(),
            known: Vec::new(),
            missing: None,
            fixes: Vec::new(),
        },
        CheckFact::Assert { cond, is_test } => {
            let (c_name, c_ok) = fmt_operand_report(cond, env);
            let kw = if *is_test { "test assert" } else { "assert" };
            let reason = if c_ok {
                format!("`{kw}({c_name})` could not be proved")
            } else {
                format!("`{kw}` condition could not be proved")
            };
            UnprovedReport {
                reason,
                known: Vec::new(),
                missing: c_ok.then_some(c_name),
                fixes: Vec::new(),
            }
        }
        CheckFact::NotEqual { lhs, rhs } => {
            let (a_name, a_ok) = fmt_operand_report(lhs, env);
            let (b_name, b_ok) = fmt_operand_report(rhs, env);
            let a = eval_operand(core, lhs, env);
            let b = eval_operand(core, rhs, env);
            let known = collect_known_facts(core, &[(&a, &a_name, a_ok), (&b, &b_name, b_ok)], env);
            let reason = format!("`{a_name}` and `{b_name}` could be equal");
            let fixes = if a_ok && b_ok {
                vec![format!("if {a_name} != {b_name} {{ ... }}")]
            } else {
                Vec::new()
            };
            UnprovedReport {
                reason,
                known,
                missing: Some(format!("{a_name} != {b_name}")),
                fixes,
            }
        }
    }
}

fn join_with_and(parts: &[String]) -> String {
    match parts {
        [] => String::new(),
        [a] => a.clone(),
        [a, b] => format!("{a}, and {b}"),
        _ => {
            let (last, init) = parts.split_last().expect("non-empty");
            format!("{}, and {last}", init.join(", "))
        }
    }
}

fn fmt_sym_name(sym: &Sym, env: &FnEnv<'_>) -> String {
    match sym {
        Sym::Place(pk) => env.format_place_key(pk),
        Sym::Len(pk) => format!("{}.len", env.format_place_key(pk)),
        Sym::Tag(pk) => format!("{}.tag", env.format_place_key(pk)),
        Sym::Payload { .. } | Sym::EntryParam { .. } | Sym::CallPre { .. } => "_t0".to_string(),
    }
}

fn is_hidden_temp_name(name: &str) -> bool {
    name.starts_with("_t")
        && name[2..].bytes().next().is_some_and(|b| b.is_ascii_digit())
        && name[2..].bytes().all(|b| b.is_ascii_digit())
}

fn fmt_operand_report(op: &Operand, env: &FnEnv<'_>) -> (String, bool) {
    let raw = fmt_operand(op, env);
    if is_hidden_temp_name(&raw) || raw.contains("_t") && operand_has_unnamed_temp(op, env) {
        ("this value".to_string(), false)
    } else {
        (raw, true)
    }
}

fn operand_has_unnamed_temp(op: &Operand, env: &FnEnv<'_>) -> bool {
    match op {
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => place_has_unnamed_temp(p, env),
        _ => false,
    }
}

fn place_has_unnamed_temp(p: &Place, env: &FnEnv<'_>) -> bool {
    let base_id = match p.base {
        proto_mir::PlaceBase::Local(id) | proto_mir::PlaceBase::Deref(id) => id,
        proto_mir::PlaceBase::Global(_) => return false,
    };
    let loc = &env.func.locals[base_id.0];
    if loc.is_temp
        && loc.source_expr.is_none()
        && !env.temp_len_names.contains_key(&loc.id)
    {
        return true;
    }
    p.projections.iter().any(|proj| match proj {
        proto_mir::Projection::Index { index, .. } => operand_has_unnamed_temp(index, env),
        proto_mir::Projection::Field { .. } | proto_mir::Projection::RefDeref { .. } => false,
    })
}

fn expr_for_cmp(name: &str) -> String {
    let needs_parens = name.starts_with("if ")
        || name.starts_with("switch ")
        || name.contains(" & ")
        || name.contains(" | ")
        || name.contains(" ^ ")
        || name.contains(" << ")
        || name.contains(" >> ")
        || name.contains(" && ")
        || name.contains(" || ")
        || name.contains(" or ");
    if needs_parens && !(name.starts_with('(') && name.ends_with(')')) {
        format!("({name})")
    } else {
        name.to_string()
    }
}

/// Collects real facts known by the prover (intervals, relations, disequalities) about the
/// operands of a check, attaching the 1-based source line where each fact came from.
fn collect_known_facts(
    core: &CoreState,
    operands: &[(&OperandVal, &String, bool)],
    env: &FnEnv<'_>,
) -> Vec<KnownFact> {
    let mut facts: Vec<KnownFact> = Vec::new();
    let mut seen: std::collections::HashSet<String> = std::collections::HashSet::new();

    // 1. Pairwise relational facts between check operands (e.g. `i <= xs.len (line 2)`).
    for (idx_a, (va, name_a, ok_a)) in operands.iter().enumerate() {
        if !ok_a {
            continue;
        }
        let Some(sa) = &va.sym else {
            continue;
        };
        for (idx_b, (vb, name_b, ok_b)) in operands.iter().enumerate() {
            if idx_a == idx_b || !ok_b {
                continue;
            }
            let Some(sb) = &vb.sym else {
                continue;
            };
            if let Some(&c) = core.diffs.get(&(sa.clone(), sb.clone())) {
                // Skip trivial tautology `a == a` or redundant alias `a == b`.
                if name_a == name_b {
                    continue;
                }
                let text = format_diff_relation(name_a, name_b, c);
                let line = core
                    .prov
                    .diff_line
                    .get(&(sa.clone(), sb.clone()))
                    .copied()
                    .filter(|&l| l != 0);
                if seen.insert(text.clone()) {
                    facts.push(KnownFact { text, line });
                }
            }
        }
    }

    // 2. Non-trivial interval bounds and disequalities on each operand.
    for (v, name, ok) in operands {
        if !ok {
            continue;
        }
        if let Some(sym) = &v.sym {
            let type_b = env.sym_type_bounds(sym);
            let iv = core.interval_of(sym, env);
            let is_trivial_len_nonneg =
                name.ends_with(".len") && iv == Interval::at_least(0);
            if iv != type_b
                && !is_trivial_len_nonneg
                && let Some(text) = iv.display_for(name)
            {
                let lo_l = (iv.lo != type_b.lo)
                    .then(|| core.prov.lo_line.get(sym).copied().filter(|&l| l != 0))
                    .flatten();
                let hi_l = (iv.hi != type_b.hi)
                    .then(|| core.prov.hi_line.get(sym).copied().filter(|&l| l != 0))
                    .flatten();
                let line = match (lo_l, hi_l) {
                    (Some(a), Some(b)) if a == b => Some(a),
                    (Some(a), None) | (None, Some(a)) => Some(a),
                    (Some(a), Some(b)) => Some(a.max(b)),
                    (None, None) => None,
                };
                if seen.insert(text.clone()) {
                    facts.push(KnownFact { text, line });
                }
            }

            // Explicit constant disequalities (`b != 0 (line 4)`).
            for (ds, c) in &core.diseqs_const {
                if ds == sym {
                    let text = format!("{name} != {c}");
                    let line = core
                        .prov
                        .diseq_const_line
                        .get(&(ds.clone(), *c))
                        .copied()
                        .filter(|&l| l != 0);
                    if seen.insert(text.clone()) {
                        facts.push(KnownFact { text, line });
                    }
                }
            }

            // Additional relations involving `sym` and another named (non-temp) symbol.
            for ((u, w), &c) in &core.diffs {
                if u == sym {
                    if env.is_temp_place_sym(w) {
                        continue;
                    }
                    let w_name = fmt_sym_name(w, env);
                    if w_name == **name || is_hidden_temp_name(&w_name) {
                        continue;
                    }
                    let text = format_diff_relation(name, &w_name, c);
                    let line = core
                        .prov
                        .diff_line
                        .get(&(u.clone(), w.clone()))
                        .copied()
                        .filter(|&l| l != 0);
                    if line.is_some() && seen.insert(text.clone()) {
                        facts.push(KnownFact { text, line });
                    }
                }
            }
        }
    }

    // 3. Fall back to non-trivial implicit bounds (e.g. `h in 0..=4294967295` for `u32`,
    //    or `xs.len >= 0` if no user-written guard facts exist yet).
    if facts.is_empty() {
        for (v, name, ok) in operands {
            if !ok || v.sym.is_none() {
                continue;
            }
            if let Some(text) = v.iv.display_for(name)
                && seen.insert(text.clone())
            {
                facts.push(KnownFact { text, line: None });
            }
        }
    }

    facts
}

fn format_diff_relation(lhs: &str, rhs: &str, c: i128) -> String {
    if c == 0 {
        format!("{lhs} <= {rhs}")
    } else if c == -1 {
        format!("{lhs} < {rhs}")
    } else if c > 0 {
        format!("{lhs} <= {rhs} + {c}")
    } else {
        format!("{lhs} <= {rhs} - {}", c.unsigned_abs())
    }
}

fn fmt_operand(op: &Operand, env: &FnEnv<'_>) -> String {
    match op {
        Operand::Copy(p) | Operand::Move(p) => fmt_place(p, env),
        Operand::ConstInt(v, _) => v.to_string(),
        Operand::ConstBool(b) => b.to_string(),
        Operand::ConstString(s) => format!("{s:?}"),
        Operand::ConstRef(cid) => env
            .module
            .consts
            .get(cid.0)
            .map_or_else(|| format!("const#{}", cid.0), |c| c.name.clone()),
        Operand::AddrOf(p) => format!("&{}", fmt_place(p, env)),
        Operand::FnRef(fid) => env
            .module
            .functions
            .get(fid.0)
            .map_or_else(|| format!("fn#{}", fid.0), |f| f.name.clone()),
    }
}

fn fmt_place(p: &Place, env: &FnEnv<'_>) -> String {
    if let Some(pk) = PlaceKey::from_place(p) {
        return env.format_place_key(&pk);
    }
    let mut s = match p.base {
        proto_mir::PlaceBase::Local(id) | proto_mir::PlaceBase::Deref(id) => {
            let loc = &env.func.locals[id.0];
            if loc.is_temp {
                loc.source_expr.clone().unwrap_or_else(|| loc.name.clone())
            } else {
                loc.name.clone()
            }
        }
        proto_mir::PlaceBase::Global(gid) => env
            .module
            .globals
            .get(gid.0)
            .map_or_else(|| format!("global#{}", gid.0), |g| g.name.clone()),
    };
    for proj in &p.projections {
        match proj {
            proto_mir::Projection::Field {
                struct_id,
                field_idx,
                ..
            } => {
                if let Some(st) = env.module.structs.get(struct_id.0)
                    && let Some(f) = st.fields.get(*field_idx)
                {
                    s.push('.');
                    s.push_str(&f.name);
                } else {
                    s.push_str(&format!(".{field_idx}"));
                }
            }
            proto_mir::Projection::Index { index, .. } => {
                s.push_str(&format!("[{}]", fmt_operand(index, env)));
            }
            proto_mir::Projection::RefDeref { .. } => {}
        }
    }
    s
}
