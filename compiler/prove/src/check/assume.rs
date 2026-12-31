//! Post-check fact assumption (`assume_check_fact`) after a check runs or is proved.

use denim_mir::{CheckFact, Operand};
use denim_sema::IntKind;

use crate::domain::{AbsState, CoreState, FnEnv, Interval};

use super::{OperandVal, eval_operand};

pub fn assume_check_fact(state: &mut AbsState, fact: &CheckFact, env: &FnEnv<'_>) {
    let AbsState::Live { core, .. } = state else {
        return;
    };
    let ok = match fact {
        CheckFact::InBounds { index, len } => assume_in_bounds(core, index, len, env),
        CheckFact::SliceInBounds {
            start,
            end,
            len,
            inclusive,
        } => assume_slice_in_bounds(core, start, end, len, *inclusive, env),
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
        CheckFact::ShiftInRange { kind, shift } => assume_shift_in_range(core, *kind, shift, env),
        CheckFact::InIntRange { value, to, .. } => {
            if env.is_int_pinned(*to) && !to.is_wrapping() {
                let v = eval_operand(core, value, env);
                let target_iv = Interval::range(env.int_min(*to), env.int_max(*to));
                v.sym.as_ref().map_or_else(
                    || v.iv.intersect(target_iv).is_some(),
                    |vs| core.tighten_interval(vs, target_iv, env),
                )
            } else {
                true
            }
        }
        CheckFact::NegNoOverflow { kind, operand } => {
            if env.is_int_pinned(*kind) && kind.is_signed() {
                let x = eval_operand(core, operand, env);
                let valid = Interval::at_least(env.int_min(*kind) + 1);
                x.sym.as_ref().map_or_else(
                    || x.iv.intersect(valid).is_some(),
                    |xs| core.tighten_interval(xs, valid, env),
                )
            } else {
                true
            }
        }
        CheckFact::ArithNoOverflow { .. }
        | CheckFact::DivNoOverflow { .. }
        | CheckFact::ShlNoOverflow { .. }
        | CheckFact::Assert { .. } => true,
        CheckFact::DisjointRanges { .. } => {
            if let Some((lhs, rhs)) = fact.as_point_pair() {
                assume_not_equal(core, lhs, rhs, env)
            } else {
                true
            }
        }
        CheckFact::Panic { .. } => false,
        CheckFact::StackDepth { .. } => true,
    };
    if !ok {
        *state = AbsState::Bottom;
    }
}

fn assume_in_bounds(core: &mut CoreState, index: &Operand, len: &Operand, env: &FnEnv<'_>) -> bool {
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

fn assume_slice_in_bounds(
    core: &mut CoreState,
    start: &Operand,
    end: &Operand,
    len: &Operand,
    inclusive: bool,
    env: &FnEnv<'_>,
) -> bool {
    let s = eval_operand(core, start, env);
    let e = eval_operand(core, end, env);
    let l = eval_operand(core, len, env);
    let mut ok = assume_non_negative(core, &s, env);
    if ok && inclusive {
        ok &= assume_non_negative(core, &e, env);
    }
    if ok {
        ok &= assume_diff_le(core, &s, &e, 0, env);
    }
    if ok {
        ok &= assume_diff_le(core, &e, &l, if inclusive { -1 } else { 0 }, env);
    }
    ok
}

fn assume_non_negative(core: &mut CoreState, v: &OperandVal, env: &FnEnv<'_>) -> bool {
    if let Some(sym) = &v.sym {
        core.tighten_interval(sym, Interval::at_least(0), env)
    } else {
        !v.iv.hi.is_some_and(|h| h < 0)
    }
}

fn assume_diff_le(
    core: &mut CoreState,
    a: &OperandVal,
    b: &OperandVal,
    bound: i128,
    env: &FnEnv<'_>,
) -> bool {
    if let (Some(sa), Some(sb)) = (&a.sym, &b.sym) {
        core.add_diff(sa.clone(), sb.clone(), bound, env)
    } else if let (Some(sa), Some(bh)) = (&a.sym, b.iv.hi)
        && let Some(max_a) = bh.checked_add(bound)
    {
        core.tighten_interval(sa, Interval::at_most(max_a), env)
    } else if let (Some(al), Some(sb)) = (a.iv.lo, &b.sym)
        && let Some(min_b) = al.checked_sub(bound)
    {
        core.tighten_interval(sb, Interval::at_least(min_b), env)
    } else {
        true
    }
}

fn assume_shift_in_range(
    core: &mut CoreState,
    kind: IntKind,
    shift: &Operand,
    env: &FnEnv<'_>,
) -> bool {
    let s = eval_operand(core, shift, env);
    let pinned = env.is_int_pinned(kind);
    let width = i128::from(env.int_bit_width(kind));
    if let Some(ss) = s.sym {
        let mut ok = core.tighten_interval(&ss, Interval::at_least(0), env);
        if ok && pinned {
            ok &= core.tighten_interval(&ss, Interval::at_most(width - 1), env);
        }
        ok
    } else {
        !(s.iv.hi.is_some_and(|h| h < 0) || (pinned && s.iv.lo.is_some_and(|l| l >= width)))
    }
}

fn assume_not_equal(core: &mut CoreState, lhs: &Operand, rhs: &Operand, env: &FnEnv<'_>) -> bool {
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
