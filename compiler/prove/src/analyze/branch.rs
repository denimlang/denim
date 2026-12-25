//! Boolean fact computation, comparison refinement, and branch splitting.

use std::collections::BTreeMap;

use denim_mir::{
    BinaryOp, BlockId, MirConstInit, MirLocalId, MirType, Operand, PlaceBase, Rvalue, Terminator,
    UnaryOp,
};

use crate::check::{OperandVal, eval_operand};
use crate::domain::{AbsState, BoolFacts, CoreState, ExprDef, FnEnv, Interval, Sym};

pub(super) fn compute_bool_facts(
    core: &CoreState,
    bools: &BTreeMap<MirLocalId, BoolFacts>,
    rvalue: &Rvalue,
    env: &FnEnv<'_>,
) -> Option<BoolFacts> {
    match rvalue {
        Rvalue::Use(Operand::ConstBool(b)) => Some(BoolFacts::from_const(*b, core)),
        Rvalue::Use(Operand::ConstRef(cid)) => {
            if let Some(c) = env.module.consts.get(cid.0)
                && let MirConstInit::Bool(b) = c.init
            {
                return Some(BoolFacts::from_const(b, core));
            }
            None
        }
        Rvalue::Use(Operand::Copy(p))
            if p.projections.is_empty()
                && let PlaceBase::Local(src_id) = p.base =>
        {
            bools.get(&src_id).cloned()
        }
        Rvalue::Unary {
            op: UnaryOp::Not,
            operand,
            ..
        } => match operand {
            Operand::ConstBool(b) => Some(BoolFacts::from_const(!b, core)),
            Operand::Copy(p)
                if p.projections.is_empty()
                    && let PlaceBase::Local(src_id) = p.base =>
            {
                bools.get(&src_id).map(BoolFacts::negated)
            }
            _ => None,
        },
        Rvalue::IntFits { operand, to, .. } => int_fits_facts(core, operand, *to, env),
        Rvalue::Binary {
            op,
            lhs,
            rhs,
            operand_ty,
            ..
        } => match operand_ty {
            MirType::Int(_)
                if matches!(
                    op,
                    BinaryOp::Eq
                        | BinaryOp::NotEq
                        | BinaryOp::Lt
                        | BinaryOp::LtEq
                        | BinaryOp::Gt
                        | BinaryOp::GtEq
                ) =>
            {
                let if_true = refine_int_cmp(core, *op, lhs, rhs, env);
                let if_false = refine_int_cmp(core, negate_cmp(*op), lhs, rhs, env);
                Some(BoolFacts { if_true, if_false })
            }
            MirType::Bool if matches!(op, BinaryOp::Eq | BinaryOp::NotEq) => {
                let is_eq = *op == BinaryOp::Eq;
                match (lhs, rhs) {
                    (Operand::Copy(p), Operand::ConstBool(b))
                    | (Operand::ConstBool(b), Operand::Copy(p))
                        if p.projections.is_empty()
                            && let PlaceBase::Local(src_id) = p.base =>
                    {
                        let bf = bools.get(&src_id)?;
                        if is_eq == *b {
                            Some(bf.clone())
                        } else {
                            Some(bf.negated())
                        }
                    }
                    (Operand::ConstBool(a), Operand::ConstBool(b)) => {
                        Some(BoolFacts::from_const((a == b) == is_eq, core))
                    }
                    _ => None,
                }
            }
            MirType::Bool if matches!(op, BinaryOp::And | BinaryOp::Or) => {
                let bf_a = eval_bool_operand(core, bools, lhs)?;
                let bf_b = eval_bool_operand(core, bools, rhs)?;
                Some(combine_bool_facts(*op, &bf_a, &bf_b, env))
            }
            _ => None,
        },
        _ => None,
    }
}

fn eval_bool_operand(
    core: &CoreState,
    bools: &BTreeMap<MirLocalId, BoolFacts>,
    op: &Operand,
) -> Option<BoolFacts> {
    match op {
        Operand::ConstBool(b) => Some(BoolFacts::from_const(*b, core)),
        Operand::Copy(p) | Operand::Move(p)
            if p.projections.is_empty()
                && let PlaceBase::Local(id) = p.base =>
        {
            bools.get(&id).cloned()
        }
        _ => None,
    }
}

fn combine_bool_facts(op: BinaryOp, a: &BoolFacts, b: &BoolFacts, env: &FnEnv<'_>) -> BoolFacts {
    let meet_opt = |x: &Option<CoreState>, y: &Option<CoreState>| -> Option<CoreState> {
        let mut c = x.clone()?;
        let yc = y.as_ref()?;
        c.meet_with(yc, env).then_some(c)
    };
    let join_opt = |x: &Option<CoreState>, y: &Option<CoreState>| -> Option<CoreState> {
        match (x, y) {
            (Some(cx), Some(cy)) => Some(cx.join(cy, env)),
            (Some(cx), None) => Some(cx.clone()),
            (None, Some(cy)) => Some(cy.clone()),
            (None, None) => None,
        }
    };
    match op {
        BinaryOp::And => BoolFacts {
            if_true: meet_opt(&a.if_true, &b.if_true),
            if_false: join_opt(&a.if_false, &b.if_false),
        },
        BinaryOp::Or => BoolFacts {
            if_true: join_opt(&a.if_true, &b.if_true),
            if_false: meet_opt(&a.if_false, &b.if_false),
        },
        _ => unreachable!(),
    }
}

const fn negate_cmp(op: BinaryOp) -> BinaryOp {
    match op {
        BinaryOp::Eq => BinaryOp::NotEq,
        BinaryOp::NotEq => BinaryOp::Eq,
        BinaryOp::Lt => BinaryOp::GtEq,
        BinaryOp::LtEq => BinaryOp::Gt,
        BinaryOp::Gt => BinaryOp::LtEq,
        BinaryOp::GtEq => BinaryOp::Lt,
        other => other,
    }
}

/// Refines a clone of `core` assuming integer comparison `lhs <op> rhs` is true.
/// Returns `None` if the comparison is provably impossible (`Bottom`).
fn int_fits_facts(
    core: &CoreState,
    operand: &Operand,
    to: denim_sema::IntKind,
    env: &FnEnv<'_>,
) -> Option<BoolFacts> {
    let value = eval_operand(core, operand, env);
    if !env.is_int_pinned(to) {
        return Some(BoolFacts {
            if_true: Some(core.clone()),
            if_false: Some(core.clone()),
        });
    }
    let to_min = env.int_min(to);
    let to_max = env.int_max(to);
    let target = Interval::range(to_min, to_max);
    if value.iv.intersect(target).is_none() {
        return Some(BoolFacts {
            if_true: None,
            if_false: Some(core.clone()),
        });
    }
    let mut if_true = core.clone();
    if let Some(sym) = &value.sym
        && !if_true.tighten_interval(sym, target, env)
    {
        return Some(BoolFacts {
            if_true: None,
            if_false: Some(core.clone()),
        });
    }
    let always_fits =
        value.iv.lo.is_some_and(|l| l >= to_min) && value.iv.hi.is_some_and(|h| h <= to_max);
    Some(BoolFacts {
        if_true: Some(if_true),
        if_false: if always_fits {
            None
        } else {
            Some(core.clone())
        },
    })
}

fn refine_int_cmp(
    core: &CoreState,
    op: BinaryOp,
    lhs: &Operand,
    rhs: &Operand,
    env: &FnEnv<'_>,
) -> Option<CoreState> {
    let mut next = core.clone();
    let a = eval_operand(&next, lhs, env);
    let b = eval_operand(&next, rhs, env);

    let ok = match op {
        BinaryOp::Eq => {
            let inter = a.iv.intersect(b.iv)?;
            let mut ok = true;
            if let Some(sa) = &a.sym {
                ok &= next.tighten_interval(sa, inter, env);
            }
            if ok && let Some(sb) = &b.sym {
                ok &= next.tighten_interval(sb, inter, env);
            }
            if ok
                && let (Some(sa), Some(sb)) = (&a.sym, &b.sym)
                && sa != sb
            {
                ok &= next.add_eq_offset(sa.clone(), sb.clone(), 0, env);
            }
            if ok {
                ok &= refine_le(&mut next, &a, &b, 0, env);
            }
            if ok {
                ok &= refine_le(&mut next, &b, &a, 0, env);
            }
            ok
        }
        BinaryOp::NotEq => {
            if let (Some(x), Some(y)) = (a.iv.as_exact(), b.iv.as_exact()) {
                x != y
            } else if let (Some(sa), Some(sb)) = (&a.sym, &b.sym) {
                next.add_neq_sym(sa.clone(), sb.clone(), env)
            } else if let (Some(sa), Some(c)) = (&a.sym, b.iv.as_exact()) {
                next.add_neq_const(sa.clone(), c, env)
            } else if let (Some(sb), Some(c)) = (&b.sym, a.iv.as_exact()) {
                next.add_neq_const(sb.clone(), c, env)
            } else {
                true
            }
        }
        BinaryOp::Lt => refine_le(&mut next, &a, &b, -1, env),
        BinaryOp::LtEq => refine_le(&mut next, &a, &b, 0, env),
        BinaryOp::Gt => refine_le(&mut next, &b, &a, -1, env),
        BinaryOp::GtEq => refine_le(&mut next, &b, &a, 0, env),
        _ => true,
    };

    if ok { Some(next) } else { None }
}

/// Refines `core` assuming `a <= b + offset` (`offset` is `0` for `<=` and `-1` for `<`).
fn refine_le(
    core: &mut CoreState,
    a: &OperandVal,
    b: &OperandVal,
    offset: i128,
    env: &FnEnv<'_>,
) -> bool {
    if let (Some(al), Some(bh)) = (a.iv.lo, b.iv.hi)
        && let Some(rhs_hi) = bh.checked_add(offset)
        && al > rhs_hi
    {
        return false;
    }
    let mut ok = true;
    if let (Some(sa), Some(bh)) = (&a.sym, b.iv.hi)
        && let Some(max_a) = bh.checked_add(offset)
    {
        ok &= core.tighten_interval(sa, Interval::at_most(max_a), env);
    }
    if ok
        && let (Some(sb), Some(al)) = (&b.sym, a.iv.lo)
        && let Some(min_b) = al.checked_sub(offset)
    {
        ok &= core.tighten_interval(sb, Interval::at_least(min_b), env);
    }
    if ok && let (Some(sa), Some(sb)) = (&a.sym, &b.sym) {
        ok &= core.add_diff(sa.clone(), sb.clone(), offset, env);
    }
    if ok
        && let Some(sa) = &a.sym
        && let Some(ExprDef::Sub(x, y)) = core.expr_defs.get(sa).cloned()
    {
        if let Some(bh) = b.iv.hi
            && let Some(bound) = bh.checked_add(offset)
        {
            ok &= core.add_diff(x.clone(), y.clone(), bound, env);
        }
        if ok
            && let Some(sb) = &b.sym
            && let Some(yh) = core.interval_of(&y, env).hi
            && let Some(bound) = yh.checked_add(offset)
        {
            ok &= core.add_diff(x.clone(), sb.clone(), bound, env);
        }
        if ok && let Some(sb) = &b.sym {
            let cx = resolve_non_temp_alias(core, &x, env);
            let cy = resolve_non_temp_alias(core, &y, env);
            let csb = resolve_non_temp_alias(core, sb, env);
            core.add_lin_bound(vec![(cx, 1), (cy, -1), (csb, -1)], offset);
        }
    }
    if ok
        && let Some(sb) = &b.sym
        && let Some(ExprDef::Sub(x, y)) = core.expr_defs.get(sb).cloned()
    {
        if let Some(al) = a.iv.lo
            && let Some(bound) = offset.checked_sub(al)
        {
            ok &= core.add_diff(y.clone(), x.clone(), bound, env);
        }
        if ok
            && let Some(sa) = &a.sym
            && let Some(yl) = core.interval_of(&y, env).lo
            && let Some(bound) = offset.checked_sub(yl)
        {
            ok &= core.add_diff(sa.clone(), x.clone(), bound, env);
        }
        if ok && let Some(sa) = &a.sym {
            let ca = resolve_non_temp_alias(core, sa, env);
            let cy = resolve_non_temp_alias(core, &y, env);
            let cx = resolve_non_temp_alias(core, &x, env);
            core.add_sum_bound(ca, cy, cx, offset);
        }
    }
    if ok
        && let Some(sa) = &a.sym
        && let Some(sb) = &b.sym
        && let Some(ExprDef::Add(x, y)) = core.expr_defs.get(sa).cloned()
    {
        refine_add_le(core, &x, &y, sb, offset, env);
    }
    if ok
        && let Some(sa) = &a.sym
        && let Some(sb) = &b.sym
        && let Some(ExprDef::Add(x, y)) = core.expr_defs.get(sb).cloned()
    {
        let csa = resolve_non_temp_alias(core, sa, env);
        let cx = resolve_non_temp_alias(core, &x, env);
        let cy = resolve_non_temp_alias(core, &y, env);
        core.add_lin_bound(vec![(csa, 1), (cx, -1), (cy, -1)], offset);
    }
    if ok
        && offset <= 0
        && let (Some(sa), Some(sb)) = (&a.sym, &b.sym)
    {
        refine_prod_le(core, sa, sb, env);
    }
    if ok
        && let Some(sa) = &a.sym
        && let Some(sb) = &b.sym
        && let Some(ExprDef::Mul(x, y)) = core.expr_defs.get(sa).cloned()
    {
        let cx = resolve_non_temp_alias(core, &x, env);
        let cy = resolve_non_temp_alias(core, &y, env);
        let csb = resolve_non_temp_alias(core, sb, env);
        core.add_prod_bound(cx, cy, csb, offset);
    }
    if ok && let (Some(sa), Some(sb)) = (&a.sym, &b.sym) {
        refine_scaled_le(core, sa, sb, offset, env);
        refine_le_quotient(core, sa, sb, offset, env);
    }
    if ok {
        ok &= core.derive_from_lin_bounds(env);
    }
    ok
}

/// Undoes a division in a guard: `a <= s / k + offset` with `s >= 0` gives
/// `k * a <= s + k * offset`, also with `s` written out when it is `x - y` or `c - y`.
/// Division rounds towards zero, so for a negative `s` this would be wrong.
fn refine_le_quotient(core: &mut CoreState, sa: &Sym, sb: &Sym, offset: i128, env: &FnEnv<'_>) {
    let Some(ExprDef::DivConst(s, k)) = core.expr_defs.get(sb).cloned() else {
        return;
    };
    let Some(slack) = k.checked_mul(offset) else {
        return;
    };
    if core.interval_of(&s, env).lo.is_none_or(|lo| lo < 0) {
        return;
    }
    let ca = resolve_non_temp_alias(core, sa, env);
    let cs = resolve_non_temp_alias(core, &s, env);
    if let Some(ExprDef::Sub(x, y)) = core.expr_defs.get(&s).cloned() {
        let cx = resolve_non_temp_alias(core, &x, env);
        let cy = resolve_non_temp_alias(core, &y, env);
        core.add_lin_bound(vec![(ca.clone(), k), (cy, 1), (cx, -1)], slack);
    }
    let sums: Vec<(Sym, i128)> = core
        .lin_bounds
        .iter()
        .filter_map(|(terms, &rhs)| match terms.as_slice() {
            [(s1, 1), (s2, 1)] if *s1 == s => Some((s2.clone(), rhs)),
            [(s1, 1), (s2, 1)] if *s2 == s => Some((s1.clone(), rhs)),
            _ => None,
        })
        .collect();
    for (other, rhs) in sums {
        if let Some(bound) = rhs.checked_add(slack) {
            core.add_lin_bound(vec![(ca.clone(), k), (other, 1)], bound);
        }
    }
    core.add_lin_bound(vec![(ca, k), (cs, -1)], slack);
}

fn refine_scaled_le(core: &mut CoreState, sa: &Sym, sb: &Sym, offset: i128, env: &FnEnv<'_>) {
    let csa = resolve_non_temp_alias(core, sa, env);
    let csb = resolve_non_temp_alias(core, sb, env);
    let lin_snapshot: Vec<(Vec<(Sym, i128)>, i128)> = core
        .lin_bounds
        .iter()
        .map(|(t, &d)| (t.clone(), d))
        .collect();
    for (terms, d) in &lin_snapshot {
        let [(s1, c1), (s2, c2)] = terms.as_slice() else {
            continue;
        };
        // `k*w - sa <= d` and `sa - csb <= offset` => `k*w - csb <= offset + d`.
        let lower_a = if s1 == sa && *c1 == -1 && *c2 > 1 {
            Some((s2, *c2))
        } else if s2 == sa && *c2 == -1 && *c1 > 1 {
            Some((s1, *c1))
        } else {
            None
        };
        if let Some((w, k)) = lower_a
            && w != &csb
            && let Some(bound) = offset.checked_add(*d)
        {
            core.add_lin_bound(vec![(w.clone(), k), (csb.clone(), -1)], bound);
        }
        // `sb + w <= d` and `csa - sb <= offset` => `csa + w <= offset + d`.
        let sum_b = if s1 == sb && *c1 == 1 && *c2 == 1 {
            Some(s2)
        } else if s2 == sb && *c2 == 1 && *c1 == 1 {
            Some(s1)
        } else {
            None
        };
        if let Some(w) = sum_b
            && let Some(bound) = offset.checked_add(*d)
        {
            core.add_lin_bound(vec![(csa.clone(), 1), (w.clone(), 1)], bound);
        }
        // `-sa - w <= d` and `sa - csb <= offset` => `-csb - w <= offset + d`.
        let neg_sum_a = if s1 == sa && *c1 == -1 && *c2 == -1 {
            Some(s2)
        } else if s2 == sa && *c2 == -1 && *c1 == -1 {
            Some(s1)
        } else {
            None
        };
        if let Some(w) = neg_sum_a
            && let Some(bound) = offset.checked_add(*d)
        {
            core.add_lin_bound(vec![(csb.clone(), -1), (w.clone(), -1)], bound);
        }
        // `sb - k*w <= d` and `csa - sb <= offset` => `csa - k*w <= offset + d`.
        let upper_b = if s1 == sb && *c1 == 1 && *c2 < -1 {
            Some((s2, -*c2))
        } else if s2 == sb && *c2 == 1 && *c1 < -1 {
            Some((s1, -*c1))
        } else {
            None
        };
        if let Some((w, k)) = upper_b
            && w != &csa
            && let Some(bound) = offset.checked_add(*d)
        {
            core.add_lin_bound(vec![(csa.clone(), 1), (w.clone(), -k)], bound);
        }
    }
}

fn refine_prod_le(core: &mut CoreState, sa: &Sym, sb: &Sym, env: &FnEnv<'_>) {
    if core.prod_bounds.is_empty() {
        return;
    }
    let csa = resolve_non_temp_alias(core, sa, env);
    let csb = resolve_non_temp_alias(core, sb, env);
    let snapshot: Vec<_> = core
        .prod_bounds
        .iter()
        .map(|(k, &v)| (k.clone(), v))
        .collect();
    for ((pa, pb, c_opt, is_lower), d) in snapshot {
        for (factor, shared) in [(&pa, &pb), (&pb, &pa)] {
            let s_iv = core.interval_of(shared, env);
            let cshared = resolve_non_temp_alias(core, shared, env);
            if !is_lower {
                if factor == sb && s_iv.lo.is_some_and(|l| l >= 0) {
                    core.add_prod_limit_bound(csa.clone(), cshared, c_opt.clone(), false, d);
                } else if factor == sa && s_iv.hi.is_some_and(|h| h <= 0) {
                    core.add_prod_limit_bound(csb.clone(), cshared, c_opt.clone(), false, d);
                }
            } else if factor == sa && s_iv.lo.is_some_and(|l| l >= 0) {
                core.add_prod_limit_bound(csb.clone(), cshared, c_opt.clone(), true, d);
            } else if factor == sb && s_iv.hi.is_some_and(|h| h <= 0) {
                core.add_prod_limit_bound(csa.clone(), cshared, c_opt.clone(), true, d);
            }
        }
    }
}

fn refine_add_le(core: &mut CoreState, x: &Sym, y: &Sym, sb: &Sym, offset: i128, env: &FnEnv<'_>) {
    let cx = resolve_non_temp_alias(core, x, env);
    let cy = resolve_non_temp_alias(core, y, env);
    let csb = resolve_non_temp_alias(core, sb, env);
    core.add_sum_bound(cx.clone(), cy.clone(), csb.clone(), offset);
    core.add_lin_bound(
        vec![(cx.clone(), 1), (cy.clone(), 1), (csb.clone(), -1)],
        offset,
    );
    // Substitute `k*w - sym <= d` for either addend (`x` or `y`) to preserve
    // `other + k*w - csb <= offset + d` across the guard (e.g. `off + 16*n <= b.len`).
    let lin_snapshot: Vec<(Vec<(Sym, i128)>, i128)> = core
        .lin_bounds
        .iter()
        .map(|(t, &d)| (t.clone(), d))
        .collect();
    for (addend, other) in [(x, &cy), (y, &cx)] {
        for (terms, d) in &lin_snapshot {
            let [(s1, c1), (s2, c2)] = terms.as_slice() else {
                continue;
            };
            let (w, k) = if s1 == addend && *c1 == -1 && *c2 > 0 {
                (s2, *c2)
            } else if s2 == addend && *c2 == -1 && *c1 > 0 {
                (s1, *c1)
            } else {
                continue;
            };
            if let Some(bound) = offset.checked_add(*d) {
                core.add_lin_bound(
                    vec![(other.clone(), 1), (w.clone(), k), (csb.clone(), -1)],
                    bound,
                );
            }
        }
    }
}

pub(super) fn resolve_non_temp_alias(
    core: &CoreState,
    sym: &crate::domain::Sym,
    env: &FnEnv<'_>,
) -> crate::domain::Sym {
    let is_temp = sym
        .base_local_id()
        .is_some_and(|lid| env.func.locals[lid.0].is_temp);
    if !is_temp {
        return sym.clone();
    }
    let mut best: Option<&crate::domain::Sym> = None;
    let mut best_depth = usize::MAX;
    for ((u, v), &d) in &core.diffs {
        if d == 0
            && u == sym
            && !v
                .base_local_id()
                .is_some_and(|lid| env.func.locals[lid.0].is_temp)
            && core.diffs.get(&(v.clone(), u.clone())) == Some(&0)
        {
            let depth = match v {
                crate::domain::Sym::Place(pk) | crate::domain::Sym::Len(pk) => pk.fields.len(),
                _ => usize::MAX,
            };
            if depth < best_depth {
                best = Some(v);
                best_depth = depth;
                if depth == 0 {
                    break;
                }
            }
        }
    }
    best.cloned().unwrap_or_else(|| sym.clone())
}

pub(super) fn transfer_terminator(
    state: AbsState,
    term: &Terminator,
    env: &FnEnv<'_>,
) -> Vec<(BlockId, AbsState)> {
    if state.is_bottom() {
        return Vec::new();
    }
    match term {
        Terminator::Goto(target) => vec![(*target, state)],
        Terminator::Branch {
            cond,
            then_bb,
            else_bb,
            line,
        } => {
            let (then_st, else_st) = split_branch(state, cond, *line, env);
            vec![(*then_bb, then_st), (*else_bb, else_st)]
        }
        Terminator::Return(_) | Terminator::Unreachable => Vec::new(),
    }
}

pub(super) fn split_branch(
    state: AbsState,
    cond: &Operand,
    branch_line: u32,
    env: &FnEnv<'_>,
) -> (AbsState, AbsState) {
    let AbsState::Live {
        core,
        bools,
        variants,
    } = state
    else {
        return (AbsState::Bottom, AbsState::Bottom);
    };

    let const_bool = match cond {
        Operand::ConstBool(b) => Some(*b),
        Operand::ConstRef(cid) => env.module.consts.get(cid.0).and_then(|c| match c.init {
            MirConstInit::Bool(b) => Some(b),
            _ => None,
        }),
        _ => None,
    };
    if let Some(b) = const_bool {
        let live = AbsState::Live {
            core,
            bools,
            variants,
        };
        return if b {
            (live, AbsState::Bottom)
        } else {
            (AbsState::Bottom, live)
        };
    }

    if let Operand::Copy(p) = cond
        && p.projections.is_empty()
        && let PlaceBase::Local(cond_id) = p.base
        && let Some(bf) = bools.get(&cond_id).cloned()
    {
        let then_st = match &bf.if_true {
            None => AbsState::Bottom,
            Some(tc) => {
                let mut c = core.clone();
                c.prov.cur_line = branch_line;
                if c.meet_with(tc, env) {
                    AbsState::Live {
                        core: c,
                        bools: bools.clone(),
                        variants: variants.clone(),
                    }
                } else {
                    AbsState::Bottom
                }
            }
        };
        let else_st = match &bf.if_false {
            None => AbsState::Bottom,
            Some(fc) => {
                let mut c = core;
                c.prov.cur_line = branch_line;
                if c.meet_with(fc, env) {
                    AbsState::Live {
                        core: c,
                        bools,
                        variants,
                    }
                } else {
                    AbsState::Bottom
                }
            }
        };
        return (then_st, else_st);
    }

    let live = AbsState::Live {
        core,
        bools,
        variants,
    };
    (live.clone(), live)
}
