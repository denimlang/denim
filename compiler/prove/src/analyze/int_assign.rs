//! Assignment dispatch and integer rvalue abstract transfer.

use std::collections::BTreeMap;

use denim_certify::linear::{BaseVar, ElemIndex};
use denim_mir::{
    BinaryOp, LenContainer, MirLocalId, MirType, Operand, PayloadKind, Place, PlaceBase, Rvalue,
    UnaryOp,
};
use denim_sema::IntKind;

use crate::check::{eval_operand, match_midpoint_add, match_sub_bounded_add};
use crate::domain::{
    AbsState, CoreState, ExprDef, FnEnv, Interval, PayloadVariant, PlaceBaseKey, PlaceKey, Sym,
    SymLeaf, VariantFacts, VariantState,
};

use super::aggregate::{collect_payload_diffs, transfer_aggregate_assign};
use super::branch::{compute_bool_facts, resolve_non_temp_alias};
use super::transfer::{invalidate_aliases_only, invalidate_write};

pub(super) fn transfer_assign(
    state: &mut AbsState,
    place: &Place,
    rvalue: &Rvalue,
    env: &FnEnv<'_>,
) {
    // 1. Plain boolean local assignment: track branch facts for `&&`, `||`, `!`, comparisons.
    if place.ty == MirType::Bool
        && place.projections.is_empty()
        && let PlaceBase::Local(dest_id) = place.base
    {
        let new_bf = {
            let AbsState::Live { core, bools, .. } = state else {
                return;
            };
            compute_bool_facts(core, bools, rvalue, env)
        };
        invalidate_write(state, place, env);
        if let AbsState::Live { bools, .. } = state
            && let Some(bf) = new_bf
        {
            bools.insert(dest_id, bf);
        }
        return;
    }

    let Some(dest_pk) = PlaceKey::from_place(place) else {
        invalidate_write(state, place, env);
        return;
    };

    // 2. Integer place assignment.
    if let MirType::Int(dest_k) = place.ty {
        transfer_int_assign(state, &dest_pk, dest_k, place, rvalue, env);
        return;
    }

    // 3. Non-integer places (views, strings, structs, enums/Option/Result).
    transfer_aggregate_assign(state, &dest_pk, place, rvalue, env);
}

type AliasProv = (Option<u32>, Option<u32>, Vec<(i128, u32)>);

fn transfer_int_assign(
    state: &mut AbsState,
    dest_pk: &PlaceKey,
    dest_k: IntKind,
    place: &Place,
    rvalue: &Rvalue,
    env: &FnEnv<'_>,
) {
    let dest_sym = Sym::Place(dest_pk.clone());

    if try_in_place_affine_shift(state, dest_pk, &dest_sym, dest_k, rvalue, env) {
        return;
    }

    let dest_is_temp_alias = dest_pk.fields.is_empty()
        && matches!(dest_pk.base, PlaceBaseKey::Local(id) if env.func.locals[id].is_temp)
        && matches!(
            rvalue,
            Rvalue::Use(Operand::Copy(_)) | Rvalue::Widen { .. } | Rvalue::Len { .. }
        );
    let (computed, alias_prov, shifted_lin, payload_unreachable) = {
        let AbsState::Live { core, variants, .. } = state else {
            return;
        };
        let mut unreachable = false;
        let computed = if let Rvalue::ReadPayload {
            place: src_place,
            kind,
            field_idx,
            ..
        } = rvalue
        {
            compute_int_read_payload(
                src_place,
                *kind,
                *field_idx,
                dest_pk,
                variants,
                env,
                &mut unreachable,
            )
        } else {
            compute_int_rvalue(core, &dest_sym, dest_k, rvalue, env)
        };
        let alias_prov = if dest_is_temp_alias {
            capture_alias_prov(core, &computed)
        } else {
            None
        };
        let shifted_lin =
            compute_lin_shift_for_assign(core, dest_pk, &dest_sym, dest_k, rvalue, &computed, env);
        (computed, alias_prov, shifted_lin, unreachable)
    };

    if payload_unreachable {
        *state = AbsState::Bottom;
        return;
    }

    invalidate_write(state, place, env);

    if !apply_computed_int(state, &dest_sym, computed, alias_prov.as_ref(), env) {
        *state = AbsState::Bottom;
        return;
    }
    if !shifted_lin.is_empty()
        && let AbsState::Live { core, .. } = state
    {
        for (terms, rhs) in shifted_lin {
            core.add_lin_bound(terms, rhs);
        }
        if !core.derive_from_lin_bounds(env) {
            *state = AbsState::Bottom;
            return;
        }
    }
    bridge_read_payload_sibling(state, dest_pk, dest_sym, rvalue, env);
}

/// Preserves `lin_bounds` across a non-wrapping assignment `dest = rvalue` whenever
/// `new_dest - old_dest` has a known lower or upper bound in the pre-state (e.g.
/// `a += data[k]`, `lo = mid + 1` with `lo <= mid`, or `hi = mid` with `mid <= hi - 1`).
fn compute_lin_shift_for_assign(
    core: &CoreState,
    dest_pk: &PlaceKey,
    dest_sym: &Sym,
    dest_k: IntKind,
    rvalue: &Rvalue,
    computed: &ComputedInt,
    env: &FnEnv<'_>,
) -> Vec<(Vec<(Sym, i128)>, i128)> {
    if dest_k.is_wrapping() || core.lin_bounds.is_empty() {
        return Vec::new();
    }
    let mut delta_lo: Option<i128> = None;
    let mut delta_hi: Option<i128> = None;
    let mut tighten = |lo: Option<i128>, hi: Option<i128>| {
        if let Some(l) = lo {
            delta_lo = Some(delta_lo.map_or(l, |cur| cur.max(l)));
        }
        if let Some(h) = hi {
            delta_hi = Some(delta_hi.map_or(h, |cur| cur.min(h)));
        }
    };

    if let Rvalue::Binary { op, lhs, rhs, .. } = rvalue
        && matches!(op, BinaryOp::Add | BinaryOp::Sub)
    {
        let a = eval_operand(core, lhs, env);
        let b = eval_operand(core, rhs, env);
        let iv = match op {
            BinaryOp::Add if a.sym.as_ref() == Some(dest_sym) => Some(b.iv),
            BinaryOp::Add if b.sym.as_ref() == Some(dest_sym) => Some(a.iv),
            BinaryOp::Sub if a.sym.as_ref() == Some(dest_sym) => Some(b.iv.neg()),
            _ => None,
        };
        if let Some(iv) = iv {
            tighten(iv.lo, iv.hi);
        }
    }
    if let Some((src, offset)) = &computed.eq_offset {
        let hi = core
            .diff_bound(src, dest_sym, env)
            .and_then(|d| d.checked_add(*offset));
        let lo = core
            .diff_bound(dest_sym, src, env)
            .and_then(i128::checked_neg)
            .and_then(|d| d.checked_add(*offset));
        tighten(lo, hi);
    }
    for (other, bound) in &computed.upper_diffs {
        let hi = core
            .diff_bound(other, dest_sym, env)
            .and_then(|d| bound.checked_add(d));
        tighten(None, hi);
    }
    for (other, bound) in &computed.lower_diffs {
        let lo = core
            .diff_bound(dest_sym, other, env)
            .and_then(|d| bound.checked_add(d))
            .and_then(i128::checked_neg);
        tighten(lo, None);
    }

    if delta_lo.is_none() && delta_hi.is_none() {
        return Vec::new();
    }
    if let (Some(lo), Some(hi)) = (delta_lo, delta_hi)
        && lo > hi
    {
        return Vec::new();
    }

    core.shifted_lin_bounds_for_add(
        dest_sym,
        Interval {
            lo: delta_lo,
            hi: delta_hi,
        },
    )
    .into_iter()
    .filter(|(terms, _)| lin_bound_survives_write(terms, dest_sym, dest_pk, env))
    .collect()
}

fn lin_bound_survives_write(
    terms: &[(Sym, i128)],
    dest_sym: &Sym,
    dest_pk: &PlaceKey,
    env: &FnEnv<'_>,
) -> bool {
    let dest_is_deref = matches!(dest_pk.base, PlaceBaseKey::Deref(_));
    let dest_addr_taken = matches!(
        dest_pk.base,
        PlaceBaseKey::Local(id) if env.addr_taken_locals.contains(&MirLocalId(id))
    );
    terms.iter().all(|(s, _)| {
        if s == dest_sym {
            return true;
        }
        let Some(spk) = s.place_key() else {
            return true;
        };
        if spk.overlaps_write(dest_pk) || dest_is_deref {
            return false;
        }
        !(dest_addr_taken
            && matches!(
                spk.base,
                PlaceBaseKey::Deref(other_id)
                    if !env.param_ptrs.contains(&MirLocalId(other_id))
            ))
    })
}

/// Fast path for in-place affine updates `x = x + c` or `x = x - c`.
fn try_in_place_affine_shift(
    state: &mut AbsState,
    dest_pk: &PlaceKey,
    dest_sym: &Sym,
    dest_k: IntKind,
    rvalue: &Rvalue,
    env: &FnEnv<'_>,
) -> bool {
    let Rvalue::Binary { op, lhs, rhs, .. } = rvalue else {
        return false;
    };
    if !matches!(op, BinaryOp::Add | BinaryOp::Sub) {
        return false;
    }
    let AbsState::Live { core, .. } = state else {
        return false;
    };
    let a = eval_operand(core, lhs, env);
    let b = eval_operand(core, rhs, env);
    let self_delta_iv = match op {
        BinaryOp::Add if a.sym.as_ref() == Some(dest_sym) => Some(b.iv),
        BinaryOp::Add if b.sym.as_ref() == Some(dest_sym) => Some(a.iv),
        BinaryOp::Sub if a.sym.as_ref() == Some(dest_sym) => Some(b.iv.neg()),
        _ => None,
    };
    let Some(delta_iv) = self_delta_iv else {
        return false;
    };
    if let Some(delta) = delta_iv.as_exact() {
        let safe_non_wrap = if !dest_k.is_wrapping() {
            true
        } else {
            let shifted = core.interval_of(dest_sym, env).add(Interval::exact(delta));
            shifted.lo.is_some_and(|l| l >= 0)
                && shifted.hi.is_some_and(|h| h <= dest_k.max_value())
        };
        if !safe_non_wrap {
            return false;
        }
        invalidate_aliases_only(state, dest_pk, env);
        if let AbsState::Live { core, .. } = state {
            core.shift_sym_in_place(dest_sym, delta, env);
        }
        return true;
    }
    if dest_k.is_wrapping() {
        return false;
    }
    let step = match op {
        BinaryOp::Add if a.sym.as_ref() == Some(dest_sym) => b.sym,
        BinaryOp::Add => a.sym,
        _ => None,
    };
    let ends = step.map_or_else(Vec::new, |step| {
        sums_with(core, dest_sym, &resolve_non_temp_alias(core, &step, env))
    });
    let ends: Vec<(Sym, i128)> = ends
        .into_iter()
        .filter(|(end, _)| {
            let beside_dest = end
                .place_key()
                .is_some_and(|pk| pk.base == dest_pk.base && !pk.overlaps_write(dest_pk));
            beside_dest || lin_bound_survives_write(&[(end.clone(), 1)], dest_sym, dest_pk, env)
        })
        .collect();
    invalidate_aliases_only(state, dest_pk, env);
    if let AbsState::Live { core, .. } = state {
        core.shift_sym_by_interval(dest_sym, delta_iv, env);
        for (end, bound) in ends {
            core.add_diff(dest_sym.clone(), end, bound, env);
        }
        let _ = core.derive_from_lin_bounds(env);
    }
    true
}

/// Each `end` with a known `dest + step - end <= bound`: after `dest += step`, `dest - end`
/// has that bound.
fn sums_with(core: &CoreState, dest: &Sym, step: &Sym) -> Vec<(Sym, i128)> {
    if step == dest {
        return Vec::new();
    }
    core.sum_bounds
        .iter()
        .filter(|((x, y, end), _)| {
            end != dest && ((x == dest && y == step) || (x == step && y == dest))
        })
        .map(|((_, _, end), &bound)| (end.clone(), bound))
        .collect()
}

fn capture_alias_prov(core: &CoreState, computed: &ComputedInt) -> Option<AliasProv> {
    let Some((src_sym, 0)) = &computed.eq_offset else {
        return None;
    };
    let lo = core.prov.lo_line.get(src_sym).copied();
    let hi = core.prov.hi_line.get(src_sym).copied();
    let diseqs: Vec<(i128, u32)> = computed
        .neq_consts
        .iter()
        .filter_map(|&c| {
            core.prov
                .diseq_const_line
                .get(&(src_sym.clone(), c))
                .copied()
                .map(|l| (c, l))
        })
        .collect();
    Some((lo, hi, diseqs))
}

fn apply_computed_int(
    state: &mut AbsState,
    dest_sym: &Sym,
    computed: ComputedInt,
    alias_prov: Option<&AliasProv>,
    env: &FnEnv<'_>,
) -> bool {
    let AbsState::Live { core, .. } = state else {
        return true;
    };
    let mut ok = true;
    if let Some(iv) = computed.iv {
        ok &= core.tighten_interval(dest_sym, iv, env);
    }
    if ok && let Some((lo_line, hi_line, _)) = alias_prov {
        match lo_line {
            Some(l) if *l != 0 => {
                core.prov.lo_line.insert(dest_sym.clone(), *l);
            }
            _ => {
                core.prov.lo_line.remove(dest_sym);
            }
        }
        match hi_line {
            Some(l) if *l != 0 => {
                core.prov.hi_line.insert(dest_sym.clone(), *l);
            }
            _ => {
                core.prov.hi_line.remove(dest_sym);
            }
        }
    }
    if ok
        && let Some((src_sym, offset)) = computed.eq_offset
        && &src_sym != dest_sym
    {
        ok &= core.add_eq_offset(dest_sym.clone(), src_sym.clone(), offset, env);
        if ok && offset == 0 {
            copy_sum_bounds_alias(core, &src_sym, dest_sym);
        }
    }
    for (other_sym, bound) in computed.upper_diffs {
        if ok && &other_sym != dest_sym {
            ok &= core.add_diff(dest_sym.clone(), other_sym, bound, env);
        }
    }
    for (other_sym, bound) in computed.lower_diffs {
        if ok && &other_sym != dest_sym {
            ok &= core.add_diff(other_sym, dest_sym.clone(), bound, env);
        }
    }
    for c in computed.neq_consts {
        if ok {
            ok &= core.add_neq_const(dest_sym.clone(), c, env);
        }
    }
    if ok && let Some((_, _, diseqs)) = alias_prov {
        for &(c, l) in diseqs {
            if l != 0 {
                core.prov.diseq_const_line.insert((dest_sym.clone(), c), l);
            }
        }
    }
    if ok && let Some(def) = computed.expr_def {
        let same_exprs: Vec<Sym> = core
            .expr_defs
            .iter()
            .filter(|&(other, other_def)| other != dest_sym && *other_def == def)
            .map(|(other, _)| other.clone())
            .collect();
        for other in same_exprs {
            if ok {
                ok &= core.add_eq_offset(dest_sym.clone(), other, 0, env);
            }
        }
        core.expr_defs.insert(dest_sym.clone(), def);
    }
    if ok {
        for (a, b, c, bound) in computed.sum_bounds {
            core.add_sum_bound(a, b, c, bound);
        }
        for (a, b, c, is_lower, bound) in computed.prod_bounds {
            core.add_prod_limit_bound(a, b, c, is_lower, bound);
        }
        for (terms, rhs) in computed.lin_bounds {
            core.add_lin_bound(terms, rhs);
        }
        record_sub_expr_sum_bounds(core, dest_sym, env);
        ok &= core.derive_from_lin_bounds(env);
    }
    ok
}

/// Copies `sum_bounds` from `src_sym` to `dest_sym` when `dest_sym == src_sym` (e.g.
/// `n := _t_if` after `if rem < 5552 then rem else 5552`).
fn copy_sum_bounds_alias(core: &mut CoreState, src_sym: &Sym, dest_sym: &Sym) {
    if core.sum_bounds.is_empty() {
        return;
    }
    let mut additions = Vec::new();
    for ((a, b, c), &bound) in &core.sum_bounds {
        if a == src_sym && b != dest_sym && c != dest_sym {
            additions.push((dest_sym.clone(), b.clone(), c.clone(), bound));
        } else if b == src_sym && a != dest_sym && c != dest_sym {
            additions.push((a.clone(), dest_sym.clone(), c.clone(), bound));
        } else if c == src_sym && a != dest_sym && b != dest_sym {
            additions.push((a.clone(), b.clone(), dest_sym.clone(), bound));
        }
    }
    for (a, b, c, bound) in additions {
        core.add_sum_bound(a, b, c, bound);
    }
}

/// Propagates `sum_bounds` when a local (including a branch-join temp) is assigned a value
/// bounded by a tracked subtraction `rem == x - y` (e.g. `n := if rem < 5552 then rem else 5552`).
fn record_sub_expr_sum_bounds(core: &mut CoreState, dest_sym: &Sym, env: &FnEnv<'_>) {
    let mut additions = Vec::new();
    for (rem_sym, def) in &core.expr_defs {
        let ExprDef::Sub(x, y) = def else {
            continue;
        };
        if rem_sym == dest_sym || x == dest_sym || y == dest_sym {
            continue;
        }
        if let Some(d) = core.diff_bound(dest_sym, rem_sym, env) {
            additions.push((dest_sym.clone(), y.clone(), x.clone(), d));
        }
    }
    for (a, b, c, d) in additions {
        core.add_sum_bound(a, b, c, d);
    }
}

/// Bridges multi-field enum payload unpacking (e.g. `case Span.Range(a, b):`):
/// records `dest == Payload(src, variant, field_idx)` inside `variants[src][variant]`
/// so subsequent `ReadPayload`s of sibling fields inherit pairwise relations (`a <= b`).
fn bridge_read_payload_sibling(
    state: &mut AbsState,
    dest_pk: &PlaceKey,
    dest_sym: Sym,
    rvalue: &Rvalue,
    env: &FnEnv<'_>,
) {
    if let Rvalue::ReadPayload {
        place: src_place,
        kind,
        field_idx,
        ..
    } = rvalue
        && let Some(src_pk) = PlaceKey::from_place(src_place)
        && !dest_pk.overlaps_write(&src_pk)
        && let AbsState::Live { variants, .. } = state
        && let Some(vf) = variants.get_mut(&src_pk)
    {
        let variant = PayloadVariant::from_payload_kind(*kind);
        if let Some(VariantState::Reachable(vc)) = vf.entries.get_mut(&variant) {
            let psym = Sym::Payload {
                place: src_pk,
                variant,
                field_idx: *field_idx,
                subfields: Vec::new(),
                leaf: SymLeaf::Value,
            };
            let _ = vc.add_eq_offset(dest_sym, psym, 0, env);
        }
    }
}

#[derive(Default)]
struct ComputedInt {
    iv: Option<Interval>,
    /// `dest == src + offset`
    eq_offset: Option<(Sym, i128)>,
    /// `dest - other <= bound`
    upper_diffs: Vec<(Sym, i128)>,
    /// `other - dest <= bound`
    lower_diffs: Vec<(Sym, i128)>,
    /// `dest != c`
    neq_consts: Vec<i128>,
    /// Extra sum bounds `a + b - c <= bound` to record after invalidating `dest`.
    sum_bounds: Vec<(Sym, Sym, Sym, i128)>,
    /// Extra product bounds to record after invalidating `dest`.
    prod_bounds: Vec<(Sym, Sym, Option<Sym>, bool, i128)>,
    /// Extra sparse linear bounds to record after invalidating `dest`.
    lin_bounds: Vec<(Vec<(Sym, i128)>, i128)>,
    expr_def: Option<ExprDef>,
}

impl ComputedInt {
    fn from_iv(iv: Interval) -> Self {
        Self {
            iv: Some(iv),
            ..Self::default()
        }
    }

    fn top() -> Self {
        Self::default()
    }
}

fn compute_int_read_payload(
    src_place: &Place,
    kind: PayloadKind,
    field_idx: usize,
    dest_pk: &PlaceKey,
    variants: &BTreeMap<PlaceKey, VariantFacts>,
    env: &FnEnv<'_>,
    unreachable: &mut bool,
) -> ComputedInt {
    let Some(src_pk) = PlaceKey::from_place(src_place) else {
        return ComputedInt::top();
    };
    let variant = PayloadVariant::from_payload_kind(kind);
    let Some(vf) = variants.get(&src_pk) else {
        return ComputedInt::top();
    };
    match vf.entries.get(&variant) {
        Some(VariantState::Unreachable) => {
            *unreachable = true;
            ComputedInt::top()
        }
        Some(VariantState::Reachable(vc)) => {
            let psym = Sym::Payload {
                place: src_pk,
                variant,
                field_idx,
                subfields: Vec::new(),
                leaf: SymLeaf::Value,
            };
            let iv = vc.interval_of(&psym, env);
            let mut out = ComputedInt::from_iv(iv);
            for (ds, c) in &vc.diseqs_const {
                if ds == &psym {
                    out.neq_consts.push(*c);
                }
            }
            collect_payload_diffs(
                vc,
                &psym,
                dest_pk,
                &mut out.upper_diffs,
                &mut out.lower_diffs,
            );
            out
        }
        None => ComputedInt::top(),
    }
}

fn compute_int_rvalue(
    core: &CoreState,
    dest_sym: &Sym,
    dest_k: IntKind,
    rvalue: &Rvalue,
    env: &FnEnv<'_>,
) -> ComputedInt {
    match rvalue {
        Rvalue::Use(op) | Rvalue::Widen { operand: op, .. } => {
            let v = eval_operand(core, op, env);
            let mut out = ComputedInt::from_iv(v.iv);
            if let Some(s) = v.sym {
                if &s != dest_sym {
                    out.eq_offset = Some((s.clone(), 0));
                }
                for (ds, c) in &core.diseqs_const {
                    if ds == &s {
                        out.neq_consts.push(*c);
                    }
                }
            }
            out
        }
        Rvalue::Convert { operand, to, .. } => {
            let v = eval_operand(core, operand, env);
            if !to.is_wrapping()
                || (v.iv.lo.is_some_and(|l| l >= 0) && v.iv.hi.is_some_and(|h| h <= to.max_value()))
            {
                let mut out = ComputedInt::from_iv(v.iv);
                if let Some(s) = v.sym
                    && &s != dest_sym
                {
                    out.eq_offset = Some((s, 0));
                }
                out
            } else if let Some(c) = v.iv.as_exact() {
                ComputedInt::from_iv(Interval::exact(to.wrap_value(c)))
            } else {
                ComputedInt::from_iv(Interval::from_int_kind(*to))
            }
        }
        Rvalue::Len { place, container } => match container {
            LenContainer::FixedArray(n) => {
                ComputedInt::from_iv(Interval::exact(i128::try_from(*n).unwrap_or(0)))
            }
            LenContainer::View | LenContainer::List | LenContainer::String => {
                compute_place_sym_rvalue(core, dest_sym, len_sym(core, place, env), env)
            }
        },
        Rvalue::ReadTag(place) => {
            let tag = PlaceKey::from_place(place).map(Sym::Tag);
            compute_place_sym_rvalue(core, dest_sym, tag, env)
        }
        Rvalue::Unary { op, operand, .. } => compute_int_unary(core, dest_k, *op, operand, env),
        Rvalue::Binary { op, lhs, rhs, .. } => {
            compute_int_binary(core, dest_sym, dest_k, *op, lhs, rhs, env)
        }
        _ => ComputedInt::top(),
    }
}

/// The symbol for `place.len`, also when `place` holds an index (`ks[oi].segs.len`). An index
/// held in a temporary is named by the local it was copied from, so two reads agree.
fn len_sym(core: &CoreState, place: &Place, env: &FnEnv<'_>) -> Option<Sym> {
    if let Some(pk) = PlaceKey::from_place(place) {
        return Some(Sym::Len(pk));
    }
    let BaseVar::ElemLen { root, mut steps } = BaseVar::elem_len(place)? else {
        return None;
    };
    for step in &mut steps {
        if let ElemIndex::Local(id) = step.index {
            let index = Sym::Place(PlaceKey {
                base: PlaceBaseKey::Local(id),
                fields: Vec::new(),
            });
            if let Sym::Place(PlaceKey {
                base: PlaceBaseKey::Local(source),
                fields,
            }) = resolve_non_temp_alias(core, &index, env)
                && fields.is_empty()
            {
                step.index = ElemIndex::Local(source);
            }
        }
    }
    let base = if root.deref {
        PlaceBaseKey::Deref(root.local)
    } else {
        PlaceBaseKey::Local(root.local)
    };
    let root = PlaceKey {
        base,
        fields: root.fields,
    };
    Some(Sym::ElemLen { root, steps })
}

fn compute_place_sym_rvalue(
    core: &CoreState,
    dest_sym: &Sym,
    sym: Option<Sym>,
    env: &FnEnv<'_>,
) -> ComputedInt {
    let Some(sym) = sym else {
        return ComputedInt::from_iv(Interval::at_least(0));
    };
    let iv = core.interval_of(&sym, env);
    let mut out = ComputedInt::from_iv(iv);
    if &sym != dest_sym {
        out.eq_offset = Some((sym, 0));
    }
    out
}

fn compute_int_unary(
    core: &CoreState,
    dest_k: IntKind,
    op: UnaryOp,
    operand: &Operand,
    env: &FnEnv<'_>,
) -> ComputedInt {
    let v = eval_operand(core, operand, env);
    match op {
        UnaryOp::Neg => {
            if !dest_k.is_wrapping() {
                ComputedInt::from_iv(v.iv.neg())
            } else if let Some(c) = v.iv.as_exact() {
                ComputedInt::from_iv(Interval::exact(dest_k.wrap_value(c.wrapping_neg())))
            } else {
                ComputedInt::from_iv(Interval::from_int_kind(dest_k))
            }
        }
        UnaryOp::BitNot => {
            if let Some(c) = v.iv.as_exact() {
                if dest_k.is_signed() {
                    ComputedInt::from_iv(Interval::exact(!c))
                } else {
                    ComputedInt::from_iv(Interval::exact(dest_k.max_value() - c))
                }
            } else {
                ComputedInt::top()
            }
        }
        UnaryOp::Not | UnaryOp::Deref => ComputedInt::top(),
    }
}

fn compute_int_binary(
    core: &CoreState,
    dest_sym: &Sym,
    dest_k: IntKind,
    op: BinaryOp,
    lhs: &Operand,
    rhs: &Operand,
    env: &FnEnv<'_>,
) -> ComputedInt {
    let a = eval_operand(core, lhs, env);
    let b = eval_operand(core, rhs, env);

    match op {
        BinaryOp::Add => compute_int_add(core, dest_sym, dest_k, &a, &b, env),
        BinaryOp::Sub => compute_int_sub(core, dest_sym, dest_k, &a, &b, env),
        BinaryOp::Mul => compute_int_mul(core, dest_sym, dest_k, lhs, rhs, env),
        BinaryOp::Div => {
            let iv = a.iv.div_trunc(b.iv);
            let mut out = ComputedInt::from_iv(iv);
            if let (Some(sa), Some(k)) = (a.sym.as_ref(), b.iv.as_exact())
                && k >= 2
                && sa != dest_sym
            {
                out.expr_def = Some(ExprDef::DivConst(sa.clone(), k));
                if a.iv.lo.is_some_and(|l| l >= 1) {
                    out.upper_diffs.push((sa.clone(), -1));
                } else if a.iv.lo.is_some_and(|l| l >= 0) {
                    out.upper_diffs.push((sa.clone(), 0));
                }
            }
            if !dest_k.is_wrapping()
                && let Some(sb) = b.sym.as_ref()
                && sb != dest_sym
                && (b.iv.lo.is_some_and(|l| l >= 1) || b.iv.hi.is_some_and(|h| h <= -1))
            {
                let cb = resolve_non_temp_alias(core, sb, env);
                if a.iv.lo.is_some_and(|l| l >= 0) {
                    if let Some(sa) = a.sym.as_ref()
                        && sa != dest_sym
                    {
                        let ca = resolve_non_temp_alias(core, sa, env);
                        out.prod_bounds
                            .push((dest_sym.clone(), cb.clone(), Some(ca), false, 0));
                    } else if let Some(k) = a.iv.as_exact() {
                        out.prod_bounds
                            .push((dest_sym.clone(), cb.clone(), None, false, k));
                    }
                }
                if a.iv.hi.is_some_and(|h| h <= 0) {
                    if let Some(sa) = a.sym.as_ref()
                        && sa != dest_sym
                    {
                        let ca = resolve_non_temp_alias(core, sa, env);
                        out.prod_bounds
                            .push((dest_sym.clone(), cb, Some(ca), true, 0));
                    } else if let Some(k) = a.iv.as_exact()
                        && let Some(neg_k) = k.checked_neg()
                    {
                        out.prod_bounds
                            .push((dest_sym.clone(), cb, None, true, neg_k));
                    }
                }
            }
            out
        }
        BinaryOp::Rem => {
            // Matches `certify/`'s `step_rem`: `a % -1 == 0`, `a % b <= b - 1` for `b >= 1`
            // (plus `-(b.hi - 1)..=(b.hi - 1)` when `b` has a known upper bound),
            // and `0 <= a % b <= min(a, b - 1)` when also `a >= 0`.
            if b.iv.as_exact() == Some(-1) {
                ComputedInt::from_iv(Interval::exact(0))
            } else if b.iv.lo.is_some_and(|l| l >= 1) {
                let mut out = if a.iv.lo.is_some_and(|l| l >= 0) {
                    let mut c = ComputedInt::from_iv(a.iv.rem_trunc(b.iv));
                    if let Some(sa) = a.sym.as_ref()
                        && sa != dest_sym
                    {
                        c.upper_diffs.push((sa.clone(), 0));
                    }
                    c
                } else {
                    let iv = match b.iv.hi.and_then(|h| h.checked_sub(1)) {
                        Some(hi) => Interval {
                            lo: hi.checked_neg(),
                            hi: Some(hi),
                        },
                        None => Interval::TOP,
                    };
                    ComputedInt::from_iv(iv)
                };
                if let Some(sb) = b.sym.as_ref()
                    && sb != dest_sym
                {
                    out.upper_diffs.push((sb.clone(), -1));
                }
                out
            } else {
                ComputedInt::top()
            }
        }
        BinaryOp::BitAnd | BinaryOp::BitOr | BinaryOp::BitXor | BinaryOp::Shr | BinaryOp::Shl => {
            compute_int_bitwise_shift(
                dest_k,
                op,
                &a,
                &b,
                is_const_int_op(rhs, env),
                env.int_width(),
            )
        }
        _ => ComputedInt::top(),
    }
}

fn compute_int_mul(
    core: &CoreState,
    dest_sym: &Sym,
    dest_k: IntKind,
    lhs: &Operand,
    rhs: &Operand,
    env: &FnEnv<'_>,
) -> ComputedInt {
    let a = eval_operand(core, lhs, env);
    let b = eval_operand(core, rhs, env);
    let math_iv = a.iv.mul(b.iv);
    if dest_k.is_wrapping()
        && !(math_iv.lo.is_some_and(|l| l >= 0)
            && math_iv.hi.is_some_and(|h| h <= dest_k.max_value()))
    {
        return if let (Some(x), Some(y)) = (a.iv.as_exact(), b.iv.as_exact()) {
            ComputedInt::from_iv(Interval::exact(dest_k.wrap_value(x.wrapping_mul(y))))
        } else {
            ComputedInt::from_iv(Interval::from_int_kind(dest_k))
        };
    }
    let mut out = ComputedInt::from_iv(math_iv);
    if dest_k.is_wrapping() {
        return out;
    }
    let scaled_sym = if is_const_int_op(rhs, env) {
        a.sym.as_ref().zip(b.iv.as_exact())
    } else if is_const_int_op(lhs, env) {
        b.sym.as_ref().zip(a.iv.as_exact())
    } else {
        None
    };
    if let Some((src, k)) = scaled_sym {
        if k > 0 {
            record_scaled_mul_bounds(core, dest_sym, src, k, env, &mut out);
        }
    } else if let (Some(sa), Some(sb)) = (a.sym.as_ref(), b.sym.as_ref())
        && sa != dest_sym
        && sb != dest_sym
    {
        let (x, y) = if sa <= sb {
            (sa.clone(), sb.clone())
        } else {
            (sb.clone(), sa.clone())
        };
        out.expr_def = Some(ExprDef::Mul(x, y));
        record_var_mul_bounds(core, dest_sym, sa, sb, env, &mut out);
    }
    out
}

fn record_var_mul_bounds(
    core: &CoreState,
    dest_sym: &Sym,
    sa: &Sym,
    sb: &Sym,
    env: &FnEnv<'_>,
    out: &mut ComputedInt,
) {
    let ordered = if sa <= sb {
        (sa.clone(), sb.clone())
    } else {
        (sb.clone(), sa.clone())
    };
    for ((pa, pb, c_opt, is_lower), &d) in &core.prod_bounds {
        if *is_lower {
            continue;
        }
        let Some(c) = c_opt else {
            continue;
        };
        if c == dest_sym {
            continue;
        }
        if *pa == ordered.0 && *pb == ordered.1 {
            out.upper_diffs.push((c.clone(), d));
            continue;
        }
        for (changing, shared) in [(sa, sb), (sb, sa)] {
            let other = if shared == pa {
                pb
            } else if shared == pb {
                pa
            } else {
                continue;
            };
            let Some(s_lo) = core.interval_of(shared, env).lo else {
                continue;
            };
            if s_lo < 0 {
                continue;
            }
            let Some(k) = core.diff_bound(changing, other, env) else {
                continue;
            };
            if k > 0 {
                continue;
            }
            if let Some(ks) = k.checked_mul(s_lo)
                && let Some(bound) = d.checked_add(ks)
            {
                out.upper_diffs.push((c.clone(), bound));
            }
            if k <= -1
                && shared != dest_sym
                && let Some(extra) = (k + 1).checked_mul(s_lo)
                && let Some(sum_bound) = d.checked_add(extra)
            {
                out.sum_bounds
                    .push((dest_sym.clone(), shared.clone(), c.clone(), sum_bound));
            }
        }
    }
}

fn record_scaled_mul_bounds(
    core: &CoreState,
    dest_sym: &Sym,
    src: &Sym,
    k: i128,
    env: &FnEnv<'_>,
    out: &mut ComputedInt,
) {
    // `k * src + rest <= d` becomes `dest + rest <= d`.
    for (terms, &d) in &core.lin_bounds {
        let mentions_dest = src != dest_sym && terms.iter().any(|(s, _)| s == dest_sym);
        if terms.contains(&(src.clone(), k)) && !mentions_dest {
            let renamed = terms.iter().map(|(s, c)| {
                if s == src {
                    (dest_sym.clone(), 1)
                } else {
                    (s.clone(), *c)
                }
            });
            out.lin_bounds.push((renamed.collect(), d));
        }
    }
    if src == dest_sym {
        // In-place `code = code * k`: any `y - k * code_old <= d` becomes `y - code_new <= d`.
        for (terms, &d) in &core.lin_bounds {
            if let [(s1, c1), (s2, c2)] = terms.as_slice() {
                if s2 == src && *c2 == -k && *c1 == 1 && s1 != dest_sym {
                    out.lower_diffs.push((s1.clone(), d));
                } else if s1 == src && *c1 == -k && *c2 == 1 && s2 != dest_sym {
                    out.lower_diffs.push((s2.clone(), d));
                } else if s2 == src && *c2 == k && *c1 == -1 && s1 != dest_sym {
                    out.upper_diffs.push((s1.clone(), d));
                } else if s1 == src && *c1 == k && *c2 == -1 && s2 != dest_sym {
                    out.upper_diffs.push((s2.clone(), d));
                }
            }
        }
        return;
    }
    // `dest = src * k`: record direct weighted bounds against non-temp `src`, and
    // propagate both upper (`src - v <= d` => `dest - k*v <= k*d`) and lower
    // (`u - src <= d` => `k*u - dest <= k*d`) differences into `lin_bounds`.
    if src
        .base_local_id()
        .is_some_and(|lid| !env.func.locals[lid.0].is_temp)
    {
        out.lin_bounds
            .push((vec![(dest_sym.clone(), 1), (src.clone(), -k)], 0));
        out.lin_bounds
            .push((vec![(dest_sym.clone(), -1), (src.clone(), k)], 0));
        // Combine `dest == k*src` with `k*src - z <= d` => `dest - z <= d`.
        for (terms, &d) in &core.lin_bounds {
            if let [(s1, c1), (s2, c2)] = terms.as_slice() {
                if s1 == src && *c1 == k && *c2 == -1 && s2 != dest_sym {
                    out.upper_diffs.push((s2.clone(), d));
                } else if s2 == src && *c2 == k && *c1 == -1 && s1 != dest_sym {
                    out.upper_diffs.push((s1.clone(), d));
                }
            }
        }
    }
    for ((u, v), &d) in &core.diffs {
        if u == src
            && v != dest_sym
            && v.base_local_id()
                .is_some_and(|lid| !env.func.locals[lid.0].is_temp)
            && let Some(kd) = k.checked_mul(d)
        {
            out.lin_bounds
                .push((vec![(dest_sym.clone(), 1), (v.clone(), -k)], kd));
            for (terms, &d2) in &core.lin_bounds {
                if let [(s1, c1), (s2, c2)] = terms.as_slice() {
                    if s1 == v
                        && *c1 == k
                        && *c2 == -1
                        && s2 != dest_sym
                        && let Some(bound) = kd.checked_add(d2)
                    {
                        out.upper_diffs.push((s2.clone(), bound));
                    } else if s2 == v
                        && *c2 == k
                        && *c1 == -1
                        && s1 != dest_sym
                        && let Some(bound) = kd.checked_add(d2)
                    {
                        out.upper_diffs.push((s1.clone(), bound));
                    }
                }
            }
        }
        if v == src
            && u != dest_sym
            && u.base_local_id()
                .is_some_and(|lid| !env.func.locals[lid.0].is_temp)
            && let Some(kd) = k.checked_mul(d)
        {
            out.lin_bounds
                .push((vec![(dest_sym.clone(), -1), (u.clone(), k)], kd));
        }
    }
}

fn is_const_int_op(op: &Operand, env: &FnEnv<'_>) -> bool {
    match op {
        Operand::ConstInt(..) => true,
        Operand::ConstRef(cid) => matches!(
            env.module.consts.get(cid.0).map(|c| &c.init),
            Some(denim_mir::MirConstInit::Int(..))
        ),
        _ => false,
    }
}

fn compute_int_add(
    core: &CoreState,
    dest_sym: &Sym,
    dest_k: IntKind,
    a: &crate::check::OperandVal,
    b: &crate::check::OperandVal,
    env: &FnEnv<'_>,
) -> ComputedInt {
    let math_iv = a.iv.add(b.iv);
    if dest_k.is_wrapping()
        && !(math_iv.lo.is_some_and(|l| l >= 0)
            && math_iv.hi.is_some_and(|h| h <= dest_k.max_value()))
    {
        return if let (Some(x), Some(y)) = (a.iv.as_exact(), b.iv.as_exact()) {
            ComputedInt::from_iv(Interval::exact(dest_k.wrap_value(x.wrapping_add(y))))
        } else {
            ComputedInt::from_iv(Interval::from_int_kind(dest_k))
        };
    }
    let mut out = ComputedInt::from_iv(math_iv);
    if let (Some(sa), Some(c)) = (a.sym.as_ref(), b.iv.as_exact())
        && sa != dest_sym
    {
        out.eq_offset = Some((sa.clone(), c));
    } else if let (Some(sb), Some(c)) = (b.sym.as_ref(), a.iv.as_exact())
        && sb != dest_sym
    {
        out.eq_offset = Some((sb.clone(), c));
    }
    if let Some((lo_s, hi_s, strict_upper)) = match_midpoint_add(core, a, b, env) {
        // `lo <= lo + (hi - lo) / k <= hi - (1 if lo < hi else 0)`
        out.lower_diffs.push((lo_s, 0));
        out.upper_diffs
            .push((hi_s, if strict_upper { -1 } else { 0 }));
    }
    if let Some((hi_s, c)) = match_sub_bounded_add(core, a, b, env) {
        out.upper_diffs.push((hi_s, c));
    }
    if let (Some(sa), Some(blo)) = (a.sym.as_ref(), b.iv.lo)
        && sa != dest_sym
        && blo >= 0
        && let Some(neg_blo) = blo.checked_neg()
    {
        out.lower_diffs.push((sa.clone(), neg_blo));
    }
    if let (Some(sa), Some(bhi)) = (a.sym.as_ref(), b.iv.hi)
        && sa != dest_sym
    {
        out.upper_diffs.push((sa.clone(), bhi));
    }
    if let (Some(sb), Some(alo)) = (b.sym.as_ref(), a.iv.lo)
        && sb != dest_sym
        && alo >= 0
        && let Some(neg_alo) = alo.checked_neg()
    {
        out.lower_diffs.push((sb.clone(), neg_alo));
    }
    if let (Some(sb), Some(ahi)) = (b.sym.as_ref(), a.iv.hi)
        && sb != dest_sym
    {
        out.upper_diffs.push((sb.clone(), ahi));
    }
    if !dest_k.is_wrapping()
        && let (Some(sa), Some(sb)) = (a.sym.as_ref(), b.sym.as_ref())
        && sa != dest_sym
        && sb != dest_sym
    {
        out.expr_def = Some(ExprDef::Add(sa.clone(), sb.clone()));
        derive_add_weighted_upper_diffs(core, dest_sym, sa, sb, env, &mut out.upper_diffs);
        derive_add_weighted_upper_diffs(core, dest_sym, sb, sa, env, &mut out.upper_diffs);
    }
    out
}

fn derive_add_weighted_upper_diffs(
    core: &CoreState,
    dest_sym: &Sym,
    base_sym: &Sym,
    scaled_sym: &Sym,
    env: &FnEnv<'_>,
    upper_diffs: &mut Vec<(Sym, i128)>,
) {
    // Combine `scaled_sym - k*w <= d1` and `base_ref + k*w - z <= d2` with `base_sym - base_ref <= d0`
    // to obtain `dest_sym - z <= d0 + d1 + d2` (e.g. `int(off) + i*16 <= b.len - 16`).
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
                if z == dest_sym {
                    continue;
                }
                if let Some(d0) = core.diff_bound(base_sym, base_ref, env)
                    && let Some(bound) = d0.checked_add(d1).and_then(|v| v.checked_add(d2))
                {
                    upper_diffs.push((z.clone(), bound));
                }
            }
        }
    }
}

fn compute_int_sub(
    core: &CoreState,
    dest_sym: &Sym,
    dest_k: IntKind,
    a: &crate::check::OperandVal,
    b: &crate::check::OperandVal,
    env: &FnEnv<'_>,
) -> ComputedInt {
    let math_iv = a.iv.sub(b.iv);
    if dest_k.is_wrapping()
        && !(math_iv.lo.is_some_and(|l| l >= 0)
            && math_iv.hi.is_some_and(|h| h <= dest_k.max_value()))
    {
        return if let (Some(x), Some(y)) = (a.iv.as_exact(), b.iv.as_exact()) {
            ComputedInt::from_iv(Interval::exact(dest_k.wrap_value(x.wrapping_sub(y))))
        } else {
            ComputedInt::from_iv(Interval::from_int_kind(dest_k))
        };
    }
    let mut out = ComputedInt::from_iv(math_iv);
    if let (Some(sa), Some(c)) = (a.sym.as_ref(), b.iv.as_exact())
        && sa != dest_sym
        && let Some(neg_c) = c.checked_neg()
    {
        out.eq_offset = Some((sa.clone(), neg_c));
    }
    if !dest_k.is_wrapping()
        && let (Some(k), Some(sb)) = (a.iv.as_exact(), b.sym.as_ref())
        && sb != dest_sym
        && let Some(neg_k) = k.checked_neg()
    {
        let cb = resolve_non_temp_alias(core, sb, env);
        out.lin_bounds
            .push((vec![(dest_sym.clone(), 1), (cb.clone(), 1)], k));
        out.lin_bounds
            .push((vec![(dest_sym.clone(), -1), (cb, -1)], neg_k));
    }
    if let (Some(sa), Some(sb)) = (a.sym.as_ref(), b.sym.as_ref()) {
        if sa == sb {
            out.iv = Some(Interval::exact(0));
        } else {
            if let Some(d_hi) = core.diff_bound(sa, sb, env) {
                out.iv = out.iv.and_then(|iv| iv.intersect(Interval::at_most(d_hi)));
            }
            if let Some(rev_hi) = core.diff_bound(sb, sa, env)
                && let Some(d_lo) = rev_hi.checked_neg()
            {
                out.iv = out.iv.and_then(|iv| iv.intersect(Interval::at_least(d_lo)));
            }
            if sa != dest_sym && sb != dest_sym {
                let ca = resolve_non_temp_alias(core, sa, env);
                let cb = resolve_non_temp_alias(core, sb, env);
                out.expr_def = Some(ExprDef::Sub(ca.clone(), cb.clone()));
                // Query existing linear bounds relating `sa - sb` to any saved measure `m`:
                // `sa - sb - m <= d`  =>  `dest - m <= d`.
                for (terms, &d) in &core.lin_bounds {
                    if terms.len() == 3 {
                        let is_a = |s: &Sym| s == sa || *s == ca;
                        let is_b = |s: &Sym| s == sb || *s == cb;
                        let coeff_a = terms.iter().find(|(s, _)| is_a(s)).map(|(_, c)| *c);
                        let coeff_b = terms.iter().find(|(s, _)| is_b(s)).map(|(_, c)| *c);
                        let other = terms.iter().find(|(s, _)| !is_a(s) && !is_b(s));
                        if let (Some(1), Some(-1), Some((m, -1))) = (coeff_a, coeff_b, other)
                            && m != dest_sym
                        {
                            out.upper_diffs.push((m.clone(), d));
                        } else if let (Some(-1), Some(1), Some((m, 1))) = (coeff_a, coeff_b, other)
                            && m != dest_sym
                        {
                            out.lower_diffs.push((m.clone(), d));
                        }
                    }
                }
                // Record exact `dest == sa - sb` in `lin_bounds` for non-temp locals and ghost
                // measures (`m := need - count`, `size := hi - lo`, synthetic `_tm*`) so
                // `shift_sym_in_place` preserves the relation after `count += 8` or `lo += 1`.
                let dest_tracks_sub = dest_sym.base_local_id().is_some_and(|lid| {
                    let loc = &env.func.locals[lid.0];
                    !loc.is_temp || loc.is_ghost
                });
                if dest_tracks_sub && !dest_k.is_wrapping() {
                    out.lin_bounds.push((
                        vec![(dest_sym.clone(), 1), (ca.clone(), -1), (cb.clone(), 1)],
                        0,
                    ));
                    out.lin_bounds
                        .push((vec![(dest_sym.clone(), -1), (ca, 1), (cb, -1)], 0));
                }
            }
        }
    }
    if let Some(sa) = a.sym.as_ref()
        && sa != dest_sym
        && let Some(b_lo) = b.iv.lo
        && let Some(neg_blo) = b_lo.checked_neg()
    {
        // `a - b <= a - b_lo`  =>  `dest - a <= -b_lo`.
        out.upper_diffs.push((sa.clone(), neg_blo));
    }
    out
}

fn compute_int_bitwise_shift(
    dest_k: IntKind,
    op: BinaryOp,
    a: &crate::check::OperandVal,
    b: &crate::check::OperandVal,
    rhs_is_const: bool,
    int_width: denim_sema::IntWidth,
) -> ComputedInt {
    match op {
        BinaryOp::BitAnd => compute_int_bitand(a, b),
        BinaryOp::BitOr => {
            if let (Some(x), Some(y)) = (a.iv.as_exact(), b.iv.as_exact()) {
                ComputedInt::from_iv(Interval::exact(x | y))
            } else {
                compute_nonneg_or(a.iv, b.iv)
            }
        }
        BinaryOp::BitXor => {
            if let (Some(x), Some(y)) = (a.iv.as_exact(), b.iv.as_exact()) {
                ComputedInt::from_iv(Interval::exact(x ^ y))
            } else {
                compute_nonneg_or(a.iv, b.iv)
            }
        }
        BinaryOp::Shr => compute_int_shr(a, b, rhs_is_const),
        BinaryOp::Shl => compute_int_shl(dest_k, a, b, rhs_is_const, int_width),
        _ => ComputedInt::top(),
    }
}

/// `a | b` and `a ^ b` of two values that are not negative: no more than `a + b`, and no more bits
/// than the longer one has.
fn compute_nonneg_or(a: Interval, b: Interval) -> ComputedInt {
    if !(a.lo.is_some_and(|l| l >= 0) && b.lo.is_some_and(|l| l >= 0)) {
        return ComputedInt::top();
    }
    let hi = a.hi.zip(b.hi).map(|(x, y)| {
        let all_bits = i128::MAX >> (x.max(y).leading_zeros() - 1);
        x.checked_add(y).map_or(all_bits, |sum| sum.min(all_bits))
    });
    ComputedInt::from_iv(Interval { lo: Some(0), hi })
}

fn compute_int_bitand(a: &crate::check::OperandVal, b: &crate::check::OperandVal) -> ComputedInt {
    if let (Some(x), Some(y)) = (a.iv.as_exact(), b.iv.as_exact()) {
        return ComputedInt::from_iv(Interval::exact(x & y));
    }
    let mut iv = Interval::TOP;
    let mut upper_diffs = Vec::new();
    if a.iv.lo.is_some_and(|l| l >= 0) {
        iv = iv
            .intersect(Interval {
                lo: Some(0),
                hi: a.iv.hi,
            })
            .unwrap_or(iv);
        if let Some(sa) = &a.sym {
            upper_diffs.push((sa.clone(), 0));
        }
    }
    if b.iv.lo.is_some_and(|l| l >= 0) {
        iv = iv
            .intersect(Interval {
                lo: Some(0),
                hi: b.iv.hi,
            })
            .unwrap_or(iv);
        if let Some(sb) = &b.sym {
            upper_diffs.push((sb.clone(), 0));
        }
    }
    ComputedInt {
        iv: Some(iv),
        upper_diffs,
        ..ComputedInt::default()
    }
}

fn compute_int_shr(
    a: &crate::check::OperandVal,
    b: &crate::check::OperandVal,
    rhs_is_const: bool,
) -> ComputedInt {
    if !(a.iv.lo.is_some_and(|l| l >= 0) && b.iv.lo.is_some_and(|l| l >= 0)) {
        return ComputedInt::top();
    }
    let (lo, hi) = if rhs_is_const {
        let lo = match (a.iv.lo, b.iv.hi) {
            (Some(al), Some(bh)) if bh < 126 => Some(al >> (bh as u32)),
            _ => Some(0),
        };
        let hi = match (a.iv.hi, b.iv.lo) {
            (Some(ah), Some(bl)) if bl < 126 => Some(ah >> (bl as u32)),
            (Some(ah), None) => Some(ah),
            _ => None,
        };
        (lo, hi)
    } else {
        (Some(0), a.iv.hi)
    };
    let mut upper_diffs = Vec::new();
    if let Some(sa) = &a.sym {
        upper_diffs.push((sa.clone(), 0));
    }
    ComputedInt {
        iv: Some(Interval { lo, hi }),
        upper_diffs,
        ..ComputedInt::default()
    }
}

fn compute_int_shl(
    dest_k: IntKind,
    a: &crate::check::OperandVal,
    b: &crate::check::OperandVal,
    rhs_is_const: bool,
    int_width: denim_sema::IntWidth,
) -> ComputedInt {
    if let (Some(al), Some(ah), Some(bl), Some(bh)) = (a.iv.lo, a.iv.hi, b.iv.lo, b.iv.hi)
        && bl >= 0
        && bh < i128::from(dest_k.bit_width_for(int_width))
    {
        let pow_hi = 1_i128 << (bh as u32);
        if rhs_is_const {
            let pow_lo = 1_i128 << (bl as u32);
            let min_v = if al < 0 {
                al.checked_mul(pow_hi)
            } else {
                al.checked_mul(pow_lo)
            };
            let max_v = if ah >= 0 {
                ah.checked_mul(pow_hi)
            } else {
                ah.checked_mul(pow_lo)
            };
            if let (Some(lo), Some(hi)) = (min_v, max_v) {
                if !dest_k.is_wrapping() || (lo >= 0 && hi <= dest_k.max_value()) {
                    return ComputedInt::from_iv(Interval::range(lo, hi));
                }
                if lo == hi {
                    return ComputedInt::from_iv(Interval::exact(dest_k.wrap_value(lo)));
                }
            }
        } else if al >= 0
            && let Some(hi) = ah.checked_mul(pow_hi)
            && (!dest_k.is_wrapping() || hi <= dest_k.max_value())
        {
            return ComputedInt::from_iv(Interval::range(al, hi));
        }
    }
    ComputedInt::top()
}
