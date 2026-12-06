//! Assignment dispatch and integer rvalue abstract transfer.

use std::collections::BTreeMap;

use proto_mir::{
    BinaryOp, LenContainer, MirType, Operand, PayloadKind, Place, PlaceBase, Rvalue, UnaryOp,
};
use proto_sema::IntKind;

use crate::check::{eval_operand, match_midpoint_add};
use crate::domain::{
    AbsState, CoreState, ExprDef, FnEnv, Interval, PayloadVariant, PlaceBaseKey, PlaceKey, Sym,
    SymLeaf, VariantFacts, VariantState,
};

use super::aggregate::{collect_payload_diffs, transfer_aggregate_assign};
use super::branch::compute_bool_facts;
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
    let (computed, alias_prov, payload_unreachable) = {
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
        (computed, alias_prov, unreachable)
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
    bridge_read_payload_sibling(state, dest_pk, dest_sym, rvalue, env);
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
    let self_delta = match op {
        BinaryOp::Add if a.sym.as_ref() == Some(dest_sym) => b.iv.as_exact(),
        BinaryOp::Add if b.sym.as_ref() == Some(dest_sym) => a.iv.as_exact(),
        BinaryOp::Sub if a.sym.as_ref() == Some(dest_sym) => {
            b.iv.as_exact().and_then(i128::checked_neg)
        }
        _ => None,
    };
    let Some(delta) = self_delta else {
        return false;
    };
    let safe_non_wrap = if !dest_k.is_wrapping() {
        true
    } else {
        let shifted = core.interval_of(dest_sym, env).add(Interval::exact(delta));
        shifted.lo.is_some_and(|l| l >= 0) && shifted.hi.is_some_and(|h| h <= dest_k.max_value())
    };
    if !safe_non_wrap {
        return false;
    }
    invalidate_aliases_only(state, dest_pk, env);
    if let AbsState::Live { core, .. } = state {
        core.shift_sym_in_place(dest_sym, delta, env);
    }
    true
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
        ok &= core.add_eq_offset(dest_sym.clone(), src_sym, offset, env);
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
        core.expr_defs.insert(dest_sym.clone(), def);
    }
    ok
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
                compute_place_sym_rvalue(core, dest_sym, place, Sym::Len, env)
            }
        },
        Rvalue::ReadTag(place) => compute_place_sym_rvalue(core, dest_sym, place, Sym::Tag, env),
        Rvalue::Unary { op, operand, .. } => compute_int_unary(core, dest_k, *op, operand, env),
        Rvalue::Binary { op, lhs, rhs, .. } => {
            compute_int_binary(core, dest_sym, dest_k, *op, lhs, rhs, env)
        }
        _ => ComputedInt::top(),
    }
}

fn compute_place_sym_rvalue(
    core: &CoreState,
    dest_sym: &Sym,
    place: &Place,
    make_sym: fn(PlaceKey) -> Sym,
    env: &FnEnv<'_>,
) -> ComputedInt {
    let Some(pk) = PlaceKey::from_place(place) else {
        return ComputedInt::from_iv(Interval::at_least(0));
    };
    let sym = make_sym(pk);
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
        UnaryOp::Not => ComputedInt::top(),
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
        BinaryOp::Mul => {
            // Gap 4 (M5d): linear certify tracks `a * b` only when one side is a compile-time constant.
            if !is_const_int_op(lhs, env) && !is_const_int_op(rhs, env) {
                return ComputedInt::top();
            }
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
            ComputedInt::from_iv(math_iv)
        }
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
            out
        }
        BinaryOp::Rem => {
            let iv = a.iv.rem_trunc(b.iv);
            let mut out = ComputedInt::from_iv(iv);
            if a.iv.lo.is_some_and(|l| l >= 0)
                && b.iv.lo.is_some_and(|l| l >= 1)
                && let Some(sb) = b.sym.as_ref()
                && sb != dest_sym
            {
                // For `a >= 0, b >= 1`: `0 <= a % b < b`.
                out.upper_diffs.push((sb.clone(), -1));
            }
            out
        }
        BinaryOp::BitAnd | BinaryOp::BitOr | BinaryOp::BitXor | BinaryOp::Shr | BinaryOp::Shl => {
            compute_int_bitwise_shift(dest_k, op, &a, &b, is_const_int_op(rhs, env))
        }
        _ => ComputedInt::top(),
    }
}

fn is_const_int_op(op: &Operand, env: &FnEnv<'_>) -> bool {
    match op {
        Operand::ConstInt(..) => true,
        Operand::ConstRef(cid) => matches!(
            env.module.consts.get(cid.0).map(|c| &c.init),
            Some(proto_mir::MirConstInit::Int(..))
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
    out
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
                out.expr_def = Some(ExprDef::Sub(sa.clone(), sb.clone()));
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
) -> ComputedInt {
    match op {
        BinaryOp::BitAnd => {
            if let (Some(x), Some(y)) = (a.iv.as_exact(), b.iv.as_exact()) {
                return ComputedInt::from_iv(Interval::exact(x & y));
            }
            let mut iv = Interval::TOP;
            if let Some(m) = a.iv.as_exact()
                && m >= 0
            {
                iv = iv.intersect(Interval::range(0, m)).unwrap_or(iv);
            }
            if let Some(m) = b.iv.as_exact()
                && m >= 0
            {
                iv = iv.intersect(Interval::range(0, m)).unwrap_or(iv);
            }
            if a.iv.lo.is_some_and(|l| l >= 0) && b.iv.lo.is_some_and(|l| l >= 0) {
                let hi = match (a.iv.hi, b.iv.hi) {
                    (Some(x), Some(y)) => Some(x.min(y)),
                    (Some(x), None) | (None, Some(x)) => Some(x),
                    (None, None) => None,
                };
                iv = iv.intersect(Interval { lo: Some(0), hi }).unwrap_or(iv);
            }
            ComputedInt::from_iv(iv)
        }
        BinaryOp::BitOr => {
            if let (Some(x), Some(y)) = (a.iv.as_exact(), b.iv.as_exact()) {
                ComputedInt::from_iv(Interval::exact(x | y))
            } else if a.iv.lo.is_some_and(|l| l >= 0) && b.iv.lo.is_some_and(|l| l >= 0) {
                ComputedInt::from_iv(Interval::at_least(0))
            } else {
                ComputedInt::top()
            }
        }
        BinaryOp::BitXor => {
            if let (Some(x), Some(y)) = (a.iv.as_exact(), b.iv.as_exact()) {
                ComputedInt::from_iv(Interval::exact(x ^ y))
            } else if a.iv.lo.is_some_and(|l| l >= 0) && b.iv.lo.is_some_and(|l| l >= 0) {
                ComputedInt::from_iv(Interval::at_least(0))
            } else {
                ComputedInt::top()
            }
        }
        BinaryOp::Shr => {
            if a.iv.lo.is_some_and(|l| l >= 0) && b.iv.lo.is_some_and(|l| l >= 0) {
                let lo = match (a.iv.lo, b.iv.hi) {
                    (Some(al), Some(bh)) if bh < 127 => Some(al >> (bh as u32)),
                    _ => Some(0),
                };
                let hi = match (a.iv.hi, b.iv.lo) {
                    (Some(ah), Some(bl)) if bl < 127 => Some(ah >> (bl as u32)),
                    (Some(ah), None) => Some(ah),
                    _ => None,
                };
                ComputedInt::from_iv(Interval { lo, hi })
            } else {
                ComputedInt::top()
            }
        }
        BinaryOp::Shl => {
            // Gap 4 (M5d): linear certify only models `a << k` for compile-time constant `k`.
            if !rhs_is_const {
                return ComputedInt::top();
            }
            if let (Some(al), Some(ah), Some(bl), Some(bh)) = (a.iv.lo, a.iv.hi, b.iv.lo, b.iv.hi)
                && bl >= 0
                && bh < i128::from(dest_k.bit_width())
            {
                let pow_lo = 1_i128 << (bl as u32);
                let pow_hi = 1_i128 << (bh as u32);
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
            }
            ComputedInt::top()
        }
        _ => ComputedInt::top(),
    }
}
