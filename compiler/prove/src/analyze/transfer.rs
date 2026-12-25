//! Statement transfer functions and alias-aware write invalidation.

use std::collections::BTreeMap;

use denim_certify::linear::{
    ElemIndex,
    meaning::{keeps_elements, written_local},
};
use denim_mir::{
    CheckFact, MirLocalId, MirStmt, MirType, Operand, ParamMode, Place, PlaceBase, Projection,
    Rvalue,
};

use crate::check::assume_check_fact;
use crate::domain::{
    AbsState, FnEnv, PlaceBaseKey, PlaceKey, Sym, type_may_contain_len, type_may_contain_tag,
    types_may_overlap,
};
use crate::summary::{FnSummary, apply_call_summary};

use super::branch::split_branch;
use super::env::mir_type_contains_mut_fn;
use super::int_assign::transfer_assign;

fn invalidate_opaque_call(
    state: &mut AbsState,
    dest: Option<&Place>,
    callee: Option<&Operand>,
    args: &[Operand],
    arg_modes: &[ParamMode],
    env: &FnEnv<'_>,
) {
    let mut any_mut_ptr = false;
    for (idx, arg) in args.iter().enumerate() {
        let is_mut_param = arg_modes.get(idx).copied() == Some(ParamMode::Mut);
        match arg {
            Operand::AddrOf(p) => {
                invalidate_write(state, p, env);
                let base_ty = match &p.ty {
                    MirType::Ptr(inner) => inner.as_ref(),
                    other => other,
                };
                if env.module.contains_mut_ptr(base_ty) {
                    any_mut_ptr = true;
                }
            }
            Operand::Copy(p) | Operand::Move(p) => {
                let base_ty = match &p.ty {
                    MirType::Ptr(inner) => inner.as_ref(),
                    other => other,
                };
                let has_mp = env.module.contains_mut_ptr(base_ty);
                if has_mp {
                    any_mut_ptr = true;
                }
                if is_mut_param || matches!(p.ty, MirType::Ptr(_)) || has_mp {
                    if let (MirType::Ptr(inner), PlaceBase::Local(id)) = (&p.ty, p.base) {
                        let deref = Place::deref(id, (**inner).clone());
                        invalidate_write(state, &deref, env);
                    } else if let (MirType::ViewPtr { inner, .. }, PlaceBase::Local(id)) =
                        (&p.ty, p.base)
                    {
                        let deref = Place::deref(id, (**inner).clone());
                        invalidate_write(state, &deref, env);
                    } else {
                        invalidate_write(state, p, env);
                    }
                }
            }
            _ => {}
        }
        invalidate_mut_fn_operand(state, arg, env);
    }
    if any_mut_ptr {
        invalidate_all_derefs_and_addr_taken(state, env);
    }
    if let Some(c) = callee {
        invalidate_mut_fn_operand(state, c, env);
    }
    if let Some(d) = dest {
        invalidate_write(state, d, env);
    }
}

fn set_cur_line(state: &mut AbsState, line: u32) {
    if let AbsState::Live { core, .. } = state {
        core.prov.cur_line = line;
    }
}

pub fn transfer_stmt(
    state: &mut AbsState,
    stmt: &MirStmt,
    env: &FnEnv<'_>,
    summaries: &BTreeMap<usize, FnSummary>,
) {
    transfer_stmt_effects(state, stmt, env, summaries);
    forget_exposed(state, stmt, env);
    forget_elem_lens(state, stmt, env);
}

/// Forgets each `ks[oi].segs.len` that `stmt` may have changed, by the certifier's own rule.
fn forget_elem_lens(state: &mut AbsState, stmt: &MirStmt, env: &FnEnv<'_>) {
    let all = !keeps_elements(stmt) || env.module.exposure.forget_after(env.func, stmt).is_some();
    let written = written_local(stmt);
    if !all && written.is_none() {
        return;
    }
    state.forget_matching(|s| {
        let Sym::ElemLen { steps, .. } = s else {
            return false;
        };
        all || steps
            .iter()
            .any(|step| matches!(step.index, ElemIndex::Local(id) if Some(id) == written))
    });
}

/// What a raw pointer kept by C or Denim code may have written during `stmt`.
fn forget_exposed(state: &mut AbsState, stmt: &MirStmt, env: &FnEnv<'_>) {
    let Some(exposed) = env.module.exposure.forget_after(env.func, stmt) else {
        return;
    };
    for &id in exposed {
        if let Some(pk) = PlaceKey::from_place(&Place::local(MirLocalId(id), MirType::Void)) {
            invalidate_place_key(state, &pk, env);
        }
    }
    state.forget_matching(|s| {
        s.place_key()
            .is_some_and(|pk| matches!(pk.base, PlaceBaseKey::Deref(_)))
    });
}

fn transfer_stmt_effects(
    state: &mut AbsState,
    stmt: &MirStmt,
    env: &FnEnv<'_>,
    summaries: &BTreeMap<usize, FnSummary>,
) {
    if state.is_bottom() {
        return;
    }
    match stmt {
        MirStmt::Assign {
            place,
            rvalue,
            line,
            ..
        } => {
            set_cur_line(state, *line);
            if rvalue.stops_the_program() {
                *state = AbsState::Bottom;
                return;
            }
            invalidate_rvalue_side_effects(state, rvalue, env);
            transfer_assign(state, place, rvalue, env);
        }
        MirStmt::Check { fact, line, .. } => {
            set_cur_line(state, *line);
            // Plain `assert(cond)` is always checked, so refine `state` assuming `cond` holds.
            // `test assert(cond)` is NEVER assumed as a fact (soundness rule).
            if let CheckFact::Assert { cond, is_test, .. } = fact.as_ref() {
                if !*is_test {
                    let prev = std::mem::replace(state, AbsState::Bottom);
                    *state = split_branch(prev, cond, *line, env).0;
                }
                return;
            }
            assume_check_fact(state, fact, env);
        }
        MirStmt::Call {
            dest,
            callee,
            args,
            line,
            ..
        } => {
            set_cur_line(state, *line);
            apply_call_summary(state, dest.as_ref(), *callee, args, env, summaries);
            // Plain `fn(...)` arguments cannot change caller locals, so keep all
            // caller facts; for `mut fn(...)` arguments, forget only their captured places.
            let mut any_mut_ptr = false;
            for arg in args {
                invalidate_mut_fn_operand(state, arg, env);
                if let Operand::AddrOf(p) | Operand::Copy(p) | Operand::Move(p) = arg {
                    let base_ty = match &p.ty {
                        MirType::Ptr(inner) => inner.as_ref(),
                        other => other,
                    };
                    if env.module.contains_mut_ptr(base_ty) {
                        any_mut_ptr = true;
                        if let (MirType::ViewPtr { inner, .. }, PlaceBase::Local(id)) =
                            (&p.ty, p.base)
                        {
                            let deref = Place::deref(id, (**inner).clone());
                            invalidate_write(state, &deref, env);
                        } else {
                            invalidate_write(state, p, env);
                        }
                    }
                }
            }
            if any_mut_ptr {
                invalidate_all_derefs_and_addr_taken(state, env);
            }
        }
        MirStmt::CallIndirect {
            dest,
            callee,
            args,
            arg_modes,
            line,
            ..
        } => {
            set_cur_line(state, *line);
            invalidate_opaque_call(state, dest.as_ref(), Some(callee), args, arg_modes, env);
        }
        MirStmt::ConceptCall {
            dest,
            args,
            arg_modes,
            line,
            ..
        } => {
            set_cur_line(state, *line);
            invalidate_opaque_call(state, dest.as_ref(), None, args, arg_modes, env);
        }
        MirStmt::ListPush { place, line, .. } | MirStmt::ListInsert { place, line, .. } => {
            set_cur_line(state, *line);
            if let Some(pk) = PlaceKey::from_place(place) {
                invalidate_aliases_only(state, &pk, env);
                let len_sym = Sym::Len(pk);
                if let AbsState::Live {
                    core,
                    bools,
                    variants,
                } = state
                {
                    for bf in bools.values_mut() {
                        bf.forget_matching(&|s| s == &len_sym);
                    }
                    for vf in variants.values_mut() {
                        vf.forget_matching(&|s| s == &len_sym);
                    }
                    variants.retain(|_, vf| !vf.is_empty());
                    core.shift_sym_in_place(&len_sym, 1, env);
                }
            } else {
                invalidate_write(state, place, env);
            }
        }
        MirStmt::ListClear { place, line, .. } | MirStmt::ListTruncate { place, line, .. } => {
            set_cur_line(state, *line);
            invalidate_write(state, place, env);
        }
        MirStmt::Swap { a, b, line, .. } => {
            set_cur_line(state, *line);
            invalidate_write(state, a, env);
            invalidate_write(state, b, env);
        }
        MirStmt::Print { .. }
        | MirStmt::ContextPush { .. }
        | MirStmt::ContextPop { .. }
        | MirStmt::ListReserve { .. }
        | MirStmt::AtomicStore { .. }
        | MirStmt::LockSet { .. }
        | MirStmt::LoanStart { .. }
        | MirStmt::LoanEnd(_)
        | MirStmt::RefMakeMutEnd { .. }
        | MirStmt::LiveEnd { .. }
        | MirStmt::Drop { .. } => {}
        MirStmt::RawWrite { .. } => {
            invalidate_all_derefs_and_addr_taken(state, env);
        }
    }
}

fn invalidate_rvalue_side_effects(state: &mut AbsState, rvalue: &Rvalue, env: &FnEnv<'_>) {
    match rvalue {
        Rvalue::ListPop { place: lp, .. }
        | Rvalue::Replace { place: lp, .. }
        | Rvalue::ListTryPush { place: lp, .. }
        | Rvalue::ListTryInsert { place: lp, .. } => {
            invalidate_write(state, lp, env);
        }
        Rvalue::Format {
            kind:
                denim_mir::FormatKind::Writer {
                    receiver: Operand::AddrOf(p),
                    ..
                },
            ..
        } => {
            invalidate_write(state, p, env);
        }
        Rvalue::Use(Operand::AddrOf(p)) | Rvalue::AddrOfPayload { place: p, .. } => {
            invalidate_write(state, p, env);
        }
        Rvalue::StdIntrinsic { args, .. } => {
            for arg in args {
                if let Operand::AddrOf(p) = arg {
                    invalidate_write(state, p, env);
                }
            }
        }
        // Gap 5 (M5d): linear certify forgets every place passed by address in `MakeClosure`.
        Rvalue::MakeClosure { captures, .. } => {
            for cap in captures {
                if let Operand::AddrOf(p) = &cap.operand {
                    invalidate_write(state, p, env);
                }
            }
        }
        _ => {}
    }
}

fn invalidate_mut_fn_operand(state: &mut AbsState, op: &Operand, env: &FnEnv<'_>) {
    let p = match op {
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => p,
        _ => return,
    };
    if p.projections.is_empty()
        && let PlaceBase::Local(_) = p.base
        && matches!(p.ty, MirType::Fn { is_mut: true, .. })
    {
        // Gap 5 (M5d): linear certify uses coarse invalidation on `mut fn` calls until it tracks captures.
        invalidate_all_derefs_and_addr_taken(state, env);
    } else if mir_type_contains_mut_fn(env.module, &p.ty) {
        invalidate_all_derefs_and_addr_taken(state, env);
    }
}

pub fn invalidate_all_derefs_and_addr_taken(state: &mut AbsState, env: &FnEnv<'_>) {
    state.forget_matching(|s| {
        let Some(pk) = s.place_key() else {
            return false;
        };
        match pk.base {
            PlaceBaseKey::Deref(_) => true,
            PlaceBaseKey::Local(id) => env.addr_taken_locals.contains(&MirLocalId(id)),
        }
    });
}

fn deref_root_type<'a>(id: usize, env: &FnEnv<'a>) -> Option<&'a MirType> {
    let loc = env.func.locals.get(id)?;
    match &loc.ty {
        MirType::Ptr(inner) | MirType::ViewPtr { inner, .. } => Some(inner.as_ref()),
        other => Some(other),
    }
}

fn sym_may_alias_typed_write(
    sym: &Sym,
    spk: &PlaceKey,
    written_root_ty: Option<&MirType>,
    written_ty: Option<&MirType>,
    may_len: bool,
    may_tag: bool,
    env: &FnEnv<'_>,
) -> bool {
    match sym {
        Sym::Len(_) => may_len,
        Sym::Tag(_) | Sym::Payload { .. } => may_tag,
        Sym::ElemLen { .. } => true,
        Sym::Place(_) => {
            if let (Some(wt_root), PlaceBaseKey::Deref(other_id)) = (written_root_ty, spk.base)
                && let Some(other_root) = deref_root_type(other_id, env)
                && !types_may_overlap(wt_root, other_root, env.module)
            {
                return false;
            }
            match (written_ty, env.place_type(spk)) {
                (Some(wt), Some(st)) => types_may_overlap(wt, st, env.module),
                _ => true,
            }
        }
        Sym::EntryParam { .. } | Sym::CallPre { .. } | Sym::MaxInt | Sym::MinInt => false,
    }
}

/// Invalidates all facts potentially modified by writing to `place`.
pub fn invalidate_write(state: &mut AbsState, place: &Place, env: &FnEnv<'_>) {
    let may_len = type_may_contain_len(&place.ty, env.module);
    let may_tag = type_may_contain_tag(&place.ty, env.module);

    if let Some(pk) = PlaceKey::from_place(place) {
        invalidate_place_write(state, &pk, Some(&place.ty), may_len, may_tag, env);
    } else if env.ptr_local_count > 0 {
        invalidate_indexed_write(state, place, may_len, may_tag, env);
    }
}

/// Invalidates all facts potentially modified by writing to the place key `pk`.
pub fn invalidate_place_key(state: &mut AbsState, pk: &PlaceKey, env: &FnEnv<'_>) {
    let written_ty = env.place_type(pk);
    let may_len = written_ty.is_none_or(|t| type_may_contain_len(t, env.module));
    let may_tag = written_ty.is_none_or(|t| type_may_contain_tag(t, env.module));
    invalidate_place_write(state, pk, written_ty, may_len, may_tag, env);
}

fn invalidate_place_write(
    state: &mut AbsState,
    pk: &PlaceKey,
    written_ty: Option<&MirType>,
    may_len: bool,
    may_tag: bool,
    env: &FnEnv<'_>,
) {
    if pk.fields.is_empty()
        && let PlaceBaseKey::Local(id) = pk.base
        && let AbsState::Live { bools, .. } = state
    {
        bools.remove(&MirLocalId(id));
    }
    match pk.base {
        PlaceBaseKey::Local(id) => {
            let is_addr_taken = env.addr_taken_locals.contains(&MirLocalId(id));
            let local_root_ty = env.func.locals.get(id).map(|l| &l.ty);
            state.forget_matching(|s| {
                let Some(spk) = s.place_key() else {
                    return false;
                };
                if spk.overlaps_write(pk) {
                    return true;
                }
                let PlaceBaseKey::Deref(other_id) = spk.base else {
                    return false;
                };
                if other_id == id && pk.fields.is_empty() {
                    return true;
                }
                if env.param_ptrs.contains(&MirLocalId(other_id)) {
                    return false;
                }
                is_addr_taken
                    && sym_may_alias_typed_write(
                        s,
                        spk,
                        local_root_ty,
                        written_ty,
                        may_len,
                        may_tag,
                        env,
                    )
            });
        }
        PlaceBaseKey::Deref(id) => {
            let may_alias = env.ptr_local_count > 1 || !env.addr_taken_locals.is_empty();
            let is_param_ptr = env.param_ptrs.contains(&MirLocalId(id));
            let written_root_ty = deref_root_type(id, env);
            state.forget_matching(|s| {
                let Some(spk) = s.place_key() else {
                    return false;
                };
                if spk.overlaps_write(pk) {
                    return true;
                }
                if !may_alias {
                    return false;
                }
                let may_be_aliased_base = match spk.base {
                    PlaceBaseKey::Deref(other) => other != id,
                    PlaceBaseKey::Local(lid) => {
                        !is_param_ptr && env.addr_taken_locals.contains(&MirLocalId(lid))
                    }
                };
                may_be_aliased_base
                    && sym_may_alias_typed_write(
                        s,
                        spk,
                        written_root_ty,
                        written_ty,
                        may_len,
                        may_tag,
                        env,
                    )
            });
        }
    }
}

/// `self.stack.items` for the element place `self.stack.items[i].x`, or `None` when the path goes
/// through a pointer or a `ref`, which may lead anywhere.
fn field_holding_elements(place: &Place) -> Option<PlaceKey> {
    let direct = place
        .projections
        .iter()
        .all(|p| matches!(p, Projection::Field { .. } | Projection::Index { .. }));
    if !direct {
        return None;
    }
    let mut field = place.clone();
    let first_index = place
        .projections
        .iter()
        .position(|p| matches!(p, Projection::Index { .. }))?;
    field.projections.truncate(first_index);
    PlaceKey::from_place(&field)
}

/// Invalidates facts when writing through an indexed element (`arr[i] = x`, `self.data[i] = x`):
/// - Cannot modify `Sym::Len(_)` unless the written element itself may contain a `View`/`String`.
/// - Cannot modify `Sym::Tag(_)` unless the written element itself may contain an enum/Option/Result.
/// - Cannot alias a `Deref(other)` whose root pointee type cannot overlap the indexed element type.
/// - Writing `self.field_k[i]` leaves the other fields of `self` alone: elements lie inside the
///   field or in memory only it owns or views.
fn invalidate_indexed_write(
    state: &mut AbsState,
    place: &Place,
    may_len: bool,
    may_tag: bool,
    env: &FnEnv<'_>,
) {
    let indexed_elem_ty = place.projections.iter().find_map(|proj| match proj {
        Projection::Index { elem_ty, .. } => Some(elem_ty),
        Projection::Field { .. } | Projection::RefDeref { .. } | Projection::PtrDeref { .. } => {
            None
        }
    });
    let written_field = field_holding_elements(place);
    state.forget_matching(|s| {
        let Some(spk) = s.place_key() else {
            return false;
        };
        if !matches!(spk.base, PlaceBaseKey::Deref(_)) {
            return false;
        }
        if matches!(s, Sym::Len(_)) && !may_len {
            return false;
        }
        if matches!(s, Sym::Tag(_) | Sym::Payload { .. }) && !may_tag {
            return false;
        }
        if let Some(field) = &written_field
            && spk.base == field.base
            && !spk.overlaps_write(field)
        {
            return false;
        }
        if let Some(elem_ty) = indexed_elem_ty
            && let PlaceBaseKey::Deref(other_id) = spk.base
            && let Some(other_root) = deref_root_type(other_id, env)
            && !types_may_overlap(elem_ty, other_root, env.module)
        {
            return false;
        }
        true
    });
}

/// Invalidates any symbols *other* than `pk` that could alias a write to `pk`,
/// plus clears `pk` from `bools` and `variants` (used before an in-place shift `x = x + c`).
pub(super) fn invalidate_aliases_only(state: &mut AbsState, pk: &PlaceKey, env: &FnEnv<'_>) {
    let AbsState::Live {
        core,
        bools,
        variants,
    } = state
    else {
        return;
    };
    let target_sym = Sym::Place(pk.clone());
    for bf in bools.values_mut() {
        bf.forget_matching(&|s| s == &target_sym);
    }
    for vf in variants.values_mut() {
        vf.forget_matching(&|s| s == &target_sym);
    }
    variants.retain(|_, vf| !vf.is_empty());

    let written_ty = env.place_type(pk);
    let may_len = written_ty.is_none_or(|t| type_may_contain_len(t, env.module));
    let may_tag = written_ty.is_none_or(|t| type_may_contain_tag(t, env.module));

    let may_alias_other = |s: &Sym| {
        let Some(spk) = s.place_key() else {
            return false;
        };
        let (is_other_base, root_ty) = match pk.base {
            PlaceBaseKey::Local(id) => (
                env.addr_taken_locals.contains(&MirLocalId(id))
                    && matches!(spk.base, PlaceBaseKey::Deref(_)),
                env.func.locals.get(id).map(|l| &l.ty),
            ),
            PlaceBaseKey::Deref(id) => {
                let any_alias = env.ptr_local_count > 1 || !env.addr_taken_locals.is_empty();
                let other_base = match spk.base {
                    PlaceBaseKey::Deref(other) => other != id,
                    PlaceBaseKey::Local(lid) => env.addr_taken_locals.contains(&MirLocalId(lid)),
                };
                (any_alias && other_base, deref_root_type(id, env))
            }
        };
        if !is_other_base {
            return false;
        }
        sym_may_alias_typed_write(s, spk, root_ty, written_ty, may_len, may_tag, env)
    };

    core.forget_matching(may_alias_other);
    for bf in bools.values_mut() {
        bf.forget_matching(&may_alias_other);
    }
    for vf in variants.values_mut() {
        vf.forget_matching(&may_alias_other);
    }
    variants.retain(|_, vf| !vf.is_empty());
}
