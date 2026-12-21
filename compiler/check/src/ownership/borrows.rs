//! Works out which places each local borrows, and adds the loans that views and calls imply.

use std::collections::{HashMap, HashSet};

use denim_mir::{
    BlockId, CheckFact, CheckKind, IndexContainer, LoanKind, MirFn, MirLocalId, MirModule, MirStmt,
    MirType, Operand, ParamMode, Place, PlaceBase, Projection, Rvalue, Span,
};

use crate::views::{
    FlowInfo, FnEscapeSummary, Origin, OriginSource, collect_mut_loan_roots, owns_nothing,
    place_may_own, place_traverses_view, root_local_of_place, type_always_owns_storage,
};
use crate::{CheckError, push_unique};

use super::diag::{move_path_display, place_display};
use super::ranges::{
    RangeOverlap, SliceOrigin, SliceRange, compare_ranges, disjoint_ranges_check,
    holder_slice_range_for_target, push_unique_borrow_check, same_container_place,
    split_trailing_index,
};
use super::verify::{VerifyCtx, check_operand_use, check_place_access};
use super::{ActiveLoan, FlowState, MovePath, Pos};

pub(super) type SyntheticLoanMap =
    HashMap<(BlockId, usize), Vec<(u32, MirLocalId, Place, Option<Place>, bool)>>;

fn is_element_place(place: &Place) -> bool {
    place
        .projections
        .iter()
        .any(|p| matches!(p, Projection::Index { .. }))
}

fn widen_element_place(place: &Place) -> Place {
    let Some(idx) = place
        .projections
        .iter()
        .position(|p| matches!(p, Projection::Index { .. }))
    else {
        return place.clone();
    };
    Place {
        base: place.base,
        projections: place.projections[..idx].to_vec(),
        ty: place.ty.clone(),
    }
}

#[derive(Debug, Clone)]
pub(super) struct Access {
    pub arg_idx: usize,
    pub place: Place,
    pub is_write: bool,
    pub slice_range: Option<SliceRange>,
    pub span: Span,
    pub line: u32,
}

pub(super) enum Overlap {
    Disjoint,
    Same,
    IndexedPair { lhs: Operand, rhs: Operand },
}

pub(super) fn collect_closure_mut_captures(func: &MirFn) -> HashMap<MirLocalId, Vec<Place>> {
    let mut map: HashMap<MirLocalId, Vec<Place>> = HashMap::new();
    for bb in &func.blocks {
        for stmt in &bb.stmts {
            if let MirStmt::Assign { place, rvalue, .. } = stmt
                && place.projections.is_empty()
                && let PlaceBase::Local(id) = place.base
                && let Rvalue::MakeClosure {
                    is_own: false,
                    mutates_capture: true,
                    captures,
                    ..
                } = rvalue.as_ref()
            {
                let places: Vec<Place> = captures
                    .iter()
                    .filter(|c| c.mutated)
                    .map(|c| c.outer_place.clone())
                    .collect();
                if !places.is_empty() {
                    map.insert(id, places);
                }
            }
        }
    }
    map
}

pub(super) fn collect_mut_borrowed_places(func: &MirFn) -> HashMap<MirLocalId, Vec<Place>> {
    let mut map: HashMap<MirLocalId, Vec<Place>> = HashMap::new();
    for bb in &func.blocks {
        for stmt in &bb.stmts {
            if let MirStmt::LoanStart {
                holder,
                target,
                mutable: true,
                kind: LoanKind::View | LoanKind::With | LoanKind::For | LoanKind::Switch,
                ..
            } = stmt
            {
                push_unique_place(map.entry(*holder).or_default(), target.clone());
            }
        }
    }
    map
}

pub(super) fn collect_place_borrows(
    mir: &MirModule,
    func: &MirFn,
    summaries: &[FnEscapeSummary],
    flow_info: Option<&FlowInfo>,
) -> (
    HashMap<MirLocalId, Vec<Place>>,
    HashMap<MirLocalId, Vec<Place>>,
) {
    let loan_roots = collect_mut_loan_roots(func);
    let mut borrows: HashMap<MirLocalId, Vec<Place>> = HashMap::new();
    let mut mut_borrows: HashMap<MirLocalId, Vec<Place>> = HashMap::new();
    for bb in &func.blocks {
        for stmt in &bb.stmts {
            if let MirStmt::LoanStart {
                holder,
                target,
                mutable,
                kind: LoanKind::View | LoanKind::With,
                ..
            } = stmt
            {
                push_unique_place(borrows.entry(*holder).or_default(), target.clone());
                if *mutable {
                    push_unique_place(mut_borrows.entry(*holder).or_default(), target.clone());
                }
            }
        }
    }

    loop {
        let mut changed = false;
        for bb in &func.blocks {
            for stmt in &bb.stmts {
                if step_place_borrows_stmt(
                    mir,
                    func,
                    stmt,
                    summaries,
                    flow_info,
                    &loan_roots,
                    &mut borrows,
                    &mut mut_borrows,
                ) {
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    (borrows, mut_borrows)
}

fn join_borrows_into(
    dest_id: MirLocalId,
    found: Vec<Place>,
    borrows: &mut HashMap<MirLocalId, Vec<Place>>,
) -> bool {
    if found.is_empty() {
        return false;
    }
    let mut changed = false;
    let entry = borrows.entry(dest_id).or_default();
    for p in found {
        if !same_base(p.base, PlaceBase::Local(dest_id)) && push_unique_place(entry, p) {
            changed = true;
        }
    }
    changed
}

#[allow(clippy::too_many_arguments)]
fn step_place_borrows_stmt(
    mir: &MirModule,
    func: &MirFn,
    stmt: &MirStmt,
    summaries: &[FnEscapeSummary],
    flow_info: Option<&FlowInfo>,
    loan_roots: &HashMap<MirLocalId, MirLocalId>,
    borrows: &mut HashMap<MirLocalId, Vec<Place>>,
    mut_borrows: &mut HashMap<MirLocalId, Vec<Place>>,
) -> bool {
    let mut changed = false;
    match stmt {
        MirStmt::Assign { place, rvalue, .. } => {
            let is_ptr_init = place.projections.is_empty()
                && matches!(place.base, PlaceBase::Local(_))
                && matches!(place.ty, MirType::Ptr(_));
            let target_id = if is_ptr_init {
                match place.base {
                    PlaceBase::Local(id) => Some(id),
                    _ => None,
                }
            } else {
                root_local_of_place(place, loan_roots)
            };
            if let Some(dest_id) = target_id {
                let found =
                    rvalue_borrowed_places(mir, func, rvalue, &place.ty, flow_info, borrows);
                changed |= join_borrows_into(dest_id, found, borrows);
                let mut_found =
                    rvalue_mut_borrowed_places(mir, rvalue, &place.ty, borrows, mut_borrows);
                changed |= join_borrows_into(dest_id, mut_found, mut_borrows);
            }
            if let Rvalue::ListTryPush {
                place: lp, value, ..
            }
            | Rvalue::ListTryInsert {
                place: lp, value, ..
            } = rvalue.as_ref()
                && let Some(dest_id) = root_local_of_place(lp, loan_roots)
            {
                let mut found = Vec::new();
                collect_operand_existing_borrows(mir, value, borrows, &mut found);
                changed |= join_borrows_into(dest_id, found, borrows);
                let mut mfound = Vec::new();
                collect_operand_existing_borrows(mir, value, mut_borrows, &mut mfound);
                changed |= join_borrows_into(dest_id, mfound, mut_borrows);
            }
        }
        MirStmt::ListPush { place, value, .. } | MirStmt::ListInsert { place, value, .. } => {
            if let Some(dest_id) = root_local_of_place(place, loan_roots) {
                let mut found = Vec::new();
                collect_operand_existing_borrows(mir, value, borrows, &mut found);
                changed |= join_borrows_into(dest_id, found, borrows);
            }
        }
        MirStmt::Call {
            dest, callee, args, ..
        } => {
            changed |= step_direct_call_borrows(
                mir,
                func,
                dest.as_ref(),
                callee.0,
                args,
                summaries,
                flow_info,
                loan_roots,
                borrows,
                mut_borrows,
            );
        }
        MirStmt::CallIndirect {
            dest,
            args,
            arg_modes,
            ..
        }
        | MirStmt::ConceptCall {
            dest,
            args,
            arg_modes,
            ..
        } => {
            if let Some(d) = dest
                && let Some(dest_id) = root_local_of_place(d, loan_roots)
                && !owns_nothing(mir, &d.ty)
            {
                let found = indirect_call_dest_borrows(
                    mir, func, &d.ty, args, arg_modes, flow_info, borrows,
                );
                changed |= join_borrows_into(dest_id, found, borrows);
            }
        }
        _ => {}
    }
    changed
}

#[allow(clippy::too_many_arguments)]
fn step_direct_call_borrows(
    mir: &MirModule,
    func: &MirFn,
    dest: Option<&Place>,
    callee_idx: usize,
    args: &[Operand],
    summaries: &[FnEscapeSummary],
    flow_info: Option<&FlowInfo>,
    loan_roots: &HashMap<MirLocalId, MirLocalId>,
    borrows: &mut HashMap<MirLocalId, Vec<Place>>,
    mut_borrows: &mut HashMap<MirLocalId, Vec<Place>>,
) -> bool {
    let (Some(cf), Some(csum)) = (mir.functions.get(callee_idx), summaries.get(callee_idx)) else {
        return false;
    };
    let mut changed = false;
    if let Some(d) = dest
        && let Some(dest_id) = root_local_of_place(d, loan_roots)
        && !owns_nothing(mir, &d.ty)
    {
        let found = summary_origin_borrowed_places(
            mir,
            func,
            &csum.ret_origin,
            args,
            &cf.param_modes,
            flow_info,
            borrows,
        );
        if mir.contains_mut_ptr(&d.ty) {
            changed |= join_borrows_into(dest_id, found.clone(), mut_borrows);
        }
        changed |= join_borrows_into(dest_id, found, borrows);
    }
    for (k, mo) in csum.mut_write_origins.iter().enumerate() {
        if mo.sources.is_empty() {
            continue;
        }
        if let Some(ap) = args.get(k).and_then(operand_place)
            && let Some(dest_id) = root_local_of_place(ap, loan_roots)
        {
            let found = summary_origin_borrowed_places(
                mir,
                func,
                mo,
                args,
                &cf.param_modes,
                flow_info,
                borrows,
            );
            changed |= join_borrows_into(dest_id, found, borrows);
        }
    }
    changed
}

fn indirect_call_dest_borrows(
    mir: &MirModule,
    func: &MirFn,
    dest_ty: &MirType,
    args: &[Operand],
    arg_modes: &[ParamMode],
    flow_info: Option<&FlowInfo>,
    borrows: &HashMap<MirLocalId, Vec<Place>>,
) -> Vec<Place> {
    let mut found = Vec::new();
    let may_borrow_dest = mir.ty_may_borrow(dest_ty);
    for (idx, arg) in args.iter().enumerate() {
        let mode = arg_modes.get(idx).copied().unwrap_or(ParamMode::Read);
        if mode != ParamMode::Own && may_borrow_dest {
            let is_slot = operand_place(arg).is_some_and(|p| {
                let base_ty = match &p.ty {
                    MirType::Ptr(inner) => inner.as_ref(),
                    other => other,
                };
                matches!(
                    base_ty,
                    MirType::Struct(_) | MirType::Array { .. } | MirType::TypeParam { .. }
                )
            });
            collect_arg_borrowed_places(
                mir, func, arg, mode, is_slot, flow_info, borrows, &mut found,
            );
        } else {
            collect_operand_existing_borrows(mir, arg, borrows, &mut found);
        }
    }
    found
}

fn summary_origin_borrowed_places(
    mir: &MirModule,
    func: &MirFn,
    orig: &Origin,
    args: &[Operand],
    param_modes: &[ParamMode],
    flow_info: Option<&FlowInfo>,
    borrows: &HashMap<MirLocalId, Vec<Place>>,
) -> Vec<Place> {
    let mut out = Vec::new();
    for &src in &orig.sources {
        let (j, is_slot) = match src {
            OriginSource::Param(j) => (j, false),
            OriginSource::ParamSlot(j) => (j, true),
            _ => continue,
        };
        let Some(arg) = args.get(j) else { continue };
        let mode = param_modes.get(j).copied().unwrap_or(ParamMode::Read);
        if mode != ParamMode::Own && (orig.is_view || is_slot) {
            collect_arg_borrowed_places(
                mir, func, arg, mode, is_slot, flow_info, borrows, &mut out,
            );
        } else {
            collect_operand_existing_borrows(mir, arg, borrows, &mut out);
        }
    }
    out
}

#[allow(clippy::too_many_arguments)]
pub(super) fn collect_synthetic_view_loans(
    mir: &MirModule,
    func: &MirFn,
    summaries: &[FnEscapeSummary],
    flow_info: Option<&FlowInfo>,
    borrows: &HashMap<MirLocalId, Vec<Place>>,
    mut_borrows: &HashMap<MirLocalId, Vec<Place>>,
) -> (SyntheticLoanMap, HashSet<MirLocalId>) {
    let loan_roots = collect_mut_loan_roots(func);
    let mut max_loan_id = 0u32;
    let mut existing_pairs: HashMap<MirLocalId, Vec<Place>> = HashMap::new();
    let mut assign_counts = vec![0usize; func.locals.len()];
    for bb in &func.blocks {
        for stmt in &bb.stmts {
            match stmt {
                MirStmt::LoanStart {
                    loan_id,
                    holder,
                    target,
                    ..
                } => {
                    max_loan_id = max_loan_id.max(*loan_id);
                    push_unique_place(existing_pairs.entry(*holder).or_default(), target.clone());
                }
                MirStmt::Assign { place, .. }
                    if place.projections.is_empty()
                        && let PlaceBase::Local(dst) = place.base =>
                {
                    if let Some(c) = assign_counts.get_mut(dst.0) {
                        *c += 1;
                    }
                }
                _ => {}
            }
        }
    }
    let mut next_id = max_loan_id.saturating_add(1);
    let mut map: SyntheticLoanMap = HashMap::new();
    let mut extra_tracked: HashSet<MirLocalId> = HashSet::new();

    for (bb_idx, bb) in func.blocks.iter().enumerate() {
        for (stmt_idx, stmt) in bb.stmts.iter().enumerate() {
            let pairs = stmt_synthetic_loan_pairs(
                mir,
                func,
                stmt,
                summaries,
                flow_info,
                &loan_roots,
                borrows,
            );
            let mut entries = Vec::new();
            for (holder, mut target) in pairs {
                let is_mut = mut_borrows
                    .get(&holder)
                    .is_some_and(|ms| ms.contains(&target))
                    || is_mut_view_holder(func, holder);
                let mut rule_target = None;
                if is_element_place(&target)
                    && (assign_counts.get(holder.0).copied().unwrap_or(0) > 1
                        || borrows.get(&holder).is_some_and(|ps| ps.len() > 1))
                {
                    rule_target = Some(target.clone());
                    target = widen_element_place(&target);
                }
                let already_loaned = existing_pairs
                    .get(&holder)
                    .is_some_and(|ps| ps.contains(&target));
                if func.locals[holder.0].is_temp
                    || same_base(target.base, PlaceBase::Local(holder))
                    || already_loaned
                {
                    continue;
                }
                if !entries.iter().any(
                    |&(_, h, ref t, ref rt, _): &(u32, MirLocalId, Place, Option<Place>, bool)| {
                        h == holder && t == &target && rt == &rule_target
                    },
                ) {
                    let id = next_id;
                    next_id = next_id.saturating_add(1);
                    extra_tracked.insert(holder);
                    entries.push((id, holder, target, rule_target, is_mut));
                }
            }
            if !entries.is_empty() {
                map.insert((BlockId(bb_idx), stmt_idx), entries);
            }
        }
    }
    (map, extra_tracked)
}

fn push_operand_borrows_for_place(
    mir: &MirModule,
    place: &Place,
    value: &Operand,
    loan_roots: &HashMap<MirLocalId, MirLocalId>,
    borrows: &HashMap<MirLocalId, Vec<Place>>,
    out: &mut Vec<(MirLocalId, Place)>,
) {
    if let Some(holder) = root_local_of_place(place, loan_roots) {
        let mut found = Vec::new();
        collect_operand_existing_borrows(mir, value, borrows, &mut found);
        for bp in found {
            out.push((holder, bp));
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn stmt_synthetic_loan_pairs(
    mir: &MirModule,
    func: &MirFn,
    stmt: &MirStmt,
    summaries: &[FnEscapeSummary],
    flow_info: Option<&FlowInfo>,
    loan_roots: &HashMap<MirLocalId, MirLocalId>,
    borrows: &HashMap<MirLocalId, Vec<Place>>,
) -> Vec<(MirLocalId, Place)> {
    let mut out = Vec::new();
    match stmt {
        MirStmt::Assign { place, rvalue, .. } => {
            let is_ptr_init = place.projections.is_empty()
                && matches!(place.base, PlaceBase::Local(_))
                && matches!(place.ty, MirType::Ptr(_));
            if !is_ptr_init
                && let Some(holder) = root_local_of_place(place, loan_roots)
                && !owns_nothing(mir, &place.ty)
            {
                for bp in rvalue_borrowed_places(mir, func, rvalue, &place.ty, flow_info, borrows) {
                    out.push((holder, bp));
                }
            }
            if let Rvalue::ListTryPush {
                place: lp, value, ..
            }
            | Rvalue::ListTryInsert {
                place: lp, value, ..
            } = rvalue.as_ref()
            {
                push_operand_borrows_for_place(mir, lp, value, loan_roots, borrows, &mut out);
            }
        }
        MirStmt::ListPush { place, value, .. } | MirStmt::ListInsert { place, value, .. } => {
            push_operand_borrows_for_place(mir, place, value, loan_roots, borrows, &mut out);
        }
        MirStmt::Call {
            dest, callee, args, ..
        } => {
            let (Some(cf), Some(csum)) = (mir.functions.get(callee.0), summaries.get(callee.0))
            else {
                return out;
            };
            if let Some(d) = dest
                && let Some(holder) = root_local_of_place(d, loan_roots)
                && !owns_nothing(mir, &d.ty)
            {
                for bp in summary_origin_borrowed_places(
                    mir,
                    func,
                    &csum.ret_origin,
                    args,
                    &cf.param_modes,
                    flow_info,
                    borrows,
                ) {
                    out.push((holder, bp));
                }
            }
            for (k, mo) in csum.mut_write_origins.iter().enumerate() {
                if mo.sources.is_empty() {
                    continue;
                }
                if let Some(ap) = args.get(k).and_then(operand_place)
                    && let Some(holder) = root_local_of_place(ap, loan_roots)
                {
                    for bp in summary_origin_borrowed_places(
                        mir,
                        func,
                        mo,
                        args,
                        &cf.param_modes,
                        flow_info,
                        borrows,
                    ) {
                        out.push((holder, bp));
                    }
                }
            }
        }
        MirStmt::CallIndirect {
            dest,
            args,
            arg_modes,
            ..
        }
        | MirStmt::ConceptCall {
            dest,
            args,
            arg_modes,
            ..
        } => {
            if let Some(d) = dest
                && let Some(holder) = root_local_of_place(d, loan_roots)
                && !owns_nothing(mir, &d.ty)
            {
                for bp in indirect_call_dest_borrows(
                    mir, func, &d.ty, args, arg_modes, flow_info, borrows,
                ) {
                    out.push((holder, bp));
                }
            }
        }
        _ => {}
    }
    out
}

fn is_mut_view_holder(func: &MirFn, holder: MirLocalId) -> bool {
    let Some(local) = func.locals.get(holder.0) else {
        return false;
    };
    if !local.is_mut {
        return false;
    }
    match &local.ty {
        MirType::View { .. } => true,
        MirType::Option(inner) => matches!(inner.as_ref(), MirType::View { .. }),
        _ => false,
    }
}

pub(super) fn insert_synthetic_loans(
    func: &MirFn,
    synthetic_loans: &SyntheticLoanMap,
    slice_origins: &HashMap<MirLocalId, Vec<SliceOrigin>>,
    pos: Pos,
    span: Span,
    line: u32,
    state: &mut FlowState,
) {
    let Some(entries) = synthetic_loans.get(&(pos.bb, pos.stmt_idx)) else {
        return;
    };
    let _ = func;
    for (loan_id, holder, target, rule_target, is_mut) in entries {
        let dup = state.loans.values().any(|l| {
            l.kind == LoanKind::View
                && l.holder == *holder
                && l.target == *target
                && l.rule_target == *rule_target
        });
        if !dup {
            state.loans.insert(
                *loan_id,
                ActiveLoan {
                    loan_id: *loan_id,
                    holder: *holder,
                    target: target.clone(),
                    rule_target: rule_target.clone(),
                    mutable: *is_mut,
                    kind: LoanKind::View,
                    slice_range: holder_slice_range_for_target(slice_origins, *holder, target),
                    start_pos: pos,
                    span,
                    line,
                },
            );
        }
    }
}

fn collect_operand_existing_borrows(
    mir: &MirModule,
    op: &Operand,
    borrows: &HashMap<MirLocalId, Vec<Place>>,
    out: &mut Vec<Place>,
) {
    if let Some(p) = operand_place(op) {
        collect_place_existing_borrows(mir, p, borrows, out);
    }
}

fn collect_place_existing_borrows(
    mir: &MirModule,
    p: &Place,
    borrows: &HashMap<MirLocalId, Vec<Place>>,
    out: &mut Vec<Place>,
) {
    if !p.projections.is_empty() && owns_nothing(mir, &p.ty) {
        return;
    }
    if let PlaceBase::Local(id) | PlaceBase::Deref(id) = p.base
        && let Some(sources) = borrows.get(&id)
    {
        for s in sources {
            push_unique_place(out, s.clone());
        }
    }
}

fn push_unique_place(vec: &mut Vec<Place>, place: Place) -> bool {
    if vec.contains(&place) {
        false
    } else {
        vec.push(place);
        true
    }
}

pub(super) fn expand_place_borrows(
    mir: &MirModule,
    place: &Place,
    borrows: &HashMap<MirLocalId, Vec<Place>>,
    out: &mut Vec<Place>,
) {
    if place.projections.is_empty()
        && let PlaceBase::Local(id) | PlaceBase::Deref(id) = place.base
        && let Some(sources) = borrows.get(&id)
    {
        for s in sources {
            push_unique_place(out, s.clone());
        }
        if type_always_owns_storage(mir, &place.ty) {
            push_unique_place(out, place.clone());
        }
        return;
    }
    push_unique_place(out, place.clone());
}

#[allow(clippy::too_many_arguments)]
fn collect_arg_borrowed_places(
    mir: &MirModule,
    func: &MirFn,
    arg: &Operand,
    mode: ParamMode,
    is_slot: bool,
    flow_info: Option<&FlowInfo>,
    borrows: &HashMap<MirLocalId, Vec<Place>>,
    out: &mut Vec<Place>,
) {
    if let Some(p) = operand_place(arg) {
        collect_place_existing_borrows(mir, p, borrows, out);
        let may_own = flow_info.map_or_else(
            || {
                let base_ty = match &p.ty {
                    MirType::Ptr(inner) => inner.as_ref(),
                    other => other,
                };
                matches!(
                    base_ty,
                    MirType::Array { .. } | MirType::List { .. } | MirType::String
                )
            },
            |info| place_may_own(mir, func, p, info),
        );
        if is_slot || may_own || mode == ParamMode::Mut {
            push_unique_place(out, p.clone());
        }
    }
}

fn collect_string_view_borrows(
    mir: &MirModule,
    func: &MirFn,
    place: &Place,
    flow_info: Option<&FlowInfo>,
    borrows: &HashMap<MirLocalId, Vec<Place>>,
    out: &mut Vec<Place>,
) {
    collect_place_existing_borrows(mir, place, borrows, out);
    let may_own = flow_info.is_none_or(|info| place_may_own(mir, func, place, info));
    if may_own {
        push_unique_place(out, place.clone());
    }
}

fn collect_read_string_borrows(
    mir: &MirModule,
    func: &MirFn,
    place: &Place,
    flow_info: Option<&FlowInfo>,
    borrows: &HashMap<MirLocalId, Vec<Place>>,
    out: &mut Vec<Place>,
) {
    collect_string_view_borrows(mir, func, place, flow_info, borrows, out);
    let mut_direct = !place_traverses_view(func, place)
        && match place.base {
            PlaceBase::Local(id) | PlaceBase::Deref(id) => {
                let loc = &func.locals[id.0];
                loc.is_mut || loc.mode == ParamMode::Mut
            }
            PlaceBase::Global(_) => true,
        };
    if mut_direct {
        push_unique_place(out, place.clone());
    }
}

fn collect_use_place_borrows(
    mir: &MirModule,
    p: &Place,
    dest_ty: &MirType,
    borrows: &HashMap<MirLocalId, Vec<Place>>,
    out: &mut Vec<Place>,
) {
    let is_view_copy = mir.is_view_type(dest_ty) || mir.is_view_type(&p.ty);
    if !p.projections.is_empty() {
        if is_view_copy || !owns_nothing(mir, dest_ty) {
            collect_place_existing_borrows(mir, p, borrows, out);
        }
        if matches!(dest_ty, MirType::Ptr(_)) || mir.contains_mut_ptr(dest_ty) {
            push_unique_place(out, p.clone());
        }
    } else if is_view_copy || matches!(dest_ty, MirType::Ptr(_)) {
        expand_place_borrows(mir, p, borrows, out);
    } else if !owns_nothing(mir, dest_ty) {
        collect_place_existing_borrows(mir, p, borrows, out);
    }
}

fn rvalue_borrowed_places(
    mir: &MirModule,
    func: &MirFn,
    rv: &Rvalue,
    dest_ty: &MirType,
    flow_info: Option<&FlowInfo>,
    borrows: &HashMap<MirLocalId, Vec<Place>>,
) -> Vec<Place> {
    let mut out = Vec::new();
    match rv {
        Rvalue::Slice {
            place,
            container: IndexContainer::String,
            ..
        } => {
            collect_string_view_borrows(mir, func, place, flow_info, borrows, &mut out);
        }
        Rvalue::ReadString(place) => {
            collect_read_string_borrows(mir, func, place, flow_info, borrows, &mut out);
        }
        Rvalue::ListToView { place, .. } if place.ty == MirType::String => {
            collect_string_view_borrows(mir, func, place, flow_info, borrows, &mut out);
        }
        Rvalue::Slice {
            place,
            container: IndexContainer::View,
            ..
        } => {
            expand_place_borrows(mir, place, borrows, &mut out);
            if !place.projections.is_empty() {
                collect_place_existing_borrows(mir, place, borrows, &mut out);
            }
        }
        Rvalue::ListToView { place, .. }
        | Rvalue::ArrayToView { place, .. }
        | Rvalue::Slice { place, .. } => {
            collect_place_existing_borrows(mir, place, borrows, &mut out);
            push_unique_place(&mut out, place.clone());
        }
        Rvalue::ViewAddrOf { place, .. } => {
            if let PlaceBase::Local(id) | PlaceBase::Deref(id) = place.base
                && let Some(sources) = borrows.get(&id)
            {
                for s in sources {
                    push_unique_place(&mut out, s.clone());
                }
            }
            push_unique_place(&mut out, place.clone());
        }
        Rvalue::OptionSome(op) | Rvalue::ResultOk(Some(op)) | Rvalue::ResultErr(op) => {
            collect_operand_existing_borrows(mir, op, borrows, &mut out);
        }
        Rvalue::StructLit { fields, .. } => {
            for (_, op) in fields {
                collect_operand_existing_borrows(mir, op, borrows, &mut out);
            }
            if out.len() > 1 {
                for p in &mut out {
                    if is_element_place(p) {
                        *p = widen_element_place(p);
                    }
                }
            }
        }
        Rvalue::ListLit { elems, .. }
        | Rvalue::TryListLit { elems, .. }
        | Rvalue::ArrayLit { elems, .. }
        | Rvalue::EnumLit { args: elems, .. } => {
            for op in elems {
                collect_operand_existing_borrows(mir, op, borrows, &mut out);
            }
        }
        Rvalue::ReadPayload { place, .. } if !owns_nothing(mir, dest_ty) => {
            collect_place_existing_borrows(mir, place, borrows, &mut out);
            if mir.contains_mut_ptr(dest_ty) {
                push_unique_place(&mut out, place.clone());
            }
        }
        Rvalue::AddrOfPayload { place, .. }
        | Rvalue::ListPop { place, .. }
        | Rvalue::Replace { place, .. }
            if !owns_nothing(mir, dest_ty) =>
        {
            collect_place_existing_borrows(mir, place, borrows, &mut out);
        }
        Rvalue::MakeClosure {
            is_own: false,
            captures,
            ..
        } => {
            for c in captures {
                expand_place_borrows(mir, &c.outer_place, borrows, &mut out);
            }
        }
        Rvalue::ListClone { place, .. } | Rvalue::ListTryClone { place, .. }
            if crate::views::type_holds_view_below_top(mir, &place.ty) =>
        {
            collect_place_existing_borrows(mir, place, borrows, &mut out);
        }
        Rvalue::ValueClone { place, ty }
        | Rvalue::ValueTryClone { place, ty, .. }
        | Rvalue::CloneIn { place, ty }
        | Rvalue::TryCloneIn { place, ty, .. }
            if crate::views::type_holds_view_below_top(mir, &place.ty)
                || crate::views::type_holds_view_below_top(mir, ty) =>
        {
            collect_place_existing_borrows(mir, place, borrows, &mut out);
        }
        Rvalue::StdIntrinsic {
            kind: denim_mir::StdIntrinsic::BytesToStr,
            args,
            ..
        } => {
            for op in args {
                collect_operand_existing_borrows(mir, op, borrows, &mut out);
            }
        }
        Rvalue::Use(Operand::AddrOf(p)) => {
            collect_place_existing_borrows(mir, p, borrows, &mut out);
            push_unique_place(&mut out, p.clone());
        }
        Rvalue::Use(Operand::Copy(p) | Operand::Move(p)) => {
            collect_use_place_borrows(mir, p, dest_ty, borrows, &mut out);
        }
        _ => {}
    }
    out
}

fn rvalue_mut_borrowed_places(
    mir: &MirModule,
    rv: &Rvalue,
    dest_ty: &MirType,
    borrows: &HashMap<MirLocalId, Vec<Place>>,
    mut_borrows: &HashMap<MirLocalId, Vec<Place>>,
) -> Vec<Place> {
    let mut out = Vec::new();
    match rv {
        Rvalue::ViewAddrOf {
            place,
            mutable: true,
        } => {
            if let PlaceBase::Local(id) | PlaceBase::Deref(id) = place.base
                && let Some(sources) = borrows.get(&id)
            {
                for s in sources {
                    push_unique_place(&mut out, s.clone());
                }
            }
            push_unique_place(&mut out, place.clone());
        }
        Rvalue::ReadPayload { place, .. } if mir.contains_mut_ptr(dest_ty) => {
            collect_place_existing_borrows(mir, place, mut_borrows, &mut out);
            collect_place_existing_borrows(mir, place, borrows, &mut out);
            push_unique_place(&mut out, place.clone());
        }
        Rvalue::OptionSome(op) | Rvalue::ResultOk(Some(op)) | Rvalue::ResultErr(op) => {
            collect_operand_existing_borrows(mir, op, mut_borrows, &mut out);
        }
        Rvalue::StructLit { fields, .. } => {
            for (_, op) in fields {
                collect_operand_existing_borrows(mir, op, mut_borrows, &mut out);
            }
        }
        Rvalue::ListLit { elems, .. }
        | Rvalue::TryListLit { elems, .. }
        | Rvalue::ArrayLit { elems, .. }
        | Rvalue::EnumLit { args: elems, .. } => {
            for op in elems {
                collect_operand_existing_borrows(mir, op, mut_borrows, &mut out);
            }
        }
        Rvalue::MakeClosure {
            is_own: false,
            captures,
            ..
        } => {
            for c in captures {
                if c.mutated {
                    collect_place_existing_borrows(mir, &c.outer_place, borrows, &mut out);
                    push_unique_place(&mut out, c.outer_place.clone());
                } else {
                    collect_place_existing_borrows(mir, &c.outer_place, mut_borrows, &mut out);
                }
            }
        }
        Rvalue::Use(op) if mir.contains_mut_ptr(dest_ty) => {
            collect_operand_existing_borrows(mir, op, mut_borrows, &mut out);
            if let Operand::Copy(p) | Operand::Move(p) = op
                && !p.projections.is_empty()
            {
                push_unique_place(&mut out, p.clone());
            }
        }
        _ => {}
    }
    out
}

pub(super) fn check_aggregate_aliasing(
    ctx: &mut VerifyCtx<'_>,
    rvalue: &Rvalue,
    span: Span,
    line: u32,
) {
    let ops: Vec<Operand> = match rvalue {
        Rvalue::StructLit { fields, .. } => fields.iter().map(|(_, op)| op.clone()).collect(),
        Rvalue::EnumLit { args, .. }
        | Rvalue::ArrayLit { elems: args, .. }
        | Rvalue::ListLit { elems: args, .. }
        | Rvalue::TryListLit { elems: args, .. } => args.clone(),
        _ => return,
    };
    if ops.len() < 2 {
        return;
    }
    let accesses = collect_call_accesses(ctx, &ops, &[], &[], span, line);
    for i in 0..accesses.len() {
        for j in (i + 1)..accesses.len() {
            if accesses[i].arg_idx != accesses[j].arg_idx
                && (accesses[i].is_write || accesses[j].is_write)
            {
                check_pair_conflict(ctx, &accesses[i], &accesses[j]);
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn check_call_aliasing_and_uses(
    ctx: &mut VerifyCtx<'_>,
    args: &[Operand],
    arg_spans: &[Span],
    param_modes: &[ParamMode],
    pos: Pos,
    span: Span,
    line: u32,
) {
    let accesses = collect_call_accesses(ctx, args, arg_spans, param_modes, span, line);
    for i in 0..accesses.len() {
        for j in (i + 1)..accesses.len() {
            if accesses[i].arg_idx != accesses[j].arg_idx
                && (accesses[i].is_write || accesses[j].is_write)
            {
                check_pair_conflict(ctx, &accesses[i], &accesses[j]);
            }
        }
    }
    check_call_move_conflicts(ctx, args, arg_spans, &accesses, span, line);
    for (idx, arg) in args.iter().enumerate() {
        let mode = param_modes.get(idx).copied().unwrap_or(ParamMode::Read);
        if mode == ParamMode::Mut || matches!(arg, Operand::AddrOf(_)) {
            if let Some(p) = operand_place(arg) {
                check_place_access(ctx, p, true, pos, span, line);
            }
        } else {
            check_operand_use(ctx, arg, pos, span, line);
        }
    }
}
/// Rejects moving a local in the same call where another argument borrows or accesses it (in either order), while leaving
// double-moves (f(own x, own x)) to report_moved_twice_in_call.
/// Rejects moving a local in the same call where another argument borrows or accesses it
/// (in either order), while leaving double moves (`f(own x, own x)`) to
/// `report_moved_twice_in_call`.
fn check_call_move_conflicts(
    ctx: &mut VerifyCtx<'_>,
    args: &[Operand],
    arg_spans: &[Span],
    accesses: &[Access],
    fallback_span: Span,
    line: u32,
) {
    for (move_idx, arg) in args.iter().enumerate() {
        let Operand::Move(p) = arg else {
            continue;
        };
        if ctx.mir.is_copy_type(&p.ty) {
            continue;
        }
        let Some(move_path) = MovePath::from_field_move_place(p) else {
            continue;
        };
        if ctx.func.locals[move_path.local.0].is_temp {
            continue;
        }
        let conflicts = accesses.iter().any(|acc| {
            if acc.arg_idx == move_idx {
                return false;
            }
            let Some(acc_path) = MovePath::from_place_prefix(&acc.place) else {
                return false;
            };
            if !move_path.overlaps(&acc_path) {
                return false;
            }
            let other_is_move = matches!(
                args.get(acc.arg_idx),
                Some(Operand::Move(mp))
                    if MovePath::from_field_move_place(mp)
                        .is_some_and(|omp| move_path.overlaps(&omp))
            );
            !other_is_move
        });
        if conflicts {
            let name = move_path_display(ctx.mir, ctx.func, &move_path);
            let move_span = arg_spans
                .get(move_idx)
                .copied()
                .filter(|s| s.end > s.start)
                .unwrap_or(fallback_span);
            let err = CheckError::new(
                format!("`{name}` is moved and also used in this call"),
                move_span,
            )
            .with_fix(format!("call `{name}.clone()` before moving `{name}`"));
            push_unique(
                ctx.errors,
                ctx.reported,
                line,
                format!("use_after_move_{name}"),
                err,
            );
        }
    }
}

fn collect_call_accesses(
    ctx: &VerifyCtx<'_>,
    args: &[Operand],
    arg_spans: &[Span],
    param_modes: &[ParamMode],
    fallback_span: Span,
    line: u32,
) -> Vec<Access> {
    let mut accesses: Vec<Access> = Vec::new();
    for (idx, arg) in args.iter().enumerate() {
        let mode = param_modes.get(idx).copied().unwrap_or(ParamMode::Read);
        let arg_span = arg_spans
            .get(idx)
            .copied()
            .filter(|s| s.end > s.start)
            .unwrap_or(fallback_span);
        let Some(p) = operand_place(arg) else {
            continue;
        };
        let base_arg_ty = match &p.ty {
            MirType::Ptr(inner) => inner.as_ref(),
            other => other,
        };
        let has_mut_ptr = ctx.mir.contains_mut_ptr(base_arg_ty);
        let is_write = mode == ParamMode::Mut || matches!(arg, Operand::AddrOf(_)) || has_mut_ptr;
        accesses.push(Access {
            arg_idx: idx,
            place: p.clone(),
            is_write,
            slice_range: None,
            span: arg_span,
            line,
        });
        if (p.projections.is_empty() || !owns_nothing(ctx.mir, &p.ty))
            && let PlaceBase::Local(id) | PlaceBase::Deref(id) = p.base
        {
            let mut active: Vec<&crate::ownership::ActiveLoan> = ctx
                .state
                .loans
                .values()
                .filter(|loan| loan.holder == id)
                .collect();
            if !active.is_empty() {
                active.sort_by_key(|loan| loan.loan_id);
                let view_write = is_write && is_view_or_opt_view(&p.ty);
                for loan in active {
                    let bp_is_write = view_write || (loan.mutable && (is_write || has_mut_ptr));
                    let slice_range = loan.slice_range.clone().or_else(|| {
                        holder_slice_range_for_target(ctx.slice_origins, id, &loan.target)
                    });
                    accesses.push(Access {
                        arg_idx: idx,
                        place: loan.target.clone(),
                        is_write: bp_is_write,
                        slice_range,
                        span: arg_span,
                        line,
                    });
                }
            } else if let Some(borrowed) = ctx.place_borrows.get(&id) {
                let mut_targets = ctx.mut_borrowed_places.get(&id);
                let view_write = is_write && is_view_or_opt_view(&p.ty);
                for bp in borrowed {
                    let bp_is_write = view_write
                        || ((is_write || has_mut_ptr)
                            && mut_targets.is_some_and(|ms| ms.iter().any(|m| m == bp)));
                    accesses.push(Access {
                        arg_idx: idx,
                        place: bp.clone(),
                        is_write: bp_is_write,
                        slice_range: holder_slice_range_for_target(ctx.slice_origins, id, bp),
                        span: arg_span,
                        line,
                    });
                }
            }
        }
        if p.projections.is_empty()
            && let PlaceBase::Local(cid) = p.base
            && let Some(caps) = ctx.closure_mut_captures.get(&cid)
        {
            for cp in caps {
                accesses.push(Access {
                    arg_idx: idx,
                    place: cp.clone(),
                    is_write: true,
                    slice_range: None,
                    span: arg_span,
                    line,
                });
            }
        }
    }
    accesses
}

fn is_view_or_opt_view(ty: &MirType) -> bool {
    match ty {
        MirType::View { .. } => true,
        MirType::Option(inner) => matches!(inner.as_ref(), MirType::View { .. }),
        _ => false,
    }
}

pub(super) fn check_pair_conflict(ctx: &mut VerifyCtx<'_>, a: &Access, b: &Access) {
    if check_ranged_pair_conflict(ctx, a, b) {
        return;
    }
    match places_overlap(ctx.func, &a.place, &b.place) {
        Overlap::Disjoint => {}
        Overlap::Same => {
            let name = place_display(ctx.mir, ctx.func, &a.place);
            let (msg, primary, secondary, primary_label, secondary_label) =
                if a.is_write && b.is_write {
                    (
                        format!("cannot pass `{name}` as `mut` more than once in the same call"),
                        a,
                        b,
                        "first `mut` argument here",
                        "second `mut` argument here",
                    )
                } else if a.is_write {
                    (
                        format!("cannot both read and mutate `{name}` in the same call"),
                        a,
                        b,
                        "mutated here",
                        "also read here",
                    )
                } else {
                    (
                        format!("cannot both read and mutate `{name}` in the same call"),
                        b,
                        a,
                        "mutated here",
                        "also read here",
                    )
                };
            let mut err = CheckError::new(msg, primary.span)
                .with_label(primary_label)
                .with_fix("copy what you need into a local first, or pass two different places");
            if secondary.span != primary.span {
                err = err.with_secondary(secondary.span, secondary_label);
            }
            push_unique(
                ctx.errors,
                ctx.reported,
                primary.line,
                format!("alias_call_{name}"),
                err,
            );
        }
        Overlap::IndexedPair { lhs, rhs } => {
            if operands_statically_equal(ctx.func, &lhs, &rhs) {
                let name = place_display(ctx.mir, ctx.func, &a.place);
                let mut err = CheckError::new(
                    format!("cannot pass the same index of `{name}` twice while mutating"),
                    a.span,
                )
                .with_label("first use of this index")
                .with_fix("pass two different indices");
                if b.span != a.span {
                    err = err.with_secondary(b.span, "same index used here");
                }
                push_unique(
                    ctx.errors,
                    ctx.reported,
                    a.line,
                    format!("alias_call_same_idx_{name}"),
                    err,
                );
            } else {
                push_unique_borrow_check(
                    ctx.chk08_out,
                    MirStmt::Check {
                        kind: CheckKind::BorrowDistinct,
                        span: a.span,
                        line: a.line,
                        fact: Box::new(CheckFact::point_not_equal(lhs, rhs)),
                        proved: false,
                        certified: false,
                        check_id: 0,
                        template_check_idx: None,
                    },
                );
            }
        }
    }
}

fn access_container_and_range(a: &Access) -> Option<(Place, SliceRange)> {
    if let Some(r) = &a.slice_range {
        Some((a.place.clone(), r.clone()))
    } else {
        split_trailing_index(&a.place)
    }
}

fn check_ranged_pair_conflict(ctx: &mut VerifyCtx<'_>, a: &Access, b: &Access) -> bool {
    if a.slice_range.is_none() && b.slice_range.is_none() {
        return false;
    }
    let (Some((ca, ra)), Some((cb, rb))) =
        (access_container_and_range(a), access_container_and_range(b))
    else {
        return false;
    };
    if !same_container_place(&ca, &cb) {
        return false;
    }
    match compare_ranges(ctx.func, Some(&ra), Some(&rb)) {
        RangeOverlap::Disjoint => {}
        RangeOverlap::StaticOverlap => {
            let name = place_display(ctx.mir, ctx.func, &ca);
            let mut err = CheckError::new(
                format!("cannot pass overlapping slices of `{name}` while mutating"),
                a.span,
            )
            .with_label("first slice here")
            .with_fix("use non-overlapping ranges");
            if b.span != a.span {
                err = err.with_secondary(b.span, "overlapping slice here");
            }
            push_unique(
                ctx.errors,
                ctx.reported,
                a.line,
                format!("alias_call_overlap_{name}"),
                err,
            );
        }
        RangeOverlap::Dynamic(pair) => {
            let (ra, rb) = *pair;
            push_unique_borrow_check(ctx.chk08_out, disjoint_ranges_check(ra, rb, a.span, a.line));
        }
    }
    true
}

pub(super) fn same_base(a: PlaceBase, b: PlaceBase) -> bool {
    match (a, b) {
        (PlaceBase::Local(x) | PlaceBase::Deref(x), PlaceBase::Local(y) | PlaceBase::Deref(y)) => {
            x == y
        }
        (PlaceBase::Global(x), PlaceBase::Global(y)) => x == y,
        _ => false,
    }
}

pub(super) fn places_overlap(_func: &MirFn, a: &Place, b: &Place) -> Overlap {
    if !same_base(a.base, b.base) {
        return Overlap::Disjoint;
    }
    let min_len = a.projections.len().min(b.projections.len());
    let mut dynamic_pair: Option<(Operand, Operand)> = None;
    for i in 0..min_len {
        match (&a.projections[i], &b.projections[i]) {
            (Projection::Field { field_idx: fa, .. }, Projection::Field { field_idx: fb, .. })
                if fa != fb =>
            {
                return Overlap::Disjoint;
            }
            (Projection::Field { .. }, Projection::Field { .. })
            | (Projection::RefDeref { .. }, Projection::RefDeref { .. })
            | (Projection::PtrDeref { .. }, Projection::PtrDeref { .. }) => {}
            (Projection::Index { index: ia, .. }, Projection::Index { index: ib, .. }) => {
                if let (Operand::ConstInt(ca, _), Operand::ConstInt(cb, _)) = (ia, ib) {
                    if ca != cb {
                        return Overlap::Disjoint;
                    }
                } else if dynamic_pair.is_none() {
                    dynamic_pair = Some((ia.clone(), ib.clone()));
                }
            }
            _ => {
                return match dynamic_pair {
                    Some((lhs, rhs)) => Overlap::IndexedPair { lhs, rhs },
                    None => Overlap::Same,
                };
            }
        }
    }
    match dynamic_pair {
        Some((lhs, rhs)) => Overlap::IndexedPair { lhs, rhs },
        None => Overlap::Same,
    }
}

pub(super) fn operands_statically_equal(func: &MirFn, a: &Operand, b: &Operand) -> bool {
    match (a, b) {
        (Operand::ConstInt(x, _), Operand::ConstInt(y, _)) => x == y,
        (Operand::Copy(pa) | Operand::Move(pa), Operand::Copy(pb) | Operand::Move(pb)) => {
            if pa.base == pb.base && pa.projections.is_empty() && pb.projections.is_empty() {
                return true;
            }
            if let (PlaceBase::Local(la), PlaceBase::Local(lb)) = (pa.base, pb.base)
                && pa.projections.is_empty()
                && pb.projections.is_empty()
            {
                let loc_a = &func.locals[la.0];
                let loc_b = &func.locals[lb.0];
                if let (Some(sa), Some(sb)) = (&loc_a.source_expr, &loc_b.source_expr)
                    && sa == sb
                {
                    let any_mut_named = func
                        .locals
                        .iter()
                        .any(|l| !l.is_temp && l.name == *sa && l.is_mut);
                    return !any_mut_named && !loc_a.is_mut && !loc_b.is_mut;
                }
            }
            false
        }
        _ => false,
    }
}

pub(super) fn operand_place(op: &Operand) -> Option<&Place> {
    match op {
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => Some(p),
        _ => None,
    }
}
