use std::collections::{HashMap, HashSet};

use proto_mir::{
    BlockId, CheckFact, CheckKind, IndexContainer, LoanKind, MirFn, MirLocalId, MirModule, MirStmt,
    MirType, Operand, ParamMode, Place, PlaceBase, Projection, Rvalue, Span,
};

use crate::views::{
    FlowInfo, FnEscapeSummary, Origin, OriginSource, collect_mut_loan_roots, owns_nothing,
    place_may_own, root_local_of_place, type_always_owns_storage,
};
use crate::{CheckError, push_unique};

use super::diag::place_display;
use super::verify::{VerifyCtx, check_operand_use, check_place_access};
use super::{ActiveLoan, FlowState, Pos};

pub(super) type SyntheticLoanMap = HashMap<(BlockId, usize), Vec<(u32, MirLocalId, Place)>>;

#[derive(Debug, Clone)]
pub(super) struct Access {
    pub arg_idx: usize,
    pub place: Place,
    pub is_write: bool,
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
) -> HashMap<MirLocalId, Vec<Place>> {
    let loan_roots = collect_mut_loan_roots(func);
    let mut borrows: HashMap<MirLocalId, Vec<Place>> = HashMap::new();
    for bb in &func.blocks {
        for stmt in &bb.stmts {
            if let MirStmt::LoanStart {
                holder,
                target,
                kind: LoanKind::View | LoanKind::With,
                ..
            } = stmt
            {
                push_unique_place(borrows.entry(*holder).or_default(), target.clone());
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
                ) {
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    borrows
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

fn step_place_borrows_stmt(
    mir: &MirModule,
    func: &MirFn,
    stmt: &MirStmt,
    summaries: &[FnEscapeSummary],
    flow_info: Option<&FlowInfo>,
    loan_roots: &HashMap<MirLocalId, MirLocalId>,
    borrows: &mut HashMap<MirLocalId, Vec<Place>>,
) -> bool {
    let mut changed = false;
    match stmt {
        MirStmt::Assign { place, rvalue, .. } => {
            let is_ptr_init = place.projections.is_empty()
                && matches!(place.base, PlaceBase::Local(_))
                && matches!(place.ty, MirType::Ptr(_));
            if is_ptr_init {
                if let PlaceBase::Local(dest_id) = place.base {
                    let found =
                        rvalue_borrowed_places(mir, func, rvalue, &place.ty, flow_info, borrows);
                    changed |= join_borrows_into(dest_id, found, borrows);
                }
            } else if let Some(dest_id) = root_local_of_place(place, loan_roots) {
                let found =
                    rvalue_borrowed_places(mir, func, rvalue, &place.ty, flow_info, borrows);
                changed |= join_borrows_into(dest_id, found, borrows);
            }
            if let Rvalue::ListTryPush {
                place: lp, value, ..
            } = rvalue.as_ref()
                && let Some(dest_id) = root_local_of_place(lp, loan_roots)
            {
                let mut found = Vec::new();
                collect_operand_existing_borrows(mir, value, borrows, &mut found);
                changed |= join_borrows_into(dest_id, found, borrows);
            }
        }
        MirStmt::ListPush { place, value, .. } => {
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
            );
        }
        MirStmt::CallIndirect {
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
    let is_view_dest = mir.is_view_type(dest_ty);
    for (idx, arg) in args.iter().enumerate() {
        let mode = arg_modes.get(idx).copied().unwrap_or(ParamMode::Read);
        if mode != ParamMode::Own && is_view_dest {
            collect_arg_borrowed_places(mir, func, arg, flow_info, borrows, &mut found);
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
        let OriginSource::Param(j) = src else {
            continue;
        };
        let Some(arg) = args.get(j) else { continue };
        let mode = param_modes.get(j).copied().unwrap_or(ParamMode::Read);
        if mode != ParamMode::Own && orig.is_view {
            collect_arg_borrowed_places(mir, func, arg, flow_info, borrows, &mut out);
        } else {
            collect_operand_existing_borrows(mir, arg, borrows, &mut out);
        }
    }
    out
}

pub(super) fn collect_synthetic_view_loans(
    mir: &MirModule,
    func: &MirFn,
    summaries: &[FnEscapeSummary],
    flow_info: Option<&FlowInfo>,
    borrows: &HashMap<MirLocalId, Vec<Place>>,
) -> (SyntheticLoanMap, HashSet<MirLocalId>) {
    let loan_roots = collect_mut_loan_roots(func);
    let mut max_loan_id = 0u32;
    let mut existing_pairs: HashMap<MirLocalId, Vec<Place>> = HashMap::new();
    for bb in &func.blocks {
        for stmt in &bb.stmts {
            if let MirStmt::LoanStart {
                loan_id,
                holder,
                target,
                ..
            } = stmt
            {
                max_loan_id = max_loan_id.max(*loan_id);
                push_unique_place(existing_pairs.entry(*holder).or_default(), target.clone());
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
            for (holder, target) in pairs {
                let already_loaned = existing_pairs
                    .get(&holder)
                    .is_some_and(|ps| ps.contains(&target));
                if func.locals[holder.0].is_temp
                    || same_base(target.base, PlaceBase::Local(holder))
                    || already_loaned
                {
                    continue;
                }
                if !entries
                    .iter()
                    .any(|&(_, h, ref t): &(u32, MirLocalId, Place)| h == holder && t == &target)
                {
                    let id = next_id;
                    next_id = next_id.saturating_add(1);
                    extra_tracked.insert(holder);
                    entries.push((id, holder, target));
                }
            }
            if !entries.is_empty() {
                map.insert((BlockId(bb_idx), stmt_idx), entries);
            }
        }
    }
    (map, extra_tracked)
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
            } = rvalue.as_ref()
                && let Some(holder) = root_local_of_place(lp, loan_roots)
            {
                let mut found = Vec::new();
                collect_operand_existing_borrows(mir, value, borrows, &mut found);
                for bp in found {
                    out.push((holder, bp));
                }
            }
        }
        MirStmt::ListPush { place, value, .. } => {
            if let Some(holder) = root_local_of_place(place, loan_roots) {
                let mut found = Vec::new();
                collect_operand_existing_borrows(mir, value, borrows, &mut found);
                for bp in found {
                    out.push((holder, bp));
                }
            }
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

pub(super) fn insert_synthetic_loans(
    synthetic_loans: &SyntheticLoanMap,
    pos: Pos,
    span: Span,
    line: u32,
    state: &mut FlowState,
) {
    let Some(entries) = synthetic_loans.get(&(pos.bb, pos.stmt_idx)) else {
        return;
    };
    for (loan_id, holder, target) in entries {
        let dup = state
            .loans
            .values()
            .any(|l| l.kind == LoanKind::View && l.holder == *holder && l.target == *target);
        if !dup {
            state.loans.insert(
                *loan_id,
                ActiveLoan {
                    loan_id: *loan_id,
                    holder: *holder,
                    target: target.clone(),
                    mutable: false,
                    kind: LoanKind::View,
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

fn collect_arg_borrowed_places(
    mir: &MirModule,
    func: &MirFn,
    arg: &Operand,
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
        if may_own {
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
        if matches!(dest_ty, MirType::Ptr(_)) {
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
        }
        | Rvalue::ListToView { place, .. }
            if place.ty == MirType::String =>
        {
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
        Rvalue::OptionSome(op) | Rvalue::ResultOk(Some(op)) | Rvalue::ResultErr(op) => {
            collect_operand_existing_borrows(mir, op, borrows, &mut out);
        }
        Rvalue::StructLit { fields, .. } => {
            for (_, op) in fields {
                collect_operand_existing_borrows(mir, op, borrows, &mut out);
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
        Rvalue::ReadPayload { place, .. }
        | Rvalue::AddrOfPayload { place, .. }
        | Rvalue::ListPop { place, .. }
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
            kind: proto_mir::StdIntrinsic::BytesToStr,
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
        let is_write = mode == ParamMode::Mut || matches!(arg, Operand::AddrOf(_));
        accesses.push(Access {
            arg_idx: idx,
            place: p.clone(),
            is_write,
            span: arg_span,
            line,
        });
        if (p.projections.is_empty() || !owns_nothing(ctx.mir, &p.ty))
            && let PlaceBase::Local(id) | PlaceBase::Deref(id) = p.base
            && let Some(borrowed) = ctx.place_borrows.get(&id)
        {
            let mut_targets = ctx.mut_borrowed_places.get(&id);
            for bp in borrowed {
                let bp_is_write =
                    is_write && mut_targets.is_some_and(|ms| ms.iter().any(|m| m == bp));
                accesses.push(Access {
                    arg_idx: idx,
                    place: bp.clone(),
                    is_write: bp_is_write,
                    span: arg_span,
                    line,
                });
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
                    span: arg_span,
                    line,
                });
            }
        }
    }
    accesses
}

pub(super) fn check_pair_conflict(ctx: &mut VerifyCtx<'_>, a: &Access, b: &Access) {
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
                ctx.chk08_out.push(MirStmt::Check {
                    kind: CheckKind::BorrowDistinct,
                    span: a.span,
                    line: a.line,
                    fact: Box::new(CheckFact::NotEqual { lhs, rhs }),
                    proved: false,
                    certified: false,
                });
            }
        }
    }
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
            | (Projection::RefDeref { .. }, Projection::RefDeref { .. }) => {}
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
