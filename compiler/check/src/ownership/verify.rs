//! Checks each statement for uses after a move, conflicts with loans, and moves out of borrowed places.

use std::collections::{HashMap, HashSet};

use denim_mir::{
    CheckFact, IndexContainer, LoanKind, MirFn, MirLocalId, MirModule, MirPrintPart, MirStmt,
    MirType, Operand, ParamMode, Place, PlaceBase, Projection, Rvalue, Span,
};

use crate::views::FlowInfo;
use crate::{CheckError, push_unique};

use super::borrows::{
    Access, Overlap, check_aggregate_aliasing, check_call_aliasing_and_uses, check_pair_conflict,
    operand_place, places_overlap,
};
use super::diag::{
    check_loans_for_access, describe_loan_holder, describe_loan_secondary, find_conflicting_loan,
    move_path_display, place_display, report_moved_twice_in_call, report_use_after_move,
    report_use_of_partially_moved, with_loan_fix,
};
use super::ranges::{
    SliceOrigin, SliceRange, check_mut_aggregate_slice_overlap, holder_slice_range_for_target,
    operand_is_stable, same_container_place,
};
use super::rule_lend::{PendingRuleCheck, record_ended_mut_loan, record_temp_mut_call_ends};
use super::{
    ActiveLoan, FlowState, MoveInfo, MovePath, Pos, clear_moved_on_write, just_dropped_place_path,
};

pub(super) struct VerifyCtx<'a> {
    pub mir: &'a MirModule,
    pub func: &'a MirFn,
    pub flow_info: Option<&'a FlowInfo>,
    pub closure_mut_captures: &'a HashMap<MirLocalId, Vec<Place>>,
    pub place_borrows: &'a HashMap<MirLocalId, Vec<Place>>,
    pub mut_borrowed_places: &'a HashMap<MirLocalId, Vec<Place>>,
    pub slice_origins: &'a HashMap<MirLocalId, Vec<SliceOrigin>>,
    pub live_after: Option<&'a HashSet<MirLocalId>>,
    pub borrows_made_here: &'a [(u32, MirLocalId, Place, Option<Place>, bool)],
    pub write_counts: &'a [usize],
    pub state: &'a mut FlowState,
    pub moved_in_stmt: HashSet<MovePath>,
    pub stmt_is_call: bool,
    pub allow_view_string_move: bool,
    pub reported: &'a mut HashSet<(u32, String)>,
    pub errors: &'a mut Vec<CheckError>,
    pub chk08_out: &'a mut Vec<MirStmt>,
    pub rule_checks_out: &'a mut Vec<PendingRuleCheck>,
    pub prev_span: Span,
    pub prev_line: u32,
    pub skip_loan_holder: Option<MirLocalId>,
    pub freeing_at_scope_end: bool,
    pub storing_plain_value: bool,
    pub access_range: Option<SliceRange>,
}

pub(super) fn verify_and_step_stmt(
    ctx: &mut VerifyCtx<'_>,
    stmt: &MirStmt,
    pos: Pos,
    span: Span,
    line: u32,
) {
    match stmt {
        MirStmt::Assign { place, rvalue, .. } => verify_assign(ctx, place, rvalue, pos, span, line),
        MirStmt::Call {
            dest,
            callee,
            args,
            arg_spans,
            ..
        } => verify_direct_call(
            ctx,
            dest.as_ref(),
            callee.0,
            args,
            arg_spans,
            pos,
            span,
            line,
        ),
        MirStmt::CallIndirect {
            dest,
            callee,
            args,
            arg_spans,
            arg_modes,
            ..
        } => verify_call_indirect(
            ctx,
            dest.as_ref(),
            callee,
            args,
            arg_spans,
            arg_modes,
            pos,
            span,
            line,
        ),
        MirStmt::ConceptCall {
            dest,
            args,
            arg_spans,
            arg_modes,
            ..
        } => {
            check_call_aliasing_and_uses(ctx, args, arg_spans, arg_modes, pos, span, line);
            if let Some(d) = dest {
                verify_call_dest(ctx, d, pos, span, line);
            }
        }
        MirStmt::ListPush { .. }
        | MirStmt::ListInsert { .. }
        | MirStmt::ListClear { .. }
        | MirStmt::ListTruncate { .. }
        | MirStmt::ListReserve { .. } => verify_list_stmt(ctx, stmt, pos, span, line),
        MirStmt::Swap { a, b, .. } => {
            check_place_access(ctx, a, true, pos, span, line);
            check_place_access(ctx, b, true, pos, span, line);
        }
        MirStmt::AtomicStore { place, value, .. } => {
            check_place_access(ctx, place, false, pos, span, line);
            check_operand_use(ctx, value, pos, span, line);
        }
        MirStmt::LockSet { place, value, .. } => {
            check_place_access(ctx, place, false, pos, span, line);
            check_operand_use(ctx, value, pos, span, line);
            check_owning_sink_operand(ctx, value, span, line);
        }
        MirStmt::LoanStart {
            loan_id,
            holder,
            target,
            mutable,
            kind,
            span: lspan,
            line: lline,
        } => step_loan_start(
            ctx, *loan_id, *holder, target, *mutable, *kind, pos, *lspan, *lline,
        ),
        MirStmt::LoanEnd(id) => step_loan_end(ctx, *id, pos),
        MirStmt::Check { fact, .. } => check_fact_uses(ctx, fact, pos, span, line),
        MirStmt::Print { parts, .. } => {
            for part in parts {
                if let MirPrintPart::Value { operand, .. } = part {
                    check_operand_use(ctx, operand, pos, span, line);
                }
            }
        }
        MirStmt::ContextPush { value, .. } => check_operand_use(ctx, value, pos, span, line),
        MirStmt::RawWrite { ptr, value, .. } => {
            check_operand_use(ctx, ptr, pos, span, line);
            check_operand_use(ctx, value, pos, span, line);
            check_owning_sink_operand(ctx, value, span, line);
        }
        MirStmt::Drop { place, ty } => verify_drop(ctx, place, ty, pos, span, line),
        MirStmt::ContextPop { .. } | MirStmt::LiveEnd { .. } | MirStmt::RefMakeMutEnd { .. } => {}
    }
}

fn verify_list_stmt(ctx: &mut VerifyCtx<'_>, stmt: &MirStmt, pos: Pos, span: Span, line: u32) {
    match stmt {
        MirStmt::ListPush { place, value, .. } => {
            check_place_access(ctx, place, true, pos, span, line);
            check_operand_use(ctx, value, pos, span, line);
            check_owning_sink_operand(ctx, value, span, line);
        }
        MirStmt::ListInsert {
            place,
            index,
            value,
            ..
        } => {
            check_place_access(ctx, place, true, pos, span, line);
            check_operand_use(ctx, index, pos, span, line);
            check_operand_use(ctx, value, pos, span, line);
            check_owning_sink_operand(ctx, value, span, line);
        }
        MirStmt::ListClear { place, .. } => {
            check_place_access(ctx, place, true, pos, span, line);
        }
        MirStmt::ListTruncate { place, new_len, .. } => {
            check_place_access(ctx, place, true, pos, span, line);
            check_operand_use(ctx, new_len, pos, span, line);
        }
        MirStmt::ListReserve { place, cap, .. } => {
            check_place_access(ctx, place, true, pos, span, line);
            check_operand_use(ctx, cap, pos, span, line);
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn step_loan_start(
    ctx: &mut VerifyCtx<'_>,
    loan_id: u32,
    holder: MirLocalId,
    target: &Place,
    mutable: bool,
    kind: LoanKind,
    pos: Pos,
    lspan: Span,
    lline: u32,
) {
    let slice_range = holder_slice_range_for_target(ctx.slice_origins, holder, target);
    ctx.skip_loan_holder = Some(holder);
    ctx.access_range = slice_range.clone();
    check_place_access(ctx, target, mutable, pos, lspan, lline);
    ctx.access_range = None;
    ctx.skip_loan_holder = None;
    ctx.state.loans.insert(
        loan_id,
        ActiveLoan {
            loan_id,
            holder,
            target: target.clone(),
            rule_target: None,
            mutable,
            kind,
            slice_range,
            start_pos: pos,
            span: lspan,
            line: lline,
        },
    );
}

fn verify_assign(
    ctx: &mut VerifyCtx<'_>,
    place: &Place,
    rvalue: &Rvalue,
    pos: Pos,
    span: Span,
    line: u32,
) {
    let is_loan_holder_init = place.projections.is_empty()
        && matches!(place.base, PlaceBase::Local(id) if ctx.state.loans.values().any(|l| l.holder == id))
        && (matches!(
            rvalue,
            Rvalue::MakeClosure { is_own: false, .. }
                | Rvalue::AddrOfPayload { .. }
                | Rvalue::RefMakeMut { .. }
                | Rvalue::ReadPayload {
                    move_out: false,
                    ..
                }
        ) || (matches!(rvalue, Rvalue::Use(Operand::AddrOf(_)))
            && matches!(place.ty, MirType::Ptr(_)))
            || matches!(place.base, PlaceBase::Local(id) if ctx.func.locals[id.0].is_with_loan || ctx.func.locals[id.0].is_borrowed));

    if !is_loan_holder_init {
        let is_temp_move = place.projections.is_empty()
            && matches!(place.base, PlaceBase::Local(id) if ctx.func.locals[id.0].is_temp)
            && matches!(
                rvalue,
                Rvalue::Use(Operand::Move(_))
                    | Rvalue::OptionSome(Operand::Move(_))
                    | Rvalue::ResultOk(Some(Operand::Move(_)))
                    | Rvalue::ResultErr(Operand::Move(_))
            );
        let prev_allow = ctx.allow_view_string_move;
        if is_temp_move {
            ctx.allow_view_string_move = true;
        }
        check_rvalue_uses(ctx, rvalue, pos, span, line);
        if let Rvalue::Use(op) = rvalue
            && !(place.projections.is_empty()
                && matches!(place.base, PlaceBase::Local(id) if ctx.func.locals[id.0].is_borrowed || ctx.func.locals[id.0].is_with_loan))
        {
            check_owning_sink_operand(ctx, op, span, line);
        }
        ctx.allow_view_string_move = prev_allow;
    }
    check_aggregate_aliasing(ctx, rvalue, span, line);
    check_mut_aggregate_slice_overlap(ctx, place, rvalue, span, line);
    if let Rvalue::ListPop { place: lp, .. }
    | Rvalue::ListTryPush { place: lp, .. }
    | Rvalue::ListTryInsert { place: lp, .. }
    | Rvalue::ListTryReserve { place: lp, .. }
    | Rvalue::Replace { place: lp, .. } = rvalue
    {
        check_place_access(ctx, lp, true, pos, span, line);
    }
    verify_call_dest(ctx, place, pos, span, line);
}

#[allow(clippy::too_many_arguments)]
fn verify_direct_call(
    ctx: &mut VerifyCtx<'_>,
    dest: Option<&Place>,
    callee_idx: usize,
    args: &[Operand],
    arg_spans: &[Span],
    pos: Pos,
    span: Span,
    line: u32,
) {
    let param_modes = ctx
        .mir
        .functions
        .get(callee_idx)
        .map(|f| f.param_modes.as_slice())
        .unwrap_or(&[]);
    check_call_aliasing_and_uses(ctx, args, arg_spans, param_modes, pos, span, line);
    if let Some(d) = dest {
        verify_call_dest(ctx, d, pos, span, line);
    }
    record_temp_mut_call_ends(
        ctx.mir,
        ctx.func,
        ctx.state,
        ctx.place_borrows,
        ctx.mut_borrowed_places,
        args,
        param_modes,
        pos.bb.0,
        pos.stmt_idx + 1,
        span,
        line,
        ctx.rule_checks_out,
    );
}

fn step_loan_end(ctx: &mut VerifyCtx<'_>, id: u32, pos: Pos) {
    if let Some(loan) = ctx.state.loans.remove(&id) {
        let (ls, ll) = if ctx.prev_line > 0 {
            (ctx.prev_span, ctx.prev_line)
        } else {
            (loan.span, loan.line)
        };
        record_ended_mut_loan(
            ctx.mir,
            ctx.state,
            ctx.place_borrows,
            &loan,
            pos.bb.0,
            pos.stmt_idx,
            ls,
            ll,
            ctx.rule_checks_out,
        );
    }
}

fn verify_call_dest(ctx: &mut VerifyCtx<'_>, dest: &Place, pos: Pos, span: Span, line: u32) {
    ctx.storing_plain_value = !ctx.mir.needs_drop(&dest.ty);
    verify_dest_access(ctx, dest, pos, span, line);
    ctx.storing_plain_value = false;
}

fn verify_dest_access(ctx: &mut VerifyCtx<'_>, dest: &Place, pos: Pos, span: Span, line: u32) {
    if dest.projections.is_empty()
        && let PlaceBase::Local(id) = dest.base
    {
        if !ctx.func.locals[id.0].is_temp {
            check_loans_for_access(ctx, dest, true, span, line);
        }
        clear_moved_on_write(ctx.func, ctx.state, dest, pos);
    } else if let Some(dest_path) = just_dropped_place_path(ctx.func, ctx.state, dest, pos)
        && !ctx
            .state
            .moved
            .keys()
            .any(|mp| mp != &dest_path && mp.overlaps(&dest_path))
    {
        check_loans_for_access(ctx, dest, true, span, line);
        ctx.state.moved.remove(&dest_path);
    } else {
        check_place_access(ctx, dest, true, pos, span, line);
    }
}

fn verify_drop(
    ctx: &mut VerifyCtx<'_>,
    place: &Place,
    ty: &MirType,
    pos: Pos,
    span: Span,
    line: u32,
) {
    if !drop_place_is_owner(ctx, place, ty) {
        let name = place_display(ctx.mir, ctx.func, place);
        push_unique(
            ctx.errors,
            ctx.reported,
            line,
            format!("drop_non_owner_{name}"),
            CheckError::new(
                format!("cannot drop non-owning or view place `{name}`"),
                span,
            ),
        );
        return;
    }
    ctx.freeing_at_scope_end = !is_drop_before_write(ctx.func, place, pos);
    check_loans_for_access(ctx, place, true, span, line);
    ctx.freeing_at_scope_end = false;
    if let Some(path) = MovePath::from_drop_place(place) {
        ctx.state
            .moved
            .entry(path)
            .or_insert(MoveInfo { span, line, pos });
    }
}

fn is_drop_before_write(func: &MirFn, place: &Place, pos: Pos) -> bool {
    matches!(
        func.blocks[pos.bb.0].stmts.get(pos.stmt_idx + 1),
        Some(
            MirStmt::Assign { place: next, .. }
                | MirStmt::Call {
                    dest: Some(next),
                    ..
                }
                | MirStmt::CallIndirect {
                    dest: Some(next),
                    ..
                }
        ) if next == place
    )
}

fn drop_place_is_owner(ctx: &VerifyCtx<'_>, place: &Place, ty: &MirType) -> bool {
    if matches!(ty, MirType::View { .. })
        || matches!(place.ty, MirType::View { .. })
        || !ctx.mir.needs_drop(ty)
    {
        return false;
    }
    let (mut cur_ty, base_owner, base_mut) = match place.base {
        PlaceBase::Global(_) => return false,
        PlaceBase::Deref(id) => {
            let loc = &ctx.func.locals[id.0];
            let MirType::Ptr(inner) = &loc.ty else {
                return false;
            };
            ((**inner).clone(), true, true)
        }
        PlaceBase::Local(id) => {
            let loc = &ctx.func.locals[id.0];
            let is_borrowing_cap =
                !ctx.func.is_own_closure && ctx.func.closure_captures.iter().any(|c| c.local == id);
            let owner = !(loc.is_param && loc.mode != ParamMode::Own)
                && !loc.is_borrowed
                && !loc.is_with_loan
                && !is_borrowing_cap;
            (
                loc.ty.clone(),
                owner,
                loc.is_mut || loc.mode == ParamMode::Mut,
            )
        }
    };
    if place.projections.is_empty() {
        return base_owner;
    }
    let mut via_mut_view = false;
    for proj in &place.projections {
        match proj {
            Projection::RefDeref { .. } => return false,
            Projection::PtrDeref { .. } => match cur_ty {
                MirType::ViewPtr {
                    inner,
                    mutable: true,
                } => {
                    cur_ty = (*inner).clone();
                    via_mut_view = true;
                }
                _ => return false,
            },
            Projection::Field { field_ty, .. } => {
                cur_ty = field_ty.clone();
            }
            Projection::Index { elem_ty, .. } => {
                match cur_ty {
                    MirType::View { .. } => {
                        if base_mut || via_mut_view {
                            via_mut_view = true;
                        } else {
                            return false;
                        }
                    }
                    MirType::String => return false,
                    _ => {}
                }
                cur_ty = elem_ty.clone();
            }
        }
    }
    via_mut_view || base_owner
}

#[allow(clippy::too_many_arguments)]
fn verify_call_indirect(
    ctx: &mut VerifyCtx<'_>,
    dest: Option<&Place>,
    callee: &Operand,
    args: &[Operand],
    arg_spans: &[Span],
    arg_modes: &[ParamMode],
    pos: Pos,
    span: Span,
    line: u32,
) {
    check_operand_use(ctx, callee, pos, span, line);
    let mut extra_writes = Vec::new();
    if let Operand::Copy(p) | Operand::Move(p) = callee
        && p.projections.is_empty()
        && let PlaceBase::Local(cid) = p.base
        && let Some(caps) = ctx.closure_mut_captures.get(&cid)
    {
        extra_writes.extend(caps.iter().cloned());
    }
    check_call_aliasing_and_uses(ctx, args, arg_spans, arg_modes, pos, span, line);
    for cap_place in &extra_writes {
        for (arg_idx, arg) in args.iter().enumerate() {
            let Some(arg_place) = operand_place(arg) else {
                continue;
            };
            let arg_is_write = matches!(arg, Operand::AddrOf(_));
            let mut expanded = vec![arg_place.clone()];
            if (arg_place.projections.is_empty()
                || !crate::views::owns_nothing(ctx.mir, &arg_place.ty))
                && let PlaceBase::Local(aid) | PlaceBase::Deref(aid) = arg_place.base
                && let Some(bps) = ctx.place_borrows.get(&aid)
            {
                expanded.extend(bps.iter().cloned());
            }
            for ap in expanded {
                check_pair_conflict(
                    ctx,
                    &Access {
                        arg_idx: usize::MAX,
                        place: cap_place.clone(),
                        is_write: true,
                        slice_range: None,
                        span,
                        line,
                        mut_arg: true,
                        borrowed: false,
                    },
                    &Access {
                        arg_idx,
                        place: ap,
                        is_write: arg_is_write,
                        slice_range: None,
                        span,
                        line,
                        mut_arg: true,
                        borrowed: false,
                    },
                );
            }
        }
    }
    if let Some(d) = dest {
        verify_call_dest(ctx, d, pos, span, line);
    }
    record_temp_mut_call_ends(
        ctx.mir,
        ctx.func,
        ctx.state,
        ctx.place_borrows,
        ctx.mut_borrowed_places,
        args,
        arg_modes,
        pos.bb.0,
        pos.stmt_idx + 1,
        span,
        line,
        ctx.rule_checks_out,
    );
}

pub(super) fn check_owning_sink_operand(
    ctx: &mut VerifyCtx<'_>,
    op: &Operand,
    span: Span,
    _line: u32,
) {
    if let Operand::Copy(p) = op
        && !ctx.mir.is_copy_type(&p.ty)
        && !ctx.mir.is_view_type(&p.ty)
        && p.ty != MirType::String
    {
        ctx.errors
            .push(CheckError::new("cannot move a borrowed value", span));
    }
}

fn check_rvalue_uses(ctx: &mut VerifyCtx<'_>, rv: &Rvalue, pos: Pos, span: Span, line: u32) {
    match rv {
        Rvalue::Use(op)
        | Rvalue::Unary { operand: op, .. }
        | Rvalue::Widen { operand: op, .. }
        | Rvalue::Convert { operand: op, .. }
        | Rvalue::IntFits { operand: op, .. }
        | Rvalue::AtomicNew { value: op, .. }
        | Rvalue::ListTryReserve { cap: op, .. }
        | Rvalue::AtomicAdd { delta: op, .. }
        | Rvalue::RawRead { ptr: op, .. }
        | Rvalue::PtrCast { operand: op, .. } => check_operand_use(ctx, op, pos, span, line),
        Rvalue::OptionSome(op)
        | Rvalue::ResultErr(op)
        | Rvalue::ResultOk(Some(op))
        | Rvalue::RefNew { value: op, .. }
        | Rvalue::RefTryNew { value: op, .. }
        | Rvalue::LockNew { value: op, .. }
        | Rvalue::LockReplace { value: op, .. }
        | Rvalue::Replace { value: op, .. }
        | Rvalue::ListTryPush { value: op, .. } => {
            check_operand_use(ctx, op, pos, span, line);
            check_owning_sink_operand(ctx, op, span, line);
        }
        Rvalue::AtomicCompareExchange { current, new, .. } => {
            check_operand_use(ctx, current, pos, span, line);
            check_operand_use(ctx, new, pos, span, line);
        }
        Rvalue::ListTryInsert { index, value, .. } => {
            check_operand_use(ctx, index, pos, span, line);
            check_operand_use(ctx, value, pos, span, line);
            check_owning_sink_operand(ctx, value, span, line);
        }
        Rvalue::Binary { lhs, rhs, .. }
        | Rvalue::RefSame { lhs, rhs, .. }
        | Rvalue::PtrSame { lhs, rhs }
        | Rvalue::RawSlice {
            ptr: lhs, len: rhs, ..
        } => {
            check_operand_use(ctx, lhs, pos, span, line);
            check_operand_use(ctx, rhs, pos, span, line);
        }
        Rvalue::Len { place, .. } => check_place_len_access(ctx, place, pos, span, line),
        Rvalue::ReadPayload {
            place,
            move_out: true,
            ..
        } => check_operand_use(ctx, &Operand::Move(place.clone()), pos, span, line),
        Rvalue::AddrOfPayload { place, .. } => {
            check_place_access(ctx, place, true, pos, span, line)
        }
        Rvalue::ViewAddrOf { place, mutable } => {
            check_place_access(ctx, place, *mutable, pos, span, line)
        }
        Rvalue::ArrayToView { place, .. }
        | Rvalue::ListToView { place, .. }
        | Rvalue::ReadString(place)
        | Rvalue::ReadTag(place)
        | Rvalue::ReadPayload {
            place,
            move_out: false,
            ..
        }
        | Rvalue::ListClone { place, .. }
        | Rvalue::ListTryClone { place, .. }
        | Rvalue::ValueClone { place, .. }
        | Rvalue::ValueTryClone { place, .. }
        | Rvalue::CloneIn { place, .. }
        | Rvalue::TryCloneIn { place, .. }
        | Rvalue::RefClone { place, .. }
        | Rvalue::RefGet { place, .. }
        | Rvalue::WeakNew { place, .. }
        | Rvalue::WeakUpgrade { place, .. }
        | Rvalue::WeakClone { place, .. }
        | Rvalue::AtomicLoad { place, .. }
        | Rvalue::LockGet { place, .. } => check_place_access(ctx, place, false, pos, span, line),
        Rvalue::RefMakeMut { place, .. } | Rvalue::RefTryMakeMut { place, .. } => {
            check_place_access(ctx, place, true, pos, span, line);
        }
        Rvalue::Slice {
            place,
            container,
            start,
            end,
            inclusive,
            ..
        } => check_slice_rvalue_use(
            ctx, place, *container, start, end, *inclusive, pos, span, line,
        ),
        Rvalue::StructLit { fields, .. } => {
            for (_, op) in fields {
                check_operand_use(ctx, op, pos, span, line);
                check_owning_sink_operand(ctx, op, span, line);
            }
        }
        Rvalue::EnumLit { args, .. }
        | Rvalue::ArrayLit { elems: args, .. }
        | Rvalue::ListLit { elems: args, .. } => {
            for op in args {
                check_operand_use(ctx, op, pos, span, line);
                check_owning_sink_operand(ctx, op, span, line);
            }
        }
        Rvalue::StdIntrinsic { args, .. } => {
            for op in args {
                check_operand_use(ctx, op, pos, span, line);
            }
        }
        Rvalue::MakeClosure {
            is_own, captures, ..
        } => check_closure_captures(ctx, *is_own, captures, pos, line),
        Rvalue::Format { .. } => {
            rv.visit_format_operands(|op| check_operand_use(ctx, op, pos, span, line))
        }
        Rvalue::ConstFloat { .. }
        | Rvalue::ListPop { .. }
        | Rvalue::ArrayZero { .. }
        | Rvalue::ListZero { .. }
        | Rvalue::OptionNone
        | Rvalue::ResultOk(None)
        | Rvalue::SizeOf(_)
        | Rvalue::AlignOf(_) => {}
    }
}

fn check_closure_captures(
    ctx: &mut VerifyCtx<'_>,
    is_own: bool,
    captures: &[denim_mir::MirCaptureInit],
    pos: Pos,
    line: u32,
) {
    for c in captures {
        let is_view_capture = ctx.mir.is_view_type(&c.ty)
            || (c.outer_place.projections.is_empty()
                && matches!(
                    c.outer_place.base,
                    PlaceBase::Local(id) if ctx.place_borrows.contains_key(&id)
                ));
        if is_own && !is_view_capture {
            check_operand_use(ctx, &c.operand, pos, c.span, line);
        } else {
            check_place_access(ctx, &c.outer_place, !is_own && c.mutated, pos, c.span, line);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn check_slice_rvalue_use(
    ctx: &mut VerifyCtx<'_>,
    place: &Place,
    container: IndexContainer,
    start: &Operand,
    end: &Operand,
    inclusive: bool,
    pos: Pos,
    span: Span,
    line: u32,
) {
    let prev_range = ctx.access_range.take();
    if container != IndexContainer::View
        && operand_is_stable(ctx.func, ctx.write_counts, start)
        && operand_is_stable(ctx.func, ctx.write_counts, end)
    {
        ctx.access_range = Some(SliceRange {
            start: start.clone(),
            end: end.clone(),
            inclusive,
        });
    }
    check_place_access(ctx, place, false, pos, span, line);
    ctx.access_range = prev_range;
    check_operand_use(ctx, start, pos, span, line);
    check_operand_use(ctx, end, pos, span, line);
}

fn check_fact_uses(ctx: &mut VerifyCtx<'_>, fact: &CheckFact, pos: Pos, span: Span, line: u32) {
    match fact {
        CheckFact::ArithNoOverflow { lhs, rhs, .. }
        | CheckFact::DivNoOverflow { lhs, rhs, .. }
        | CheckFact::ShlNoOverflow { lhs, rhs, .. } => {
            check_operand_use(ctx, lhs, pos, span, line);
            check_operand_use(ctx, rhs, pos, span, line);
        }
        CheckFact::DisjointRanges {
            a_start,
            a_end,
            b_start,
            b_end,
            ..
        } => {
            check_operand_use(ctx, a_start, pos, span, line);
            check_operand_use(ctx, a_end, pos, span, line);
            check_operand_use(ctx, b_start, pos, span, line);
            check_operand_use(ctx, b_end, pos, span, line);
        }
        CheckFact::NegNoOverflow { operand, .. }
        | CheckFact::NonZero {
            divisor: operand, ..
        }
        | CheckFact::ShiftInRange { shift: operand, .. }
        | CheckFact::InIntRange { value: operand, .. }
        | CheckFact::Assert { cond: operand, .. } => {
            check_operand_use(ctx, operand, pos, span, line)
        }
        CheckFact::InBounds { index, len } => {
            check_operand_use(ctx, index, pos, span, line);
            check_operand_use(ctx, len, pos, span, line);
        }
        CheckFact::SliceInBounds {
            start, end, len, ..
        } => {
            check_operand_use(ctx, start, pos, span, line);
            check_operand_use(ctx, end, pos, span, line);
            check_operand_use(ctx, len, pos, span, line);
        }
        CheckFact::Panic { parts } => {
            for p in parts {
                if let MirPrintPart::Value { operand, .. } = p {
                    check_operand_use(ctx, operand, pos, span, line);
                }
            }
        }
    }
}

pub(super) fn check_operand_use(
    ctx: &mut VerifyCtx<'_>,
    op: &Operand,
    pos: Pos,
    span: Span,
    line: u32,
) {
    match op {
        Operand::Copy(p) => check_place_access(ctx, p, false, pos, span, line),
        Operand::AddrOf(p) => check_place_access(ctx, p, true, pos, span, line),
        Operand::Move(p) => check_move_place(ctx, p, pos, span, line),
        Operand::ConstInt(_, _)
        | Operand::ConstIntLimit { .. }
        | Operand::ConstBool(_)
        | Operand::ConstString(_)
        | Operand::ConstRef(_)
        | Operand::FnRef(_) => {}
    }
}

fn check_move_place(ctx: &mut VerifyCtx<'_>, p: &Place, pos: Pos, span: Span, line: u32) {
    if let Some(path) = MovePath::from_field_move_place(p)
        && !ctx.mir.is_copy_type(&p.ty)
        && ctx.moved_in_stmt.iter().any(|mp| mp.overlaps(&path))
    {
        let name = move_path_display(ctx.mir, ctx.func, &path);
        report_moved_twice_in_call(ctx, &name, span, line);
        return;
    }
    check_place_access(ctx, p, false, pos, span, line);
    if ctx.mir.is_copy_type(&p.ty) {
        return;
    }
    if let Some(path) = MovePath::from_field_move_place(p) {
        if let Some(res_name) = drop_action_struct_in_chain(ctx.mir, p) {
            push_unique(
                ctx.errors,
                ctx.reported,
                line,
                format!("move_drop_action_{}_{}", path.local.0, res_name),
                CheckError::new(
                    format!(
                        "cannot move a field out of `{res_name}` because it has its own drop action"
                    ),
                    span,
                )
                .with_fix("call `.clone()` instead"),
            );
            return;
        }
        check_move_local(ctx, path, p, pos, span, line);
        return;
    }
    match p.base {
        PlaceBase::Deref(id) => {
            let loc = &ctx.func.locals[id.0];
            let (msg, fix) = if loc.is_temp {
                (
                    "cannot move out of a borrowed `mut` reference".to_string(),
                    "call `.clone()`, `.take()`, or `mem.replace(...)` instead".to_string(),
                )
            } else {
                (
                    format!("cannot move out of borrowed `mut` reference `{}`", loc.name),
                    format!(
                        "call `{}.clone()`, `.take()`, or `mem.replace(...)` instead",
                        loc.name
                    ),
                )
            };
            push_unique(
                ctx.errors,
                ctx.reported,
                line,
                format!("move_deref_{}", id.0),
                CheckError::new(msg, span).with_fix(fix).with_check_fix(
                    crate::CheckFix::TakeOrReplace {
                        has_take: matches!(
                            p.ty,
                            MirType::List { .. } | MirType::String | MirType::Option(_)
                        ),
                    },
                ),
            );
        }
        PlaceBase::Local(id) => {
            let loc = &ctx.func.locals[id.0];
            let msg = if loc.is_temp {
                "cannot move out of a field or element of a temporary value".to_string()
            } else {
                format!("cannot move out of a field or element of `{}`", loc.name)
            };
            let mut err =
                CheckError::new(msg, span).with_fix("call `.clone()` or `.pop()` instead");
            if p.projections
                .iter()
                .any(|proj| matches!(proj, Projection::Index { .. }))
            {
                err = err.with_check_fix(crate::CheckFix::BorrowIndexElem);
            }
            push_unique(
                ctx.errors,
                ctx.reported,
                line,
                format!("move_proj_{}", id.0),
                err,
            );
        }
        PlaceBase::Global(gid) => {
            push_unique(
                ctx.errors,
                ctx.reported,
                line,
                format!("move_global_{}", gid.0),
                CheckError::new("cannot move out of a top-level global", span)
                    .with_fix("use `.get()`, `.load()`, or `.replace(...)`"),
            );
        }
    }
}

/// Refuses moving a field out when any struct along the chain has its own drop action
/// (`is_resource`), since leaving a zeroed field behind would break that drop action.
fn drop_action_struct_in_chain<'a>(mir: &'a MirModule, p: &Place) -> Option<&'a str> {
    for proj in &p.projections {
        if let Projection::Field { struct_id, .. } = proj
            && let Some(st) = mir.structs.get(struct_id.0)
            && st.is_resource
        {
            return Some(&st.name);
        }
    }
    None
}

fn check_move_local(
    ctx: &mut VerifyCtx<'_>,
    path: MovePath,
    p: &Place,
    pos: Pos,
    span: Span,
    line: u32,
) {
    let id = path.local;
    let loc = &ctx.func.locals[id.0];
    if loc.is_temp {
        return;
    }
    if let Some(loan) =
        find_conflicting_loan(ctx.mir, ctx.func, ctx.state, p, ctx.place_borrows, true)
    {
        let name = move_path_display(ctx.mir, ctx.func, &path);
        let holder_desc = describe_loan_holder(ctx.mir, ctx.func, loan);
        let err = CheckError::new(
            format!("cannot move `{name}` while it is borrowed by {holder_desc}"),
            span,
        )
        .with_secondary(loan.span, describe_loan_secondary(ctx.mir, ctx.func, loan));
        push_unique(
            ctx.errors,
            ctx.reported,
            line,
            format!("move_while_loaned_{name}"),
            with_loan_fix(ctx.mir, ctx.func, loan, &name, line, err),
        );
        return;
    }
    if loc.is_param && loc.mode != ParamMode::Own {
        let fix = if ctx.func.name == "format" && loc.name == "self" {
            if loc.ty == MirType::String {
                String::from("remove `own` to take a read-only view, or call `self.clone()`")
            } else {
                String::from("call `self.clone()` instead")
            }
        } else {
            format!(
                "mark the parameter `own {}` or call `{}.clone()`",
                loc.name, loc.name
            )
        };
        push_unique(
            ctx.errors,
            ctx.reported,
            line,
            format!("move_borrowed_param_{}", loc.name),
            CheckError::new(
                format!("cannot move out of borrowed parameter `{}`", loc.name),
                span,
            )
            .with_secondary(loc.decl_span, "parameter is borrowed (not `own`) here")
            .with_fix(fix),
        );
        return;
    }
    if loc.is_borrowed {
        push_unique(
            ctx.errors,
            ctx.reported,
            line,
            format!("move_borrowed_binding_{}", loc.name),
            CheckError::new(
                format!("cannot move out of borrowed binding `{}`", loc.name),
                span,
            )
            .with_secondary(loc.decl_span, "borrowed here")
            .with_fix(format!("call `{}.clone()` instead", loc.name)),
        );
        return;
    }
    if !ctx.allow_view_string_move
        && p.projections.is_empty()
        && loc.ty == MirType::String
        && local_is_read_string(ctx.func, id)
        && ctx.flow_info.is_some_and(|info| {
            info.origins
                .get(&id)
                .is_some_and(|orig| orig.is_view && !orig.may_own)
        })
    {
        push_unique(
            ctx.errors,
            ctx.reported,
            line,
            format!("move_read_string_{}", loc.name),
            CheckError::new(
                format!(
                    "cannot move read `string` `{}` (it borrows its source)",
                    loc.name
                ),
                span,
            )
            .with_secondary(loc.decl_span, "read here")
            .with_fix(format!("call `{}.clone()` instead", loc.name)),
        );
        return;
    }
    ctx.moved_in_stmt.insert(path.clone());
    ctx.state
        .moved
        .entry(path)
        .or_insert(MoveInfo { span, line, pos });
}

fn local_is_read_string(func: &MirFn, id: MirLocalId) -> bool {
    for bb in &func.blocks {
        for stmt in &bb.stmts {
            if let MirStmt::Assign { place, rvalue, .. } = stmt
                && place.projections.is_empty()
                && place.base == PlaceBase::Local(id)
                && matches!(rvalue.as_ref(), Rvalue::ReadString(_))
            {
                return true;
            }
        }
    }
    false
}

fn check_moved_access(
    ctx: &mut VerifyCtx<'_>,
    place: &Place,
    pos: Pos,
    span: Span,
    line: u32,
) -> bool {
    let Some(access) = MovePath::from_place_prefix(place) else {
        return false;
    };
    let conflict = ctx
        .state
        .moved
        .iter()
        .find(|(mp, _)| mp.overlaps(&access))
        .map(|(mp, &info)| (mp.clone(), info));
    let Some((moved_path, origin)) = conflict else {
        return false;
    };
    let same_stmt = ctx.moved_in_stmt.iter().any(|mp| mp.overlaps(&access));
    let moved_name = move_path_display(ctx.mir, ctx.func, &moved_path);
    if moved_path.fields.len() > access.fields.len() {
        let whole_name = move_path_display(ctx.mir, ctx.func, &access);
        report_use_of_partially_moved(
            ctx,
            &whole_name,
            &moved_name,
            span,
            line,
            pos,
            origin,
            same_stmt,
        );
    } else {
        report_use_after_move(ctx, &moved_name, span, line, pos, origin, same_stmt);
    }
    true
}

pub(super) fn check_place_access(
    ctx: &mut VerifyCtx<'_>,
    place: &Place,
    is_write: bool,
    pos: Pos,
    span: Span,
    line: u32,
) {
    if check_moved_access(ctx, place, pos, span, line) {
        return;
    }
    for proj in &place.projections {
        if let Projection::Index { index, .. } = proj
            && let Some(idx_p) = operand_place(index)
        {
            check_moved_access(ctx, idx_p, pos, span, line);
        }
    }
    check_loans_for_access(ctx, place, is_write, span, line);
}

fn check_place_len_access(ctx: &mut VerifyCtx<'_>, place: &Place, pos: Pos, span: Span, line: u32) {
    if check_moved_access(ctx, place, pos, span, line) {
        return;
    }
    let access_root = match place.base {
        PlaceBase::Local(id) | PlaceBase::Deref(id) => Some(id),
        PlaceBase::Global(_) => None,
    };
    for loan in ctx.state.loans.values() {
        if !loan.mutable || access_root == Some(loan.holder) {
            continue;
        }
        let is_element_loan = loan.target.base == place.base
            && loan.target.projections.len() > place.projections.len()
            && matches!(
                loan.target.projections.get(place.projections.len()),
                Some(Projection::Index { .. })
            );
        let is_slice_loan = loan.kind == LoanKind::View
            && loan.slice_range.is_some()
            && same_container_place(&loan.target, place);
        if is_element_loan || is_slice_loan {
            continue;
        }
        if matches!(places_overlap(ctx.func, &loan.target, place), Overlap::Same) {
            let target_name = place_display(ctx.mir, ctx.func, &loan.target);
            let holder_desc = describe_loan_holder(ctx.mir, ctx.func, loan);
            let err = CheckError::new(
                format!(
                    "cannot read `{target_name}` while it is mutably borrowed by {holder_desc}"
                ),
                span,
            )
            .with_secondary(loan.span, describe_loan_secondary(ctx.mir, ctx.func, loan));
            push_unique(
                ctx.errors,
                ctx.reported,
                line,
                format!("loan_conflict_{}_len", loan.loan_id),
                with_loan_fix(ctx.mir, ctx.func, loan, &target_name, line, err),
            );
        }
    }
}
