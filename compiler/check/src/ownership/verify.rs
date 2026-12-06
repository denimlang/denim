//! Per-statement ownership, move, and active-loan verification.

use std::collections::{HashMap, HashSet};

use proto_mir::{
    CheckFact, MirFn, MirLocalId, MirModule, MirPrintPart, MirStmt, MirType, Operand, ParamMode,
    Place, PlaceBase, Projection, Rvalue, Span,
};

use crate::{CheckError, push_unique};

use super::borrows::{
    Access, Overlap, check_call_aliasing_and_uses, check_pair_conflict, operand_place,
    places_overlap,
};
use super::diag::{
    check_loans_for_access, describe_loan_holder, describe_loan_secondary, find_conflicting_loan,
    loan_conflict_fix, place_display, report_moved_twice_in_call, report_use_after_move,
};
use super::{ActiveLoan, FlowState, MoveInfo, Pos, clear_moved_if_plain_local};

pub(super) struct VerifyCtx<'a> {
    pub mir: &'a MirModule,
    pub func: &'a MirFn,
    pub closure_mut_captures: &'a HashMap<MirLocalId, Vec<Place>>,
    pub place_borrows: &'a HashMap<MirLocalId, Vec<Place>>,
    pub state: &'a mut FlowState,
    pub moved_in_stmt: HashSet<MirLocalId>,
    pub stmt_is_call: bool,
    pub reported: &'a mut HashSet<(u32, String)>,
    pub errors: &'a mut Vec<CheckError>,
    pub chk08_out: &'a mut Vec<MirStmt>,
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
        } => {
            let param_modes = ctx
                .mir
                .functions
                .get(callee.0)
                .map(|f| f.param_modes.as_slice())
                .unwrap_or(&[]);
            check_call_aliasing_and_uses(ctx, args, arg_spans, param_modes, pos, span, line);
            if let Some(d) = dest {
                verify_call_dest(ctx, d, pos, span, line);
            }
        }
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
        MirStmt::ListPush { place, value, .. } => {
            check_place_access(ctx, place, true, pos, span, line);
            check_operand_use(ctx, value, pos, span, line);
        }
        MirStmt::ListClear { place, .. } | MirStmt::RefCow { place, .. } => {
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
        MirStmt::AtomicStore { place, value, .. } | MirStmt::LockSet { place, value, .. } => {
            check_place_access(ctx, place, false, pos, span, line);
            check_operand_use(ctx, value, pos, span, line);
        }
        MirStmt::LoanStart {
            loan_id,
            holder,
            target,
            mutable,
            kind,
            span: lspan,
            line: lline,
        } => {
            check_place_access(ctx, target, *mutable, pos, *lspan, *lline);
            ctx.state.loans.insert(
                *loan_id,
                ActiveLoan {
                    loan_id: *loan_id,
                    holder: *holder,
                    target: target.clone(),
                    mutable: *mutable,
                    kind: *kind,
                    span: *lspan,
                    line: *lline,
                },
            );
        }
        MirStmt::LoanEnd(id) => {
            ctx.state.loans.remove(id);
        }
        MirStmt::Check { fact, .. } => check_fact_uses(ctx, fact, pos, span, line),
        MirStmt::Print { parts } => {
            for part in parts {
                if let MirPrintPart::Value { operand, .. } = part {
                    check_operand_use(ctx, operand, pos, span, line);
                }
            }
        }
        MirStmt::ContextPush { value, .. } => check_operand_use(ctx, value, pos, span, line),
        MirStmt::ContextPop { .. } | MirStmt::LiveEnd { .. } | MirStmt::Drop { .. } => {}
    }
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
                | Rvalue::ReadPayload {
                    move_out: false,
                    ..
                }
        ) || (matches!(rvalue, Rvalue::Use(Operand::AddrOf(_)))
            && matches!(place.ty, MirType::Ptr(_)))
            || matches!(place.base, PlaceBase::Local(id) if ctx.func.locals[id.0].is_with_loan || ctx.func.locals[id.0].is_borrowed));

    if !is_loan_holder_init {
        check_rvalue_uses(ctx, rvalue, pos, span, line);
    }
    if let Rvalue::ListPop { place: lp, .. }
    | Rvalue::ListTryPush { place: lp, .. }
    | Rvalue::ListTryReserve { place: lp, .. } = rvalue
    {
        check_place_access(ctx, lp, true, pos, span, line);
    }
    verify_call_dest(ctx, place, pos, span, line);
}

fn verify_call_dest(ctx: &mut VerifyCtx<'_>, dest: &Place, pos: Pos, span: Span, line: u32) {
    if dest.projections.is_empty()
        && let PlaceBase::Local(id) = dest.base
    {
        if !ctx.func.locals[id.0].is_temp {
            check_loans_for_access(ctx, dest, true, span, line);
        }
        ctx.state.moved.remove(&id);
    } else {
        check_place_access(ctx, dest, true, pos, span, line);
    }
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
            if arg_place.projections.is_empty()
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
                        span,
                        line,
                    },
                    &Access {
                        arg_idx,
                        place: ap,
                        is_write: arg_is_write,
                        span,
                        line,
                    },
                );
            }
        }
    }
    if let Some(d) = dest {
        clear_moved_if_plain_local(ctx.state, d);
    }
}

fn check_rvalue_uses(ctx: &mut VerifyCtx<'_>, rv: &Rvalue, pos: Pos, span: Span, line: u32) {
    match rv {
        Rvalue::Use(op)
        | Rvalue::Unary { operand: op, .. }
        | Rvalue::Widen { operand: op, .. }
        | Rvalue::Convert { operand: op, .. }
        | Rvalue::OptionSome(op)
        | Rvalue::ResultErr(op)
        | Rvalue::ResultOk(Some(op))
        | Rvalue::RefNew { value: op, .. }
        | Rvalue::RefTryNew { value: op, .. }
        | Rvalue::AtomicNew { value: op, .. }
        | Rvalue::LockNew { value: op, .. }
        | Rvalue::LockReplace { value: op, .. }
        | Rvalue::ListTryPush { value: op, .. }
        | Rvalue::ListTryReserve { cap: op, .. }
        | Rvalue::AtomicAdd { delta: op, .. } => check_operand_use(ctx, op, pos, span, line),
        Rvalue::Binary { lhs, rhs, .. } | Rvalue::RefSame { lhs, rhs, .. } => {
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
        Rvalue::ArrayToView { place, .. }
        | Rvalue::ListToView { place, .. }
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
        | Rvalue::RefClone { place, .. }
        | Rvalue::RefGet { place, .. }
        | Rvalue::WeakNew { place, .. }
        | Rvalue::WeakUpgrade { place, .. }
        | Rvalue::WeakClone { place, .. }
        | Rvalue::AtomicLoad { place, .. }
        | Rvalue::LockGet { place, .. } => check_place_access(ctx, place, false, pos, span, line),
        Rvalue::CloneIn { place, alloc, .. } | Rvalue::TryCloneIn { place, alloc, .. } => {
            check_place_access(ctx, place, false, pos, span, line);
            check_operand_use(ctx, alloc, pos, span, line);
        }
        Rvalue::Slice {
            place, start, end, ..
        } => {
            check_place_access(ctx, place, false, pos, span, line);
            check_operand_use(ctx, start, pos, span, line);
            check_operand_use(ctx, end, pos, span, line);
        }
        Rvalue::StructLit { fields, .. } => {
            for (_, op) in fields {
                check_operand_use(ctx, op, pos, span, line);
            }
        }
        Rvalue::EnumLit { args, .. }
        | Rvalue::ArrayLit { elems: args, .. }
        | Rvalue::ListLit { elems: args, .. }
        | Rvalue::TryListLit { elems: args, .. }
        | Rvalue::StdIntrinsic { args, .. } => {
            for op in args {
                check_operand_use(ctx, op, pos, span, line);
            }
        }
        Rvalue::MakeClosure {
            is_own, captures, ..
        } => {
            for c in captures {
                if *is_own {
                    check_operand_use(ctx, &c.operand, pos, c.span, line);
                } else {
                    check_place_access(ctx, &c.outer_place, false, pos, c.span, line);
                }
            }
        }
        Rvalue::Format { .. } => {
            rv.visit_format_operands(|op| check_operand_use(ctx, op, pos, span, line))
        }
        Rvalue::ListPop { .. }
        | Rvalue::ArrayZero { .. }
        | Rvalue::ListZero { .. }
        | Rvalue::OptionNone
        | Rvalue::ResultOk(None) => {}
    }
}

fn check_fact_uses(ctx: &mut VerifyCtx<'_>, fact: &CheckFact, pos: Pos, span: Span, line: u32) {
    match fact {
        CheckFact::ArithNoOverflow { lhs, rhs, .. }
        | CheckFact::DivNoOverflow { lhs, rhs, .. }
        | CheckFact::ShlNoOverflow { lhs, rhs, .. }
        | CheckFact::NotEqual { lhs, rhs } => {
            check_operand_use(ctx, lhs, pos, span, line);
            check_operand_use(ctx, rhs, pos, span, line);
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
        | Operand::ConstBool(_)
        | Operand::ConstString(_)
        | Operand::ConstRef(_)
        | Operand::FnRef(_) => {}
    }
}

fn check_move_place(ctx: &mut VerifyCtx<'_>, p: &Place, pos: Pos, span: Span, line: u32) {
    if p.projections.is_empty()
        && let PlaceBase::Local(id) = p.base
        && !ctx.mir.is_copy_type(&p.ty)
        && ctx.moved_in_stmt.contains(&id)
    {
        report_moved_twice_in_call(ctx, &ctx.func.locals[id.0].name, span, line);
        return;
    }
    check_place_access(ctx, p, false, pos, span, line);
    if ctx.mir.is_copy_type(&p.ty) {
        return;
    }
    match p.base {
        PlaceBase::Local(id) if p.projections.is_empty() => {
            check_move_local(ctx, id, p, pos, span, line)
        }
        PlaceBase::Deref(id) => {
            let loc = &ctx.func.locals[id.0];
            let (msg, fix) = if loc.is_temp {
                (
                    "cannot move out of a borrowed `mut` reference".to_string(),
                    "call `.clone()` or use `.replace(...)` instead".to_string(),
                )
            } else {
                (
                    format!("cannot move out of borrowed `mut` reference `{}`", loc.name),
                    format!("call `{}.clone()` or use `.replace(...)` instead", loc.name),
                )
            };
            push_unique(
                ctx.errors,
                ctx.reported,
                line,
                format!("move_deref_{}", id.0),
                CheckError::new(msg, span).with_fix(fix),
            );
        }
        PlaceBase::Local(id) => {
            let loc = &ctx.func.locals[id.0];
            let msg = if loc.is_temp {
                "cannot move out of a field or element of a temporary value".to_string()
            } else {
                format!("cannot move out of a field or element of `{}`", loc.name)
            };
            push_unique(
                ctx.errors,
                ctx.reported,
                line,
                format!("move_proj_{}", id.0),
                CheckError::new(msg, span).with_fix("call `.clone()` or `.pop()` instead"),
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

fn check_move_local(
    ctx: &mut VerifyCtx<'_>,
    id: MirLocalId,
    p: &Place,
    pos: Pos,
    span: Span,
    line: u32,
) {
    let loc = &ctx.func.locals[id.0];
    if loc.is_temp {
        return;
    }
    if let Some(loan) = find_conflicting_loan(ctx.state, p, true) {
        let name = &loc.name;
        let holder_desc = describe_loan_holder(ctx.func, loan);
        let fix = loan_conflict_fix(ctx.func, loan, name, line);
        push_unique(
            ctx.errors,
            ctx.reported,
            line,
            format!("move_while_loaned_{name}"),
            CheckError::new(
                format!("cannot move `{name}` while it is borrowed by {holder_desc}"),
                span,
            )
            .with_secondary(loan.span, describe_loan_secondary(ctx.func, loan))
            .with_fix(fix),
        );
        return;
    }
    if loc.is_param && loc.mode != ParamMode::Own {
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
            .with_fix(format!(
                "mark the parameter `own {}` or call `{}.clone()`",
                loc.name, loc.name
            )),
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
    ctx.moved_in_stmt.insert(id);
    ctx.state
        .moved
        .entry(id)
        .or_insert(MoveInfo { span, line, pos });
}

pub(super) fn check_place_access(
    ctx: &mut VerifyCtx<'_>,
    place: &Place,
    is_write: bool,
    pos: Pos,
    span: Span,
    line: u32,
) {
    if let PlaceBase::Local(id) | PlaceBase::Deref(id) = place.base
        && let Some(&origin) = ctx.state.moved.get(&id)
    {
        report_use_after_move(
            ctx,
            &ctx.func.locals[id.0].name,
            span,
            line,
            pos,
            origin,
            ctx.moved_in_stmt.contains(&id),
        );
        return;
    }
    for proj in &place.projections {
        if let Projection::Index { index, .. } = proj
            && let Some(idx_p) = operand_place(index)
            && let PlaceBase::Local(id) | PlaceBase::Deref(id) = idx_p.base
            && let Some(&origin) = ctx.state.moved.get(&id)
        {
            report_use_after_move(
                ctx,
                &ctx.func.locals[id.0].name,
                span,
                line,
                pos,
                origin,
                ctx.moved_in_stmt.contains(&id),
            );
        }
    }
    check_loans_for_access(ctx, place, is_write, span, line);
}

/// Reading `.len` of a container conflicts only with whole-container mutable loans (`H-04`),
/// not element-level loans like `with mut p := xs[i]`.
fn check_place_len_access(ctx: &mut VerifyCtx<'_>, place: &Place, pos: Pos, span: Span, line: u32) {
    if let PlaceBase::Local(id) | PlaceBase::Deref(id) = place.base
        && let Some(&origin) = ctx.state.moved.get(&id)
    {
        report_use_after_move(
            ctx,
            &ctx.func.locals[id.0].name,
            span,
            line,
            pos,
            origin,
            ctx.moved_in_stmt.contains(&id),
        );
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
        if is_element_loan {
            continue;
        }
        if matches!(places_overlap(ctx.func, &loan.target, place), Overlap::Same) {
            let target_name = place_display(ctx.mir, ctx.func, &loan.target);
            let holder_desc = describe_loan_holder(ctx.func, loan);
            let fix = loan_conflict_fix(ctx.func, loan, &target_name, line);
            push_unique(
                ctx.errors,
                ctx.reported,
                line,
                format!("loan_conflict_{}_len", loan.loan_id),
                CheckError::new(
                    format!(
                        "cannot read `{target_name}` while it is mutably borrowed by {holder_desc}"
                    ),
                    span,
                )
                .with_secondary(loan.span, describe_loan_secondary(ctx.func, loan))
                .with_fix(fix),
            );
        }
    }
}
