//! Checks that views passed to calls and closures do not escape through what the callee stores or returns.

use std::collections::HashSet;

use denim_mir::{
    FnId, MirFn, MirLocalId, MirModule, MirStmt, MirType, Operand, ParamMode, Place, PlaceBase,
    Span,
};

use super::origin::{
    ClosureRefInfo, FnTarget, Origin, ScopeCause, closure_env_borrow, concept_result_origin,
    cur_alloc_origin, extract_fn_targets, indirect_result_origin, is_fn_type, is_owned_slot_place,
    mut_arg_places, needs_slot_borrow, operand_origin, owns_nothing, passed_callback_origin,
    pointed_elsewhere, root_local_of_place, strip_ptr, write_dest_depth_with_origins,
};
use super::origin::{concept_raw_write_origin, type_contains_raw_ptr, type_contains_view_ptr};
use super::summary::{
    CallSubst, FnEscapeSummary, FnInvokeSummary, WriteTarget, call_arg_origins,
    closure_capture_origins, held_written_elsewhere, opaque_stored_worst_case, substitute_invoke,
    substitute_origin, substitute_write_origin,
};
use super::{
    EscapeSite, IndirectCall, ViewCheckCtx, push_view_slot_error, report_scope_escape, value_ty,
};
use crate::{CheckError, CheckFix, effective_span, line_of_offset, push_unique};

#[derive(Clone, Copy)]
pub(super) enum CallEscapeKind<'a> {
    Assign(&'a Place),
    MutArg(&'a Place),
    MixedArg(&'a Place),
    ClosureCapture(&'a Place),
    SharedLock,
    OpaqueFn,
    CalleeOuter,
}

#[derive(Clone)]
struct CallerInvoke {
    alloc_origin: Origin,
    arg_origins: Vec<Origin>,
    arg_borrow_origins: Vec<Origin>,
    arg_slot_borrow_origins: Vec<Origin>,
    mut_targets: Vec<Vec<CallerMutTarget>>,
    span: Span,
    line: u32,
}

#[derive(Clone)]
enum CallerMutTarget {
    Through(Place),
    Place(Place),
    Shared,
    OwnedSlot,
    CalleeOuter,
}

pub(super) fn check_stmt_call_escapes(
    ctx: &mut ViewCheckCtx<'_>,
    stmt: &MirStmt,
    cur_arena: Option<MirLocalId>,
    cur_line: &mut u32,
) {
    match stmt {
        MirStmt::Call {
            dest,
            callee,
            args,
            arg_spans,
            span: stmt_span,
            line,
            ..
        } => {
            if *line > 0 {
                *cur_line = *line;
            }
            let Some(cf) = ctx.mir.functions.get(callee.0) else {
                return;
            };
            let span = effective_span(ctx.source, *stmt_span, *cur_line);
            check_own_borrowing_closure_args(
                ctx,
                Some(cf.name.as_str()),
                args,
                &cf.param_modes,
                span,
                *cur_line,
            );
            check_type_param_entry_args(ctx, cf, args, arg_spans, span, *cur_line);
            check_type_param_closure_args(ctx, cf, args, arg_spans, span, *cur_line);
            check_type_param_fn_args(ctx, cf, args, arg_spans, span, *cur_line);
            check_direct_call_summary(
                ctx,
                dest.as_ref(),
                *callee,
                args,
                cur_arena,
                span,
                *cur_line,
            );
        }
        MirStmt::CallIndirect {
            dest,
            callee,
            args,
            arg_modes,
            span: stmt_span,
            line,
            ..
        } => {
            if *line > 0 {
                *cur_line = *line;
            }
            let span = effective_span(ctx.source, *stmt_span, *cur_line);
            check_own_borrowing_closure_args(ctx, None, args, arg_modes, span, *cur_line);
            let call = IndirectCall {
                dest: dest.as_ref(),
                callee,
                args,
                arg_modes,
            };
            check_indirect_call_summary(ctx, &call, cur_arena, span, *cur_line);
        }
        MirStmt::ConceptCall {
            dest,
            args,
            arg_modes,
            span: stmt_span,
            line,
            ..
        } => {
            if *line > 0 {
                *cur_line = *line;
            }
            let span = effective_span(ctx.source, *stmt_span, *cur_line);
            check_own_borrowing_closure_args(ctx, None, args, arg_modes, span, *cur_line);
            check_concept_call_summary(
                ctx,
                dest.as_ref(),
                args,
                arg_modes,
                cur_arena,
                span,
                *cur_line,
            );
        }
        _ => {}
    }
}

fn check_type_param_entry_args(
    ctx: &mut ViewCheckCtx<'_>,
    cf: &MirFn,
    args: &[Operand],
    arg_spans: &[Span],
    call_span: Span,
    line: u32,
) {
    for (i, arg) in args.iter().enumerate() {
        if !cf.param_enters_type_param.get(i).copied().unwrap_or(false) {
            continue;
        }
        if super::borrows_for_type_param(ctx, arg) {
            let arg_span = arg_spans
                .get(i)
                .copied()
                .filter(|s| s.end > s.start)
                .unwrap_or(call_span);
            let arg_line = line_of_offset(ctx.source, arg_span.start).max(line);
            super::report_borrow_into_type_param(ctx, arg_span, arg_line);
        }
    }
}

fn is_bare_type_param(ty: &MirType) -> bool {
    match super::strip_ptr(ty) {
        MirType::TypeParam { .. } => true,
        MirType::Option(inner) => is_bare_type_param(inner),
        MirType::List { elem } | MirType::View { elem } | MirType::Array { elem, .. } => {
            is_bare_type_param(elem)
        }
        _ => false,
    }
}

fn is_lent_alloc_value(ctx: &ViewCheckCtx<'_>, arg: &Operand) -> bool {
    ctx.mir.holds_cap(&value_ty(arg)) && operand_origin(ctx.mir, ctx.func, arg, ctx.info).lent
}

fn check_type_param_closure_args(
    ctx: &mut ViewCheckCtx<'_>,
    cf: &MirFn,
    args: &[Operand],
    arg_spans: &[Span],
    call_span: Span,
    line: u32,
) {
    let Some(template) = generic_template(ctx.mir, cf) else {
        return;
    };
    for (i, arg) in args.iter().enumerate() {
        let Some(param) = template.params.get(i) else {
            continue;
        };
        let param_ty = &template.locals[param.0].ty;
        if is_bare_type_param(param_ty) && is_lent_alloc_value(ctx, arg) {
            let arg_span = arg_spans
                .get(i)
                .copied()
                .filter(|s| s.end > s.start)
                .unwrap_or(call_span);
            let arg_line = line_of_offset(ctx.source, arg_span.start).max(line);
            super::report_borrow_into_type_param(ctx, arg_span, arg_line);
        }
        let takes_a_t = param_ty.contains_type_param() && !is_fn_or_fn_pointer(param_ty);
        if !takes_a_t
            || cf.param_modes.get(i) == Some(&ParamMode::Own)
            || !is_fn_or_fn_pointer(&value_ty(arg))
            || !operand_origin(ctx.mir, ctx.func, arg, ctx.info).is_view
        {
            continue;
        }
        let arg_span = arg_spans
            .get(i)
            .copied()
            .filter(|s| s.end > s.start)
            .unwrap_or(call_span);
        let arg_line = line_of_offset(ctx.source, arg_span.start).max(line);
        push_unique(
            ctx.errors,
            ctx.reported,
            arg_line,
            "borrowing_closure_into_type_param".to_string(),
            CheckError::new(
                "a borrowing closure cannot enter a type parameter",
                arg_span,
            )
            .with_fix("write `own (...) => ...` to move its captures"),
        );
    }
}

fn is_fn_or_fn_pointer(ty: &MirType) -> bool {
    match ty {
        MirType::Ptr(inner) | MirType::ViewPtr { inner, .. } => is_fn_or_fn_pointer(inner),
        other => is_fn_type(other),
    }
}

fn generic_template<'a>(mir: &'a MirModule, cf: &'a MirFn) -> Option<&'a MirFn> {
    match &cf.instantiated_from {
        Some(inst) => Some(&mir.functions[inst.template_fn.0]),
        None => cf.is_generic_template.then_some(cf),
    }
}

fn check_type_param_fn_args(
    ctx: &mut ViewCheckCtx<'_>,
    cf: &MirFn,
    args: &[Operand],
    arg_spans: &[Span],
    call_span: Span,
    line: u32,
) {
    let Some(template) = generic_template(ctx.mir, cf) else {
        return;
    };
    for (i, arg) in args.iter().enumerate() {
        let Some(param) = template.params.get(i) else {
            continue;
        };
        let MirType::Fn { ret, .. } = strip_ptr(&template.locals[param.0].ty) else {
            continue;
        };
        if !ctx.mir.holds_type_param_without_view(ret) || fn_arg_returns_owned(ctx, arg) {
            continue;
        }
        let arg_span = arg_spans
            .get(i)
            .copied()
            .filter(|s| s.end > s.start)
            .unwrap_or(call_span);
        let arg_line = line_of_offset(ctx.source, arg_span.start).max(line);
        push_unique(
            ctx.errors,
            ctx.reported,
            arg_line,
            "borrowing_fn_into_type_param".to_string(),
            CheckError::new(
                "this function's result enters a type parameter, so it cannot borrow",
                arg_span,
            )
            .with_fix("return an owned value, adding `.clone()` where it borrows"),
        );
    }
}

fn fn_arg_returns_owned(ctx: &ViewCheckCtx<'_>, arg: &Operand) -> bool {
    if let MirType::Fn { ret, .. } = strip_ptr(&value_ty(arg))
        && ctx.mir.holds_type_param_without_view(ret)
    {
        return true;
    }
    let (targets, is_opaque) = extract_fn_targets(arg, ctx.info);
    if is_opaque || targets.is_empty() {
        return false;
    }
    targets.iter().all(|target| {
        let fid = match target {
            FnTarget::DirectFn(fid) => *fid,
            FnTarget::Closure(cr) => cr.fn_id,
            FnTarget::Param(_) | FnTarget::ClosureParam(_) => return false,
        };
        let marked = ctx
            .mir
            .functions
            .get(fid.0)
            .is_some_and(|f| f.returns_type_param);
        marked
            || ctx
                .summaries
                .get(fid.0)
                .is_some_and(|sum| !sum.ret_origin.is_view)
    })
}

fn check_concept_call_summary(
    ctx: &mut ViewCheckCtx<'_>,
    dest: Option<&Place>,
    args: &[Operand],
    arg_modes: &[ParamMode],
    cur_arena: Option<MirLocalId>,
    span: Span,
    line: u32,
) {
    let arg_origins = call_arg_origins(ctx.mir, ctx.func, args, ctx.info);
    let ctx_alloc = cur_alloc_origin(ctx.func, cur_arena, span);
    let worst = opaque_stored_worst_case(ctx.mir, &arg_origins.vals, &arg_origins.tys, &ctx_alloc);
    if let Some(d) = dest
        && !is_unprojected_temp(ctx.func, d)
        && !owns_nothing(ctx.mir, &d.ty)
    {
        let ret_orig = concept_result_origin(ctx.mir, &d.ty, &arg_origins, arg_modes, &worst);
        check_call_dest_write(ctx, d, &ret_orig, span, line);
    }
    for (i, (arg, &mode)) in args.iter().zip(arg_modes).enumerate() {
        if mode == ParamMode::Mut
            && let Operand::AddrOf(ap) | Operand::Copy(ap) | Operand::Move(ap) = arg
            && !owns_nothing(ctx.mir, &ap.ty)
        {
            let mut mw = worst.clone();
            if !matches!(ap.ty, MirType::TypeParam { .. }) {
                for (j, ((ab, (asb, aty)), &amode)) in arg_origins
                    .borrows
                    .iter()
                    .zip(arg_origins.slot_borrows.iter().zip(&arg_origins.tys))
                    .zip(arg_modes)
                    .enumerate()
                {
                    if j != i && amode != ParamMode::Own {
                        mw = mw.join(ab);
                        if needs_slot_borrow(ctx.mir, &ap.ty, aty) {
                            mw = mw.join(asb);
                        }
                    }
                }
            }
            let dest_depth = arg_write_depth(ctx, ap, true, &mw);
            if dest_depth < mw.max_scope {
                report_call_origin_escape(
                    ctx,
                    CallEscapeKind::MutArg(ap),
                    &mw,
                    dest_depth,
                    span,
                    line,
                );
            }
        } else if let Operand::AddrOf(ap) | Operand::Copy(ap) | Operand::Move(ap) = arg
            && let Some(stored) = concept_raw_write_origin(
                ctx.mir,
                ctx.func,
                ctx.info,
                (args, i),
                &arg_origins,
                arg_modes,
                &ctx_alloc,
            )
        {
            let dest_depth = super::raw_write_depth(ctx, ap, true);
            if dest_depth < stored.max_scope {
                report_call_origin_escape(
                    ctx,
                    CallEscapeKind::MutArg(ap),
                    &stored,
                    dest_depth,
                    span,
                    line,
                );
            }
        }
    }
}

pub(super) fn check_writer_fmt_summary(
    ctx: &mut ViewCheckCtx<'_>,
    receiver: &Operand,
    write_fn: FnId,
    cur_arena: Option<MirLocalId>,
    span: Span,
    line: u32,
) {
    let (Some(cf), Some(csum)) = (
        ctx.mir.functions.get(write_fn.0),
        ctx.summaries.get(write_fn.0),
    ) else {
        return;
    };
    let mut arg_origins =
        call_arg_origins(ctx.mir, ctx.func, std::slice::from_ref(receiver), ctx.info);
    let chunk_orig = Origin {
        sources: std::collections::BTreeSet::new(),
        max_scope: u32::MAX,
        cause: Some(ScopeCause::CalleeLocal {
            callee_id: write_fn,
            invoke_span: span,
            is_arena: false,
        }),
        is_view: true,
        may_own: false,
        min_sink: None,
        lent: false,
    };
    arg_origins.vals.push(chunk_orig.clone());
    arg_origins.borrows.push(chunk_orig.clone());
    arg_origins.slot_borrows.push(chunk_orig);
    let ctx_alloc = cur_alloc_origin(ctx.func, cur_arena, span);
    let subst = CallSubst::direct(
        &arg_origins.vals,
        &arg_origins.borrows,
        &arg_origins.slot_borrows,
        &cf.param_modes,
        &ctx_alloc,
    );
    check_direct_call_mut_and_shared(
        ctx,
        csum,
        std::slice::from_ref(receiver),
        &subst,
        span,
        line,
    );
}

fn check_direct_call_summary(
    ctx: &mut ViewCheckCtx<'_>,
    dest: Option<&Place>,
    callee: FnId,
    args: &[Operand],
    cur_arena: Option<MirLocalId>,
    span: Span,
    line: u32,
) {
    let (Some(cf), Some(csum)) = (ctx.mir.functions.get(callee.0), ctx.summaries.get(callee.0))
    else {
        return;
    };
    let arg_origins = call_arg_origins(ctx.mir, ctx.func, args, ctx.info);
    let ctx_alloc = cur_alloc_origin(ctx.func, cur_arena, span);
    let subst = CallSubst::direct(
        &arg_origins.vals,
        &arg_origins.borrows,
        &arg_origins.slot_borrows,
        &cf.param_modes,
        &ctx_alloc,
    );

    check_summary_view_forbidden_params(
        ctx,
        Some(cf.name.as_str()),
        csum,
        &arg_origins.vals,
        span,
        line,
    );

    if let Some(d) = dest
        && !is_unprojected_temp(ctx.func, d)
        && !owns_nothing(ctx.mir, &d.ty)
    {
        let ret_orig = substitute_origin(&csum.ret_origin, &subst);
        check_call_dest_write(ctx, d, &ret_orig, span, line);
    }

    check_direct_call_mut_and_shared(ctx, csum, args, &subst, span, line);

    for (k, inv_opt) in csum.fn_invoke_origins.iter().enumerate() {
        let Some(inv) = inv_opt else { continue };
        let Some(cb_arg) = args.get(k) else { continue };
        let caller_inv = build_caller_invoke(inv, &subst, span, line, |t, out| match t {
            WriteTarget::Shared => out.push(CallerMutTarget::Shared),
            WriteTarget::OwnedSlot => out.push(CallerMutTarget::OwnedSlot),
            WriteTarget::CalleeOuter => out.push(CallerMutTarget::CalleeOuter),
            WriteTarget::MutParam(j) => {
                if let Some(Operand::AddrOf(ap) | Operand::Copy(ap) | Operand::Move(ap)) =
                    args.get(j)
                {
                    out.push(CallerMutTarget::Place(ap.clone()));
                }
            }
            WriteTarget::ThroughParam(j) => {
                if let Some(Operand::AddrOf(ap) | Operand::Copy(ap) | Operand::Move(ap)) =
                    args.get(j)
                {
                    out.push(CallerMutTarget::Through(ap.clone()));
                }
            }
            WriteTarget::Capture(_) | WriteTarget::ThroughCapture(_) => {}
        });
        let mut visited = HashSet::new();
        check_fn_invoke_escapes(ctx, cb_arg, &caller_inv, None, &mut visited);
    }
}

fn arg_write_depth(ctx: &ViewCheckCtx<'_>, ap: &Place, through: bool, written: &Origin) -> u32 {
    let mut dest_depth =
        write_dest_depth_with_origins(ctx.func, ap, &ctx.info.loan_roots, &ctx.info.origins);
    let inner_ty = strip_ptr(&ap.ty);
    let raw_depth = if through {
        super::raw_write_depth(ctx, ap, true)
    } else {
        u32::MAX
    };
    let points_at_known = type_contains_raw_ptr(ctx.mir, inner_ty)
        && !type_contains_view_ptr(ctx.mir, inner_ty)
        && ctx.info.raw.knows_memory(ap, &ctx.info.loan_roots);
    if ctx.mir.contains_mut_ptr(inner_ty) && !points_at_known {
        let base_sink = match ap.base {
            PlaceBase::Local(id) | PlaceBase::Deref(id) => match ctx.info.origins.get(&id) {
                Some(_) if made_in_arena(ctx, id, inner_ty, written) => u32::MAX,
                o => o.and_then(|o| o.min_sink).unwrap_or(0),
            },
            PlaceBase::Global(_) => 0,
        };
        dest_depth = dest_depth.min(base_sink);
    }
    if type_contains_raw_ptr(ctx.mir, inner_ty)
        && let PlaceBase::Local(id) | PlaceBase::Deref(id) = ap.base
        && linked_to_older_arena(ctx, id, written)
    {
        dest_depth = 0;
    }
    dest_depth.min(raw_depth)
}

fn made_in_arena(
    ctx: &ViewCheckCtx<'_>,
    local: MirLocalId,
    ty: &MirType,
    written: &Origin,
) -> bool {
    let Some(ScopeCause::Arena { holder, .. }) = written.cause else {
        return false;
    };
    if type_contains_view_ptr(ctx.mir, ty) {
        return false;
    }
    let lives_long_enough = |id: &MirLocalId| {
        ctx.info.origins.get(id).is_some_and(|o| {
            matches!(o.cause, Some(ScopeCause::Arena { .. }))
                && o.sources.is_empty()
                && o.max_scope >= written.max_scope
        })
    };
    let same_arena = ctx.info.origins.get(&local).is_some_and(
        |o| matches!(o.cause, Some(ScopeCause::Arena { holder: h, .. }) if h == holder),
    );
    same_arena
        && lives_long_enough(&local)
        && ctx
            .info
            .raw
            .reached_from(local)
            .iter()
            .all(lives_long_enough)
}

fn linked_to_older_arena(ctx: &ViewCheckCtx<'_>, local: MirLocalId, written: &Origin) -> bool {
    if !matches!(written.cause, Some(ScopeCause::Arena { .. })) {
        return false;
    }
    ctx.info.raw.reached_from(local).iter().any(|id| {
        ctx.info.origins.get(id).is_some_and(|o| {
            matches!(o.cause, Some(ScopeCause::Arena { .. })) && o.max_scope < written.max_scope
        })
    })
}

fn check_held_written_elsewhere(
    ctx: &mut ViewCheckCtx<'_>,
    csum: &FnEscapeSummary,
    args: &[Operand],
    subst: &CallSubst<'_>,
    span: Span,
    line: u32,
) {
    for (k, mo) in csum.mut_write_origins.iter().enumerate() {
        let Some(Operand::AddrOf(ap) | Operand::Copy(ap) | Operand::Move(ap)) = args.get(k) else {
            continue;
        };
        if !csum.held_through[k] {
            continue;
        }
        let Some(held) = held_written_elsewhere(mo, subst, k) else {
            continue;
        };
        for target in pointed_elsewhere(ctx.mir, ctx.func, ap, ctx.info) {
            let dest_depth = ctx.func.locals[target.0].decl_depth;
            if dest_depth < held.max_scope {
                report_call_origin_escape(
                    ctx,
                    CallEscapeKind::MutArg(ap),
                    &held,
                    dest_depth,
                    span,
                    line,
                );
            }
        }
    }
}

fn is_container_of_this_block(ctx: &ViewCheckCtx<'_>, place: &Place, written: &Origin) -> bool {
    let Some(ScopeCause::Arena { holder, .. }) = written.cause else {
        return false;
    };
    let Some(root) = root_local_of_place(place, &ctx.info.loan_roots) else {
        return false;
    };
    let local = &ctx.func.locals[root.0];
    !local.is_temp
        && matches!(local.ty, MirType::Struct(_) | MirType::Enum(_))
        && type_contains_raw_ptr(ctx.mir, &place.ty)
        && local.decl_depth >= ctx.func.locals[holder.0].decl_depth
}

fn check_direct_call_mut_and_shared(
    ctx: &mut ViewCheckCtx<'_>,
    csum: &FnEscapeSummary,
    args: &[Operand],
    subst: &CallSubst<'_>,
    span: Span,
    line: u32,
) {
    for (k, mo) in csum.mut_write_origins.iter().enumerate() {
        if *mo == Origin::empty() {
            continue;
        }
        let Some(Operand::AddrOf(ap) | Operand::Copy(ap) | Operand::Move(ap)) = args.get(k) else {
            continue;
        };
        let written = substitute_write_origin(mo, subst, k);
        if written.is_view && is_owned_slot_place(ctx.func, ap, &ctx.info.owned_slot_locals) {
            report_view_in_owned_slot(ctx, span, line);
        }
        let through = csum.writes_through_params[k] || !type_contains_raw_ptr(ctx.mir, &ap.ty);
        let dest_depth = arg_write_depth(ctx, ap, through, &written);
        if dest_depth < written.max_scope {
            let kind = if is_container_of_this_block(ctx, ap, &written) {
                CallEscapeKind::MixedArg(ap)
            } else {
                CallEscapeKind::MutArg(ap)
            };
            report_call_origin_escape(ctx, kind, &written, dest_depth, span, line);
        }
    }

    check_held_written_elsewhere(ctx, csum, args, subst, span, line);

    if csum.shared_write_origin != Origin::empty() {
        let shared = substitute_origin(&csum.shared_write_origin, subst);
        if shared.max_scope > 0 {
            report_call_origin_escape(ctx, CallEscapeKind::SharedLock, &shared, 0, span, line);
        }
    }
}

fn check_generic_closure_param_mut_args(
    ctx: &mut ViewCheckCtx<'_>,
    call: &IndirectCall<'_>,
    arg_origins: &super::summary::CallArgOrigins,
    ctx_alloc: &Origin,
    span: Span,
    line: u32,
) {
    let mut worst =
        opaque_stored_worst_case(ctx.mir, &arg_origins.vals, &arg_origins.tys, ctx_alloc);
    worst = worst.join(&operand_origin(ctx.mir, ctx.func, call.callee, ctx.info));
    for (i, (arg, &mode)) in call.args.iter().zip(call.arg_modes).enumerate() {
        if mode == ParamMode::Mut
            && let Operand::AddrOf(ap) | Operand::Copy(ap) | Operand::Move(ap) = arg
            && !owns_nothing(ctx.mir, &ap.ty)
        {
            let mut mw = worst.clone();
            for (j, ((ab, (asb, aty)), &amode)) in arg_origins
                .borrows
                .iter()
                .zip(arg_origins.slot_borrows.iter().zip(&arg_origins.tys))
                .zip(call.arg_modes)
                .enumerate()
            {
                if j != i && amode != ParamMode::Own {
                    mw = mw.join(ab);
                    if needs_slot_borrow(ctx.mir, &ap.ty, aty) {
                        mw = mw.join(asb);
                    }
                }
            }
            let dest_depth = arg_write_depth(ctx, ap, true, &mw);
            if dest_depth < mw.max_scope {
                report_call_origin_escape(
                    ctx,
                    CallEscapeKind::MutArg(ap),
                    &mw,
                    dest_depth,
                    span,
                    line,
                );
            }
        }
    }
}

fn check_indirect_call_summary(
    ctx: &mut ViewCheckCtx<'_>,
    call: &IndirectCall<'_>,
    cur_arena: Option<MirLocalId>,
    span: Span,
    line: u32,
) {
    let arg_origins = call_arg_origins(ctx.mir, ctx.func, call.args, ctx.info);
    let ctx_alloc = cur_alloc_origin(ctx.func, cur_arena, span);
    let (targets, is_opaque_stored) = extract_fn_targets(call.callee, ctx.info);
    if is_opaque_stored || targets.is_empty() {
        for (ao, &mode) in arg_origins.vals.iter().zip(call.arg_modes.iter()) {
            if mode == ParamMode::Own && ao.is_view {
                report_view_in_owned_slot_param(ctx, None, span, line);
            }
        }
    }
    if let Some(d) = call.dest
        && !is_unprojected_temp(ctx.func, d)
        && !owns_nothing(ctx.mir, &d.ty)
    {
        let ret_acc = indirect_result_origin(
            ctx.mir,
            ctx.func,
            ctx.summaries,
            call,
            &arg_origins,
            &ctx_alloc,
            ctx.info,
        );
        check_call_dest_write(ctx, d, &ret_acc, span, line);
    }

    if ctx.func.is_generic_template
        && targets
            .iter()
            .any(|t| matches!(t, FnTarget::Param(_) | FnTarget::ClosureParam(_)))
    {
        check_generic_closure_param_mut_args(ctx, call, &arg_origins, &ctx_alloc, span, line);
    }

    let mut_targets = mut_arg_places(ctx.mir, call.args, call.arg_modes)
        .into_iter()
        .map(|places| places.into_iter().map(CallerMutTarget::Place).collect())
        .collect();
    let caller_inv = CallerInvoke {
        alloc_origin: ctx_alloc,
        arg_origins: arg_origins.vals,
        arg_borrow_origins: arg_origins.borrows,
        arg_slot_borrow_origins: arg_origins.slot_borrows,
        mut_targets,
        span,
        line,
    };
    let mut visited = HashSet::new();
    check_fn_invoke_escapes(ctx, call.callee, &caller_inv, Some(call.args), &mut visited);
}

fn check_fn_invoke_escapes(
    ctx: &mut ViewCheckCtx<'_>,
    cb_op: &Operand,
    inv: &CallerInvoke,
    args: Option<&[Operand]>,
    visited: &mut HashSet<FnId>,
) {
    let (targets, is_opaque_stored) = extract_fn_targets(cb_op, ctx.info);
    let callee_place = match cb_op {
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => Some(p),
        _ => None,
    };

    for target in &targets {
        match target {
            FnTarget::DirectFn(cid) => {
                if visited.insert(*cid) {
                    check_concrete_fn_invoke(ctx, *cid, None, None, inv, args, visited);
                    visited.remove(cid);
                }
            }
            FnTarget::Closure(cr) => {
                if visited.insert(cr.fn_id) {
                    check_concrete_fn_invoke(
                        ctx,
                        cr.fn_id,
                        Some(cr),
                        callee_place,
                        inv,
                        args,
                        visited,
                    );
                    visited.remove(&cr.fn_id);
                }
            }
            FnTarget::Param(_) | FnTarget::ClosureParam(_) => {}
        }
    }

    if is_opaque_stored || targets.is_empty() {
        let may_keep = ctx.keeping_fns.may_call(ctx.func, cb_op);
        let (mir, func, info) = (ctx.mir, ctx.func, ctx.info);
        check_unknown_fn_invoke(ctx, inv, may_keep, |ty| {
            closure_env_borrow(mir, func, cb_op, ty, info)
        });
    }
}

fn check_unknown_fn_invoke(
    ctx: &mut ViewCheckCtx<'_>,
    inv: &CallerInvoke,
    may_keep: bool,
    callee: impl Fn(&MirType) -> Origin,
) {
    let mut worst_owned = inv.alloc_origin.clone();
    let mut worst_slot = inv.alloc_origin.clone();
    for ao in &inv.arg_origins {
        worst_slot = worst_slot.join(ao);
        if !ao.is_view {
            worst_owned = worst_owned.join(ao);
        }
    }
    for asb in &inv.arg_slot_borrow_origins {
        worst_slot = worst_slot.join(asb);
    }
    if worst_owned.max_scope > 0 && may_keep {
        report_call_origin_escape(
            ctx,
            CallEscapeKind::OpaqueFn,
            &worst_owned,
            0,
            inv.span,
            inv.line,
        );
    }
    for t in inv.mut_targets.iter().flatten() {
        let written = match t {
            CallerMutTarget::Place(ap) if ctx.mir.ty_may_borrow(&ap.ty) => {
                worst_slot.join(&callee(&ap.ty))
            }
            _ => worst_owned.clone(),
        };
        check_caller_mut_targets(
            ctx,
            std::slice::from_ref(t),
            true,
            &written,
            inv.span,
            inv.line,
        );
    }
}

fn check_concrete_fn_invoke(
    ctx: &mut ViewCheckCtx<'_>,
    cid: FnId,
    cr: Option<&ClosureRefInfo>,
    callee_place: Option<&Place>,
    inv: &CallerInvoke,
    args: Option<&[Operand]>,
    visited: &mut HashSet<FnId>,
) {
    let (Some(cf), Some(csum)) = (ctx.mir.functions.get(cid.0), ctx.summaries.get(cid.0)) else {
        return;
    };
    let (cap_vals, cap_borrows) = match cr {
        Some(c) => closure_capture_origins(ctx.mir, ctx.func, c, callee_place, ctx.info),
        None => (Vec::new(), Vec::new()),
    };
    let subst = CallSubst {
        arg_vals: &inv.arg_origins,
        arg_borrows: &inv.arg_borrow_origins,
        arg_slot_borrows: &inv.arg_slot_borrow_origins,
        param_modes: &cf.param_modes,
        cap_vals: &cap_vals,
        cap_borrows: &cap_borrows,
        ctx_alloc: &inv.alloc_origin,
    };

    check_summary_view_forbidden_params(
        ctx,
        Some(cf.name.as_str()),
        csum,
        &inv.arg_origins,
        inv.span,
        inv.line,
    );

    if let Some(c) = cr {
        check_closure_capture_writes_and_invokes(ctx, c, callee_place, csum, &subst, inv, visited);
    }

    for (k, param_inv) in csum.fn_invoke_origins.iter().enumerate() {
        let Some(param_inv) = param_inv else { continue };
        let next_inv = build_nested_invoke(param_inv, &subst, inv, cr, callee_place);
        if let Some(args) = args {
            if let Some(callback) = args.get(k) {
                check_fn_invoke_escapes(ctx, callback, &next_inv, None, visited);
            }
        } else {
            let callback = passed_callback_origin(&inv.arg_origins, &inv.arg_borrow_origins, k);
            check_unknown_fn_invoke(ctx, &next_inv, true, |_| callback.clone());
        }
    }

    for (m, mo) in csum.mut_write_origins.iter().enumerate() {
        if *mo == Origin::empty() {
            continue;
        }
        let written = substitute_origin(mo, &subst);
        if let Some(targets_for_arg) = inv.mut_targets.get(m) {
            let through = csum.writes_through_params[m]
                || cf
                    .params
                    .get(m)
                    .is_some_and(|p| !type_contains_raw_ptr(ctx.mir, &cf.locals[p.0].ty));
            check_caller_mut_targets(ctx, targets_for_arg, through, &written, inv.span, inv.line);
        }
    }

    if csum.shared_write_origin != Origin::empty() {
        let shared = substitute_origin(&csum.shared_write_origin, &subst);
        if shared.max_scope > 0 {
            report_call_origin_escape(
                ctx,
                CallEscapeKind::SharedLock,
                &shared,
                0,
                inv.span,
                inv.line,
            );
        }
    }
}

fn check_closure_capture_writes_and_invokes(
    ctx: &mut ViewCheckCtx<'_>,
    c: &ClosureRefInfo,
    callee_place: Option<&Place>,
    csum: &FnEscapeSummary,
    subst: &CallSubst<'_>,
    inv: &CallerInvoke,
    visited: &mut HashSet<FnId>,
) {
    for (a, co) in csum.capture_write_origins.iter().enumerate() {
        if *co == Origin::empty() {
            continue;
        }
        let written = substitute_origin(co, subst);
        if written.is_view
            && (c.is_own
                || c.capture_places
                    .get(a)
                    .is_some_and(|p| is_owned_slot_place(ctx.func, p, &ctx.info.owned_slot_locals)))
        {
            report_view_in_owned_slot(ctx, inv.span, inv.line);
        }
        let mut dest_depth = if c.is_own {
            c.owner_depth
        } else {
            c.capture_depths.get(a).copied().unwrap_or(0)
        };
        if csum.writes_through_captures[a]
            && let Some(captured) = c.capture_places.get(a)
        {
            dest_depth = dest_depth.min(super::raw_write_depth(ctx, captured, true));
        }
        if dest_depth < written.max_scope {
            let kind = if c.is_own {
                callee_place.map_or(CallEscapeKind::SharedLock, CallEscapeKind::ClosureCapture)
            } else {
                c.capture_places
                    .get(a)
                    .map_or(CallEscapeKind::SharedLock, CallEscapeKind::ClosureCapture)
            };
            report_call_origin_escape(ctx, kind, &written, dest_depth, inv.span, inv.line);
        }
    }
    for (a, cap_inv_opt) in csum.capture_fn_invoke_origins.iter().enumerate() {
        let Some(cap_inv) = cap_inv_opt else { continue };
        let Some(cap_place) = c.capture_places.get(a) else {
            continue;
        };
        let next_inv = build_nested_invoke(cap_inv, subst, inv, Some(c), callee_place);
        let cap_op = Operand::Copy(cap_place.clone());
        check_fn_invoke_escapes(ctx, &cap_op, &next_inv, None, visited);
    }
}

fn check_caller_mut_targets(
    ctx: &mut ViewCheckCtx<'_>,
    targets: &[CallerMutTarget],
    through: bool,
    written: &Origin,
    span: Span,
    line: u32,
) {
    for t in targets {
        match t {
            CallerMutTarget::Place(ap) => {
                if written.is_view && is_owned_slot_place(ctx.func, ap, &ctx.info.owned_slot_locals)
                {
                    report_view_in_owned_slot(ctx, span, line);
                }
                let dest_depth = arg_write_depth(ctx, ap, through, written);
                if dest_depth < written.max_scope {
                    report_call_origin_escape(
                        ctx,
                        CallEscapeKind::MutArg(ap),
                        written,
                        dest_depth,
                        span,
                        line,
                    );
                }
            }
            CallerMutTarget::Through(ap) => {
                let dest_depth = super::raw_write_depth(ctx, ap, true);
                if through && dest_depth < written.max_scope {
                    report_call_origin_escape(
                        ctx,
                        CallEscapeKind::MutArg(ap),
                        written,
                        dest_depth,
                        span,
                        line,
                    );
                }
            }
            CallerMutTarget::Shared => {
                if written.is_view {
                    report_view_in_owned_slot(ctx, span, line);
                }
                if written.max_scope > 0 {
                    report_call_origin_escape(
                        ctx,
                        CallEscapeKind::SharedLock,
                        written,
                        0,
                        span,
                        line,
                    );
                }
            }
            CallerMutTarget::OwnedSlot => {
                if written.is_view {
                    report_view_in_owned_slot(ctx, span, line);
                }
            }
            CallerMutTarget::CalleeOuter => {
                if written.max_scope > 0 {
                    report_call_origin_escape(
                        ctx,
                        CallEscapeKind::CalleeOuter,
                        written,
                        0,
                        span,
                        line,
                    );
                }
            }
        }
    }
}

fn build_nested_invoke(
    nested: &FnInvokeSummary,
    subst: &CallSubst<'_>,
    inv: &CallerInvoke,
    closure: Option<&ClosureRefInfo>,
    callee_place: Option<&Place>,
) -> CallerInvoke {
    build_caller_invoke(nested, subst, inv.span, inv.line, |t, out| match t {
        WriteTarget::Shared => out.push(CallerMutTarget::Shared),
        WriteTarget::OwnedSlot => out.push(CallerMutTarget::OwnedSlot),
        WriteTarget::CalleeOuter => out.push(CallerMutTarget::CalleeOuter),
        WriteTarget::MutParam(j) | WriteTarget::ThroughParam(j) => {
            if let Some(caller_targets) = inv.mut_targets.get(j) {
                out.extend(caller_targets.iter().cloned());
            }
        }
        WriteTarget::ThroughCapture(b) => {
            if let Some(p) = closure.and_then(|c| c.capture_places.get(b)) {
                out.push(CallerMutTarget::Through(p.clone()));
            }
        }
        WriteTarget::Capture(b) => {
            let place = closure.and_then(|c| {
                if c.is_own {
                    callee_place
                } else {
                    c.capture_places.get(b)
                }
            });
            if let Some(p) = place {
                out.push(CallerMutTarget::Place(p.clone()));
            }
        }
    })
}

fn build_caller_invoke(
    inv: &FnInvokeSummary,
    subst: &CallSubst<'_>,
    span: Span,
    line: u32,
    mut map_target: impl FnMut(WriteTarget, &mut Vec<CallerMutTarget>),
) -> CallerInvoke {
    let sub = substitute_invoke(inv, subst, |_, _, _| {});
    let mut_targets = inv
        .mut_arg_targets
        .iter()
        .map(|tset| {
            let mut out = Vec::new();
            for &t in tset {
                map_target(t, &mut out);
            }
            out
        })
        .collect();
    CallerInvoke {
        alloc_origin: sub.alloc_origin,
        arg_origins: sub.arg_origins,
        arg_borrow_origins: sub.arg_borrow_origins,
        arg_slot_borrow_origins: sub.arg_slot_borrow_origins,
        mut_targets,
        span,
        line,
    }
}

fn check_call_dest_write(
    ctx: &mut ViewCheckCtx<'_>,
    dest: &Place,
    ret_orig: &Origin,
    span: Span,
    line: u32,
) {
    if ret_orig.is_view {
        if is_owned_slot_place(ctx.func, dest, &ctx.info.owned_slot_locals) {
            report_view_in_owned_slot(ctx, span, line);
        } else if !dest.projections.is_empty() && is_fn_type(&dest.ty) {
            push_view_slot_error(
                ctx,
                "store_view_field",
                "cannot store a borrowing closure in a struct or container",
                "cannot store a view in a struct or container",
                true,
                span,
                line,
            );
        }
    }
    let dest_depth =
        write_dest_depth_with_origins(ctx.func, dest, &ctx.info.loan_roots, &ctx.info.origins)
            .min(super::raw_write_depth(ctx, dest, false));
    if dest_depth < ret_orig.max_scope {
        report_call_origin_escape(
            ctx,
            CallEscapeKind::Assign(dest),
            ret_orig,
            dest_depth,
            span,
            line,
        );
    }
}

fn is_unprojected_temp(func: &MirFn, place: &Place) -> bool {
    place.projections.is_empty()
        && matches!(place.base, PlaceBase::Local(id) if func.locals[id.0].is_temp)
}

pub(super) fn report_view_in_owned_slot(ctx: &mut ViewCheckCtx<'_>, span: Span, line: u32) {
    push_unique(
        ctx.errors,
        ctx.reported,
        line,
        "view_in_owned_slot".to_string(),
        CheckError::new(
            "cannot store a view in a `ref`, `Lock`, or other owned slot",
            span,
        )
        .with_check_fix(CheckFix::ViewInOwnedSlot),
    );
}

fn report_view_in_owned_slot_param(
    ctx: &mut ViewCheckCtx<'_>,
    callee_name: Option<&str>,
    span: Span,
    line: u32,
) {
    let msg = match callee_name {
        Some(name) => format!(
            "cannot pass a view to `{name}` (it may store the value in a `ref`, `Lock`, or other owned slot)"
        ),
        None => {
            "cannot pass a view to this function (it may store the value in a `ref`, `Lock`, or other owned slot)"
                .to_string()
        }
    };
    push_unique(
        ctx.errors,
        ctx.reported,
        line,
        "view_in_owned_slot_param".to_string(),
        CheckError::new(msg, span).with_check_fix(CheckFix::ViewInOwnedSlotParam),
    );
}

fn check_summary_view_forbidden_params(
    ctx: &mut ViewCheckCtx<'_>,
    callee_name: Option<&str>,
    csum: &FnEscapeSummary,
    arg_vals: &[Origin],
    span: Span,
    line: u32,
) {
    for (k, &forbidden) in csum.view_forbidden_params.iter().enumerate() {
        if forbidden && arg_vals.get(k).is_some_and(|ao| ao.is_view) {
            report_view_in_owned_slot_param(ctx, callee_name, span, line);
        }
    }
}

fn check_own_borrowing_closure_args(
    ctx: &mut ViewCheckCtx<'_>,
    callee_name: Option<&str>,
    args: &[Operand],
    modes: &[ParamMode],
    span: Span,
    line: u32,
) {
    for (arg, &mode) in args.iter().zip(modes.iter()) {
        if mode != ParamMode::Own || !is_fn_type(&value_ty(arg)) {
            continue;
        }
        let ao = operand_origin(ctx.mir, ctx.func, arg, ctx.info);
        if !ao.is_view {
            continue;
        }
        let (key, msg) = match callee_name {
            Some(name) => (
                "own_borrowing_closure".to_string(),
                format!("borrowing closure cannot be passed to `own` parameter of `{name}`"),
            ),
            None => (
                "own_borrowing_closure_indirect".to_string(),
                "borrowing closure cannot be passed to an `own` parameter".to_string(),
            ),
        };
        push_unique(
            ctx.errors,
            ctx.reported,
            line,
            key,
            CheckError::new(msg, span).with_fix("write `own (...) => ...` to move its captures"),
        );
    }
}

pub(super) fn report_call_origin_escape(
    ctx: &mut ViewCheckCtx<'_>,
    kind: CallEscapeKind<'_>,
    orig: &Origin,
    dest_depth: u32,
    span: Span,
    line: u32,
) {
    match orig.cause {
        Some(ScopeCause::Arena { holder, alloc_span }) => {
            let fix = match kind {
                CallEscapeKind::Assign(p) => {
                    if ctx.mir.drops_without_clone(&p.ty) {
                        Some(CheckFix::ArenaNoClone)
                    } else if is_clonable_ty(&p.ty) {
                        Some(CheckFix::ArenaCloneExpr)
                    } else {
                        None
                    }
                }
                CallEscapeKind::MutArg(_) | CallEscapeKind::CalleeOuter => {
                    Some(CheckFix::ArenaCallMut)
                }
                CallEscapeKind::MixedArg(p) => root_local_of_place(p, &ctx.info.loan_roots)
                    .map(|container| CheckFix::ArenaMixedValues { container }),
                CallEscapeKind::ClosureCapture(_) => Some(CheckFix::ArenaCallClosure),
                CallEscapeKind::SharedLock => Some(CheckFix::ArenaCallLock),
                CallEscapeKind::OpaqueFn => Some(CheckFix::ArenaOpaqueFnCall),
            };
            report_arena_escape(ctx, holder, alloc_span, dest_depth, fix, span, line);
        }
        Some(ScopeCause::CalleeLocal {
            callee_id,
            invoke_span,
            is_arena,
        }) => {
            report_callee_local_escape(ctx, callee_id, invoke_span, is_arena, kind, span, line);
        }
        _ => {
            let site = match kind {
                CallEscapeKind::Assign(place)
                | CallEscapeKind::MutArg(place)
                | CallEscapeKind::MixedArg(place)
                | CallEscapeKind::ClosureCapture(place) => EscapeSite::Assign { place },
                CallEscapeKind::SharedLock
                | CallEscapeKind::OpaqueFn
                | CallEscapeKind::CalleeOuter => EscapeSite::Lock { ty: &MirType::Void },
            };
            report_scope_escape(ctx, site, orig, dest_depth, span, line);
        }
    }
}

pub(super) fn report_callee_local_escape(
    ctx: &mut ViewCheckCtx<'_>,
    callee_id: FnId,
    invoke_span: Span,
    is_arena: bool,
    kind: CallEscapeKind<'_>,
    span: Span,
    line: u32,
) {
    let callee_name = ctx
        .mir
        .functions
        .get(callee_id.0)
        .map_or("callee", |f| f.name.as_str());
    let mut own_closure_cap: Option<(String, Span)> = None;
    let dest_name: String = match kind {
        CallEscapeKind::Assign(p)
        | CallEscapeKind::MutArg(p)
        | CallEscapeKind::MixedArg(p)
        | CallEscapeKind::ClosureCapture(p) => {
            if let Some(rid) = root_local_of_place(p, &ctx.info.loan_roots) {
                let loc = &ctx.func.locals[rid.0];
                if loc.is_temp
                    && let Some((cap_name, cap_span)) =
                        find_own_closure_captured_local(ctx.func, rid)
                {
                    own_closure_cap = Some((cap_name.clone(), cap_span));
                    cap_name
                } else {
                    loc.name.clone()
                }
            } else {
                "this global".to_string()
            }
        }
        CallEscapeKind::SharedLock => "Lock".to_string(),
        CallEscapeKind::OpaqueFn => "stored function value".to_string(),
        CallEscapeKind::CalleeOuter => "outer variable".to_string(),
    };
    let msg = if is_arena {
        format!("value cannot leave the arena block in `{callee_name}` (stored into `{dest_name}`)")
    } else {
        format!(
            "callback cannot store a value from `{callee_name}`'s local scope into `{dest_name}`"
        )
    };
    let fix = if is_arena {
        CheckFix::CalleeArenaCallback
    } else {
        CheckFix::CalleeLocalCallback
    };
    let mut err = CheckError::new(msg, span).with_check_fix(fix);
    if let Some((cap_name, cap_span)) = own_closure_cap {
        if cap_span.end > cap_span.start {
            err = err.with_secondary(
                cap_span,
                format!("`{cap_name}` moved into `own` closure here"),
            );
        }
    } else if let CallEscapeKind::Assign(p)
    | CallEscapeKind::MutArg(p)
    | CallEscapeKind::MixedArg(p)
    | CallEscapeKind::ClosureCapture(p) = kind
        && let Some(rid) = root_local_of_place(p, &ctx.info.loan_roots)
    {
        let loc = &ctx.func.locals[rid.0];
        if !loc.is_temp && loc.decl_span.end > loc.decl_span.start {
            err = err.with_secondary(loc.decl_span, format!("`{}` declared here", loc.name));
        }
    }
    if invoke_span.end > invoke_span.start {
        let label = if is_arena {
            format!("called inside `{callee_name}`'s arena here")
        } else {
            format!("called inside `{callee_name}` here")
        };
        err = err.with_secondary(invoke_span, label);
    }
    push_unique(
        ctx.errors,
        ctx.reported,
        line,
        format!("callee_local_escape_{}_{}", callee_id.0, dest_name),
        err,
    );
}

pub(super) fn is_clonable_ty(ty: &MirType) -> bool {
    !matches!(
        ty,
        MirType::Fn { .. } | MirType::Cap(_) | MirType::Weak { .. }
    )
}

pub(super) fn report_arena_escape(
    ctx: &mut ViewCheckCtx<'_>,
    holder: MirLocalId,
    alloc_span: Span,
    dest_depth: u32,
    check_fix: Option<CheckFix>,
    span: Span,
    line: u32,
) {
    let h = &ctx.func.locals[holder.0];
    if dest_depth >= h.decl_depth {
        return;
    }
    let alloc_span = if alloc_span.end > alloc_span.start {
        alloc_span
    } else {
        h.decl_span
    };
    let msg = match check_fix {
        Some(CheckFix::ArenaMixedValues { container }) => format!(
            "`{}` cannot hold values from both inside and outside the arena block",
            ctx.func.locals[container.0].name
        ),
        _ => "value cannot leave the arena block".to_string(),
    };
    let mut err = CheckError::new(msg, span);
    if alloc_span.end > alloc_span.start {
        err = err.with_secondary(alloc_span, "allocated in the arena");
    }
    let same_line = alloc_span.end > alloc_span.start
        && h.decl_span.end > h.decl_span.start
        && line_of_offset(ctx.source, alloc_span.start)
            == line_of_offset(ctx.source, h.decl_span.start);
    if h.decl_span.end > h.decl_span.start && !same_line {
        err = err.with_secondary(h.decl_span, "arena block starts here");
    }
    if let Some(kind) = check_fix {
        err = err.with_check_fix(kind);
    }
    push_unique(
        ctx.errors,
        ctx.reported,
        line,
        format!("arena_escape_{}", holder.0),
        err,
    );
}

fn find_own_closure_captured_local(func: &MirFn, temp_id: MirLocalId) -> Option<(String, Span)> {
    for bb in &func.blocks {
        for stmt in &bb.stmts {
            if let MirStmt::Assign { place, rvalue, .. } = stmt
                && place.projections.is_empty()
                && place.base == PlaceBase::Local(temp_id)
                && let denim_mir::Rvalue::MakeClosure {
                    is_own: true,
                    captures,
                    ..
                } = rvalue.as_ref()
            {
                for cap in captures {
                    if let PlaceBase::Local(cid) | PlaceBase::Deref(cid) = cap.outer_place.base {
                        let cloc = &func.locals[cid.0];
                        if !cloc.is_temp {
                            return Some((cloc.name.clone(), cap.span));
                        }
                    }
                }
            }
        }
    }
    None
}
