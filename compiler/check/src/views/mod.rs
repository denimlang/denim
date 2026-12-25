//! View escape check: no view or borrow outlives the value it points into.

mod calls;
mod keeping;
mod origin;
mod summary;

use std::collections::HashSet;

use denim_mir::{
    CapKind, MirCaptureInit, MirFn, MirLocalId, MirModule, MirStmt, MirType, Operand, ParamMode,
    Place, PlaceBase, Rvalue, Span, Terminator,
};

use crate::{CheckError, CheckFix, effective_span, line_of_offset, push_unique};
use calls::{
    CallEscapeKind, check_stmt_call_escapes, is_clonable_ty, report_arena_escape,
    report_call_origin_escape, report_callee_local_escape, report_view_in_owned_slot,
};
pub(crate) use keeping::KeepingFns;
use origin::{
    BorrowCopy, RvalueSite, ScopeCause, is_fn_type, is_owned_slot_place, operand_origin,
    place_origin, rvalue_origin, type_has_fn_with_resource, type_has_weak, type_holds_resource,
};
pub(crate) use origin::{
    CallbackCall, ClosureEnv, ClosureRefInfo, FlowInfo, Origin, OriginSource, arg_places,
    callee_env_place, clone_keeps_original, collect_callback_writes, collect_mut_loan_roots,
    collect_param_callback_writes, custom_clone_origins, holds_text, is_number_cast,
    mut_arg_places, owns_nothing, place_may_own, place_traverses_view, pointed_elsewhere,
    propagate_origins, result_may_point_into_callee, root_local_of_place, strip_ptr,
    type_always_owns_storage, type_contains_raw_mut_ptr, type_contains_raw_ptr,
};
pub(crate) use summary::{
    CallSubst, FnEscapeSummary, infer_escape_summaries, only_held, without_held,
};

pub(super) struct ViewCheckCtx<'a> {
    pub source: &'a str,
    pub mir: &'a MirModule,
    pub func: &'a MirFn,
    pub summaries: &'a [FnEscapeSummary],
    pub keeping_fns: &'a KeepingFns,
    pub info: &'a FlowInfo,
    pub reported: &'a mut HashSet<(u32, String)>,
    pub errors: &'a mut Vec<CheckError>,
}

pub(super) struct IndirectCall<'a> {
    pub dest: Option<&'a Place>,
    pub callee: &'a Operand,
    pub args: &'a [Operand],
    pub arg_modes: &'a [ParamMode],
}

pub(crate) fn check_fn_views(
    source: &str,
    mir: &MirModule,
    fn_idx: usize,
    summaries: &[FnEscapeSummary],
    keeping_fns: &KeepingFns,
    errors: &mut Vec<CheckError>,
) -> Option<FlowInfo> {
    let func = &mir.functions[fn_idx];
    if func.is_global_init {
        return None;
    }

    let info = propagate_origins(mir, func, summaries);
    let fn_start_line = line_of_offset(source, func.span.start);
    let mut reported: HashSet<(u32, String)> = HashSet::new();
    let mut ctx = ViewCheckCtx {
        source,
        mir,
        func,
        summaries,
        keeping_fns,
        info: &info,
        reported: &mut reported,
        errors,
    };

    for bb in &func.blocks {
        let mut cur_line = fn_start_line;
        let mut cur_arena = bb.alloc_holder;
        for stmt in &bb.stmts {
            if let MirStmt::ContextPush {
                kind: CapKind::Alloc,
                holder,
                ..
            } = stmt
            {
                cur_arena = *holder;
            } else if let MirStmt::ContextPop {
                kind: CapKind::Alloc,
                prev_holder,
                ..
            } = stmt
            {
                cur_arena = *prev_holder;
            }
            check_stmt_escapes(&mut ctx, stmt, cur_arena, &mut cur_line);
            check_stmt_lent_slots(&mut ctx, stmt, cur_line);
        }
        check_return_escapes(
            &mut ctx,
            &bb.terminator,
            bb.term_span,
            if bb.term_line > 0 {
                bb.term_line
            } else {
                cur_line
            },
        );
    }
    Some(info)
}

fn check_stmt_escapes(
    ctx: &mut ViewCheckCtx<'_>,
    stmt: &MirStmt,
    cur_arena: Option<MirLocalId>,
    cur_line: &mut u32,
) {
    match stmt {
        MirStmt::Assign {
            place,
            rvalue,
            span: stmt_span,
            line,
        } => {
            if *line > 0 {
                *cur_line = *line;
            }
            let span = effective_span(ctx.source, *stmt_span, *cur_line);
            check_assign_escapes(ctx, place, rvalue, cur_arena, span, *cur_line);
        }
        MirStmt::ListPush {
            place,
            value,
            span: stmt_span,
            line,
            ..
        }
        | MirStmt::ListInsert {
            place,
            value,
            span: stmt_span,
            line,
            ..
        } => {
            check_list_push_escapes(ctx, place, value, *stmt_span, *line, cur_line);
        }
        MirStmt::LockSet {
            place,
            value,
            span: stmt_span,
            line,
            ..
        } => {
            check_lock_set_escapes(ctx, place, value, *stmt_span, *line, cur_line);
        }
        MirStmt::RawWrite {
            ptr,
            value,
            ty,
            span: stmt_span,
            line,
        } => {
            check_raw_write_escapes(ctx, ptr, value, ty, *stmt_span, *line, cur_line);
        }
        MirStmt::Call { .. } | MirStmt::CallIndirect { .. } | MirStmt::ConceptCall { .. } => {
            check_stmt_call_escapes(ctx, stmt, cur_arena, cur_line);
        }
        MirStmt::Check { line, .. } | MirStmt::LoanStart { line, .. } if *line > 0 => {
            *cur_line = *line;
        }
        _ => {}
    }
}

fn check_list_push_escapes(
    ctx: &mut ViewCheckCtx<'_>,
    place: &Place,
    value: &Operand,
    stmt_span: Span,
    line: u32,
    cur_line: &mut u32,
) {
    if line > 0 {
        *cur_line = line;
    }
    let span = effective_span(ctx.source, stmt_span, *cur_line);
    let vo = operand_origin(ctx.mir, ctx.func, value, ctx.info);
    if vo.is_view {
        if is_fn_type(&value_ty(value)) {
            push_view_slot_error(
                ctx,
                "push_view_list",
                "cannot store a borrowing closure in a list or `Lock`",
                "cannot store a view in a list",
                true,
                span,
                *cur_line,
            );
        } else if is_owned_slot_place(ctx.func, place, &ctx.info.owned_slot_locals) {
            report_view_in_owned_slot(ctx, span, *cur_line);
        }
    }
    let dest_depth = origin::write_dest_depth_with_origins(
        ctx.func,
        place,
        &ctx.info.loan_roots,
        &ctx.info.origins,
    )
    .min(raw_write_depth(ctx, place, false));
    if dest_depth < vo.max_scope {
        report_scope_escape(
            ctx,
            EscapeSite::Push { place },
            &vo,
            dest_depth,
            span,
            *cur_line,
        );
    }
}

fn check_lock_set_escapes(
    ctx: &mut ViewCheckCtx<'_>,
    place: &Place,
    value: &Operand,
    stmt_span: Span,
    line: u32,
    cur_line: &mut u32,
) {
    if line > 0 {
        *cur_line = line;
    }
    let span = effective_span(ctx.source, stmt_span, *cur_line);
    let vo = operand_origin(ctx.mir, ctx.func, value, ctx.info);
    if vo.is_view {
        push_view_slot_error(
            ctx,
            "lock_view",
            "cannot store a borrowing closure in a list or `Lock`",
            "cannot store a view in `Lock`",
            is_fn_type(&value_ty(value)),
            span,
            *cur_line,
        );
    }
    if vo.max_scope > 0 {
        report_scope_escape(
            ctx,
            EscapeSite::Lock { ty: &place.ty },
            &vo,
            0,
            span,
            *cur_line,
        );
    }
}

fn raw_write_depth(ctx: &ViewCheckCtx<'_>, place: &Place, by_callee: bool) -> u32 {
    match ctx.info.raw_written(ctx.mir, ctx.func, place, by_callee) {
        None => u32::MAX,
        Some((_, true)) => 0,
        Some((targets, false)) => targets
            .iter()
            .filter(|&&t| !ctx.info.is_unaddressed_temp(ctx.func, t))
            .map(|t| ctx.func.locals[t.0].decl_depth)
            .min()
            .unwrap_or(u32::MAX),
    }
}

fn check_raw_write_escapes(
    ctx: &mut ViewCheckCtx<'_>,
    ptr: &Operand,
    value: &Operand,
    ty: &MirType,
    stmt_span: Span,
    line: u32,
    cur_line: &mut u32,
) {
    if line > 0 {
        *cur_line = line;
    }
    let span = effective_span(ctx.source, stmt_span, *cur_line);
    let vo = operand_origin(ctx.mir, ctx.func, value, ctx.info);
    let written = match ptr {
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => {
            ctx.info.raw_written(ctx.mir, ctx.func, p, true)
        }
        _ => None,
    };
    let (targets, is_global) = written.unwrap_or_default();
    if is_global {
        if vo.is_view {
            report_view_in_owned_slot(ctx, span, *cur_line);
        }
        if vo.max_scope > 0 {
            report_scope_escape(ctx, EscapeSite::Lock { ty }, &vo, 0, span, *cur_line);
        }
    }
    for target in targets {
        if vo.is_view
            && (ctx.info.owned_slot_locals.contains(&target)
                || matches!(
                    strip_ptr(&ctx.func.locals[target.0].ty),
                    MirType::Ref { .. } | MirType::Lock { .. } | MirType::Weak { .. }
                ))
        {
            report_view_in_owned_slot(ctx, span, *cur_line);
        }
        let dest_depth = ctx.func.locals[target.0].decl_depth;
        if dest_depth < vo.max_scope {
            let target_place = Place {
                base: PlaceBase::Local(target),
                projections: Vec::new(),
                ty: ty.clone(),
            };
            report_scope_escape(
                ctx,
                EscapeSite::Push {
                    place: &target_place,
                },
                &vo,
                dest_depth,
                span,
                *cur_line,
            );
        }
    }
}

pub(crate) fn check_fn_clone_in(
    source: &str,
    mir: &MirModule,
    fn_idx: usize,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    let func = &mir.functions[fn_idx];
    if func.is_global_init {
        return;
    }
    let fn_start_line = line_of_offset(source, func.span.start);
    for bb in &func.blocks {
        let mut cur_line = fn_start_line;
        for stmt in &bb.stmts {
            if let MirStmt::Assign {
                rvalue,
                span: stmt_span,
                line,
                ..
            } = stmt
            {
                if *line > 0 {
                    cur_line = *line;
                }
                if let Rvalue::CloneIn { place: src, ty }
                | Rvalue::TryCloneIn { place: src, ty, .. } = rvalue.as_ref()
                {
                    let span = effective_span(source, *stmt_span, cur_line);
                    check_clone_in_no_weak(mir, src, ty, span, cur_line, reported, errors);
                    check_clone_in_no_resource(mir, src, ty, span, cur_line, reported, errors);
                }
            } else if let MirStmt::ListPush { line, .. }
            | MirStmt::ListInsert { line, .. }
            | MirStmt::LockSet { line, .. }
            | MirStmt::Call { line, .. }
            | MirStmt::CallIndirect { line, .. }
            | MirStmt::ConceptCall { line, .. }
            | MirStmt::Check { line, .. }
            | MirStmt::LoanStart { line, .. } = stmt
                && *line > 0
            {
                cur_line = *line;
            }
        }
    }
}

fn check_clone_in_no_weak(
    mir: &MirModule,
    place: &Place,
    ty: &MirType,
    span: Span,
    line: u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    if !type_has_weak(mir, ty) && !type_has_weak(mir, &place.ty) {
        return;
    }
    push_unique(
        errors,
        reported,
        line,
        "clone_in_weak".to_string(),
        CheckError::new(
            "cannot copy a value holding `weak` into another allocator".to_string(),
            span,
        )
        .with_fix("upgrade or drop `weak` handles instead of copying them into another allocator"),
    );
}

fn check_clone_in_no_resource(
    mir: &MirModule,
    place: &Place,
    ty: &MirType,
    span: Span,
    line: u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    if type_holds_resource(mir, ty) || type_holds_resource(mir, &place.ty) {
        push_unique(
            errors,
            reported,
            line,
            "clone_in_resource".to_string(),
            CheckError::new(
                "cannot copy a value holding a resource into another allocator".to_string(),
                span,
            )
            .with_fix("use `.clone()` instead of `.clone_in(...)` so the shared `ref` handle is not duplicated"),
        );
        return;
    }
    if !type_has_fn_with_resource(mir, ty) && !type_has_fn_with_resource(mir, &place.ty) {
        return;
    }
    push_unique(
        errors,
        reported,
        line,
        "clone_in_fn_resource".to_string(),
        CheckError::new(
            "cannot copy a value holding a function into another allocator when a closure captures a resource".to_string(),
            span,
        )
        .with_fix("use `.clone()` instead of `.clone_in(...)` so the shared `ref` handle is not duplicated"),
    );
}

fn check_assign_escapes(
    ctx: &mut ViewCheckCtx<'_>,
    place: &Place,
    rvalue: &Rvalue,
    cur_arena: Option<MirLocalId>,
    span: Span,
    line: u32,
) {
    let rv_site = RvalueSite {
        mir: ctx.mir,
        summaries: ctx.summaries,
        func: ctx.func,
        info: ctx.info,
        cur_arena,
        stmt_span: span,
    };
    let rv_orig = rvalue_origin(&rv_site, rvalue, &place.ty);
    let shared = origin::clone_shared_write_origin(&rv_site, rvalue);
    if shared.max_scope > 0 {
        report_call_origin_escape(ctx, CallEscapeKind::SharedLock, &shared, 0, span, line);
    }

    check_rvalue_rule2(ctx, place, rvalue, &rv_orig, span, line);

    let is_unprojected_temp = place.projections.is_empty()
        && matches!(place.base, PlaceBase::Local(id) if ctx.func.locals[id.0].is_temp);
    if !is_unprojected_temp {
        let dest_depth = origin::write_dest_depth_with_origins(
            ctx.func,
            place,
            &ctx.info.loan_roots,
            &ctx.info.origins,
        )
        .min(raw_write_depth(ctx, place, false));
        if dest_depth < rv_orig.max_scope {
            report_scope_escape(
                ctx,
                EscapeSite::Assign { place },
                &rv_orig,
                dest_depth,
                span,
                line,
            );
        }
    }

    match rvalue {
        Rvalue::Format {
            kind:
                denim_mir::FormatKind::Writer {
                    receiver, write_fn, ..
                },
            ..
        } => {
            calls::check_writer_fmt_summary(ctx, receiver, *write_fn, cur_arena, span, line);
        }
        Rvalue::CloneIn { place: src, ty } | Rvalue::TryCloneIn { place: src, ty, .. } => {
            check_clone_in_no_weak(ctx.mir, src, ty, span, line, ctx.reported, ctx.errors);
            check_clone_in_no_resource(ctx.mir, src, ty, span, line, ctx.reported, ctx.errors);
        }
        Rvalue::ListTryPush {
            place: lp, value, ..
        }
        | Rvalue::ListTryInsert {
            place: lp, value, ..
        } => {
            let vo = operand_origin(ctx.mir, ctx.func, value, ctx.info);
            let dest_depth = origin::write_dest_depth_with_origins(
                ctx.func,
                lp,
                &ctx.info.loan_roots,
                &ctx.info.origins,
            )
            .min(raw_write_depth(ctx, lp, false));
            if dest_depth < vo.max_scope {
                report_scope_escape(
                    ctx,
                    EscapeSite::Push { place: lp },
                    &vo,
                    dest_depth,
                    span,
                    line,
                );
            }
        }
        Rvalue::LockReplace {
            place: lp, value, ..
        } => {
            let vo = operand_origin(ctx.mir, ctx.func, value, ctx.info);
            if vo.max_scope > 0 {
                report_scope_escape(ctx, EscapeSite::Lock { ty: &lp.ty }, &vo, 0, span, line);
            }
        }
        Rvalue::Replace {
            place: lp, value, ..
        } => {
            let vo = operand_origin(ctx.mir, ctx.func, value, ctx.info);
            let dest_depth = origin::write_dest_depth_with_origins(
                ctx.func,
                lp,
                &ctx.info.loan_roots,
                &ctx.info.origins,
            )
            .min(raw_write_depth(ctx, lp, false));
            if dest_depth < vo.max_scope {
                report_scope_escape(
                    ctx,
                    EscapeSite::Assign { place: lp },
                    &vo,
                    dest_depth,
                    span,
                    line,
                );
            }
        }
        Rvalue::LockNew {
            inner_ty, value, ..
        } => {
            let vo = operand_origin(ctx.mir, ctx.func, value, ctx.info);
            if vo.max_scope > 0 {
                report_scope_escape(ctx, EscapeSite::Lock { ty: inner_ty }, &vo, 0, span, line);
            }
        }
        _ => {}
    }
}

fn check_rvalue_rule2(
    ctx: &mut ViewCheckCtx<'_>,
    dest: &Place,
    rvalue: &Rvalue,
    rv_orig: &Origin,
    span: Span,
    line: u32,
) {
    let is_handle_init = matches!(
        rvalue,
        Rvalue::RefMakeMut { .. } | Rvalue::RefTryMakeMut { .. } | Rvalue::LockGet { .. }
    );
    if rv_orig.is_view {
        if !is_handle_init && is_owned_slot_place(ctx.func, dest, &ctx.info.owned_slot_locals) {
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

    match rvalue {
        Rvalue::StructLit { struct_id, fields } => {
            check_struct_lit_rule2(ctx, struct_id.0, fields, span, line);
        }
        Rvalue::MakeClosure {
            is_own: true,
            captures,
            ..
        } => check_own_closure_captures(ctx, captures, line),
        Rvalue::ListTryPush {
            place: lp, value, ..
        }
        | Rvalue::ListTryInsert {
            place: lp, value, ..
        }
        | Rvalue::Replace {
            place: lp, value, ..
        } => {
            if operand_origin(ctx.mir, ctx.func, value, ctx.info).is_view {
                if is_fn_type(&value_ty(value)) {
                    push_view_slot_error(
                        ctx,
                        "store_view_container",
                        "cannot store a borrowing closure in `Option`, `Result`, `ref`, `Lock`, or `[..]T`",
                        "cannot store a view in an owned container",
                        true,
                        span,
                        line,
                    );
                } else if is_owned_slot_place(ctx.func, lp, &ctx.info.owned_slot_locals) {
                    report_view_in_owned_slot(ctx, span, line);
                }
            }
        }
        _ => check_rvalue_operand_rule2(ctx, rvalue, span, line),
    }
}

fn check_rvalue_operand_rule2(ctx: &mut ViewCheckCtx<'_>, rvalue: &Rvalue, span: Span, line: u32) {
    let (key, closure_msg, view_msg, owned_slot_only, ops): (&str, &str, &str, bool, &[Operand]) =
        match rvalue {
            Rvalue::EnumLit { args, .. } | Rvalue::ArrayLit { elems: args, .. } => (
                "store_view_agg",
                "cannot store a borrowing closure in an enum or array",
                "cannot store a view in an enum or array",
                false,
                args.as_slice(),
            ),
            Rvalue::ListLit { elems, .. } => (
                "store_view_list",
                "cannot store a borrowing closure in a list or `Lock`",
                "cannot store a view in a list",
                false,
                elems.as_slice(),
            ),
            Rvalue::OptionSome(op) => (
                "store_view_option",
                "cannot store a borrowing closure in `Option`, `Result`, `ref`, `Lock`, or `[..]T`",
                "cannot store a view in `Option`",
                false,
                std::slice::from_ref(op),
            ),
            Rvalue::ResultOk(Some(op)) | Rvalue::ResultErr(op) => (
                "store_view_container",
                "cannot store a borrowing closure in `Option`, `Result`, `ref`, `Lock`, or `[..]T`",
                "cannot store a view in an owned container",
                false,
                std::slice::from_ref(op),
            ),
            Rvalue::RefNew { value: op, .. }
            | Rvalue::RefTryNew { value: op, .. }
            | Rvalue::LockNew { value: op, .. }
            | Rvalue::LockReplace { value: op, .. } => (
                "store_view_owned_slot",
                "cannot store a borrowing closure in `Option`, `Result`, `ref`, `Lock`, or `[..]T`",
                "cannot store a view in a `ref`, `Lock`, or other owned slot",
                true,
                std::slice::from_ref(op),
            ),
            _ => return,
        };
    if let Rvalue::EnumLit {
        enum_id,
        variant_idx,
        args,
    } = rvalue
        && let Some(edef) = ctx.mir.enums.get(enum_id.0)
        && let Some(vdef) = edef.variants.get(*variant_idx)
    {
        for (op, field) in args.iter().zip(&vdef.fields) {
            if field.enters_type_param && borrows_for_type_param(ctx, op) {
                report_borrow_into_type_param(ctx, span, line);
            }
        }
    }
    for op in ops {
        if operand_origin(ctx.mir, ctx.func, op, ctx.info).is_view {
            let is_fn = is_fn_type(&value_ty(op));
            if is_fn || owned_slot_only {
                push_view_slot_error(ctx, key, closure_msg, view_msg, is_fn, span, line);
            }
        }
    }
}

fn check_struct_lit_rule2(
    ctx: &mut ViewCheckCtx<'_>,
    struct_idx: usize,
    fields: &[(usize, Operand)],
    span: Span,
    line: u32,
) {
    let sdef = &ctx.mir.structs[struct_idx];
    for (fidx, op) in fields {
        let field = &sdef.fields[*fidx];
        let fty = &field.ty;
        let orig = operand_origin(ctx.mir, ctx.func, op, ctx.info);
        if is_fn_type(fty) && orig.is_view {
            let sname = &sdef.name;
            push_unique(
                ctx.errors,
                ctx.reported,
                line,
                format!("store_view_struct_{sname}"),
                CheckError::new(
                    format!("cannot store a borrowing closure in struct `{sname}`"),
                    span,
                )
                .with_fix("write `own (...) => ...` so the closure owns its captures"),
            );
        } else if field.enters_type_param && borrows_for_type_param(ctx, op) {
            report_borrow_into_type_param(ctx, span, line);
        }
    }
}

fn check_own_closure_captures(ctx: &mut ViewCheckCtx<'_>, captures: &[MirCaptureInit], line: u32) {
    for cap in captures {
        let cap_orig = place_origin(ctx.mir, &cap.outer_place, ctx.info).join(&operand_origin(
            ctx.mir,
            ctx.func,
            &cap.operand,
            ctx.info,
        ));
        if ctx.mir.is_view_type(&cap.ty) || (cap_orig.is_view && !is_fn_type(&cap.ty)) {
            let cname = place_root_name(ctx.func, &cap.outer_place);
            push_unique(
                ctx.errors,
                ctx.reported,
                line,
                format!("own_closure_view_{cname}"),
                CheckError::new(format!("`own` closure cannot capture view `{cname}`"), cap.span)
                    .with_fix("remove `own` to make a borrowing closure, or copy the data into an owned `[..]T`"),
            );
        } else if cap_orig.is_view {
            push_unique(
                ctx.errors,
                ctx.reported,
                line,
                "own_closure_borrowing_closure".to_string(),
                CheckError::new("`own` closure cannot capture a borrowing closure", cap.span)
                    .with_fix("make the captured closure `own (...) => ...` as well"),
            );
        }
    }
}

fn check_return_escapes(
    ctx: &mut ViewCheckCtx<'_>,
    term: &Terminator,
    term_span: Span,
    ret_line: u32,
) {
    let Terminator::Return(Some(ret_op)) = term else {
        return;
    };
    let ret_orig = operand_origin(ctx.mir, ctx.func, ret_op, ctx.info);
    if ctx.func.returns_type_param && borrows_for_type_param(ctx, ret_op) {
        let span = effective_span(ctx.source, term_span, ret_line);
        report_borrow_into_type_param(ctx, span, ret_line);
        return;
    }
    if ret_orig.max_scope == 0 {
        return;
    }
    let span = effective_span(ctx.source, term_span, ret_line);
    report_scope_escape(
        ctx,
        EscapeSite::Return {
            ret_ty: &ctx.func.return_type,
        },
        &ret_orig,
        0,
        span,
        ret_line,
    );
}

pub(super) fn report_borrow_into_type_param(ctx: &mut ViewCheckCtx<'_>, span: Span, line: u32) {
    push_unique(
        ctx.errors,
        ctx.reported,
        line,
        "borrow_into_type_param".to_string(),
        CheckError::new("a value entering a type parameter cannot borrow", span)
            .with_fix("add `.clone()` so the value owns its data")
            .with_check_fix(CheckFix::BorrowIntoTypeParam),
    );
}

#[derive(Clone, Copy)]
enum EscapeSite<'a> {
    Assign { place: &'a Place },
    Push { place: &'a Place },
    Lock { ty: &'a MirType },
    Return { ret_ty: &'a MirType },
}

impl<'a> EscapeSite<'a> {
    fn ty(self) -> &'a MirType {
        match self {
            Self::Assign { place } | Self::Push { place } => &place.ty,
            Self::Lock { ty } | Self::Return { ret_ty: ty } => ty,
        }
    }
}

fn report_scope_escape(
    ctx: &mut ViewCheckCtx<'_>,
    site: EscapeSite<'_>,
    orig: &Origin,
    dest_depth: u32,
    span: Span,
    line: u32,
) {
    match orig.cause {
        Some(ScopeCause::Arena { holder, alloc_span }) => {
            let check_fix = match site {
                _ if ctx.mir.drops_without_clone(site.ty()) => Some(CheckFix::ArenaNoClone),
                EscapeSite::Assign { place } if is_clonable_ty(&place.ty) => {
                    Some(CheckFix::ArenaCloneExpr)
                }
                EscapeSite::Push { place } if is_clonable_ty(&place.ty) => {
                    Some(CheckFix::ArenaPushArg)
                }
                EscapeSite::Lock { ty } if is_clonable_ty(ty) => Some(CheckFix::ArenaPushArg),
                EscapeSite::Return { ret_ty } if is_clonable_ty(ret_ty) => {
                    Some(CheckFix::ArenaReturnExpr)
                }
                _ => None,
            };
            report_arena_escape(ctx, holder, alloc_span, dest_depth, check_fix, span, line);
        }
        Some(ScopeCause::CalleeLocal {
            callee_id,
            invoke_span,
            is_arena,
        }) => {
            let kind = match site {
                EscapeSite::Assign { place } | EscapeSite::Push { place } => {
                    CallEscapeKind::Assign(place)
                }
                EscapeSite::Lock { .. } => CallEscapeKind::SharedLock,
                EscapeSite::Return { .. } => CallEscapeKind::CalleeOuter,
            };
            report_callee_local_escape(ctx, callee_id, invoke_span, is_arena, kind, span, line);
        }
        Some(ScopeCause::Borrow {
            local: src_id,
            span: _,
            is_closure,
            copy,
            read_string_span,
        }) => report_borrow_escape(
            ctx,
            site,
            src_id,
            is_closure,
            copy,
            read_string_span,
            span,
            line,
        ),
        None => push_unique(
            ctx.errors,
            ctx.reported,
            line,
            "scope_escape_unknown".to_string(),
            CheckError::new("value cannot outlive the scope it borrows from", span).with_fix(
                "copy it with `.clone_in(mem.heap)` or declare the destination in the inner scope",
            ),
        ),
    }
}

#[allow(clippy::too_many_arguments)]
fn report_borrow_escape(
    ctx: &mut ViewCheckCtx<'_>,
    site: EscapeSite<'_>,
    src_id: MirLocalId,
    is_closure: bool,
    copy: BorrowCopy,
    read_string_span: Option<Span>,
    span: Span,
    line: u32,
) {
    let src = &ctx.func.locals[src_id.0];
    let src_desc = if src.is_temp {
        "a temporary value".to_string()
    } else if src.is_param {
        format!("`own` parameter `{}`", src.name)
    } else {
        format!("local `{}`", src.name)
    };
    let is_fn = is_closure || is_fn_type(site.ty());

    if copy == BorrowCopy::None
        && !is_fn
        && let Some(read_span) = read_string_span
    {
        let mut err = CheckError::new(
            format!(
                "cannot outlive {src_desc}: reading `{}` borrows it instead of moving it",
                src.name
            ),
            span,
        )
        .with_check_fix(CheckFix::StringReadNeedsOwn { read_span });
        if !src.is_temp && src.decl_span.end > src.decl_span.start {
            err = err.with_secondary(src.decl_span, format!("`{}` declared here", src.name));
        }
        push_unique(
            ctx.errors,
            ctx.reported,
            line,
            format!("string_read_needs_own_{}_{}", src_id.0, read_span.start),
            err,
        );
        return;
    }

    if copy != BorrowCopy::None && !is_fn {
        let inner_site_ty = strip_ptr(site.ty());
        let holds_view = ctx.mir.is_view_type(inner_site_ty);
        let kind = match inner_site_ty {
            MirType::Option(_) => "an `Option`",
            MirType::Struct(_) => "a struct",
            _ => "a value",
        };
        let what = if holds_view {
            format!("{kind} holding a view")
        } else if ctx.mir.holds_cap(inner_site_ty) {
            format!("{kind} holding a capability such as `Alloc`")
        } else {
            format!("{kind} with a custom `clone` that keeps what it points to")
        };
        let (copy_site, dest_id) = match site {
            EscapeSite::Return { .. } => (crate::CopyViewSite::Return, None),
            EscapeSite::Lock { .. } => (crate::CopyViewSite::Lock, None),
            EscapeSite::Assign { place } | EscapeSite::Push { place } => (
                crate::CopyViewSite::Store,
                root_local_of_place(place, &ctx.info.loan_roots),
            ),
        };
        let mut err = CheckError::new(format!("a copy of {what} still borrows {src_desc}"), span)
            .with_check_fix(CheckFix::CopyViewEscape {
                fn_id: ctx.func.id,
                src_id,
                dest_id,
                site: copy_site,
                clone_in: copy == BorrowCopy::CloneIn,
                holds_view,
            });
        if !src.is_temp && src.decl_span.end > src.decl_span.start {
            let sec_label = match site {
                EscapeSite::Return { .. } => "local buffer declared here".to_string(),
                _ => format!("`{}` declared here", src.name),
            };
            err = err.with_secondary(src.decl_span, sec_label);
        }
        push_unique(
            ctx.errors,
            ctx.reported,
            line,
            format!("copy_view_escape_{}", src_id.0),
            err,
        );
        return;
    }

    match site {
        EscapeSite::Return { .. } => {
            report_return_borrow_escape(ctx, src_id, &src_desc, is_fn, span, line);
        }
        EscapeSite::Lock { .. } => {
            report_lock_borrow_escape(ctx, src_id, &src_desc, is_fn, span, line);
        }
        EscapeSite::Assign { place } | EscapeSite::Push { place } => {
            report_place_borrow_escape(ctx, place, src_id, &src_desc, is_fn, span, line);
        }
    }
}

fn report_return_borrow_escape(
    ctx: &mut ViewCheckCtx<'_>,
    src_id: MirLocalId,
    src_desc: &str,
    is_fn: bool,
    span: Span,
    line: u32,
) {
    let src = &ctx.func.locals[src_id.0];
    if is_fn {
        push_unique(
            ctx.errors,
            ctx.reported,
            line,
            "return_borrowing_closure".to_string(),
            CheckError::new("cannot return a borrowing closure", span)
                .with_fix("write `own (...) => ...` to move its captures"),
        );
    } else if src.is_param {
        let mut err = CheckError::new(
            format!(
                "cannot return a view borrowing {src_desc} (the parameter is dropped when the function returns)"
            ),
            span,
        )
        .with_check_fix(CheckFix::OwnParamViewReturn);
        if src.decl_span.end > src.decl_span.start {
            err = err.with_secondary(src.decl_span, "parameter declared here");
        }
        push_unique(
            ctx.errors,
            ctx.reported,
            line,
            format!("return_own_param_view_{}", src_id.0),
            err,
        );
    } else {
        let mut err = CheckError::new(format!("cannot return a view borrowing {src_desc}"), span)
            .with_check_fix(CheckFix::ReturnLocalView {
                fn_id: ctx.func.id,
                local_id: src_id,
            });
        if !src.is_temp && src.decl_span.end > src.decl_span.start {
            err = err.with_secondary(src.decl_span, "local buffer declared here");
        }
        push_unique(
            ctx.errors,
            ctx.reported,
            line,
            format!("return_local_view_{}", src_id.0),
            err,
        );
    }
}

fn report_lock_borrow_escape(
    ctx: &mut ViewCheckCtx<'_>,
    src_id: MirLocalId,
    src_desc: &str,
    is_fn: bool,
    span: Span,
    line: u32,
) {
    let src = &ctx.func.locals[src_id.0];
    let mut err = if is_fn {
        CheckError::new("cannot store a borrowing closure in `Lock`", span)
            .with_fix("write `own (...) => ...` to move its captures")
    } else {
        CheckError::new(
            format!("cannot store a value borrowing {src_desc} in `Lock`"),
            span,
        )
        .with_fix("copy it with `.clone_in(mem.heap)` before storing in `Lock`")
    };
    if !src.is_temp && src.decl_span.end > src.decl_span.start {
        let sec_label = if src.is_param {
            "parameter declared here"
        } else {
            "local declared here"
        };
        err = err.with_secondary(src.decl_span, sec_label);
    }
    push_unique(
        ctx.errors,
        ctx.reported,
        line,
        format!("lock_borrow_escape_{}", src_id.0),
        err,
    );
}

fn report_place_borrow_escape(
    ctx: &mut ViewCheckCtx<'_>,
    place: &Place,
    src_id: MirLocalId,
    src_desc: &str,
    is_fn: bool,
    span: Span,
    line: u32,
) {
    let src = &ctx.func.locals[src_id.0];
    let root = root_local_of_place(place, &ctx.info.loan_roots);
    let is_outer_param = root.is_none_or(|rid| ctx.func.locals[rid.0].decl_depth == 0);
    if is_outer_param {
        let param_name = root.map_or("this global", |rid| ctx.func.locals[rid.0].name.as_str());
        let mut err = if is_fn {
            CheckError::new(
                format!("cannot store a borrowing closure into `mut` parameter `{param_name}`"),
                span,
            )
            .with_fix("write `own (...) => ...` to move its captures")
        } else if src.is_param {
            CheckError::new(
                format!(
                    "cannot store a view of {src_desc} into `mut` parameter `{param_name}` (the parameter is dropped when the function returns)"
                ),
                span,
            )
            .with_check_fix(CheckFix::OwnParamViewStore)
        } else {
            CheckError::new(
                format!("cannot store a view of {src_desc} into `mut` parameter `{param_name}`"),
                span,
            )
            .with_fix("borrow from a parameter instead of a local variable")
        };
        if !is_fn && !src.is_temp && src.decl_span.end > src.decl_span.start {
            let sec_label = if src.is_param {
                "parameter declared here"
            } else {
                "local declared here"
            };
            err = err.with_secondary(src.decl_span, sec_label);
        }
        let key = if is_fn {
            format!("escape_closure_{param_name}")
        } else {
            format!("escape_view_{param_name}_{}", src_id.0)
        };
        push_unique(ctx.errors, ctx.reported, line, key, err);
        return;
    }

    if let Some(rid) = root {
        let dest_name = resolve_dest_display_name(ctx.func, rid);
        let mut err = if is_fn {
            CheckError::new(
                format!(
                    "borrowing closure cannot escape into outer variable {dest_name} (captures inner variable `{}`)",
                    src.name
                ),
                span,
            )
            .with_fix(format!(
                "write `own (...) => ...` to move its captures, or declare `{}` in the outer scope",
                src.name
            ))
        } else if src.is_temp {
            CheckError::new(
                format!("{dest_name} cannot hold a view of a temporary value"),
                span,
            )
            .with_fix(format!(
                "bind the value to a variable before {dest_name} so it outlives {dest_name}"
            ))
        } else {
            CheckError::new(
                format!(
                    "{dest_name} cannot hold a borrow of inner local `{}`",
                    src.name
                ),
                span,
            )
            .with_fix(format!(
                "`{}` is dropped before {dest_name}; declare `{}` before {dest_name}",
                src.name, src.name
            ))
            .with_check_fix(CheckFix::InnerLocalBorrow {
                fn_id: ctx.func.id,
                src_id,
                dest_id: rid,
            })
        };
        if !src.is_temp && src.decl_span.end > src.decl_span.start {
            err = err.with_secondary(src.decl_span, format!("`{}` declared here", src.name));
        }
        let key = if is_fn {
            format!("escape_closure_outer_{dest_name}_{}", src.name)
        } else {
            format!("escape_view_outer_{dest_name}_{}", src_id.0)
        };
        push_unique(ctx.errors, ctx.reported, line, key, err);
    }
}

fn push_view_slot_error(
    ctx: &mut ViewCheckCtx<'_>,
    key: &str,
    closure_msg: &str,
    view_msg: &str,
    is_fn: bool,
    span: Span,
    line: u32,
) {
    let (msg, hint) = if is_fn {
        (
            closure_msg,
            "write `own (...) => ...` so the closure owns its captures",
        )
    } else {
        (view_msg, "store an owned `[..]T` instead of a view")
    };
    push_unique(
        ctx.errors,
        ctx.reported,
        line,
        key.to_string(),
        CheckError::new(msg, span).with_fix(hint),
    );
}

fn value_ty(op: &Operand) -> MirType {
    match op {
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => p.ty.clone(),
        Operand::FnRef(_) => MirType::Fn {
            is_mut: false,
            params: Vec::new(),
            ret: Box::new(MirType::Void),
        },
        Operand::ConstInt(_, k) => MirType::Int(*k),
        Operand::ConstIntLimit { .. } => MirType::Int(denim_mir::IntKind::Int),
        Operand::ConstBool(_) => MirType::Bool,
        Operand::ConstString(_) | Operand::ConstRef(_) => MirType::String,
    }
}

fn place_root_name(func: &MirFn, place: &Place) -> String {
    match place.base {
        PlaceBase::Local(id) | PlaceBase::Deref(id) => {
            let loc = &func.locals[id.0];
            if !loc.is_temp {
                loc.name.clone()
            } else if let Some(ref expr) = loc.source_expr {
                expr.clone()
            } else {
                "this value".to_string()
            }
        }
        PlaceBase::Global(_) => "this global".to_string(),
    }
}

fn resolve_dest_display_name(func: &MirFn, start: MirLocalId) -> String {
    let mut cur = start;
    for _ in 0..8 {
        let loc = &func.locals[cur.0];
        if !loc.is_temp {
            return format!("`{}`", loc.name);
        }
        if let Some(ref expr) = loc.source_expr {
            return format!("`{expr}`");
        }
        let mut next = None;
        for bb in &func.blocks {
            for stmt in &bb.stmts {
                if let MirStmt::Assign { place, rvalue, .. } = stmt
                    && place.projections.is_empty()
                    && place.base == PlaceBase::Local(cur)
                {
                    let src = match rvalue.as_ref() {
                        Rvalue::ViewAddrOf { place: p, .. }
                        | Rvalue::Use(Operand::AddrOf(p) | Operand::Copy(p) | Operand::Move(p)) => {
                            Some(p)
                        }
                        _ => None,
                    };
                    if let Some(p) = src
                        && let PlaceBase::Local(id) | PlaceBase::Deref(id) = p.base
                        && id != cur
                    {
                        next = Some(id);
                        break;
                    }
                }
            }
            if next.is_some() {
                break;
            }
        }
        match next {
            Some(id) => cur = id,
            None => break,
        }
    }
    "this value".to_string()
}

pub(super) fn borrows_for_type_param(ctx: &ViewCheckCtx<'_>, value: &Operand) -> bool {
    let origin = operand_origin(ctx.mir, ctx.func, value, ctx.info);
    let keeps_alloc = match value {
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => ctx.mir.holds_cap(&p.ty),
        _ => false,
    };
    if !keeps_alloc {
        return origin.is_view;
    }
    origin.lent
        || matches!(origin.cause, Some(ScopeCause::Borrow { .. }))
        || origin
            .sources
            .iter()
            .any(|s| matches!(s, OriginSource::ParamSlot(_)))
}

fn stores_alloc(mir: &MirModule, ty: &MirType, seen: &mut Vec<MirType>) -> bool {
    let ty = strip_ptr(ty);
    if seen.contains(ty) {
        return false;
    }
    seen.push(ty.clone());
    match ty {
        MirType::List { elem } => mir.holds_cap(elem),
        MirType::Ref { inner } | MirType::Weak { inner } | MirType::Lock { inner } => {
            mir.holds_cap(inner)
        }
        MirType::Array { elem, .. } => stores_alloc(mir, elem, seen),
        MirType::Option(inner) => stores_alloc(mir, inner, seen),
        MirType::Result { ok, err } => stores_alloc(mir, ok, seen) || stores_alloc(mir, err, seen),
        MirType::Struct(id) => mir
            .structs
            .get(id.0)
            .is_some_and(|s| s.fields.iter().any(|f| stores_alloc(mir, &f.ty, seen))),
        MirType::Enum(id) => mir.enums.get(id.0).is_some_and(|e| {
            e.variants
                .iter()
                .flat_map(|v| &v.fields)
                .any(|f| stores_alloc(mir, &f.ty, seen))
        }),
        _ => false,
    }
}

fn check_stmt_lent_slots(ctx: &mut ViewCheckCtx<'_>, stmt: &MirStmt, line: u32) {
    let (written, span): (Vec<&Place>, Span) = match stmt {
        MirStmt::Assign {
            place,
            rvalue,
            span,
            ..
        } => match rvalue.as_ref() {
            Rvalue::Replace { place: into, .. }
            | Rvalue::ListTryPush { place: into, .. }
            | Rvalue::ListTryInsert { place: into, .. } => (vec![place, into], *span),
            _ => (vec![place], *span),
        },
        MirStmt::ListPush { place, span, .. } | MirStmt::ListInsert { place, span, .. } => {
            (vec![place], *span)
        }
        MirStmt::Call {
            dest, args, span, ..
        }
        | MirStmt::CallIndirect {
            dest, args, span, ..
        }
        | MirStmt::ConceptCall {
            dest, args, span, ..
        } => {
            let lent_to = args.iter().filter_map(|a| match a {
                Operand::AddrOf(p) => Some(p),
                _ => None,
            });
            (dest.iter().chain(lent_to).collect(), *span)
        }
        _ => return,
    };
    for place in written {
        if matches!(place.base, PlaceBase::Global(_)) {
            continue;
        }
        let Some(root) = root_local_of_place(place, &ctx.info.loan_roots) else {
            continue;
        };
        if holds_lent_in_slot(ctx, root) {
            let span = effective_span(ctx.source, span, line);
            push_unique(
                ctx.errors,
                ctx.reported,
                line,
                "lent_alloc_in_slot".to_string(),
                CheckError::new(
                    "an `Alloc` from `x.alloc()` cannot be stored in a list or `ref`",
                    span,
                )
                .with_fix(
                    "make the value with `mem.current()` inside a `with Alloc = x.alloc()` block",
                ),
            );
        }
    }
}

fn holds_lent_in_slot(ctx: &ViewCheckCtx<'_>, local: MirLocalId) -> bool {
    ctx.info.origins.get(&local).is_some_and(|o| o.lent)
        && stores_alloc(ctx.mir, &ctx.func.locals[local.0].ty, &mut Vec::new())
}
