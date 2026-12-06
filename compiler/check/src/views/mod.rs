//! Second-class views, view structs, returned read-only views, and borrowing closures
//! (`TYP-09`, `EXP-14`).

mod arena;
mod origin;

use std::collections::HashSet;

use proto_mir::{
    CapKind, MirCaptureInit, MirFn, MirLocalId, MirModule, MirStmt, MirType, Operand, ParamMode,
    Place, PlaceBase, Rvalue, Span, Terminator,
};

use crate::{CheckError, effective_span, line_of_offset, push_unique, span_of_line};
pub(crate) use arena::{ArenaEffects, infer_arena_effects};
use arena::{ArenaFixKind, ArenaOrigin, check_call_arena, report_arena_escape};
use origin::{
    ViewFlowInfo, ViewOrigin, is_view_or_cap, operand_arena_origin, operand_is_borrowing_closure,
    operand_view_origin, place_depth_with_roots, propagate_origins, rvalue_arena_origin,
    rvalue_closure_cap_depth, rvalue_is_borrowing_closure, rvalue_view_origin,
};

pub(crate) fn check_fn_views(
    source: &str,
    mir: &MirModule,
    fn_idx: usize,
    arena_effects: &ArenaEffects,
    errors: &mut Vec<CheckError>,
) {
    let func = &mir.functions[fn_idx];
    if func.is_global_init {
        return;
    }

    check_return_and_local_view_types(source, mir, func, errors);
    let info = propagate_origins(mir, func, arena_effects);
    let fn_start_line = line_of_offset(source, func.span.start);
    let mut reported: HashSet<(u32, String)> = HashSet::new();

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
            check_stmt_escapes(
                source,
                mir,
                func,
                stmt,
                cur_arena,
                arena_effects,
                &info,
                &mut cur_line,
                &mut reported,
                errors,
            );
        }
        check_return_escapes(
            source,
            mir,
            func,
            &bb.terminator,
            bb.term_span,
            if bb.term_line > 0 {
                bb.term_line
            } else {
                cur_line
            },
            &info,
            &mut reported,
            errors,
        );
    }
}

fn check_return_and_local_view_types(
    source: &str,
    mir: &MirModule,
    func: &MirFn,
    errors: &mut Vec<CheckError>,
) {
    if !is_allowed_return_type(mir, &func.return_type) {
        let desc = describe_view_return_type(mir, &func.return_type);
        let sig_span = span_of_line(source, line_of_offset(source, func.span.start));
        errors.push(
            CheckError::new(
                format!("cannot return view type `{desc}` from `{}`", func.name),
                sig_span,
            )
            .with_fix(
                "return an owned type such as `[..]T`, or pass a view struct into a `with` block",
            ),
        );
    }

    for loc in &func.locals {
        if loc.is_param || loc.is_temp || loc.is_with_loan {
            continue;
        }
        if let Some(sname) = first_view_struct_name(mir, &loc.ty) {
            errors.push(
                CheckError::new(
                    format!(
                        "view struct `{sname}` cannot be stored in ordinary local `{}`",
                        loc.name
                    ),
                    loc.decl_span,
                )
                .with_fix(format!(
                    "bind it with `with {} := {sname}{{...}} {{ ... }}`",
                    loc.name
                )),
            );
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn check_stmt_escapes(
    source: &str,
    mir: &MirModule,
    func: &MirFn,
    stmt: &MirStmt,
    cur_arena: Option<MirLocalId>,
    arena_effects: &ArenaEffects,
    info: &ViewFlowInfo,
    cur_line: &mut u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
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
            let span = effective_span(source, *stmt_span, *cur_line);
            check_assign_escapes(
                source, mir, func, place, rvalue, cur_arena, info, span, *cur_line, reported,
                errors,
            );
        }
        MirStmt::ListPush {
            place,
            value,
            span: stmt_span,
            line,
            ..
        }
        | MirStmt::LockSet {
            place,
            value,
            span: stmt_span,
            line,
            ..
        } => {
            if *line > 0 {
                *cur_line = *line;
            }
            let span = effective_span(source, *stmt_span, *cur_line);
            check_container_store_escapes(
                source, func, place, value, info, span, *cur_line, reported, errors,
            );
        }
        MirStmt::RefCow { place, .. } => {
            if let Some(holder) = cur_arena {
                let span = span_of_line(source, *cur_line);
                let ao = ArenaOrigin {
                    holder,
                    alloc_span: span,
                };
                let d = place_depth_with_roots(func, place, &info.loan_roots);
                let fix = ArenaFixKind::Hint(
                    "copy-on-write allocates in the arena; clone the `ref` outside or use `.clone_in(mem.heap)`",
                );
                report_arena_escape(source, func, ao, d, fix, span, *cur_line, reported, errors);
            }
        }
        MirStmt::Call { .. } | MirStmt::CallIndirect { .. } => {
            check_stmt_call_escapes(
                source,
                mir,
                func,
                stmt,
                cur_arena,
                arena_effects,
                info,
                cur_line,
                reported,
                errors,
            );
        }
        MirStmt::Check { line, .. } | MirStmt::LoanStart { line, .. } if *line > 0 => {
            *cur_line = *line;
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn check_stmt_call_escapes(
    source: &str,
    mir: &MirModule,
    func: &MirFn,
    stmt: &MirStmt,
    cur_arena: Option<MirLocalId>,
    arena_effects: &ArenaEffects,
    info: &ViewFlowInfo,
    cur_line: &mut u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    let (callee_name, args, modes, stmt_span) = match stmt {
        MirStmt::Call {
            callee,
            args,
            span,
            line,
            ..
        } => {
            if *line > 0 {
                *cur_line = *line;
            }
            let Some(cf) = mir.functions.get(callee.0) else {
                return;
            };
            (
                Some(cf.name.as_str()),
                args.as_slice(),
                cf.param_modes.as_slice(),
                *span,
            )
        }
        MirStmt::CallIndirect {
            args,
            arg_modes,
            span,
            line,
            ..
        } => {
            if *line > 0 {
                *cur_line = *line;
            }
            (None, args.as_slice(), arg_modes.as_slice(), *span)
        }
        _ => return,
    };
    let span = effective_span(source, stmt_span, *cur_line);
    check_own_param_closures(
        callee_name,
        args,
        modes,
        &info.borrowing_closures,
        span,
        *cur_line,
        reported,
        errors,
    );
    check_call_arena(
        source,
        mir,
        func,
        stmt,
        cur_arena,
        arena_effects,
        info,
        span,
        *cur_line,
        reported,
        errors,
    );
}

#[allow(clippy::too_many_arguments)]
fn check_container_store_escapes(
    source: &str,
    func: &MirFn,
    place: &Place,
    value: &Operand,
    info: &ViewFlowInfo,
    span: Span,
    line: u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    if let Some(ao) = operand_arena_origin(value, &info.arena_origins) {
        let d = place_depth_with_roots(func, place, &info.loan_roots);
        let fix = ArenaFixKind::PushArg(&place.ty);
        report_arena_escape(source, func, ao, d, fix, span, line, reported, errors);
    }
    if operand_is_borrowing_closure(value, &info.borrowing_closures) {
        push_unique(
            errors,
            reported,
            line,
            "push_borrowing_closure".to_string(),
            CheckError::new("cannot store a borrowing closure in a list or `Lock`", span)
                .with_fix("write `own (...) => ...` so the closure owns its captures"),
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn check_own_param_closures(
    callee_name: Option<&str>,
    args: &[Operand],
    modes: &[ParamMode],
    borrowing_closures: &HashSet<MirLocalId>,
    span: Span,
    line: u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    for (arg, &mode) in args.iter().zip(modes.iter()) {
        if mode == ParamMode::Own && operand_is_borrowing_closure(arg, borrowing_closures) {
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
                errors,
                reported,
                line,
                key,
                CheckError::new(msg, span)
                    .with_fix("write `own (...) => ...` to move its captures"),
            );
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn check_assign_escapes(
    source: &str,
    mir: &MirModule,
    func: &MirFn,
    place: &Place,
    rvalue: &Rvalue,
    cur_arena: Option<MirLocalId>,
    info: &ViewFlowInfo,
    span: Span,
    line: u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    check_rvalue_stores(
        mir,
        func,
        rvalue,
        &info.borrowing_closures,
        span,
        line,
        reported,
        errors,
    );

    if match place.base {
        PlaceBase::Local(id) => !func.locals[id.0].is_temp || !place.projections.is_empty(),
        PlaceBase::Deref(_) | PlaceBase::Global(_) => true,
    } && (!mir.is_copy_type(&place.ty) || mir.is_view_type(&place.ty))
        && let Some(ao) = rvalue_arena_origin(func, rvalue, cur_arena, span, &info.arena_origins)
    {
        let d = place_depth_with_roots(func, place, &info.loan_roots);
        report_arena_escape(
            source,
            func,
            ao,
            d,
            ArenaFixKind::CloneExpr(&place.ty),
            span,
            line,
            reported,
            errors,
        );
    }
    if let Rvalue::ListTryPush {
        place: lp, value, ..
    }
    | Rvalue::LockReplace {
        place: lp, value, ..
    } = rvalue
        && let Some(ao) = operand_arena_origin(value, &info.arena_origins)
    {
        let d = place_depth_with_roots(func, lp, &info.loan_roots);
        report_arena_escape(
            source,
            func,
            ao,
            d,
            ArenaFixKind::PushArg(&lp.ty),
            span,
            line,
            reported,
            errors,
        );
    }

    if let PlaceBase::Deref(ptr_id) = place.base
        && func.params.contains(&ptr_id)
    {
        check_mut_param_escape(
            mir, func, ptr_id, place, rvalue, info, span, line, reported, errors,
        );
    }

    check_assign_outer_scope_escapes(mir, func, place, rvalue, info, span, line, reported, errors);
}

#[allow(clippy::too_many_arguments)]
fn check_assign_outer_scope_escapes(
    mir: &MirModule,
    func: &MirFn,
    place: &Place,
    rvalue: &Rvalue,
    info: &ViewFlowInfo,
    span: Span,
    line: u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    if place.projections.is_empty()
        && let PlaceBase::Local(dest_id) = place.base
        && !func.locals[dest_id.0].is_temp
        && let Some((cap_depth, cap_name)) =
            rvalue_closure_cap_depth(func, rvalue, &info.closure_cap_depth)
        && func.locals[dest_id.0].scope_depth < cap_depth
    {
        let dest_name = &func.locals[dest_id.0].name;
        push_unique(
            errors,
            reported,
            line,
            format!("escape_closure_outer_{dest_name}_{cap_name}"),
            CheckError::new(
                format!(
                    "borrowing closure cannot escape into outer variable `{dest_name}` (captures inner variable `{cap_name}`)"
                ),
                span,
            )
            .with_fix(format!(
                "write `own (...) => ...` to move its captures, or declare `{cap_name}` in the outer scope"
            )),
        );
    }

    if place.projections.is_empty()
        && let PlaceBase::Local(dest_id) = place.base
        && !func.locals[dest_id.0].is_temp
        && is_view_or_cap(mir, &place.ty)
        && let Some(ViewOrigin::Local(src_id)) =
            rvalue_view_origin(mir, func, rvalue, &info.view_origins)
        && func.locals[dest_id.0].scope_depth < func.locals[src_id.0].scope_depth
    {
        let (dn, sn) = (&func.locals[dest_id.0].name, &func.locals[src_id.0].name);
        push_unique(
            errors,
            reported,
            line,
            format!("escape_view_outer_{dn}_{sn}"),
            CheckError::new(
                format!("`{dn}` cannot hold a borrow of inner local `{sn}`"),
                span,
            )
            .with_fix(format!(
                "`{sn}` is dropped at the end of its block; declare `{sn}` in the outer scope"
            )),
        );
    }

    if !place.projections.is_empty()
        && rvalue_is_borrowing_closure(rvalue, &info.borrowing_closures)
    {
        push_unique(
            errors,
            reported,
            line,
            "store_closure_field".to_string(),
            CheckError::new(
                "cannot store a borrowing closure in a struct or container",
                span,
            )
            .with_fix("write `own (...) => ...` so the closure owns its captures"),
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn check_mut_param_escape(
    mir: &MirModule,
    func: &MirFn,
    ptr_id: MirLocalId,
    place: &Place,
    rvalue: &Rvalue,
    info: &ViewFlowInfo,
    span: Span,
    line: u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    let param_name = &func.locals[ptr_id.0].name;
    if rvalue_is_borrowing_closure(rvalue, &info.borrowing_closures) {
        push_unique(
            errors,
            reported,
            line,
            format!("escape_closure_{param_name}"),
            CheckError::new(
                format!("cannot store a borrowing closure into `mut` parameter `{param_name}`"),
                span,
            )
            .with_fix("write `own (...) => ...` to move its captures"),
        );
    }
    if is_view_or_cap(mir, &place.ty)
        && let Some(ViewOrigin::Local(src_id)) =
            rvalue_view_origin(mir, func, rvalue, &info.view_origins)
    {
        let src = &func.locals[src_id.0];
        let src_desc = if src.is_temp {
            "a temporary value".to_string()
        } else {
            format!("local `{}`", src.name)
        };
        let mut err = CheckError::new(
            format!("cannot store a view of {src_desc} into `mut` parameter `{param_name}`"),
            span,
        )
        .with_fix("borrow from a parameter instead of a local variable");
        if !src.is_temp && src.decl_span.end > src.decl_span.start {
            err = err.with_secondary(src.decl_span, "local declared here");
        }
        push_unique(
            errors,
            reported,
            line,
            format!("escape_view_{param_name}_{}", src_id.0),
            err,
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn check_return_escapes(
    source: &str,
    mir: &MirModule,
    func: &MirFn,
    term: &Terminator,
    term_span: Span,
    ret_line: u32,
    info: &ViewFlowInfo,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    let Terminator::Return(Some(ret_op)) = term else {
        return;
    };
    let span = effective_span(source, term_span, ret_line);
    if operand_is_borrowing_closure(ret_op, &info.borrowing_closures) {
        push_unique(
            errors,
            reported,
            ret_line,
            "return_borrowing_closure".to_string(),
            CheckError::new("cannot return a borrowing closure", span)
                .with_fix("write `own (...) => ...` to move its captures"),
        );
    }
    if let Some(ao) = operand_arena_origin(ret_op, &info.arena_origins) {
        report_arena_escape(
            source,
            func,
            ao,
            0,
            ArenaFixKind::ReturnExpr(&func.return_type),
            span,
            ret_line,
            reported,
            errors,
        );
    }
    if is_view_or_cap(mir, &func.return_type)
        && let Some(ViewOrigin::Local(src_id)) =
            operand_view_origin(mir, func, ret_op, &info.view_origins)
    {
        let src = &func.locals[src_id.0];
        let src_desc = if src.is_temp {
            "a temporary value".to_string()
        } else {
            format!("local `{}`", src.name)
        };
        let mut err = CheckError::new(format!("cannot return a view borrowing {src_desc}"), span)
            .with_fix(
                "return an owned `[..]T` instead, or return a view borrowed from a parameter",
            );
        if !src.is_temp && src.decl_span.end > src.decl_span.start {
            err = err.with_secondary(src.decl_span, "local buffer declared here");
        }
        push_unique(
            errors,
            reported,
            ret_line,
            format!("return_local_view_{}", src_id.0),
            err,
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn check_rvalue_stores(
    mir: &MirModule,
    func: &MirFn,
    rvalue: &Rvalue,
    borrowing_closures: &HashSet<MirLocalId>,
    span: Span,
    line: u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    match rvalue {
        Rvalue::StructLit { struct_id, fields } => {
            for (_, op) in fields {
                if operand_is_borrowing_closure(op, borrowing_closures) {
                    let sname = &mir.structs[struct_id.0].name;
                    push_unique(
                        errors,
                        reported,
                        line,
                        format!("store_closure_struct_{sname}"),
                        CheckError::new(
                            format!("cannot store a borrowing closure in struct `{sname}`"),
                            span,
                        )
                        .with_fix("write `own (...) => ...` so the closure owns its captures"),
                    );
                }
            }
        }
        Rvalue::EnumLit { args, .. } | Rvalue::ArrayLit { elems: args, .. } => {
            for op in args {
                if operand_is_borrowing_closure(op, borrowing_closures) {
                    push_unique(
                        errors,
                        reported,
                        line,
                        "store_closure_agg".to_string(),
                        CheckError::new(
                            "cannot store a borrowing closure in an enum or array",
                            span,
                        )
                        .with_fix("write `own (...) => ...` so the closure owns its captures"),
                    );
                }
            }
        }
        Rvalue::OptionSome(op)
        | Rvalue::ResultOk(Some(op))
        | Rvalue::ResultErr(op)
        | Rvalue::RefNew { value: op, .. }
        | Rvalue::RefTryNew { value: op, .. }
        | Rvalue::LockNew { value: op, .. }
        | Rvalue::LockReplace { value: op, .. }
        | Rvalue::ListTryPush { value: op, .. } => {
            if operand_is_borrowing_closure(op, borrowing_closures) {
                push_unique(
                    errors,
                    reported,
                    line,
                    "store_closure_container".to_string(),
                    CheckError::new(
                        "cannot store a borrowing closure in `Option`, `Result`, `ref`, `Lock`, or `[..]T`",
                        span,
                    )
                    .with_fix("write `own (...) => ...` so the closure owns its captures"),
                );
            }
        }
        Rvalue::MakeClosure {
            is_own: true,
            captures,
            ..
        } => check_own_closure_captures(
            mir,
            func,
            captures,
            borrowing_closures,
            line,
            reported,
            errors,
        ),
        _ => {}
    }
}

fn check_own_closure_captures(
    mir: &MirModule,
    func: &MirFn,
    captures: &[MirCaptureInit],
    borrowing_closures: &HashSet<MirLocalId>,
    line: u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    for cap in captures {
        if mir.is_view_type(&cap.ty) {
            let cname = place_root_name(func, &cap.outer_place);
            push_unique(
                errors,
                reported,
                line,
                format!("own_closure_view_{cname}"),
                CheckError::new(format!("`own` closure cannot capture view `{cname}`"), cap.span)
                    .with_fix("remove `own` to make a borrowing closure, or copy the data into an owned `[..]T`"),
            );
        }
        if operand_is_borrowing_closure(&cap.operand, borrowing_closures) {
            push_unique(
                errors,
                reported,
                line,
                "own_closure_borrowing_closure".to_string(),
                CheckError::new("`own` closure cannot capture a borrowing closure", cap.span)
                    .with_fix("make the captured closure `own (...) => ...` as well"),
            );
        }
    }
}

fn is_allowed_return_type(mir: &MirModule, ty: &MirType) -> bool {
    if !mir.is_view_type(ty) {
        return true;
    }
    match ty {
        MirType::View { elem } => !mir.is_view_type(elem),
        MirType::Option(inner) => {
            matches!(inner.as_ref(), MirType::View { elem } if !mir.is_view_type(elem))
        }
        _ => false,
    }
}

fn describe_view_return_type(mir: &MirModule, ty: &MirType) -> String {
    match ty {
        MirType::Int(k) => k.name().to_string(),
        MirType::Bool => "bool".to_string(),
        MirType::String => "string".to_string(),
        MirType::Void => "void".to_string(),
        MirType::Struct(sid) => mir.structs[sid.0].name.clone(),
        MirType::Enum(eid) => mir.enums[eid.0].name.clone(),
        MirType::Option(inner) => format!("Option[{}]", describe_view_return_type(mir, inner)),
        MirType::Result { ok, err } => format!(
            "Result[{}, {}]",
            describe_view_return_type(mir, ok),
            describe_view_return_type(mir, err)
        ),
        MirType::View { elem } => format!("[]{}", describe_view_return_type(mir, elem)),
        MirType::List { elem } => format!("[..]{}", describe_view_return_type(mir, elem)),
        MirType::Array { len, elem } => format!("[{len}]{}", describe_view_return_type(mir, elem)),
        MirType::Ref { inner } => format!("ref {}", describe_view_return_type(mir, inner)),
        MirType::Weak { inner } => format!("weak {}", describe_view_return_type(mir, inner)),
        MirType::Ptr(inner) => describe_view_return_type(mir, inner),
        _ => "view type".to_string(),
    }
}

fn first_view_struct_name(mir: &MirModule, ty: &MirType) -> Option<String> {
    match ty {
        MirType::Struct(sid) if mir.is_view_struct(*sid) => Some(mir.structs[sid.0].name.clone()),
        MirType::Option(inner) | MirType::Array { elem: inner, .. } | MirType::Ptr(inner) => {
            first_view_struct_name(mir, inner)
        }
        MirType::Result { ok, err } => {
            first_view_struct_name(mir, ok).or_else(|| first_view_struct_name(mir, err))
        }
        MirType::Enum(eid) => mir.enums[eid.0].variants.iter().find_map(|v| {
            v.fields
                .iter()
                .find_map(|f| first_view_struct_name(mir, &f.ty))
        }),
        _ => None,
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
