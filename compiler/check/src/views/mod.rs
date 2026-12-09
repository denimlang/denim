mod calls;
mod origin;
mod summary;

use std::collections::HashSet;

use proto_mir::{
    CapKind, MirCaptureInit, MirFn, MirLocalId, MirModule, MirStmt, MirType, Operand, Place,
    PlaceBase, Rvalue, Span, Terminator,
};

use crate::{CheckError, CheckFix, effective_span, line_of_offset, push_unique};
use calls::{
    CallEscapeKind, check_stmt_call_escapes, is_clonable_ty, report_arena_escape,
    report_callee_local_escape, report_view_in_owned_slot,
};
use origin::{
    BorrowCopy, ScopeCause, is_fn_type, is_owned_slot_place, operand_origin, place_origin,
    propagate_origins, rvalue_origin, strip_ptr, type_has_weak, write_dest_depth,
};
pub(crate) use origin::{
    FlowInfo, Origin, OriginSource, collect_mut_loan_roots, owns_nothing, place_may_own,
    root_local_of_place, type_always_owns_storage, type_holds_view_below_top,
};
pub(crate) use summary::{FnEscapeSummary, infer_escape_summaries};

pub(crate) fn check_fn_views(
    source: &str,
    mir: &MirModule,
    fn_idx: usize,
    summaries: &[FnEscapeSummary],
    errors: &mut Vec<CheckError>,
) -> Option<FlowInfo> {
    let func = &mir.functions[fn_idx];
    if func.is_global_init {
        return None;
    }

    let info = propagate_origins(mir, func, summaries);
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
                summaries,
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
    Some(info)
}

#[allow(clippy::too_many_arguments)]
fn check_stmt_escapes(
    source: &str,
    mir: &MirModule,
    func: &MirFn,
    stmt: &MirStmt,
    cur_arena: Option<MirLocalId>,
    summaries: &[FnEscapeSummary],
    info: &FlowInfo,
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
        } => {
            check_list_push_escapes(
                source, mir, func, place, value, *stmt_span, *line, info, cur_line, reported,
                errors,
            );
        }
        MirStmt::LockSet {
            place,
            value,
            span: stmt_span,
            line,
            ..
        } => {
            check_lock_set_escapes(
                source, mir, func, place, value, *stmt_span, *line, info, cur_line, reported,
                errors,
            );
        }
        MirStmt::Call { .. } | MirStmt::CallIndirect { .. } => {
            check_stmt_call_escapes(
                source, mir, func, stmt, cur_arena, summaries, info, cur_line, reported, errors,
            );
        }
        MirStmt::Check { line, .. } | MirStmt::LoanStart { line, .. } if *line > 0 => {
            *cur_line = *line;
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn check_list_push_escapes(
    source: &str,
    mir: &MirModule,
    func: &MirFn,
    place: &Place,
    value: &Operand,
    stmt_span: Span,
    line: u32,
    info: &FlowInfo,
    cur_line: &mut u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    if line > 0 {
        *cur_line = line;
    }
    let span = effective_span(source, stmt_span, *cur_line);
    let vo = operand_origin(mir, func, value, info);
    if vo.is_view {
        if is_fn_type(&value_ty(value)) {
            push_view_slot_error(
                "push_view_list",
                "cannot store a borrowing closure in a list or `Lock`",
                "cannot store a view in a list",
                true,
                span,
                *cur_line,
                reported,
                errors,
            );
        } else if is_owned_slot_place(func, place, &info.owned_slot_locals) {
            report_view_in_owned_slot(span, *cur_line, reported, errors);
        }
    }
    let dest_depth = write_dest_depth(func, place, &info.loan_roots);
    if dest_depth < vo.max_scope {
        report_scope_escape(
            source,
            mir,
            func,
            EscapeSite::Push { place },
            &vo,
            dest_depth,
            info,
            span,
            *cur_line,
            reported,
            errors,
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn check_lock_set_escapes(
    source: &str,
    mir: &MirModule,
    func: &MirFn,
    place: &Place,
    value: &Operand,
    stmt_span: Span,
    line: u32,
    info: &FlowInfo,
    cur_line: &mut u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    if line > 0 {
        *cur_line = line;
    }
    let span = effective_span(source, stmt_span, *cur_line);
    let vo = operand_origin(mir, func, value, info);
    if vo.is_view {
        push_view_slot_error(
            "lock_view",
            "cannot store a borrowing closure in a list or `Lock`",
            "cannot store a view in `Lock`",
            is_fn_type(&value_ty(value)),
            span,
            *cur_line,
            reported,
            errors,
        );
    }
    if vo.max_scope > 0 {
        report_scope_escape(
            source,
            mir,
            func,
            EscapeSite::Lock { ty: &place.ty },
            &vo,
            0,
            info,
            span,
            *cur_line,
            reported,
            errors,
        );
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

#[allow(clippy::too_many_arguments)]
fn check_assign_escapes(
    source: &str,
    mir: &MirModule,
    func: &MirFn,
    place: &Place,
    rvalue: &Rvalue,
    cur_arena: Option<MirLocalId>,
    info: &FlowInfo,
    span: Span,
    line: u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    let rv_orig = rvalue_origin(mir, func, rvalue, &place.ty, cur_arena, span, info);

    check_rvalue_rule2(
        mir, func, place, rvalue, &rv_orig, info, span, line, reported, errors,
    );

    let is_unprojected_temp = place.projections.is_empty()
        && matches!(place.base, PlaceBase::Local(id) if func.locals[id.0].is_temp);
    if !is_unprojected_temp {
        let dest_depth = write_dest_depth(func, place, &info.loan_roots);
        if dest_depth < rv_orig.max_scope {
            report_scope_escape(
                source,
                mir,
                func,
                EscapeSite::Assign { place },
                &rv_orig,
                dest_depth,
                info,
                span,
                line,
                reported,
                errors,
            );
        }
    }

    match rvalue {
        Rvalue::CloneIn { place: src, ty } | Rvalue::TryCloneIn { place: src, ty, .. } => {
            check_clone_in_no_weak(mir, src, ty, span, line, reported, errors);
        }
        Rvalue::ListTryPush {
            place: lp, value, ..
        } => {
            let vo = operand_origin(mir, func, value, info);
            let dest_depth = write_dest_depth(func, lp, &info.loan_roots);
            if dest_depth < vo.max_scope {
                report_scope_escape(
                    source,
                    mir,
                    func,
                    EscapeSite::Push { place: lp },
                    &vo,
                    dest_depth,
                    info,
                    span,
                    line,
                    reported,
                    errors,
                );
            }
        }
        Rvalue::LockReplace {
            place: lp, value, ..
        } => {
            let vo = operand_origin(mir, func, value, info);
            if vo.max_scope > 0 {
                report_scope_escape(
                    source,
                    mir,
                    func,
                    EscapeSite::Lock { ty: &lp.ty },
                    &vo,
                    0,
                    info,
                    span,
                    line,
                    reported,
                    errors,
                );
            }
        }
        Rvalue::LockNew {
            inner_ty, value, ..
        } => {
            let vo = operand_origin(mir, func, value, info);
            if vo.max_scope > 0 {
                report_scope_escape(
                    source,
                    mir,
                    func,
                    EscapeSite::Lock { ty: inner_ty },
                    &vo,
                    0,
                    info,
                    span,
                    line,
                    reported,
                    errors,
                );
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn check_rvalue_rule2(
    mir: &MirModule,
    func: &MirFn,
    dest: &Place,
    rvalue: &Rvalue,
    rv_orig: &Origin,
    info: &FlowInfo,
    span: Span,
    line: u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    let is_handle_init = matches!(
        rvalue,
        Rvalue::RefMakeMut { .. } | Rvalue::RefTryMakeMut { .. } | Rvalue::LockGet { .. }
    );
    if rv_orig.is_view {
        if !is_handle_init && is_owned_slot_place(func, dest, &info.owned_slot_locals) {
            report_view_in_owned_slot(span, line, reported, errors);
        } else if !dest.projections.is_empty() && is_fn_type(&dest.ty) {
            push_view_slot_error(
                "store_view_field",
                "cannot store a borrowing closure in a struct or container",
                "cannot store a view in a struct or container",
                true,
                span,
                line,
                reported,
                errors,
            );
        }
    }

    match rvalue {
        Rvalue::StructLit { struct_id, fields } => {
            check_struct_lit_rule2(
                mir,
                func,
                struct_id.0,
                fields,
                info,
                span,
                line,
                reported,
                errors,
            );
        }
        Rvalue::MakeClosure {
            is_own: true,
            captures,
            ..
        } => check_own_closure_captures(mir, func, captures, info, line, reported, errors),
        Rvalue::ListTryPush {
            place: lp, value, ..
        } => {
            if operand_origin(mir, func, value, info).is_view {
                if is_fn_type(&value_ty(value)) {
                    push_view_slot_error(
                        "store_view_container",
                        "cannot store a borrowing closure in `Option`, `Result`, `ref`, `Lock`, or `[..]T`",
                        "cannot store a view in an owned container",
                        true,
                        span,
                        line,
                        reported,
                        errors,
                    );
                } else if is_owned_slot_place(func, lp, &info.owned_slot_locals) {
                    report_view_in_owned_slot(span, line, reported, errors);
                }
            }
        }
        _ => check_rvalue_operand_rule2(mir, func, rvalue, info, span, line, reported, errors),
    }
}

#[allow(clippy::too_many_arguments)]
fn check_rvalue_operand_rule2(
    mir: &MirModule,
    func: &MirFn,
    rvalue: &Rvalue,
    info: &FlowInfo,
    span: Span,
    line: u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    let (key, closure_msg, view_msg, owned_slot_only, ops): (&str, &str, &str, bool, &[Operand]) =
        match rvalue {
            Rvalue::EnumLit { args, .. } | Rvalue::ArrayLit { elems: args, .. } => (
                "store_view_agg",
                "cannot store a borrowing closure in an enum or array",
                "cannot store a view in an enum or array",
                false,
                args.as_slice(),
            ),
            Rvalue::ListLit { elems, .. } | Rvalue::TryListLit { elems, .. } => (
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
    for op in ops {
        if operand_origin(mir, func, op, info).is_view {
            let is_fn = is_fn_type(&value_ty(op));
            if is_fn || owned_slot_only {
                push_view_slot_error(
                    key,
                    closure_msg,
                    view_msg,
                    is_fn,
                    span,
                    line,
                    reported,
                    errors,
                );
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn check_struct_lit_rule2(
    mir: &MirModule,
    func: &MirFn,
    struct_idx: usize,
    fields: &[(usize, Operand)],
    info: &FlowInfo,
    span: Span,
    line: u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    let sdef = &mir.structs[struct_idx];
    for (fidx, op) in fields {
        let fty = &sdef.fields[*fidx].ty;
        if is_fn_type(fty) && operand_origin(mir, func, op, info).is_view {
            let sname = &sdef.name;
            push_unique(
                errors,
                reported,
                line,
                format!("store_view_struct_{sname}"),
                CheckError::new(
                    format!("cannot store a borrowing closure in struct `{sname}`"),
                    span,
                )
                .with_fix("write `own (...) => ...` so the closure owns its captures"),
            );
        }
    }
}

fn check_own_closure_captures(
    mir: &MirModule,
    func: &MirFn,
    captures: &[MirCaptureInit],
    info: &FlowInfo,
    line: u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    for cap in captures {
        let cap_orig = place_origin(mir, &cap.outer_place, info).join(&operand_origin(
            mir,
            func,
            &cap.operand,
            info,
        ));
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
        } else if cap_orig.is_view {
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

#[allow(clippy::too_many_arguments)]
fn check_return_escapes(
    source: &str,
    mir: &MirModule,
    func: &MirFn,
    term: &Terminator,
    term_span: Span,
    ret_line: u32,
    info: &FlowInfo,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    let Terminator::Return(Some(ret_op)) = term else {
        return;
    };
    let ret_orig = operand_origin(mir, func, ret_op, info);
    if ret_orig.max_scope == 0 {
        return;
    }
    let span = effective_span(source, term_span, ret_line);
    report_scope_escape(
        source,
        mir,
        func,
        EscapeSite::Return {
            ret_ty: &func.return_type,
        },
        &ret_orig,
        0,
        info,
        span,
        ret_line,
        reported,
        errors,
    );
}

#[derive(Clone, Copy)]
enum EscapeSite<'a> {
    Assign { place: &'a Place },
    Push { place: &'a Place },
    Lock { ty: &'a MirType },
    Return { ret_ty: &'a MirType },
}

#[allow(clippy::too_many_arguments)]
fn report_scope_escape(
    source: &str,
    mir: &MirModule,
    func: &MirFn,
    site: EscapeSite<'_>,
    orig: &Origin,
    dest_depth: u32,
    info: &FlowInfo,
    span: Span,
    line: u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    match orig.cause {
        Some(ScopeCause::Arena { holder, alloc_span }) => {
            let check_fix = match site {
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
            report_arena_escape(
                source, func, holder, alloc_span, dest_depth, check_fix, span, line, reported,
                errors,
            );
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
            report_callee_local_escape(
                mir,
                func,
                callee_id,
                invoke_span,
                is_arena,
                kind,
                info,
                span,
                line,
                reported,
                errors,
            );
        }
        Some(ScopeCause::Borrow {
            local: src_id,
            span: _,
            is_closure,
            copy,
        }) => report_borrow_escape(
            mir, func, site, src_id, is_closure, copy, info, span, line, reported, errors,
        ),
        None => push_unique(
            errors,
            reported,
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
    mir: &MirModule,
    func: &MirFn,
    site: EscapeSite<'_>,
    src_id: MirLocalId,
    is_closure: bool,
    copy: BorrowCopy,
    info: &FlowInfo,
    span: Span,
    line: u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    let src = &func.locals[src_id.0];
    let src_desc = if src.is_temp {
        "a temporary value".to_string()
    } else if src.is_param {
        format!("`own` parameter `{}`", src.name)
    } else {
        format!("local `{}`", src.name)
    };
    let site_ty = match site {
        EscapeSite::Assign { place } | EscapeSite::Push { place } => &place.ty,
        EscapeSite::Lock { ty } | EscapeSite::Return { ret_ty: ty } => ty,
    };
    let is_fn = is_closure || is_fn_type(site_ty);

    if copy != BorrowCopy::None && !is_fn {
        report_copy_view_escape(
            mir, func, site, site_ty, src_id, &src_desc, copy, span, line, reported, errors,
        );
        return;
    }

    match site {
        EscapeSite::Return { .. } => {
            report_return_borrow_escape(
                func, src_id, &src_desc, is_fn, span, line, reported, errors,
            );
        }
        EscapeSite::Lock { .. } => {
            report_lock_borrow_escape(func, src_id, &src_desc, is_fn, span, line, reported, errors);
        }
        EscapeSite::Assign { place } | EscapeSite::Push { place } => {
            report_place_borrow_escape(
                func, place, src_id, &src_desc, is_fn, info, span, line, reported, errors,
            );
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn report_copy_view_escape(
    mir: &MirModule,
    func: &MirFn,
    site: EscapeSite<'_>,
    site_ty: &MirType,
    src_id: MirLocalId,
    src_desc: &str,
    copy: BorrowCopy,
    span: Span,
    line: u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    let src = &func.locals[src_id.0];
    let inner_site_ty = strip_ptr(site_ty);
    let what = match inner_site_ty {
        MirType::Option(_) => "an `Option` holding a view",
        MirType::Struct(_) => "a struct holding a view",
        _ => "a value holding a view",
    };
    let clone_call = match copy {
        BorrowCopy::CloneIn => "clone_in(mem.heap)",
        BorrowCopy::Clone | BorrowCopy::None => "clone()",
    };
    let copy_expr = if !src.is_temp {
        match strip_ptr(&src.ty) {
            MirType::List { .. } => format!("{}.{clone_call}", src.name),
            MirType::Array { .. } => format!("{}[..].{clone_call}", src.name),
            _ => format!("v.{clone_call}"),
        }
    } else {
        format!("v.{clone_call}")
    };
    let owned_ty = describe_owned_copy_type(mir, inner_site_ty);
    let hint = if matches!(inner_site_ty, MirType::Option(_)) {
        match site {
            EscapeSite::Return { .. } => format!(
                "return `{owned_ty}` and copy the elements out (for example `Some({copy_expr})`)"
            ),
            EscapeSite::Lock { .. } => format!(
                "store `{owned_ty}` in `Lock` and copy the elements out (for example `Some({copy_expr})`)"
            ),
            EscapeSite::Assign { .. } | EscapeSite::Push { .. } => format!(
                "store `{owned_ty}` and copy the elements out (for example `Some({copy_expr})`)"
            ),
        }
    } else {
        format!(
            "copy the elements out with `{copy_expr}` instead of cloning a value holding a view"
        )
    };
    let mut err =
        CheckError::new(format!("a copy of {what} still borrows {src_desc}"), span).with_fix(hint);
    if !src.is_temp && src.decl_span.end > src.decl_span.start {
        let sec_label = match site {
            EscapeSite::Return { .. } => "local buffer declared here".to_string(),
            _ => format!("`{}` declared here", src.name),
        };
        err = err.with_secondary(src.decl_span, sec_label);
    }
    push_unique(
        errors,
        reported,
        line,
        format!("copy_view_escape_{}", src_id.0),
        err,
    );
}

fn describe_owned_copy_type(mir: &MirModule, ty: &MirType) -> String {
    match ty {
        MirType::View { elem } => format!("[..]{}", describe_owned_copy_type(mir, elem)),
        MirType::Option(inner) => format!("Option[{}]", describe_owned_copy_type(mir, inner)),
        MirType::Result { ok, err } => format!(
            "Result[{}, {}]",
            describe_owned_copy_type(mir, ok),
            describe_owned_copy_type(mir, err)
        ),
        MirType::Ptr(inner) => describe_owned_copy_type(mir, inner),
        other => describe_view_return_type(mir, other),
    }
}

#[allow(clippy::too_many_arguments)]
fn report_return_borrow_escape(
    func: &MirFn,
    src_id: MirLocalId,
    src_desc: &str,
    is_fn: bool,
    span: Span,
    line: u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    let src = &func.locals[src_id.0];
    if is_fn {
        push_unique(
            errors,
            reported,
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
            errors,
            reported,
            line,
            format!("return_own_param_view_{}", src_id.0),
            err,
        );
    } else {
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
            line,
            format!("return_local_view_{}", src_id.0),
            err,
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn report_lock_borrow_escape(
    func: &MirFn,
    src_id: MirLocalId,
    src_desc: &str,
    is_fn: bool,
    span: Span,
    line: u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    let src = &func.locals[src_id.0];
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
        errors,
        reported,
        line,
        format!("lock_borrow_escape_{}", src_id.0),
        err,
    );
}

#[allow(clippy::too_many_arguments)]
fn report_place_borrow_escape(
    func: &MirFn,
    place: &Place,
    src_id: MirLocalId,
    src_desc: &str,
    is_fn: bool,
    info: &FlowInfo,
    span: Span,
    line: u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    let src = &func.locals[src_id.0];
    let root = root_local_of_place(place, &info.loan_roots);
    let is_outer_param = root.is_none_or(|rid| func.locals[rid.0].decl_depth == 0);
    if is_outer_param {
        let param_name = root.map_or("this global", |rid| func.locals[rid.0].name.as_str());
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
        push_unique(errors, reported, line, key, err);
        return;
    }

    if let Some(rid) = root {
        let dest_name = &func.locals[rid.0].name;
        let mut err = if is_fn {
            CheckError::new(
                format!(
                    "borrowing closure cannot escape into outer variable `{dest_name}` (captures inner variable `{}`)",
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
                format!("`{dest_name}` cannot hold a view of a temporary value"),
                span,
            )
            .with_fix(format!(
                "bind the value to a variable before `{dest_name}` so it outlives `{dest_name}`"
            ))
        } else {
            CheckError::new(
                format!(
                    "`{dest_name}` cannot hold a borrow of inner local `{}`",
                    src.name
                ),
                span,
            )
            .with_fix(format!(
                "`{}` is dropped before `{dest_name}`; declare `{}` before `{dest_name}`",
                src.name, src.name
            ))
        };
        if !src.is_temp && src.decl_span.end > src.decl_span.start {
            err = err.with_secondary(src.decl_span, format!("`{}` declared here", src.name));
        }
        let key = if is_fn {
            format!("escape_closure_outer_{dest_name}_{}", src.name)
        } else {
            format!("escape_view_outer_{dest_name}_{}", src_id.0)
        };
        push_unique(errors, reported, line, key, err);
    }
}

#[allow(clippy::too_many_arguments)]
fn push_view_slot_error(
    key: &str,
    closure_msg: &str,
    view_msg: &str,
    is_fn: bool,
    span: Span,
    line: u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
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
        errors,
        reported,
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
        Operand::ConstBool(_) => MirType::Bool,
        Operand::ConstString(_) | Operand::ConstRef(_) => MirType::String,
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
