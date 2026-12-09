use std::collections::HashSet;

use proto_mir::{
    FnId, MirFn, MirLocalId, MirModule, MirStmt, MirType, Operand, ParamMode, Place, PlaceBase,
    Span,
};

use super::origin::{
    ClosureRefInfo, FlowInfo, FnTarget, Origin, ScopeCause, cur_alloc_origin, extract_fn_targets,
    is_fn_type, is_owned_slot_place, operand_origin, owns_nothing, root_local_of_place,
    write_dest_depth,
};
use super::summary::{
    CallSubst, FnEscapeSummary, FnInvokeSummary, WriteTarget, call_arg_origins,
    closure_capture_origins, opaque_stored_worst_case, substitute_invoke, substitute_origin,
};
use super::{EscapeSite, push_view_slot_error, report_scope_escape, value_ty};
use crate::{CheckError, CheckFix, effective_span, line_of_offset, push_unique};

#[derive(Clone, Copy)]
pub(super) enum CallEscapeKind<'a> {
    Assign(&'a Place),
    MutArg(&'a Place),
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
    mut_targets: Vec<Vec<CallerMutTarget>>,
}

#[derive(Clone)]
enum CallerMutTarget {
    Place(Place),
    Shared,
    OwnedSlot,
    CalleeOuter,
}

#[allow(clippy::too_many_arguments)]
pub(super) fn check_stmt_call_escapes(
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
        MirStmt::Call {
            dest,
            callee,
            args,
            span: stmt_span,
            line,
            ..
        } => {
            if *line > 0 {
                *cur_line = *line;
            }
            let Some(cf) = mir.functions.get(callee.0) else {
                return;
            };
            let span = effective_span(source, *stmt_span, *cur_line);
            check_own_borrowing_closure_args(
                mir,
                func,
                Some(cf.name.as_str()),
                args,
                &cf.param_modes,
                info,
                span,
                *cur_line,
                reported,
                errors,
            );
            check_direct_call_summary(
                source,
                mir,
                func,
                dest.as_ref(),
                *callee,
                args,
                cur_arena,
                summaries,
                info,
                span,
                *cur_line,
                reported,
                errors,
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
            let span = effective_span(source, *stmt_span, *cur_line);
            check_own_borrowing_closure_args(
                mir, func, None, args, arg_modes, info, span, *cur_line, reported, errors,
            );
            check_indirect_call_summary(
                source,
                mir,
                func,
                dest.as_ref(),
                callee,
                args,
                arg_modes,
                cur_arena,
                summaries,
                info,
                span,
                *cur_line,
                reported,
                errors,
            );
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn check_direct_call_summary(
    source: &str,
    mir: &MirModule,
    func: &MirFn,
    dest: Option<&Place>,
    callee: FnId,
    args: &[Operand],
    cur_arena: Option<MirLocalId>,
    summaries: &[FnEscapeSummary],
    info: &FlowInfo,
    span: Span,
    line: u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    let (Some(cf), Some(csum)) = (mir.functions.get(callee.0), summaries.get(callee.0)) else {
        return;
    };
    let (arg_vals, arg_borrows, _) = call_arg_origins(mir, func, args, info);
    let ctx_alloc = cur_alloc_origin(func, cur_arena, span);
    let subst = CallSubst::direct(&arg_vals, &arg_borrows, &cf.param_modes, &ctx_alloc);

    check_summary_view_forbidden_params(
        Some(cf.name.as_str()),
        csum,
        &arg_vals,
        span,
        line,
        reported,
        errors,
    );

    if let Some(d) = dest
        && !is_unprojected_temp(func, d)
        && !owns_nothing(mir, &d.ty)
    {
        let ret_orig = substitute_origin(&csum.ret_origin, &subst);
        check_call_dest_write(
            source, mir, func, d, &ret_orig, info, span, line, reported, errors,
        );
    }

    check_direct_call_mut_and_shared(
        source, mir, func, csum, args, &subst, info, span, line, reported, errors,
    );

    for (k, inv_opt) in csum.fn_invoke_origins.iter().enumerate() {
        let Some(inv) = inv_opt else { continue };
        let Some(cb_arg) = args.get(k) else { continue };
        let caller_inv = build_caller_invoke(inv, &subst, |t, out| match t {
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
            WriteTarget::Capture(_) => {}
        });
        let mut visited = HashSet::new();
        check_fn_invoke_escapes(
            source,
            mir,
            func,
            cb_arg,
            &caller_inv,
            summaries,
            info,
            span,
            line,
            &mut visited,
            reported,
            errors,
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn check_direct_call_mut_and_shared(
    source: &str,
    mir: &MirModule,
    func: &MirFn,
    csum: &FnEscapeSummary,
    args: &[Operand],
    subst: &CallSubst<'_>,
    info: &FlowInfo,
    span: Span,
    line: u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    for (k, mo) in csum.mut_write_origins.iter().enumerate() {
        if *mo == Origin::empty() {
            continue;
        }
        let Some(Operand::AddrOf(ap) | Operand::Copy(ap) | Operand::Move(ap)) = args.get(k) else {
            continue;
        };
        let written = substitute_origin(mo, subst);
        if written.is_view && is_owned_slot_place(func, ap, &info.owned_slot_locals) {
            report_view_in_owned_slot(span, line, reported, errors);
        }
        let dest_depth = write_dest_depth(func, ap, &info.loan_roots);
        if dest_depth < written.max_scope {
            report_call_origin_escape(
                source,
                mir,
                func,
                CallEscapeKind::MutArg(ap),
                &written,
                dest_depth,
                info,
                span,
                line,
                reported,
                errors,
            );
        }
    }

    if csum.shared_write_origin != Origin::empty() {
        let shared = substitute_origin(&csum.shared_write_origin, subst);
        if shared.max_scope > 0 {
            report_call_origin_escape(
                source,
                mir,
                func,
                CallEscapeKind::SharedLock,
                &shared,
                0,
                info,
                span,
                line,
                reported,
                errors,
            );
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn check_indirect_call_summary(
    source: &str,
    mir: &MirModule,
    func: &MirFn,
    dest: Option<&Place>,
    callee: &Operand,
    args: &[Operand],
    arg_modes: &[ParamMode],
    cur_arena: Option<MirLocalId>,
    summaries: &[FnEscapeSummary],
    info: &FlowInfo,
    span: Span,
    line: u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    let (arg_vals, arg_borrows, arg_tys) = call_arg_origins(mir, func, args, info);
    let ctx_alloc = cur_alloc_origin(func, cur_arena, span);
    let (targets, is_opaque_stored) = extract_fn_targets(callee, info);
    if is_opaque_stored || targets.is_empty() {
        for (ao, &mode) in arg_vals.iter().zip(arg_modes.iter()) {
            if mode == ParamMode::Own && ao.is_view {
                report_view_in_owned_slot_param(None, span, line, reported, errors);
            }
        }
    }
    let callee_place = match callee {
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => Some(p),
        _ => None,
    };

    if let Some(d) = dest
        && !is_unprojected_temp(func, d)
        && !owns_nothing(mir, &d.ty)
    {
        let mut ret_acc = Origin::empty();
        let mut needs_fallback = is_opaque_stored || targets.is_empty();
        for target in &targets {
            match target {
                FnTarget::DirectFn(cid) => {
                    if let (Some(cf), Some(csum)) = (mir.functions.get(cid.0), summaries.get(cid.0))
                    {
                        let subst =
                            CallSubst::direct(&arg_vals, &arg_borrows, &cf.param_modes, &ctx_alloc);
                        ret_acc = ret_acc.join(&substitute_origin(&csum.ret_origin, &subst));
                    }
                }
                FnTarget::Closure(cr) => {
                    if let (Some(cf), Some(csum)) =
                        (mir.functions.get(cr.fn_id.0), summaries.get(cr.fn_id.0))
                    {
                        let (cap_vals, cap_borrows) =
                            closure_capture_origins(mir, func, cr, callee_place, info);
                        let subst = CallSubst {
                            arg_vals: &arg_vals,
                            arg_borrows: &arg_borrows,
                            param_modes: &cf.param_modes,
                            cap_vals: &cap_vals,
                            cap_borrows: &cap_borrows,
                            ctx_alloc: &ctx_alloc,
                        };
                        ret_acc = ret_acc.join(&substitute_origin(&csum.ret_origin, &subst));
                    }
                }
                FnTarget::Param(_) | FnTarget::ClosureParam(_) => needs_fallback = true,
            }
        }
        if needs_fallback {
            let mut worst = opaque_stored_worst_case(mir, &arg_vals, &arg_tys, &ctx_alloc);
            if mir.is_view_type(&d.ty) || matches!(d.ty, MirType::Cap(_)) {
                for (ab, &mode) in arg_borrows.iter().zip(arg_modes) {
                    if mode != ParamMode::Own {
                        worst = worst.join(ab);
                    }
                }
                worst.is_view = true;
            }
            ret_acc = ret_acc.join(&worst);
        }
        check_call_dest_write(
            source, mir, func, d, &ret_acc, info, span, line, reported, errors,
        );
    }

    let mut mut_targets = vec![Vec::new(); args.len()];
    for (i, (arg, &mode)) in args.iter().zip(arg_modes).enumerate() {
        if mode == ParamMode::Mut
            && let Operand::AddrOf(ap) | Operand::Copy(ap) | Operand::Move(ap) = arg
        {
            mut_targets[i].push(CallerMutTarget::Place(ap.clone()));
        }
    }
    let caller_inv = CallerInvoke {
        alloc_origin: ctx_alloc,
        arg_origins: arg_vals,
        arg_borrow_origins: arg_borrows,
        mut_targets,
    };
    let mut visited = HashSet::new();
    check_fn_invoke_escapes(
        source,
        mir,
        func,
        callee,
        &caller_inv,
        summaries,
        info,
        span,
        line,
        &mut visited,
        reported,
        errors,
    );
}

#[allow(clippy::too_many_arguments)]
fn check_fn_invoke_escapes(
    source: &str,
    mir: &MirModule,
    func: &MirFn,
    cb_op: &Operand,
    inv: &CallerInvoke,
    summaries: &[FnEscapeSummary],
    info: &FlowInfo,
    span: Span,
    line: u32,
    visited: &mut HashSet<FnId>,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    let (targets, is_opaque_stored) = extract_fn_targets(cb_op, info);
    let callee_place = match cb_op {
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => Some(p),
        _ => None,
    };

    for target in &targets {
        match target {
            FnTarget::DirectFn(cid) => {
                if visited.insert(*cid) {
                    check_concrete_fn_invoke(
                        source, mir, func, *cid, None, None, inv, summaries, info, span, line,
                        visited, reported, errors,
                    );
                    visited.remove(cid);
                }
            }
            FnTarget::Closure(cr) => {
                if visited.insert(cr.fn_id) {
                    check_concrete_fn_invoke(
                        source,
                        mir,
                        func,
                        cr.fn_id,
                        Some(cr),
                        callee_place,
                        inv,
                        summaries,
                        info,
                        span,
                        line,
                        visited,
                        reported,
                        errors,
                    );
                    visited.remove(&cr.fn_id);
                }
            }
            FnTarget::Param(_) | FnTarget::ClosureParam(_) => {}
        }
    }

    if is_opaque_stored || targets.is_empty() {
        let mut worst_owned = inv.alloc_origin.clone();
        let mut worst_all = inv.alloc_origin.clone();
        for ao in &inv.arg_origins {
            worst_all = worst_all.join(ao);
            if !ao.is_view {
                worst_owned = worst_owned.join(ao);
            }
        }
        if worst_owned.max_scope > 0 {
            report_call_origin_escape(
                source,
                mir,
                func,
                CallEscapeKind::OpaqueFn,
                &worst_owned,
                0,
                info,
                span,
                line,
                reported,
                errors,
            );
        }
        for targets_for_arg in &inv.mut_targets {
            for t in targets_for_arg {
                let written = match t {
                    CallerMutTarget::Place(ap) if mir.is_view_type(&ap.ty) => &worst_all,
                    _ => &worst_owned,
                };
                check_caller_mut_targets(
                    source,
                    mir,
                    func,
                    std::slice::from_ref(t),
                    written,
                    info,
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
fn check_concrete_fn_invoke(
    source: &str,
    mir: &MirModule,
    func: &MirFn,
    cid: FnId,
    cr: Option<&ClosureRefInfo>,
    callee_place: Option<&Place>,
    inv: &CallerInvoke,
    summaries: &[FnEscapeSummary],
    info: &FlowInfo,
    span: Span,
    line: u32,
    visited: &mut HashSet<FnId>,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    let (Some(cf), Some(csum)) = (mir.functions.get(cid.0), summaries.get(cid.0)) else {
        return;
    };
    let (cap_vals, cap_borrows) = match cr {
        Some(c) => closure_capture_origins(mir, func, c, callee_place, info),
        None => (Vec::new(), Vec::new()),
    };
    let subst = CallSubst {
        arg_vals: &inv.arg_origins,
        arg_borrows: &inv.arg_borrow_origins,
        param_modes: &cf.param_modes,
        cap_vals: &cap_vals,
        cap_borrows: &cap_borrows,
        ctx_alloc: &inv.alloc_origin,
    };

    check_summary_view_forbidden_params(
        Some(cf.name.as_str()),
        csum,
        &inv.arg_origins,
        span,
        line,
        reported,
        errors,
    );

    if let Some(c) = cr {
        check_closure_capture_writes_and_invokes(
            source,
            mir,
            func,
            c,
            callee_place,
            csum,
            &subst,
            inv,
            summaries,
            info,
            span,
            line,
            visited,
            reported,
            errors,
        );
    }

    for (m, mo) in csum.mut_write_origins.iter().enumerate() {
        if *mo == Origin::empty() {
            continue;
        }
        let written = substitute_origin(mo, &subst);
        if let Some(targets_for_arg) = inv.mut_targets.get(m) {
            check_caller_mut_targets(
                source,
                mir,
                func,
                targets_for_arg,
                &written,
                info,
                span,
                line,
                reported,
                errors,
            );
        }
    }

    if csum.shared_write_origin != Origin::empty() {
        let shared = substitute_origin(&csum.shared_write_origin, &subst);
        if shared.max_scope > 0 {
            report_call_origin_escape(
                source,
                mir,
                func,
                CallEscapeKind::SharedLock,
                &shared,
                0,
                info,
                span,
                line,
                reported,
                errors,
            );
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn check_closure_capture_writes_and_invokes(
    source: &str,
    mir: &MirModule,
    func: &MirFn,
    c: &ClosureRefInfo,
    callee_place: Option<&Place>,
    csum: &FnEscapeSummary,
    subst: &CallSubst<'_>,
    inv: &CallerInvoke,
    summaries: &[FnEscapeSummary],
    info: &FlowInfo,
    span: Span,
    line: u32,
    visited: &mut HashSet<FnId>,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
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
                    .is_some_and(|p| is_owned_slot_place(func, p, &info.owned_slot_locals)))
        {
            report_view_in_owned_slot(span, line, reported, errors);
        }
        let dest_depth = if c.is_own {
            c.owner_depth
        } else {
            c.capture_depths.get(a).copied().unwrap_or(0)
        };
        if dest_depth < written.max_scope {
            let kind = if c.is_own {
                callee_place.map_or(CallEscapeKind::SharedLock, CallEscapeKind::ClosureCapture)
            } else {
                c.capture_places
                    .get(a)
                    .map_or(CallEscapeKind::SharedLock, CallEscapeKind::ClosureCapture)
            };
            report_call_origin_escape(
                source, mir, func, kind, &written, dest_depth, info, span, line, reported, errors,
            );
        }
    }
    for (a, cap_inv_opt) in csum.capture_fn_invoke_origins.iter().enumerate() {
        let Some(cap_inv) = cap_inv_opt else { continue };
        let Some(cap_place) = c.capture_places.get(a) else {
            continue;
        };
        let next_inv = build_caller_invoke(cap_inv, subst, |t, out| match t {
            WriteTarget::Shared => out.push(CallerMutTarget::Shared),
            WriteTarget::OwnedSlot => out.push(CallerMutTarget::OwnedSlot),
            WriteTarget::CalleeOuter => out.push(CallerMutTarget::CalleeOuter),
            WriteTarget::MutParam(j) => {
                if let Some(caller_targets) = inv.mut_targets.get(j) {
                    out.extend(caller_targets.iter().cloned());
                }
            }
            WriteTarget::Capture(b) => {
                let place = if c.is_own {
                    callee_place
                } else {
                    c.capture_places.get(b)
                };
                if let Some(p) = place {
                    out.push(CallerMutTarget::Place(p.clone()));
                }
            }
        });
        let cap_op = Operand::Copy(cap_place.clone());
        check_fn_invoke_escapes(
            source, mir, func, &cap_op, &next_inv, summaries, info, span, line, visited, reported,
            errors,
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn check_caller_mut_targets(
    source: &str,
    mir: &MirModule,
    func: &MirFn,
    targets: &[CallerMutTarget],
    written: &Origin,
    info: &FlowInfo,
    span: Span,
    line: u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    for t in targets {
        match t {
            CallerMutTarget::Place(ap) => {
                if written.is_view && is_owned_slot_place(func, ap, &info.owned_slot_locals) {
                    report_view_in_owned_slot(span, line, reported, errors);
                }
                let dest_depth = write_dest_depth(func, ap, &info.loan_roots);
                if dest_depth < written.max_scope {
                    report_call_origin_escape(
                        source,
                        mir,
                        func,
                        CallEscapeKind::MutArg(ap),
                        written,
                        dest_depth,
                        info,
                        span,
                        line,
                        reported,
                        errors,
                    );
                }
            }
            CallerMutTarget::Shared => {
                if written.is_view {
                    report_view_in_owned_slot(span, line, reported, errors);
                }
                if written.max_scope > 0 {
                    report_call_origin_escape(
                        source,
                        mir,
                        func,
                        CallEscapeKind::SharedLock,
                        written,
                        0,
                        info,
                        span,
                        line,
                        reported,
                        errors,
                    );
                }
            }
            CallerMutTarget::OwnedSlot => {
                if written.is_view {
                    report_view_in_owned_slot(span, line, reported, errors);
                }
            }
            CallerMutTarget::CalleeOuter => {
                if written.max_scope > 0 {
                    report_call_origin_escape(
                        source,
                        mir,
                        func,
                        CallEscapeKind::CalleeOuter,
                        written,
                        0,
                        info,
                        span,
                        line,
                        reported,
                        errors,
                    );
                }
            }
        }
    }
}

fn build_caller_invoke(
    inv: &FnInvokeSummary,
    subst: &CallSubst<'_>,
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
        mut_targets,
    }
}

#[allow(clippy::too_many_arguments)]
fn check_call_dest_write(
    source: &str,
    mir: &MirModule,
    func: &MirFn,
    dest: &Place,
    ret_orig: &Origin,
    info: &FlowInfo,
    span: Span,
    line: u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    if ret_orig.is_view {
        if is_owned_slot_place(func, dest, &info.owned_slot_locals) {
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
    let dest_depth = write_dest_depth(func, dest, &info.loan_roots);
    if dest_depth < ret_orig.max_scope {
        report_call_origin_escape(
            source,
            mir,
            func,
            CallEscapeKind::Assign(dest),
            ret_orig,
            dest_depth,
            info,
            span,
            line,
            reported,
            errors,
        );
    }
}

fn is_unprojected_temp(func: &MirFn, place: &Place) -> bool {
    place.projections.is_empty()
        && matches!(place.base, PlaceBase::Local(id) if func.locals[id.0].is_temp)
}

pub(super) fn report_view_in_owned_slot(
    span: Span,
    line: u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    push_unique(
        errors,
        reported,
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
    callee_name: Option<&str>,
    span: Span,
    line: u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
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
        errors,
        reported,
        line,
        "view_in_owned_slot_param".to_string(),
        CheckError::new(msg, span).with_check_fix(CheckFix::ViewInOwnedSlotParam),
    );
}

fn check_summary_view_forbidden_params(
    callee_name: Option<&str>,
    csum: &FnEscapeSummary,
    arg_vals: &[Origin],
    span: Span,
    line: u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    for (k, &forbidden) in csum.view_forbidden_params.iter().enumerate() {
        if forbidden && arg_vals.get(k).is_some_and(|ao| ao.is_view) {
            report_view_in_owned_slot_param(callee_name, span, line, reported, errors);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn check_own_borrowing_closure_args(
    mir: &MirModule,
    func: &MirFn,
    callee_name: Option<&str>,
    args: &[Operand],
    modes: &[ParamMode],
    info: &FlowInfo,
    span: Span,
    line: u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    for (arg, &mode) in args.iter().zip(modes.iter()) {
        if mode != ParamMode::Own || !is_fn_type(&value_ty(arg)) {
            continue;
        }
        let ao = operand_origin(mir, func, arg, info);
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
            errors,
            reported,
            line,
            key,
            CheckError::new(msg, span).with_fix("write `own (...) => ...` to move its captures"),
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn report_call_origin_escape(
    source: &str,
    mir: &MirModule,
    func: &MirFn,
    kind: CallEscapeKind<'_>,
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
            let fix = match kind {
                CallEscapeKind::Assign(p) => {
                    if is_clonable_ty(&p.ty) {
                        Some(CheckFix::ArenaCloneExpr)
                    } else {
                        None
                    }
                }
                CallEscapeKind::MutArg(_) | CallEscapeKind::CalleeOuter => {
                    Some(CheckFix::ArenaCallMut)
                }
                CallEscapeKind::ClosureCapture(_) => Some(CheckFix::ArenaCallClosure),
                CallEscapeKind::SharedLock => Some(CheckFix::ArenaCallLock),
                CallEscapeKind::OpaqueFn => Some(CheckFix::ArenaOpaqueFnCall),
            };
            report_arena_escape(
                source, func, holder, alloc_span, dest_depth, fix, span, line, reported, errors,
            );
        }
        Some(ScopeCause::CalleeLocal {
            callee_id,
            invoke_span,
            is_arena,
        }) => {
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
        _ => {
            let site = match kind {
                CallEscapeKind::Assign(place)
                | CallEscapeKind::MutArg(place)
                | CallEscapeKind::ClosureCapture(place) => EscapeSite::Assign { place },
                CallEscapeKind::SharedLock
                | CallEscapeKind::OpaqueFn
                | CallEscapeKind::CalleeOuter => EscapeSite::Lock { ty: &MirType::Void },
            };
            report_scope_escape(
                source, mir, func, site, orig, dest_depth, info, span, line, reported, errors,
            );
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn report_callee_local_escape(
    mir: &MirModule,
    func: &MirFn,
    callee_id: FnId,
    invoke_span: Span,
    is_arena: bool,
    kind: CallEscapeKind<'_>,
    info: &FlowInfo,
    span: Span,
    line: u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    let callee_name = mir
        .functions
        .get(callee_id.0)
        .map_or("callee", |f| f.name.as_str());
    let dest_name = match kind {
        CallEscapeKind::Assign(p)
        | CallEscapeKind::MutArg(p)
        | CallEscapeKind::ClosureCapture(p) => root_local_of_place(p, &info.loan_roots)
            .map(|id| func.locals[id.0].name.as_str())
            .unwrap_or("this global"),
        CallEscapeKind::SharedLock => "Lock",
        CallEscapeKind::OpaqueFn => "stored function value",
        CallEscapeKind::CalleeOuter => "outer variable",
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
    if let CallEscapeKind::Assign(p) | CallEscapeKind::MutArg(p) | CallEscapeKind::ClosureCapture(p) =
        kind
        && let Some(rid) = root_local_of_place(p, &info.loan_roots)
    {
        let loc = &func.locals[rid.0];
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
        errors,
        reported,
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

#[allow(clippy::too_many_arguments)]
pub(super) fn report_arena_escape(
    source: &str,
    func: &MirFn,
    holder: MirLocalId,
    alloc_span: Span,
    dest_depth: u32,
    check_fix: Option<CheckFix>,
    span: Span,
    line: u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    let h = &func.locals[holder.0];
    if dest_depth >= h.decl_depth {
        return;
    }
    let alloc_span = if alloc_span.end > alloc_span.start {
        alloc_span
    } else {
        h.decl_span
    };
    let mut err = CheckError::new("value cannot leave the arena block", span);
    if alloc_span.end > alloc_span.start {
        err = err.with_secondary(alloc_span, "allocated in the arena");
    }
    let same_line = alloc_span.end > alloc_span.start
        && h.decl_span.end > h.decl_span.start
        && line_of_offset(source, alloc_span.start) == line_of_offset(source, h.decl_span.start);
    if h.decl_span.end > h.decl_span.start && !same_line {
        err = err.with_secondary(h.decl_span, "arena block starts here");
    }
    if let Some(kind) = check_fix {
        err = err.with_check_fix(kind);
    }
    push_unique(
        errors,
        reported,
        line,
        format!("arena_escape_{}", holder.0),
        err,
    );
}
