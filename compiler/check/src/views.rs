//! Second-class views, view structs, returned read-only views, and borrowing closures
//! (`TYP-09`, `EXP-14`).

use std::collections::{HashMap, HashSet};

use proto_mir::{
    MirFn, MirLocalId, MirModule, MirStmt, MirType, Operand, ParamMode, Place, PlaceBase, Rvalue,
    Span, Terminator,
};

use crate::{CheckError, effective_span, line_of_offset, span_of_line};

/// Provenance of a view `[]T` or `Option[[]T]` value: whether it borrows a parameter's buffer
/// (legal to return from a function) or a local stack/owned buffer (forbidden to return/escape).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ViewOrigin {
    /// Borrows from a function parameter buffer (or `None` / empty view).
    Param,
    /// Borrows from a local variable inside the current function.
    Local(MirLocalId),
}

impl ViewOrigin {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Local(id), _) | (_, Self::Local(id)) => Self::Local(id),
            (Self::Param, Self::Param) => Self::Param,
        }
    }
}

pub(crate) fn check_fn_views(
    source: &str,
    mir: &MirModule,
    fn_idx: usize,
    errors: &mut Vec<CheckError>,
) {
    let func = &mir.functions[fn_idx];
    if func.is_global_init {
        return;
    }

    // 1. Return type check (`TYP-09`): functions may return read-only `[]T` or `Option[[]T]`,
    //    never view structs or other view-containing aggregates.
    if !is_allowed_return_type(mir, &func.return_type) {
        let desc = describe_view_return_type(mir, &func.return_type);
        let sig_span = span_of_line(source, line_of_offset(source, func.span.start));
        errors.push(
            CheckError::new(
                format!("cannot return view type `{desc}` from `{}`", func.name),
                sig_span,
            )
            .with_note("functions may only return read-only `[]T` or `Option[[]T]`; view structs cannot be returned")
            .with_fix("return an owned type such as `[..]T`, or pass a view struct into a `with` block"),
        );
    }

    // 2. View structs may exist only as parameters or bound in `with` (`TYP-09`),
    //    never as ordinary local variables.
    for loc in &func.locals {
        if loc.is_param || loc.is_temp || loc.is_with_loan {
            continue;
        }
        if contains_view_struct(mir, &loc.ty) {
            let sname = first_view_struct_name(mir, &loc.ty).unwrap_or_else(|| "view struct".to_string());
            errors.push(
                CheckError::new(
                    format!(
                        "view struct `{sname}` cannot be stored in ordinary local `{}`",
                        loc.name
                    ),
                    loc.decl_span,
                )
                .with_note("view structs hold temporary borrows and can only exist as parameters or in `with`")
                .with_fix(format!("bind it with `with {} := {sname}{{...}} {{ ... }}`", loc.name)),
            );
        }
    }

    // 3. Track borrowing-closure locals, their max capture depth (`C-10`), and view provenance (`C-07`).
    let mut borrowing_closures: HashSet<MirLocalId> = HashSet::new();
    let mut closure_cap_depth: HashMap<MirLocalId, (u32, String)> = HashMap::new();
    let mut view_origins: HashMap<MirLocalId, ViewOrigin> = HashMap::new();

    // Parameters:
    // - Non-`own` `fn(...)` params may receive a borrowing closure, so treat them as borrowing views.
    // - Buffer/view/view-struct params have `ViewOrigin::Param`.
    for (&pid, &mode) in func.params.iter().zip(func.param_modes.iter()) {
        let pty = strip_ptr(&func.locals[pid.0].ty);
        if matches!(pty, MirType::Fn { .. }) && mode != ParamMode::Own {
            borrowing_closures.insert(pid);
        }
        view_origins.insert(pid, ViewOrigin::Param);
    }
    // Closure captures in borrowing closures borrow outer state (not returnable as local views).
    for cap in &func.closure_captures {
        view_origins.insert(cap.local, ViewOrigin::Param);
    }
    // User locals start as `ViewOrigin::Local(id)` for their own buffer.
    for loc in &func.locals {
        if !loc.is_param && !loc.is_temp {
            view_origins.entry(loc.id).or_insert(ViewOrigin::Local(loc.id));
        }
    }

    // Fixed-point propagation of `borrowing_closures`, `closure_cap_depth`, and `view_origins`.
    for _ in 0..8 {
        let mut changed = false;
        for bb in &func.blocks {
            for stmt in &bb.stmts {
                match stmt {
                    MirStmt::Assign { place, rvalue, .. }
                        if place.projections.is_empty()
                            && let PlaceBase::Local(dest_id) = place.base =>
                    {
                        if rvalue_is_borrowing_closure(rvalue, &borrowing_closures)
                            && borrowing_closures.insert(dest_id)
                        {
                            changed = true;
                        }
                        if let Some((depth, cname)) =
                            rvalue_closure_cap_depth(func, rvalue, &closure_cap_depth)
                        {
                            let replace = match closure_cap_depth.get(&dest_id) {
                                Some((prev_d, _)) => depth > *prev_d,
                                None => true,
                            };
                            if replace {
                                closure_cap_depth.insert(dest_id, (depth, cname));
                                changed = true;
                            }
                        }
                        if let Some(orig) = rvalue_view_origin(mir, func, rvalue, &view_origins) {
                            let next = match view_origins.get(&dest_id) {
                                Some(&prev)
                                    if !func.locals[dest_id.0].is_temp
                                        && prev == ViewOrigin::Local(dest_id)
                                        && mir.is_view_type(&func.locals[dest_id.0].ty) =>
                                {
                                    orig
                                }
                                Some(&prev) => prev.join(orig),
                                None => orig,
                            };
                            if view_origins.get(&dest_id) != Some(&next) {
                                view_origins.insert(dest_id, next);
                                changed = true;
                            }
                        }
                    }
                    // `C-07`: propagate view provenance through calls returning `[]T` / `Option[[]T]`.
                    MirStmt::Call {
                        dest: Some(d),
                        args,
                        ..
                    }
                    | MirStmt::CallIndirect {
                        dest: Some(d),
                        args,
                        ..
                    } if d.projections.is_empty()
                        && let PlaceBase::Local(dest_id) = d.base
                        && mir.is_view_type(&d.ty) =>
                    {
                        if let Some(orig) = call_args_view_origin(mir, func, args, &view_origins) {
                            let next = match view_origins.get(&dest_id) {
                                Some(&prev)
                                    if !func.locals[dest_id.0].is_temp
                                        && prev == ViewOrigin::Local(dest_id) =>
                                {
                                    orig
                                }
                                Some(&prev) => prev.join(orig),
                                None => orig,
                            };
                            if view_origins.get(&dest_id) != Some(&next) {
                                view_origins.insert(dest_id, next);
                                changed = true;
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        if !changed {
            break;
        }
    }

    // 4. Enforce non-escaping rules on every statement and terminator.
    let fn_start_line = line_of_offset(source, func.span.start);
    let mut reported: HashSet<(u32, String)> = HashSet::new();

    for bb in &func.blocks {
        let mut cur_line = fn_start_line;
        for stmt in &bb.stmts {
            match stmt {
                MirStmt::Assign {
                    place,
                    rvalue,
                    span: stmt_span,
                    line,
                } => {
                    if *line > 0 {
                        cur_line = *line;
                    }
                    let span = effective_span(source, *stmt_span, cur_line);

                    // Storing a borrowing closure into a struct, list, ref, lock, or array.
                    check_rvalue_stores(
                        mir,
                        func,
                        rvalue,
                        &borrowing_closures,
                        &view_origins,
                        span,
                        cur_line,
                        &mut reported,
                        errors,
                    );

                    // Escaping a borrowing closure or local-borrowing view via a `mut` parameter (`*p = ...`).
                    if let PlaceBase::Deref(ptr_id) = place.base
                        && func.params.contains(&ptr_id)
                    {
                        let param_name = &func.locals[ptr_id.0].name;
                        if rvalue_is_borrowing_closure(rvalue, &borrowing_closures) {
                            push_unique(
                                errors,
                                &mut reported,
                                cur_line,
                                format!("escape_closure_{param_name}"),
                                CheckError::new(
                                    format!(
                                        "cannot store a borrowing closure into `mut` parameter `{param_name}`"
                                    ),
                                    span,
                                )
                                .with_note("borrowing closures are temporary views and cannot escape their scope")
                                .with_fix("write `own (...) => ...` to move its captures"),
                            );
                        }
                        if mir.is_view_type(&place.ty)
                            && let Some(ViewOrigin::Local(src_id)) =
                                rvalue_view_origin(mir, func, rvalue, &view_origins)
                        {
                            let src = &func.locals[src_id.0];
                            let src_desc = if src.is_temp {
                                "a temporary value".to_string()
                            } else {
                                format!("local `{}`", src.name)
                            };
                            let mut err = CheckError::new(
                                format!(
                                    "cannot store a view of {src_desc} into `mut` parameter `{param_name}`"
                                ),
                                span,
                            )
                            .with_note("local buffers are freed when this function returns")
                            .with_fix("borrow from a parameter instead of a local variable");
                            if !src.is_temp && src.decl_span.end > src.decl_span.start {
                                err = err.with_secondary(src.decl_span, "local declared here");
                            }
                            push_unique(
                                errors,
                                &mut reported,
                                cur_line,
                                format!("escape_view_{param_name}_{}", src_id.0),
                                err,
                            );
                        }
                    }

                    // `C-10`: Escaping a borrowing closure into an outer `mut` local whose scope
                    // outlives one of the closure's captured inner variables.
                    if place.projections.is_empty()
                        && let PlaceBase::Local(dest_id) = place.base
                        && !func.locals[dest_id.0].is_temp
                        && let Some((cap_depth, cap_name)) =
                            rvalue_closure_cap_depth(func, rvalue, &closure_cap_depth)
                        && func.locals[dest_id.0].scope_depth < cap_depth
                    {
                        let dest_name = &func.locals[dest_id.0].name;
                        push_unique(
                            errors,
                            &mut reported,
                            cur_line,
                            format!("escape_closure_outer_{dest_name}_{cap_name}"),
                            CheckError::new(
                                format!(
                                    "borrowing closure cannot escape into outer variable `{dest_name}` (captures inner variable `{cap_name}`)"
                                ),
                                span,
                            )
                            .with_note("borrowing closures cannot outlive the scope of any variable they borrow")
                            .with_fix(format!(
                                "write `own (...) => ...` to move its captures, or declare `{cap_name}` in the outer scope"
                            )),
                        );
                    }

                    // Storing a borrowing closure into a field of an owned struct local (`s.cb = f`).
                    if !place.projections.is_empty()
                        && rvalue_is_borrowing_closure(rvalue, &borrowing_closures)
                    {
                        push_unique(
                            errors,
                            &mut reported,
                            cur_line,
                            "store_closure_field".to_string(),
                            CheckError::new("cannot store a borrowing closure in a struct or container", span)
                                .with_note("borrowing closures are views and cannot outlive their borrows")
                                .with_fix("write `own (...) => ...` so the closure owns its captures"),
                        );
                    }
                }
                MirStmt::ListPush {
                    value,
                    span: stmt_span,
                    line,
                    ..
                }
                | MirStmt::LockSet {
                    value,
                    span: stmt_span,
                    line,
                    ..
                } => {
                    if *line > 0 {
                        cur_line = *line;
                    }
                    let span = effective_span(source, *stmt_span, cur_line);
                    if operand_is_borrowing_closure(value, &borrowing_closures) {
                        push_unique(
                            errors,
                            &mut reported,
                            cur_line,
                            "push_borrowing_closure".to_string(),
                            CheckError::new(
                                "cannot store a borrowing closure in a list or `Lock`",
                                span,
                            )
                            .with_note("borrowing closures are temporary views and cannot be stored")
                            .with_fix("write `own (...) => ...` so the closure owns its captures"),
                        );
                    }
                }
                MirStmt::Call {
                    callee,
                    args,
                    span: stmt_span,
                    line,
                    ..
                } => {
                    if *line > 0 {
                        cur_line = *line;
                    }
                    let span = effective_span(source, *stmt_span, cur_line);
                    if let Some(callee_fn) = mir.functions.get(callee.0) {
                        for (arg, &mode) in args.iter().zip(callee_fn.param_modes.iter()) {
                            if mode == ParamMode::Own
                                && operand_is_borrowing_closure(arg, &borrowing_closures)
                            {
                                push_unique(
                                    errors,
                                    &mut reported,
                                    cur_line,
                                    "own_borrowing_closure".to_string(),
                                    CheckError::new(
                                        format!(
                                            "borrowing closure cannot be passed to `own` parameter of `{}`",
                                            callee_fn.name
                                        ),
                                        span,
                                    )
                                    .with_note("borrowing closures are views and cannot be moved or stored")
                                    .with_fix("write `own (...) => ...` to move its captures"),
                                );
                            }
                        }
                    }
                }
                MirStmt::CallIndirect {
                    args,
                    arg_modes,
                    span: stmt_span,
                    line,
                    ..
                } => {
                    if *line > 0 {
                        cur_line = *line;
                    }
                    let span = effective_span(source, *stmt_span, cur_line);
                    for (arg, &mode) in args.iter().zip(arg_modes.iter()) {
                        if mode == ParamMode::Own
                            && operand_is_borrowing_closure(arg, &borrowing_closures)
                        {
                            push_unique(
                                errors,
                                &mut reported,
                                cur_line,
                                "own_borrowing_closure_indirect".to_string(),
                                CheckError::new(
                                    "borrowing closure cannot be passed to an `own` parameter",
                                    span,
                                )
                                .with_fix("write `own (...) => ...` to move its captures"),
                            );
                        }
                    }
                }
                MirStmt::Check { line, .. } | MirStmt::LoanStart { line, .. } if *line > 0 => {
                    cur_line = *line;
                }
                _ => {}
            }
        }

        // 5. Return check: never return a borrowing closure or a view borrowing a local variable!
        if let Terminator::Return(Some(ret_op)) = &bb.terminator {
            let ret_line = if bb.term_line > 0 {
                bb.term_line
            } else {
                cur_line
            };
            let span = effective_span(source, bb.term_span, ret_line);
            if operand_is_borrowing_closure(ret_op, &borrowing_closures) {
                push_unique(
                    errors,
                    &mut reported,
                    ret_line,
                    "return_borrowing_closure".to_string(),
                    CheckError::new("cannot return a borrowing closure", span)
                        .with_note("borrowing closures hold temporary references to local variables")
                        .with_fix("write `own (...) => ...` to move its captures"),
                );
            }
            if mir.is_view_type(&func.return_type)
                && let Some(ViewOrigin::Local(src_id)) =
                    operand_view_origin(mir, func, ret_op, &view_origins)
            {
                let src = &func.locals[src_id.0];
                let src_desc = if src.is_temp {
                    "a temporary value".to_string()
                } else {
                    format!("local `{}`", src.name)
                };
                let mut err = CheckError::new(
                    format!("cannot return a view borrowing {src_desc}"),
                    span,
                )
                .with_note("local buffers are freed when this function returns")
                .with_fix("return an owned `[..]T` instead, or return a view borrowed from a parameter");
                if !src.is_temp && src.decl_span.end > src.decl_span.start {
                    err = err.with_secondary(src.decl_span, "local buffer declared here");
                }
                push_unique(
                    errors,
                    &mut reported,
                    ret_line,
                    format!("return_local_view_{}", src_id.0),
                    err,
                );
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn check_rvalue_stores(
    mir: &MirModule,
    func: &MirFn,
    rvalue: &Rvalue,
    borrowing_closures: &HashSet<MirLocalId>,
    _view_origins: &HashMap<MirLocalId, ViewOrigin>,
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
                        .with_note("borrowing closures are views and cannot be stored in structs")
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
        } => {
            for cap in captures {
                if mir.is_view_type(&cap.ty) {
                    let cname = place_root_name(func, &cap.outer_place);
                    push_unique(
                        errors,
                        reported,
                        line,
                        format!("own_closure_view_{cname}"),
                        CheckError::new(
                            format!("`own` closure cannot capture view `{cname}`"),
                            cap.span,
                        )
                        .with_note("views are temporary borrows and cannot be moved into an `own` closure")
                        .with_fix("remove `own` to make a borrowing closure, or copy the data into an owned `[..]T`"),
                    );
                }
                if operand_is_borrowing_closure(&cap.operand, borrowing_closures) {
                    push_unique(
                        errors,
                        reported,
                        line,
                        "own_closure_borrowing_closure".to_string(),
                        CheckError::new(
                            "`own` closure cannot capture a borrowing closure",
                            cap.span,
                        )
                        .with_fix("make the captured closure `own (...) => ...` as well"),
                    );
                }
            }
        }
        _ => {}
    }
}

fn is_allowed_return_type(mir: &MirModule, ty: &MirType) -> bool {
    if !mir.is_view_type(ty) {
        return true;
    }
    match ty {
        MirType::View { elem } => !mir.is_view_type(elem),
        MirType::Option(inner) => match inner.as_ref() {
            MirType::View { elem } => !mir.is_view_type(elem),
            _ => false,
        },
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
        MirType::Array { len, elem } => {
            format!("[{len}]{}", describe_view_return_type(mir, elem))
        }
        MirType::Ref { inner } => format!("ref {}", describe_view_return_type(mir, inner)),
        MirType::Weak { inner } => format!("weak {}", describe_view_return_type(mir, inner)),
        MirType::Ptr(inner) => describe_view_return_type(mir, inner),
        _ => "view type".to_string(),
    }
}

fn contains_view_struct(mir: &MirModule, ty: &MirType) -> bool {
    match ty {
        MirType::Struct(sid) => mir.is_view_struct(*sid),
        MirType::Option(inner) | MirType::Array { elem: inner, .. } | MirType::Ptr(inner) => {
            contains_view_struct(mir, inner)
        }
        MirType::Result { ok, err } => {
            contains_view_struct(mir, ok) || contains_view_struct(mir, err)
        }
        MirType::Enum(eid) => mir.enums[eid.0].variants.iter().any(|v| {
            v.fields
                .iter()
                .any(|f| contains_view_struct(mir, &f.ty))
        }),
        _ => false,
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
        _ => None,
    }
}

fn strip_ptr(ty: &MirType) -> &MirType {
    match ty {
        MirType::Ptr(inner) => inner,
        other => other,
    }
}

fn rvalue_is_borrowing_closure(rv: &Rvalue, borrowing_closures: &HashSet<MirLocalId>) -> bool {
    match rv {
        Rvalue::MakeClosure {
            is_own: false,
            captures,
            ..
        } => !captures.is_empty(),
        Rvalue::Use(op) => operand_is_borrowing_closure(op, borrowing_closures),
        _ => false,
    }
}

fn operand_is_borrowing_closure(op: &Operand, borrowing_closures: &HashSet<MirLocalId>) -> bool {
    match op {
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => match p.base {
            PlaceBase::Local(id) | PlaceBase::Deref(id) if p.projections.is_empty() => {
                borrowing_closures.contains(&id)
            }
            _ => false,
        },
        _ => false,
    }
}

fn rvalue_closure_cap_depth(
    func: &MirFn,
    rv: &Rvalue,
    closure_cap_depth: &HashMap<MirLocalId, (u32, String)>,
) -> Option<(u32, String)> {
    match rv {
        Rvalue::MakeClosure {
            is_own: false,
            captures,
            ..
        } => {
            let mut best: Option<(u32, String)> = None;
            for c in captures {
                if let PlaceBase::Local(cid) | PlaceBase::Deref(cid) = c.outer_place.base {
                    let loc = &func.locals[cid.0];
                    if best.as_ref().is_none_or(|(d, _)| loc.scope_depth > *d) {
                        best = Some((loc.scope_depth, loc.name.clone()));
                    }
                }
            }
            best
        }
        Rvalue::Use(Operand::Copy(p) | Operand::Move(p)) if p.projections.is_empty() => {
            match p.base {
                PlaceBase::Local(id) | PlaceBase::Deref(id) => {
                    closure_cap_depth.get(&id).cloned()
                }
                PlaceBase::Global(_) => None,
            }
        }
        _ => None,
    }
}

fn type_can_supply_view(mir: &MirModule, ty: &MirType) -> bool {
    match strip_ptr(ty) {
        MirType::View { .. } | MirType::Array { .. } | MirType::List { .. } => true,
        MirType::Option(inner) | MirType::Ref { inner } => type_can_supply_view(mir, inner),
        other => mir.is_view_type(other),
    }
}

fn call_args_view_origin(
    mir: &MirModule,
    func: &MirFn,
    args: &[Operand],
    origins: &HashMap<MirLocalId, ViewOrigin>,
) -> Option<ViewOrigin> {
    let mut acc: Option<ViewOrigin> = None;
    for arg in args {
        if let Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) = arg
            && type_can_supply_view(mir, &p.ty)
            && let Some(o) = place_view_origin(func, p, origins)
        {
            acc = Some(match acc {
                Some(prev) => prev.join(o),
                None => o,
            });
        }
    }
    acc
}

fn rvalue_view_origin(
    mir: &MirModule,
    func: &MirFn,
    rv: &Rvalue,
    origins: &HashMap<MirLocalId, ViewOrigin>,
) -> Option<ViewOrigin> {
    match rv {
        Rvalue::Use(op) | Rvalue::OptionSome(op) => operand_view_origin(mir, func, op, origins),
        Rvalue::OptionNone => Some(ViewOrigin::Param),
        Rvalue::ArrayToView { place, .. }
        | Rvalue::ListToView { place, .. }
        | Rvalue::Slice { place, .. }
        | Rvalue::ReadPayload { place, .. }
        | Rvalue::AddrOfPayload { place, .. } => place_view_origin(func, place, origins),
        Rvalue::StructLit { fields, .. } => {
            let mut acc: Option<ViewOrigin> = None;
            for (_, op) in fields {
                if let Some(o) = operand_view_origin(mir, func, op, origins) {
                    acc = Some(match acc {
                        Some(prev) => prev.join(o),
                        None => o,
                    });
                }
            }
            acc
        }
        _ => None,
    }
}

fn operand_view_origin(
    mir: &MirModule,
    func: &MirFn,
    op: &Operand,
    origins: &HashMap<MirLocalId, ViewOrigin>,
) -> Option<ViewOrigin> {
    match op {
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => {
            if mir.is_view_type(&p.ty) {
                place_view_origin(func, p, origins)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn place_view_origin(
    func: &MirFn,
    place: &Place,
    origins: &HashMap<MirLocalId, ViewOrigin>,
) -> Option<ViewOrigin> {
    match place.base {
        PlaceBase::Local(id) | PlaceBase::Deref(id) => {
            if let Some(&orig) = origins.get(&id) {
                Some(orig)
            } else if func.locals[id.0].is_param {
                Some(ViewOrigin::Param)
            } else if !func.locals[id.0].is_temp {
                Some(ViewOrigin::Local(id))
            } else {
                None
            }
        }
        PlaceBase::Global(_) => Some(ViewOrigin::Param),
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

fn push_unique(
    errors: &mut Vec<CheckError>,
    reported: &mut HashSet<(u32, String)>,
    line: u32,
    key: String,
    err: CheckError,
) {
    if reported.insert((line, key)) {
        errors.push(err);
    }
}
