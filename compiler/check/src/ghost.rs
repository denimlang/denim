//! Finds ghost locals, used only by `assert`, and checks that computing them has no side effects.

use std::collections::HashSet;

use denim_mir::{
    CallGraphEdges, CheckKind, FnId, MirFn, MirLocalId, MirModule, MirPrintPart, MirStmt, MirType,
    Operand, ParamMode, PlaceBase, Rvalue, Terminator, build_call_graph,
};

use crate::liveness::{
    collect_fact_locals, collect_operand_locals, collect_place_locals, collect_rvalue_locals,
};
use crate::{CheckError, effective_span, line_of_offset};

pub(crate) fn compute_impure_fns(mir: &MirModule) -> HashSet<FnId> {
    let mut impure: HashSet<FnId> = HashSet::new();
    for f in &mir.functions {
        if fn_directly_impure(f) {
            impure.insert(f.id);
        }
    }
    let adj = build_call_graph(&mir.functions, CallGraphEdges::DirectCalls);
    loop {
        let mut changed = false;
        for (idx, callees) in adj.iter().enumerate() {
            let fid = mir.functions[idx].id;
            if !impure.contains(&fid)
                && callees
                    .iter()
                    .any(|&c| impure.contains(&mir.functions[c].id))
            {
                impure.insert(fid);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    impure
}

fn fn_directly_impure(f: &MirFn) -> bool {
    if f.param_modes.contains(&ParamMode::Mut)
        || f.params
            .iter()
            .any(|pid| matches!(f.locals[pid.0].ty, MirType::Cap(_)))
    {
        return true;
    }
    for bb in &f.blocks {
        for stmt in &bb.stmts {
            match stmt {
                MirStmt::Print { .. }
                | MirStmt::ContextPush { .. }
                | MirStmt::CallIndirect { .. }
                | MirStmt::AtomicStore { .. }
                | MirStmt::LockSet { .. } => return true,
                MirStmt::Call { args, .. } if args.iter().any(operand_touches_global) => {
                    return true;
                }
                MirStmt::Assign { place, rvalue, .. }
                    if matches!(place.base, PlaceBase::Global(_))
                        || rvalue_touches_global(rvalue)
                        || rvalue_is_impure(rvalue) =>
                {
                    return true;
                }
                _ => {}
            }
        }
    }
    false
}

fn operand_touches_global(op: &Operand) -> bool {
    matches!(
        op,
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p)
            if matches!(p.base, PlaceBase::Global(_))
    )
}

fn rvalue_touches_global(rv: &Rvalue) -> bool {
    let mut touches = false;
    rv.visit_operands(|op| {
        if operand_touches_global(op) {
            touches = true;
        }
    });
    rv.visit_places(|p| {
        if matches!(p.base, PlaceBase::Global(_)) {
            touches = true;
        }
    });
    touches
}

pub(crate) fn check_fn_ghosts(
    source: &str,
    mir: &mut MirModule,
    fn_idx: usize,
    impure_fns: &HashSet<FnId>,
    errors: &mut Vec<CheckError>,
) {
    let (assert_used, real_used) = {
        let func = &mir.functions[fn_idx];
        if func.is_global_init {
            return;
        }
        classify_uses(func)
    };

    let mut ghost_locals: HashSet<MirLocalId> = HashSet::new();
    for loc in &mir.functions[fn_idx].locals {
        if !loc.is_param
            && !loc.is_temp
            && !loc.is_with_loan
            && assert_used.contains(&loc.id)
            && !real_used.contains(&loc.id)
        {
            ghost_locals.insert(loc.id);
        }
    }
    if ghost_locals.is_empty() {
        return;
    }

    let func = &mir.functions[fn_idx];
    let mut cur_line = line_of_offset(source, func.span.start);
    let mut impure_ghosts: HashSet<MirLocalId> = HashSet::new();
    for bb in &func.blocks {
        for stmt in &bb.stmts {
            check_ghost_stmt_purity(
                source,
                func,
                stmt,
                &ghost_locals,
                impure_fns,
                &mut cur_line,
                &mut impure_ghosts,
                errors,
            );
        }
    }

    let func_mut = &mut mir.functions[fn_idx];
    for id in ghost_locals {
        if !impure_ghosts.contains(&id) {
            func_mut.locals[id.0].is_ghost = true;
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn check_ghost_stmt_purity(
    source: &str,
    func: &MirFn,
    stmt: &MirStmt,
    ghost_locals: &HashSet<MirLocalId>,
    impure_fns: &HashSet<FnId>,
    cur_line: &mut u32,
    impure_ghosts: &mut HashSet<MirLocalId>,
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
            if place.projections.is_empty()
                && let PlaceBase::Local(id) = place.base
                && ghost_locals.contains(&id)
                && (rvalue_is_impure(rvalue) || rvalue_touches_global(rvalue))
                && impure_ghosts.insert(id)
            {
                let loc = &func.locals[id.0];
                errors.push(
                    CheckError::new(
                        format!(
                            "ghost variable `{}` (used only in `assert`) cannot mutate state, touch globals, or use capabilities",
                            loc.name
                        ),
                        effective_span(source, *stmt_span, *cur_line),
                    )
                    .with_fix(format!(
                        "keep `{}` pure, or move the impure operation into a separate statement",
                        loc.name
                    )),
                );
            }
        }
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
            check_ghost_call_purity(
                source,
                func,
                dest.as_ref(),
                *callee,
                args,
                *stmt_span,
                *cur_line,
                ghost_locals,
                impure_fns,
                impure_ghosts,
                errors,
            );
        }
        MirStmt::CallIndirect {
            dest,
            span: stmt_span,
            line,
            ..
        } => {
            if *line > 0 {
                *cur_line = *line;
            }
            if let Some(d) = dest
                && d.projections.is_empty()
                && let PlaceBase::Local(id) = d.base
                && ghost_locals.contains(&id)
                && impure_ghosts.insert(id)
            {
                let loc = &func.locals[id.0];
                errors.push(
                    CheckError::new(
                        format!(
                            "ghost variable `{}` (used only in `assert`) cannot call a `fn(...)` value or closure",
                            loc.name
                        ),
                        effective_span(source, *stmt_span, *cur_line),
                    )
                    .with_fix("call a pure named function to compute the ghost value"),
                );
            }
        }
        MirStmt::Check { line, .. } | MirStmt::LoanStart { line, .. } if *line > 0 => {
            *cur_line = *line;
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn check_ghost_call_purity(
    source: &str,
    func: &MirFn,
    dest: Option<&denim_mir::Place>,
    callee: FnId,
    args: &[Operand],
    stmt_span: denim_mir::Span,
    cur_line: u32,
    ghost_locals: &HashSet<MirLocalId>,
    impure_fns: &HashSet<FnId>,
    impure_ghosts: &mut HashSet<MirLocalId>,
    errors: &mut Vec<CheckError>,
) {
    let Some(d) = dest else {
        return;
    };
    if !d.projections.is_empty() {
        return;
    }
    let PlaceBase::Local(id) = d.base else {
        return;
    };
    if !ghost_locals.contains(&id) {
        return;
    }
    let mutates_real = args.iter().any(|a| match a {
        Operand::AddrOf(p) => match p.base {
            PlaceBase::Local(aid) => !ghost_locals.contains(&aid),
            PlaceBase::Deref(_) | PlaceBase::Global(_) => true,
        },
        _ => false,
    });
    let uses_impure = args.iter().any(operand_has_capability)
        || args.iter().any(operand_touches_global)
        || impure_fns.contains(&callee);
    if (mutates_real || uses_impure) && impure_ghosts.insert(id) {
        let loc = &func.locals[id.0];
        errors.push(
            CheckError::new(
                format!(
                    "ghost variable `{}` (used only in `assert`) cannot call an impure function",
                    loc.name
                ),
                effective_span(source, stmt_span, cur_line),
            )
            .with_fix(
                "call a pure function to compute the ghost value, or use its result in real code",
            ),
        );
    }
}

fn classify_uses(func: &MirFn) -> (HashSet<MirLocalId>, HashSet<MirLocalId>) {
    let mut assert_seeds: HashSet<MirLocalId> = HashSet::new();
    let mut real_seeds: HashSet<MirLocalId> = HashSet::new();
    let mut deps: Vec<(MirLocalId, HashSet<MirLocalId>)> = Vec::new();

    for bb in &func.blocks {
        for stmt in &bb.stmts {
            classify_stmt_uses(stmt, &mut assert_seeds, &mut real_seeds, &mut deps);
        }
        match &bb.terminator {
            Terminator::Branch { cond, .. } => collect_operand_locals(cond, &mut real_seeds),
            Terminator::Return(Some(op)) => collect_operand_locals(op, &mut real_seeds),
            Terminator::Goto(_) | Terminator::Return(None) | Terminator::Unreachable => {}
        }
    }

    (
        backward_closure(assert_seeds, &deps),
        backward_closure(real_seeds, &deps),
    )
}

fn classify_stmt_uses(
    stmt: &MirStmt,
    assert_seeds: &mut HashSet<MirLocalId>,
    real_seeds: &mut HashSet<MirLocalId>,
    deps: &mut Vec<(MirLocalId, HashSet<MirLocalId>)>,
) {
    match stmt {
        MirStmt::Check {
            kind: CheckKind::Assert,
            fact,
            ..
        } => collect_fact_locals(fact, assert_seeds),
        MirStmt::Check { fact, .. } => collect_fact_locals(fact, real_seeds),
        MirStmt::Assign { place, rvalue, .. } => {
            let mut rhs_locals = HashSet::new();
            collect_rvalue_locals(rvalue, &mut rhs_locals);
            if place.projections.is_empty()
                && let PlaceBase::Local(dest_id) = place.base
            {
                deps.push((dest_id, rhs_locals));
            } else {
                collect_place_locals(place, real_seeds);
                real_seeds.extend(rhs_locals);
            }
        }
        MirStmt::Call { dest, args, .. } | MirStmt::ConceptCall { dest, args, .. } => {
            classify_call_uses(dest.as_ref(), None, args, real_seeds, deps);
        }
        MirStmt::CallIndirect {
            dest, callee, args, ..
        } => {
            classify_call_uses(dest.as_ref(), Some(callee), args, real_seeds, deps);
        }
        MirStmt::ListPush { place, value, .. }
        | MirStmt::AtomicStore { place, value, .. }
        | MirStmt::LockSet { place, value, .. } => {
            collect_place_locals(place, real_seeds);
            collect_operand_locals(value, real_seeds);
        }
        MirStmt::ListInsert {
            place,
            index,
            value,
            ..
        } => {
            collect_place_locals(place, real_seeds);
            collect_operand_locals(index, real_seeds);
            collect_operand_locals(value, real_seeds);
        }
        MirStmt::ListTruncate { place, new_len, .. } => {
            collect_place_locals(place, real_seeds);
            collect_operand_locals(new_len, real_seeds);
        }
        MirStmt::ListReserve { place, cap, .. } => {
            collect_place_locals(place, real_seeds);
            collect_operand_locals(cap, real_seeds);
        }
        MirStmt::ListClear { place, .. } => {
            collect_place_locals(place, real_seeds);
        }
        MirStmt::Swap { a, b, .. } => {
            collect_place_locals(a, real_seeds);
            collect_place_locals(b, real_seeds);
        }
        MirStmt::Print { parts, .. } => {
            for p in parts {
                if let MirPrintPart::Value { operand, .. } = p {
                    collect_operand_locals(operand, real_seeds);
                }
            }
        }
        MirStmt::ContextPush { value, .. } => collect_operand_locals(value, real_seeds),
        MirStmt::RawWrite { ptr, value, .. } => {
            collect_operand_locals(ptr, real_seeds);
            collect_operand_locals(value, real_seeds);
        }
        MirStmt::ContextPop { .. }
        | MirStmt::LoanStart { .. }
        | MirStmt::LoanEnd(_)
        | MirStmt::RefMakeMutEnd { .. }
        | MirStmt::LiveEnd { .. }
        | MirStmt::Drop { .. } => {}
    }
}

fn classify_call_uses(
    dest: Option<&denim_mir::Place>,
    callee: Option<&Operand>,
    args: &[Operand],
    real_seeds: &mut HashSet<MirLocalId>,
    deps: &mut Vec<(MirLocalId, HashSet<MirLocalId>)>,
) {
    let mut arg_locals = HashSet::new();
    if let Some(c) = callee {
        collect_operand_locals(c, &mut arg_locals);
    }
    let mut has_mut_arg = false;
    for a in args {
        if matches!(a, Operand::AddrOf(_)) {
            has_mut_arg = true;
        }
        collect_operand_locals(a, &mut arg_locals);
    }
    if let Some(d) = dest
        && d.projections.is_empty()
        && let PlaceBase::Local(dest_id) = d.base
    {
        deps.push((dest_id, arg_locals.clone()));
        if has_mut_arg {
            real_seeds.extend(arg_locals);
        }
    } else {
        if let Some(d) = dest {
            collect_place_locals(d, real_seeds);
        }
        real_seeds.extend(arg_locals);
    }
}

fn backward_closure(
    mut set: HashSet<MirLocalId>,
    deps: &[(MirLocalId, HashSet<MirLocalId>)],
) -> HashSet<MirLocalId> {
    loop {
        let mut changed = false;
        for (dest, rhs) in deps {
            if set.contains(dest) {
                for &src in rhs {
                    if set.insert(src) {
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    set
}

fn rvalue_is_impure(rv: &Rvalue) -> bool {
    match rv {
        Rvalue::ListPop { .. }
        | Rvalue::Replace { .. }
        | Rvalue::ListTryPush { .. }
        | Rvalue::ListTryInsert { .. }
        | Rvalue::ListTryReserve { .. }
        | Rvalue::AtomicAdd { .. }
        | Rvalue::AtomicCompareExchange { .. }
        | Rvalue::LockReplace { .. }
        | Rvalue::RefMakeMut { .. }
        | Rvalue::RefTryMakeMut { .. } => true,
        Rvalue::StdIntrinsic { kind, .. } => {
            !matches!(
                kind,
                denim_mir::StdIntrinsic::BytesToStr | denim_mir::StdIntrinsic::ListCap
            ) && !kind.is_pure_int_op()
        }
        Rvalue::Format {
            kind: denim_mir::FormatKind::Writer { .. },
            ..
        } => true,
        _ => false,
    }
}

fn operand_has_capability(op: &Operand) -> bool {
    match op {
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => {
            matches!(p.ty, MirType::Cap(_))
        }
        _ => false,
    }
}
