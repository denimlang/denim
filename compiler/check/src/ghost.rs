//! Ghost variable detection and purity checking (`CNT-05`).
//!
//! A user local read **only** by `assert` / `defer assert` / `test assert` (directly or
//! through other ghost locals) is automatically classified as a ghost (`MirLocal.is_ghost = true`).
//! Ghost computations must be pure and capability-free so erasing them when their asserts
//! are proved or compiled out never alters real program behavior.

use std::collections::{HashMap, HashSet};

use proto_mir::{
    CheckKind, FnId, MirFn, MirLocalId, MirModule, MirPrintPart, MirStmt, MirType, Operand,
    ParamMode, PlaceBase, Rvalue, Terminator,
};

use crate::liveness::{
    collect_fact_locals, collect_operand_locals, collect_place_locals, collect_rvalue_locals,
};
use crate::{CheckError, effective_span, line_of_offset};

/// Computes the transitive set of impure functions across the module (`STM-13`, `CNT-05`):
/// functions taking `mut` params, capabilities, touching globals, making indirect calls,
/// printing, or calling another impure function.
fn compute_impure_fns(mir: &MirModule) -> HashSet<FnId> {
    let mut impure: HashSet<FnId> = HashSet::new();
    let mut callees: HashMap<FnId, Vec<FnId>> = HashMap::new();

    for f in &mir.functions {
        let mut dir_impure = f.param_modes.contains(&ParamMode::Mut)
            || f.params
                .iter()
                .any(|pid| matches!(f.locals[pid.0].ty, MirType::Cap(_)));
        let mut called = Vec::new();
        for bb in &f.blocks {
            for stmt in &bb.stmts {
                match stmt {
                    MirStmt::Print { .. }
                    | MirStmt::ContextPush { .. }
                    | MirStmt::CallIndirect { .. }
                    | MirStmt::AtomicStore { .. }
                    | MirStmt::LockSet { .. } => {
                        dir_impure = true;
                    }
                    MirStmt::Call { callee, args, .. } => {
                        called.push(*callee);
                        if args.iter().any(operand_touches_global) {
                            dir_impure = true;
                        }
                    }
                    MirStmt::Assign { place, rvalue, .. }
                        if matches!(place.base, PlaceBase::Global(_))
                            || rvalue_touches_global(rvalue)
                            || rvalue_is_impure(rvalue) =>
                    {
                        dir_impure = true;
                    }
                    _ => {}
                }
            }
        }
        if dir_impure {
            impure.insert(f.id);
        }
        callees.insert(f.id, called);
    }

    loop {
        let mut changed = false;
        for (&fid, cs) in &callees {
            if !impure.contains(&fid) && cs.iter().any(|c| impure.contains(c)) {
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

fn operand_touches_global(op: &Operand) -> bool {
    matches!(
        op,
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p)
            if matches!(p.base, PlaceBase::Global(_))
    )
}

fn rvalue_touches_global(rv: &Rvalue) -> bool {
    match rv {
        Rvalue::Use(op)
        | Rvalue::Unary { operand: op, .. }
        | Rvalue::Widen { operand: op, .. }
        | Rvalue::Convert { operand: op, .. }
        | Rvalue::OptionSome(op)
        | Rvalue::ResultErr(op)
        | Rvalue::RefNew { value: op, .. }
        | Rvalue::RefTryNew { value: op, .. }
        | Rvalue::AtomicNew { value: op, .. }
        | Rvalue::LockNew { value: op, .. } => operand_touches_global(op),
        Rvalue::ResultOk(Some(op)) => operand_touches_global(op),
        Rvalue::Binary { lhs, rhs, .. } | Rvalue::RefSame { lhs, rhs, .. } => {
            operand_touches_global(lhs) || operand_touches_global(rhs)
        }
        Rvalue::AtomicLoad { place, .. }
        | Rvalue::AtomicAdd { place, .. }
        | Rvalue::LockGet { place, .. }
        | Rvalue::LockReplace { place, .. }
        | Rvalue::ArrayToView { place, .. }
        | Rvalue::ListToView { place, .. }
        | Rvalue::Len { place, .. }
        | Rvalue::ReadTag(place)
        | Rvalue::ReadPayload { place, .. }
        | Rvalue::AddrOfPayload { place, .. } => matches!(place.base, PlaceBase::Global(_)),
        _ => false,
    }
}

pub(crate) fn check_fn_ghosts(
    source: &str,
    mir: &mut MirModule,
    fn_idx: usize,
    errors: &mut Vec<CheckError>,
) {
    let (assert_used, real_used) = {
        let func = &mir.functions[fn_idx];
        if func.is_global_init {
            return;
        }
        classify_uses(func)
    };

    // Candidate ghost locals: user locals (non-param, non-temp, non-with-loan) that are
    // transitively read by at least one Assert/TestAssert and NEVER needed by real code.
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

    let impure_fns = compute_impure_fns(mir);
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
                &impure_fns,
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
                    .with_note("ghost values are erased when their `assert` is proved, so their initializer must be pure")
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
                    .with_note("ghost values are erased when their `assert` is proved")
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
    dest: Option<&proto_mir::Place>,
    callee: FnId,
    args: &[Operand],
    stmt_span: proto_mir::Span,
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
            .with_note("ghost values are erased when their `assert` is proved; functions touching globals, `mut` params, closures, or capabilities are impure")
            .with_fix("call a pure function to compute the ghost value, or use its result in real code"),
        );
    }
}

/// Computes backward data-dependency slices separately for:
/// 1. `assert` / `test assert` checks (`assert_used`)
/// 2. All non-assert real effects (`real_used`).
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
            kind: CheckKind::Assert | CheckKind::TestAssert,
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
        MirStmt::Call { dest, args, .. } => {
            let mut arg_locals = HashSet::new();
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
        MirStmt::CallIndirect {
            dest, callee, args, ..
        } => {
            if let Some(d) = dest {
                collect_place_locals(d, real_seeds);
            }
            collect_operand_locals(callee, real_seeds);
            for a in args {
                collect_operand_locals(a, real_seeds);
            }
        }
        MirStmt::ListPush { place, value, .. }
        | MirStmt::AtomicStore { place, value, .. }
        | MirStmt::LockSet { place, value, .. } => {
            collect_place_locals(place, real_seeds);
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
        MirStmt::ListClear { place, .. } | MirStmt::RefCow { place, .. } => {
            collect_place_locals(place, real_seeds);
        }
        MirStmt::Print { parts } => {
            for p in parts {
                if let MirPrintPart::Value { operand, .. } = p {
                    collect_operand_locals(operand, real_seeds);
                }
            }
        }
        MirStmt::ContextPush { value, .. } => collect_operand_locals(value, real_seeds),
        MirStmt::ContextPop { .. }
        | MirStmt::LoanStart { .. }
        | MirStmt::LoanEnd(_)
        | MirStmt::LiveEnd { .. }
        | MirStmt::Drop { .. } => {}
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
    matches!(
        rv,
        Rvalue::ListPop { .. }
            | Rvalue::ListTryPush { .. }
            | Rvalue::ListTryReserve { .. }
            | Rvalue::AtomicAdd { .. }
            | Rvalue::LockReplace { .. }
            | Rvalue::StdIntrinsic { .. }
            | Rvalue::Format { kind: proto_mir::FormatKind::StreamWrite { .. }, .. }
    )
}

fn operand_has_capability(op: &Operand) -> bool {
    match op {
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => {
            matches!(p.ty, MirType::Cap(_))
        }
        _ => false,
    }
}
