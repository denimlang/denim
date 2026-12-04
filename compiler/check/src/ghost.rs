//! Ghost variable detection and purity checking (`CNT-05`).
//!
//! A user local read **only** by `assert` / `defer assert` / `test assert` (directly or
//! through other ghost locals) is automatically classified as a ghost (`MirLocal.is_ghost = true`).
//! Ghost computations must be pure and capability-free so erasing them when their asserts
//! are proved or compiled out never alters real program behavior.

use std::collections::{HashMap, HashSet};

use proto_mir::{
    CheckFact, CheckKind, FnId, MirLocalId, MirModule, MirPrintPart, MirStmt, MirType, Operand,
    ParamMode, Place, PlaceBase, Projection, Rvalue, Terminator,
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
                .any(|pid| matches!(f.locals[pid.0].ty, MirType::Env | MirType::Out));
        let mut called = Vec::new();
        for bb in &f.blocks {
            for stmt in &bb.stmts {
                match stmt {
                    MirStmt::Print { .. }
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
    {
        let func = &mir.functions[fn_idx];
        for loc in &func.locals {
            if loc.is_param || loc.is_temp || loc.is_with_loan {
                continue;
            }
            if assert_used.contains(&loc.id) && !real_used.contains(&loc.id) {
                ghost_locals.insert(loc.id);
            }
        }
    }

    if ghost_locals.is_empty() {
        return;
    }

    let impure_fns = compute_impure_fns(mir);

    // Verify purity of every statement defining a ghost local (no mutations of real state,
    // no synchronized globals, no indirect closure calls, no capabilities, no I/O).
    let func = &mir.functions[fn_idx];
    let mut cur_line = line_of_offset(source, func.span.start);
    let mut impure_ghosts: HashSet<MirLocalId> = HashSet::new();

    for bb in &func.blocks {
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
                                effective_span(source, *stmt_span, cur_line),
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
                        cur_line = *line;
                    }
                    if let Some(d) = dest
                        && d.projections.is_empty()
                        && let PlaceBase::Local(id) = d.base
                        && ghost_locals.contains(&id)
                    {
                        let mutates_real = args.iter().any(|a| match a {
                            Operand::AddrOf(p) => match p.base {
                                PlaceBase::Local(aid) => !ghost_locals.contains(&aid),
                                PlaceBase::Deref(_) | PlaceBase::Global(_) => true,
                            },
                            _ => false,
                        });
                        let uses_impure = args.iter().any(operand_has_capability)
                            || args.iter().any(operand_touches_global)
                            || impure_fns.contains(callee);
                        if (mutates_real || uses_impure) && impure_ghosts.insert(id) {
                            let loc = &func.locals[id.0];
                            errors.push(
                                CheckError::new(
                                    format!(
                                        "ghost variable `{}` (used only in `assert`) cannot call an impure function",
                                        loc.name
                                    ),
                                    effective_span(source, *stmt_span, cur_line),
                                )
                                .with_note("ghost values are erased when their `assert` is proved; functions touching globals, `mut` params, closures, or capabilities are impure")
                                .with_fix("call a pure function to compute the ghost value, or use its result in real code"),
                            );
                        }
                    }
                }
                MirStmt::CallIndirect {
                    dest,
                    span: stmt_span,
                    line,
                    ..
                } => {
                    if *line > 0 {
                        cur_line = *line;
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
                                effective_span(source, *stmt_span, cur_line),
                            )
                            .with_note("ghost values are erased when their `assert` is proved")
                            .with_fix("call a pure named function to compute the ghost value"),
                        );
                    }
                }
                MirStmt::Check { line, .. } | MirStmt::LoanStart { line, .. } if *line > 0 => {
                    cur_line = *line;
                }
                _ => {}
            }
        }
    }

    // Record ghost flags on `MirLocal` for `proto-lower`.
    let func_mut = &mut mir.functions[fn_idx];
    for id in ghost_locals {
        if !impure_ghosts.contains(&id) {
            func_mut.locals[id.0].is_ghost = true;
        }
    }
}

/// Computes backward data-dependency slices separately for:
/// 1. `assert` / `test assert` checks (`assert_used`)
/// 2. All non-assert real effects (`real_used`).
fn classify_uses(func: &proto_mir::MirFn) -> (HashSet<MirLocalId>, HashSet<MirLocalId>) {
    let mut assert_seeds: HashSet<MirLocalId> = HashSet::new();
    let mut real_seeds: HashSet<MirLocalId> = HashSet::new();
    let mut deps: Vec<(MirLocalId, HashSet<MirLocalId>)> = Vec::new();

    for bb in &func.blocks {
        for stmt in &bb.stmts {
            match stmt {
                MirStmt::Check {
                    kind: CheckKind::Assert | CheckKind::TestAssert,
                    fact,
                    ..
                } => {
                    collect_fact_locals(fact, &mut assert_seeds);
                }
                MirStmt::Check { fact, .. } => {
                    collect_fact_locals(fact, &mut real_seeds);
                }
                MirStmt::Assign { place, rvalue, .. } => {
                    let mut rhs_locals = HashSet::new();
                    collect_rvalue_locals(rvalue, &mut rhs_locals);
                    if place.projections.is_empty()
                        && let PlaceBase::Local(dest_id) = place.base
                    {
                        deps.push((dest_id, rhs_locals));
                    } else {
                        collect_place_locals(place, &mut real_seeds);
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
                            collect_place_locals(d, &mut real_seeds);
                        }
                        real_seeds.extend(arg_locals);
                    }
                }
                MirStmt::CallIndirect {
                    dest, callee, args, ..
                } => {
                    if let Some(d) = dest {
                        collect_place_locals(d, &mut real_seeds);
                    }
                    collect_operand_locals(callee, &mut real_seeds);
                    for a in args {
                        collect_operand_locals(a, &mut real_seeds);
                    }
                }
                MirStmt::ListPush { place, value, .. }
                | MirStmt::AtomicStore { place, value, .. }
                | MirStmt::LockSet { place, value, .. } => {
                    collect_place_locals(place, &mut real_seeds);
                    collect_operand_locals(value, &mut real_seeds);
                }
                MirStmt::ListTruncate { place, new_len, .. } => {
                    collect_place_locals(place, &mut real_seeds);
                    collect_operand_locals(new_len, &mut real_seeds);
                }
                MirStmt::ListReserve { place, cap, .. } => {
                    collect_place_locals(place, &mut real_seeds);
                    collect_operand_locals(cap, &mut real_seeds);
                }
                MirStmt::ListClear { place, .. } | MirStmt::RefCow { place, .. } => {
                    collect_place_locals(place, &mut real_seeds);
                }
                MirStmt::Print { parts } => {
                    for p in parts {
                        if let MirPrintPart::Value { operand, .. } = p {
                            collect_operand_locals(operand, &mut real_seeds);
                        }
                    }
                }
                MirStmt::LoanStart { .. }
                | MirStmt::LoanEnd(_)
                | MirStmt::LiveEnd { .. }
                | MirStmt::Drop { .. } => {}
            }
        }
        match &bb.terminator {
            Terminator::Branch { cond, .. } => collect_operand_locals(cond, &mut real_seeds),
            Terminator::Return(Some(op)) => collect_operand_locals(op, &mut real_seeds),
            Terminator::Goto(_) | Terminator::Return(None) | Terminator::Unreachable => {}
        }
    }

    let assert_used = backward_closure(assert_seeds, &deps);
    let real_used = backward_closure(real_seeds, &deps);
    (assert_used, real_used)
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
    )
}

fn operand_has_capability(op: &Operand) -> bool {
    match op {
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => {
            matches!(p.ty, MirType::Env | MirType::Out)
        }
        _ => false,
    }
}

fn collect_place_locals(p: &Place, out: &mut HashSet<MirLocalId>) {
    if let PlaceBase::Local(id) | PlaceBase::Deref(id) = p.base {
        out.insert(id);
    }
    for proj in &p.projections {
        if let Projection::Index { index, .. } = proj {
            collect_operand_locals(index, out);
        }
    }
}

fn collect_operand_locals(op: &Operand, out: &mut HashSet<MirLocalId>) {
    if let Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) = op {
        collect_place_locals(p, out);
    }
}

fn collect_rvalue_locals(rv: &Rvalue, out: &mut HashSet<MirLocalId>) {
    match rv {
        Rvalue::Use(op)
        | Rvalue::Unary { operand: op, .. }
        | Rvalue::Widen { operand: op, .. }
        | Rvalue::Convert { operand: op, .. }
        | Rvalue::OptionSome(op)
        | Rvalue::ResultErr(op)
        | Rvalue::RefNew { value: op, .. }
        | Rvalue::AtomicNew { value: op, .. }
        | Rvalue::LockNew { value: op, .. } => collect_operand_locals(op, out),
        Rvalue::ResultOk(Some(op)) => collect_operand_locals(op, out),
        Rvalue::Binary { lhs, rhs, .. } | Rvalue::RefSame { lhs, rhs, .. } => {
            collect_operand_locals(lhs, out);
            collect_operand_locals(rhs, out);
        }
        Rvalue::ArrayToView { place, .. }
        | Rvalue::ListToView { place, .. }
        | Rvalue::Len { place, .. }
        | Rvalue::ReadTag(place)
        | Rvalue::ReadPayload { place, .. }
        | Rvalue::AddrOfPayload { place, .. }
        | Rvalue::ListPop { place, .. }
        | Rvalue::ListClone { place, .. }
        | Rvalue::ListTryClone { place, .. }
        | Rvalue::RefClone { place, .. }
        | Rvalue::RefGet { place, .. }
        | Rvalue::WeakNew { place, .. }
        | Rvalue::WeakUpgrade { place, .. }
        | Rvalue::WeakClone { place, .. }
        | Rvalue::AtomicLoad { place, .. }
        | Rvalue::LockGet { place, .. } => collect_place_locals(place, out),
        Rvalue::ListTryPush { place, value, .. } | Rvalue::LockReplace { place, value, .. } => {
            collect_place_locals(place, out);
            collect_operand_locals(value, out);
        }
        Rvalue::ListTryReserve { place, cap, .. } => {
            collect_place_locals(place, out);
            collect_operand_locals(cap, out);
        }
        Rvalue::AtomicAdd { place, delta, .. } => {
            collect_place_locals(place, out);
            collect_operand_locals(delta, out);
        }
        Rvalue::Slice {
            place, start, end, ..
        } => {
            collect_place_locals(place, out);
            collect_operand_locals(start, out);
            collect_operand_locals(end, out);
        }
        Rvalue::StructLit { fields, .. } => {
            for (_, op) in fields {
                collect_operand_locals(op, out);
            }
        }
        Rvalue::EnumLit { args, .. } | Rvalue::ArrayLit { elems: args, .. } => {
            for op in args {
                collect_operand_locals(op, out);
            }
        }
        Rvalue::MakeClosure { captures, .. } => {
            for c in captures {
                collect_operand_locals(&c.operand, out);
            }
        }
        Rvalue::ArrayZero { .. }
        | Rvalue::ListZero { .. }
        | Rvalue::OptionNone
        | Rvalue::ResultOk(None) => {}
    }
}

fn collect_fact_locals(fact: &CheckFact, out: &mut HashSet<MirLocalId>) {
    match fact {
        CheckFact::ArithNoOverflow { lhs, rhs, .. }
        | CheckFact::DivNoOverflow { lhs, rhs, .. }
        | CheckFact::ShlNoOverflow { lhs, rhs, .. }
        | CheckFact::NotEqual { lhs, rhs } => {
            collect_operand_locals(lhs, out);
            collect_operand_locals(rhs, out);
        }
        CheckFact::NegNoOverflow { operand, .. }
        | CheckFact::NonZero { divisor: operand, .. }
        | CheckFact::ShiftInRange { shift: operand, .. }
        | CheckFact::InIntRange { value: operand, .. }
        | CheckFact::Assert { cond: operand, .. } => collect_operand_locals(operand, out),
        CheckFact::InBounds { index, len } => {
            collect_operand_locals(index, out);
            collect_operand_locals(len, out);
        }
        CheckFact::SliceInBounds {
            start, end, len, ..
        } => {
            collect_operand_locals(start, out);
            collect_operand_locals(end, out);
            collect_operand_locals(len, out);
        }
        CheckFact::Panic { parts } => {
            for p in parts {
                if let MirPrintPart::Value { operand, .. } = p {
                    collect_operand_locals(operand, out);
                }
            }
        }
    }
}
