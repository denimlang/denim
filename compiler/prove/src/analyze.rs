//! Per-function CFG forward abstract interpretation with RPO worklist,
//! bounded widening, certified narrowing, and check discharging.

use std::collections::{BTreeMap, BTreeSet, HashSet};

use proto_mir::{
    BinaryOp, BlockId, LenContainer, MirConstInit, MirFn, MirLocalId, MirModule, MirPrintPart,
    MirStmt, MirType, Operand, ParamMode, Place, PlaceBase, Projection, Rvalue, Terminator,
    UnaryOp,
};
use proto_sema::{EnumId, IntKind, StructId};

use crate::CheckReportEntry;
use crate::check::{
    assume_check_fact, build_unproved_report, check_fact, describe_fact, eval_operand,
    match_midpoint_add,
};
use crate::domain::{
    AbsState, BoolFacts, CoreState, ExprDef, FnEnv, Interval, PayloadVariant, PlaceBaseKey,
    PlaceKey, Sym, SymLeaf, VariantFacts, VariantState, type_may_contain_len, type_may_contain_tag,
    types_may_overlap, variants_of_type,
};
use crate::summary::{
    FnSummary, ParamNeed, apply_call_summary, build_entry_state, collect_param_needs_for_check,
    extract_fn_summary, find_mutated_value_params,
};

/// Number of visits to a loop header before back-edge widening engages.
/// 4 visits allow exact joins so loop relations and counters (`count <= i`) settle
/// before widening, while keeping analysis linear-ish and fast.
const WIDEN_THRESHOLD: u32 = 4;

/// Hard safety cap on visits per block to guarantee fast termination in every case.
const MAX_VISITS_PER_BLOCK: u32 = 16;

/// Runs Layer 1 abstract interpretation on `func` using already-computed callee `summaries`,
/// returning the post-fixpoint block entry states and the extracted `FnSummary` for `func`.
pub fn analyze_fn(
    module: &MirModule,
    func: &MirFn,
    summaries: &BTreeMap<usize, FnSummary>,
) -> (Vec<AbsState>, FnSummary) {
    if func.blocks.is_empty() {
        return (Vec::new(), FnSummary::Bottom);
    }

    let env = build_fn_env(module, func);
    let (rpo_blocks, rpo_idx, loop_headers) = compute_rpo_and_headers(func);
    let (live_locals_in, live_bools_in) = compute_liveness(func);

    let entry_state = build_entry_state(func, &env);
    let num_blocks = func.blocks.len();
    let mut in_states: Vec<AbsState> = vec![AbsState::Bottom; num_blocks];
    in_states[0] = entry_state.clone();

    let mut visits: Vec<u32> = vec![0; num_blocks];
    let mut worklist: BTreeSet<usize> = BTreeSet::new();
    if let Some(&entry_rpo) = rpo_idx.get(&BlockId(0)) {
        worklist.insert(entry_rpo);
    }

    // Phase 1: Ascending fixpoint with bounded widening at loop headers.
    while let Some(rpo_pos) = worklist.pop_first() {
        let bb_id = rpo_blocks[rpo_pos];
        let mut state = in_states[bb_id.0].clone();
        if state.is_bottom() {
            continue;
        }
        visits[bb_id.0] = visits[bb_id.0].saturating_add(1);

        let bb = &func.blocks[bb_id.0];
        for stmt in &bb.stmts {
            transfer_stmt(&mut state, stmt, &env, summaries);
            if state.is_bottom() {
                break;
            }
        }

        let succ_edges = transfer_terminator(state, &bb.terminator, &env);
        for (succ, mut edge_state) in succ_edges {
            if edge_state.is_bottom() {
                continue;
            }
            edge_state.prune_dead_temps(&live_locals_in[succ.0], &live_bools_in[succ.0], &env);

            let is_back_edge = rpo_idx.get(&succ).is_some_and(|&s_rpo| s_rpo <= rpo_pos);
            let updated = if in_states[succ.0].is_bottom() {
                in_states[succ.0] = edge_state;
                true
            } else {
                let joined = in_states[succ.0].join(&edge_state, &env);
                if joined.is_subset_of(&in_states[succ.0], &env) {
                    false
                } else if visits[succ.0] >= MAX_VISITS_PER_BLOCK {
                    let top = AbsState::top();
                    if in_states[succ.0] == top {
                        false
                    } else {
                        in_states[succ.0] = top;
                        true
                    }
                } else if is_back_edge && visits[succ.0] >= WIDEN_THRESHOLD {
                    let widened = in_states[succ.0].widen(&joined, &env);
                    if widened == in_states[succ.0] {
                        false
                    } else {
                        in_states[succ.0] = widened;
                        true
                    }
                } else {
                    in_states[succ.0] = joined;
                    true
                }
            };

            if updated && let Some(&succ_rpo) = rpo_idx.get(&succ) {
                worklist.insert(succ_rpo);
            }
        }
    }

    // Phase 2: Certified narrowing (2 synchronous passes), accepted ONLY if verified
    // as a sound post-fixpoint (`F(X') ⊑ X'`).
    if !loop_headers.is_empty() {
        let mut candidate = in_states.clone();
        for _ in 0..2 {
            candidate = step_synchronous(
                func,
                &entry_state,
                &candidate,
                &live_locals_in,
                &live_bools_in,
                &env,
                summaries,
            );
        }
        let verified = step_synchronous(
            func,
            &entry_state,
            &candidate,
            &live_locals_in,
            &live_bools_in,
            &env,
            summaries,
        );
        let is_post_fixpoint = (0..num_blocks)
            .all(|i| verified[i].is_subset_of(&candidate[i], &env));
        if is_post_fixpoint {
            in_states = candidate;
        }
    }

    // Collect parameter-only needs from unproved checks in `func`.
    let mutated_val_params = find_mutated_value_params(func, &env);
    let mut needs: BTreeSet<ParamNeed> = BTreeSet::new();
    for (bb_idx, bb) in func.blocks.iter().enumerate() {
        let mut state = in_states[bb_idx].clone();
        for stmt in &bb.stmts {
            if let MirStmt::Check { fact, .. } = stmt {
                if !check_fact(&state, fact, &env)
                    && let AbsState::Live { core, .. } = &state
                {
                    collect_param_needs_for_check(fact, core, &env, &mutated_val_params, &mut needs);
                }
                transfer_stmt(&mut state, stmt, &env, summaries);
            } else {
                transfer_stmt(&mut state, stmt, &env, summaries);
            }
        }
    }

    let fn_summary = extract_fn_summary(func, &in_states, &env, summaries, needs);
    (in_states, fn_summary)
}

/// Discharges `MirStmt::Check` statements in `func` using verified post-fixpoint `in_states`
/// and callee `summaries`, marking proved checks in place and returning report entries.
pub fn discharge_fn(
    module: &MirModule,
    fn_name: String,
    func: &mut MirFn,
    in_states: &[AbsState],
    summaries: &BTreeMap<usize, FnSummary>,
) -> Vec<CheckReportEntry> {
    if func.blocks.is_empty() {
        return Vec::new();
    }

    let env = build_fn_env(module, func);

    // Phase 3: Discharge checks and collect report entries.
    let mut decisions: Vec<(usize, usize, bool, CheckReportEntry)> = Vec::new();
    for (bb_idx, bb) in func.blocks.iter().enumerate() {
        let mut state = in_states[bb_idx].clone();
        for (stmt_idx, stmt) in bb.stmts.iter().enumerate() {
            if let MirStmt::Check {
                kind,
                span,
                line,
                fact,
                ..
            } = stmt
            {
                let proved = check_fact(&state, fact, &env);
                let fact_desc = describe_fact(fact, &env);
                let (reason, known, missing, fixes) = if proved {
                    (None, Vec::new(), None, Vec::new())
                } else {
                    let rep = build_unproved_report(&state, fact, &env);
                    (Some(rep.reason), rep.known, rep.missing, rep.fixes)
                };
                decisions.push((
                    bb_idx,
                    stmt_idx,
                    proved,
                    CheckReportEntry {
                        fn_id: func.id,
                        fn_name: fn_name.clone(),
                        line: *line,
                        span: *span,
                        kind: *kind,
                        proved,
                        fact_desc,
                        reason,
                        known,
                        missing,
                        fixes,
                    },
                ));
                transfer_stmt(&mut state, stmt, &env, summaries);
            } else {
                transfer_stmt(&mut state, stmt, &env, summaries);
            }
        }
    }

    drop(env);

    let mut entries = Vec::with_capacity(decisions.len());
    for (bb_idx, stmt_idx, is_proved, entry) in decisions {
        if let MirStmt::Check { proved, .. } = &mut func.blocks[bb_idx].stmts[stmt_idx] {
            *proved = is_proved;
        }
        entries.push(entry);
    }
    entries
}

fn step_synchronous(
    func: &MirFn,
    entry_state: &AbsState,
    cur: &[AbsState],
    live_locals_in: &[HashSet<MirLocalId>],
    live_bools_in: &[HashSet<MirLocalId>],
    env: &FnEnv<'_>,
    summaries: &BTreeMap<usize, FnSummary>,
) -> Vec<AbsState> {
    let mut next: Vec<AbsState> = vec![AbsState::Bottom; func.blocks.len()];
    next[0] = entry_state.clone();

    for (bb_idx, bb) in func.blocks.iter().enumerate() {
        let mut state = cur[bb_idx].clone();
        if state.is_bottom() {
            continue;
        }
        for stmt in &bb.stmts {
            transfer_stmt(&mut state, stmt, env, summaries);
            if state.is_bottom() {
                break;
            }
        }
        for (succ, mut edge_state) in transfer_terminator(state, &bb.terminator, env) {
            if edge_state.is_bottom() {
                continue;
            }
            edge_state.prune_dead_temps(&live_locals_in[succ.0], &live_bools_in[succ.0], env);
            next[succ.0] = next[succ.0].join(&edge_state, env);
        }
    }
    next
}

fn build_fn_env<'a>(module: &'a MirModule, func: &'a MirFn) -> FnEnv<'a> {
    let mut addr_taken_locals = HashSet::new();
    let ptr_local_count = func
        .locals
        .iter()
        .filter(|l| matches!(l.ty, MirType::Ptr(_)))
        .count();

    let mut temp_len_candidates: BTreeMap<MirLocalId, Option<String>> = BTreeMap::new();

    for bb in &func.blocks {
        for stmt in &bb.stmts {
            match stmt {
                MirStmt::Assign { place, rvalue, .. } => {
                    scan_rvalue_addr_of(rvalue, &mut addr_taken_locals);
                    if place.projections.is_empty()
                        && let PlaceBase::Local(lid) = place.base
                        && func.locals[lid.0].is_temp
                    {
                        if let Rvalue::Len {
                            place: src_place,
                            container: LenContainer::View | LenContainer::List | LenContainer::String,
                        } = rvalue.as_ref()
                        {
                            let alias = format_simple_place(src_place, func, module);
                            let entry = temp_len_candidates
                                .entry(lid)
                                .or_insert_with(|| Some(format!("{alias}.len")));
                            // If reassigned differently, drop the alias.
                            if entry.as_deref() != Some(&format!("{alias}.len")) {
                                *entry = None;
                            }
                        } else {
                            temp_len_candidates.insert(lid, None);
                        }
                    }
                }
                MirStmt::Call { args, .. } | MirStmt::CallIndirect { args, .. } => {
                    for a in args {
                        scan_operand_addr_of(a, &mut addr_taken_locals);
                    }
                }
                MirStmt::Check { .. }
                | MirStmt::Print { .. }
                | MirStmt::ListPush { .. }
                | MirStmt::ListClear { .. }
                | MirStmt::ListTruncate { .. }
                | MirStmt::ListReserve { .. }
                | MirStmt::AtomicStore { .. }
                | MirStmt::LockSet { .. }
                | MirStmt::RefCow { .. }
                | MirStmt::LoanStart { .. }
                | MirStmt::LoanEnd(_)
                | MirStmt::LiveEnd { .. }
                | MirStmt::Drop { .. } => {}
            }
        }
    }

    let temp_len_names = temp_len_candidates
        .into_iter()
        .filter_map(|(k, v)| v.map(|s| (k, s)))
        .collect();
    let closure_mut_targets = collect_closure_mut_targets(module, func);

    FnEnv {
        module,
        func,
        addr_taken_locals,
        ptr_local_count,
        temp_len_names,
        closure_mut_targets,
    }
}

/// Computes, for each local that holds a `mut fn` value, the exact outer places it can mutate.
/// `Some(places)` means every assignment came from known local `MakeClosure` sites (empty for
/// `own` closures); `None` means unknown origin (parameter, field, `Option`, or call result).
fn collect_closure_mut_targets(
    module: &MirModule,
    func: &MirFn,
) -> BTreeMap<MirLocalId, Option<Vec<Place>>> {
    let mut targets: BTreeMap<MirLocalId, Option<Vec<Place>>> = BTreeMap::new();
    for &pid in &func.params {
        if mir_type_contains_mut_fn(module, &func.locals[pid.0].ty) {
            targets.insert(pid, None);
        }
    }
    for _ in 0..8 {
        let mut changed = false;
        for bb in &func.blocks {
            for stmt in &bb.stmts {
                match stmt {
                    MirStmt::Assign { place, rvalue, .. }
                        if place.projections.is_empty()
                            && let PlaceBase::Local(dest) = place.base =>
                    {
                        if let Some(found) =
                            rvalue_closure_mut_targets(module, rvalue, &place.ty, &targets)
                            && merge_closure_targets(&mut targets, dest, found)
                        {
                            changed = true;
                        }
                    }
                    MirStmt::Call { dest: Some(d), .. }
                    | MirStmt::CallIndirect { dest: Some(d), .. }
                        if d.projections.is_empty()
                            && let PlaceBase::Local(dest) = d.base
                            && mir_type_contains_mut_fn(module, &d.ty)
                            && merge_closure_targets(&mut targets, dest, None) =>
                    {
                        changed = true;
                    }
                    _ => {}
                }
            }
        }
        if !changed {
            break;
        }
    }
    targets
}

fn rvalue_closure_mut_targets(
    module: &MirModule,
    rv: &Rvalue,
    dest_ty: &MirType,
    known: &BTreeMap<MirLocalId, Option<Vec<Place>>>,
) -> Option<Option<Vec<Place>>> {
    match rv {
        Rvalue::MakeClosure {
            is_own, captures, ..
        } => {
            if *is_own {
                return Some(Some(Vec::new()));
            }
            let mut places = Vec::new();
            for c in captures {
                if !c.mutated {
                    continue;
                }
                if c.outer_place.projections.is_empty()
                    && let PlaceBase::Local(cid) = c.outer_place.base
                    && mir_type_contains_mut_fn(module, &c.ty)
                {
                    match known.get(&cid) {
                        Some(Some(nested)) => {
                            for np in nested {
                                if !places.contains(np) {
                                    places.push(np.clone());
                                }
                            }
                        }
                        _ => return Some(None),
                    }
                }
                if !places.contains(&c.outer_place) {
                    places.push(c.outer_place.clone());
                }
            }
            Some(Some(places))
        }
        Rvalue::Use(Operand::Copy(p) | Operand::Move(p))
            if p.projections.is_empty()
                && let PlaceBase::Local(src) = p.base
                && mir_type_contains_mut_fn(module, dest_ty) =>
        {
            if !mir_type_contains_mut_fn(module, &p.ty) {
                Some(Some(Vec::new()))
            } else {
                known.get(&src).cloned()
            }
        }
        Rvalue::Use(Operand::FnRef(_)) if mir_type_contains_mut_fn(module, dest_ty) => {
            Some(Some(Vec::new()))
        }
        _ if mir_type_contains_mut_fn(module, dest_ty) => Some(None),
        _ => None,
    }
}

fn merge_closure_targets(
    map: &mut BTreeMap<MirLocalId, Option<Vec<Place>>>,
    dest: MirLocalId,
    incoming: Option<Vec<Place>>,
) -> bool {
    match (map.get_mut(&dest), incoming) {
        (None, v) => {
            map.insert(dest, v);
            true
        }
        (Some(None), _) => false,
        (Some(slot), None) => {
            *slot = None;
            true
        }
        (Some(Some(existing)), Some(added)) => {
            let mut changed = false;
            for p in added {
                if !existing.contains(&p) {
                    existing.push(p);
                    changed = true;
                }
            }
            changed
        }
    }
}

fn mir_type_contains_mut_fn(module: &MirModule, ty: &MirType) -> bool {
    let mut visited_structs = HashSet::new();
    let mut visited_enums = HashSet::new();
    mir_type_contains_mut_fn_inner(module, ty, &mut visited_structs, &mut visited_enums)
}

fn mir_type_contains_mut_fn_inner(
    module: &MirModule,
    ty: &MirType,
    visited_structs: &mut HashSet<StructId>,
    visited_enums: &mut HashSet<EnumId>,
) -> bool {
    match ty {
        MirType::Fn { is_mut, .. } => *is_mut,
        MirType::Array { elem, .. }
        | MirType::View { elem }
        | MirType::List { elem }
        | MirType::Option(elem)
        | MirType::Ptr(elem) => {
            mir_type_contains_mut_fn_inner(module, elem, visited_structs, visited_enums)
        }
        MirType::Ref { inner }
        | MirType::Weak { inner }
        | MirType::Atomic { inner }
        | MirType::Lock { inner } => {
            mir_type_contains_mut_fn_inner(module, inner, visited_structs, visited_enums)
        }
        MirType::Result { ok, err } => {
            mir_type_contains_mut_fn_inner(module, ok, visited_structs, visited_enums)
                || mir_type_contains_mut_fn_inner(module, err, visited_structs, visited_enums)
        }
        MirType::Struct(sid) => {
            if !visited_structs.insert(*sid) {
                return false;
            }
            module.structs.get(sid.0).is_some_and(|st| {
                st.fields.iter().any(|f| {
                    mir_type_contains_mut_fn_inner(module, &f.ty, visited_structs, visited_enums)
                })
            })
        }
        MirType::Enum(eid) => {
            if !visited_enums.insert(*eid) {
                return false;
            }
            module.enums.get(eid.0).is_some_and(|en| {
                en.variants.iter().any(|v| {
                    v.fields.iter().any(|f| {
                        mir_type_contains_mut_fn_inner(
                            module,
                            &f.ty,
                            visited_structs,
                            visited_enums,
                        )
                    })
                })
            })
        }
        _ => false,
    }
}

fn invalidate_mut_fn_operand(state: &mut AbsState, op: &Operand, env: &FnEnv<'_>) {
    let p = match op {
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => p,
        _ => return,
    };
    if p.projections.is_empty()
        && let PlaceBase::Local(id) = p.base
        && matches!(p.ty, MirType::Fn { is_mut: true, .. })
    {
        if let Some(Some(places)) = env.closure_mut_targets.get(&id) {
            for target in places {
                invalidate_write(state, target, env);
            }
        } else {
            invalidate_all_derefs_and_addr_taken(state, env);
        }
    } else if mir_type_contains_mut_fn(env.module, &p.ty) {
        invalidate_all_derefs_and_addr_taken(state, env);
    }
}

fn format_simple_place(place: &Place, func: &MirFn, module: &MirModule) -> String {
    let mut s = match place.base {
        PlaceBase::Local(id) | PlaceBase::Deref(id) => func.locals[id.0].name.clone(),
        PlaceBase::Global(gid) => module
            .globals
            .get(gid.0)
            .map_or_else(|| format!("global#{}", gid.0), |g| g.name.clone()),
    };
    for proj in &place.projections {
        match proj {
            Projection::Field {
                struct_id,
                field_idx,
                ..
            } => {
                if let Some(st) = module.structs.get(struct_id.0)
                    && let Some(f) = st.fields.get(*field_idx)
                {
                    s.push('.');
                    s.push_str(&f.name);
                } else {
                    s.push_str(&format!(".{field_idx}"));
                }
            }
            Projection::Index { .. } => s.push_str("[_]"),
            Projection::RefDeref { .. } => {}
        }
    }
    s
}

fn scan_operand_addr_of(op: &Operand, out: &mut HashSet<MirLocalId>) {
    if let Operand::AddrOf(place) = op
        && let PlaceBase::Local(id) = place.base
    {
        out.insert(id);
    }
}

fn scan_rvalue_addr_of(rv: &Rvalue, out: &mut HashSet<MirLocalId>) {
    match rv {
        Rvalue::Use(op)
        | Rvalue::Unary { operand: op, .. }
        | Rvalue::Widen { operand: op, .. }
        | Rvalue::Convert { operand: op, .. }
        | Rvalue::OptionSome(op)
        | Rvalue::ResultErr(op) => scan_operand_addr_of(op, out),
        Rvalue::Binary { lhs, rhs, .. } => {
            scan_operand_addr_of(lhs, out);
            scan_operand_addr_of(rhs, out);
        }
        Rvalue::Slice { start, end, .. } => {
            scan_operand_addr_of(start, out);
            scan_operand_addr_of(end, out);
        }
        Rvalue::ArrayLit { elems, .. } => {
            for e in elems {
                scan_operand_addr_of(e, out);
            }
        }
        Rvalue::StructLit { fields, .. } => {
            for (_, op) in fields {
                scan_operand_addr_of(op, out);
            }
        }
        Rvalue::EnumLit { args, .. } => {
            for a in args {
                scan_operand_addr_of(a, out);
            }
        }
        Rvalue::ResultOk(Some(op)) => scan_operand_addr_of(op, out),
        Rvalue::MakeClosure { captures, .. } => {
            for c in captures {
                scan_operand_addr_of(&c.operand, out);
            }
        }
        Rvalue::ListTryPush { value: op, .. }
        | Rvalue::ListTryReserve { cap: op, .. }
        | Rvalue::RefNew { value: op, .. }
        | Rvalue::AtomicNew { value: op, .. }
        | Rvalue::AtomicAdd { delta: op, .. }
        | Rvalue::LockNew { value: op, .. }
        | Rvalue::LockReplace { value: op, .. } => scan_operand_addr_of(op, out),
        Rvalue::RefSame { lhs, rhs, .. } => {
            scan_operand_addr_of(lhs, out);
            scan_operand_addr_of(rhs, out);
        }
        Rvalue::AddrOfPayload { place, .. } => {
            if let PlaceBase::Local(id) | PlaceBase::Deref(id) = place.base {
                out.insert(id);
            }
        }
        Rvalue::ArrayToView { .. }
        | Rvalue::ListToView { .. }
        | Rvalue::ListZero { .. }
        | Rvalue::ListPop { .. }
        | Rvalue::ListClone { .. }
        | Rvalue::ListTryClone { .. }
        | Rvalue::RefClone { .. }
        | Rvalue::RefGet { .. }
        | Rvalue::WeakNew { .. }
        | Rvalue::WeakUpgrade { .. }
        | Rvalue::WeakClone { .. }
        | Rvalue::AtomicLoad { .. }
        | Rvalue::LockGet { .. }
        | Rvalue::Len { .. }
        | Rvalue::ArrayZero { .. }
        | Rvalue::OptionNone
        | Rvalue::ResultOk(None)
        | Rvalue::ReadTag(_)
        | Rvalue::ReadPayload { .. } => {}
    }
}

fn compute_rpo_and_headers(
    func: &MirFn,
) -> (Vec<BlockId>, BTreeMap<BlockId, usize>, HashSet<BlockId>) {
    let mut visited = vec![false; func.blocks.len()];
    let mut postorder = Vec::with_capacity(func.blocks.len());

    // Iterative DFS to avoid stack overflow on very large CFGs.
    let mut stack: Vec<(BlockId, bool)> = vec![(BlockId(0), false)];
    while let Some((bb, expanded)) = stack.pop() {
        if expanded {
            postorder.push(bb);
            continue;
        }
        if visited[bb.0] {
            continue;
        }
        visited[bb.0] = true;
        stack.push((bb, true));
        match func.blocks[bb.0].terminator {
            Terminator::Goto(t) => {
                if !visited[t.0] {
                    stack.push((t, false));
                }
            }
            Terminator::Branch {
                then_bb, else_bb, ..
            } => {
                if !visited[else_bb.0] {
                    stack.push((else_bb, false));
                }
                if !visited[then_bb.0] {
                    stack.push((then_bb, false));
                }
            }
            Terminator::Return(_) | Terminator::Unreachable => {}
        }
    }

    postorder.reverse();
    let rpo_idx: BTreeMap<BlockId, usize> = postorder
        .iter()
        .enumerate()
        .map(|(i, &b)| (b, i))
        .collect();

    let mut loop_headers = HashSet::new();
    for &bb in &postorder {
        let u_pos = rpo_idx[&bb];
        let succs: Vec<BlockId> = match func.blocks[bb.0].terminator {
            Terminator::Goto(t) => vec![t],
            Terminator::Branch {
                then_bb, else_bb, ..
            } => vec![then_bb, else_bb],
            Terminator::Return(_) | Terminator::Unreachable => Vec::new(),
        };
        for s in succs {
            if let Some(&s_pos) = rpo_idx.get(&s)
                && s_pos <= u_pos
            {
                loop_headers.insert(s);
            }
        }
    }

    (postorder, rpo_idx, loop_headers)
}

fn compute_liveness(func: &MirFn) -> (Vec<HashSet<MirLocalId>>, Vec<HashSet<MirLocalId>>) {
    let n = func.blocks.len();
    let mut live_in: Vec<HashSet<MirLocalId>> = vec![HashSet::new(); n];

    loop {
        let mut changed = false;
        for bb_idx in (0..n).rev() {
            let bb = &func.blocks[bb_idx];
            let mut live = HashSet::new();
            match &bb.terminator {
                Terminator::Goto(t) => live.extend(&live_in[t.0]),
                Terminator::Branch {
                    cond,
                    then_bb,
                    else_bb,
                    ..
                } => {
                    live.extend(&live_in[then_bb.0]);
                    live.extend(&live_in[else_bb.0]);
                    collect_operand_locals(cond, &mut live);
                }
                Terminator::Return(Some(op)) => collect_operand_locals(op, &mut live),
                Terminator::Return(None) | Terminator::Unreachable => {}
            }

            for stmt in bb.stmts.iter().rev() {
                match stmt {
                    MirStmt::Assign { place, rvalue, .. } => {
                        if place.projections.is_empty()
                            && let PlaceBase::Local(id) = place.base
                        {
                            live.remove(&id);
                        } else {
                            collect_place_locals(place, &mut live);
                        }
                        collect_rvalue_locals(rvalue, &mut live);
                    }
                    MirStmt::Check { fact, .. } => {
                        collect_check_fact_locals(fact, &mut live);
                    }
                    MirStmt::Call { dest, args, .. } => {
                        if let Some(d) = dest {
                            if d.projections.is_empty()
                                && let PlaceBase::Local(id) = d.base
                            {
                                live.remove(&id);
                            } else {
                                collect_place_locals(d, &mut live);
                            }
                        }
                        for a in args {
                            collect_operand_locals(a, &mut live);
                        }
                    }
                    MirStmt::Print { parts } => {
                        for p in parts {
                            if let MirPrintPart::Value { operand, .. } = p {
                                collect_operand_locals(operand, &mut live);
                            }
                        }
                    }
                    MirStmt::CallIndirect {
                        dest, callee, args, ..
                    } => {
                        if let Some(d) = dest {
                            if d.projections.is_empty()
                                && let PlaceBase::Local(id) = d.base
                            {
                                live.remove(&id);
                            } else {
                                collect_place_locals(d, &mut live);
                            }
                        }
                        collect_operand_locals(callee, &mut live);
                        for a in args {
                            collect_operand_locals(a, &mut live);
                        }
                    }
                    MirStmt::ListPush { place, value, .. }
                    | MirStmt::AtomicStore { place, value, .. }
                    | MirStmt::LockSet { place, value, .. } => {
                        collect_place_locals(place, &mut live);
                        collect_operand_locals(value, &mut live);
                    }
                    MirStmt::ListTruncate { place, new_len, .. } => {
                        collect_place_locals(place, &mut live);
                        collect_operand_locals(new_len, &mut live);
                    }
                    MirStmt::ListReserve { place, cap, .. } => {
                        collect_place_locals(place, &mut live);
                        collect_operand_locals(cap, &mut live);
                    }
                    MirStmt::ListClear { place, .. }
                    | MirStmt::RefCow { place, .. }
                    | MirStmt::Drop { place, .. } => {
                        collect_place_locals(place, &mut live);
                    }
                    MirStmt::LoanStart { .. } | MirStmt::LoanEnd(_) | MirStmt::LiveEnd { .. } => {}
                }
            }

            if live != live_in[bb_idx] {
                live_in[bb_idx] = live;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let live_bools_in: Vec<HashSet<MirLocalId>> = live_in
        .iter()
        .map(|set| {
            set.iter()
                .copied()
                .filter(|id| func.locals[id.0].ty == MirType::Bool)
                .collect()
        })
        .collect();

    (live_in, live_bools_in)
}

fn collect_place_locals(p: &Place, out: &mut HashSet<MirLocalId>) {
    match p.base {
        PlaceBase::Local(id) | PlaceBase::Deref(id) => {
            out.insert(id);
        }
        PlaceBase::Global(_) => {}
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
        | Rvalue::ResultErr(op) => collect_operand_locals(op, out),
        Rvalue::Binary { lhs, rhs, .. } => {
            collect_operand_locals(lhs, out);
            collect_operand_locals(rhs, out);
        }
        Rvalue::ArrayToView { place, .. }
        | Rvalue::Len { place, .. }
        | Rvalue::ReadTag(place)
        | Rvalue::ReadPayload { place, .. }
        | Rvalue::AddrOfPayload { place, .. } => collect_place_locals(place, out),
        Rvalue::Slice {
            place, start, end, ..
        } => {
            collect_place_locals(place, out);
            collect_operand_locals(start, out);
            collect_operand_locals(end, out);
        }
        Rvalue::ArrayLit { elems, .. } => {
            for e in elems {
                collect_operand_locals(e, out);
            }
        }
        Rvalue::StructLit { fields, .. } => {
            for (_, op) in fields {
                collect_operand_locals(op, out);
            }
        }
        Rvalue::EnumLit { args, .. } => {
            for a in args {
                collect_operand_locals(a, out);
            }
        }
        Rvalue::ResultOk(Some(op)) => collect_operand_locals(op, out),
        Rvalue::ListToView { place, .. }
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
        Rvalue::RefNew { value, .. }
        | Rvalue::AtomicNew { value, .. }
        | Rvalue::LockNew { value, .. } => collect_operand_locals(value, out),
        Rvalue::RefSame { lhs, rhs, .. } => {
            collect_operand_locals(lhs, out);
            collect_operand_locals(rhs, out);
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

fn collect_check_fact_locals(fact: &proto_mir::CheckFact, out: &mut HashSet<MirLocalId>) {
    use proto_mir::CheckFact;
    match fact {
        CheckFact::ArithNoOverflow { lhs, rhs, .. }
        | CheckFact::DivNoOverflow { lhs, rhs, .. }
        | CheckFact::ShlNoOverflow { lhs, rhs, .. } => {
            collect_operand_locals(lhs, out);
            collect_operand_locals(rhs, out);
        }
        CheckFact::NegNoOverflow { operand, .. } => collect_operand_locals(operand, out),
        CheckFact::NonZero { divisor, .. } => collect_operand_locals(divisor, out),
        CheckFact::ShiftInRange { shift, .. } => collect_operand_locals(shift, out),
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
        CheckFact::InIntRange { value, .. } => collect_operand_locals(value, out),
        CheckFact::Panic { parts } => {
            for p in parts {
                if let MirPrintPart::Value { operand, .. } = p {
                    collect_operand_locals(operand, out);
                }
            }
        }
        CheckFact::Assert { cond, .. } => collect_operand_locals(cond, out),
        CheckFact::NotEqual { lhs, rhs } => {
            collect_operand_locals(lhs, out);
            collect_operand_locals(rhs, out);
        }
    }
}

pub fn transfer_stmt(
    state: &mut AbsState,
    stmt: &MirStmt,
    env: &FnEnv<'_>,
    summaries: &BTreeMap<usize, FnSummary>,
) {
    if state.is_bottom() {
        return;
    }
    match stmt {
        MirStmt::Assign {
            place,
            rvalue,
            line,
            ..
        } => {
            if let AbsState::Live { core, .. } = state {
                core.prov.cur_line = *line;
            }
            // Invalidating list len when mutating a list via `ListPop`/`ListTryPush`.
            match rvalue.as_ref() {
                Rvalue::ListPop { place: lp, .. } | Rvalue::ListTryPush { place: lp, .. } => {
                    invalidate_write(state, lp, env);
                }
                _ => {}
            }
            transfer_assign(state, place, rvalue, env);
        }
        MirStmt::Check { fact, line, .. } => {
            if let AbsState::Live { core, .. } = state {
                core.prov.cur_line = *line;
            }
            // Plain `assert(cond)` is always checked, so refine `state` assuming `cond` holds.
            // `test assert(cond)` is NEVER assumed as a fact (soundness rule).
            if let proto_mir::CheckFact::Assert { cond, is_test } = fact.as_ref() {
                if !*is_test {
                    let prev = std::mem::replace(state, AbsState::Bottom);
                    *state = split_branch(prev, cond, *line, env).0;
                }
                return;
            }
            assume_check_fact(state, fact, env);
        }
        MirStmt::Call {
            dest, callee, args, ..
        } => {
            apply_call_summary(state, dest.as_ref(), *callee, args, env, summaries);
            // `EXP-14`: plain `fn(...)` arguments cannot change caller locals, so keep all
            // caller facts; for `mut fn(...)` arguments, forget only their captured places.
            for arg in args {
                invalidate_mut_fn_operand(state, arg, env);
            }
        }
        MirStmt::CallIndirect {
            dest,
            callee,
            args,
            arg_modes,
            ..
        } => {
            for (idx, arg) in args.iter().enumerate() {
                let is_mut_param = arg_modes.get(idx).copied() == Some(ParamMode::Mut);
                match arg {
                    Operand::AddrOf(p) => invalidate_write(state, p, env),
                    Operand::Copy(p) | Operand::Move(p)
                        if is_mut_param || matches!(p.ty, MirType::Ptr(_)) =>
                    {
                        if let (MirType::Ptr(inner), PlaceBase::Local(id)) = (&p.ty, p.base) {
                            let deref = Place::deref(id, (**inner).clone());
                            invalidate_write(state, &deref, env);
                        } else {
                            invalidate_write(state, p, env);
                        }
                    }
                    _ => {}
                }
                invalidate_mut_fn_operand(state, arg, env);
            }
            invalidate_mut_fn_operand(state, callee, env);
            if let Some(d) = dest {
                invalidate_write(state, d, env);
            }
        }
        MirStmt::ListPush { place, .. }
        | MirStmt::ListClear { place, .. }
        | MirStmt::ListTruncate { place, .. } => {
            invalidate_write(state, place, env);
        }
        MirStmt::Print { .. }
        | MirStmt::ListReserve { .. }
        | MirStmt::AtomicStore { .. }
        | MirStmt::LockSet { .. }
        | MirStmt::RefCow { .. }
        | MirStmt::LoanStart { .. }
        | MirStmt::LoanEnd(_)
        | MirStmt::LiveEnd { .. }
        | MirStmt::Drop { .. } => {}
    }
}

pub fn invalidate_all_derefs_and_addr_taken(state: &mut AbsState, env: &FnEnv<'_>) {
    state.forget_matching(|s| {
        let Some(pk) = s.place_key() else {
            return false;
        };
        match pk.base {
            PlaceBaseKey::Deref(_) => true,
            PlaceBaseKey::Local(id) => env.addr_taken_locals.contains(&MirLocalId(id)),
        }
    });
}

fn deref_root_type<'a>(id: usize, env: &FnEnv<'a>) -> Option<&'a MirType> {
    let loc = env.func.locals.get(id)?;
    match &loc.ty {
        MirType::Ptr(inner) => Some(inner.as_ref()),
        other => Some(other),
    }
}

fn sym_may_alias_typed_write(
    sym: &Sym,
    spk: &PlaceKey,
    written_root_ty: Option<&MirType>,
    written_ty: &MirType,
    may_len: bool,
    may_tag: bool,
    env: &FnEnv<'_>,
) -> bool {
    match sym {
        Sym::Len(_) => may_len,
        Sym::Tag(_) | Sym::Payload { .. } => may_tag,
        Sym::Place(_) => {
            if let (Some(wt_root), PlaceBaseKey::Deref(other_id)) = (written_root_ty, spk.base)
                && let Some(other_root) = deref_root_type(other_id, env)
                && !types_may_overlap(wt_root, other_root, env.module)
            {
                return false;
            }
            match env.place_type(spk) {
                Some(st) => types_may_overlap(written_ty, st, env.module),
                None => true,
            }
        }
        Sym::EntryParam { .. } | Sym::CallPre { .. } => false,
    }
}

/// Invalidates all facts potentially modified by writing to `place`.
pub fn invalidate_write(state: &mut AbsState, place: &Place, env: &FnEnv<'_>) {
    let may_len = type_may_contain_len(&place.ty, env.module);
    let may_tag = type_may_contain_tag(&place.ty, env.module);

    if let Some(pk) = PlaceKey::from_place(place) {
        if pk.fields.is_empty()
            && let PlaceBaseKey::Local(id) = pk.base
            && let AbsState::Live { bools, .. } = state
        {
            bools.remove(&MirLocalId(id));
        }
        match pk.base {
            PlaceBaseKey::Local(id) => {
                let is_addr_taken = env.addr_taken_locals.contains(&MirLocalId(id));
                let local_root_ty = env.func.locals.get(id).map(|l| &l.ty);
                state.forget_matching(|s| {
                    let Some(spk) = s.place_key() else {
                        return false;
                    };
                    if spk.overlaps_write(&pk) {
                        return true;
                    }
                    if is_addr_taken && matches!(spk.base, PlaceBaseKey::Deref(_)) {
                        return sym_may_alias_typed_write(
                            s,
                            spk,
                            local_root_ty,
                            &place.ty,
                            may_len,
                            may_tag,
                            env,
                        );
                    }
                    false
                });
            }
            PlaceBaseKey::Deref(id) => {
                let may_alias = env.ptr_local_count > 1 || !env.addr_taken_locals.is_empty();
                let written_root_ty = deref_root_type(id, env);
                state.forget_matching(|s| {
                    let Some(spk) = s.place_key() else {
                        return false;
                    };
                    if spk.overlaps_write(&pk) {
                        return true;
                    }
                    if !may_alias {
                        return false;
                    }
                    let may_be_aliased_base = match spk.base {
                        PlaceBaseKey::Deref(other) => other != id,
                        PlaceBaseKey::Local(lid) => {
                            env.addr_taken_locals.contains(&MirLocalId(lid))
                        }
                    };
                    if !may_be_aliased_base {
                        return false;
                    }
                    sym_may_alias_typed_write(
                        s,
                        spk,
                        written_root_ty,
                        &place.ty,
                        may_len,
                        may_tag,
                        env,
                    )
                });
            }
        }
    } else if env.ptr_local_count > 0 {
        // Writing to an indexed element (e.g. `arr[i] = x` or `xs[i] = x` or `self.data[i] = x`):
        // - Cannot modify `Sym::Len(_)` unless the written element itself may contain a `View`/`String`.
        // - Cannot modify `Sym::Tag(_)` unless the written element itself may contain an enum/Option/Result.
        // - Cannot alias a `Deref(other)` whose root pointee type cannot overlap the indexed element type.
        // - When `self` is the sole pointer and we write a specific struct field `(*self).field_k[i]`,
        //   other struct fields of `*self` (such as `self.count` or `self.head`) cannot alias.
        let indexed_elem_ty = place.projections.iter().find_map(|proj| match proj {
            Projection::Index { elem_ty, .. } => Some(elem_ty),
            Projection::Field { .. } | Projection::RefDeref { .. } => None,
        });
        let sole_deref_field = if env.ptr_local_count == 1
            && env.addr_taken_locals.is_empty()
            && let PlaceBase::Deref(pid) = place.base
            && let Some(Projection::Field { field_idx, .. }) = place.projections.first()
        {
            Some((pid.0, *field_idx))
        } else {
            None
        };
        state.forget_matching(|s| {
            let Some(spk) = s.place_key() else {
                return false;
            };
            if !matches!(spk.base, PlaceBaseKey::Deref(_)) {
                return false;
            }
            if matches!(s, Sym::Len(_)) && !may_len {
                return false;
            }
            if matches!(s, Sym::Tag(_) | Sym::Payload { .. }) && !may_tag {
                return false;
            }
            if let Some((pid, fidx)) = sole_deref_field
                && spk.base == PlaceBaseKey::Deref(pid)
                && let Some(&sym_first_field) = spk.fields.first()
                && sym_first_field != fidx
            {
                return false;
            }
            if let Some(elem_ty) = indexed_elem_ty
                && let PlaceBaseKey::Deref(other_id) = spk.base
                && let Some(other_root) = deref_root_type(other_id, env)
                && !types_may_overlap(elem_ty, other_root, env.module)
            {
                return false;
            }
            true
        });
    }
}

/// Invalidates any symbols *other* than `pk` that could alias a write to `pk`,
/// plus clears `pk` from `bools` and `variants` (used before an in-place shift `x = x + c`).
fn invalidate_aliases_only(state: &mut AbsState, pk: &PlaceKey, env: &FnEnv<'_>) {
    let AbsState::Live {
        core,
        bools,
        variants,
    } = state
    else {
        return;
    };
    let target_sym = Sym::Place(pk.clone());
    for bf in bools.values_mut() {
        bf.forget_matching(&|s| s == &target_sym);
    }
    for vf in variants.values_mut() {
        vf.forget_matching(&|s| s == &target_sym);
    }
    variants.retain(|_, vf| !vf.is_empty());

    let written_ty = env.place_type(pk);
    let may_len = written_ty.is_none_or(|t| type_may_contain_len(t, env.module));
    let may_tag = written_ty.is_none_or(|t| type_may_contain_tag(t, env.module));

    match pk.base {
        PlaceBaseKey::Local(id) => {
            if env.addr_taken_locals.contains(&MirLocalId(id)) {
                let local_root_ty = env.func.locals.get(id).map(|l| &l.ty);
                let pred = |s: &Sym| {
                    let Some(spk) = s.place_key() else {
                        return false;
                    };
                    if !matches!(spk.base, PlaceBaseKey::Deref(_)) {
                        return false;
                    }
                    match written_ty {
                        Some(wt) => {
                            sym_may_alias_typed_write(s, spk, local_root_ty, wt, may_len, may_tag, env)
                        }
                        None => true,
                    }
                };
                core.forget_matching(pred);
                for bf in bools.values_mut() {
                    bf.forget_matching(&pred);
                }
                for vf in variants.values_mut() {
                    vf.forget_matching(&pred);
                }
                variants.retain(|_, vf| !vf.is_empty());
            }
        }
        PlaceBaseKey::Deref(id) => {
            if env.ptr_local_count > 1 || !env.addr_taken_locals.is_empty() {
                let written_root_ty = deref_root_type(id, env);
                let pred = |s: &Sym| {
                    let Some(spk) = s.place_key() else {
                        return false;
                    };
                    let may_be_aliased = match spk.base {
                        PlaceBaseKey::Deref(other) => other != id,
                        PlaceBaseKey::Local(lid) => {
                            env.addr_taken_locals.contains(&MirLocalId(lid))
                        }
                    };
                    if !may_be_aliased {
                        return false;
                    }
                    match written_ty {
                        Some(wt) => sym_may_alias_typed_write(
                            s,
                            spk,
                            written_root_ty,
                            wt,
                            may_len,
                            may_tag,
                            env,
                        ),
                        None => true,
                    }
                };
                core.forget_matching(pred);
                for bf in bools.values_mut() {
                    bf.forget_matching(&pred);
                }
                for vf in variants.values_mut() {
                    vf.forget_matching(&pred);
                }
                variants.retain(|_, vf| !vf.is_empty());
            }
        }
    }
}

fn transfer_assign(state: &mut AbsState, place: &Place, rvalue: &Rvalue, env: &FnEnv<'_>) {
    // 1. Plain boolean local assignment: track branch facts for `&&`, `||`, `!`, comparisons.
    if place.ty == MirType::Bool
        && place.projections.is_empty()
        && let PlaceBase::Local(dest_id) = place.base
    {
        let new_bf = {
            let AbsState::Live { core, bools, .. } = state else {
                return;
            };
            compute_bool_facts(core, bools, rvalue, env)
        };
        invalidate_write(state, place, env);
        if let AbsState::Live { bools, .. } = state
            && let Some(bf) = new_bf
        {
            bools.insert(dest_id, bf);
        }
        return;
    }

    let Some(dest_pk) = PlaceKey::from_place(place) else {
        invalidate_write(state, place, env);
        return;
    };

    // 2. Integer place assignment.
    if let MirType::Int(dest_k) = place.ty {
        transfer_int_assign(state, &dest_pk, dest_k, place, rvalue, env);
        return;
    }

    // 3. Non-integer places (views, strings, structs, enums/Option/Result).
    transfer_aggregate_assign(state, &dest_pk, place, rvalue, env);
}

fn transfer_int_assign(
    state: &mut AbsState,
    dest_pk: &PlaceKey,
    dest_k: IntKind,
    place: &Place,
    rvalue: &Rvalue,
    env: &FnEnv<'_>,
) {
    let dest_sym = Sym::Place(dest_pk.clone());

    // Fast path: in-place affine update `x = x + c` or `x = x - c`.
    if let Rvalue::Binary { op, lhs, rhs, .. } = rvalue
        && matches!(op, BinaryOp::Add | BinaryOp::Sub)
        && let AbsState::Live { core, .. } = state
    {
        let a = eval_operand(core, lhs, env);
        let b = eval_operand(core, rhs, env);
        let self_delta = match op {
            BinaryOp::Add if a.sym.as_ref() == Some(&dest_sym) => b.iv.as_exact(),
            BinaryOp::Add if b.sym.as_ref() == Some(&dest_sym) => a.iv.as_exact(),
            BinaryOp::Sub if a.sym.as_ref() == Some(&dest_sym) => {
                b.iv.as_exact().and_then(i128::checked_neg)
            }
            _ => None,
        };
        if let Some(delta) = self_delta {
            let safe_non_wrap = if !dest_k.is_wrapping() {
                true
            } else {
                let shifted = core.interval_of(&dest_sym, env).add(Interval::exact(delta));
                shifted.lo.is_some_and(|l| l >= 0)
                    && shifted.hi.is_some_and(|h| h <= dest_k.max_value())
            };
            if safe_non_wrap {
                invalidate_aliases_only(state, dest_pk, env);
                if let AbsState::Live { core, .. } = state {
                    core.shift_sym_in_place(&dest_sym, delta, env);
                }
                return;
            }
        }
    }

    // General integer assignment: compute post-facts from the pre-assignment `core`.
    let dest_is_temp_alias = dest_pk.fields.is_empty()
        && matches!(dest_pk.base, PlaceBaseKey::Local(id) if env.func.locals[id].is_temp)
        && matches!(
            rvalue,
            Rvalue::Use(Operand::Copy(_)) | Rvalue::Widen { .. } | Rvalue::Len { .. }
        );
    let (computed, alias_prov, payload_unreachable) = {
        let AbsState::Live { core, variants, .. } = state else {
            return;
        };
        let mut unreachable = false;
        let computed = if let Rvalue::ReadPayload {
            place: src_place,
            kind,
            field_idx,
            ..
        } = rvalue
        {
            compute_int_read_payload(src_place, *kind, *field_idx, dest_pk, variants, env, &mut unreachable)
        } else {
            compute_int_rvalue(core, &dest_sym, dest_k, rvalue, env)
        };
        let alias_prov = if dest_is_temp_alias
            && let Some((src_sym, 0)) = &computed.eq_offset
        {
            let lo = core.prov.lo_line.get(src_sym).copied();
            let hi = core.prov.hi_line.get(src_sym).copied();
            let diseqs: Vec<(i128, u32)> = computed
                .neq_consts
                .iter()
                .filter_map(|&c| {
                    core.prov
                        .diseq_const_line
                        .get(&(src_sym.clone(), c))
                        .copied()
                        .map(|l| (c, l))
                })
                .collect();
            Some((lo, hi, diseqs))
        } else {
            None
        };
        (computed, alias_prov, unreachable)
    };

    if payload_unreachable {
        *state = AbsState::Bottom;
        return;
    }

    invalidate_write(state, place, env);

    let AbsState::Live { core, .. } = state else {
        return;
    };
    let mut ok = true;
    if let Some(iv) = computed.iv {
        ok &= core.tighten_interval(&dest_sym, iv, env);
    }
    if ok
        && let Some((lo_line, hi_line, _)) = &alias_prov
    {
        match lo_line {
            Some(l) if *l != 0 => {
                core.prov.lo_line.insert(dest_sym.clone(), *l);
            }
            _ => {
                core.prov.lo_line.remove(&dest_sym);
            }
        }
        match hi_line {
            Some(l) if *l != 0 => {
                core.prov.hi_line.insert(dest_sym.clone(), *l);
            }
            _ => {
                core.prov.hi_line.remove(&dest_sym);
            }
        }
    }
    if ok
        && let Some((src_sym, offset)) = computed.eq_offset
        && src_sym != dest_sym
    {
        ok &= core.add_eq_offset(dest_sym.clone(), src_sym, offset, env);
    }
    for (other_sym, bound) in computed.upper_diffs {
        if ok && other_sym != dest_sym {
            ok &= core.add_diff(dest_sym.clone(), other_sym, bound, env);
        }
    }
    for (other_sym, bound) in computed.lower_diffs {
        if ok && other_sym != dest_sym {
            ok &= core.add_diff(other_sym, dest_sym.clone(), bound, env);
        }
    }
    for c in computed.neq_consts {
        if ok {
            ok &= core.add_neq_const(dest_sym.clone(), c, env);
        }
    }
    if ok
        && let Some((_, _, diseqs)) = &alias_prov
    {
        for &(c, l) in diseqs {
            if l != 0 {
                core.prov.diseq_const_line.insert((dest_sym.clone(), c), l);
            }
        }
    }
    if ok && let Some(def) = computed.expr_def {
        core.expr_defs.insert(dest_sym.clone(), def);
    }
    if !ok {
        *state = AbsState::Bottom;
        return;
    }
    // Bridge multi-field enum payload unpacking (e.g. `case Span.Range(a, b):`):
    // record `dest == Payload(src, variant, field_idx)` inside `variants[src][variant]`
    // so subsequent `ReadPayload`s of sibling fields inherit pairwise relations (`a <= b`).
    if let Rvalue::ReadPayload {
        place: src_place,
        kind,
        field_idx,
        ..
    } = rvalue
        && let Some(src_pk) = PlaceKey::from_place(src_place)
        && !dest_pk.overlaps_write(&src_pk)
        && let AbsState::Live { variants, .. } = state
        && let Some(vf) = variants.get_mut(&src_pk)
    {
        let variant = PayloadVariant::from_payload_kind(*kind);
        if let Some(VariantState::Reachable(vc)) = vf.entries.get_mut(&variant) {
            let psym = Sym::Payload {
                place: src_pk,
                variant,
                field_idx: *field_idx,
                subfields: Vec::new(),
                leaf: SymLeaf::Value,
            };
            let _ = vc.add_eq_offset(dest_sym, psym, 0, env);
        }
    }
}

struct ComputedInt {
    iv: Option<Interval>,
    /// `dest == src + offset`
    eq_offset: Option<(Sym, i128)>,
    /// `dest - other <= bound`
    upper_diffs: Vec<(Sym, i128)>,
    /// `other - dest <= bound`
    lower_diffs: Vec<(Sym, i128)>,
    /// `dest != c`
    neq_consts: Vec<i128>,
    expr_def: Option<ExprDef>,
}

impl ComputedInt {
    fn from_iv(iv: Interval) -> Self {
        Self {
            iv: Some(iv),
            eq_offset: None,
            upper_diffs: Vec::new(),
            lower_diffs: Vec::new(),
            neq_consts: Vec::new(),
            expr_def: None,
        }
    }

    fn top() -> Self {
        Self {
            iv: None,
            eq_offset: None,
            upper_diffs: Vec::new(),
            lower_diffs: Vec::new(),
            neq_consts: Vec::new(),
            expr_def: None,
        }
    }
}

fn compute_int_read_payload(
    src_place: &Place,
    kind: proto_mir::PayloadKind,
    field_idx: usize,
    dest_pk: &PlaceKey,
    variants: &BTreeMap<PlaceKey, VariantFacts>,
    env: &FnEnv<'_>,
    unreachable: &mut bool,
) -> ComputedInt {
    let Some(src_pk) = PlaceKey::from_place(src_place) else {
        return ComputedInt::top();
    };
    let variant = PayloadVariant::from_payload_kind(kind);
    let Some(vf) = variants.get(&src_pk) else {
        return ComputedInt::top();
    };
    match vf.entries.get(&variant) {
        Some(VariantState::Unreachable) => {
            *unreachable = true;
            ComputedInt::top()
        }
        Some(VariantState::Reachable(vc)) => {
            let psym = Sym::Payload {
                place: src_pk,
                variant,
                field_idx,
                subfields: Vec::new(),
                leaf: SymLeaf::Value,
            };
            let iv = vc.interval_of(&psym, env);
            let mut out = ComputedInt::from_iv(iv);
            for (ds, c) in &vc.diseqs_const {
                if ds == &psym {
                    out.neq_consts.push(*c);
                }
            }
            for ((u, v), &bound) in &vc.diffs {
                if u == &psym && !v.is_payload() {
                    if !v.place_key().is_some_and(|pk| pk.overlaps_write(dest_pk)) {
                        out.upper_diffs.push((v.clone(), bound));
                    }
                } else if v == &psym && !u.is_payload()
                    && !u.place_key().is_some_and(|pk| pk.overlaps_write(dest_pk))
                {
                    out.lower_diffs.push((u.clone(), bound));
                }
            }
            out
        }
        None => ComputedInt::top(),
    }
}

fn compute_int_rvalue(
    core: &CoreState,
    dest_sym: &Sym,
    dest_k: IntKind,
    rvalue: &Rvalue,
    env: &FnEnv<'_>,
) -> ComputedInt {
    match rvalue {
        Rvalue::Use(op) | Rvalue::Widen { operand: op, .. } => {
            let v = eval_operand(core, op, env);
            let mut out = ComputedInt::from_iv(v.iv);
            if let Some(s) = v.sym {
                if &s != dest_sym {
                    out.eq_offset = Some((s.clone(), 0));
                }
                for (ds, c) in &core.diseqs_const {
                    if ds == &s {
                        out.neq_consts.push(*c);
                    }
                }
            }
            out
        }
        Rvalue::Convert { operand, to, .. } => {
            let v = eval_operand(core, operand, env);
            if !to.is_wrapping()
                || (v.iv.lo.is_some_and(|l| l >= 0)
                    && v.iv.hi.is_some_and(|h| h <= to.max_value()))
            {
                let mut out = ComputedInt::from_iv(v.iv);
                if let Some(s) = v.sym
                    && &s != dest_sym
                {
                    out.eq_offset = Some((s, 0));
                }
                out
            } else if let Some(c) = v.iv.as_exact() {
                ComputedInt::from_iv(Interval::exact(to.wrap_value(c)))
            } else {
                ComputedInt::from_iv(Interval::from_int_kind(*to))
            }
        }
        Rvalue::Len { place, container } => match container {
            LenContainer::FixedArray(n) => {
                ComputedInt::from_iv(Interval::exact(i128::try_from(*n).unwrap_or(0)))
            }
            LenContainer::View | LenContainer::List | LenContainer::String => {
                if let Some(pk) = PlaceKey::from_place(place) {
                    let len_sym = Sym::Len(pk);
                    let iv = core.interval_of(&len_sym, env);
                    let mut out = ComputedInt::from_iv(iv);
                    if &len_sym != dest_sym {
                        out.eq_offset = Some((len_sym, 0));
                    }
                    out
                } else {
                    ComputedInt::from_iv(Interval::at_least(0))
                }
            }
        },
        Rvalue::ReadTag(place) => {
            if let Some(pk) = PlaceKey::from_place(place) {
                let tag_sym = Sym::Tag(pk);
                let iv = core.interval_of(&tag_sym, env);
                let mut out = ComputedInt::from_iv(iv);
                if &tag_sym != dest_sym {
                    out.eq_offset = Some((tag_sym, 0));
                }
                out
            } else {
                ComputedInt::from_iv(Interval::at_least(0))
            }
        }
        Rvalue::Unary { op, operand, .. } => {
            let v = eval_operand(core, operand, env);
            match op {
                UnaryOp::Neg => {
                    if !dest_k.is_wrapping() {
                        ComputedInt::from_iv(v.iv.neg())
                    } else if let Some(c) = v.iv.as_exact() {
                        ComputedInt::from_iv(Interval::exact(dest_k.wrap_value(c.wrapping_neg())))
                    } else {
                        ComputedInt::from_iv(Interval::from_int_kind(dest_k))
                    }
                }
                UnaryOp::BitNot => {
                    if let Some(c) = v.iv.as_exact() {
                        if dest_k.is_signed() {
                            ComputedInt::from_iv(Interval::exact(!c))
                        } else {
                            ComputedInt::from_iv(Interval::exact(dest_k.max_value() - c))
                        }
                    } else {
                        ComputedInt::top()
                    }
                }
                UnaryOp::Not => ComputedInt::top(),
            }
        }
        Rvalue::Binary { op, lhs, rhs, .. } => {
            compute_int_binary(core, dest_sym, dest_k, *op, lhs, rhs, env)
        }
        _ => ComputedInt::top(),
    }
}

fn compute_int_binary(
    core: &CoreState,
    dest_sym: &Sym,
    dest_k: IntKind,
    op: BinaryOp,
    lhs: &Operand,
    rhs: &Operand,
    env: &FnEnv<'_>,
) -> ComputedInt {
    let a = eval_operand(core, lhs, env);
    let b = eval_operand(core, rhs, env);

    match op {
        BinaryOp::Add => {
            let math_iv = a.iv.add(b.iv);
            if dest_k.is_wrapping()
                && !(math_iv.lo.is_some_and(|l| l >= 0)
                    && math_iv.hi.is_some_and(|h| h <= dest_k.max_value()))
            {
                return if let (Some(x), Some(y)) = (a.iv.as_exact(), b.iv.as_exact()) {
                    ComputedInt::from_iv(Interval::exact(dest_k.wrap_value(x.wrapping_add(y))))
                } else {
                    ComputedInt::from_iv(Interval::from_int_kind(dest_k))
                };
            }
            let mut out = ComputedInt::from_iv(math_iv);
            if let (Some(sa), Some(c)) = (a.sym.as_ref(), b.iv.as_exact())
                && sa != dest_sym
            {
                out.eq_offset = Some((sa.clone(), c));
            } else if let (Some(sb), Some(c)) = (b.sym.as_ref(), a.iv.as_exact())
                && sb != dest_sym
            {
                out.eq_offset = Some((sb.clone(), c));
            }
            if let Some((lo_s, hi_s, strict_upper)) = match_midpoint_add(core, &a, &b, env) {
                // `lo <= lo + (hi - lo) / k <= hi - (1 if lo < hi else 0)`
                out.lower_diffs.push((lo_s, 0));
                out.upper_diffs
                    .push((hi_s, if strict_upper { -1 } else { 0 }));
            }
            out
        }
        BinaryOp::Sub => {
            let math_iv = a.iv.sub(b.iv);
            if dest_k.is_wrapping()
                && !(math_iv.lo.is_some_and(|l| l >= 0)
                    && math_iv.hi.is_some_and(|h| h <= dest_k.max_value()))
            {
                return if let (Some(x), Some(y)) = (a.iv.as_exact(), b.iv.as_exact()) {
                    ComputedInt::from_iv(Interval::exact(dest_k.wrap_value(x.wrapping_sub(y))))
                } else {
                    ComputedInt::from_iv(Interval::from_int_kind(dest_k))
                };
            }
            let mut out = ComputedInt::from_iv(math_iv);
            if let (Some(sa), Some(c)) = (a.sym.as_ref(), b.iv.as_exact())
                && sa != dest_sym
                && let Some(neg_c) = c.checked_neg()
            {
                out.eq_offset = Some((sa.clone(), neg_c));
            }
            if let (Some(sa), Some(sb)) = (a.sym.as_ref(), b.sym.as_ref()) {
                if sa == sb {
                    out.iv = Some(Interval::exact(0));
                } else {
                    if let Some(d_hi) = core.diff_bound(sa, sb, env) {
                        out.iv = out.iv.and_then(|iv| iv.intersect(Interval::at_most(d_hi)));
                    }
                    if let Some(rev_hi) = core.diff_bound(sb, sa, env)
                        && let Some(d_lo) = rev_hi.checked_neg()
                    {
                        out.iv = out.iv.and_then(|iv| iv.intersect(Interval::at_least(d_lo)));
                    }
                    if sa != dest_sym && sb != dest_sym {
                        out.expr_def = Some(ExprDef::Sub(sa.clone(), sb.clone()));
                    }
                }
            }
            if let Some(sa) = a.sym.as_ref()
                && sa != dest_sym
                && let Some(b_lo) = b.iv.lo
                && let Some(neg_blo) = b_lo.checked_neg()
            {
                // `a - b <= a - b_lo`  =>  `dest - a <= -b_lo`.
                out.upper_diffs.push((sa.clone(), neg_blo));
            }
            out
        }
        BinaryOp::Mul => {
            let math_iv = a.iv.mul(b.iv);
            if dest_k.is_wrapping()
                && !(math_iv.lo.is_some_and(|l| l >= 0)
                    && math_iv.hi.is_some_and(|h| h <= dest_k.max_value()))
            {
                return if let (Some(x), Some(y)) = (a.iv.as_exact(), b.iv.as_exact()) {
                    ComputedInt::from_iv(Interval::exact(dest_k.wrap_value(x.wrapping_mul(y))))
                } else {
                    ComputedInt::from_iv(Interval::from_int_kind(dest_k))
                };
            }
            ComputedInt::from_iv(math_iv)
        }
        BinaryOp::Div => {
            let iv = a.iv.div_trunc(b.iv);
            let mut out = ComputedInt::from_iv(iv);
            if let (Some(sa), Some(k)) = (a.sym.as_ref(), b.iv.as_exact())
                && k >= 2
                && sa != dest_sym
            {
                out.expr_def = Some(ExprDef::DivConst(sa.clone(), k));
                if a.iv.lo.is_some_and(|l| l >= 1) {
                    out.upper_diffs.push((sa.clone(), -1));
                } else if a.iv.lo.is_some_and(|l| l >= 0) {
                    out.upper_diffs.push((sa.clone(), 0));
                }
            }
            out
        }
        BinaryOp::Rem => {
            let iv = a.iv.rem_trunc(b.iv);
            let mut out = ComputedInt::from_iv(iv);
            if a.iv.lo.is_some_and(|l| l >= 0)
                && b.iv.lo.is_some_and(|l| l >= 1)
                && let Some(sb) = b.sym.as_ref()
                && sb != dest_sym
            {
                // For `a >= 0, b >= 1`: `0 <= a % b < b`.
                out.upper_diffs.push((sb.clone(), -1));
            }
            out
        }
        BinaryOp::BitAnd => {
            if let (Some(x), Some(y)) = (a.iv.as_exact(), b.iv.as_exact()) {
                return ComputedInt::from_iv(Interval::exact(x & y));
            }
            let mut iv = Interval::TOP;
            if let Some(m) = a.iv.as_exact()
                && m >= 0
            {
                iv = iv.intersect(Interval::range(0, m)).unwrap_or(iv);
            }
            if let Some(m) = b.iv.as_exact()
                && m >= 0
            {
                iv = iv.intersect(Interval::range(0, m)).unwrap_or(iv);
            }
            if a.iv.lo.is_some_and(|l| l >= 0) && b.iv.lo.is_some_and(|l| l >= 0) {
                let hi = match (a.iv.hi, b.iv.hi) {
                    (Some(x), Some(y)) => Some(x.min(y)),
                    (Some(x), None) | (None, Some(x)) => Some(x),
                    (None, None) => None,
                };
                iv = iv.intersect(Interval { lo: Some(0), hi }).unwrap_or(iv);
            }
            ComputedInt::from_iv(iv)
        }
        BinaryOp::BitOr => {
            if let (Some(x), Some(y)) = (a.iv.as_exact(), b.iv.as_exact()) {
                ComputedInt::from_iv(Interval::exact(x | y))
            } else if a.iv.lo.is_some_and(|l| l >= 0) && b.iv.lo.is_some_and(|l| l >= 0) {
                ComputedInt::from_iv(Interval::at_least(0))
            } else {
                ComputedInt::top()
            }
        }
        BinaryOp::BitXor => {
            if let (Some(x), Some(y)) = (a.iv.as_exact(), b.iv.as_exact()) {
                ComputedInt::from_iv(Interval::exact(x ^ y))
            } else if a.iv.lo.is_some_and(|l| l >= 0) && b.iv.lo.is_some_and(|l| l >= 0) {
                ComputedInt::from_iv(Interval::at_least(0))
            } else {
                ComputedInt::top()
            }
        }
        BinaryOp::Shr => {
            if a.iv.lo.is_some_and(|l| l >= 0) && b.iv.lo.is_some_and(|l| l >= 0) {
                let lo = match (a.iv.lo, b.iv.hi) {
                    (Some(al), Some(bh)) if bh < 127 => Some(al >> (bh as u32)),
                    _ => Some(0),
                };
                let hi = match (a.iv.hi, b.iv.lo) {
                    (Some(ah), Some(bl)) if bl < 127 => Some(ah >> (bl as u32)),
                    (Some(ah), None) => Some(ah),
                    _ => None,
                };
                ComputedInt::from_iv(Interval { lo, hi })
            } else {
                ComputedInt::top()
            }
        }
        BinaryOp::Shl => {
            if let (Some(al), Some(ah), Some(bl), Some(bh)) =
                (a.iv.lo, a.iv.hi, b.iv.lo, b.iv.hi)
                && bl >= 0
                && bh < i128::from(dest_k.bit_width())
            {
                let pow_lo = 1_i128 << (bl as u32);
                let pow_hi = 1_i128 << (bh as u32);
                let min_v = if al < 0 {
                    al.checked_mul(pow_hi)
                } else {
                    al.checked_mul(pow_lo)
                };
                let max_v = if ah >= 0 {
                    ah.checked_mul(pow_hi)
                } else {
                    ah.checked_mul(pow_lo)
                };
                if let (Some(lo), Some(hi)) = (min_v, max_v) {
                    if !dest_k.is_wrapping() {
                        return ComputedInt::from_iv(Interval::range(lo, hi));
                    }
                    if lo >= 0 && hi <= dest_k.max_value() {
                        return ComputedInt::from_iv(Interval::range(lo, hi));
                    }
                    if lo == hi {
                        return ComputedInt::from_iv(Interval::exact(dest_k.wrap_value(lo)));
                    }
                }
            }
            ComputedInt::top()
        }
        _ => ComputedInt::top(),
    }
}

fn transfer_aggregate_assign(
    state: &mut AbsState,
    dest_pk: &PlaceKey,
    place: &Place,
    rvalue: &Rvalue,
    env: &FnEnv<'_>,
) {
    // Capture any pre-assignment facts before invalidating `place`.
    struct FieldFact {
        path: Vec<usize>,
        int_iv: Option<Interval>,
        eq: Option<(Sym, i128)>,
        upper_diffs: Vec<(Sym, i128)>,
        lower_diffs: Vec<(Sym, i128)>,
        len_iv: Option<Interval>,
    }

    fn collect_copied_subfields(
        core: &CoreState,
        src_pk: &PlaceKey,
        prefix: &[usize],
        out: &mut Vec<FieldFact>,
    ) {
        for (sym, iv) in &core.intervals {
            let Some(pk) = sym.place_key() else {
                continue;
            };
            if pk.base != src_pk.base
                || pk.fields.len() <= src_pk.fields.len()
                || !pk.fields.starts_with(&src_pk.fields)
            {
                continue;
            }
            let mut path = prefix.to_vec();
            path.extend_from_slice(&pk.fields[src_pk.fields.len()..]);
            match sym {
                Sym::Place(_) => out.push(FieldFact {
                    path,
                    int_iv: Some(*iv),
                    eq: Some((sym.clone(), 0)),
                    upper_diffs: Vec::new(),
                    lower_diffs: Vec::new(),
                    len_iv: None,
                }),
                Sym::Len(_) => out.push(FieldFact {
                    path,
                    int_iv: None,
                    eq: None,
                    upper_diffs: Vec::new(),
                    lower_diffs: Vec::new(),
                    len_iv: Some(*iv),
                }),
                Sym::Tag(_) | Sym::Payload { .. } | Sym::EntryParam { .. } | Sym::CallPre { .. } => {}
            }
        }
    }

    fn build_constructed_variant_facts(
        core: &CoreState,
        dest_pk: &PlaceKey,
        dest_ty: &MirType,
        constructed: PayloadVariant,
        payload_ops: &[&Operand],
        env: &FnEnv<'_>,
    ) -> VariantFacts {
        let mut vf = VariantFacts::new();
        for v in variants_of_type(dest_ty, env.module) {
            if v != constructed {
                vf.entries.insert(v, VariantState::Unreachable);
            }
        }
        if payload_ops.is_empty() {
            return vf;
        }
        let mut vc_core = core.clone();
        let mut created_syms: Vec<Sym> = Vec::new();
        for (field_idx, &op) in payload_ops.iter().enumerate() {
            let Some(field_ty) = env.payload_type(dest_pk, constructed, field_idx, &[]) else {
                continue;
            };
            match field_ty {
                MirType::Int(_) => {
                    let v = eval_operand(core, op, env);
                    let psym = Sym::Payload {
                        place: dest_pk.clone(),
                        variant: constructed,
                        field_idx,
                        subfields: Vec::new(),
                        leaf: SymLeaf::Value,
                    };
                    let mut ok = vc_core.tighten_interval(&psym, v.iv, env);
                    if ok && let Some(src_sym) = v.sym {
                        if !src_sym
                            .place_key()
                            .is_some_and(|pk| pk.overlaps_write(dest_pk))
                        {
                            ok &= vc_core.add_eq_offset(psym.clone(), src_sym.clone(), 0, env);
                        }
                        for (ds, c) in &core.diseqs_const {
                            if ok && ds == &src_sym {
                                ok &= vc_core.add_neq_const(psym.clone(), *c, env);
                            }
                        }
                    }
                    if ok {
                        created_syms.push(psym);
                    }
                }
                MirType::View { .. } | MirType::String => {
                    let psym = Sym::Payload {
                        place: dest_pk.clone(),
                        variant: constructed,
                        field_idx,
                        subfields: Vec::new(),
                        leaf: SymLeaf::Len,
                    };
                    let mut ok = true;
                    match op {
                        Operand::Copy(p) => {
                            if let Some(src_pk) = PlaceKey::from_place(p) {
                                let src_len = Sym::Len(src_pk.clone());
                                let iv = core.interval_of(&src_len, env);
                                ok &= vc_core.tighten_interval(&psym, iv, env);
                                if ok && !src_pk.overlaps_write(dest_pk) {
                                    ok &= vc_core.add_eq_offset(psym.clone(), src_len, 0, env);
                                }
                            }
                        }
                        Operand::ConstString(s) => {
                            ok &= vc_core.tighten_interval(
                                &psym,
                                Interval::exact(i128::try_from(s.len()).unwrap_or(0)),
                                env,
                            );
                        }
                        Operand::ConstRef(cid) => {
                            if let Some(c) = env.module.consts.get(cid.0)
                                && let MirConstInit::String(s) = &c.init
                            {
                                ok &= vc_core.tighten_interval(
                                    &psym,
                                    Interval::exact(i128::try_from(s.len()).unwrap_or(0)),
                                    env,
                                );
                            }
                        }
                        _ => {}
                    }
                    if ok {
                        created_syms.push(psym);
                    }
                }
                MirType::Enum(_) | MirType::Option(_) | MirType::Result { .. } => {
                    if let Operand::Copy(p) = op
                        && let Some(src_pk) = PlaceKey::from_place(p)
                    {
                        let psym = Sym::Payload {
                            place: dest_pk.clone(),
                            variant: constructed,
                            field_idx,
                            subfields: Vec::new(),
                            leaf: SymLeaf::Tag,
                        };
                        let src_tag = Sym::Tag(src_pk.clone());
                        let iv = core.interval_of(&src_tag, env);
                        let mut ok = vc_core.tighten_interval(&psym, iv, env);
                        if ok && !src_pk.overlaps_write(dest_pk) {
                            ok &= vc_core.add_eq_offset(psym.clone(), src_tag, 0, env);
                        }
                        if ok {
                            created_syms.push(psym);
                        }
                    }
                }
                MirType::Struct(_) => {
                    if let Operand::Copy(p) = op
                        && let Some(src_pk) = PlaceKey::from_place(p)
                    {
                        let mut sub = Vec::new();
                        collect_copied_subfields(core, &src_pk, &[], &mut sub);
                        for ff in sub {
                            if let Some(iv) = ff.int_iv {
                                let psym = Sym::Payload {
                                    place: dest_pk.clone(),
                                    variant: constructed,
                                    field_idx,
                                    subfields: ff.path.clone(),
                                    leaf: SymLeaf::Value,
                                };
                                let mut ok = vc_core.tighten_interval(&psym, iv, env);
                                if ok
                                    && let Some((src, off)) = ff.eq
                                    && !src.place_key().is_some_and(|pk| pk.overlaps_write(dest_pk))
                                {
                                    ok &= vc_core.add_eq_offset(psym.clone(), src, off, env);
                                }
                                if ok {
                                    created_syms.push(psym);
                                }
                            }
                            if let Some(liv) = ff.len_iv {
                                let psym = Sym::Payload {
                                    place: dest_pk.clone(),
                                    variant: constructed,
                                    field_idx,
                                    subfields: ff.path,
                                    leaf: SymLeaf::Len,
                                };
                                if vc_core.tighten_interval(&psym, liv, env) {
                                    created_syms.push(psym);
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        for ps in &created_syms {
            vc_core.materialize_diffs_for(ps, env);
        }
        // Drop any symbol overlapping `dest_pk` (except `Payload` itself).
        vc_core.forget_matching(|s| {
            !s.is_payload() && s.place_key().is_some_and(|pk| pk.overlaps_write(dest_pk))
        });
        let projected = vc_core.project_anchored(Sym::is_payload);
        if !projected.is_empty() {
            vf.entries
                .insert(constructed, VariantState::Reachable(projected));
        }
        vf
    }

    enum PostAggregate {
        None,
        Unreachable,
        LenExact(i128),
        LenFrom {
            iv: Interval,
            eq_offset: Option<(Sym, i128)>,
            upper_diffs: Vec<(Sym, i128)>,
            lower_diffs: Vec<(Sym, i128)>,
        },
        TagExact(i128, VariantFacts),
        TagCopy(Sym, Interval, Option<VariantFacts>),
        StructFields(Vec<FieldFact>),
    }

    let post = {
        let AbsState::Live { core, variants, .. } = state else {
            return;
        };
        match rvalue {
            Rvalue::ArrayToView { len, .. } => {
                PostAggregate::LenExact(i128::try_from(*len).unwrap_or(0))
            }
            Rvalue::Slice {
                place: base_place,
                container,
                start,
                end,
                inclusive,
                ..
            } => {
                let s = eval_operand(core, start, env);
                let e = eval_operand(core, end, env);
                let mut iv = e.iv.sub(s.iv);
                if *inclusive {
                    iv = iv.add(Interval::exact(1));
                }
                iv = iv.intersect(Interval::at_least(0)).unwrap_or(Interval::at_least(0));
                let eq_offset = if let (Some(cs), Some(es)) = (s.iv.as_exact(), e.sym.clone()) {
                    let bonus = i128::from(*inclusive);
                    bonus.checked_sub(cs).map(|off| (es, off))
                } else {
                    None
                };
                let mut upper_diffs = Vec::new();
                if s.iv.lo.is_some_and(|l| l >= 0) {
                    if let Some(es) = e.sym.clone() {
                        upper_diffs.push((es, i128::from(*inclusive)));
                    }
                    if let proto_mir::IndexContainer::View = container
                        && let Some(bpk) = PlaceKey::from_place(base_place)
                    {
                        upper_diffs.push((Sym::Len(bpk), 0));
                    }
                }
                PostAggregate::LenFrom {
                    iv,
                    eq_offset,
                    upper_diffs,
                    lower_diffs: Vec::new(),
                }
            }
            Rvalue::Use(Operand::ConstString(s)) => {
                PostAggregate::LenExact(i128::try_from(s.len()).unwrap_or(0))
            }
            Rvalue::Use(Operand::ConstRef(cid)) => {
                if let Some(c) = env.module.consts.get(cid.0)
                    && let MirConstInit::String(s) = &c.init
                {
                    PostAggregate::LenExact(i128::try_from(s.len()).unwrap_or(0))
                } else {
                    PostAggregate::None
                }
            }
            Rvalue::Use(Operand::Copy(src_place)) => {
                if let Some(src_pk) = PlaceKey::from_place(src_place)
                    && &src_pk != dest_pk
                {
                    match place.ty {
                        MirType::View { .. } | MirType::String => {
                            let src_len = Sym::Len(src_pk);
                            let iv = core.interval_of(&src_len, env);
                            PostAggregate::LenFrom {
                                iv,
                                eq_offset: Some((src_len, 0)),
                                upper_diffs: Vec::new(),
                                lower_diffs: Vec::new(),
                            }
                        }
                        MirType::Enum(_) | MirType::Option(_) | MirType::Result { .. } => {
                            let src_tag = Sym::Tag(src_pk.clone());
                            let iv = core.interval_of(&src_tag, env);
                            let copied_vf = variants
                                .get(&src_pk)
                                .map(|vf| vf.remap_place(&src_pk, dest_pk));
                            PostAggregate::TagCopy(src_tag, iv, copied_vf)
                        }
                        MirType::Struct(_) => {
                            let mut field_facts = Vec::new();
                            collect_copied_subfields(core, &src_pk, &[], &mut field_facts);
                            PostAggregate::StructFields(field_facts)
                        }
                        _ => PostAggregate::None,
                    }
                } else {
                    PostAggregate::None
                }
            }
            Rvalue::StructLit { struct_id, fields } => {
                let mut field_facts = Vec::new();
                let mut provided = HashSet::new();
                for (fidx, op) in fields {
                    provided.insert(*fidx);
                    if let Operand::Copy(p) = op
                        && matches!(p.ty, MirType::Struct(_))
                        && let Some(src_pk) = PlaceKey::from_place(p)
                    {
                        collect_copied_subfields(core, &src_pk, &[*fidx], &mut field_facts);
                        continue;
                    }
                    let v = eval_operand(core, op, env);
                    let int_iv = if v.int_kind.is_some() { Some(v.iv) } else { None };
                    let eq = v.sym.map(|s| (s, 0));
                    let len_iv = match op {
                        Operand::Copy(p)
                            if matches!(p.ty, MirType::View { .. } | MirType::String) =>
                        {
                            PlaceKey::from_place(p).map(|pk| core.interval_of(&Sym::Len(pk), env))
                        }
                        Operand::ConstString(s) => {
                            Some(Interval::exact(i128::try_from(s.len()).unwrap_or(0)))
                        }
                        _ => None,
                    };
                    field_facts.push(FieldFact {
                        path: vec![*fidx],
                        int_iv,
                        eq,
                        upper_diffs: Vec::new(),
                        lower_diffs: Vec::new(),
                        len_iv,
                    });
                }
                // Record exact zero-initialization facts for omitted scalar/view/string fields.
                if let Some(sdef) = env.module.structs.get(struct_id.0) {
                    for (fidx, fdef) in sdef.fields.iter().enumerate() {
                        if provided.contains(&fidx) {
                            continue;
                        }
                        match fdef.ty {
                            MirType::Int(_) => field_facts.push(FieldFact {
                                path: vec![fidx],
                                int_iv: Some(Interval::exact(0)),
                                eq: None,
                                upper_diffs: Vec::new(),
                                lower_diffs: Vec::new(),
                                len_iv: None,
                            }),
                            MirType::View { .. } | MirType::String => field_facts.push(FieldFact {
                                path: vec![fidx],
                                int_iv: None,
                                eq: None,
                                upper_diffs: Vec::new(),
                                lower_diffs: Vec::new(),
                                len_iv: Some(Interval::exact(0)),
                            }),
                            _ => {}
                        }
                    }
                }
                PostAggregate::StructFields(field_facts)
            }
            Rvalue::OptionNone => {
                let vf = build_constructed_variant_facts(
                    core,
                    dest_pk,
                    &place.ty,
                    PayloadVariant::OptionNone,
                    &[],
                    env,
                );
                PostAggregate::TagExact(0, vf)
            }
            Rvalue::OptionSome(op) => {
                let vf = build_constructed_variant_facts(
                    core,
                    dest_pk,
                    &place.ty,
                    PayloadVariant::OptionSome,
                    &[op],
                    env,
                );
                PostAggregate::TagExact(1, vf)
            }
            Rvalue::ResultOk(opt_op) => {
                let ops: Vec<&Operand> = opt_op.iter().collect();
                let vf = build_constructed_variant_facts(
                    core,
                    dest_pk,
                    &place.ty,
                    PayloadVariant::ResultOk,
                    &ops,
                    env,
                );
                PostAggregate::TagExact(0, vf)
            }
            Rvalue::ResultErr(op) => {
                let vf = build_constructed_variant_facts(
                    core,
                    dest_pk,
                    &place.ty,
                    PayloadVariant::ResultErr,
                    &[op],
                    env,
                );
                PostAggregate::TagExact(1, vf)
            }
            Rvalue::EnumLit {
                enum_id,
                variant_idx,
                args,
            } => {
                let ops: Vec<&Operand> = args.iter().collect();
                let vf = build_constructed_variant_facts(
                    core,
                    dest_pk,
                    &place.ty,
                    PayloadVariant::Enum {
                        enum_id: enum_id.0,
                        variant_idx: *variant_idx,
                    },
                    &ops,
                    env,
                );
                PostAggregate::TagExact(i128::try_from(*variant_idx).unwrap_or(0), vf)
            }
            Rvalue::ReadPayload {
                place: src_place,
                kind,
                field_idx,
                ..
            } => {
                if let Some(src_pk) = PlaceKey::from_place(src_place)
                    && let Some(vf) = variants.get(&src_pk)
                {
                    let variant = PayloadVariant::from_payload_kind(*kind);
                    match vf.entries.get(&variant) {
                        Some(VariantState::Unreachable) => PostAggregate::Unreachable,
                        Some(VariantState::Reachable(vc)) => match place.ty {
                            MirType::View { .. } | MirType::String => {
                                let psym = Sym::Payload {
                                    place: src_pk,
                                    variant,
                                    field_idx: *field_idx,
                                    subfields: Vec::new(),
                                    leaf: SymLeaf::Len,
                                };
                                let iv = vc.interval_of(&psym, env);
                                let mut upper_diffs = Vec::new();
                                let mut lower_diffs = Vec::new();
                                for ((u, v), &bound) in &vc.diffs {
                                    if u == &psym
                                        && !v.is_payload()
                                        && !v.place_key().is_some_and(|pk| pk.overlaps_write(dest_pk))
                                    {
                                        upper_diffs.push((v.clone(), bound));
                                    } else if v == &psym
                                        && !u.is_payload()
                                        && !u.place_key().is_some_and(|pk| pk.overlaps_write(dest_pk))
                                    {
                                        lower_diffs.push((u.clone(), bound));
                                    }
                                }
                                PostAggregate::LenFrom {
                                    iv,
                                    eq_offset: None,
                                    upper_diffs,
                                    lower_diffs,
                                }
                            }
                            MirType::Enum(_) | MirType::Option(_) | MirType::Result { .. } => {
                                let psym = Sym::Payload {
                                    place: src_pk,
                                    variant,
                                    field_idx: *field_idx,
                                    subfields: Vec::new(),
                                    leaf: SymLeaf::Tag,
                                };
                                let iv = vc.interval_of(&psym, env);
                                if let Some(exact) = iv.as_exact() {
                                    PostAggregate::TagExact(exact, VariantFacts::new())
                                } else {
                                    PostAggregate::None
                                }
                            }
                            MirType::Struct(_) => {
                                let mut field_facts = Vec::new();
                                for (sym, &iv) in &vc.intervals {
                                    if let Sym::Payload {
                                        place: p,
                                        variant: pv,
                                        field_idx: fi,
                                        subfields,
                                        leaf,
                                    } = sym
                                        && p == &src_pk
                                        && *pv == variant
                                        && *fi == *field_idx
                                        && !subfields.is_empty()
                                    {
                                        match leaf {
                                            SymLeaf::Value => {
                                                let mut upper_diffs = Vec::new();
                                                let mut lower_diffs = Vec::new();
                                                for ((u, v), &bound) in &vc.diffs {
                                                    if u == sym
                                                        && !v.is_payload()
                                                        && !v.place_key().is_some_and(|pk| {
                                                            pk.overlaps_write(dest_pk)
                                                        })
                                                    {
                                                        upper_diffs.push((v.clone(), bound));
                                                    } else if v == sym
                                                        && !u.is_payload()
                                                        && !u.place_key().is_some_and(|pk| {
                                                            pk.overlaps_write(dest_pk)
                                                        })
                                                    {
                                                        lower_diffs.push((u.clone(), bound));
                                                    }
                                                }
                                                field_facts.push(FieldFact {
                                                    path: subfields.clone(),
                                                    int_iv: Some(iv),
                                                    eq: None,
                                                    upper_diffs,
                                                    lower_diffs,
                                                    len_iv: None,
                                                });
                                            }
                                            SymLeaf::Len => field_facts.push(FieldFact {
                                                path: subfields.clone(),
                                                int_iv: None,
                                                eq: None,
                                                upper_diffs: Vec::new(),
                                                lower_diffs: Vec::new(),
                                                len_iv: Some(iv),
                                            }),
                                            SymLeaf::Tag => {}
                                        }
                                    }
                                }
                                PostAggregate::StructFields(field_facts)
                            }
                            _ => PostAggregate::None,
                        },
                        None => PostAggregate::None,
                    }
                } else {
                    PostAggregate::None
                }
            }
            _ => PostAggregate::None,
        }
    };

    if matches!(post, PostAggregate::Unreachable) {
        *state = AbsState::Bottom;
        return;
    }

    invalidate_write(state, place, env);

    let AbsState::Live { core, variants, .. } = state else {
        return;
    };
    let mut ok = true;
    match post {
        PostAggregate::None | PostAggregate::Unreachable => {}
        PostAggregate::LenExact(n) => {
            ok &= core.tighten_interval(&Sym::Len(dest_pk.clone()), Interval::exact(n), env);
        }
        PostAggregate::LenFrom {
            iv,
            eq_offset,
            upper_diffs,
            lower_diffs,
        } => {
            let dest_len = Sym::Len(dest_pk.clone());
            ok &= core.tighten_interval(&dest_len, iv, env);
            if ok
                && let Some((src, off)) = eq_offset
                && src != dest_len
            {
                ok &= core.add_eq_offset(dest_len.clone(), src, off, env);
            }
            for (u, b) in upper_diffs {
                if ok && u != dest_len {
                    ok &= core.add_diff(dest_len.clone(), u, b, env);
                }
            }
            for (u, b) in lower_diffs {
                if ok && u != dest_len {
                    ok &= core.add_diff(u, dest_len.clone(), b, env);
                }
            }
        }
        PostAggregate::TagExact(t, vf) => {
            ok &= core.tighten_interval(&Sym::Tag(dest_pk.clone()), Interval::exact(t), env);
            if ok && !vf.is_empty() {
                variants.insert(dest_pk.clone(), vf);
            }
        }
        PostAggregate::TagCopy(src_tag, iv, opt_vf) => {
            let dest_tag = Sym::Tag(dest_pk.clone());
            ok &= core.tighten_interval(&dest_tag, iv, env);
            if ok && src_tag != dest_tag {
                ok &= core.add_eq_offset(dest_tag, src_tag, 0, env);
            }
            if ok
                && let Some(vf) = opt_vf
                && !vf.is_empty()
            {
                variants.insert(dest_pk.clone(), vf);
            }
        }
        PostAggregate::StructFields(fields) => {
            for ff in fields {
                let mut fpk = dest_pk.clone();
                fpk.fields.extend_from_slice(&ff.path);
                if let Some(iv) = ff.int_iv {
                    let fsym = Sym::Place(fpk.clone());
                    ok &= core.tighten_interval(&fsym, iv, env);
                    if ok
                        && let Some((src, off)) = ff.eq
                        && src != fsym
                        && !src.place_key().is_some_and(|pk| pk.overlaps_write(dest_pk))
                    {
                        ok &= core.add_eq_offset(fsym.clone(), src, off, env);
                    }
                    for (u, b) in ff.upper_diffs {
                        if ok && u != fsym {
                            ok &= core.add_diff(fsym.clone(), u, b, env);
                        }
                    }
                    for (u, b) in ff.lower_diffs {
                        if ok && u != fsym {
                            ok &= core.add_diff(u, fsym.clone(), b, env);
                        }
                    }
                }
                if ok && let Some(liv) = ff.len_iv {
                    ok &= core.tighten_interval(&Sym::Len(fpk), liv, env);
                }
            }
        }
    }
    if !ok {
        *state = AbsState::Bottom;
    }
}

fn compute_bool_facts(
    core: &CoreState,
    bools: &BTreeMap<MirLocalId, BoolFacts>,
    rvalue: &Rvalue,
    env: &FnEnv<'_>,
) -> Option<BoolFacts> {
    match rvalue {
        Rvalue::Use(Operand::ConstBool(b)) => Some(BoolFacts::from_const(*b, core)),
        Rvalue::Use(Operand::ConstRef(cid)) => {
            if let Some(c) = env.module.consts.get(cid.0)
                && let MirConstInit::Bool(b) = c.init
            {
                return Some(BoolFacts::from_const(b, core));
            }
            None
        }
        Rvalue::Use(Operand::Copy(p))
            if p.projections.is_empty()
                && let PlaceBase::Local(src_id) = p.base =>
        {
            bools.get(&src_id).cloned()
        }
        Rvalue::Unary {
            op: UnaryOp::Not,
            operand,
            ..
        } => match operand {
            Operand::ConstBool(b) => Some(BoolFacts::from_const(!b, core)),
            Operand::Copy(p)
                if p.projections.is_empty()
                    && let PlaceBase::Local(src_id) = p.base =>
            {
                bools.get(&src_id).map(BoolFacts::negated)
            }
            _ => None,
        },
        Rvalue::Binary {
            op,
            lhs,
            rhs,
            operand_ty,
            ..
        } => match operand_ty {
            MirType::Int(_)
                if matches!(
                    op,
                    BinaryOp::Eq
                        | BinaryOp::NotEq
                        | BinaryOp::Lt
                        | BinaryOp::LtEq
                        | BinaryOp::Gt
                        | BinaryOp::GtEq
                ) =>
            {
                let if_true = refine_int_cmp(core, *op, lhs, rhs, env);
                let if_false = refine_int_cmp(core, negate_cmp(*op), lhs, rhs, env);
                Some(BoolFacts { if_true, if_false })
            }
            MirType::Bool if matches!(op, BinaryOp::Eq | BinaryOp::NotEq) => {
                let is_eq = *op == BinaryOp::Eq;
                match (lhs, rhs) {
                    (Operand::Copy(p), Operand::ConstBool(b))
                    | (Operand::ConstBool(b), Operand::Copy(p))
                        if p.projections.is_empty()
                            && let PlaceBase::Local(src_id) = p.base =>
                    {
                        let bf = bools.get(&src_id)?;
                        if is_eq == *b {
                            Some(bf.clone())
                        } else {
                            Some(bf.negated())
                        }
                    }
                    (Operand::ConstBool(a), Operand::ConstBool(b)) => {
                        Some(BoolFacts::from_const((a == b) == is_eq, core))
                    }
                    _ => None,
                }
            }
            _ => None,
        },
        _ => None,
    }
}

const fn negate_cmp(op: BinaryOp) -> BinaryOp {
    match op {
        BinaryOp::Eq => BinaryOp::NotEq,
        BinaryOp::NotEq => BinaryOp::Eq,
        BinaryOp::Lt => BinaryOp::GtEq,
        BinaryOp::LtEq => BinaryOp::Gt,
        BinaryOp::Gt => BinaryOp::LtEq,
        BinaryOp::GtEq => BinaryOp::Lt,
        other => other,
    }
}

/// Refines a clone of `core` assuming integer comparison `lhs <op> rhs` is true.
/// Returns `None` if the comparison is provably impossible (`Bottom`).
fn refine_int_cmp(
    core: &CoreState,
    op: BinaryOp,
    lhs: &Operand,
    rhs: &Operand,
    env: &FnEnv<'_>,
) -> Option<CoreState> {
    let mut next = core.clone();
    let a = eval_operand(&next, lhs, env);
    let b = eval_operand(&next, rhs, env);

    let ok = match op {
        BinaryOp::Eq => {
            let inter = a.iv.intersect(b.iv)?;
            let mut ok = true;
            if let Some(sa) = &a.sym {
                ok &= next.tighten_interval(sa, inter, env);
            }
            if ok && let Some(sb) = &b.sym {
                ok &= next.tighten_interval(sb, inter, env);
            }
            if ok
                && let (Some(sa), Some(sb)) = (&a.sym, &b.sym)
                && sa != sb
            {
                ok &= next.add_eq_offset(sa.clone(), sb.clone(), 0, env);
            }
            ok
        }
        BinaryOp::NotEq => {
            if let (Some(x), Some(y)) = (a.iv.as_exact(), b.iv.as_exact()) {
                x != y
            } else if let (Some(sa), Some(sb)) = (&a.sym, &b.sym) {
                next.add_neq_sym(sa.clone(), sb.clone(), env)
            } else if let (Some(sa), Some(c)) = (&a.sym, b.iv.as_exact()) {
                next.add_neq_const(sa.clone(), c, env)
            } else if let (Some(sb), Some(c)) = (&b.sym, a.iv.as_exact()) {
                next.add_neq_const(sb.clone(), c, env)
            } else {
                true
            }
        }
        BinaryOp::Lt => refine_le(&mut next, &a, &b, -1, env),
        BinaryOp::LtEq => refine_le(&mut next, &a, &b, 0, env),
        BinaryOp::Gt => refine_le(&mut next, &b, &a, -1, env),
        BinaryOp::GtEq => refine_le(&mut next, &b, &a, 0, env),
        _ => true,
    };

    if ok { Some(next) } else { None }
}

/// Refines `core` assuming `a <= b + offset` (`offset` is `0` for `<=` and `-1` for `<`).
fn refine_le(
    core: &mut CoreState,
    a: &crate::check::OperandVal,
    b: &crate::check::OperandVal,
    offset: i128,
    env: &FnEnv<'_>,
) -> bool {
    if let (Some(al), Some(bh)) = (a.iv.lo, b.iv.hi)
        && let Some(rhs_hi) = bh.checked_add(offset)
        && al > rhs_hi
    {
        return false;
    }
    let mut ok = true;
    if let (Some(sa), Some(bh)) = (&a.sym, b.iv.hi)
        && let Some(max_a) = bh.checked_add(offset)
    {
        ok &= core.tighten_interval(sa, Interval::at_most(max_a), env);
    }
    if ok
        && let (Some(sb), Some(al)) = (&b.sym, a.iv.lo)
        && let Some(min_b) = al.checked_sub(offset)
    {
        ok &= core.tighten_interval(sb, Interval::at_least(min_b), env);
    }
    if ok && let (Some(sa), Some(sb)) = (&a.sym, &b.sym) {
        ok &= core.add_diff(sa.clone(), sb.clone(), offset, env);
    }
    ok
}

fn transfer_terminator(
    state: AbsState,
    term: &Terminator,
    env: &FnEnv<'_>,
) -> Vec<(BlockId, AbsState)> {
    if state.is_bottom() {
        return Vec::new();
    }
    match term {
        Terminator::Goto(target) => vec![(*target, state)],
        Terminator::Branch {
            cond,
            then_bb,
            else_bb,
            line,
        } => {
            let (then_st, else_st) = split_branch(state, cond, *line, env);
            vec![(*then_bb, then_st), (*else_bb, else_st)]
        }
        Terminator::Return(_) | Terminator::Unreachable => Vec::new(),
    }
}

fn split_branch(
    state: AbsState,
    cond: &Operand,
    branch_line: u32,
    env: &FnEnv<'_>,
) -> (AbsState, AbsState) {
    let AbsState::Live {
        core,
        bools,
        variants,
    } = state
    else {
        return (AbsState::Bottom, AbsState::Bottom);
    };

    let const_bool = match cond {
        Operand::ConstBool(b) => Some(*b),
        Operand::ConstRef(cid) => env.module.consts.get(cid.0).and_then(|c| match c.init {
            MirConstInit::Bool(b) => Some(b),
            _ => None,
        }),
        _ => None,
    };
    if let Some(b) = const_bool {
        let live = AbsState::Live {
            core,
            bools,
            variants,
        };
        return if b {
            (live, AbsState::Bottom)
        } else {
            (AbsState::Bottom, live)
        };
    }

    if let Operand::Copy(p) = cond
        && p.projections.is_empty()
        && let PlaceBase::Local(cond_id) = p.base
        && let Some(bf) = bools.get(&cond_id).cloned()
    {
        let then_st = match &bf.if_true {
            None => AbsState::Bottom,
            Some(tc) => {
                let mut c = core.clone();
                c.prov.cur_line = branch_line;
                if c.meet_with(tc, env) {
                    AbsState::Live {
                        core: c,
                        bools: bools.clone(),
                        variants: variants.clone(),
                    }
                } else {
                    AbsState::Bottom
                }
            }
        };
        let else_st = match &bf.if_false {
            None => AbsState::Bottom,
            Some(fc) => {
                let mut c = core;
                c.prov.cur_line = branch_line;
                if c.meet_with(fc, env) {
                    AbsState::Live {
                        core: c,
                        bools,
                        variants,
                    }
                } else {
                    AbsState::Bottom
                }
            }
        };
        return (then_st, else_st);
    }

    let live = AbsState::Live {
        core,
        bools,
        variants,
    };
    (live.clone(), live)
}
