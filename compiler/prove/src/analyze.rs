//! Per-function CFG forward abstract interpretation with RPO worklist,
//! bounded widening, certified narrowing, and check discharging.

use std::collections::{BTreeMap, BTreeSet, HashSet};

use proto_mir::{
    BinaryOp, BlockId, LenContainer, MirConstInit, MirFn, MirLocalId, MirModule, MirPrintPart,
    MirStmt, MirType, Operand, Place, PlaceBase, Projection, Rvalue, Terminator, UnaryOp,
};
use proto_sema::IntKind;

use crate::check::{
    assume_check_fact, build_unproved_report, check_fact, describe_fact, eval_operand,
    match_midpoint_add,
};
use crate::domain::{
    AbsState, BoolFacts, CoreState, ExprDef, FnEnv, Interval, PlaceBaseKey, PlaceKey, Sym,
};
use crate::CheckReportEntry;

/// Number of visits to a loop header before back-edge widening engages.
/// 4 visits allow exact joins so loop relations and counters (`count <= i`) settle
/// before widening, while keeping analysis linear-ish and fast.
const WIDEN_THRESHOLD: u32 = 4;

/// Hard safety cap on visits per block to guarantee fast termination in every case.
const MAX_VISITS_PER_BLOCK: u32 = 16;

/// Runs Layer 1 abstract interpretation on `func`, marks proved `MirStmt::Check`
/// statements in place, and returns report entries for every check in `func`.
pub fn prove_fn(
    module: &MirModule,
    fn_name: String,
    func: &mut MirFn,
) -> Vec<CheckReportEntry> {
    if func.blocks.is_empty() {
        return Vec::new();
    }

    let env = build_fn_env(module, func);
    let (rpo_blocks, rpo_idx, loop_headers) = compute_rpo_and_headers(func);
    let (live_locals_in, live_bools_in) = compute_liveness(func);

    let num_blocks = func.blocks.len();
    let mut in_states: Vec<AbsState> = vec![AbsState::Bottom; num_blocks];
    in_states[0] = AbsState::top();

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
            transfer_stmt(&mut state, stmt, &env);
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
            candidate = step_synchronous(func, &candidate, &live_locals_in, &live_bools_in, &env);
        }
        let verified = step_synchronous(func, &candidate, &live_locals_in, &live_bools_in, &env);
        let is_post_fixpoint = (0..num_blocks)
            .all(|i| verified[i].is_subset_of(&candidate[i], &env));
        if is_post_fixpoint {
            in_states = candidate;
        }
    }

    // Phase 3: Discharge checks and collect report entries.
    // Re-borrow immutably for `env`? We need to mutate `MirStmt::Check { proved }` in `func`,
    // so collect the proof decisions first, then write `proved` back cleanly.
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
                if let AbsState::Live { core, .. } = &mut state {
                    core.prov.cur_line = *line;
                }
                assume_check_fact(&mut state, fact, &env);
            } else {
                transfer_stmt(&mut state, stmt, &env);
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
    cur: &[AbsState],
    live_locals_in: &[HashSet<MirLocalId>],
    live_bools_in: &[HashSet<MirLocalId>],
    env: &FnEnv<'_>,
) -> Vec<AbsState> {
    let mut next: Vec<AbsState> = vec![AbsState::Bottom; func.blocks.len()];
    next[0] = AbsState::top();

    for (bb_idx, bb) in func.blocks.iter().enumerate() {
        let mut state = cur[bb_idx].clone();
        if state.is_bottom() {
            continue;
        }
        for stmt in &bb.stmts {
            transfer_stmt(&mut state, stmt, env);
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
                            container: LenContainer::View | LenContainer::String,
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
                MirStmt::Call { args, .. } => {
                    for a in args {
                        scan_operand_addr_of(a, &mut addr_taken_locals);
                    }
                }
                MirStmt::Check { .. } | MirStmt::Print { .. } => {}
            }
        }
    }

    let temp_len_names = temp_len_candidates
        .into_iter()
        .filter_map(|(k, v)| v.map(|s| (k, s)))
        .collect();

    FnEnv {
        module,
        func,
        addr_taken_locals,
        ptr_local_count,
        temp_len_names,
    }
}

fn format_simple_place(place: &Place, func: &MirFn, module: &MirModule) -> String {
    let loc = &func.locals[match place.base {
        PlaceBase::Local(id) | PlaceBase::Deref(id) => id.0,
    }];
    let mut s = loc.name.clone();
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
        Rvalue::ArrayToView { .. }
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
    }
    for proj in &p.projections {
        if let Projection::Index { index, .. } = proj {
            collect_operand_locals(index, out);
        }
    }
}

fn collect_operand_locals(op: &Operand, out: &mut HashSet<MirLocalId>) {
    if let Operand::Copy(p) | Operand::AddrOf(p) = op {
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
        | Rvalue::ReadPayload { place, .. } => collect_place_locals(place, out),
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
        Rvalue::ArrayZero { .. } | Rvalue::OptionNone | Rvalue::ResultOk(None) => {}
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
    }
}

fn transfer_stmt(state: &mut AbsState, stmt: &MirStmt, env: &FnEnv<'_>) {
    if state.is_bottom() {
        return;
    }
    match stmt {
        MirStmt::Assign {
            place,
            rvalue,
            line,
        } => {
            if let AbsState::Live { core, .. } = state {
                core.prov.cur_line = *line;
            }
            transfer_assign(state, place, rvalue, env);
        }
        MirStmt::Check { fact, line, .. } => {
            if let AbsState::Live { core, .. } = state {
                core.prov.cur_line = *line;
            }
            assume_check_fact(state, fact, env);
        }
        MirStmt::Call { dest, args, .. } => transfer_call(state, dest.as_ref(), args, env),
        MirStmt::Print { .. } => {}
    }
}

fn transfer_call(state: &mut AbsState, dest: Option<&Place>, args: &[Operand], env: &FnEnv<'_>) {
    for arg in args {
        match arg {
            Operand::AddrOf(place) => {
                invalidate_write(state, place, env);
                if matches!(place.base, PlaceBase::Deref(_)) || PlaceKey::from_place(place).is_none()
                {
                    invalidate_all_derefs_and_addr_taken(state, env);
                }
            }
            Operand::Copy(place) if matches!(place.ty, MirType::Ptr(_)) => {
                invalidate_all_derefs_and_addr_taken(state, env);
            }
            _ => {}
        }
    }
    if let Some(d) = dest {
        invalidate_write(state, d, env);
    }
}

fn invalidate_all_derefs_and_addr_taken(state: &mut AbsState, env: &FnEnv<'_>) {
    state.forget_matching(|s| match s.place_key().base {
        PlaceBaseKey::Deref(_) => true,
        PlaceBaseKey::Local(id) => env.addr_taken_locals.contains(&MirLocalId(id)),
    });
}

/// Invalidates all facts potentially modified by writing to `place`.
fn invalidate_write(state: &mut AbsState, place: &Place, env: &FnEnv<'_>) {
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
                state.forget_matching(|s| {
                    s.place_key().overlaps_write(&pk)
                        || (is_addr_taken && matches!(s.place_key().base, PlaceBaseKey::Deref(_)))
                });
            }
            PlaceBaseKey::Deref(id) => {
                let may_alias = env.ptr_local_count > 1 || !env.addr_taken_locals.is_empty();
                state.forget_matching(|s| {
                    if s.place_key().overlaps_write(&pk) {
                        return true;
                    }
                    if may_alias {
                        match s.place_key().base {
                            PlaceBaseKey::Deref(other) => other != id,
                            PlaceBaseKey::Local(lid) => {
                                env.addr_taken_locals.contains(&MirLocalId(lid))
                            }
                        }
                    } else {
                        false
                    }
                });
            }
        }
    } else if env.ptr_local_count > 0 {
        // Writing to an indexed element (e.g. `arr[i] = x` or `xs[i] = x` or `self.data[i] = x`):
        // - Cannot modify `Sym::Len(_)` unless the written element itself may contain a `View`/`String`.
        // - When `self` is the sole pointer and we write a specific struct field `(*self).field_k[i]`,
        //   other struct fields of `*self` (such as `self.count` or `self.head`) cannot alias.
        let may_modify_len = type_may_contain_len(&place.ty, env.module);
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
            if !matches!(s.place_key().base, PlaceBaseKey::Deref(_)) {
                return false;
            }
            if matches!(s, Sym::Len(_)) && !may_modify_len {
                return false;
            }
            if let Some((pid, fidx)) = sole_deref_field {
                let pk = s.place_key();
                if pk.base == PlaceBaseKey::Deref(pid)
                    && let Some(&sym_first_field) = pk.fields.first()
                    && sym_first_field != fidx
                {
                    return false;
                }
            }
            true
        });
    }
}

fn type_may_contain_len(ty: &MirType, module: &MirModule) -> bool {
    match ty {
        MirType::View { .. } | MirType::String => true,
        MirType::Array { elem, .. } | MirType::Option(elem) | MirType::Ptr(elem) => {
            type_may_contain_len(elem, module)
        }
        MirType::Result { ok, err } => {
            type_may_contain_len(ok, module) || type_may_contain_len(err, module)
        }
        MirType::Struct(sid) => module.structs.get(sid.0).is_some_and(|s| {
            s.fields
                .iter()
                .any(|f| type_may_contain_len(&f.ty, module))
        }),
        MirType::Enum(eid) => module.enums.get(eid.0).is_some_and(|e| {
            e.variants
                .iter()
                .any(|v| v.fields.iter().any(|f| type_may_contain_len(&f.ty, module)))
        }),
        MirType::Int(_) | MirType::Bool | MirType::Void | MirType::Env | MirType::Out => false,
    }
}

/// Invalidates any symbols *other* than `pk` that could alias a write to `pk`,
/// plus clears `pk` from `bools` (used before an in-place shift `x = x + c`).
fn invalidate_aliases_only(state: &mut AbsState, pk: &PlaceKey, env: &FnEnv<'_>) {
    let AbsState::Live { core, bools } = state else {
        return;
    };
    let target_sym = Sym::Place(pk.clone());
    for bf in bools.values_mut() {
        bf.forget_matching(&|s| s == &target_sym);
    }
    match pk.base {
        PlaceBaseKey::Local(id) => {
            if env.addr_taken_locals.contains(&MirLocalId(id)) {
                let pred = |s: &Sym| matches!(s.place_key().base, PlaceBaseKey::Deref(_));
                core.forget_matching(pred);
                for bf in bools.values_mut() {
                    bf.forget_matching(&pred);
                }
            }
        }
        PlaceBaseKey::Deref(id) => {
            if env.ptr_local_count > 1 || !env.addr_taken_locals.is_empty() {
                let pred = |s: &Sym| match s.place_key().base {
                    PlaceBaseKey::Deref(other) => other != id,
                    PlaceBaseKey::Local(lid) => env.addr_taken_locals.contains(&MirLocalId(lid)),
                };
                core.forget_matching(pred);
                for bf in bools.values_mut() {
                    bf.forget_matching(&pred);
                }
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
            let AbsState::Live { core, bools } = state else {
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
    let (computed, alias_prov) = {
        let AbsState::Live { core, .. } = state else {
            return;
        };
        let computed = compute_int_rvalue(core, &dest_sym, dest_k, rvalue, env);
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
        (computed, alias_prov)
    };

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
        core.expr_defs.insert(dest_sym, def);
    }
    if !ok {
        *state = AbsState::Bottom;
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
            LenContainer::View | LenContainer::String => {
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
        len_iv: Option<Interval>,
    }

    fn collect_copied_subfields(
        core: &CoreState,
        src_pk: &PlaceKey,
        prefix: &[usize],
        out: &mut Vec<FieldFact>,
    ) {
        for (sym, iv) in &core.intervals {
            let pk = sym.place_key();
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
                    len_iv: None,
                }),
                Sym::Len(_) => out.push(FieldFact {
                    path,
                    int_iv: None,
                    eq: None,
                    len_iv: Some(*iv),
                }),
                Sym::Tag(_) => {}
            }
        }
    }

    enum PostAggregate {
        None,
        LenExact(i128),
        LenFrom {
            iv: Interval,
            eq_offset: Option<(Sym, i128)>,
            upper_diffs: Vec<(Sym, i128)>,
        },
        TagExact(i128),
        TagCopy(Sym, Interval),
        StructFields(Vec<FieldFact>),
    }

    let post = {
        let AbsState::Live { core, .. } = state else {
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
                            }
                        }
                        MirType::Enum(_) | MirType::Option(_) | MirType::Result { .. } => {
                            let src_tag = Sym::Tag(src_pk);
                            let iv = core.interval_of(&src_tag, env);
                            PostAggregate::TagCopy(src_tag, iv)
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
                                len_iv: None,
                            }),
                            MirType::View { .. } | MirType::String => field_facts.push(FieldFact {
                                path: vec![fidx],
                                int_iv: None,
                                eq: None,
                                len_iv: Some(Interval::exact(0)),
                            }),
                            _ => {}
                        }
                    }
                }
                PostAggregate::StructFields(field_facts)
            }
            Rvalue::OptionNone => PostAggregate::TagExact(0),
            Rvalue::OptionSome(_) => PostAggregate::TagExact(1),
            Rvalue::ResultOk(_) => PostAggregate::TagExact(0),
            Rvalue::ResultErr(_) => PostAggregate::TagExact(1),
            Rvalue::EnumLit { variant_idx, .. } => {
                PostAggregate::TagExact(i128::try_from(*variant_idx).unwrap_or(0))
            }
            _ => PostAggregate::None,
        }
    };

    invalidate_write(state, place, env);

    let AbsState::Live { core, .. } = state else {
        return;
    };
    let mut ok = true;
    match post {
        PostAggregate::None => {}
        PostAggregate::LenExact(n) => {
            ok &= core.tighten_interval(&Sym::Len(dest_pk.clone()), Interval::exact(n), env);
        }
        PostAggregate::LenFrom {
            iv,
            eq_offset,
            upper_diffs,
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
        }
        PostAggregate::TagExact(t) => {
            ok &= core.tighten_interval(&Sym::Tag(dest_pk.clone()), Interval::exact(t), env);
        }
        PostAggregate::TagCopy(src_tag, iv) => {
            let dest_tag = Sym::Tag(dest_pk.clone());
            ok &= core.tighten_interval(&dest_tag, iv, env);
            if ok && src_tag != dest_tag {
                ok &= core.add_eq_offset(dest_tag, src_tag, 0, env);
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
                        && !src.place_key().overlaps_write(dest_pk)
                    {
                        ok &= core.add_eq_offset(fsym, src, off, env);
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
    let AbsState::Live { core, bools } = state else {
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
        let live = AbsState::Live { core, bools };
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
                    AbsState::Live { core: c, bools }
                } else {
                    AbsState::Bottom
                }
            }
        };
        return (then_st, else_st);
    }

    let live = AbsState::Live { core, bools };
    (live.clone(), live)
}
