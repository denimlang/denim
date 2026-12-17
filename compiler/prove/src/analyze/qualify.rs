//! Qualifying-check analysis for inferred requirements and `pub` requirement hints.
//!
//! A check qualifies to become a caller requirement only if:
//! 1. It runs on every path from function entry (`bb0`).
//! 2. It comes before any observable output (`print`, stream writes, or capability calls),
//!    before anything that might not finish (a loop or a call that might not return),
//!    before any unproved check that stays in the function, and before any call to a
//!    function that might still run a runtime check (unknown callees count as blocking).
//! 3. Its parameter-only needs completely cover the check (no partial moves) and depend
//!    only on parameters the function never changes.

use std::collections::{BTreeSet, HashSet, VecDeque};

use denim_mir::{
    AssertOrigin, CallGraphEdges, CheckFact, CheckKind, FormatKind, MirFn, MirLocalId, MirModule,
    MirPrintPart, MirStmt, Operand, ParamMode, Place, PlaceBase, Rvalue, Terminator,
    compute_call_sccs,
};
use denim_sema::StdIntrinsic;

use crate::check::check_fact;
use crate::domain::{AbsState, CoreState, FnEnv, Interval, PlaceBaseKey, PlaceKey, Sym};
use crate::summary::{ParamNeed, SumSym, collect_param_needs_for_check};

/// Computes which functions in `mir` may perform observable output, capability/indirect calls,
/// or might not finish (have a loop, recursion, or transitively call such a function).
pub(crate) fn compute_barrier_fns(mir: &MirModule) -> Vec<bool> {
    let n = mir.functions.len();
    let mut blocked = vec![false; n];
    for scc in compute_call_sccs(&mir.functions, CallGraphEdges::DirectCalls) {
        if scc.is_cyclic {
            for idx in scc.members {
                blocked[idx] = true;
            }
        }
    }
    for (idx, func) in mir.functions.iter().enumerate() {
        if blocked[idx] || func.blocks.is_empty() || fn_has_loop(func) {
            blocked[idx] = true;
            continue;
        }
        let test_entries = test_assert_entry_set(func);
        let reachable = reachable_blocks(func);
        'outer: for (bb_idx, bb) in func.blocks.iter().enumerate() {
            if !reachable[bb_idx] || test_entries.contains(&bb_idx) {
                continue;
            }
            for stmt in &bb.stmts {
                if stmt_is_direct_output(stmt) {
                    blocked[idx] = true;
                    break 'outer;
                }
            }
        }
    }
    loop {
        let mut changed = false;
        for (idx, func) in mir.functions.iter().enumerate() {
            if blocked[idx] || func.blocks.is_empty() {
                continue;
            }
            let test_entries = test_assert_entry_set(func);
            let reachable = reachable_blocks(func);
            'fn_scan: for (bb_idx, bb) in func.blocks.iter().enumerate() {
                if !reachable[bb_idx] || test_entries.contains(&bb_idx) {
                    continue;
                }
                for stmt in &bb.stmts {
                    if stmt_calls_blocked(stmt, &blocked) {
                        blocked[idx] = true;
                        changed = true;
                        break 'fn_scan;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    blocked
}

/// Returns `true` if `stmt` is a runtime check that can trap (excludes `EntryAssume` and
/// `test assert`).
pub(crate) fn is_runtime_check(stmt: &MirStmt) -> bool {
    matches!(
        stmt,
        MirStmt::Check { kind, fact, .. }
            if *kind != CheckKind::TestAssert
                && !matches!(
                    fact.as_ref(),
                    CheckFact::Assert {
                        origin: AssertOrigin::EntryAssume,
                        ..
                    }
                )
    )
}

/// Returns `true` if `func` still has any unproved runtime check left in a reachable
/// non-`test assert` block, performs direct output/opaque calls, or calls a function
/// that blocks requirements (unknown callees outside `fn_blocks_req` count as blocking).
pub(crate) fn fn_has_remaining_check_or_barrier(func: &MirFn, fn_blocks_req: &[bool]) -> bool {
    if func.blocks.is_empty() {
        return true;
    }
    let test_entries = test_assert_entry_set(func);
    let reachable = reachable_blocks(func);
    for (bb_idx, bb) in func.blocks.iter().enumerate() {
        if !reachable[bb_idx] || test_entries.contains(&bb_idx) {
            continue;
        }
        for stmt in &bb.stmts {
            if stmt_is_output(stmt, fn_blocks_req) {
                return true;
            }
            if is_runtime_check(stmt) && matches!(stmt, MirStmt::Check { proved: false, .. }) {
                return true;
            }
        }
    }
    false
}

/// Extracts parameter-only needs for an unproved check if and only if they completely
/// cover it: every need is valid for `func` and assuming them proves `fact`.
/// If the needs only partly cover the check (or none are found), returns `None` so the
/// check stays in `func` and blocks later checks (no partial moves).
pub(crate) fn check_becomes_requirement(
    func: &MirFn,
    state: &AbsState,
    fact: &CheckFact,
    env: &FnEnv<'_>,
    mutated_val_params: &BTreeSet<MirLocalId>,
) -> Option<Vec<ParamNeed>> {
    let AbsState::Live { core, .. } = state else {
        return None;
    };
    let mut needs = Vec::new();
    collect_param_needs_for_check(fact, core, env, mutated_val_params, &mut needs);
    needs.retain(|n| crate::infer_reqs::need_valid_for_callee(env.module, func, n));
    if needs.is_empty() {
        return None;
    }
    if !needs_discharge_check(state, fact, &needs, env) {
        return None;
    }
    Some(needs)
}

fn needs_discharge_check(
    state: &AbsState,
    fact: &CheckFact,
    needs: &[ParamNeed],
    env: &FnEnv<'_>,
) -> bool {
    let mut assumed = state.clone();
    if let AbsState::Live { core, .. } = &mut assumed {
        for need in needs {
            match apply_param_need_to_core(core, need, env) {
                Some(true) => {}
                Some(false) => {
                    assumed = AbsState::Bottom;
                    break;
                }
                None => return false,
            }
        }
    }
    if check_fact(&assumed, fact, env) {
        return true;
    }
    if let CheckFact::Assert { cond, origin, .. } = fact {
        return cond_discharged_by_assumed(&assumed, cond, origin, env);
    }
    false
}

fn cond_discharged_by_assumed(
    assumed: &AbsState,
    cond: &Operand,
    origin: &AssertOrigin,
    env: &FnEnv<'_>,
) -> bool {
    if check_fact(
        assumed,
        &CheckFact::Assert {
            cond: cond.clone(),
            is_test: false,
            message: Vec::new(),
            walks_list: false,
            origin: *origin,
        },
        env,
    ) {
        return true;
    }
    let (Operand::Copy(p) | Operand::Move(p)) = cond else {
        return false;
    };
    if !p.projections.is_empty() {
        return false;
    }
    let PlaceBase::Local(lid) = p.base else {
        return false;
    };
    let mut found: Option<(&Operand, &Operand)> = None;
    for bb in &env.func.blocks {
        for stmt in &bb.stmts {
            if let MirStmt::Assign { place, rvalue, .. } = stmt
                && place.projections.is_empty()
                && place.base == PlaceBase::Local(lid)
            {
                if found.is_some() {
                    return false;
                }
                if let Rvalue::Binary {
                    op: denim_sema::BinaryOp::And,
                    lhs,
                    rhs,
                    ..
                } = rvalue.as_ref()
                {
                    found = Some((lhs, rhs));
                } else {
                    return false;
                }
            }
        }
    }
    found.is_some_and(|(lhs, rhs)| {
        cond_discharged_by_assumed(assumed, lhs, origin, env)
            && cond_discharged_by_assumed(assumed, rhs, origin, env)
    })
}

fn apply_param_need_to_core(
    core: &mut CoreState,
    need: &ParamNeed,
    env: &FnEnv<'_>,
) -> Option<bool> {
    match need {
        ParamNeed::LowerBound { sym, min } => {
            let s = sum_sym_to_live_sym(env.func, sym)?;
            Some(core.tighten_interval(&s, Interval::at_least(*min), env))
        }
        ParamNeed::UpperBound { sym, max } => {
            let s = sum_sym_to_live_sym(env.func, sym)?;
            Some(core.tighten_interval(&s, Interval::at_most(*max), env))
        }
        ParamNeed::NonZero { sym } => {
            let s = sum_sym_to_live_sym(env.func, sym)?;
            Some(core.add_neq_const(s, 0, env))
        }
        ParamNeed::Diff { lhs, rhs, bound } => {
            let l = sum_sym_to_live_sym(env.func, lhs)?;
            let r = sum_sym_to_live_sym(env.func, rhs)?;
            Some(core.add_diff(l, r, *bound, env))
        }
    }
}

fn sum_sym_to_live_sym(func: &MirFn, sym: &SumSym) -> Option<Sym> {
    match sym {
        SumSym::ParamPre {
            param_idx,
            fields,
            leaf,
        } => {
            let &pid = func.params.get(*param_idx)?;
            let pk = PlaceKey {
                base: PlaceBaseKey::Local(pid.0),
                fields: fields.clone(),
            };
            Some(Sym::from_place_leaf(pk, *leaf))
        }
        _ => None,
    }
}

fn test_assert_entry_set(func: &MirFn) -> HashSet<usize> {
    func.test_assert_regions
        .iter()
        .map(|(entry, _)| entry.0)
        .collect()
}

fn fn_has_loop(func: &MirFn) -> bool {
    let nb = func.blocks.len();
    if nb == 0 {
        return false;
    }
    // 0 = unvisited, 1 = on stack, 2 = finished
    let mut color = vec![0u8; nb];
    let mut stack: Vec<(usize, Vec<usize>, usize)> = Vec::new();
    color[0] = 1;
    stack.push((0, effective_succs(func, 0), 0));
    while let Some((bb, succs, idx)) = stack.last_mut() {
        if *idx < succs.len() {
            let next = succs[*idx];
            *idx += 1;
            if next >= nb {
                continue;
            }
            if color[next] == 1 {
                return true;
            }
            if color[next] == 0 {
                color[next] = 1;
                stack.push((next, effective_succs(func, next), 0));
            }
        } else {
            color[*bb] = 2;
            stack.pop();
        }
    }
    false
}

/// Returns reachable basic blocks of `func` in reverse postorder from `bb0`
/// over the effective (non-test) CFG where `test_assert_regions` bypass directly to `after_bb`.
pub(crate) fn rpo_blocks(func: &MirFn) -> Vec<usize> {
    rpo_blocks_with(func, effective_succs)
}

/// Returns reachable basic blocks of `func` in reverse postorder from `bb0`
/// over the full MIR CFG (including internal blocks of `test_assert_regions`).
pub(crate) fn cfg_rpo_blocks(func: &MirFn) -> Vec<usize> {
    rpo_blocks_with(func, |f, bb| block_succs(&f.blocks[bb].terminator))
}

fn rpo_blocks_with(func: &MirFn, succs_of: impl Fn(&MirFn, usize) -> Vec<usize>) -> Vec<usize> {
    let nb = func.blocks.len();
    if nb == 0 {
        return Vec::new();
    }
    let mut visited = vec![false; nb];
    let mut postorder = Vec::with_capacity(nb);
    let mut stack: Vec<(usize, Vec<usize>, usize)> = Vec::new();
    visited[0] = true;
    stack.push((0, succs_of(func, 0), 0));
    while let Some((bb, succs, idx)) = stack.last_mut() {
        if *idx < succs.len() {
            let next = succs[*idx];
            *idx += 1;
            if next < nb && !visited[next] {
                visited[next] = true;
                stack.push((next, succs_of(func, next), 0));
            }
        } else {
            postorder.push(*bb);
            stack.pop();
        }
    }
    postorder.reverse();
    postorder
}

/// Per-function precomputed tables for qualifying checks.
pub(crate) struct CheckQualifier {
    test_entries: HashSet<usize>,
    must_run: Vec<bool>,
    barrier_before_block: Vec<bool>,
    first_barrier_stmt: Vec<Option<usize>>,
    excluded_stmts: HashSet<(usize, usize)>,
    unchanged_params: HashSet<MirLocalId>,
}

impl CheckQualifier {
    /// Builds qualification info for `func` using module-wide `fn_blocks_req`.
    pub(crate) fn build(func: &MirFn, fn_blocks_req: &[bool]) -> Self {
        let test_entries = test_assert_entry_set(func);
        let mut must_run = compute_must_run_blocks(func);
        for &te in &test_entries {
            if te < must_run.len() {
                must_run[te] = false;
            }
        }
        let first_barrier_stmt: Vec<Option<usize>> = func
            .blocks
            .iter()
            .enumerate()
            .map(|(bb_idx, bb)| {
                if test_entries.contains(&bb_idx) {
                    return None;
                }
                bb.stmts
                    .iter()
                    .position(|stmt| stmt_is_output(stmt, fn_blocks_req))
            })
            .collect();
        let barrier_before_block = compute_barrier_before_block(func, &first_barrier_stmt);
        let excluded_stmts = find_excluded_check_stmts(func);
        let unchanged_params = find_unchanged_params(func);
        Self {
            test_entries,
            must_run,
            barrier_before_block,
            first_barrier_stmt,
            excluded_stmts,
            unchanged_params,
        }
    }

    /// Merges per-block staying runtime checks as extra barriers and recomputes reachability.
    pub(crate) fn with_extra_barriers(
        mut self,
        func: &MirFn,
        extra_first_barrier: &[Option<usize>],
    ) -> Self {
        for (slot, extra) in self
            .first_barrier_stmt
            .iter_mut()
            .zip(extra_first_barrier.iter().copied())
        {
            if let Some(idx) = extra {
                *slot = Some(slot.map_or(idx, |cur| cur.min(idx)));
            }
        }
        self.barrier_before_block = compute_barrier_before_block(func, &self.first_barrier_stmt);
        self
    }

    /// Returns `true` if `bb_idx` is the entry block of a `test assert` region.
    pub(crate) fn is_test_assert_entry(&self, bb_idx: usize) -> bool {
        self.test_entries.contains(&bb_idx)
    }

    /// Returns `true` if the statement at `(bb_idx, stmt_idx)` runs on every path from entry
    /// and comes before every barrier (output, non-terminating call, staying check, or
    /// call to a function with remaining checks).
    pub(crate) fn stmt_qualifies(&self, bb_idx: usize, stmt_idx: usize) -> bool {
        !self.excluded_stmts.contains(&(bb_idx, stmt_idx))
            && self.must_run.get(bb_idx).copied().unwrap_or(false)
            && !self
                .barrier_before_block
                .get(bb_idx)
                .copied()
                .unwrap_or(true)
            && self
                .first_barrier_stmt
                .get(bb_idx)
                .copied()
                .flatten()
                .is_none_or(|first| stmt_idx < first)
    }

    /// Parameters that `func` never mutates or reassigns.
    pub(crate) fn unchanged_params(&self) -> &HashSet<MirLocalId> {
        &self.unchanged_params
    }
}

/// Returns `true` if `stmt` directly performs output or a capability/indirect call.
fn stmt_is_direct_output(stmt: &MirStmt) -> bool {
    match stmt {
        MirStmt::Print { .. }
        | MirStmt::CallIndirect { .. }
        | MirStmt::ConceptCall { .. }
        | MirStmt::ContextPush { .. }
        | MirStmt::ContextPop { .. } => true,
        MirStmt::Assign { rvalue, .. } => match rvalue.as_ref() {
            Rvalue::StdIntrinsic { kind, .. } => intrinsic_is_output_or_cap(*kind),
            _ => false,
        },
        _ => false,
    }
}

fn stmt_calls_blocked(stmt: &MirStmt, fn_blocks_req: &[bool]) -> bool {
    match stmt {
        MirStmt::Call { callee, .. } => fn_blocks_req.get(callee.0).copied().unwrap_or(true),
        MirStmt::Assign { rvalue, .. } => {
            if let Rvalue::Format { kind, parts } = rvalue.as_ref() {
                let writer_blocked = matches!(
                    kind,
                    FormatKind::Writer { write_fn, .. }
                        if fn_blocks_req.get(write_fn.0).copied().unwrap_or(true)
                );
                writer_blocked
                    || parts.iter().any(|part| {
                        matches!(
                            part,
                            MirPrintPart::Value {
                                format_fn: Some(callee),
                                ..
                            } if fn_blocks_req.get(callee.0).copied().unwrap_or(true)
                        )
                    })
            } else {
                false
            }
        }
        _ => false,
    }
}

/// Returns `true` if `stmt` performs output, a capability call, or calls a barrier function.
fn stmt_is_output(stmt: &MirStmt, fn_blocks_req: &[bool]) -> bool {
    stmt_is_direct_output(stmt) || stmt_calls_blocked(stmt, fn_blocks_req)
}

/// Returns `true` for standard-library intrinsics that perform I/O or capability operations.
fn intrinsic_is_output_or_cap(kind: StdIntrinsic) -> bool {
    matches!(
        kind,
        StdIntrinsic::IoStdout
            | StdIntrinsic::IoStderr
            | StdIntrinsic::IoStdin
            | StdIntrinsic::StreamWrite
            | StdIntrinsic::StreamRead
            | StdIntrinsic::StreamClose
            | StdIntrinsic::StreamIsTty
            | StdIntrinsic::OsArgs
            | StdIntrinsic::OsCwd
            | StdIntrinsic::OsVar
            | StdIntrinsic::OsVars
            | StdIntrinsic::OsEuid
            | StdIntrinsic::OsExit
            | StdIntrinsic::FsExists
            | StdIntrinsic::FsIsDir
            | StdIntrinsic::FsStat
            | StdIntrinsic::FsRead
            | StdIntrinsic::FsWrite
            | StdIntrinsic::FsOpen
            | StdIntrinsic::FsCreate
            | StdIntrinsic::FsOpenAppend
            | StdIntrinsic::FsDir
            | StdIntrinsic::FsDirNext
            | StdIntrinsic::FsDirClose
            | StdIntrinsic::FsMkdir
            | StdIntrinsic::FsRemove
            | StdIntrinsic::FsRename
            | StdIntrinsic::FsLink
            | StdIntrinsic::FsReadLink
            | StdIntrinsic::FsSetMode
            | StdIntrinsic::FsSetLen
            | StdIntrinsic::FsRealPath
            | StdIntrinsic::FsTempDir
            | StdIntrinsic::FsMakeTempDir
            | StdIntrinsic::ProcRun
            | StdIntrinsic::ProcStatus
            | StdIntrinsic::SimDiskNew
            | StdIntrinsic::SimDiskAdd
            | StdIntrinsic::SimDiskFs
            | StdIntrinsic::FmtWriterWriteStr
            | StdIntrinsic::FmtWriterWriteBytes
            | StdIntrinsic::FmtWriterWriteByte
    )
}

fn find_excluded_check_stmts(func: &MirFn) -> HashSet<(usize, usize)> {
    let ghost_lines: HashSet<u32> = func
        .locals
        .iter()
        .filter(|loc| loc.is_ghost && !loc.is_temp && loc.decl_line > 0)
        .map(|loc| loc.decl_line)
        .collect();
    let mut excluded = HashSet::new();
    for (bb_idx, bb) in func.blocks.iter().enumerate() {
        for (stmt_idx, stmt) in bb.stmts.iter().enumerate() {
            if let MirStmt::Check { kind, line, .. } = stmt
                && (*kind == CheckKind::TestAssert || ghost_lines.contains(line))
            {
                excluded.insert((bb_idx, stmt_idx));
            }
        }
    }
    excluded
}

fn effective_succs(func: &MirFn, bb: usize) -> Vec<usize> {
    for &(entry, after) in &func.test_assert_regions {
        if entry.0 == bb {
            return vec![after.0];
        }
    }
    block_succs(&func.blocks[bb].terminator)
}

fn reachable_blocks(func: &MirFn) -> Vec<bool> {
    let nb = func.blocks.len();
    let mut visited = vec![false; nb];
    if nb == 0 {
        return visited;
    }
    let mut queue = VecDeque::new();
    visited[0] = true;
    queue.push_back(0usize);
    while let Some(bb) = queue.pop_front() {
        for succ in effective_succs(func, bb) {
            if succ < nb && !visited[succ] {
                visited[succ] = true;
                queue.push_back(succ);
            }
        }
    }
    visited
}

/// Computes `must_run[t]` = true iff every path from `bb0` (without exiting or
/// looping forever) visits `t`, in `O(B + E)` time.
fn compute_must_run_blocks(func: &MirFn) -> Vec<bool> {
    let nb = func.blocks.len();
    let mut must_run = vec![false; nb];
    if nb == 0 {
        return must_run;
    }
    let path = find_witness_path_to_exit_or_cycle(func);
    let mut path_pos = vec![usize::MAX; nb];
    for (idx, &bb) in path.iter().enumerate() {
        path_pos[bb] = idx;
    }
    let (off_min, off_max) = compute_off_path_reach(func, &path_pos);
    let escapes = path.len();
    let mut furthest = 0usize;
    for (i, &bb) in path.iter().enumerate() {
        if furthest <= i {
            must_run[bb] = true;
        }
        let succs = effective_succs(func, bb);
        if succs.is_empty() {
            furthest = escapes;
            continue;
        }
        for s in succs {
            if s >= nb {
                continue;
            }
            if path_pos[s] != usize::MAX {
                let j = path_pos[s];
                if j <= i {
                    furthest = escapes;
                } else {
                    furthest = furthest.max(j);
                }
            } else {
                if off_min[s] <= i {
                    furthest = escapes;
                }
                furthest = furthest.max(off_max[s]);
            }
        }
    }
    must_run
}

/// Finds a simple path from `bb0` to an exit block or a cycle (BFS prefers shortest).
fn find_witness_path_to_exit_or_cycle(func: &MirFn) -> Vec<usize> {
    let nb = func.blocks.len();
    let mut parent = vec![usize::MAX; nb];
    let mut visited = vec![false; nb];
    let mut queue = VecDeque::new();
    visited[0] = true;
    queue.push_back(0usize);
    let mut end = 0usize;
    'bfs: while let Some(bb) = queue.pop_front() {
        let succs = effective_succs(func, bb);
        if succs.is_empty() {
            end = bb;
            break;
        }
        for s in succs {
            if s >= nb {
                continue;
            }
            if !visited[s] {
                visited[s] = true;
                parent[s] = bb;
                queue.push_back(s);
            } else if is_ancestor_in_tree(bb, s, &parent) {
                end = bb;
                break 'bfs;
            }
        }
    }
    let mut path = Vec::new();
    let mut cur = end;
    while cur != usize::MAX {
        path.push(cur);
        cur = parent[cur];
    }
    path.reverse();
    path
}

fn is_ancestor_in_tree(mut node: usize, target: usize, parent: &[usize]) -> bool {
    while node != usize::MAX {
        if node == target {
            return true;
        }
        node = parent[node];
    }
    false
}

/// For each node outside `path`, computes `(min_path_idx, max_path_idx)` reachable
/// from it using only off-path nodes; `max == escapes` (`path.len()`) if it can
/// reach an exit or a cycle in the off-path subgraph.
fn compute_off_path_reach(func: &MirFn, path_pos: &[usize]) -> (Vec<usize>, Vec<usize>) {
    let nb = func.blocks.len();
    let escapes = path_pos.iter().filter(|&&p| p != usize::MAX).count();
    let sccs = off_path_sccs(func, path_pos);
    let mut off_min = vec![usize::MAX; nb];
    let mut off_max = vec![0usize; nb];
    // Tarjan emits SCCs in reverse topological order (sinks first).
    for comp in sccs {
        let mut comp_min = usize::MAX;
        let mut comp_max = 0usize;
        let is_cycle = comp.len() > 1
            || (comp.len() == 1 && effective_succs(func, comp[0]).contains(&comp[0]));
        if is_cycle {
            comp_max = escapes;
        }
        for &bb in &comp {
            let succs = effective_succs(func, bb);
            if succs.is_empty() {
                comp_max = escapes;
            }
            for s in succs {
                if s >= nb {
                    continue;
                }
                if path_pos[s] != usize::MAX {
                    comp_min = comp_min.min(path_pos[s]);
                    comp_max = comp_max.max(path_pos[s]);
                } else {
                    comp_min = comp_min.min(off_min[s]);
                    comp_max = comp_max.max(off_max[s]);
                }
            }
        }
        for bb in comp {
            off_min[bb] = comp_min;
            off_max[bb] = comp_max;
        }
    }
    (off_min, off_max)
}

/// Iterative Tarjan SCC over nodes where `path_pos[bb] == usize::MAX`.
fn off_path_sccs(func: &MirFn, path_pos: &[usize]) -> Vec<Vec<usize>> {
    let nb = func.blocks.len();
    let mut index = vec![usize::MAX; nb];
    let mut low = vec![0usize; nb];
    let mut on_stack = vec![false; nb];
    let mut tarjan_stack: Vec<usize> = Vec::new();
    let mut next_idx = 0usize;
    let mut sccs = Vec::new();

    for start in 0..nb {
        if path_pos[start] != usize::MAX || index[start] != usize::MAX {
            continue;
        }
        let mut call_stack: Vec<(usize, Vec<usize>, usize)> = Vec::new();
        index[start] = next_idx;
        low[start] = next_idx;
        next_idx += 1;
        on_stack[start] = true;
        tarjan_stack.push(start);
        call_stack.push((start, effective_succs(func, start), 0));

        while let Some((v, succs, si)) = call_stack.last_mut() {
            let v = *v;
            if *si < succs.len() {
                let w = succs[*si];
                *si += 1;
                if w >= nb || path_pos[w] != usize::MAX {
                    continue;
                }
                if index[w] == usize::MAX {
                    index[w] = next_idx;
                    low[w] = next_idx;
                    next_idx += 1;
                    on_stack[w] = true;
                    tarjan_stack.push(w);
                    call_stack.push((w, effective_succs(func, w), 0));
                } else if on_stack[w] {
                    low[v] = low[v].min(index[w]);
                }
            } else {
                call_stack.pop();
                if let Some(&(parent, _, _)) = call_stack.last() {
                    low[parent] = low[parent].min(low[v]);
                }
                if low[v] == index[v] {
                    let mut comp = Vec::new();
                    while let Some(w) = tarjan_stack.pop() {
                        on_stack[w] = false;
                        comp.push(w);
                        if w == v {
                            break;
                        }
                    }
                    sccs.push(comp);
                }
            }
        }
    }
    sccs
}

fn compute_barrier_before_block(func: &MirFn, first_barrier_stmt: &[Option<usize>]) -> Vec<bool> {
    let nb = func.blocks.len();
    let mut reached_clean = vec![false; nb];
    let mut reached_dirty = vec![false; nb];
    if nb == 0 {
        return reached_dirty;
    }
    let mut queue = VecDeque::new();
    reached_clean[0] = true;
    queue.push_back((0usize, false));
    while let Some((bb, dirty)) = queue.pop_front() {
        let out_dirty = dirty || first_barrier_stmt[bb].is_some();
        for succ in effective_succs(func, bb) {
            if succ >= nb {
                continue;
            }
            if out_dirty {
                if !reached_dirty[succ] {
                    reached_dirty[succ] = true;
                    queue.push_back((succ, true));
                }
            } else if !reached_clean[succ] {
                reached_clean[succ] = true;
                queue.push_back((succ, false));
            }
        }
    }
    reached_dirty
}

fn block_succs(term: &Terminator) -> Vec<usize> {
    match term {
        Terminator::Goto(b) => vec![b.0],
        Terminator::Branch {
            then_bb, else_bb, ..
        } => vec![then_bb.0, else_bb.0],
        Terminator::Return(_) | Terminator::Unreachable => Vec::new(),
    }
}

/// Returns parameter locals that `func` never mutates, reassigns, or takes `&` of.
pub(crate) fn find_unchanged_params(func: &MirFn) -> HashSet<MirLocalId> {
    let mut mutated = HashSet::new();
    for (&pid, &mode) in func.params.iter().zip(func.param_modes.iter()) {
        if mode == ParamMode::Mut {
            mutated.insert(pid);
        }
    }
    for bb in &func.blocks {
        for stmt in &bb.stmts {
            record_stmt_mutations(stmt, &mut mutated);
        }
    }
    let mut unchanged = HashSet::new();
    for &pid in &func.params {
        if !mutated.contains(&pid) {
            unchanged.insert(pid);
        }
    }
    unchanged
}

fn record_stmt_mutations(stmt: &MirStmt, mutated: &mut HashSet<MirLocalId>) {
    match stmt {
        MirStmt::Assign { place, rvalue, .. } => {
            record_place_base(place, mutated);
            rvalue.visit_operands(|op| {
                if let Operand::AddrOf(p) = op {
                    record_place_base(p, mutated);
                }
            });
            match rvalue.as_ref() {
                Rvalue::ListPop { place: lp, .. }
                | Rvalue::Replace { place: lp, .. }
                | Rvalue::ListTryPush { place: lp, .. }
                | Rvalue::ListTryInsert { place: lp, .. }
                | Rvalue::ListTryReserve { place: lp, .. }
                | Rvalue::RefMakeMut { place: lp, .. }
                | Rvalue::RefTryMakeMut { place: lp, .. } => record_place_base(lp, mutated),
                _ => {}
            }
        }
        MirStmt::Call { dest, args, .. }
        | MirStmt::CallIndirect { dest, args, .. }
        | MirStmt::ConceptCall { dest, args, .. } => {
            if let Some(d) = dest {
                record_place_base(d, mutated);
            }
            for a in args {
                if let Operand::AddrOf(p) = a {
                    record_place_base(p, mutated);
                }
            }
        }
        MirStmt::ListPush { place, .. }
        | MirStmt::ListInsert { place, .. }
        | MirStmt::ListClear { place, .. }
        | MirStmt::ListTruncate { place, .. }
        | MirStmt::ListReserve { place, .. } => record_place_base(place, mutated),
        _ => {}
    }
}

fn record_place_base(place: &Place, out: &mut HashSet<MirLocalId>) {
    if let PlaceBase::Local(id) | PlaceBase::Deref(id) = place.base {
        out.insert(id);
    }
}
