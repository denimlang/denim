//! Why an unproved check is not known to hold: "true until line 11", or "a raw pointer may
//! reach `a`".

use std::collections::{BTreeMap, HashSet};

use denim_mir::{
    CheckFact, MirFn, MirLocalId, MirModule, MirStmt, Operand, Place, PlaceBase, Span,
};

use super::analyze_fn;
use super::env::build_fn_env;
use super::transfer::transfer_stmt;
use crate::check::check_fact;
use crate::domain::{AbsState, FnEnv};
use crate::summary::FnSummary;

/// How many statements before a check are tried, so a very long block stays fast.
const MAX_STMTS_BACK: usize = 200;

/// What the straight-line code before an unproved check says about it.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct CheckHistory {
    /// Just before this statement the same check would have been proved.
    pub ended_by: Option<Span>,
    /// A local the check reads that a raw pointer may reach, so what is known about it does
    /// not last.
    pub raw_reachable: Option<String>,
}

/// One unproved check of a function, as its report entry names it.
#[derive(Debug, Clone, Copy)]
pub struct HeldQuery<'a> {
    pub span: Span,
    pub fact: &'a CheckFact,
}

/// The history of each queried check. Used only for messages; no proof depends on it.
pub fn check_histories(
    module: &MirModule,
    func: &MirFn,
    queries: &[HeldQuery<'_>],
) -> Vec<CheckHistory> {
    let mut histories = vec![CheckHistory::default(); queries.len()];
    if func.blocks.is_empty() || queries.is_empty() {
        return histories;
    }
    let summaries = BTreeMap::new();
    let (in_states, _) = analyze_fn(module, func, &summaries);
    let env = build_fn_env(module, func);
    for (block, in_state) in func.blocks.iter().zip(&in_states) {
        for (at, stmt) in block.stmts.iter().enumerate() {
            let MirStmt::Check { span, fact, .. } = stmt else {
                continue;
            };
            let Some(q) = queries
                .iter()
                .position(|q| q.span == *span && q.fact == fact.as_ref())
            else {
                continue;
            };
            let history = &mut histories[q];
            let reads = temp_reads(func, &block.stmts[..at], fact);
            if history.raw_reachable.is_none() {
                history.raw_reachable = raw_reachable_local(module, func, fact, &reads);
            }
            if history.ended_by.is_none() {
                history.ended_by = statement_that_ended(
                    func,
                    &block.stmts[..=at],
                    fact,
                    &reads,
                    in_state,
                    &env,
                    &summaries,
                );
            }
        }
    }
    histories
}

fn raw_reachable_local(
    module: &MirModule,
    func: &MirFn,
    fact: &CheckFact,
    reads: &[&MirStmt],
) -> Option<String> {
    let mut read = Vec::new();
    for op in fact.operands() {
        op.visit_locals(&mut |id| read.push(id));
    }
    for stmt in reads {
        if let MirStmt::Assign { rvalue, .. } = stmt {
            rvalue.visit_locals(&mut |id| read.push(id));
        }
    }
    read.into_iter()
        .filter(|id| !func.locals[id.0].is_temp && module.exposure.reaches(func, id.0))
        .map(|id| func.locals[id.0].name.clone())
        .next()
}

fn statement_that_ended(
    func: &MirFn,
    stmts_and_check: &[MirStmt],
    fact: &CheckFact,
    reads: &[&MirStmt],
    in_state: &AbsState,
    env: &FnEnv<'_>,
    summaries: &BTreeMap<usize, FnSummary>,
) -> Option<Span> {
    let check_at = stmts_and_check.len() - 1;
    // `list[a.x]` checks a temporary holding `a.x`. Reading the temporaries again at an earlier
    // point asks the check's question there.
    let holds_at = |state: &AbsState| {
        let mut state = state.clone();
        for stmt in reads {
            transfer_stmt(&mut state, stmt, env, summaries);
        }
        !state.is_bottom() && check_fact(&state, fact, env)
    };

    let first = check_at.saturating_sub(MAX_STMTS_BACK);
    let mut state = in_state.clone();
    let mut last_held = None;
    for (i, stmt) in stmts_and_check.iter().enumerate() {
        if i >= first && holds_at(&state) {
            last_held = Some(i);
        }
        if i < check_at {
            transfer_stmt(&mut state, stmt, env, summaries);
        }
    }
    // Still holding at the check itself: the certifier refused it, no statement ended it.
    let last = last_held.filter(|&i| i < check_at)?;
    let ending = &stmts_and_check[last];
    if declares_local(func, ending) {
        return None;
    }
    statement_span(ending)
}

/// The assignments before a check that fill the temporaries it reads, in source order.
fn temp_reads<'a>(func: &MirFn, before: &'a [MirStmt], fact: &CheckFact) -> Vec<&'a MirStmt> {
    let mut wanted: HashSet<MirLocalId> = HashSet::new();
    for op in fact.operands() {
        add_temp(func, op, &mut wanted);
    }
    let mut reads = Vec::new();
    for stmt in before.iter().rev() {
        if let MirStmt::Assign { place, rvalue, .. } = stmt
            && let Some(id) = whole_local(place)
            && wanted.remove(&id)
        {
            rvalue.visit_operands(|op| add_temp(func, op, &mut wanted));
            reads.push(stmt);
        }
    }
    reads.reverse();
    reads
}

fn add_temp(func: &MirFn, op: &Operand, wanted: &mut HashSet<MirLocalId>) {
    if let Operand::Copy(p) | Operand::Move(p) = op
        && let PlaceBase::Local(id) = p.base
        && func.locals[id.0].is_temp
    {
        wanted.insert(id);
    }
}

fn whole_local(place: &Place) -> Option<MirLocalId> {
    match place.base {
        PlaceBase::Local(id) if place.projections.is_empty() => Some(id),
        _ => None,
    }
}

/// `mut i := 0` in a loop body starts a new `i`; it does not end what held for the last one.
fn declares_local(func: &MirFn, stmt: &MirStmt) -> bool {
    let MirStmt::Assign { place, line, .. } = stmt else {
        return false;
    };
    whole_local(place).is_some_and(|id| {
        let local = &func.locals[id.0];
        local.is_temp || local.decl_line == *line
    })
}

fn statement_span(stmt: &MirStmt) -> Option<Span> {
    match stmt {
        MirStmt::Assign { span, .. }
        | MirStmt::Call { span, .. }
        | MirStmt::CallIndirect { span, .. }
        | MirStmt::ConceptCall { span, .. }
        | MirStmt::ListPush { span, .. }
        | MirStmt::ListInsert { span, .. }
        | MirStmt::ListClear { span, .. }
        | MirStmt::ListTruncate { span, .. }
        | MirStmt::ListReserve { span, .. }
        | MirStmt::Swap { span, .. }
        | MirStmt::LockSet { span, .. } => Some(*span),
        _ => None,
    }
}
