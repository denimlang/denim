//! Deterministic MIR call-graph construction and iterative Tarjan SCC ordering
//! (reverse topological order: callees before callers).

use std::collections::BTreeSet;

use super::stmt::{MirStmt, Operand, Rvalue, Terminator};
use super::types::MirFn;

/// One strongly connected component in a module call graph.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallScc {
    /// Function indices (`FnId.0`) in this SCC, sorted deterministically.
    pub members: Vec<usize>,
    /// True iff this SCC contains a call cycle (self-recursion or mutual recursion).
    pub is_cyclic: bool,
}

/// Which function references count as call-graph edges.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CallGraphEdges {
    /// Direct `MirStmt::Call` edges only.
    DirectCalls,
    /// Direct calls plus closures (`Rvalue::MakeClosure`), function values (`Operand::FnRef`)
    /// and, for a generic instance, its template.
    CallsAndFnRefs,
}

/// Builds a deterministic sorted adjacency list of callee indices per function.
#[must_use]
pub fn build_call_graph(functions: &[MirFn], mode: CallGraphEdges) -> Vec<Vec<usize>> {
    let n = functions.len();
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (u, func) in functions.iter().enumerate() {
        let mut callees = BTreeSet::new();
        if (mode == CallGraphEdges::CallsAndFnRefs || func.rule_check_struct.is_some())
            && let Some(inst) = &func.instantiated_from
            && inst.template_fn.0 < n
        {
            callees.insert(inst.template_fn.0);
        }
        for bb in &func.blocks {
            for stmt in &bb.stmts {
                collect_stmt_edges(stmt, n, mode, &mut callees);
            }
            if mode == CallGraphEdges::CallsAndFnRefs
                && let Terminator::Return(Some(Operand::FnRef(target))) = &bb.terminator
                && target.0 < n
            {
                callees.insert(target.0);
            }
        }
        adj[u] = callees.into_iter().collect();
    }
    adj
}

fn collect_stmt_edges(
    stmt: &MirStmt,
    fn_count: usize,
    mode: CallGraphEdges,
    out: &mut BTreeSet<usize>,
) {
    let record_op = |op: &Operand, set: &mut BTreeSet<usize>| {
        if let Operand::FnRef(id) = op
            && id.0 < fn_count
        {
            set.insert(id.0);
        }
    };
    match stmt {
        MirStmt::Call { callee, args, .. } => {
            if callee.0 < fn_count {
                out.insert(callee.0);
            }
            if mode == CallGraphEdges::CallsAndFnRefs {
                for a in args {
                    record_op(a, out);
                }
            }
        }
        MirStmt::CallIndirect { callee, args, .. } if mode == CallGraphEdges::CallsAndFnRefs => {
            record_op(callee, out);
            for a in args {
                record_op(a, out);
            }
        }
        MirStmt::Assign { rvalue, .. } if mode == CallGraphEdges::CallsAndFnRefs => {
            if let Rvalue::MakeClosure { fn_id, .. } = rvalue.as_ref()
                && fn_id.0 < fn_count
            {
                out.insert(fn_id.0);
            }
            if let Rvalue::Format { parts, .. } = rvalue.as_ref() {
                for p in parts {
                    if let super::stmt::MirPrintPart::Value {
                        format_fn: Some(fid),
                        ..
                    } = p
                        && fid.0 < fn_count
                    {
                        out.insert(fid.0);
                    }
                }
            }
            rvalue.visit_operands(|op| record_op(op, out));
        }
        MirStmt::Print { parts, .. } => {
            for p in parts {
                if let super::stmt::MirPrintPart::Value {
                    format_fn: Some(fid),
                    ..
                } = p
                    && fid.0 < fn_count
                {
                    out.insert(fid.0);
                }
            }
        }
        MirStmt::Check {
            fact, certified, ..
        } if !*certified => {
            if let super::stmt::CheckFact::Panic { parts }
            | super::stmt::CheckFact::Assert { message: parts, .. } = fact.as_ref()
            {
                for p in parts {
                    if let super::stmt::MirPrintPart::Value {
                        operand, format_fn, ..
                    } = p
                    {
                        if let Some(fid) = format_fn
                            && fid.0 < fn_count
                        {
                            out.insert(fid.0);
                        }
                        if mode == CallGraphEdges::CallsAndFnRefs {
                            record_op(operand, out);
                        }
                    }
                }
            }
        }
        MirStmt::ListPush { value, .. }
        | MirStmt::ListInsert { value, .. }
        | MirStmt::Sort {
            less: Some(value), ..
        }
        | MirStmt::LockSet { value, .. }
            if mode == CallGraphEdges::CallsAndFnRefs =>
        {
            record_op(value, out);
        }
        _ => {}
    }
}

/// Computes strongly connected components in reverse topological order (callees before callers)
/// from a directed adjacency list via iterative Tarjan's algorithm.
#[must_use]
pub fn compute_sccs(adj: &[Vec<usize>]) -> Vec<CallScc> {
    let n = adj.len();
    let mut index_counter = 0usize;
    let mut indices: Vec<Option<usize>> = vec![None; n];
    let mut lowlink: Vec<usize> = vec![0; n];
    let mut on_stack: Vec<bool> = vec![false; n];
    let mut tarjan_stack: Vec<usize> = Vec::new();
    let mut sccs: Vec<CallScc> = Vec::new();
    let mut dfs_stack: Vec<(usize, usize)> = Vec::new();

    for start in 0..n {
        if indices[start].is_some() {
            continue;
        }
        indices[start] = Some(index_counter);
        lowlink[start] = index_counter;
        index_counter += 1;
        tarjan_stack.push(start);
        on_stack[start] = true;
        dfs_stack.push((start, 0));

        while let Some((v, edge_idx)) = dfs_stack.pop() {
            if edge_idx < adj[v].len() {
                let w = adj[v][edge_idx];
                dfs_stack.push((v, edge_idx + 1));
                if indices[w].is_none() {
                    indices[w] = Some(index_counter);
                    lowlink[w] = index_counter;
                    index_counter += 1;
                    tarjan_stack.push(w);
                    on_stack[w] = true;
                    dfs_stack.push((w, 0));
                } else if on_stack[w] {
                    lowlink[v] = lowlink[v].min(indices[w].expect("visited"));
                }
            } else {
                if let Some(&(parent, _)) = dfs_stack.last() {
                    lowlink[parent] = lowlink[parent].min(lowlink[v]);
                }
                if lowlink[v] == indices[v].expect("visited") {
                    let mut members = Vec::new();
                    while let Some(w) = tarjan_stack.pop() {
                        on_stack[w] = false;
                        members.push(w);
                        if w == v {
                            break;
                        }
                    }
                    members.sort_unstable();
                    let is_cyclic =
                        members.len() > 1 || adj[members[0]].binary_search(&members[0]).is_ok();
                    sccs.push(CallScc { members, is_cyclic });
                }
            }
        }
    }

    sccs
}

/// Builds the module call graph and returns its SCCs in reverse topological order
/// (callees before callers).
#[must_use]
pub fn compute_call_sccs(functions: &[MirFn], mode: CallGraphEdges) -> Vec<CallScc> {
    let adj = build_call_graph(functions, mode);
    compute_sccs(&adj)
}
