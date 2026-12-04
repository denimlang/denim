//! Deterministic call graph construction and Tarjan's SCC algorithm
//! (reverse topological order: callees before callers).

use std::collections::BTreeSet;

use proto_mir::{MirFn, MirStmt};

/// One strongly connected component in the module call graph.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallScc {
    /// Function indices (`FnId.0`) in this SCC, sorted deterministically.
    pub members: Vec<usize>,
    /// True iff this SCC contains a call cycle (self-recursion or mutual recursion).
    pub is_cyclic: bool,
}

fn build_call_graph(functions: &[MirFn]) -> Vec<Vec<usize>> {
    let n = functions.len();
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (u, func) in functions.iter().enumerate() {
        let mut callees = BTreeSet::new();
        for bb in &func.blocks {
            for stmt in &bb.stmts {
                if let MirStmt::Call { callee, .. } = stmt
                    && callee.0 < n
                {
                    callees.insert(callee.0);
                }
            }
        }
        adj[u] = callees.into_iter().collect();
    }
    adj
}

/// Builds the module call graph over `MirStmt::Call` and returns SCCs in reverse
/// topological order (callees before callers) via iterative Tarjan's algorithm.
#[must_use]
pub fn compute_call_sccs(functions: &[MirFn]) -> Vec<CallScc> {
    let n = functions.len();
    let adj = build_call_graph(functions);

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
