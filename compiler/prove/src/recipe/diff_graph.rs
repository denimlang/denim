//! Difference-graph recipe finder (queue-based Bellman-Ford over exact integer weights).
//!
//! Handles inequalities of the form `x - y <= c`, `x <= c`, `x >= c`, and `0 <= c`.
//! Every directed edge `u -> v` with weight `w` represents `v - u <= w`, where node `0`
//! is the virtual constant `Zero`. Summing the edges along any path `src -> ... -> dst`
//! telescopes to `dst - src <= sum(w)`, and any negative cycle telescopes to `0 <= sum(w) < 0`.

use std::collections::{BTreeMap, VecDeque};

use denim_certify::linear::{Ineq, Var};

use super::{AvailableFact, RawCombination};

const ZERO_NODE: usize = 0;

/// One directed edge `from -> to` representing `to - from <= weight`.
#[derive(Debug, Clone, Copy)]
struct DiffEdge {
    from: usize,
    to: usize,
    weight: i128,
    fact_id: usize,
    /// `+1` for the fact as written, `-1` for the negated direction of an equality.
    sign: i128,
}

/// Difference form of a single linear inequality.
enum DiffKind {
    /// `0 <= rhs`
    Constant(i128),
    /// `dst - src <= bound` (using `ZERO_NODE` for single-variable bounds).
    Diff { src: usize, dst: usize, bound: i128 },
}

/// Cached single-source shortest-path result from one node.
#[derive(Debug, Clone)]
enum SsspResult {
    Tree {
        dist: Vec<Option<i128>>,
        parent: Vec<Option<usize>>,
    },
    NegCycle(RawCombination),
}

/// Exact-integer difference graph built from a set of unguarded linear facts.
#[derive(Debug, Default)]
pub(super) struct DiffGraph {
    var_to_node: BTreeMap<Var, usize>,
    node_count: usize,
    edges: Vec<DiffEdge>,
    adj: Vec<Vec<usize>>,
    /// Shortest-path trees found so far, by source (cleared whenever a new edge is added). A map,
    /// so that adding edges one after another before the first search costs nothing to clear.
    sssp_cache: BTreeMap<usize, SsspResult>,
    /// Cached result of global negative-cycle search (`None` = not yet checked).
    cached_neg_cycle: Option<Option<RawCombination>>,
    /// Direct constant contradiction `0 <= c < 0`, if one was added directly.
    direct_contradiction: Option<(usize, i128)>,
}

impl DiffGraph {
    pub(super) fn new() -> Self {
        Self {
            var_to_node: BTreeMap::new(),
            node_count: 1, // node 0 is ZERO_NODE
            edges: Vec::new(),
            adj: vec![Vec::new()],
            sssp_cache: BTreeMap::new(),
            cached_neg_cycle: None,
            direct_contradiction: None,
        }
    }

    /// Adds `fact` to the difference graph if it has difference shape (`x - y <= c`, `x <= c`, `x >= c`).
    pub(super) fn add_fact(&mut self, fact: &AvailableFact<'_>) {
        let Some(kind) = self.classify_and_intern(fact.ineq) else {
            return;
        };
        match kind {
            DiffKind::Constant(rhs) => {
                if rhs < 0 {
                    self.direct_contradiction = Some((fact.id, 1));
                } else if fact.is_eq && rhs > 0 {
                    self.direct_contradiction = Some((fact.id, -1));
                }
            }
            DiffKind::Diff { src, dst, bound } => {
                self.push_edge(DiffEdge {
                    from: src,
                    to: dst,
                    weight: bound,
                    fact_id: fact.id,
                    sign: 1,
                });
                if fact.is_eq
                    && let Some(neg_bound) = bound.checked_neg()
                {
                    self.push_edge(DiffEdge {
                        from: dst,
                        to: src,
                        weight: neg_bound,
                        fact_id: fact.id,
                        sign: -1,
                    });
                }
                self.sssp_cache.clear();
                self.cached_neg_cycle = None;
            }
        }
    }

    /// Searches for an exact integer combination proving `goal` (or a negative-cycle contradiction).
    /// Returns `None` if `goal` is not a difference inequality or no difference proof exists.
    pub(super) fn prove(&mut self, goal: &Ineq) -> Option<RawCombination> {
        if let Some((fact_id, sign)) = self.direct_contradiction {
            return Some(RawCombination::from_weights(vec![(fact_id, sign)]));
        }
        let Some(kind) = self.classify_existing(goal) else {
            return self.find_negative_cycle();
        };
        match kind {
            DiffKind::Constant(rhs) => {
                if rhs >= 0 {
                    return Some(RawCombination::empty());
                }
                self.find_negative_cycle()
            }
            DiffKind::Diff { src, dst, bound } => {
                if let Some(combo) = self.shortest_path(src, dst, bound) {
                    return Some(combo);
                }
                self.find_negative_cycle()
            }
        }
    }

    /// Finds the tightest provable bound `d` for a difference inequality `dst - src <= d`,
    /// returning `(d, combo)`. Used to relax an over-tightened candidate invariant once.
    pub(super) fn tightest_bound(&mut self, goal: &Ineq) -> Option<(i128, RawCombination)> {
        let DiffKind::Diff { src, dst, .. } = self.classify_existing(goal)? else {
            return None;
        };
        self.tightest_bound_nodes(src, dst)
    }

    /// Finds the tightest provable bound `d` for `dst - src <= d` between two tracked variables.
    pub(super) fn tightest_bound_diff(
        &mut self,
        dst: &Var,
        src: &Var,
    ) -> Option<(i128, RawCombination)> {
        let s = *self.var_to_node.get(src)?;
        let d = *self.var_to_node.get(dst)?;
        self.tightest_bound_nodes(s, d)
    }

    /// Finds the tightest provable upper bound `d` for `var <= d`.
    pub(super) fn tightest_bound_upper(&mut self, var: &Var) -> Option<(i128, RawCombination)> {
        let d = *self.var_to_node.get(var)?;
        self.tightest_bound_nodes(ZERO_NODE, d)
    }

    /// Finds the tightest provable lower bound in `<=` form: `-var <= d`.
    pub(super) fn tightest_bound_lower(&mut self, var: &Var) -> Option<(i128, RawCombination)> {
        let s = *self.var_to_node.get(var)?;
        self.tightest_bound_nodes(s, ZERO_NODE)
    }

    fn tightest_bound_nodes(&mut self, src: usize, dst: usize) -> Option<(i128, RawCombination)> {
        if src == dst {
            return Some((0, RawCombination::empty()));
        }
        self.ensure_sssp(src);
        let SsspResult::Tree { dist, parent } = self.sssp_cache.get(&src)? else {
            return None;
        };
        let bound = dist[dst]?;
        let combo = self.reconstruct_path(src, dst, bound, parent)?;
        Some((bound, combo))
    }

    /// Finds any negative cycle in the graph, proving `0 <= -1`.
    pub(super) fn find_negative_cycle(&mut self) -> Option<RawCombination> {
        if let Some((fact_id, sign)) = self.direct_contradiction {
            return Some(RawCombination::from_weights(vec![(fact_id, sign)]));
        }
        if let Some(cached) = &self.cached_neg_cycle {
            return cached.clone();
        }
        let result = self.bellman_ford_negative_cycle();
        self.cached_neg_cycle = Some(result.clone());
        result
    }

    fn push_edge(&mut self, edge: DiffEdge) {
        let ei = self.edges.len();
        self.edges.push(edge);
        self.adj[edge.from].push(ei);
    }

    fn intern_var(&mut self, var: &Var) -> usize {
        if let Some(&id) = self.var_to_node.get(var) {
            return id;
        }
        let id = self.node_count;
        self.node_count += 1;
        self.adj.push(Vec::new());
        self.var_to_node.insert(var.clone(), id);
        id
    }

    fn classify_and_intern(&mut self, ineq: &Ineq) -> Option<DiffKind> {
        let mut iter = ineq.lhs.terms.iter();
        let Some((v1, &c1)) = iter.next() else {
            return Some(DiffKind::Constant(ineq.rhs));
        };
        let Some((v2, &c2)) = iter.next() else {
            return match c1 {
                1 => Some(DiffKind::Diff {
                    src: ZERO_NODE,
                    dst: self.intern_var(v1),
                    bound: ineq.rhs,
                }),
                -1 => Some(DiffKind::Diff {
                    src: self.intern_var(v1),
                    dst: ZERO_NODE,
                    bound: ineq.rhs,
                }),
                _ => None,
            };
        };
        if iter.next().is_some() {
            return None;
        }
        match (c1, c2) {
            (1, -1) => Some(DiffKind::Diff {
                src: self.intern_var(v2),
                dst: self.intern_var(v1),
                bound: ineq.rhs,
            }),
            (-1, 1) => Some(DiffKind::Diff {
                src: self.intern_var(v1),
                dst: self.intern_var(v2),
                bound: ineq.rhs,
            }),
            _ => None,
        }
    }

    fn classify_existing(&self, ineq: &Ineq) -> Option<DiffKind> {
        let mut iter = ineq.lhs.terms.iter();
        let Some((v1, &c1)) = iter.next() else {
            return Some(DiffKind::Constant(ineq.rhs));
        };
        let Some((v2, &c2)) = iter.next() else {
            let n1 = *self.var_to_node.get(v1)?;
            return match c1 {
                1 => Some(DiffKind::Diff {
                    src: ZERO_NODE,
                    dst: n1,
                    bound: ineq.rhs,
                }),
                -1 => Some(DiffKind::Diff {
                    src: n1,
                    dst: ZERO_NODE,
                    bound: ineq.rhs,
                }),
                _ => None,
            };
        };
        if iter.next().is_some() {
            return None;
        }
        let n1 = *self.var_to_node.get(v1)?;
        let n2 = *self.var_to_node.get(v2)?;
        match (c1, c2) {
            (1, -1) => Some(DiffKind::Diff {
                src: n2,
                dst: n1,
                bound: ineq.rhs,
            }),
            (-1, 1) => Some(DiffKind::Diff {
                src: n1,
                dst: n2,
                bound: ineq.rhs,
            }),
            _ => None,
        }
    }

    /// Looks up a path from `src` to `dst` of weight `<= bound` (or a reachable negative cycle)
    /// using the cached single-source Bellman-Ford tree for `src`.
    fn shortest_path(&mut self, src: usize, dst: usize, bound: i128) -> Option<RawCombination> {
        if src == dst && bound >= 0 {
            return Some(RawCombination::empty());
        }
        self.ensure_sssp(src);
        match self.sssp_cache.get(&src)? {
            SsspResult::NegCycle(combo) => Some(combo.clone()),
            SsspResult::Tree { dist, parent } => {
                if dist[dst].is_some_and(|d| d <= bound) {
                    self.reconstruct_path(src, dst, bound, parent)
                } else {
                    None
                }
            }
        }
    }

    /// Computes and caches the single-source Bellman-Ford (SPFA) tree from `src` once.
    fn ensure_sssp(&mut self, src: usize) {
        if self.sssp_cache.contains_key(&src) {
            return;
        }
        let n = self.node_count;
        let mut dist: Vec<Option<i128>> = vec![None; n];
        let mut parent: Vec<Option<usize>> = vec![None; n];
        let mut in_queue = vec![false; n];
        let mut relax_count = vec![0usize; n];
        let mut queue = VecDeque::new();

        dist[src] = Some(0);
        in_queue[src] = true;
        queue.push_back(src);

        while let Some(u) = queue.pop_front() {
            in_queue[u] = false;
            let Some(du) = dist[u] else {
                continue;
            };
            for &ei in &self.adj[u] {
                let edge = self.edges[ei];
                let Some(cand) = du.checked_add(edge.weight) else {
                    continue;
                };
                if dist[edge.to].is_none_or(|dv| cand < dv) {
                    dist[edge.to] = Some(cand);
                    parent[edge.to] = Some(ei);
                    if edge.to == src
                        && cand < 0
                        && let Some(combo) = self.extract_cycle(src, &parent)
                    {
                        self.sssp_cache.insert(src, SsspResult::NegCycle(combo));
                        return;
                    }
                    if !in_queue[edge.to] {
                        relax_count[edge.to] += 1;
                        if relax_count[edge.to] >= n {
                            if let Some(combo) = self.extract_cycle(edge.to, &parent) {
                                self.sssp_cache.insert(src, SsspResult::NegCycle(combo));
                            }
                            return;
                        }
                        in_queue[edge.to] = true;
                        queue.push_back(edge.to);
                    }
                }
            }
        }

        self.sssp_cache
            .insert(src, SsspResult::Tree { dist, parent });
    }

    /// Queue-based Bellman-Ford seeded from endpoints of negative edges to detect any negative cycle.
    /// Every negative cycle has a vertex whose cyclic prefix sums are all strictly negative,
    /// starting with a negative edge, so seeding from negative-edge sources is complete.
    fn bellman_ford_negative_cycle(&self) -> Option<RawCombination> {
        let n = self.node_count;
        let mut dist: Vec<i128> = vec![0; n];
        let mut parent: Vec<Option<usize>> = vec![None; n];
        let mut in_queue = vec![false; n];
        let mut relax_count = vec![0usize; n];
        let mut queue = VecDeque::new();

        for edge in &self.edges {
            if edge.weight < 0 && !in_queue[edge.from] {
                in_queue[edge.from] = true;
                queue.push_back(edge.from);
            }
        }

        while let Some(u) = queue.pop_front() {
            in_queue[u] = false;
            for &ei in &self.adj[u] {
                let edge = self.edges[ei];
                let Some(cand) = dist[u].checked_add(edge.weight) else {
                    continue;
                };
                if cand < dist[edge.to] {
                    dist[edge.to] = cand;
                    parent[edge.to] = Some(ei);
                    if !in_queue[edge.to] {
                        relax_count[edge.to] += 1;
                        if relax_count[edge.to] >= n {
                            return self.extract_cycle(edge.to, &parent);
                        }
                        in_queue[edge.to] = true;
                        queue.push_back(edge.to);
                    }
                }
            }
        }
        None
    }

    fn reconstruct_path(
        &self,
        src: usize,
        dst: usize,
        bound: i128,
        parent: &[Option<usize>],
    ) -> Option<RawCombination> {
        let mut weights: BTreeMap<usize, i128> = BTreeMap::new();
        let mut visited = vec![false; self.node_count];
        let mut total_weight: i128 = 0;
        let mut cur = dst;
        while cur != src {
            if visited[cur] {
                return self.extract_cycle(cur, parent);
            }
            visited[cur] = true;
            let ei = parent[cur]?;
            let edge = self.edges[ei];
            total_weight = total_weight.checked_add(edge.weight)?;
            add_weight(&mut weights, edge.fact_id, edge.sign)?;
            cur = edge.from;
        }
        (total_weight <= bound).then(|| RawCombination::from_map(weights))
    }

    fn extract_cycle(&self, seed: usize, parent: &[Option<usize>]) -> Option<RawCombination> {
        let mut cur = seed;
        for _ in 0..self.node_count {
            let ei = parent[cur]?;
            cur = self.edges[ei].from;
        }
        let cycle_start = cur;
        let mut weights: BTreeMap<usize, i128> = BTreeMap::new();
        let mut total_weight: i128 = 0;
        loop {
            let ei = parent[cur]?;
            let edge = self.edges[ei];
            total_weight = total_weight.checked_add(edge.weight)?;
            add_weight(&mut weights, edge.fact_id, edge.sign)?;
            cur = edge.from;
            if cur == cycle_start {
                break;
            }
        }
        if total_weight < 0 {
            Some(RawCombination::from_map(weights))
        } else {
            None
        }
    }
}

fn add_weight(map: &mut BTreeMap<usize, i128>, fact_id: usize, delta: i128) -> Option<()> {
    let next = map.get(&fact_id).copied().unwrap_or(0).checked_add(delta)?;
    if next == 0 {
        map.remove(&fact_id);
    } else {
        map.insert(fact_id, next);
    }
    Some(())
}
