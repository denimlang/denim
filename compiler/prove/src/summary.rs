//! CHK-13: Bottom-up Layer 1 summaries for private functions.
//!
//! Computes a deterministic call graph and strongly connected components (SCCs)
//! over MIR functions so callees are analyzed before callers:
//! - Acyclic private functions are analyzed once.
//! - Cyclic SCCs (self-recursion & mutual recursion) run one widening round
//!   followed by a sound inductive post-fixpoint verification pass; if
//!   verification fails, the SCC falls back to `FnSummary::top`.
//!
//! Each summary captures:
//! - Return value intervals, constant disequalities, and relations to entry
//!   parameters / parameter `.len` / parameter struct fields (plus struct field
//!   returns and `.len` returns).
//! - Per-variant payload facts for `Option`, `Result`, and `Enum` returns
//!   (`Some(v)`, `Ok(v)`, `Err(e)`, enum variants).
//! - Truth-conditioned `BoolSummary` facts for `bool`-returning predicates.
//! - Sound `mut` parameter write effects (unchanged, partial struct fields,
//!   element writes, or full havoc) and relational postconditions (`new >= old`,
//!   `new == old + c`, `new.len == other.len`, etc.).
//! - Inferred parameter-only `ParamNeed`s from unproved checks.

use std::collections::{BTreeMap, BTreeSet};

use proto_mir::{
    CheckFact, MirConstInit, MirFn, MirLocalId, MirModule, MirStmt, MirType, Operand, Place,
    PlaceBase, Projection, Terminator,
};
use proto_sema::{FnId, IntKind};

use crate::analyze::{invalidate_all_derefs_and_addr_taken, invalidate_write, transfer_stmt};
use crate::check::eval_operand;
use crate::domain::{
    AbsState, BoolFacts, CoreState, FnEnv, Interval, PayloadVariant, PlaceBaseKey, PlaceKey, Sym,
    SymLeaf, VariantFacts, VariantState, type_may_contain_len, type_may_contain_tag,
    types_may_overlap, variants_of_type,
};

/// Maximum number of relational difference edges kept in a single `SummaryFacts`.
const MAX_SUMMARY_DIFFS: usize = 512;

/// Maximum number of entry parameter leaf snapshots created per function.
const MAX_ENTRY_SNAPSHOTS: usize = 32;

/// Maximum struct field nesting depth tracked in summaries.
const MAX_SUMMARY_FIELD_DEPTH: usize = 2;

/// One strongly connected component in the module call graph.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallScc {
    /// Function indices (`FnId.0`) in this SCC, sorted deterministically.
    pub members: Vec<usize>,
    /// True iff this SCC contains a call cycle (self-recursion or mutual recursion).
    pub is_cyclic: bool,
}

/// Builds the module call graph over `MirStmt::Call` and returns SCCs in reverse
/// topological order (callees before callers) via iterative Tarjan's algorithm.
#[must_use]
pub fn compute_call_sccs(functions: &[MirFn]) -> Vec<CallScc> {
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

    let mut index_counter = 0usize;
    let mut indices: Vec<Option<usize>> = vec![None; n];
    let mut lowlink: Vec<usize> = vec![0; n];
    let mut on_stack: Vec<bool> = vec![false; n];
    let mut tarjan_stack: Vec<usize> = Vec::new();
    let mut sccs: Vec<CallScc> = Vec::new();

    // Iterative Tarjan frame: `(node, next_edge_idx)`.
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

/// Canonical boundary symbol in a function summary, independent of `MirLocalId`s.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SumSym {
    /// Entry (pre-call) value/field/len/tag of parameter `param_idx`.
    /// For `mut` parameters (`Ptr(T)`), refers to `*param` at function entry.
    ParamPre {
        param_idx: usize,
        fields: Vec<usize>,
        leaf: SymLeaf,
    },
    /// Exit (post-call) value/field/len/tag of a `mut` parameter `param_idx`.
    ParamPost {
        param_idx: usize,
        fields: Vec<usize>,
        leaf: SymLeaf,
    },
    /// Return value (or returned struct field / `.len` / `.tag`).
    Ret { fields: Vec<usize>, leaf: SymLeaf },
    /// Payload field (or subfield / `.len` / `.tag`) of a returned `Option`/`Result`/`Enum`.
    RetPayload {
        variant: PayloadVariant,
        field_idx: usize,
        subfields: Vec<usize>,
        leaf: SymLeaf,
    },
}

/// Sound over-approximation of which parts of a `mut` parameter a function may write.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ParamWriteEffect {
    /// Pointee is never written on any path (direct or transitive).
    Unchanged,
    /// Only specific struct fields, `.len`/`.tag`, and/or indexed elements may be written.
    Partial {
        written_fields: BTreeSet<Vec<usize>>,
        len_or_tag_written: bool,
        elem_written_types: Vec<MirType>,
    },
    /// Whole pointee may be arbitrarily overwritten.
    Full,
}

impl ParamWriteEffect {
    #[must_use]
    pub fn join(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Full, _) | (_, Self::Full) => Self::Full,
            (Self::Unchanged, x) | (x, Self::Unchanged) => x.clone(),
            (
                Self::Partial {
                    written_fields: fa,
                    len_or_tag_written: la,
                    elem_written_types: ea,
                },
                Self::Partial {
                    written_fields: fb,
                    len_or_tag_written: lb,
                    elem_written_types: eb,
                },
            ) => {
                let mut written_fields = fa.clone();
                written_fields.extend(fb.iter().cloned());
                let mut elem_written_types = ea.clone();
                for ty in eb {
                    if !elem_written_types.contains(ty) {
                        elem_written_types.push(ty.clone());
                    }
                }
                Self::Partial {
                    written_fields,
                    len_or_tag_written: *la || *lb,
                    elem_written_types,
                }
            }
        }
    }

    #[must_use]
    pub fn is_subset_of(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Unchanged, _) | (_, Self::Full) => true,
            (Self::Full, _) | (_, Self::Unchanged) => false,
            (
                Self::Partial {
                    written_fields: fa,
                    len_or_tag_written: la,
                    elem_written_types: ea,
                },
                Self::Partial {
                    written_fields: fb,
                    len_or_tag_written: lb,
                    elem_written_types: eb,
                },
            ) => {
                if *la && !*lb {
                    return false;
                }
                if !fa
                    .iter()
                    .all(|f| fb.iter().any(|g| f.starts_with(g.as_slice())))
                {
                    return false;
                }
                ea.iter().all(|t| eb.contains(t))
            }
        }
    }

    fn record_field(&mut self, path: Vec<usize>) {
        if path.is_empty() {
            *self = Self::Full;
            return;
        }
        match self {
            Self::Full => {}
            Self::Unchanged => {
                let mut written_fields = BTreeSet::new();
                written_fields.insert(path);
                *self = Self::Partial {
                    written_fields,
                    len_or_tag_written: false,
                    elem_written_types: Vec::new(),
                };
            }
            Self::Partial { written_fields, .. } => {
                written_fields.insert(path);
            }
        }
    }

    fn record_elem_write(&mut self, elem_ty: MirType, prefix_fields: &[usize], module: &MirModule) {
        let affects_meta =
            type_may_contain_len(&elem_ty, module) || type_may_contain_tag(&elem_ty, module);
        match self {
            Self::Full => {}
            Self::Unchanged => {
                let mut written_fields = BTreeSet::new();
                let mut len_or_tag_written = false;
                if affects_meta {
                    if prefix_fields.is_empty() {
                        len_or_tag_written = true;
                    } else {
                        written_fields.insert(prefix_fields.to_vec());
                    }
                }
                *self = Self::Partial {
                    written_fields,
                    len_or_tag_written,
                    elem_written_types: vec![elem_ty],
                };
            }
            Self::Partial {
                written_fields,
                len_or_tag_written,
                elem_written_types,
            } => {
                if affects_meta {
                    if prefix_fields.is_empty() {
                        *len_or_tag_written = true;
                    } else {
                        written_fields.insert(prefix_fields.to_vec());
                    }
                }
                if !elem_written_types.contains(&elem_ty) {
                    elem_written_types.push(elem_ty);
                }
            }
        }
    }

    fn compose_with_prefix(&self, prefix: &[usize]) -> Self {
        if prefix.is_empty() {
            return self.clone();
        }
        match self {
            Self::Unchanged => Self::Unchanged,
            Self::Full => {
                let mut written_fields = BTreeSet::new();
                written_fields.insert(prefix.to_vec());
                Self::Partial {
                    written_fields,
                    len_or_tag_written: false,
                    elem_written_types: Vec::new(),
                }
            }
            Self::Partial {
                written_fields,
                len_or_tag_written,
                elem_written_types,
            } => {
                let mut out_fields = BTreeSet::new();
                if *len_or_tag_written {
                    out_fields.insert(prefix.to_vec());
                } else {
                    for f in written_fields {
                        let mut full = prefix.to_vec();
                        full.extend_from_slice(f);
                        out_fields.insert(full);
                    }
                }
                Self::Partial {
                    written_fields: out_fields,
                    len_or_tag_written: false,
                    elem_written_types: elem_written_types.clone(),
                }
            }
        }
    }
}

/// Relational numeric facts expressed over canonical `SumSym` symbols.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SummaryFacts {
    pub intervals: BTreeMap<SumSym, Interval>,
    /// Upper difference bounds `u - v <= c`.
    pub diffs: BTreeMap<(SumSym, SumSym), i128>,
    /// Constant disequalities `u != c`.
    pub diseqs_const: BTreeSet<(SumSym, i128)>,
}

impl SummaryFacts {
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.intervals.is_empty() && self.diffs.is_empty() && self.diseqs_const.is_empty()
    }

    #[must_use]
    pub fn interval_of(&self, sym: &SumSym, func: &MirFn, module: &MirModule) -> Interval {
        self.intervals
            .get(sym)
            .copied()
            .unwrap_or_else(|| sum_sym_type_bounds(sym, func, module))
    }

    #[must_use]
    pub fn diff_bound(&self, x: &SumSym, y: &SumSym, func: &MirFn, module: &MirModule) -> Option<i128> {
        if x == y {
            return Some(0);
        }
        let explicit = self.diffs.get(&(x.clone(), y.clone())).copied();
        let ix = self.interval_of(x, func, module);
        let iy = self.interval_of(y, func, module);
        let from_iv = ix
            .hi
            .zip(iy.lo)
            .and_then(|(xh, yl)| xh.checked_sub(yl));
        match (explicit, from_iv) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (Some(a), None) | (None, Some(a)) => Some(a),
            (None, None) => None,
        }
    }

    #[must_use]
    pub fn knows_neq_const(&self, x: &SumSym, c: i128, func: &MirFn, module: &MirModule) -> bool {
        if !self.interval_of(x, func, module).contains(c) {
            return true;
        }
        self.diseqs_const.contains(&(x.clone(), c))
    }

    #[must_use]
    pub fn join(&self, other: &Self, func: &MirFn, module: &MirModule) -> Self {
        let mut out = Self::default();
        for (s, &ia) in &self.intervals {
            if let Some(&ib) = other.intervals.get(s) {
                let joined = ia.join(ib);
                if joined != sum_sym_type_bounds(s, func, module) {
                    out.intervals.insert(s.clone(), joined);
                }
            }
        }
        let mut diff_keys: BTreeSet<(SumSym, SumSym)> = self.diffs.keys().cloned().collect();
        diff_keys.extend(other.diffs.keys().cloned());
        for (x, y) in diff_keys {
            if out.diffs.len() >= MAX_SUMMARY_DIFFS {
                break;
            }
            if let (Some(ca), Some(cb)) = (
                self.diff_bound(&x, &y, func, module),
                other.diff_bound(&x, &y, func, module),
            ) {
                out.diffs.insert((x, y), ca.max(cb));
            }
        }
        let mut dc: BTreeSet<(SumSym, i128)> = self.diseqs_const.clone();
        dc.extend(other.diseqs_const.iter().cloned());
        for s in self.intervals.keys() {
            if other.intervals.contains_key(s) {
                dc.insert((s.clone(), 0));
                dc.insert((s.clone(), -1));
            }
        }
        for (s, c) in dc {
            if self.knows_neq_const(&s, c, func, module)
                && other.knows_neq_const(&s, c, func, module)
                && out.interval_of(&s, func, module).contains(c)
            {
                out.diseqs_const.insert((s, c));
            }
        }
        out
    }

    #[must_use]
    pub fn widen(&self, next: &Self, func: &MirFn, module: &MirModule) -> Self {
        let mut out = Self::default();
        for (s, &ia) in &self.intervals {
            if let Some(&ib) = next.intervals.get(s) {
                let bounds = sum_sym_type_bounds(s, func, module);
                let widened = ia.widen(ib, bounds);
                if widened != bounds {
                    out.intervals.insert(s.clone(), widened);
                }
            }
        }
        for ((x, y), &ca) in &self.diffs {
            if next
                .diff_bound(x, y, func, module)
                .is_some_and(|cb| cb <= ca)
            {
                out.diffs.insert((x.clone(), y.clone()), ca);
            }
        }
        for (s, c) in &self.diseqs_const {
            if next.knows_neq_const(s, *c, func, module)
                && out.interval_of(s, func, module).contains(*c)
            {
                out.diseqs_const.insert((s.clone(), *c));
            }
        }
        out
    }

    #[must_use]
    pub fn is_subset_of(&self, other: &Self, func: &MirFn, module: &MirModule) -> bool {
        for (s, &other_iv) in &other.intervals {
            if !self.interval_of(s, func, module).is_subset_of(other_iv) {
                return false;
            }
        }
        for ((x, y), &c_other) in &other.diffs {
            if !self
                .diff_bound(x, y, func, module)
                .is_some_and(|c| c <= c_other)
            {
                return false;
            }
        }
        for (s, c) in &other.diseqs_const {
            if !self.knows_neq_const(s, *c, func, module) {
                return false;
            }
        }
        true
    }
}

/// Summary of one variant of a returned `Option`, `Result`, or `Enum`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VariantSummary {
    /// This variant is never returned on any reachable path.
    Unreachable,
    /// When this variant is returned, these payload/param facts hold.
    Reachable(SummaryFacts),
}

/// Truth-conditioned summary for a `bool`-returning function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoolSummary {
    pub if_true: Option<SummaryFacts>,
    pub if_false: Option<SummaryFacts>,
}

impl BoolSummary {
    #[must_use]
    pub fn join(&self, other: &Self, func: &MirFn, module: &MirModule) -> Self {
        Self {
            if_true: join_opt_facts(&self.if_true, &other.if_true, func, module),
            if_false: join_opt_facts(&self.if_false, &other.if_false, func, module),
        }
    }

    #[must_use]
    pub fn widen(&self, next: &Self, func: &MirFn, module: &MirModule) -> Self {
        Self {
            if_true: widen_opt_facts(&self.if_true, &next.if_true, func, module),
            if_false: widen_opt_facts(&self.if_false, &next.if_false, func, module),
        }
    }

    #[must_use]
    pub fn is_subset_of(&self, other: &Self, func: &MirFn, module: &MirModule) -> bool {
        opt_facts_subset(&self.if_true, &other.if_true, func, module)
            && opt_facts_subset(&self.if_false, &other.if_false, func, module)
    }
}

fn join_opt_facts(
    a: &Option<SummaryFacts>,
    b: &Option<SummaryFacts>,
    func: &MirFn,
    module: &MirModule,
) -> Option<SummaryFacts> {
    match (a, b) {
        (None, x) | (x, None) => x.clone(),
        (Some(fa), Some(fb)) => Some(fa.join(fb, func, module)),
    }
}

fn widen_opt_facts(
    a: &Option<SummaryFacts>,
    b: &Option<SummaryFacts>,
    func: &MirFn,
    module: &MirModule,
) -> Option<SummaryFacts> {
    match (a, b) {
        (None, x) | (x, None) => x.clone(),
        (Some(fa), Some(fb)) => Some(fa.widen(fb, func, module)),
    }
}

fn opt_facts_subset(
    a: &Option<SummaryFacts>,
    b: &Option<SummaryFacts>,
    func: &MirFn,
    module: &MirModule,
) -> bool {
    match (a, b) {
        (None, _) => true,
        (Some(_), None) => false,
        (Some(fa), Some(fb)) => fa.is_subset_of(fb, func, module),
    }
}

/// Parameter-only precondition inferred from an unproved safety check inside a function.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum ParamNeed {
    LowerBound { sym: SumSym, min: i128 },
    UpperBound { sym: SumSym, max: i128 },
    Diff { lhs: SumSym, rhs: SumSym, bound: i128 },
    NonZero { sym: SumSym },
}

/// Layer 1 summary of a reachable returning function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReachableSummary {
    pub param_is_mut: Vec<bool>,
    pub mut_writes: Vec<ParamWriteEffect>,
    pub post_facts: SummaryFacts,
    pub ret_variants: BTreeMap<PayloadVariant, VariantSummary>,
    pub ret_bool: Option<BoolSummary>,
    pub needs: BTreeSet<ParamNeed>,
}

/// Layer 1 summary of a private function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FnSummary {
    /// Function has no reachable returning path (always diverges or traps).
    Bottom,
    /// Function may return with these sound postconditions and side effects.
    Reachable(Box<ReachableSummary>),
}

impl FnSummary {
    /// Completely unconstrained sound fallback summary for `func`.
    #[must_use]
    pub fn top(func: &MirFn) -> Self {
        let param_is_mut: Vec<bool> = func
            .params
            .iter()
            .map(|pid| matches!(func.locals[pid.0].ty, MirType::Ptr(_)))
            .collect();
        let mut_writes = param_is_mut
            .iter()
            .map(|&is_mut| {
                if is_mut {
                    ParamWriteEffect::Full
                } else {
                    ParamWriteEffect::Unchanged
                }
            })
            .collect();
        Self::Reachable(Box::new(ReachableSummary {
            param_is_mut,
            mut_writes,
            post_facts: SummaryFacts::default(),
            ret_variants: BTreeMap::new(),
            ret_bool: None,
            needs: BTreeSet::new(),
        }))
    }

    #[must_use]
    pub fn join(&self, other: &Self, func: &MirFn, module: &MirModule) -> Self {
        match (self, other) {
            (Self::Bottom, x) | (x, Self::Bottom) => x.clone(),
            (Self::Reachable(a), Self::Reachable(b)) => {
                let mut_writes = a
                    .mut_writes
                    .iter()
                    .zip(&b.mut_writes)
                    .map(|(ea, eb)| ea.join(eb))
                    .collect();
                let post_facts = a.post_facts.join(&b.post_facts, func, module);
                let ret_variants =
                    join_ret_variants(&a.ret_variants, &b.ret_variants, func, module);
                let ret_bool = match (&a.ret_bool, &b.ret_bool) {
                    (Some(ba), Some(bb)) => Some(ba.join(bb, func, module)),
                    _ => None,
                };
                let mut needs = a.needs.clone();
                needs.extend(b.needs.iter().cloned());
                Self::Reachable(Box::new(ReachableSummary {
                    param_is_mut: a.param_is_mut.clone(),
                    mut_writes,
                    post_facts,
                    ret_variants,
                    ret_bool,
                    needs,
                }))
            }
        }
    }

    #[must_use]
    pub fn widen(&self, next: &Self, func: &MirFn, module: &MirModule) -> Self {
        match (self, next) {
            (Self::Bottom, x) | (x, Self::Bottom) => x.clone(),
            (Self::Reachable(a), Self::Reachable(b)) => {
                let mut_writes = a
                    .mut_writes
                    .iter()
                    .zip(&b.mut_writes)
                    .map(|(ea, eb)| ea.join(eb))
                    .collect();
                let post_facts = a.post_facts.widen(&b.post_facts, func, module);
                let ret_variants =
                    widen_ret_variants(&a.ret_variants, &b.ret_variants, func, module);
                let ret_bool = match (&a.ret_bool, &b.ret_bool) {
                    (Some(ba), Some(bb)) => Some(ba.widen(bb, func, module)),
                    _ => None,
                };
                let mut needs = a.needs.clone();
                needs.extend(b.needs.iter().cloned());
                Self::Reachable(Box::new(ReachableSummary {
                    param_is_mut: a.param_is_mut.clone(),
                    mut_writes,
                    post_facts,
                    ret_variants,
                    ret_bool,
                    needs,
                }))
            }
        }
    }

    #[must_use]
    pub fn is_subset_of(&self, other: &Self, func: &MirFn, module: &MirModule) -> bool {
        match (self, other) {
            (Self::Bottom, _) => true,
            (Self::Reachable(_), Self::Bottom) => false,
            (Self::Reachable(a), Self::Reachable(b)) => {
                if a.mut_writes.len() != b.mut_writes.len() {
                    return false;
                }
                for (ea, eb) in a.mut_writes.iter().zip(&b.mut_writes) {
                    if !ea.is_subset_of(eb) {
                        return false;
                    }
                }
                if !a.post_facts.is_subset_of(&b.post_facts, func, module) {
                    return false;
                }
                for (&v, eb) in &b.ret_variants {
                    let ok = match (a.ret_variants.get(&v), eb) {
                        (Some(VariantSummary::Unreachable), _) => true,
                        (_, VariantSummary::Unreachable) => false,
                        (Some(VariantSummary::Reachable(fa)), VariantSummary::Reachable(fb)) => {
                            fa.is_subset_of(fb, func, module)
                        }
                        (None, VariantSummary::Reachable(fb)) => {
                            SummaryFacts::default().is_subset_of(fb, func, module)
                        }
                    };
                    if !ok {
                        return false;
                    }
                }
                if let Some(bb) = &b.ret_bool {
                    let Some(ba) = &a.ret_bool else {
                        return false;
                    };
                    if !ba.is_subset_of(bb, func, module) {
                        return false;
                    }
                }
                true
            }
        }
    }
}

fn join_ret_variants(
    a: &BTreeMap<PayloadVariant, VariantSummary>,
    b: &BTreeMap<PayloadVariant, VariantSummary>,
    func: &MirFn,
    module: &MirModule,
) -> BTreeMap<PayloadVariant, VariantSummary> {
    let mut keys: BTreeSet<PayloadVariant> = a.keys().copied().collect();
    keys.extend(b.keys().copied());
    let mut out = BTreeMap::new();
    for v in keys {
        match (a.get(&v), b.get(&v)) {
            (Some(VariantSummary::Unreachable), Some(x))
            | (Some(x), Some(VariantSummary::Unreachable)) => {
                out.insert(v, x.clone());
            }
            (Some(VariantSummary::Reachable(fa)), Some(VariantSummary::Reachable(fb))) => {
                let joined = fa.join(fb, func, module);
                if !joined.is_empty() {
                    out.insert(v, VariantSummary::Reachable(joined));
                }
            }
            // Either side missing => Top (omitted).
            _ => {}
        }
    }
    out
}

fn widen_ret_variants(
    a: &BTreeMap<PayloadVariant, VariantSummary>,
    b: &BTreeMap<PayloadVariant, VariantSummary>,
    func: &MirFn,
    module: &MirModule,
) -> BTreeMap<PayloadVariant, VariantSummary> {
    let mut keys: BTreeSet<PayloadVariant> = a.keys().copied().collect();
    keys.extend(b.keys().copied());
    let mut out = BTreeMap::new();
    for v in keys {
        match (a.get(&v), b.get(&v)) {
            (Some(VariantSummary::Unreachable), Some(x))
            | (Some(x), Some(VariantSummary::Unreachable)) => {
                out.insert(v, x.clone());
            }
            (Some(VariantSummary::Reachable(fa)), Some(VariantSummary::Reachable(fb))) => {
                let widened = fa.widen(fb, func, module);
                if !widened.is_empty() {
                    out.insert(v, VariantSummary::Reachable(widened));
                }
            }
            _ => {}
        }
    }
    out
}

fn resolve_field_chain<'a>(
    mut cur: &'a MirType,
    fields: &[usize],
    module: &'a MirModule,
) -> Option<&'a MirType> {
    for &fidx in fields {
        match cur {
            MirType::Struct(sid) => {
                cur = &module.structs.get(sid.0)?.fields.get(fidx)?.ty;
            }
            _ => return None,
        }
    }
    Some(cur)
}

fn sum_sym_mir_type<'a>(
    sym: &SumSym,
    func: &'a MirFn,
    module: &'a MirModule,
) -> Option<&'a MirType> {
    match sym {
        SumSym::ParamPre {
            param_idx, fields, ..
        }
        | SumSym::ParamPost {
            param_idx, fields, ..
        } => {
            let pid = *func.params.get(*param_idx)?;
            let ty = &func.locals.get(pid.0)?.ty;
            let base = match ty {
                MirType::Ptr(inner) => inner.as_ref(),
                other => other,
            };
            resolve_field_chain(base, fields, module)
        }
        SumSym::Ret { fields, .. } => resolve_field_chain(&func.return_type, fields, module),
        SumSym::RetPayload {
            variant,
            field_idx,
            subfields,
            ..
        } => {
            let field_ty: &'a MirType = match (&func.return_type, variant) {
                (MirType::Option(inner), PayloadVariant::OptionSome) if *field_idx == 0 => {
                    inner.as_ref()
                }
                (MirType::Result { ok, .. }, PayloadVariant::ResultOk) if *field_idx == 0 => {
                    ok.as_ref()
                }
                (MirType::Result { err, .. }, PayloadVariant::ResultErr) if *field_idx == 0 => {
                    err.as_ref()
                }
                (
                    MirType::Enum(eid),
                    PayloadVariant::Enum {
                        enum_id,
                        variant_idx,
                    },
                ) if eid.0 == *enum_id => {
                    &module
                        .enums
                        .get(eid.0)?
                        .variants
                        .get(*variant_idx)?
                        .fields
                        .get(*field_idx)?
                        .ty
                }
                _ => return None,
            };
            resolve_field_chain(field_ty, subfields, module)
        }
    }
}

fn sum_sym_leaf(sym: &SumSym) -> SymLeaf {
    match sym {
        SumSym::ParamPre { leaf, .. }
        | SumSym::ParamPost { leaf, .. }
        | SumSym::Ret { leaf, .. }
        | SumSym::RetPayload { leaf, .. } => *leaf,
    }
}

fn sum_sym_type_bounds(sym: &SumSym, func: &MirFn, module: &MirModule) -> Interval {
    match sum_sym_leaf(sym) {
        SymLeaf::Value => sum_sym_mir_type(sym, func, module)
            .map_or(Interval::TOP, Interval::from_mir_type),
        SymLeaf::Len => match sum_sym_mir_type(sym, func, module) {
            Some(MirType::Array { len, .. }) => Interval::exact(i128::try_from(*len).unwrap_or(0)),
            _ => Interval::at_least(0),
        },
        SymLeaf::Tag => Interval::at_least(0),
    }
}

/// Collects trackable scalar/len/tag leaves of `ty` up to `MAX_SUMMARY_FIELD_DEPTH`.
fn collect_type_leaves(
    ty: &MirType,
    module: &MirModule,
    prefix: &mut Vec<usize>,
    depth: usize,
    out: &mut Vec<(Vec<usize>, SymLeaf)>,
) {
    if out.len() >= MAX_ENTRY_SNAPSHOTS {
        return;
    }
    match ty {
        MirType::Int(_) => out.push((prefix.clone(), SymLeaf::Value)),
        MirType::View { .. } | MirType::String | MirType::Array { .. } => {
            out.push((prefix.clone(), SymLeaf::Len));
        }
        MirType::Enum(_) | MirType::Option(_) | MirType::Result { .. } => {
            out.push((prefix.clone(), SymLeaf::Tag));
        }
        MirType::Struct(sid) if depth < MAX_SUMMARY_FIELD_DEPTH => {
            if let Some(st) = module.structs.get(sid.0) {
                for (fidx, fdef) in st.fields.iter().enumerate() {
                    if out.len() >= MAX_ENTRY_SNAPSHOTS {
                        break;
                    }
                    prefix.push(fidx);
                    collect_type_leaves(&fdef.ty, module, prefix, depth + 1, out);
                    prefix.pop();
                }
            }
        }
        _ => {}
    }
}

/// Returns which non-`mut` parameters are ever written or addr-taken inside `func`.
#[must_use]
pub fn find_mutated_value_params(func: &MirFn, env: &FnEnv<'_>) -> BTreeSet<MirLocalId> {
    let mut mutated = BTreeSet::new();
    for &pid in &func.params {
        if !matches!(func.locals[pid.0].ty, MirType::Ptr(_))
            && env.addr_taken_locals.contains(&pid)
        {
            mutated.insert(pid);
        }
    }
    for bb in &func.blocks {
        for stmt in &bb.stmts {
            let written = match stmt {
                MirStmt::Assign { place, .. } => Some(place),
                MirStmt::Call { dest, .. } | MirStmt::CallIndirect { dest, .. } => dest.as_ref(),
                MirStmt::ListPush { place, .. }
                | MirStmt::ListClear { place, .. }
                | MirStmt::ListTruncate { place, .. }
                | MirStmt::ListReserve { place, .. } => Some(place),
                MirStmt::Check { .. }
                | MirStmt::Print { .. }
                | MirStmt::AtomicStore { .. }
                | MirStmt::LockSet { .. }
                | MirStmt::RefCow { .. }
                | MirStmt::LoanStart { .. }
                | MirStmt::LoanEnd(_)
                | MirStmt::LiveEnd { .. }
                | MirStmt::Drop { .. } => None,
            };
            if let Some(p) = written
                && let PlaceBase::Local(lid) = p.base
                && func.params.contains(&lid)
            {
                mutated.insert(lid);
            }
        }
    }
    mutated
}

/// Builds the entry `AbsState` for `func`, binding `Sym::EntryParam` ghost snapshots
/// to every `mut` parameter (and any written/addr-taken value parameter) so postconditions
/// can relate post-call and return values to pre-call values.
#[must_use]
pub fn build_entry_state(func: &MirFn, env: &FnEnv<'_>) -> AbsState {
    let mut core = CoreState::new();
    let mutated_val_params = find_mutated_value_params(func, env);
    let mut total_snaps = 0usize;

    for (param_idx, &pid) in func.params.iter().enumerate() {
        if total_snaps >= MAX_ENTRY_SNAPSHOTS {
            break;
        }
        let loc = &func.locals[pid.0];
        let (base, pointee_ty) = match &loc.ty {
            MirType::Ptr(inner) => (PlaceBaseKey::Deref(pid.0), inner.as_ref()),
            other if mutated_val_params.contains(&pid) => (PlaceBaseKey::Local(pid.0), other),
            _ => continue,
        };
        let mut leaves = Vec::new();
        let mut prefix = Vec::new();
        collect_type_leaves(pointee_ty, env.module, &mut prefix, 0, &mut leaves);
        for (fields, leaf) in leaves {
            if total_snaps >= MAX_ENTRY_SNAPSHOTS {
                break;
            }
            let pk = PlaceKey {
                base,
                fields: fields.clone(),
            };
            let live_sym = match leaf {
                SymLeaf::Value => Sym::Place(pk),
                SymLeaf::Len => Sym::Len(pk),
                SymLeaf::Tag => Sym::Tag(pk),
            };
            let entry_sym = Sym::EntryParam {
                param_idx,
                fields,
                leaf,
            };
            let _ = core.add_eq_offset(live_sym, entry_sym, 0, env);
            total_snaps += 1;
        }
    }

    AbsState::Live {
        core,
        bools: BTreeMap::new(),
        variants: BTreeMap::new(),
    }
}

/// Computes sound per-parameter write effects for `func` by scanning direct writes
/// and composing transitive effects of callees.
#[must_use]
pub fn compute_mut_writes(
    func: &MirFn,
    module: &MirModule,
    summaries: &BTreeMap<usize, FnSummary>,
) -> Vec<ParamWriteEffect> {
    let mut effects: Vec<ParamWriteEffect> = vec![ParamWriteEffect::Unchanged; func.params.len()];
    let param_index_of: BTreeMap<MirLocalId, usize> = func
        .params
        .iter()
        .enumerate()
        .map(|(i, &lid)| (lid, i))
        .collect();

    let record_place_write = |effects: &mut [ParamWriteEffect], place: &Place| {
        if let PlaceBase::Deref(pid) = place.base
            && let Some(&pidx) = param_index_of.get(&pid)
        {
            let mut prefix = Vec::new();
            let mut has_index = false;
            for proj in &place.projections {
                match proj {
                    Projection::Field { field_idx, .. } => prefix.push(*field_idx),
                    Projection::Index { .. } | Projection::RefDeref { .. } => {
                        has_index = true;
                        break;
                    }
                }
            }
            if has_index {
                effects[pidx].record_elem_write(place.ty.clone(), &prefix, module);
            } else {
                effects[pidx].record_field(prefix);
            }
        }
    };

    for bb in &func.blocks {
        for stmt in &bb.stmts {
            match stmt {
                MirStmt::Assign { place, rvalue, .. } => {
                    record_place_write(&mut effects, place);
                    // Conservatively mark a `mut` param `Full` if its pointer escapes into a local.
                    if let proto_mir::Rvalue::Use(op) = rvalue.as_ref() {
                        match op {
                            Operand::AddrOf(p) => {
                                if let PlaceBase::Deref(pid) = p.base
                                    && let Some(&pidx) = param_index_of.get(&pid)
                                {
                                    effects[pidx] = ParamWriteEffect::Full;
                                }
                            }
                            Operand::Copy(p) if matches!(p.ty, MirType::Ptr(_)) => {
                                if let PlaceBase::Local(pid) = p.base
                                    && let Some(&pidx) = param_index_of.get(&pid)
                                {
                                    effects[pidx] = ParamWriteEffect::Full;
                                }
                            }
                            _ => {}
                        }
                    }
                }
                MirStmt::Call {
                    dest, callee, args, ..
                } => {
                    if let Some(d) = dest {
                        record_place_write(&mut effects, d);
                    }
                    let callee_sum = summaries.get(&callee.0);
                    for (arg_idx, arg) in args.iter().enumerate() {
                        let callee_eff = match callee_sum {
                            Some(FnSummary::Bottom) => ParamWriteEffect::Unchanged,
                            Some(FnSummary::Reachable(rs)) => rs
                                .mut_writes
                                .get(arg_idx)
                                .cloned()
                                .unwrap_or(ParamWriteEffect::Full),
                            None => ParamWriteEffect::Full,
                        };
                        match arg {
                            Operand::AddrOf(place) => {
                                if let PlaceBase::Deref(pid) = place.base
                                    && let Some(&pidx) = param_index_of.get(&pid)
                                {
                                    let mut prefix = Vec::new();
                                    let mut has_index = false;
                                    for proj in &place.projections {
                                        match proj {
                                            Projection::Field { field_idx, .. } => {
                                                prefix.push(*field_idx);
                                            }
                                            Projection::Index { .. }
                                            | Projection::RefDeref { .. } => {
                                                has_index = true;
                                                break;
                                            }
                                        }
                                    }
                                    if has_index {
                                        if callee_eff != ParamWriteEffect::Unchanged {
                                            effects[pidx].record_elem_write(
                                                place.ty.clone(),
                                                &prefix,
                                                module,
                                            );
                                        }
                                    } else {
                                        let composed = callee_eff.compose_with_prefix(&prefix);
                                        effects[pidx] = effects[pidx].join(&composed);
                                    }
                                }
                            }
                            Operand::Copy(place) if matches!(place.ty, MirType::Ptr(_)) => {
                                if let PlaceBase::Local(pid) = place.base
                                    && let Some(&pidx) = param_index_of.get(&pid)
                                {
                                    effects[pidx] = effects[pidx].join(&callee_eff);
                                }
                            }
                            _ => {}
                        }
                    }
                }
                MirStmt::CallIndirect { dest, .. } => {
                    if let Some(d) = dest {
                        record_place_write(&mut effects, d);
                    }
                    // Conservatively treat indirect calls as potentially mutating any `mut` param.
                    for (pidx, &pid) in func.params.iter().enumerate() {
                        if matches!(func.locals[pid.0].ty, MirType::Ptr(_)) {
                            effects[pidx] = ParamWriteEffect::Full;
                        }
                    }
                }
                MirStmt::ListPush { place, .. }
                | MirStmt::ListClear { place, .. }
                | MirStmt::ListTruncate { place, .. }
                | MirStmt::ListReserve { place, .. } => {
                    record_place_write(&mut effects, place);
                }
                MirStmt::Check { .. }
                | MirStmt::Print { .. }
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

    effects
}

/// Infers parameter-only `ParamNeed`s from an unproved check inside `func`.
pub fn collect_param_needs_for_check(
    fact: &CheckFact,
    core: &CoreState,
    env: &FnEnv<'_>,
    mutated_val_params: &BTreeSet<MirLocalId>,
    out: &mut BTreeSet<ParamNeed>,
) {
    let param_idx_of: BTreeMap<MirLocalId, usize> = env
        .func
        .params
        .iter()
        .enumerate()
        .map(|(i, &lid)| (lid, i))
        .collect();

    let to_param_pre = |sym: &Sym| -> Option<SumSym> {
        match sym {
            Sym::EntryParam {
                param_idx,
                fields,
                leaf,
            } => Some(SumSym::ParamPre {
                param_idx: *param_idx,
                fields: fields.clone(),
                leaf: *leaf,
            }),
            Sym::Place(pk) | Sym::Len(pk) | Sym::Tag(pk) => {
                let leaf = match sym {
                    Sym::Place(_) => SymLeaf::Value,
                    Sym::Len(_) => SymLeaf::Len,
                    Sym::Tag(_) => SymLeaf::Tag,
                    _ => unreachable!(),
                };
                match pk.base {
                    PlaceBaseKey::Local(id) => {
                        let lid = MirLocalId(id);
                        if let Some(&pidx) = param_idx_of.get(&lid)
                            && !mutated_val_params.contains(&lid)
                            && !matches!(env.func.locals[id].ty, MirType::Ptr(_))
                        {
                            return Some(SumSym::ParamPre {
                                param_idx: pidx,
                                fields: pk.fields.clone(),
                                leaf,
                            });
                        }
                        // Also check if `sym` is known equal (`== 0`) to a `ParamPre` or unmodified param.
                        find_equal_param_pre(sym, core, &param_idx_of, mutated_val_params, env)
                    }
                    PlaceBaseKey::Deref(_) => {
                        find_equal_param_pre(sym, core, &param_idx_of, mutated_val_params, env)
                    }
                }
            }
            Sym::Payload { .. } | Sym::CallPre { .. } => None,
        }
    };

    match fact {
        CheckFact::InBounds { index, len } => {
            let idx = eval_operand(core, index, env);
            let len_v = eval_operand(core, len, env);
            if let Some(isym) = idx.sym.as_ref().and_then(to_param_pre) {
                if !idx.iv.lo.is_some_and(|l| l >= 0) {
                    out.insert(ParamNeed::LowerBound {
                        sym: isym.clone(),
                        min: 0,
                    });
                }
                if let Some(lsym) = len_v.sym.as_ref().and_then(to_param_pre) {
                    out.insert(ParamNeed::Diff {
                        lhs: isym,
                        rhs: lsym,
                        bound: -1,
                    });
                } else if let Some(l_exact) = len_v.iv.as_exact()
                    && let Some(max_i) = l_exact.checked_sub(1)
                {
                    out.insert(ParamNeed::UpperBound {
                        sym: isym,
                        max: max_i,
                    });
                }
            }
        }
        CheckFact::NonZero { divisor, .. } => {
            let d = eval_operand(core, divisor, env);
            if let Some(dsym) = d.sym.as_ref().and_then(to_param_pre) {
                out.insert(ParamNeed::NonZero { sym: dsym });
            }
        }
        CheckFact::ShiftInRange { kind, shift } => {
            let s = eval_operand(core, shift, env);
            if let Some(ssym) = s.sym.as_ref().and_then(to_param_pre) {
                if !s.iv.lo.is_some_and(|l| l >= 0) {
                    out.insert(ParamNeed::LowerBound {
                        sym: ssym.clone(),
                        min: 0,
                    });
                }
                let max_s = i128::from(kind.bit_width()) - 1;
                if !s.iv.hi.is_some_and(|h| h <= max_s) {
                    out.insert(ParamNeed::UpperBound {
                        sym: ssym,
                        max: max_s,
                    });
                }
            }
        }
        CheckFact::InIntRange { value, to, .. } if !to.is_wrapping() => {
            let v = eval_operand(core, value, env);
            if let Some(vsym) = v.sym.as_ref().and_then(to_param_pre) {
                if !v.iv.lo.is_some_and(|l| l >= to.min_value()) {
                    out.insert(ParamNeed::LowerBound {
                        sym: vsym.clone(),
                        min: to.min_value(),
                    });
                }
                if !v.iv.hi.is_some_and(|h| h <= to.max_value()) {
                    out.insert(ParamNeed::UpperBound {
                        sym: vsym,
                        max: to.max_value(),
                    });
                }
            }
        }
        _ => {}
    }
}

fn find_equal_param_pre(
    sym: &Sym,
    core: &CoreState,
    param_idx_of: &BTreeMap<MirLocalId, usize>,
    mutated_val_params: &BTreeSet<MirLocalId>,
    env: &FnEnv<'_>,
) -> Option<SumSym> {
    for ((u, v), &c) in &core.diffs {
        if u == sym && c == 0 && core.diffs.get(&(v.clone(), sym.clone())) == Some(&0) {
            match v {
                Sym::EntryParam {
                    param_idx,
                    fields,
                    leaf,
                } => {
                    return Some(SumSym::ParamPre {
                        param_idx: *param_idx,
                        fields: fields.clone(),
                        leaf: *leaf,
                    });
                }
                Sym::Place(pk) | Sym::Len(pk) | Sym::Tag(pk) => {
                    if let PlaceBaseKey::Local(id) = pk.base {
                        let lid = MirLocalId(id);
                        if let Some(&pidx) = param_idx_of.get(&lid)
                            && !mutated_val_params.contains(&lid)
                            && !matches!(env.func.locals[id].ty, MirType::Ptr(_))
                        {
                            let leaf = match v {
                                Sym::Place(_) => SymLeaf::Value,
                                Sym::Len(_) => SymLeaf::Len,
                                Sym::Tag(_) => SymLeaf::Tag,
                                _ => unreachable!(),
                            };
                            return Some(SumSym::ParamPre {
                                param_idx: pidx,
                                fields: pk.fields.clone(),
                                leaf,
                            });
                        }
                    }
                }
                _ => {}
            }
        }
    }
    None
}

/// Extracts a sound `FnSummary` from the post-fixpoint states of `func`.
#[must_use]
pub fn extract_fn_summary(
    func: &MirFn,
    in_states: &[AbsState],
    env: &FnEnv<'_>,
    summaries: &BTreeMap<usize, FnSummary>,
    needs: BTreeSet<ParamNeed>,
) -> FnSummary {
    let mut_writes = compute_mut_writes(func, env.module, summaries);
    let param_is_mut: Vec<bool> = func
        .params
        .iter()
        .map(|pid| matches!(func.locals[pid.0].ty, MirType::Ptr(_)))
        .collect();
    let mutated_val_params = find_mutated_value_params(func, env);

    let mut combined: Option<FnSummary> = None;

    for (bb_idx, bb) in func.blocks.iter().enumerate() {
        let Terminator::Return(opt_ret) = &bb.terminator else {
            continue;
        };
        let mut state = in_states[bb_idx].clone();
        if state.is_bottom() {
            continue;
        }
        for stmt in &bb.stmts {
            transfer_stmt(&mut state, stmt, env, summaries);
            if state.is_bottom() {
                break;
            }
        }
        let AbsState::Live {
            core,
            bools,
            variants,
        } = state
        else {
            continue;
        };

        let path_sum = extract_return_path_summary(
            func,
            opt_ret.as_ref(),
            &core,
            &bools,
            &variants,
            &param_is_mut,
            &mut_writes,
            &mutated_val_params,
            &needs,
            env,
        );
        combined = Some(match combined {
            None => path_sum,
            Some(prev) => prev.join(&path_sum, func, env.module),
        });
    }

    combined.unwrap_or(FnSummary::Bottom)
}

#[allow(clippy::too_many_arguments)]
fn extract_return_path_summary(
    func: &MirFn,
    opt_ret: Option<&Operand>,
    core: &CoreState,
    bools: &BTreeMap<MirLocalId, BoolFacts>,
    variants: &BTreeMap<PlaceKey, VariantFacts>,
    param_is_mut: &[bool],
    mut_writes: &[ParamWriteEffect],
    mutated_val_params: &BTreeSet<MirLocalId>,
    needs: &BTreeSet<ParamNeed>,
    env: &FnEnv<'_>,
) -> FnSummary {
    let base_map = build_param_sym_map(func, param_is_mut, mut_writes, mutated_val_params, env);

    let mut post_map = base_map.clone();
    let mut const_ret_iv: Option<(SumSym, Interval)> = None;
    let mut ret_variants: BTreeMap<PayloadVariant, VariantSummary> = BTreeMap::new();
    let mut ret_bool: Option<BoolSummary> = None;

    if let Some(ret_op) = opt_ret {
        match &func.return_type {
            MirType::Int(_) => {
                let v = eval_operand(core, ret_op, env);
                let ret_sum = SumSym::Ret {
                    fields: Vec::new(),
                    leaf: SymLeaf::Value,
                };
                if let Some(rsym) = v.sym {
                    post_map.entry(rsym).or_default().push(ret_sum);
                } else {
                    const_ret_iv = Some((ret_sum, v.iv));
                }
            }
            MirType::View { .. } | MirType::String => {
                let ret_sum = SumSym::Ret {
                    fields: Vec::new(),
                    leaf: SymLeaf::Len,
                };
                match ret_op {
                    Operand::Copy(p) => {
                        if let Some(pk) = PlaceKey::from_place(p) {
                            post_map.entry(Sym::Len(pk)).or_default().push(ret_sum);
                        }
                    }
                    Operand::ConstString(s) => {
                        const_ret_iv =
                            Some((ret_sum, Interval::exact(i128::try_from(s.len()).unwrap_or(0))));
                    }
                    Operand::ConstRef(cid) => {
                        if let Some(c) = env.module.consts.get(cid.0)
                            && let MirConstInit::String(s) = &c.init
                        {
                            const_ret_iv = Some((
                                ret_sum,
                                Interval::exact(i128::try_from(s.len()).unwrap_or(0)),
                            ));
                        }
                    }
                    _ => {}
                }
            }
            MirType::Struct(_) => {
                if let Operand::Copy(p) = ret_op
                    && let Some(ret_pk) = PlaceKey::from_place(p)
                {
                    let mut leaves = Vec::new();
                    let mut prefix = Vec::new();
                    collect_type_leaves(&func.return_type, env.module, &mut prefix, 0, &mut leaves);
                    for (fields, leaf) in leaves {
                        let mut fpk = ret_pk.clone();
                        fpk.fields.extend_from_slice(&fields);
                        let sym = match leaf {
                            SymLeaf::Value => Sym::Place(fpk),
                            SymLeaf::Len => Sym::Len(fpk),
                            SymLeaf::Tag => Sym::Tag(fpk),
                        };
                        post_map
                            .entry(sym)
                            .or_default()
                            .push(SumSym::Ret { fields, leaf });
                    }
                }
            }
            MirType::Option(_) | MirType::Result { .. } | MirType::Enum(_) => {
                if let Operand::Copy(p) = ret_op
                    && let Some(ret_pk) = PlaceKey::from_place(p)
                {
                    let tag_sym = Sym::Tag(ret_pk.clone());
                    post_map.entry(tag_sym.clone()).or_default().push(SumSym::Ret {
                        fields: Vec::new(),
                        leaf: SymLeaf::Tag,
                    });
                    let tag_iv = core.interval_of(&tag_sym, env);
                    let vf = variants.get(&ret_pk);
                    for v in variants_of_type(&func.return_type, env.module) {
                        let tv = v.tag_value();
                        let tag_impossible =
                            !tag_iv.contains(tv) || core.knows_neq_const(&tag_sym, tv, env);
                        if tag_impossible {
                            ret_variants.insert(v, VariantSummary::Unreachable);
                            continue;
                        }
                        match vf.and_then(|f| f.entries.get(&v)) {
                            Some(VariantState::Unreachable) => {
                                ret_variants.insert(v, VariantSummary::Unreachable);
                            }
                            Some(VariantState::Reachable(vc)) => {
                                let vfacts = extract_variant_payload_facts(
                                    &ret_pk, v, vc, core, &base_map, func, env,
                                );
                                if !vfacts.is_empty() {
                                    ret_variants.insert(v, VariantSummary::Reachable(vfacts));
                                }
                            }
                            None => {}
                        }
                    }
                }
            }
            MirType::Bool => {
                ret_bool = Some(extract_bool_summary(
                    ret_op, core, bools, &base_map, func, env,
                ));
            }
            _ => {}
        }
    }

    let mut post_facts = extract_facts_from_core(core, &post_map, func, env);
    if let Some((ret_sum, iv)) = const_ret_iv {
        let tb = sum_sym_type_bounds(&ret_sum, func, env.module);
        if iv != tb {
            post_facts.intervals.insert(ret_sum.clone(), iv);
        }
        // Materialize diffs between constant return and mapped params (e.g. `return 0` when `xs.len >= 1`).
        for (sym, sums) in &base_map {
            let oiv = core.interval_of(sym, env);
            for ssum in sums {
                if post_facts.diffs.len() >= MAX_SUMMARY_DIFFS {
                    break;
                }
                if let (Some(rh), Some(ol)) = (iv.hi, oiv.lo)
                    && let Some(d) = rh.checked_sub(ol)
                {
                    post_facts.diffs.insert((ret_sum.clone(), ssum.clone()), d);
                }
                if let (Some(oh), Some(rl)) = (oiv.hi, iv.lo)
                    && let Some(d) = oh.checked_sub(rl)
                {
                    post_facts.diffs.insert((ssum.clone(), ret_sum.clone()), d);
                }
            }
        }
    }

    FnSummary::Reachable(Box::new(ReachableSummary {
        param_is_mut: param_is_mut.to_vec(),
        mut_writes: mut_writes.to_vec(),
        post_facts,
        ret_variants,
        ret_bool,
        needs: needs.clone(),
    }))
}

fn build_param_sym_map(
    func: &MirFn,
    param_is_mut: &[bool],
    mut_writes: &[ParamWriteEffect],
    mutated_val_params: &BTreeSet<MirLocalId>,
    env: &FnEnv<'_>,
) -> BTreeMap<Sym, Vec<SumSym>> {
    let mut map: BTreeMap<Sym, Vec<SumSym>> = BTreeMap::new();
    for (pidx, &pid) in func.params.iter().enumerate() {
        let loc = &func.locals[pid.0];
        let pointee_ty = match &loc.ty {
            MirType::Ptr(inner) => inner.as_ref(),
            other => other,
        };
        let mut leaves = Vec::new();
        let mut prefix = Vec::new();
        collect_type_leaves(pointee_ty, env.module, &mut prefix, 0, &mut leaves);

        let is_mut = param_is_mut[pidx];
        for (fields, leaf) in leaves {
            let pre_sum = SumSym::ParamPre {
                param_idx: pidx,
                fields: fields.clone(),
                leaf,
            };
            if is_mut {
                // Pre-call value is tracked via `Sym::EntryParam`.
                let entry_sym = Sym::EntryParam {
                    param_idx: pidx,
                    fields: fields.clone(),
                    leaf,
                };
                map.entry(entry_sym).or_default().push(pre_sum);

                // Post-call value is tracked via `Deref(pid).fields` (only needed if written).
                if mut_writes[pidx] != ParamWriteEffect::Unchanged {
                    let pk = PlaceKey {
                        base: PlaceBaseKey::Deref(pid.0),
                        fields: fields.clone(),
                    };
                    let post_sym = match leaf {
                        SymLeaf::Value => Sym::Place(pk),
                        SymLeaf::Len => Sym::Len(pk),
                        SymLeaf::Tag => Sym::Tag(pk),
                    };
                    map.entry(post_sym).or_default().push(SumSym::ParamPost {
                        param_idx: pidx,
                        fields,
                        leaf,
                    });
                }
            } else if mutated_val_params.contains(&pid) {
                let entry_sym = Sym::EntryParam {
                    param_idx: pidx,
                    fields,
                    leaf,
                };
                map.entry(entry_sym).or_default().push(pre_sum);
            } else {
                let pk = PlaceKey {
                    base: PlaceBaseKey::Local(pid.0),
                    fields,
                };
                let sym = match leaf {
                    SymLeaf::Value => Sym::Place(pk),
                    SymLeaf::Len => Sym::Len(pk),
                    SymLeaf::Tag => Sym::Tag(pk),
                };
                map.entry(sym).or_default().push(pre_sum);
            }
        }
    }
    map
}

fn extract_facts_from_core(
    core: &CoreState,
    sym_map: &BTreeMap<Sym, Vec<SumSym>>,
    func: &MirFn,
    env: &FnEnv<'_>,
) -> SummaryFacts {
    let mut facts = SummaryFacts::default();
    let entries: Vec<(&Sym, &Vec<SumSym>)> = sym_map.iter().collect();

    for &(sym, sums) in &entries {
        let iv = core.interval_of(sym, env);
        for ssum in sums {
            let tb = sum_sym_type_bounds(ssum, func, env.module);
            if iv != tb {
                facts.intervals.insert(ssum.clone(), iv);
            }
        }
        for (ds, c) in &core.diseqs_const {
            if ds == sym {
                for ssum in sums {
                    if facts.interval_of(ssum, func, env.module).contains(*c) {
                        facts.diseqs_const.insert((ssum.clone(), *c));
                    }
                }
            }
        }
    }

    // Extract relational differences between all mapped boundary symbols.
    for &(sa, sums_a) in &entries {
        for &(sb, sums_b) in &entries {
            if sa == sb {
                // Two `SumSym`s aliased to the same `Sym` satisfy `u - v <= 0`.
                for ua in sums_a {
                    for ub in sums_b {
                        if ua != ub && facts.diffs.len() < MAX_SUMMARY_DIFFS {
                            facts.diffs.insert((ua.clone(), ub.clone()), 0);
                        }
                    }
                }
                continue;
            }
            let Some(bound) = core.diff_bound(sa, sb, env) else {
                continue;
            };
            let is_explicit = core.diffs.contains_key(&(sa.clone(), sb.clone()));
            for ua in sums_a {
                for ub in sums_b {
                    if ua == ub || facts.diffs.len() >= MAX_SUMMARY_DIFFS {
                        continue;
                    }
                    // Skip trivial ParamPre-to-ParamPre bounds unless explicit; always keep
                    // anything involving `Ret`, `RetPayload`, or `ParamPost`, or tighter than intervals.
                    let involves_out = matches!(
                        ua,
                        SumSym::Ret { .. } | SumSym::RetPayload { .. } | SumSym::ParamPost { .. }
                    ) || matches!(
                        ub,
                        SumSym::Ret { .. } | SumSym::RetPayload { .. } | SumSym::ParamPost { .. }
                    );
                    if !involves_out && !is_explicit {
                        continue;
                    }
                    let iva = facts.interval_of(ua, func, env.module);
                    let ivb = facts.interval_of(ub, func, env.module);
                    let iv_implied = iva.hi.zip(ivb.lo).and_then(|(ah, bl)| ah.checked_sub(bl));
                    if is_explicit || iv_implied.is_none_or(|imp| bound < imp) {
                        let key = (ua.clone(), ub.clone());
                        match facts.diffs.get(&key) {
                            Some(&old) if old <= bound => {}
                            _ => {
                                facts.diffs.insert(key, bound);
                            }
                        }
                    }
                }
            }
        }
    }

    facts
}

fn extract_variant_payload_facts(
    ret_pk: &PlaceKey,
    variant: PayloadVariant,
    vc: &CoreState,
    ret_core: &CoreState,
    base_map: &BTreeMap<Sym, Vec<SumSym>>,
    func: &MirFn,
    env: &FnEnv<'_>,
) -> SummaryFacts {
    let mut facts = SummaryFacts::default();

    // Collect all payload symbols present in `vc` for `(ret_pk, variant)`.
    let mut payload_syms: BTreeSet<Sym> = BTreeSet::new();
    for s in vc.intervals.keys() {
        if matches!(s, Sym::Payload { place, variant: v, .. } if place == ret_pk && *v == variant) {
            payload_syms.insert(s.clone());
        }
    }
    for (u, v) in vc.diffs.keys() {
        if matches!(u, Sym::Payload { place, variant: pv, .. } if place == ret_pk && *pv == variant)
        {
            payload_syms.insert(u.clone());
        }
        if matches!(v, Sym::Payload { place, variant: pv, .. } if place == ret_pk && *pv == variant)
        {
            payload_syms.insert(v.clone());
        }
    }
    for (s, _) in &vc.diseqs_const {
        if matches!(s, Sym::Payload { place, variant: v, .. } if place == ret_pk && *v == variant) {
            payload_syms.insert(s.clone());
        }
    }

    let mut payload_map: BTreeMap<Sym, SumSym> = BTreeMap::new();
    for ps in payload_syms {
        if let Sym::Payload {
            field_idx,
            subfields,
            leaf,
            ..
        } = &ps
        {
            payload_map.insert(
                ps.clone(),
                SumSym::RetPayload {
                    variant,
                    field_idx: *field_idx,
                    subfields: subfields.clone(),
                    leaf: *leaf,
                },
            );
        }
    }

    // 1. Payload intervals and constant disequalities.
    for (ps, psum) in &payload_map {
        let iv = vc.interval_of(ps, env);
        let tb = sum_sym_type_bounds(psum, func, env.module);
        if iv != tb {
            facts.intervals.insert(psum.clone(), iv);
        }
        for (ds, c) in &vc.diseqs_const {
            if ds == ps && facts.interval_of(psum, func, env.module).contains(*c) {
                facts.diseqs_const.insert((psum.clone(), *c));
            }
        }
    }

    // 2. Payload-to-ParamPre/ParamPost diffs (from `vc` explicit diffs + interval fallback).
    for (ps, psum) in &payload_map {
        let piv = vc.interval_of(ps, env);
        for (bsym, bsums) in base_map {
            let biv = ret_core.interval_of(bsym, env);
            // `ps - bsym <= c`
            let explicit_fwd = vc.diffs.get(&(ps.clone(), bsym.clone())).copied();
            let iv_fwd = piv.hi.zip(biv.lo).and_then(|(ph, bl)| ph.checked_sub(bl));
            let fwd = match (explicit_fwd, iv_fwd) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (Some(a), None) | (None, Some(a)) => Some(a),
                (None, None) => None,
            };
            if let Some(c) = fwd {
                for bsum in bsums {
                    if facts.diffs.len() < MAX_SUMMARY_DIFFS {
                        let key = (psum.clone(), bsum.clone());
                        match facts.diffs.get(&key) {
                            Some(&old) if old <= c => {}
                            _ => {
                                facts.diffs.insert(key, c);
                            }
                        }
                    }
                }
            }
            // `bsym - ps <= c`
            let explicit_rev = vc.diffs.get(&(bsym.clone(), ps.clone())).copied();
            let iv_rev = biv.hi.zip(piv.lo).and_then(|(bh, pl)| bh.checked_sub(pl));
            let rev = match (explicit_rev, iv_rev) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (Some(a), None) | (None, Some(a)) => Some(a),
                (None, None) => None,
            };
            if let Some(c) = rev {
                for bsum in bsums {
                    if facts.diffs.len() < MAX_SUMMARY_DIFFS {
                        let key = (bsum.clone(), psum.clone());
                        match facts.diffs.get(&key) {
                            Some(&old) if old <= c => {}
                            _ => {
                                facts.diffs.insert(key, c);
                            }
                        }
                    }
                }
            }
        }
    }

    // 3. Payload-to-Payload diffs (e.g., enum variant with two fields `Range(lo, hi)` where `lo <= hi`).
    for (pa, suma) in &payload_map {
        for (pb, sumb) in &payload_map {
            if pa != pb
                && let Some(&c) = vc.diffs.get(&(pa.clone(), pb.clone()))
                && facts.diffs.len() < MAX_SUMMARY_DIFFS
            {
                facts.diffs.insert((suma.clone(), sumb.clone()), c);
            }
        }
    }

    facts
}

fn extract_bool_summary(
    ret_op: &Operand,
    core: &CoreState,
    bools: &BTreeMap<MirLocalId, BoolFacts>,
    base_map: &BTreeMap<Sym, Vec<SumSym>>,
    func: &MirFn,
    env: &FnEnv<'_>,
) -> BoolSummary {
    match ret_op {
        Operand::ConstBool(true) => BoolSummary {
            if_true: Some(extract_facts_from_core(core, base_map, func, env)),
            if_false: None,
        },
        Operand::ConstBool(false) => BoolSummary {
            if_true: None,
            if_false: Some(extract_facts_from_core(core, base_map, func, env)),
        },
        Operand::ConstRef(cid) => {
            if let Some(c) = env.module.consts.get(cid.0)
                && let MirConstInit::Bool(b) = c.init
            {
                let f = extract_facts_from_core(core, base_map, func, env);
                return if b {
                    BoolSummary {
                        if_true: Some(f),
                        if_false: None,
                    }
                } else {
                    BoolSummary {
                        if_true: None,
                        if_false: Some(f),
                    }
                };
            }
            let f = extract_facts_from_core(core, base_map, func, env);
            BoolSummary {
                if_true: Some(f.clone()),
                if_false: Some(f),
            }
        }
        Operand::Copy(p)
            if p.projections.is_empty()
                && let PlaceBase::Local(bid) = p.base
                && let Some(bf) = bools.get(&bid) =>
        {
            let if_true = bf
                .if_true
                .as_ref()
                .map(|c| extract_facts_from_core(c, base_map, func, env));
            let if_false = bf
                .if_false
                .as_ref()
                .map(|c| extract_facts_from_core(c, base_map, func, env));
            BoolSummary { if_true, if_false }
        }
        _ => {
            let f = extract_facts_from_core(core, base_map, func, env);
            BoolSummary {
                if_true: Some(f.clone()),
                if_false: Some(f),
            }
        }
    }
}

/// Applies `callee`'s Layer 1 `FnSummary` at a call site `dest = callee(args)`.
/// Falls back to full conservative invalidation if no summary exists or arguments may alias.
pub fn apply_call_summary(
    state: &mut AbsState,
    dest: Option<&Place>,
    callee: FnId,
    args: &[Operand],
    env: &FnEnv<'_>,
    summaries: &BTreeMap<usize, FnSummary>,
) {
    let Some(summary) = summaries.get(&callee.0) else {
        invalidate_call_conservative(state, dest, args, env);
        return;
    };

    let FnSummary::Reachable(rs) = summary else {
        // Callee has no reachable returning path -> continuation is unreachable.
        *state = AbsState::Bottom;
        return;
    };

    if rs.mut_writes.len() != args.len() {
        invalidate_call_conservative(state, dest, args, env);
        return;
    }

    // Step 1: Resolve `mut` argument target places and detect any aliasing hazards.
    let mut mut_places: Vec<Option<&Place>> = vec![None; args.len()];
    let mut mut_pks: Vec<Option<PlaceKey>> = vec![None; args.len()];
    for (i, arg) in args.iter().enumerate() {
        if !rs.param_is_mut[i] {
            continue;
        }
        if let Operand::AddrOf(place) = arg {
            mut_places[i] = Some(place);
            mut_pks[i] = PlaceKey::from_place(place);
        }
    }

    let mut arg_aliased: Vec<bool> = vec![false; args.len()];
    for i in 0..args.len() {
        if !rs.param_is_mut[i] {
            continue;
        }
        let Some(pki) = &mut_pks[i] else {
            arg_aliased[i] = true;
            continue;
        };
        for j in (i + 1)..args.len() {
            if !rs.param_is_mut[j] {
                continue;
            }
            let may_overlap = match &mut_pks[j] {
                None => true,
                Some(pkj) => place_keys_may_alias(pki, pkj, env),
            };
            if may_overlap {
                arg_aliased[i] = true;
                arg_aliased[j] = true;
            }
        }
    }

    // Step 2: Snapshot all referenced `ParamPre` symbols into ephemeral `Sym::CallPre`.
    let mut needed_pre: BTreeSet<SumSym> = BTreeSet::new();
    collect_referenced_param_pre(&rs.post_facts, &mut needed_pre);
    for vs in rs.ret_variants.values() {
        if let VariantSummary::Reachable(vf) = vs {
            collect_referenced_param_pre(vf, &mut needed_pre);
        }
    }
    if let Some(bs) = &rs.ret_bool {
        if let Some(f) = &bs.if_true {
            collect_referenced_param_pre(f, &mut needed_pre);
        }
        if let Some(f) = &bs.if_false {
            collect_referenced_param_pre(f, &mut needed_pre);
        }
    }

    let mut pre_map: BTreeMap<SumSym, Sym> = BTreeMap::new();
    if let AbsState::Live { core, .. } = state {
        for (snap_idx, pre_sum) in needed_pre.into_iter().enumerate() {
            let SumSym::ParamPre {
                param_idx,
                ref fields,
                leaf,
            } = pre_sum
            else {
                continue;
            };
            if param_idx >= args.len() {
                continue;
            }
            let Some((call_pre_sym, init_iv, src_sym, src_diseqs)) = resolve_pre_arg(
                snap_idx,
                &args[param_idx],
                rs.param_is_mut[param_idx],
                fields,
                leaf,
                core,
                env,
            ) else {
                continue;
            };
            let mut ok = core.tighten_interval(&call_pre_sym, init_iv, env);
            if ok && let Some(ss) = src_sym {
                ok &= core.add_eq_offset(call_pre_sym.clone(), ss, 0, env);
            }
            for c in src_diseqs {
                if ok {
                    ok &= core.add_neq_const(call_pre_sym.clone(), c, env);
                }
            }
            if ok {
                pre_map.insert(pre_sum, call_pre_sym);
            }
        }
    }

    // Step 3: Soundly invalidate modified `mut` arguments and `dest`.
    for (i, arg) in args.iter().enumerate() {
        if !rs.param_is_mut[i] {
            continue;
        }
        let eff = &rs.mut_writes[i];
        if arg_aliased[i] {
            match arg {
                Operand::AddrOf(place) => {
                    invalidate_write(state, place, env);
                    if matches!(place.base, PlaceBase::Deref(_))
                        || PlaceKey::from_place(place).is_none()
                    {
                        invalidate_all_derefs_and_addr_taken(state, env);
                    }
                }
                Operand::Copy(place) if matches!(place.ty, MirType::Ptr(_)) => {
                    invalidate_all_derefs_and_addr_taken(state, env);
                }
                _ => {}
            }
            continue;
        }

        let Some(base_pk) = &mut_pks[i] else {
            continue;
        };
        let Some(mut_place) = mut_places[i] else {
            continue;
        };

        match eff {
            ParamWriteEffect::Unchanged => {}
            ParamWriteEffect::Full => {
                invalidate_write(state, mut_place, env);
            }
            ParamWriteEffect::Partial {
                written_fields,
                len_or_tag_written,
                elem_written_types,
            } => {
                for fpath in written_fields {
                    let mut sub_pk = base_pk.clone();
                    sub_pk.fields.extend_from_slice(fpath);
                    invalidate_place_key(state, &sub_pk, env);
                }
                if *len_or_tag_written {
                    let pk_clone = base_pk.clone();
                    state.forget_matching(|s| match s {
                        Sym::Len(pk) | Sym::Tag(pk) => pk.overlaps_write(&pk_clone),
                        Sym::Payload { place, .. } => place.overlaps_write(&pk_clone),
                        _ => false,
                    });
                }
                for elem_ty in elem_written_types {
                    invalidate_elem_write_aliases(state, elem_ty, env);
                }
            }
        }
    }

    let dest_pk = dest.and_then(PlaceKey::from_place);
    if let Some(d) = dest {
        invalidate_write(state, d, env);
    }

    // Step 4: Build `SumSym -> caller Sym` map for postconditions.
    let mut sym_to_caller = pre_map;
    for i in 0..args.len() {
        if !rs.param_is_mut[i] || arg_aliased[i] {
            continue;
        }
        let Some(base_pk) = &mut_pks[i] else {
            continue;
        };
        // Skip `ParamPost` for any target overlapping `dest` (dest overwrites it on return!).
        if dest_pk
            .as_ref()
            .is_some_and(|dpk| base_pk.overlaps_write(dpk))
        {
            continue;
        }
        // Register every `ParamPost` referenced in `post_facts`, `ret_variants`, or `ret_bool`.
        let mut needed_post = BTreeSet::new();
        collect_referenced_param_post(&rs.post_facts, i, &mut needed_post);
        for vs in rs.ret_variants.values() {
            if let VariantSummary::Reachable(vf) = vs {
                collect_referenced_param_post(vf, i, &mut needed_post);
            }
        }
        if let Some(bs) = &rs.ret_bool {
            if let Some(f) = &bs.if_true {
                collect_referenced_param_post(f, i, &mut needed_post);
            }
            if let Some(f) = &bs.if_false {
                collect_referenced_param_post(f, i, &mut needed_post);
            }
        }
        for psum in needed_post {
            if let SumSym::ParamPost {
                ref fields, leaf, ..
            } = psum
            {
                let mut fpk = base_pk.clone();
                fpk.fields.extend_from_slice(fields);
                if dest_pk.as_ref().is_some_and(|dpk| fpk.overlaps_write(dpk)) {
                    continue;
                }
                let caller_sym = match leaf {
                    SymLeaf::Value => Sym::Place(fpk),
                    SymLeaf::Len => Sym::Len(fpk),
                    SymLeaf::Tag => Sym::Tag(fpk),
                };
                sym_to_caller.insert(psum, caller_sym);
            }
        }
    }

    if let Some(dpk) = &dest_pk {
        let mut needed_ret = BTreeSet::new();
        collect_referenced_ret(&rs.post_facts, &mut needed_ret);
        for rsum in needed_ret {
            if let SumSym::Ret { ref fields, leaf } = rsum {
                let mut fpk = dpk.clone();
                fpk.fields.extend_from_slice(fields);
                let caller_sym = match leaf {
                    SymLeaf::Value => Sym::Place(fpk),
                    SymLeaf::Len => Sym::Len(fpk),
                    SymLeaf::Tag => Sym::Tag(fpk),
                };
                sym_to_caller.insert(rsum, caller_sym);
            }
        }
    }

    // Step 5: Apply unconditional `post_facts` to `state.core`.
    let ok = match state {
        AbsState::Bottom => false,
        AbsState::Live { core, .. } => {
            apply_summary_facts_to_core(core, &rs.post_facts, &sym_to_caller, env)
        }
    };
    if !ok {
        *state = AbsState::Bottom;
        return;
    }

    // Step 6: Instantiate `ret_variants` into `state.variants[dest_pk]`.
    let mut impossible_tags: Vec<i128> = Vec::new();
    if let Some(dpk) = &dest_pk
        && !rs.ret_variants.is_empty()
        && let AbsState::Live { core, variants, .. } = state
    {
        let mut vf = VariantFacts::new();
        for (&variant, vsum) in &rs.ret_variants {
            match vsum {
                VariantSummary::Unreachable => {
                    vf.entries.insert(variant, VariantState::Unreachable);
                    impossible_tags.push(variant.tag_value());
                }
                VariantSummary::Reachable(vfacts) => {
                    let mut vmap = sym_to_caller.clone();
                    let mut needed_payload = BTreeSet::new();
                    collect_referenced_ret_payload(vfacts, variant, &mut needed_payload);
                    let mut payload_syms = Vec::new();
                    for psum in needed_payload {
                        if let SumSym::RetPayload {
                            field_idx,
                            ref subfields,
                            leaf,
                            ..
                        } = psum
                        {
                            let psym = Sym::Payload {
                                place: dpk.clone(),
                                variant,
                                field_idx,
                                subfields: subfields.clone(),
                                leaf,
                            };
                            payload_syms.push(psym.clone());
                            vmap.insert(psum, psym);
                        }
                    }

                    let mut vc_core = core.clone();
                    if !apply_summary_facts_to_core(&mut vc_core, vfacts, &vmap, env) {
                        vf.entries.insert(variant, VariantState::Unreachable);
                        impossible_tags.push(variant.tag_value());
                    } else {
                        for ps in &payload_syms {
                            vc_core.materialize_diffs_for(ps, env);
                        }
                        vc_core.forget_matching(|s| matches!(s, Sym::CallPre { .. }));
                        let projected = vc_core.project_anchored(Sym::is_payload);
                        if !projected.is_empty() {
                            vf.entries.insert(variant, VariantState::Reachable(projected));
                        }
                    }
                }
            }
        }
        if !vf.is_empty() {
            variants.insert(dpk.clone(), vf);
        }
        for tv in impossible_tags {
            if !core.add_neq_const(Sym::Tag(dpk.clone()), tv, env) {
                *state = AbsState::Bottom;
                return;
            }
        }
    }

    // Step 7: Instantiate `ret_bool` into `state.bools[dest_id]`.
    if let Some(bs) = &rs.ret_bool
        && let Some(d) = dest
        && d.ty == MirType::Bool
        && d.projections.is_empty()
        && let PlaceBase::Local(dest_id) = d.base
        && let AbsState::Live { core, bools, .. } = state
    {
        let inst_branch = |opt_f: &Option<SummaryFacts>| -> Option<CoreState> {
            let f = opt_f.as_ref()?;
            let mut bc = core.clone();
            if !apply_summary_facts_to_core(&mut bc, f, &sym_to_caller, env) {
                return None;
            }
            bc.forget_matching(|s| matches!(s, Sym::CallPre { .. }));
            Some(bc)
        };
        let bf = BoolFacts {
            if_true: inst_branch(&bs.if_true),
            if_false: inst_branch(&bs.if_false),
        };
        bools.insert(dest_id, bf);
    }

    // Step 8: Forget all ephemeral `Sym::CallPre` symbols from `state`.
    state.forget_matching(|s| matches!(s, Sym::CallPre { .. }));
}

/// Conservative call invalidation used when no summary is available.
pub fn invalidate_call_conservative(
    state: &mut AbsState,
    dest: Option<&Place>,
    args: &[Operand],
    env: &FnEnv<'_>,
) {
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

fn place_keys_may_alias(a: &PlaceKey, b: &PlaceKey, env: &FnEnv<'_>) -> bool {
    if a.overlaps_write(b) {
        return true;
    }
    match (a.base, b.base) {
        (PlaceBaseKey::Local(la), PlaceBaseKey::Local(lb)) => la == lb,
        (PlaceBaseKey::Deref(da), PlaceBaseKey::Deref(db)) => {
            if da == db {
                return a.overlaps_write(b);
            }
            match (env.place_type(a), env.place_type(b)) {
                (Some(ta), Some(tb)) => types_may_overlap(ta, tb, env.module),
                _ => true,
            }
        }
        (PlaceBaseKey::Deref(_), PlaceBaseKey::Local(l))
        | (PlaceBaseKey::Local(l), PlaceBaseKey::Deref(_)) => {
            if !env.addr_taken_locals.contains(&MirLocalId(l)) {
                return false;
            }
            match (env.place_type(a), env.place_type(b)) {
                (Some(ta), Some(tb)) => types_may_overlap(ta, tb, env.module),
                _ => true,
            }
        }
    }
}

fn invalidate_place_key(state: &mut AbsState, pk: &PlaceKey, env: &FnEnv<'_>) {
    if pk.fields.is_empty()
        && let PlaceBaseKey::Local(id) = pk.base
        && let AbsState::Live { bools, .. } = state
    {
        bools.remove(&MirLocalId(id));
    }
    let written_ty = env.place_type(pk);
    let written_may_len = written_ty.is_none_or(|t| type_may_contain_len(t, env.module));
    let written_may_tag = written_ty.is_none_or(|t| type_may_contain_tag(t, env.module));
    match pk.base {
        PlaceBaseKey::Local(id) => {
            let is_addr_taken = env.addr_taken_locals.contains(&MirLocalId(id));
            state.forget_matching(|s| {
                let Some(spk) = s.place_key() else {
                    return false;
                };
                if spk.overlaps_write(pk) {
                    return true;
                }
                if is_addr_taken && matches!(spk.base, PlaceBaseKey::Deref(_)) {
                    return sym_may_alias_write_type(
                        s,
                        spk,
                        written_ty,
                        written_may_len,
                        written_may_tag,
                        env,
                    );
                }
                false
            });
        }
        PlaceBaseKey::Deref(id) => {
            let may_alias = env.ptr_local_count > 1 || !env.addr_taken_locals.is_empty();
            state.forget_matching(|s| {
                let Some(spk) = s.place_key() else {
                    return false;
                };
                if spk.overlaps_write(pk) {
                    return true;
                }
                if !may_alias {
                    return false;
                }
                let potential_alias_base = match spk.base {
                    PlaceBaseKey::Deref(other) => other != id,
                    PlaceBaseKey::Local(lid) => env.addr_taken_locals.contains(&MirLocalId(lid)),
                };
                if !potential_alias_base {
                    return false;
                }
                sym_may_alias_write_type(s, spk, written_ty, written_may_len, written_may_tag, env)
            });
        }
    }
}

fn invalidate_elem_write_aliases(state: &mut AbsState, elem_ty: &MirType, env: &FnEnv<'_>) {
    let may_len = type_may_contain_len(elem_ty, env.module);
    let may_tag = type_may_contain_tag(elem_ty, env.module);
    state.forget_matching(|s| {
        let Some(spk) = s.place_key() else {
            return false;
        };
        let is_indirect_or_addr = match spk.base {
            PlaceBaseKey::Deref(_) => true,
            PlaceBaseKey::Local(lid) => env.addr_taken_locals.contains(&MirLocalId(lid)),
        };
        if !is_indirect_or_addr {
            return false;
        }
        sym_may_alias_write_type(s, spk, Some(elem_ty), may_len, may_tag, env)
    });
}

fn sym_may_alias_write_type(
    sym: &Sym,
    spk: &PlaceKey,
    written_ty: Option<&MirType>,
    written_may_len: bool,
    written_may_tag: bool,
    env: &FnEnv<'_>,
) -> bool {
    match sym {
        Sym::Len(_) => written_may_len,
        Sym::Tag(_) | Sym::Payload { .. } => written_may_tag,
        Sym::Place(_) => match (written_ty, env.place_type(spk)) {
            (Some(wt), Some(st)) => types_may_overlap(wt, st, env.module),
            _ => true,
        },
        Sym::EntryParam { .. } | Sym::CallPre { .. } => false,
    }
}

fn resolve_pre_arg(
    snap_idx: usize,
    arg: &Operand,
    is_mut_param: bool,
    fields: &[usize],
    leaf: SymLeaf,
    core: &CoreState,
    env: &FnEnv<'_>,
) -> Option<(Sym, Interval, Option<Sym>, Vec<i128>)> {
    let place_opt = match (is_mut_param, arg) {
        (true, Operand::AddrOf(p)) | (false, Operand::Copy(p)) => Some(p),
        _ => None,
    };

    if let Some(p) = place_opt {
        let base_pk = PlaceKey::from_place(p)?;
        let mut full_pk = base_pk;
        full_pk.fields.extend_from_slice(fields);
        let src_sym = match leaf {
            SymLeaf::Value => Sym::Place(full_pk.clone()),
            SymLeaf::Len => Sym::Len(full_pk.clone()),
            SymLeaf::Tag => Sym::Tag(full_pk.clone()),
        };
        let iv = core.interval_of(&src_sym, env);
        let int_kind = env.sym_int_kind(&src_sym);
        let diseqs: Vec<i128> = core
            .diseqs_const
            .iter()
            .filter_map(|(s, c)| (s == &src_sym).then_some(*c))
            .collect();
        let call_pre = Sym::CallPre {
            idx: snap_idx,
            is_len_or_tag: !matches!(leaf, SymLeaf::Value),
            int_kind,
        };
        return Some((call_pre, iv, Some(src_sym), diseqs));
    }

    if !is_mut_param && fields.is_empty() {
        match (arg, leaf) {
            (Operand::ConstInt(v, k), SymLeaf::Value) => {
                let call_pre = Sym::CallPre {
                    idx: snap_idx,
                    is_len_or_tag: false,
                    int_kind: Some(*k),
                };
                return Some((call_pre, Interval::exact(*v), None, Vec::new()));
            }
            (Operand::ConstString(s), SymLeaf::Len) => {
                let call_pre = Sym::CallPre {
                    idx: snap_idx,
                    is_len_or_tag: true,
                    int_kind: Some(IntKind::Int),
                };
                return Some((
                    call_pre,
                    Interval::exact(i128::try_from(s.len()).unwrap_or(0)),
                    None,
                    Vec::new(),
                ));
            }
            (Operand::ConstRef(cid), _) => {
                if let Some(c) = env.module.consts.get(cid.0) {
                    match (&c.init, leaf) {
                        (MirConstInit::Int(v, k), SymLeaf::Value) => {
                            let call_pre = Sym::CallPre {
                                idx: snap_idx,
                                is_len_or_tag: false,
                                int_kind: Some(*k),
                            };
                            return Some((call_pre, Interval::exact(*v), None, Vec::new()));
                        }
                        (MirConstInit::String(s), SymLeaf::Len) => {
                            let call_pre = Sym::CallPre {
                                idx: snap_idx,
                                is_len_or_tag: true,
                                int_kind: Some(IntKind::Int),
                            };
                            return Some((
                                call_pre,
                                Interval::exact(i128::try_from(s.len()).unwrap_or(0)),
                                None,
                                Vec::new(),
                            ));
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }

    None
}

fn apply_summary_facts_to_core(
    core: &mut CoreState,
    facts: &SummaryFacts,
    sym_map: &BTreeMap<SumSym, Sym>,
    env: &FnEnv<'_>,
) -> bool {
    for (ssum, &iv) in &facts.intervals {
        if let Some(csym) = sym_map.get(ssum)
            && !core.tighten_interval(csym, iv, env)
        {
            return false;
        }
    }
    for ((u, v), &c) in &facts.diffs {
        if let (Some(cu), Some(cv)) = (sym_map.get(u), sym_map.get(v))
            && !core.add_diff(cu.clone(), cv.clone(), c, env)
        {
            return false;
        }
    }
    for (ssum, c) in &facts.diseqs_const {
        if let Some(csym) = sym_map.get(ssum)
            && !core.add_neq_const(csym.clone(), *c, env)
        {
            return false;
        }
    }
    true
}

fn collect_referenced_param_pre(facts: &SummaryFacts, out: &mut BTreeSet<SumSym>) {
    let mut visit = |s: &SumSym| {
        if matches!(s, SumSym::ParamPre { .. }) {
            out.insert(s.clone());
        }
    };
    for s in facts.intervals.keys() {
        visit(s);
    }
    for (u, v) in facts.diffs.keys() {
        visit(u);
        visit(v);
    }
    for (s, _) in &facts.diseqs_const {
        visit(s);
    }
}

fn collect_referenced_param_post(
    facts: &SummaryFacts,
    param_idx: usize,
    out: &mut BTreeSet<SumSym>,
) {
    let mut visit = |s: &SumSym| {
        if matches!(s, SumSym::ParamPost { param_idx: p, .. } if *p == param_idx) {
            out.insert(s.clone());
        }
    };
    for s in facts.intervals.keys() {
        visit(s);
    }
    for (u, v) in facts.diffs.keys() {
        visit(u);
        visit(v);
    }
    for (s, _) in &facts.diseqs_const {
        visit(s);
    }
}

fn collect_referenced_ret(facts: &SummaryFacts, out: &mut BTreeSet<SumSym>) {
    let mut visit = |s: &SumSym| {
        if matches!(s, SumSym::Ret { .. }) {
            out.insert(s.clone());
        }
    };
    for s in facts.intervals.keys() {
        visit(s);
    }
    for (u, v) in facts.diffs.keys() {
        visit(u);
        visit(v);
    }
    for (s, _) in &facts.diseqs_const {
        visit(s);
    }
}

fn collect_referenced_ret_payload(
    facts: &SummaryFacts,
    variant: PayloadVariant,
    out: &mut BTreeSet<SumSym>,
) {
    let mut visit = |s: &SumSym| {
        if matches!(s, SumSym::RetPayload { variant: v, .. } if *v == variant) {
            out.insert(s.clone());
        }
    };
    for s in facts.intervals.keys() {
        visit(s);
    }
    for (u, v) in facts.diffs.keys() {
        visit(u);
        visit(v);
    }
    for (s, _) in &facts.diseqs_const {
        visit(s);
    }
}
