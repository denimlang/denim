//! Bottom-up Layer 1 summaries for private functions.
//!
//! Computes a deterministic call graph and strongly connected components (SCCs)
//! over MIR functions so callees are analyzed before callers:
//! - Acyclic private functions are analyzed once.
//! - Cyclic SCCs (self-recursion & mutual recursion) run one widening round
//!   followed by a sound inductive post-fixpoint verification pass; if
//!   verification fails, the SCC falls back to `FnSummary::top`.

mod apply;
mod effects;
mod extract;

use std::collections::{BTreeMap, BTreeSet};

use denim_mir::{CallGraphEdges, MirFn, MirModule, MirType};

use crate::domain::{
    Interval, PayloadVariant, SymLeaf, leaf_bounds_for_type, resolve_field_chain,
    resolve_payload_field_type,
};

pub use apply::apply_call_summary;
pub use denim_mir::CallScc;
pub use effects::{build_entry_state, collect_param_needs_for_check, find_mutated_value_params};
pub use extract::extract_fn_summary;

/// Computes direct-call SCCs in reverse topological order via `denim_mir`.
#[must_use]
pub fn compute_call_sccs(functions: &[MirFn]) -> Vec<CallScc> {
    denim_mir::compute_call_sccs(functions, CallGraphEdges::DirectCalls)
}

/// Maximum number of relational difference edges kept in a single `SummaryFacts`.
const MAX_SUMMARY_DIFFS: usize = 512;

/// Maximum number of entry parameter leaf snapshots created per function.
const MAX_ENTRY_SNAPSHOTS: usize = 32;

/// Maximum struct field nesting depth tracked in summaries.
const MAX_SUMMARY_FIELD_DEPTH: usize = 2;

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

    pub(super) fn record_field(&mut self, path: Vec<usize>) {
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

    pub(super) fn record_elem_write(
        &mut self,
        elem_ty: MirType,
        _prefix_fields: &[usize],
        _module: &MirModule,
    ) {
        // Writing an element (`out[i] = v`) never changes the container's own `.len` or tag.
        match self {
            Self::Full => {}
            Self::Unchanged => {
                *self = Self::Partial {
                    written_fields: BTreeSet::new(),
                    len_or_tag_written: false,
                    elem_written_types: vec![elem_ty],
                };
            }
            Self::Partial {
                elem_written_types, ..
            } => {
                if !elem_written_types.contains(&elem_ty) {
                    elem_written_types.push(elem_ty);
                }
            }
        }
    }

    pub(super) fn compose_with_prefix(&self, prefix: &[usize]) -> Self {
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
    /// Weighted linear bounds `sum(c_i * s_i) <= rhs`.
    pub lin_bounds: BTreeMap<Vec<(SumSym, i128)>, i128>,
    /// Constant disequalities `u != c`.
    pub diseqs_const: BTreeSet<(SumSym, i128)>,
}

impl SummaryFacts {
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.intervals.is_empty()
            && self.diffs.is_empty()
            && self.lin_bounds.is_empty()
            && self.diseqs_const.is_empty()
    }

    #[must_use]
    pub fn interval_of(&self, sym: &SumSym, func: &MirFn, module: &MirModule) -> Interval {
        self.intervals
            .get(sym)
            .copied()
            .unwrap_or_else(|| sum_sym_type_bounds(sym, func, module))
    }

    #[must_use]
    pub fn diff_bound(
        &self,
        x: &SumSym,
        y: &SumSym,
        func: &MirFn,
        module: &MirModule,
    ) -> Option<i128> {
        if x == y {
            return Some(0);
        }
        let explicit = self.diffs.get(&(x.clone(), y.clone())).copied();
        let ix = self.interval_of(x, func, module);
        let iy = self.interval_of(y, func, module);
        let from_iv = ix.hi.zip(iy.lo).and_then(|(xh, yl)| xh.checked_sub(yl));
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

    pub(super) fn collect_syms(&self, pred: impl Fn(&SumSym) -> bool, out: &mut BTreeSet<SumSym>) {
        for s in self.intervals.keys() {
            if pred(s) {
                out.insert(s.clone());
            }
        }
        for (u, v) in self.diffs.keys() {
            if pred(u) {
                out.insert(u.clone());
            }
            if pred(v) {
                out.insert(v.clone());
            }
        }
        for (s, _) in &self.diseqs_const {
            if pred(s) {
                out.insert(s.clone());
            }
        }
        for terms in self.lin_bounds.keys() {
            for (s, _) in terms {
                if pred(s) {
                    out.insert(s.clone());
                }
            }
        }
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
        for (terms, &ra) in &self.lin_bounds {
            if let Some(&rb) = other.lin_bounds.get(terms) {
                out.lin_bounds.insert(terms.clone(), ra.max(rb));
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
            if let Some(cb) = next.diff_bound(x, y, func, module) {
                if cb <= ca {
                    out.diffs.insert((x.clone(), y.clone()), ca);
                } else if ca < 0 && cb <= 0 {
                    out.diffs.insert((x.clone(), y.clone()), 0);
                }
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
            if_true: combine_opt_facts(&self.if_true, &other.if_true, |a, b| {
                a.join(b, func, module)
            }),
            if_false: combine_opt_facts(&self.if_false, &other.if_false, |a, b| {
                a.join(b, func, module)
            }),
        }
    }

    #[must_use]
    pub fn widen(&self, next: &Self, func: &MirFn, module: &MirModule) -> Self {
        Self {
            if_true: combine_opt_facts(&self.if_true, &next.if_true, |a, b| {
                a.widen(b, func, module)
            }),
            if_false: combine_opt_facts(&self.if_false, &next.if_false, |a, b| {
                a.widen(b, func, module)
            }),
        }
    }

    #[must_use]
    pub fn is_subset_of(&self, other: &Self, func: &MirFn, module: &MirModule) -> bool {
        opt_facts_subset(&self.if_true, &other.if_true, func, module)
            && opt_facts_subset(&self.if_false, &other.if_false, func, module)
    }
}

fn combine_opt_facts(
    a: &Option<SummaryFacts>,
    b: &Option<SummaryFacts>,
    combine: impl Fn(&SummaryFacts, &SummaryFacts) -> SummaryFacts,
) -> Option<SummaryFacts> {
    match (a, b) {
        (None, x) | (x, None) => x.clone(),
        (Some(fa), Some(fb)) => Some(combine(fa, fb)),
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
    LowerBound {
        sym: SumSym,
        min: i128,
    },
    UpperBound {
        sym: SumSym,
        max: i128,
    },
    Diff {
        lhs: SumSym,
        rhs: SumSym,
        bound: i128,
    },
    NonZero {
        sym: SumSym,
    },
}

/// An inferred parameter need paired with the check location it came from.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InferredNeed {
    pub need: ParamNeed,
    pub span: denim_mir::Span,
    pub line: u32,
    pub rule_msg: Option<String>,
    pub rule_span: Option<denim_mir::Span>,
    /// Original callee and inferred flag preserved when lifting a `CallerReq` through a
    /// synthetic `__eq_*` helper so diagnostics cite the user's `fn ==` and source line.
    pub origin_callee: Option<denim_sema::FnId>,
    pub origin_inferred: bool,
}

/// Layer 1 summary of a reachable returning function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReachableSummary {
    pub param_is_mut: Vec<bool>,
    pub mut_writes: Vec<ParamWriteEffect>,
    pub post_facts: SummaryFacts,
    pub ret_variants: BTreeMap<PayloadVariant, VariantSummary>,
    pub ret_bool: Option<BoolSummary>,
    pub needs: Vec<InferredNeed>,
    pub const_specs: BTreeMap<Vec<(usize, i128)>, FnSummary>,
    /// Certified guarded shrink postconditions: `(param_idx, fields, leaf)` meaning
    /// `ParamPre(param_idx, fields, leaf) >= 1 => ParamPost(param_idx, fields, leaf) <= ParamPre(...) - 1`.
    pub guarded_shrinks: BTreeSet<(usize, Vec<usize>, SymLeaf)>,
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
            needs: Vec::new(),
            const_specs: BTreeMap::new(),
            guarded_shrinks: BTreeSet::new(),
        }))
    }

    #[must_use]
    pub fn join(&self, other: &Self, func: &MirFn, module: &MirModule) -> Self {
        self.combine(
            other,
            |fa, fb| fa.join(fb, func, module),
            |ba, bb| ba.join(bb, func, module),
        )
    }

    #[must_use]
    pub fn widen(&self, next: &Self, func: &MirFn, module: &MirModule) -> Self {
        let mut out = self.combine(
            next,
            |fa, fb| fa.widen(fb, func, module),
            |ba, bb| ba.widen(bb, func, module),
        );
        if let (Self::Reachable(a), Self::Reachable(b), Self::Reachable(res)) =
            (self, next, &mut out)
        {
            for ((x, y), &cb) in &b.post_facts.diffs {
                if cb > 0 {
                    continue;
                }
                let is_newly_written_pair = matches!(
                    (x, y),
                    (
                        SumSym::ParamPre {
                            param_idx: pa,
                            fields: fa,
                            leaf: la,
                        },
                        SumSym::ParamPost {
                            param_idx: pb,
                            fields: fb,
                            leaf: lb,
                        },
                    ) | (
                        SumSym::ParamPost {
                            param_idx: pa,
                            fields: fa,
                            leaf: la,
                        },
                        SumSym::ParamPre {
                            param_idx: pb,
                            fields: fb,
                            leaf: lb,
                        },
                    ) if pa == pb
                        && fa == fb
                        && la == lb
                        && a.mut_writes.get(*pa) == Some(&ParamWriteEffect::Unchanged)
                        && b.mut_writes.get(*pa) != Some(&ParamWriteEffect::Unchanged)
                );
                if is_newly_written_pair {
                    res.post_facts
                        .diffs
                        .entry((x.clone(), y.clone()))
                        .and_modify(|cur| *cur = (*cur).min(0))
                        .or_insert(0);
                }
            }
        }
        out
    }

    fn combine(
        &self,
        other: &Self,
        combine_facts: impl Fn(&SummaryFacts, &SummaryFacts) -> SummaryFacts,
        combine_bool: impl Fn(&BoolSummary, &BoolSummary) -> BoolSummary,
    ) -> Self {
        match (self, other) {
            (Self::Bottom, x) | (x, Self::Bottom) => x.clone(),
            (Self::Reachable(a), Self::Reachable(b)) => {
                let mut_writes = a
                    .mut_writes
                    .iter()
                    .zip(&b.mut_writes)
                    .map(|(ea, eb)| ea.join(eb))
                    .collect();
                let post_facts = combine_facts(&a.post_facts, &b.post_facts);
                let ret_variants =
                    combine_ret_variants(&a.ret_variants, &b.ret_variants, combine_facts);
                let ret_bool = match (&a.ret_bool, &b.ret_bool) {
                    (Some(ba), Some(bb)) => Some(combine_bool(ba, bb)),
                    _ => None,
                };
                let mut needs = a.needs.clone();
                for item in &b.needs {
                    if !needs.iter().any(|e| e.need == item.need) {
                        needs.push(item.clone());
                    }
                }
                Self::Reachable(Box::new(ReachableSummary {
                    param_is_mut: a.param_is_mut.clone(),
                    mut_writes,
                    post_facts,
                    ret_variants,
                    ret_bool,
                    needs,
                    const_specs: BTreeMap::new(),
                    guarded_shrinks: BTreeSet::new(),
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

fn combine_ret_variants(
    a: &BTreeMap<PayloadVariant, VariantSummary>,
    b: &BTreeMap<PayloadVariant, VariantSummary>,
    combine: impl Fn(&SummaryFacts, &SummaryFacts) -> SummaryFacts,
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
                let merged = combine(fa, fb);
                if !merged.is_empty() {
                    out.insert(v, VariantSummary::Reachable(merged));
                }
            }
            // Either side missing => Top (omitted).
            _ => {}
        }
    }
    out
}

pub(super) fn sum_sym_mir_type<'a>(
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
        } => resolve_payload_field_type(&func.return_type, *variant, *field_idx, subfields, module),
    }
}

const fn sum_sym_leaf(sym: &SumSym) -> SymLeaf {
    match sym {
        SumSym::ParamPre { leaf, .. }
        | SumSym::ParamPost { leaf, .. }
        | SumSym::Ret { leaf, .. }
        | SumSym::RetPayload { leaf, .. } => *leaf,
    }
}

pub(super) fn sum_sym_type_bounds(sym: &SumSym, func: &MirFn, module: &MirModule) -> Interval {
    leaf_bounds_for_type(sum_sym_mir_type(sym, func, module), sum_sym_leaf(sym))
}

/// Collects trackable scalar/len/tag leaves of `ty` up to `MAX_SUMMARY_FIELD_DEPTH`.
pub(super) fn collect_type_leaves(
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
        MirType::View { .. } | MirType::List { .. } | MirType::String | MirType::Array { .. } => {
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
