//! Core relational numeric abstract state (`CoreState`) and provenance metadata.

use std::collections::{BTreeMap, BTreeSet};

use super::{ExprDef, FnEnv, Interval, Sym};

/// Number of difference bounds per `CoreState` past which `add_diff` stores only the new
/// edges that start at its `x` or end at its `y`, to limit compile time on huge functions.
/// Dropping transitive edges is always sound (enlarges the over-approximation).
pub(super) const MAX_DIFFS: usize = 2048;

/// Maximum number of `x != c` facts kept per `CoreState` (excluding `0` and `-1`,
/// which are always kept for division checks). Prevents quadratic blowup on large
/// `switch` chains; dropping extra disequalities is always sound.
const MAX_DISEQS_CONST: usize = 32;

/// Provenance metadata recording which 1-based source line established each fact.
/// Kept boxed so `CoreState` / `AbsState` stay compact; ignored by `PartialEq` and lattice ops.
#[derive(Debug, Clone, Default)]
pub struct Provenance {
    /// Current 1-based source line being transferred (`0` = implicit/unknown).
    pub cur_line: u32,
    /// Source line where each symbol's lower bound was last tightened.
    pub lo_line: BTreeMap<Sym, u32>,
    /// Source line where each symbol's upper bound was last tightened.
    pub hi_line: BTreeMap<Sym, u32>,
    /// Source line where each difference bound `x - y <= c` was established.
    pub diff_line: BTreeMap<(Sym, Sym), u32>,
    /// Source line where each constant disequality `x != c` was established.
    pub diseq_const_line: BTreeMap<(Sym, i128), u32>,
    /// Source line where each symbolic disequality `x != y` was established.
    pub diseq_sym_line: BTreeMap<(Sym, Sym), u32>,
}

/// Core relational numeric abstract state (always represents a non-empty set of states;
/// unreachability / Bottom is represented by `Option<CoreState>::None`).
#[derive(Debug, Clone, Default)]
pub struct CoreState {
    /// Tightened intervals per symbol (only stored when tighter than `sym_type_bounds`).
    pub intervals: BTreeMap<Sym, Interval>,
    /// Closed upper bounds `x - y <= c` (i.e., `x <= y + c`) for `x != y`.
    pub diffs: BTreeMap<(Sym, Sym), i128>,
    /// Known disequalities `x != c`.
    pub diseqs_const: BTreeSet<(Sym, i128)>,
    /// Known disequalities `x != y` (stored canonically with `x < y`).
    pub diseqs_sym: BTreeSet<(Sym, Sym)>,
    /// Lightweight symbolic expression definitions for midpoint/difference reasoning.
    pub expr_defs: BTreeMap<Sym, ExprDef>,
    /// Upper bounds `a + b - c <= bound` (with `a <= b`), preserved across dead-temp pruning
    /// for subtraction guards such as `if n > out.len - start`.
    pub sum_bounds: BTreeMap<(Sym, Sym, Sym), i128>,
    /// Product bounds preserved across dead-temp pruning:
    /// `(a, b, c, false) -> bound` means `a * b - c <= bound` (or `a * b <= bound` if `c` is `None`);
    /// `(a, b, c, true) -> bound` means `c - a * b <= bound` (or `-a * b <= bound` if `c` is `None`).
    pub prod_bounds: BTreeMap<(Sym, Sym, Option<Sym>, bool), i128>,
    /// Compact sparse linear bounds `sum(c_i * s_i) <= rhs` (sorted by `Sym`, non-zero `c_i`,
    /// at most 5 terms), used for loop-stepped counters and additive growth.
    pub lin_bounds: BTreeMap<Vec<(Sym, i128)>, i128>,
    /// Monotone prefix-guarded bounds `(guard_sym, k, target_sym) -> iv` meaning
    /// `guard_sym <= k ==> target_sym in iv`, emitted by small fixed-pass loop unrolling.
    pub prefix_bounds: BTreeMap<(Sym, i128, Sym), Interval>,
    /// Boxed provenance metadata (ignored by `PartialEq` / lattice ordering).
    pub prov: Box<Provenance>,
}

impl PartialEq for CoreState {
    fn eq(&self, other: &Self) -> bool {
        self.intervals == other.intervals
            && self.diffs == other.diffs
            && self.diseqs_const == other.diseqs_const
            && self.diseqs_sym == other.diseqs_sym
            && self.expr_defs == other.expr_defs
            && self.sum_bounds == other.sum_bounds
            && self.prod_bounds == other.prod_bounds
            && self.lin_bounds == other.lin_bounds
            && self.prefix_bounds == other.prefix_bounds
    }
}

impl Eq for CoreState {}

const fn non_zero_line(line: u32) -> Option<u32> {
    if line != 0 { Some(line) } else { None }
}

pub(super) fn merge_lines(a: Option<u32>, b: Option<u32>) -> Option<u32> {
    match (a, b) {
        (Some(la), Some(lb)) if la == lb => Some(la),
        (Some(la), Some(lb)) => Some(la.min(lb)),
        _ => None,
    }
}

pub(super) fn ordered_pair(a: Sym, b: Sym) -> (Sym, Sym) {
    if a <= b { (a, b) } else { (b, a) }
}

impl CoreState {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    #[must_use]
    pub fn interval_of(&self, sym: &Sym, env: &FnEnv<'_>) -> Interval {
        self.intervals
            .get(sym)
            .copied()
            .unwrap_or_else(|| env.sym_type_bounds(sym))
    }

    /// Returns an upper bound `c` such that `x - y <= c` holds in `self`, using both
    /// explicit `diffs` and interval endpoints.
    #[must_use]
    pub fn diff_bound(&self, x: &Sym, y: &Sym, env: &FnEnv<'_>) -> Option<i128> {
        if x == y {
            return Some(0);
        }
        self.diff_bound_for_key(&(x.clone(), y.clone()), env)
    }

    /// [`Self::diff_bound`] for callers that already hold the `(x, y)` key with `x != y`.
    pub(super) fn diff_bound_for_key(&self, key: &(Sym, Sym), env: &FnEnv<'_>) -> Option<i128> {
        let (x, y) = key;
        let explicit = self.diffs.get(key).copied();
        let ix = self.interval_of(x, env);
        let iy = self.interval_of(y, env);
        let from_iv = ix.hi.zip(iy.lo).and_then(|(xh, yl)| xh.checked_sub(yl));
        match (explicit, from_iv) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (Some(a), None) | (None, Some(a)) => Some(a),
            (None, None) => None,
        }
    }

    /// Returns true iff `self` proves `x != c`.
    #[must_use]
    pub fn knows_neq_const(&self, x: &Sym, c: i128, env: &FnEnv<'_>) -> bool {
        if !self.interval_of(x, env).contains(c) {
            return true;
        }
        self.diseqs_const.contains(&(x.clone(), c))
    }

    /// Returns true iff `self` proves `x != y`.
    #[must_use]
    pub fn knows_neq_sym(&self, x: &Sym, y: &Sym, env: &FnEnv<'_>) -> bool {
        if x == y {
            return false;
        }
        if self.diff_bound(x, y, env).is_some_and(|c| c <= -1)
            || self.diff_bound(y, x, env).is_some_and(|c| c <= -1)
        {
            return true;
        }
        self.diseqs_sym
            .contains(&ordered_pair(x.clone(), y.clone()))
    }

    /// Tightens `sym`'s interval by intersecting with `iv`, propagating along `diffs`.
    /// Returns `false` if the state becomes contradictory (`Bottom`).
    pub fn tighten_interval(&mut self, sym: &Sym, iv: Interval, env: &FnEnv<'_>) -> bool {
        let mut worklist = vec![(sym.clone(), iv)];
        let max_steps = self.diffs.len().saturating_mul(2) + 32;
        let mut steps = 0usize;

        while let Some((cur_sym, req_iv)) = worklist.pop() {
            steps += 1;
            if steps > max_steps {
                break;
            }
            let type_b = env.sym_type_bounds(&cur_sym);
            let old = self.interval_of(&cur_sym, env);
            let Some(next) = old
                .intersect(req_iv)
                .and_then(|v| v.intersect(type_b))
                .and_then(|v| self.trim_diseq_endpoints(&cur_sym, v))
            else {
                return false;
            };
            if next == old {
                continue;
            }
            self.record_interval(&cur_sym, old, next, type_b);
            self.enqueue_diff_propagations(&cur_sym, next, &mut worklist);
        }
        true
    }

    fn trim_diseq_endpoints(&self, sym: &Sym, mut iv: Interval) -> Option<Interval> {
        loop {
            let mut tightened = false;
            if let Some(lo) = iv.lo
                && self.diseqs_const.contains(&(sym.clone(), lo))
            {
                let new_lo = lo.checked_add(1)?;
                iv = iv.intersect(Interval::at_least(new_lo))?;
                tightened = true;
            }
            if let Some(hi) = iv.hi
                && self.diseqs_const.contains(&(sym.clone(), hi))
            {
                let new_hi = hi.checked_sub(1)?;
                iv = iv.intersect(Interval::at_most(new_hi))?;
                tightened = true;
            }
            if !tightened {
                return Some(iv);
            }
        }
    }

    fn record_interval(&mut self, sym: &Sym, old: Interval, next: Interval, type_b: Interval) {
        if self.prov.cur_line != 0 {
            if next.lo != old.lo && next.lo != type_b.lo {
                self.prov.lo_line.insert(sym.clone(), self.prov.cur_line);
            }
            if next.hi != old.hi && next.hi != type_b.hi {
                self.prov.hi_line.insert(sym.clone(), self.prov.cur_line);
            }
        }
        if next == type_b {
            self.intervals.remove(sym);
            self.prov.lo_line.remove(sym);
            self.prov.hi_line.remove(sym);
        } else {
            self.intervals.insert(sym.clone(), next);
        }
    }

    fn enqueue_diff_propagations(
        &self,
        cur_sym: &Sym,
        next: Interval,
        worklist: &mut Vec<(Sym, Interval)>,
    ) {
        // (cur_sym, v) <= c  =>  v >= cur_sym - c >= next.lo - c
        // (u, cur_sym) <= c  =>  u <= cur_sym + c <= next.hi + c
        for ((u, v), &c) in &self.diffs {
            if u == cur_sym
                && let Some(lo) = next.lo
                && let Some(v_lo) = lo.checked_sub(c)
            {
                worklist.push((v.clone(), Interval::at_least(v_lo)));
            }
            if v == cur_sym
                && let Some(hi) = next.hi
                && let Some(u_hi) = hi.checked_add(c)
            {
                worklist.push((u.clone(), Interval::at_most(u_hi)));
            }
        }
    }

    /// Adds the constraint `x - y <= c` (i.e., `x <= y + c`) and maintains transitive closure.
    /// Returns `false` if the state becomes contradictory (`Bottom`).
    pub fn add_diff(&mut self, x: Sym, y: Sym, mut c: i128, env: &FnEnv<'_>) -> bool {
        if x == y {
            return c >= 0;
        }
        if c == 0
            && self
                .diseqs_sym
                .contains(&ordered_pair(x.clone(), y.clone()))
        {
            c = -1;
        }
        if let Some(&old) = self.diffs.get(&(x.clone(), y.clone()))
            && old <= c
        {
            return true;
        }
        if self.diff_contradicts_reverse(&x, &y, c) {
            return false;
        }
        let Some(new_edges) = self.build_transitive_diff_edges(&x, &y, c) else {
            return false;
        };
        self.apply_diff_edges(&x, &y, new_edges, env)
    }

    fn diff_contradicts_reverse(&self, u: &Sym, v: &Sym, w: i128) -> bool {
        let Some(&rev) = self.diffs.get(&(v.clone(), u.clone())) else {
            return false;
        };
        if w.checked_add(rev).is_some_and(|sum| sum < 0) {
            return true;
        }
        w == 0
            && rev == 0
            && self
                .diseqs_sym
                .contains(&ordered_pair(u.clone(), v.clone()))
    }

    fn build_transitive_diff_edges(
        &self,
        x: &Sym,
        y: &Sym,
        c: i128,
    ) -> Option<Vec<(Sym, Sym, i128, u32)>> {
        let mut incoming: Vec<(Sym, i128, u32)> = Vec::new();
        let mut outgoing: Vec<(Sym, i128, u32)> = Vec::new();
        let line_of = |key: &(Sym, Sym)| self.prov.diff_line.get(key).copied().unwrap_or(0);
        for (key, &w) in &self.diffs {
            let (u, v) = key;
            if v == x && u != y {
                incoming.push((u.clone(), w, line_of(key)));
            }
            if u == y && v != x {
                outgoing.push((v.clone(), w, line_of(key)));
            }
        }

        let cur_l = self.prov.cur_line;
        let mut new_edges: Vec<(Sym, Sym, i128, u32)> = Vec::with_capacity(
            1 + incoming.len()
                + outgoing.len()
                + incoming.len().saturating_mul(outgoing.len()).min(64),
        );
        new_edges.push((x.clone(), y.clone(), c, cur_l));
        for &(ref u, c1, l1) in &incoming {
            if let Some(w) = c1.checked_add(c) {
                let edge_l = if c == 0 && l1 != 0 { l1 } else { cur_l };
                new_edges.push((u.clone(), y.clone(), w, edge_l));
            }
        }
        for &(ref v, c2, l2) in &outgoing {
            if let Some(w) = c.checked_add(c2) {
                let edge_l = if c == 0 && l2 != 0 { l2 } else { cur_l };
                new_edges.push((x.clone(), v.clone(), w, edge_l));
            }
        }
        for &(ref u, c1, l1) in &incoming {
            for &(ref v, c2, l2) in &outgoing {
                if let Some(w) = c1.checked_add(c).and_then(|s| s.checked_add(c2)) {
                    if u == v {
                        if w < 0 {
                            return None;
                        }
                    } else {
                        let edge_l = if c == 0 && l1 != 0 && l2 == 0 {
                            l1
                        } else if c == 0 && l2 != 0 && l1 == 0 {
                            l2
                        } else {
                            cur_l
                        };
                        new_edges.push((u.clone(), v.clone(), w, edge_l));
                    }
                }
            }
        }
        Some(new_edges)
    }

    /// Whether further ordering facts are dropped from here on.
    pub(crate) fn at_fact_limit(&self) -> bool {
        self.diffs.len() >= MAX_DIFFS
    }

    fn apply_diff_edges(
        &mut self,
        x: &Sym,
        y: &Sym,
        new_edges: Vec<(Sym, Sym, i128, u32)>,
        env: &FnEnv<'_>,
    ) -> bool {
        let mut interval_updates: Vec<(Sym, Interval)> = Vec::new();
        for (u, v, mut w, edge_l) in new_edges {
            if u == v {
                if w < 0 {
                    return false;
                }
                continue;
            }
            if w == 0
                && self
                    .diseqs_sym
                    .contains(&ordered_pair(u.clone(), v.clone()))
            {
                w = -1;
            }
            if self.diff_contradicts_reverse(&u, &v, w) {
                return false;
            }
            let key = (u.clone(), v.clone());
            let should_insert = match self.diffs.get(&key) {
                Some(&old) => w < old,
                // Past the limit, `x <= v` and `u <= y` are still kept: `i < t` with
                // `t <= xs.len` must give `i < xs.len`, and a dropped edge never comes back
                // once the temporary `t` is forgotten.
                None => self.diffs.len() < MAX_DIFFS || &u == x || &v == y,
            };
            if should_insert {
                if edge_l != 0 {
                    self.prov.diff_line.insert(key.clone(), edge_l);
                }
                self.diffs.insert(key, w);
                let iu = self.interval_of(&u, env);
                let iv = self.interval_of(&v, env);
                if let Some(v_hi) = iv.hi
                    && let Some(u_hi) = v_hi.checked_add(w)
                {
                    interval_updates.push((u.clone(), Interval::at_most(u_hi)));
                }
                if let Some(u_lo) = iu.lo
                    && let Some(v_lo) = u_lo.checked_sub(w)
                {
                    interval_updates.push((v.clone(), Interval::at_least(v_lo)));
                }
            }
        }

        for (sym, iv) in interval_updates {
            if !self.tighten_interval(&sym, iv, env) {
                return false;
            }
        }
        true
    }

    /// Adds `x == y + c` (i.e., `x - y <= c` and `y - x <= -c`).
    pub fn add_eq_offset(&mut self, x: Sym, y: Sym, c: i128, env: &FnEnv<'_>) -> bool {
        if !self.add_diff(x.clone(), y.clone(), c, env) {
            return false;
        }
        if let Some(neg_c) = c.checked_neg()
            && !self.add_diff(y, x, neg_c, env)
        {
            return false;
        }
        true
    }

    /// Adds `sym != c`. Returns `false` if contradictory.
    pub fn add_neq_const(&mut self, sym: Sym, c: i128, env: &FnEnv<'_>) -> bool {
        let iv = self.interval_of(&sym, env);
        if iv.as_exact() == Some(c) {
            return false;
        }
        if !iv.contains(c) {
            return true;
        }
        let store_diseq = c == 0 || c == -1 || self.diseqs_const.len() < MAX_DISEQS_CONST;
        if store_diseq && self.diseqs_const.insert((sym.clone(), c)) && self.prov.cur_line != 0 {
            self.prov
                .diseq_const_line
                .insert((sym.clone(), c), self.prov.cur_line);
        }
        if !self.tighten_after_const_diseq(&sym, iv, c, env) {
            return false;
        }
        // Also propagate to symbols known equal to `sym` (`u == sym`).
        let equals: Vec<Sym> = self
            .diffs
            .iter()
            .filter_map(|((u, v), &w)| {
                if v == &sym && w == 0 && self.diffs.get(&(sym.clone(), u.clone())) == Some(&0) {
                    Some(u.clone())
                } else {
                    None
                }
            })
            .collect();
        for u in equals {
            let store_u = c == 0 || c == -1 || self.diseqs_const.len() < MAX_DISEQS_CONST;
            if store_u && self.diseqs_const.insert((u.clone(), c)) && self.prov.cur_line != 0 {
                self.prov
                    .diseq_const_line
                    .insert((u.clone(), c), self.prov.cur_line);
            }
            let uiv = self.interval_of(&u, env);
            if !self.tighten_after_const_diseq(&u, uiv, c, env) {
                return false;
            }
        }
        true
    }

    fn tighten_after_const_diseq(
        &mut self,
        sym: &Sym,
        iv: Interval,
        c: i128,
        env: &FnEnv<'_>,
    ) -> bool {
        if iv.as_exact() == Some(c) {
            return false;
        }
        if iv.lo == Some(c) {
            let Some(new_lo) = c.checked_add(1) else {
                return false;
            };
            if !self.tighten_interval(sym, Interval::at_least(new_lo), env) {
                return false;
            }
        }
        if iv.hi == Some(c) {
            let Some(new_hi) = c.checked_sub(1) else {
                return false;
            };
            if !self.tighten_interval(sym, Interval::at_most(new_hi), env) {
                return false;
            }
        }
        true
    }

    /// Adds `x != y`. Returns `false` if contradictory.
    pub fn add_neq_sym(&mut self, x: Sym, y: Sym, env: &FnEnv<'_>) -> bool {
        if x == y {
            return false;
        }
        let xy_le = self.diff_bound(&x, &y, env).is_some_and(|c| c <= 0);
        let yx_le = self.diff_bound(&y, &x, env).is_some_and(|c| c <= 0);
        if xy_le && yx_le {
            return false;
        }
        let pair = ordered_pair(x.clone(), y.clone());
        if self.diseqs_sym.insert(pair.clone()) && self.prov.cur_line != 0 {
            self.prov.diseq_sym_line.insert(pair, self.prov.cur_line);
        }
        if xy_le {
            return self.add_diff(x, y, -1, env);
        }
        if yx_le {
            return self.add_diff(y, x, -1, env);
        }
        if let Some(c) = self.interval_of(&y, env).as_exact() {
            return self.add_neq_const(x, c, env);
        }
        if let Some(c) = self.interval_of(&x, env).as_exact() {
            return self.add_neq_const(y, c, env);
        }
        true
    }

    /// Records `a + b - c <= bound` (with `a <= b`), keeping the tighter bound.
    pub fn add_sum_bound(&mut self, a: Sym, b: Sym, c: Sym, bound: i128) {
        if self.sum_bounds.len() >= 128 {
            return;
        }
        let (x, y) = ordered_pair(a, b);
        self.sum_bounds
            .entry((x, y, c))
            .and_modify(|cur| *cur = (*cur).min(bound))
            .or_insert(bound);
    }

    /// Records `a * b - c <= bound` (with `a <= b`), keeping the tighter bound.
    pub fn add_prod_bound(&mut self, a: Sym, b: Sym, c: Sym, bound: i128) {
        self.add_prod_limit_bound(a, b, Some(c), false, bound);
    }

    /// Records a product upper (`is_lower == false`) or lower (`is_lower == true`) bound.
    pub fn add_prod_limit_bound(
        &mut self,
        a: Sym,
        b: Sym,
        c: Option<Sym>,
        is_lower: bool,
        bound: i128,
    ) {
        if self.prod_bounds.len() >= 128 {
            return;
        }
        let (x, y) = ordered_pair(a, b);
        self.prod_bounds
            .entry((x, y, c, is_lower))
            .and_modify(|cur| *cur = (*cur).min(bound))
            .or_insert(bound);
    }

    /// Canonicalizes and records a sparse linear bound `sum(c_i * s_i) <= rhs`.
    pub fn add_lin_bound(&mut self, terms: Vec<(Sym, i128)>, rhs: i128) {
        if self.lin_bounds.len() >= 64 {
            return;
        }
        let mut merged: BTreeMap<Sym, i128> = BTreeMap::new();
        for (s, c) in terms {
            if c == 0 {
                continue;
            }
            let Some(next) = merged.get(&s).copied().unwrap_or(0).checked_add(c) else {
                return;
            };
            if next == 0 {
                merged.remove(&s);
            } else {
                merged.insert(s, next);
            }
        }
        if merged.is_empty() || merged.len() > 5 {
            return;
        }
        let key: Vec<(Sym, i128)> = merged.into_iter().collect();
        self.lin_bounds
            .entry(key)
            .and_modify(|cur| *cur = (*cur).min(rhs))
            .or_insert(rhs);
    }

    /// Shifts every `lin_bound` mentioning `sym` across `sym = sym + delta` where `delta in iv`.
    #[must_use]
    pub fn shifted_lin_bounds_for_add(
        &self,
        sym: &Sym,
        delta_iv: Interval,
    ) -> Vec<(Vec<(Sym, i128)>, i128)> {
        let mut out = Vec::new();
        for (terms, &rhs) in &self.lin_bounds {
            let Some(&(_, coeff)) = terms.iter().find(|(s, _)| s == sym) else {
                continue;
            };
            let delta = if coeff > 0 { delta_iv.hi } else { delta_iv.lo };
            if let Some(d) = delta
                && let Some(shift) = coeff.checked_mul(d)
                && let Some(new_rhs) = rhs.checked_add(shift)
            {
                out.push((terms.clone(), new_rhs));
            }
        }
        out
    }

    /// Returns `Some(bound)` if `self` implies `sum(c_i * s_i) <= bound` either directly in
    /// `lin_bounds` or via `sum_bounds`, `intervals`, and `diffs` (used on loop entry joins
    /// and post-fixpoint checks).
    #[must_use]
    pub fn implied_lin_bound(&self, terms: &[(Sym, i128)], env: &FnEnv<'_>) -> Option<i128> {
        let mut best = self.lin_bounds.get(terms).copied();
        let mut consider = |v: i128| {
            best = Some(best.map_or(v, |b| b.min(v)));
        };

        // 1. Two-term bounds: direct interval sum `c1*s1 + c2*s2 <= hi(c1*s1) + hi(c2*s2)`.
        if let [(s1, c1), (s2, c2)] = terms {
            let term_hi = |s: &Sym, c: i128| -> Option<i128> {
                let iv = self.interval_of(s, env);
                if c > 0 {
                    iv.hi.and_then(|h| c.checked_mul(h))
                } else {
                    iv.lo.and_then(|l| c.checked_mul(l))
                }
            };
            if let (Some(u1), Some(u2)) = (term_hi(s1, *c1), term_hi(s2, *c2))
                && let Some(rhs) = u1.checked_add(u2)
            {
                consider(rhs);
            }
        }

        // 2. Three-term scaled growth: `±x - C*k + C*k0 <= rhs` when `k - k0 <= d` (e.g. `k == k0`).
        if let [(s1, c1), (s2, c2), (s3, c3)] = terms {
            let triples = [
                (s1, *c1, s2, *c2, s3, *c3),
                (s2, *c2, s1, *c1, s3, *c3),
                (s3, *c3, s1, *c1, s2, *c2),
            ];
            for (x, cx, y, cy, z, cz) in triples {
                if cx.abs() != 1 || cy == 0 || cy != -cz {
                    continue;
                }
                let (pos, neg, scale) = if cy > 0 { (y, z, cy) } else { (z, y, cz) };
                if let Some(d) = self.diff_bound(pos, neg, env)
                    && let Some(prod) = scale.checked_mul(d)
                {
                    let xiv = self.interval_of(x, env);
                    let x_bound = if cx == 1 {
                        xiv.hi
                    } else {
                        xiv.lo.and_then(i128::checked_neg)
                    };
                    if let Some(xb) = x_bound
                        && let Some(rhs) = xb.checked_add(prod)
                    {
                        consider(rhs);
                    }
                }
            }
        }

        // 3 & 4. Four/five-term counter bounds derived from `sum_bounds`.
        if matches!(terms.len(), 4 | 5)
            && let Some(cb) = self.implied_lin_bound_counter(terms, env)
        {
            consider(cb);
        }

        best
    }

    fn implied_lin_bound_counter(&self, terms: &[(Sym, i128)], env: &FnEnv<'_>) -> Option<i128> {
        let mut best: Option<i128> = None;
        let mut consider = |v: i128| {
            best = Some(best.map_or(v, |b| b.min(v)));
        };
        let mut pos = Vec::with_capacity(3);
        let mut neg = Vec::with_capacity(2);
        for (s, c) in terms {
            match *c {
                1 => pos.push(s),
                -1 => neg.push(s),
                _ => return None,
            }
        }
        if pos.len() == 2 && neg.len() == 2 {
            let (p0, p1) = ordered_pair(pos[0].clone(), pos[1].clone());
            for (k, c) in [(neg[0], neg[1]), (neg[1], neg[0])] {
                if let Some(&sb) = self.sum_bounds.get(&(p0.clone(), p1.clone(), c.clone()))
                    && let Some(k_lo) = self.interval_of(k, env).lo
                    && let Some(rhs) = sb.checked_sub(k_lo)
                {
                    consider(rhs);
                }
            }
        } else if pos.len() == 3 && neg.len() == 2 {
            for (ki, k0) in pos.iter().enumerate() {
                let rest: Vec<&Sym> = pos
                    .iter()
                    .enumerate()
                    .filter(|&(j, _)| j != ki)
                    .map(|(_, s)| *s)
                    .collect();
                let (p0, p1) = ordered_pair(rest[0].clone(), rest[1].clone());
                for (k, c) in [(neg[0], neg[1]), (neg[1], neg[0])] {
                    if let Some(&sb) = self.sum_bounds.get(&(p0.clone(), p1.clone(), c.clone()))
                        && let Some(d) = self.diff_bound(k0, k, env)
                        && let Some(rhs) = sb.checked_add(d)
                    {
                        consider(rhs);
                    }
                }
            }
        }
        best
    }

    /// Projects compact `lin_bounds` into `intervals` and `diffs` using currently known
    /// difference and interval bounds (returns `false` on contradiction).
    pub fn derive_from_lin_bounds(&mut self, env: &FnEnv<'_>) -> bool {
        if self.lin_bounds.is_empty() {
            return true;
        }
        let bounds: Vec<(Vec<(Sym, i128)>, i128)> = self
            .lin_bounds
            .iter()
            .map(|(k, &v)| (k.clone(), v))
            .collect();
        for (terms, rhs) in bounds {
            if !self.project_one_lin_bound(&terms, rhs, env) {
                return false;
            }
        }
        true
    }

    fn project_one_lin_bound(&mut self, terms: &[(Sym, i128)], rhs: i128, env: &FnEnv<'_>) -> bool {
        match terms {
            [(s1, c1), (s2, c2)] => {
                if !self.project_two_term_lin(s1, *c1, s2, *c2, rhs, env) {
                    return false;
                }
                self.project_two_term_lin(s2, *c2, s1, *c1, rhs, env)
            }
            [(s1, c1), (s2, c2), (s3, c3)] => {
                self.project_three_term_lin([(s1, *c1), (s2, *c2), (s3, *c3)], rhs, env)
            }
            [_, _, _, _] => {
                let mut pos = Vec::with_capacity(2);
                let mut neg = Vec::with_capacity(2);
                for (s, c) in terms {
                    match *c {
                        1 => pos.push(s),
                        -1 => neg.push(s),
                        _ => return true,
                    }
                }
                if pos.len() != 2 || neg.len() != 2 {
                    return true;
                }
                let pairs = [
                    (pos[0], neg[0], pos[1], neg[1]),
                    (pos[0], neg[1], pos[1], neg[0]),
                    (pos[1], neg[0], pos[0], neg[1]),
                    (pos[1], neg[1], pos[0], neg[0]),
                ];
                for (p1, n1, p2, n2) in pairs {
                    if let Some(d) = self.diff_bound(n1, p1, env)
                        && let Some(bound) = rhs.checked_add(d)
                        && !self.add_diff(p2.clone(), n2.clone(), bound, env)
                    {
                        return false;
                    }
                }
                true
            }
            _ => true,
        }
    }

    fn project_three_term_lin(
        &mut self,
        terms: [(&Sym, i128); 3],
        rhs: i128,
        env: &FnEnv<'_>,
    ) -> bool {
        let [(s1, c1), (s2, c2), (s3, c3)] = terms;
        let triples = [
            (s1, c1, s2, c2, s3, c3),
            (s2, c2, s1, c1, s3, c3),
            (s3, c3, s1, c1, s2, c2),
        ];
        for (x, cx, y, cy, z, cz) in triples {
            if cx > 1 && cy.abs() == 1 && cy == -cz {
                let (dp, dn) = if cy > 0 { (y, z) } else { (z, y) };
                if let Some(xlo) = self.interval_of(x, env).lo
                    && let Some(prod) = cx.checked_mul(xlo)
                    && let Some(bound) = rhs.checked_sub(prod)
                    && !self.add_diff(dp.clone(), dn.clone(), bound, env)
                {
                    return false;
                }
                if let Some(d) = self.diff_bound(dn, dp, env)
                    && let Some(num) = rhs.checked_add(d)
                    && !self.tighten_interval(x, Interval::at_most(num.div_euclid(cx)), env)
                {
                    return false;
                }
                if let (Some(xlo), Some(dplo)) =
                    (self.interval_of(x, env).lo, self.interval_of(dp, env).lo)
                    && xlo >= 0
                    && let Some(extra) = (cx - 1).checked_mul(xlo)
                    && let Some(bound) = rhs.checked_sub(dplo).and_then(|v| v.checked_sub(extra))
                    && !self.add_diff(x.clone(), dn.clone(), bound, env)
                {
                    return false;
                }
                if let (Some(dplo), Some(dnhi)) =
                    (self.interval_of(dp, env).lo, self.interval_of(dn, env).hi)
                    && let Some(num) = rhs.checked_sub(dplo).and_then(|v| v.checked_add(dnhi))
                    && !self.tighten_interval(x, Interval::at_most(num.div_euclid(cx)), env)
                {
                    return false;
                }
                continue;
            }
            if cx.abs() != 1 || cy == 0 || cy != -cz {
                continue;
            }
            let (pos, neg, scale) = if cy < 0 { (y, z, cz) } else { (z, y, cy) };
            if let Some(d) = self.diff_bound(pos, neg, env)
                && let Some(prod) = scale.checked_mul(d)
                && let Some(bound) = rhs.checked_add(prod)
                && !self.tighten_signed_bound(x, cx, bound, env)
            {
                return false;
            }
            if cy.abs() == 1 {
                let x_iv = self.interval_of(x, env);
                let x_cancel = if cx > 0 {
                    x_iv.lo.and_then(i128::checked_neg)
                } else {
                    x_iv.hi
                };
                if let Some(xb) = x_cancel
                    && let Some(bound) = rhs.checked_add(xb)
                {
                    let (dp, dn) = if cy > 0 { (y, z) } else { (z, y) };
                    if !self.add_diff(dp.clone(), dn.clone(), bound, env) {
                        return false;
                    }
                }
            }
        }
        true
    }

    fn project_two_term_lin(
        &mut self,
        x: &Sym,
        cx: i128,
        y: &Sym,
        cy: i128,
        rhs: i128,
        env: &FnEnv<'_>,
    ) -> bool {
        if cx.abs() != 1 || cy == 0 {
            return true;
        }
        if cx == 1 && cy == -1 && !self.add_diff(x.clone(), y.clone(), rhs, env) {
            return false;
        }
        let yiv = self.interval_of(y, env);
        let y_end = if cy < 0 { yiv.hi } else { yiv.lo };
        if let Some(yv) = y_end
            && let Some(prod) = cy.checked_mul(yv)
            && let Some(bound) = rhs.checked_sub(prod)
        {
            return self.tighten_signed_bound(x, cx, bound, env);
        }
        true
    }

    fn tighten_signed_bound(&mut self, x: &Sym, cx: i128, bound: i128, env: &FnEnv<'_>) -> bool {
        if cx == 1 {
            self.tighten_interval(x, Interval::at_most(bound), env)
        } else if let Some(lo) = bound.checked_neg() {
            self.tighten_interval(x, Interval::at_least(lo), env)
        } else {
            true
        }
    }

    /// Shifts a symbol in place across `sym := sym + delta` where `delta in iv` (for provably
    /// non-wrapping arithmetic when `delta` is not an exact constant, e.g. `code += bit` with
    /// `bit in 0..=1` or `a += u32(data[k])` with `data[k] in 0..=255`).
    pub fn shift_sym_by_interval(&mut self, sym: &Sym, delta_iv: Interval, env: &FnEnv<'_>) {
        self.expr_defs
            .retain(|k, def| k != sym && !def.mentions(&|s| s == sym));
        self.sum_bounds
            .retain(|(a, b, c), _| a != sym && b != sym && c != sym);
        self.prod_bounds
            .retain(|(a, b, c, _), _| a != sym && b != sym && c.as_ref() != Some(sym));
        self.prefix_bounds
            .retain(|(g, _, t), _| g != sym && t != sym);

        let old_lins = std::mem::take(&mut self.lin_bounds);
        for (terms, rhs) in old_lins {
            if let Some(&(_, coeff)) = terms.iter().find(|(s, _)| s == sym) {
                let d = if coeff > 0 { delta_iv.hi } else { delta_iv.lo };
                if let Some(dv) = d
                    && let Some(shift) = coeff.checked_mul(dv)
                    && let Some(new_rhs) = rhs.checked_add(shift)
                {
                    self.lin_bounds.insert(terms, new_rhs);
                }
            } else {
                self.lin_bounds.insert(terms, rhs);
            }
        }

        let type_b = env.sym_type_bounds(sym);
        let old_iv = self.interval_of(sym, env);
        let shifted = old_iv.add(delta_iv);
        if let Some(clamped) = shifted.intersect(type_b) {
            if clamped == type_b {
                self.intervals.remove(sym);
            } else {
                self.intervals.insert(sym.clone(), clamped);
            }
        } else {
            self.intervals.remove(sym);
        }

        let old_diffs = std::mem::take(&mut self.diffs);
        let old_diff_lines = std::mem::take(&mut self.prov.diff_line);
        for ((u, v), d) in old_diffs {
            let src_line = old_diff_lines.get(&(u.clone(), v.clone())).copied();
            if &u == sym {
                if let Some(h) = delta_iv.hi
                    && let Some(nd) = d.checked_add(h)
                {
                    if let Some(l) = src_line.or_else(|| non_zero_line(self.prov.cur_line)) {
                        self.prov.diff_line.insert((u.clone(), v.clone()), l);
                    }
                    self.diffs.insert((u, v), nd);
                }
            } else if &v == sym {
                if let Some(l) = delta_iv.lo
                    && let Some(nd) = d.checked_sub(l)
                {
                    if let Some(ln) = src_line.or_else(|| non_zero_line(self.prov.cur_line)) {
                        self.prov.diff_line.insert((u.clone(), v.clone()), ln);
                    }
                    self.diffs.insert((u, v), nd);
                }
            } else {
                if let Some(l) = src_line {
                    self.prov.diff_line.insert((u.clone(), v.clone()), l);
                }
                self.diffs.insert((u, v), d);
            }
        }

        self.diseqs_const.retain(|(s, _)| s != sym);
        self.prov.diseq_const_line.retain(|(s, _), _| s != sym);
        self.diseqs_sym.retain(|(a, b)| a != sym && b != sym);
        self.prov
            .diseq_sym_line
            .retain(|(a, b), _| a != sym && b != sym);
    }

    /// Shifts a symbol in place: `sym := sym + delta` (for provably non-wrapping arithmetic).
    pub fn shift_sym_in_place(&mut self, sym: &Sym, delta: i128, env: &FnEnv<'_>) {
        // Drop any expr_defs mentioning `sym` (the old symbolic definition is stale).
        self.expr_defs
            .retain(|k, def| k != sym && !def.mentions(&|s| s == sym));
        let old_sums = std::mem::take(&mut self.sum_bounds);
        for ((a, b, c), bound) in old_sums {
            let mut nb = Some(bound);
            if &a == sym {
                nb = nb.and_then(|v| v.checked_add(delta));
            }
            if &b == sym {
                nb = nb.and_then(|v| v.checked_add(delta));
            }
            if &c == sym {
                nb = nb.and_then(|v| v.checked_sub(delta));
            }
            if let Some(v) = nb {
                self.sum_bounds.insert((a, b, c), v);
            }
        }
        let old_prods = std::mem::take(&mut self.prod_bounds);
        for ((a, b, c, is_lower), bound) in old_prods {
            if &a == sym || &b == sym {
                continue;
            }
            let nb = if c.as_ref() == Some(sym) {
                if is_lower {
                    bound.checked_add(delta)
                } else {
                    bound.checked_sub(delta)
                }
            } else {
                Some(bound)
            };
            if let Some(v) = nb {
                self.prod_bounds.insert((a, b, c, is_lower), v);
            }
        }
        let old_lins = std::mem::take(&mut self.lin_bounds);
        for (terms, rhs) in old_lins {
            if let Some(&(_, coeff)) = terms.iter().find(|(s, _)| s == sym) {
                if let Some(shift) = coeff.checked_mul(delta)
                    && let Some(new_rhs) = rhs.checked_add(shift)
                {
                    self.lin_bounds.insert(terms, new_rhs);
                }
            } else {
                self.lin_bounds.insert(terms, rhs);
            }
        }
        self.prefix_bounds
            .retain(|(g, _, t), _| g != sym && t != sym);

        let type_b = env.sym_type_bounds(sym);
        let old_iv = self.interval_of(sym, env);
        let shifted = old_iv.add(Interval::exact(delta));
        if let Some(clamped) = shifted.intersect(type_b) {
            if clamped == type_b {
                self.intervals.remove(sym);
            } else {
                self.intervals.insert(sym.clone(), clamped);
            }
        } else {
            self.intervals.remove(sym);
        }

        // Transform difference bounds:
        // (sym, v) <= d  =>  (sym + delta) - v <= d + delta
        // (u, sym) <= d  =>  u - (sym + delta) <= d - delta
        let old_diffs = std::mem::take(&mut self.diffs);
        let old_diff_lines = std::mem::take(&mut self.prov.diff_line);
        for ((u, v), d) in old_diffs {
            let src_line = old_diff_lines.get(&(u.clone(), v.clone())).copied();
            if &u == sym {
                if let Some(nd) = d.checked_add(delta) {
                    if let Some(l) = src_line.or_else(|| non_zero_line(self.prov.cur_line)) {
                        self.prov.diff_line.insert((u.clone(), v.clone()), l);
                    }
                    self.diffs.insert((u, v), nd);
                }
            } else if &v == sym {
                if let Some(nd) = d.checked_sub(delta) {
                    if let Some(l) = src_line.or_else(|| non_zero_line(self.prov.cur_line)) {
                        self.prov.diff_line.insert((u.clone(), v.clone()), l);
                    }
                    self.diffs.insert((u, v), nd);
                }
            } else {
                if let Some(l) = src_line {
                    self.prov.diff_line.insert((u.clone(), v.clone()), l);
                }
                self.diffs.insert((u, v), d);
            }
        }

        // Transform constant disequalities: `sym != c` => `sym_new != c + delta`.
        let old_dc = std::mem::take(&mut self.diseqs_const);
        let old_dc_lines = std::mem::take(&mut self.prov.diseq_const_line);
        for (s, c) in old_dc {
            let src_line = old_dc_lines.get(&(s.clone(), c)).copied();
            if &s == sym {
                if let Some(nc) = c.checked_add(delta) {
                    if let Some(l) = src_line.or_else(|| non_zero_line(self.prov.cur_line)) {
                        self.prov.diseq_const_line.insert((s.clone(), nc), l);
                    }
                    self.diseqs_const.insert((s, nc));
                }
            } else {
                if let Some(l) = src_line {
                    self.prov.diseq_const_line.insert((s.clone(), c), l);
                }
                self.diseqs_const.insert((s, c));
            }
        }

        // Drop symbolic disequalities mentioning `sym` (shifting may make them equal).
        self.diseqs_sym.retain(|(a, b)| a != sym && b != sym);
        self.prov
            .diseq_sym_line
            .retain(|(a, b), _| a != sym && b != sym);
    }

    /// Forgets all facts mentioning any symbol matching `pred`.
    /// Because `diffs` is kept transitively closed, forgetting a temporary preserves
    /// all derived relations between surviving symbols.
    pub fn forget_matching(&mut self, pred: impl Fn(&Sym) -> bool) {
        self.intervals.retain(|s, _| !pred(s));
        self.diffs.retain(|(u, v), _| !pred(u) && !pred(v));
        self.diseqs_const.retain(|(s, _)| !pred(s));
        self.diseqs_sym.retain(|(a, b)| !pred(a) && !pred(b));
        self.expr_defs
            .retain(|k, def| !pred(k) && !def.mentions(&pred));
        self.sum_bounds
            .retain(|(a, b, c), _| !pred(a) && !pred(b) && !pred(c));
        self.prod_bounds
            .retain(|(a, b, c, _), _| !pred(a) && !pred(b) && c.as_ref().is_none_or(|s| !pred(s)));
        self.lin_bounds
            .retain(|terms, _| terms.iter().all(|(s, _)| !pred(s)));
        self.prefix_bounds
            .retain(|(g, _, t), _| !pred(g) && !pred(t));
        self.prov.lo_line.retain(|s, _| !pred(s));
        self.prov.hi_line.retain(|s, _| !pred(s));
        self.prov.diff_line.retain(|(u, v), _| !pred(u) && !pred(v));
        self.prov.diseq_const_line.retain(|(s, _), _| !pred(s));
        self.prov
            .diseq_sym_line
            .retain(|(a, b), _| !pred(a) && !pred(b));
    }
}
