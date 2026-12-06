//! Core relational numeric abstract state (`CoreState`) and provenance metadata.

use std::collections::{BTreeMap, BTreeSet};

use super::{ExprDef, FnEnv, Interval, Sym};

/// Maximum number of new transitive difference edges per `CoreState` to guarantee
/// linear-ish compile time even on huge synthetic functions.
/// Dropping transitive edges is always sound (enlarges the over-approximation).
pub(super) const MAX_DIFFS: usize = 2048;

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
        let explicit = self.diffs.get(&(x.clone(), y.clone())).copied();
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
        for ((u, v), &w) in &self.diffs {
            let l = self
                .prov
                .diff_line
                .get(&(u.clone(), v.clone()))
                .copied()
                .unwrap_or(0);
            if v == x && u != y {
                incoming.push((u.clone(), w, l));
            }
            if u == y && v != x {
                outgoing.push((v.clone(), w, l));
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
                None => self.diffs.len() < MAX_DIFFS || (&u == x && &v == y),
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
        if self.diseqs_const.insert((sym.clone(), c)) && self.prov.cur_line != 0 {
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
            if self.diseqs_const.insert((u.clone(), c)) {
                if self.prov.cur_line != 0 {
                    self.prov
                        .diseq_const_line
                        .insert((u.clone(), c), self.prov.cur_line);
                }
                let uiv = self.interval_of(&u, env);
                if !self.tighten_after_const_diseq(&u, uiv, c, env) {
                    return false;
                }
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

    /// Shifts a symbol in place: `sym := sym + delta` (for provably non-wrapping arithmetic).
    pub fn shift_sym_in_place(&mut self, sym: &Sym, delta: i128, env: &FnEnv<'_>) {
        // Drop any expr_defs mentioning `sym` (the old symbolic definition is stale).
        self.expr_defs
            .retain(|k, def| k != sym && !def.mentions(&|s| s == sym));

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
        self.prov.lo_line.retain(|s, _| !pred(s));
        self.prov.hi_line.retain(|s, _| !pred(s));
        self.prov.diff_line.retain(|(u, v), _| !pred(u) && !pred(v));
        self.prov.diseq_const_line.retain(|(s, _), _| !pred(s));
        self.prov
            .diseq_sym_line
            .retain(|(a, b), _| !pred(a) && !pred(b));
    }
}
