//! Lattice operations (`join`, `widen`, `meet_with`, `is_subset_of`) and projection
//! helpers for `CoreState`.

use std::collections::BTreeSet;

use super::core::{MAX_DIFFS, merge_lines};
use super::{CoreState, FnEnv, Interval, Sym};

fn prov_line(line: Option<&u32>, fallback: u32) -> u32 {
    line.copied().filter(|&l| l != 0).unwrap_or(fallback)
}

impl CoreState {
    /// Checks whether `self ⊑ other` (every constraint in `other` holds in `self`).
    #[must_use]
    pub fn is_subset_of(&self, other: &Self, env: &FnEnv<'_>) -> bool {
        for (sym, &other_iv) in &other.intervals {
            if !self.interval_of(sym, env).is_subset_of(other_iv) {
                return false;
            }
        }
        for ((x, y), &c_other) in &other.diffs {
            if !self.diff_bound(x, y, env).is_some_and(|c| c <= c_other) {
                return false;
            }
        }
        for (s, c) in &other.diseqs_const {
            if !self.knows_neq_const(s, *c, env) {
                return false;
            }
        }
        for (x, y) in &other.diseqs_sym {
            if !self.knows_neq_sym(x, y, env) {
                return false;
            }
        }
        for (s, def) in &other.expr_defs {
            if self.expr_defs.get(s) != Some(def) {
                return false;
            }
        }
        for (key, &c_other) in &other.sum_bounds {
            if !self.sum_bounds.get(key).is_some_and(|&c| c <= c_other) {
                return false;
            }
        }
        for (key, &c_other) in &other.prod_bounds {
            if !self.prod_bounds.get(key).is_some_and(|&c| c <= c_other) {
                return false;
            }
        }
        for (key, &c_other) in &other.lin_bounds {
            if !self
                .implied_lin_bound(key, env)
                .is_some_and(|c| c <= c_other)
            {
                return false;
            }
        }
        true
    }

    /// Least upper bound of two non-bottom `CoreState`s.
    #[must_use]
    pub fn join(&self, other: &Self, env: &FnEnv<'_>) -> Self {
        let mut out = Self::new();
        self.join_intervals(other, env, &mut out);
        self.join_diffs(other, env, &mut out);
        self.join_diseqs(other, env, &mut out);
        for (s, def) in &self.expr_defs {
            if other.expr_defs.get(s) == Some(def) {
                out.expr_defs.insert(s.clone(), def.clone());
            }
        }
        for (key, &ca) in &self.sum_bounds {
            if let Some(&cb) = other.sum_bounds.get(key) {
                out.sum_bounds.insert(key.clone(), ca.max(cb));
            }
        }
        for (key, &ca) in &self.prod_bounds {
            if let Some(&cb) = other.prod_bounds.get(key) {
                out.prod_bounds.insert(key.clone(), ca.max(cb));
            }
        }
        for (key, &ca) in &self.lin_bounds {
            if let Some(cb) = other.implied_lin_bound(key, env) {
                out.lin_bounds.insert(key.clone(), ca.max(cb));
            }
        }
        for (key, &cb) in &other.lin_bounds {
            if !out.lin_bounds.contains_key(key)
                && let Some(ca) = self.implied_lin_bound(key, env)
            {
                out.lin_bounds.insert(key.clone(), ca.max(cb));
            }
        }
        self.join_disjunctive_sum_bounds(other, env, &mut out);
        out
    }

    /// Preserves disjunctive lower-bound sums across `u > c1 || v > c2` joins:
    /// when `self` has `(u >= a1, v >= a2)` and `other` has `(u >= b1, v >= b2)` with
    /// `a1 > b1` and `a2 < b2`, records `-u - v <= -min(a1 + a2, b1 + b2)`.
    fn join_disjunctive_sum_bounds(&self, other: &Self, env: &FnEnv<'_>, out: &mut Self) {
        let mut raised_in_self: Vec<(&Sym, i128, i128)> = Vec::new();
        let mut raised_in_other: Vec<(&Sym, i128, i128)> = Vec::new();
        for (sym, &ia) in &self.intervals {
            let Some(&ib) = other.intervals.get(sym) else {
                continue;
            };
            if !sym
                .base_local_id()
                .is_some_and(|lid| !env.func.locals[lid.0].is_temp)
            {
                continue;
            }
            let (Some(la), Some(lb)) = (ia.lo, ib.lo) else {
                continue;
            };
            if la.min(lb) <= i128::from(i32::MIN) {
                continue;
            }
            if la > lb {
                raised_in_self.push((sym, la, lb));
            } else if lb > la {
                raised_in_other.push((sym, la, lb));
            }
        }
        for &(u, la_u, lb_u) in &raised_in_self {
            for &(v, la_v, lb_v) in &raised_in_other {
                if let (Some(sa), Some(sb)) = (la_u.checked_add(la_v), lb_u.checked_add(lb_v))
                    && let Some(neg_sum) = sa.min(sb).checked_neg()
                {
                    out.add_lin_bound(vec![(u.clone(), -1), (v.clone(), -1)], neg_sum);
                }
            }
        }
    }

    fn join_intervals(&self, other: &Self, env: &FnEnv<'_>, out: &mut Self) {
        for (s, &ia) in &self.intervals {
            if let Some(&ib) = other.intervals.get(s) {
                let joined = ia.join(ib);
                let type_b = env.sym_type_bounds(s);
                if joined != type_b {
                    out.intervals.insert(s.clone(), joined);
                    if joined.lo != type_b.lo
                        && let Some(l) = merge_lines(
                            self.prov.lo_line.get(s).copied(),
                            other.prov.lo_line.get(s).copied(),
                        )
                    {
                        out.prov.lo_line.insert(s.clone(), l);
                    }
                    if joined.hi != type_b.hi
                        && let Some(l) = merge_lines(
                            self.prov.hi_line.get(s).copied(),
                            other.prov.hi_line.get(s).copied(),
                        )
                    {
                        out.prov.hi_line.insert(s.clone(), l);
                    }
                }
            }
        }
    }

    fn join_diffs(&self, other: &Self, env: &FnEnv<'_>, out: &mut Self) {
        let only_in_other = other
            .diffs
            .keys()
            .filter(|key| !self.diffs.contains_key(*key));
        for key in self.diffs.keys().chain(only_in_other) {
            if let (Some(ca), Some(cb)) = (
                self.diff_bound_for_key(key, env),
                other.diff_bound_for_key(key, env),
            ) {
                if let Some(l) = merge_lines(
                    self.prov.diff_line.get(key).copied(),
                    other.prov.diff_line.get(key).copied(),
                ) {
                    out.prov.diff_line.insert(key.clone(), l);
                }
                out.diffs.insert(key.clone(), ca.max(cb));
            }
        }
        let shared_syms: Vec<&Sym> = out.intervals.keys().collect();
        if shared_syms.len() > 24 {
            return;
        }
        for (ix, &x) in shared_syms.iter().enumerate() {
            let x_iv = out.intervals[x];
            for (iy, &y) in shared_syms.iter().enumerate() {
                if ix == iy || out.diffs.len() >= MAX_DIFFS {
                    continue;
                }
                let key = (x.clone(), y.clone());
                if out.diffs.contains_key(&key) {
                    continue;
                }
                if let (Some(ca), Some(cb)) = (
                    self.diff_bound_for_key(&key, env),
                    other.diff_bound_for_key(&key, env),
                ) {
                    let c = ca.max(cb);
                    let y_iv = out.intervals[y];
                    let iv_implied = x_iv
                        .hi
                        .and_then(|xh| y_iv.lo.and_then(|yl| xh.checked_sub(yl)));
                    if iv_implied.is_none_or(|imp| c < imp) {
                        out.diffs.insert(key, c);
                    }
                }
            }
        }
    }

    fn join_diseqs(&self, other: &Self, env: &FnEnv<'_>, out: &mut Self) {
        let mut dc_candidates: BTreeSet<(Sym, i128)> = self.diseqs_const.clone();
        dc_candidates.extend(other.diseqs_const.iter().cloned());
        for s in self.intervals.keys() {
            if other.intervals.contains_key(s) {
                dc_candidates.insert((s.clone(), 0));
                dc_candidates.insert((s.clone(), -1));
            }
        }
        for (s, c) in dc_candidates {
            if self.knows_neq_const(&s, c, env)
                && other.knows_neq_const(&s, c, env)
                && out.interval_of(&s, env).contains(c)
            {
                out.diseqs_const.insert((s, c));
            }
        }
        let mut ds_candidates: BTreeSet<(Sym, Sym)> = self.diseqs_sym.clone();
        ds_candidates.extend(other.diseqs_sym.iter().cloned());
        for (x, y) in ds_candidates {
            if self.knows_neq_sym(&x, &y, env) && other.knows_neq_sym(&x, &y, env) {
                out.diseqs_sym.insert((x, y));
            }
        }
    }

    /// Widening operator `self ∇ next` (assuming `self ⊑ next`).
    /// Strictly drops unstable bounds so fixpoint iteration terminates rapidly.
    #[must_use]
    pub fn widen(&self, next: &Self, env: &FnEnv<'_>) -> Self {
        let mut out = Self::new();
        for (s, &ia) in &self.intervals {
            if let Some(&ib) = next.intervals.get(s) {
                let bounds = env.sym_type_bounds(s);
                let widened = ia.widen(ib, bounds);
                if widened != bounds {
                    out.intervals.insert(s.clone(), widened);
                    if widened.lo == ia.lo
                        && let Some(&l) = self.prov.lo_line.get(s)
                    {
                        out.prov.lo_line.insert(s.clone(), l);
                    }
                    if widened.hi == ia.hi
                        && let Some(&l) = self.prov.hi_line.get(s)
                    {
                        out.prov.hi_line.insert(s.clone(), l);
                    }
                }
            }
        }
        for ((x, y), &ca) in &self.diffs {
            let key = (x.clone(), y.clone());
            if next.diffs.get(&key).is_some_and(|&cb| cb <= ca) {
                if let Some(&l) = self.prov.diff_line.get(&key) {
                    out.prov.diff_line.insert(key.clone(), l);
                }
                out.diffs.insert(key, ca);
            }
        }
        // A difference that `self` knows only from the ranges (`start <= i` while both are 0)
        // is lost with them, so it is written down when `next` still has it. Only plain orders:
        // with other bounds a loop such as the one in `sort_merge_run_by` settles too late.
        for (key, &cb) in &next.diffs {
            if !self.diffs.contains_key(key)
                && cb <= 0
                && self.diff_bound_for_key(key, env) == Some(0)
            {
                out.diffs.insert(key.clone(), 0);
            }
        }
        for pair in &self.diseqs_const {
            if next.diseqs_const.contains(pair) {
                if let Some(&l) = self.prov.diseq_const_line.get(pair) {
                    out.prov.diseq_const_line.insert(pair.clone(), l);
                }
                out.diseqs_const.insert(pair.clone());
            }
        }
        for pair in &self.diseqs_sym {
            if next.diseqs_sym.contains(pair) {
                if let Some(&l) = self.prov.diseq_sym_line.get(pair) {
                    out.prov.diseq_sym_line.insert(pair.clone(), l);
                }
                out.diseqs_sym.insert(pair.clone());
            }
        }
        for (s, def) in &self.expr_defs {
            if next.expr_defs.get(s) == Some(def) {
                out.expr_defs.insert(s.clone(), def.clone());
            }
        }
        for (key, &ca) in &self.sum_bounds {
            if next.sum_bounds.get(key).is_some_and(|&cb| cb <= ca) {
                out.sum_bounds.insert(key.clone(), ca);
            }
        }
        for (key, &ca) in &self.prod_bounds {
            if next.prod_bounds.get(key).is_some_and(|&cb| cb <= ca) {
                out.prod_bounds.insert(key.clone(), ca);
            }
        }
        for (key, &ca) in &self.lin_bounds {
            if next.lin_bounds.get(key).is_some_and(|&cb| cb <= ca) {
                out.lin_bounds.insert(key.clone(), ca);
            }
        }
        out
    }

    /// Intersects `self` with all constraints from `other`. Returns `false` if contradictory.
    pub fn meet_with(&mut self, other: &Self, env: &FnEnv<'_>) -> bool {
        let saved_line = self.prov.cur_line;
        for (s, &iv) in &other.intervals {
            let line = other
                .prov
                .lo_line
                .get(s)
                .or_else(|| other.prov.hi_line.get(s));
            self.prov.cur_line = prov_line(line, saved_line);
            if !self.tighten_interval(s, iv, env) {
                self.prov.cur_line = saved_line;
                return false;
            }
        }
        for ((x, y), &c) in &other.diffs {
            let key = (x.clone(), y.clone());
            self.prov.cur_line = prov_line(other.prov.diff_line.get(&key), saved_line);
            if !self.add_diff(x.clone(), y.clone(), c, env) {
                self.prov.cur_line = saved_line;
                return false;
            }
        }
        for (s, c) in &other.diseqs_const {
            self.prov.cur_line = prov_line(
                other.prov.diseq_const_line.get(&(s.clone(), *c)),
                saved_line,
            );
            if !self.add_neq_const(s.clone(), *c, env) {
                self.prov.cur_line = saved_line;
                return false;
            }
        }
        for (x, y) in &other.diseqs_sym {
            self.prov.cur_line = prov_line(
                other.prov.diseq_sym_line.get(&(x.clone(), y.clone())),
                saved_line,
            );
            if !self.add_neq_sym(x.clone(), y.clone(), env) {
                self.prov.cur_line = saved_line;
                return false;
            }
        }
        self.prov.cur_line = saved_line;
        for (s, def) in &other.expr_defs {
            self.expr_defs
                .entry(s.clone())
                .or_insert_with(|| def.clone());
        }
        for ((a, b, c), &bound) in &other.sum_bounds {
            self.add_sum_bound(a.clone(), b.clone(), c.clone(), bound);
        }
        for ((a, b, c, is_lower), &bound) in &other.prod_bounds {
            self.add_prod_limit_bound(a.clone(), b.clone(), c.clone(), *is_lower, bound);
        }
        for (terms, &rhs) in &other.lin_bounds {
            self.add_lin_bound(terms.clone(), rhs);
        }
        self.derive_from_lin_bounds(env)
    }

    /// Materializes interval-implied difference bounds between `target` and other tracked
    /// symbols so projecting out non-target intervals preserves relational inequalities.
    pub fn materialize_diffs_for(&mut self, target: &Sym, env: &FnEnv<'_>) {
        let tiv = self.interval_of(target, env);
        let others: Vec<(Sym, Interval)> = self
            .intervals
            .iter()
            .filter(|(s, _)| *s != target)
            .map(|(s, &iv)| (s.clone(), iv))
            .collect();
        for (other, oiv) in others {
            if self.diffs.len() >= MAX_DIFFS {
                break;
            }
            if let (Some(th), Some(ol)) = (tiv.hi, oiv.lo)
                && let Some(d) = th.checked_sub(ol)
            {
                let key = (target.clone(), other.clone());
                if !self.diffs.get(&key).is_some_and(|&old| old <= d) {
                    self.diffs.insert(key, d);
                }
            }
            if let (Some(oh), Some(tl)) = (oiv.hi, tiv.lo)
                && let Some(d) = oh.checked_sub(tl)
            {
                let key = (other, target.clone());
                if !self.diffs.get(&key).is_some_and(|&old| old <= d) {
                    self.diffs.insert(key, d);
                }
            }
        }
    }

    /// Extracts a compact projection keeping ONLY constraints that mention at least one
    /// symbol satisfying `is_anchor` (used to build compact `VariantState` payload states).
    #[must_use]
    pub fn project_anchored(&self, is_anchor: impl Fn(&Sym) -> bool) -> Self {
        let mut out = Self::new();
        for (s, &iv) in &self.intervals {
            if is_anchor(s) {
                out.intervals.insert(s.clone(), iv);
                if let Some(&l) = self.prov.lo_line.get(s) {
                    out.prov.lo_line.insert(s.clone(), l);
                }
                if let Some(&l) = self.prov.hi_line.get(s) {
                    out.prov.hi_line.insert(s.clone(), l);
                }
            }
        }
        for ((u, v), &c) in &self.diffs {
            if is_anchor(u) || is_anchor(v) {
                let key = (u.clone(), v.clone());
                out.diffs.insert(key.clone(), c);
                if let Some(&l) = self.prov.diff_line.get(&key) {
                    out.prov.diff_line.insert(key, l);
                }
            }
        }
        for (s, c) in &self.diseqs_const {
            if is_anchor(s) {
                let key = (s.clone(), *c);
                out.diseqs_const.insert(key.clone());
                if let Some(&l) = self.prov.diseq_const_line.get(&key) {
                    out.prov.diseq_const_line.insert(key, l);
                }
            }
        }
        for (x, y) in &self.diseqs_sym {
            if is_anchor(x) || is_anchor(y) {
                let key = (x.clone(), y.clone());
                out.diseqs_sym.insert(key.clone());
                if let Some(&l) = self.prov.diseq_sym_line.get(&key) {
                    out.prov.diseq_sym_line.insert(key, l);
                }
            }
        }
        out
    }

    /// Returns true iff this `CoreState` carries no non-trivial constraints.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.intervals.is_empty()
            && self.diffs.is_empty()
            && self.diseqs_const.is_empty()
            && self.diseqs_sym.is_empty()
            && self.expr_defs.is_empty()
            && self.sum_bounds.is_empty()
            && self.prod_bounds.is_empty()
            && self.lin_bounds.is_empty()
            && self.prefix_bounds.is_empty()
    }
}
