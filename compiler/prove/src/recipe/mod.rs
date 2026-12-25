//! Untrusted exact linear recipe finder.
//!
//! Given a `FactBank` and a linear inequality goal, builds a minimal `Recipe` (`Add`,
//! `Round`, `Use`) using two exact integer methods (no external crate, no simplex):
//! 1. `diff_graph`: Bellman-Ford shortest path / negative cycle for difference facts
//!    (`x - y <= c`, `x <= c`, `x >= c`).
//! 2. `fourier_motzkin`: exact Fourier–Motzkin elimination with provenance weights,
//!    rounding, and a derived-fact cap for general linear facts (e.g. `2 * mid <= lo + hi`).

mod diff_graph;
mod fourier_motzkin;
mod mul;

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

use denim_certify::linear::{
    Affine, Fact, FactBank, FactProof, FactRef, Ineq, LinExpr, NeProof, Recipe, Step, Var,
};

use self::diff_graph::DiffGraph;
use self::fourier_motzkin::DEFAULT_FM_CAP;

/// One unguarded fact currently usable by the recipe finder.
#[derive(Debug, Clone, Copy)]
pub(super) struct AvailableFact<'a> {
    pub id: usize,
    pub ineq: &'a Ineq,
    pub is_eq: bool,
}

/// Exact integer linear combination of `AvailableFact`s returned by a finder method.
#[derive(Debug, Clone)]
pub(super) struct RawCombination {
    pub weights: Vec<(usize, i128)>,
    pub needs_round: bool,
    pub post_round_scale: i128,
}

impl RawCombination {
    pub(super) fn empty() -> Self {
        Self {
            weights: Vec::new(),
            needs_round: false,
            post_round_scale: 1,
        }
    }

    pub(super) fn from_weights(weights: Vec<(usize, i128)>) -> Self {
        Self {
            weights,
            needs_round: false,
            post_round_scale: 1,
        }
    }

    pub(super) fn from_map(map: BTreeMap<usize, i128>) -> Self {
        let weights = map.into_iter().filter(|&(_, w)| w != 0).collect();
        Self::from_weights(weights)
    }
}

/// Maps one available fact slot back to its inequality, equality flag, and `FactRef`.
#[derive(Debug, Clone)]
pub(in crate::recipe) struct FactSlot<'a> {
    pub(in crate::recipe) ineq: Cow<'a, Ineq>,
    pub(in crate::recipe) is_eq: bool,
    pub(in crate::recipe) fact_ref: FactRef,
}

/// Reusable recipe finder over one immutable `FactBank` snapshot.
///
/// Opening guarded facts and building the difference graph happen once in `new()`,
/// so proving many goals (checks, edge facts, return promises) against the same bank
/// shares that work.
pub(crate) struct RecipeFinder<'a> {
    bank: &'a FactBank,
    pub(in crate::recipe) slots: Vec<FactSlot<'a>>,
    opened_bank: Vec<bool>,
    /// Shared DAG of steps emitted while opening guarded bank facts (plus derived axioms).
    pub(in crate::recipe) guard_steps: Vec<Step>,
    pub(in crate::recipe) diff_graph: DiffGraph,
    /// Open equality slots with 3+ variables (e.g. `d == a + b`, `t == at - d`).
    non_diff_eq_slots: Vec<usize>,
    /// True if any open fact other than the `MININT + MAXINT == -1` axiom is non-difference.
    has_general_non_diff: bool,
    /// Cached result of non-difference contradiction search (`None` = not yet checked).
    cached_fm_contradiction: Option<Option<RawCombination>>,
    /// Product terms `Var::Prod(a, b)` for which `Step::Mul` facts have already been seeded.
    pub(in crate::recipe) mul_seeded: BTreeSet<Var>,
    fm_cap: usize,
}

impl<'a> RecipeFinder<'a> {
    /// Creates a finder for `bank` using the default Fourier–Motzkin cap and opens provable guards.
    #[must_use]
    pub(crate) fn new(bank: &'a FactBank) -> Self {
        Self::with_cap(bank, DEFAULT_FM_CAP)
    }

    /// Creates a finder for `bank` with an explicit Fourier–Motzkin derived-fact cap.
    #[must_use]
    pub(crate) fn with_cap(bank: &'a FactBank, fm_cap: usize) -> Self {
        let mut finder = Self {
            bank,
            slots: Vec::with_capacity(bank.facts.len() + 1),
            opened_bank: vec![false; bank.facts.len()],
            guard_steps: Vec::new(),
            diff_graph: DiffGraph::new(),
            non_diff_eq_slots: Vec::new(),
            has_general_non_diff: false,
            cached_fm_contradiction: None,
            mul_seeded: BTreeSet::new(),
            fm_cap,
        };
        for (idx, fact) in bank.facts.iter().enumerate() {
            if fact.guards.is_empty() {
                finder.opened_bank[idx] = true;
                finder.register_bank_slot(idx, FactRef::Bank(idx));
            }
        }
        finder.register_derived_min_int_bound();
        let slots_before = finder.slots.len();
        finder.open_guards();
        if finder.slots.len() > slots_before {
            finder.reproject_scaled_slots(slots_before);
        }
        finder
    }

    /// Finds a compact `Recipe` proving `goal` (or a contradiction `0 <= -1`).
    #[must_use]
    pub(crate) fn prove_ineq(&mut self, goal: &Ineq) -> Option<Recipe> {
        let combo = match self.find_combination(goal, true, true) {
            Some(c) => c,
            None if mul::seed_mul_facts_for_goal(self, goal) => {
                self.find_combination(goal, true, true)?
            }
            None => return None,
        };
        let recipe = self.materialize_recipe(&combo);
        debug_assert!(
            denim_certify::linear::check_recipe(self.bank, &recipe, goal),
            "RecipeFinder produced invalid recipe!\n  goal: {goal:?}\n  combo: {combo:?}\n  recipe: {recipe:?}\n  facts: {:#?}",
            self.bank.facts
        );
        Some(recipe)
    }

    /// Finds a compact `Recipe` proving the current path is dead (`0 <= -1`).
    #[must_use]
    pub(crate) fn prove_dead(&mut self) -> Option<Recipe> {
        self.prove_ineq(&Ineq::constant(-1))
    }

    /// If `goal` is a difference inequality whose bound is too tight for this bank, returns
    /// the tightest weaker bound `new_rhs > goal.rhs` provable from the difference graph
    /// together with its `Recipe`.
    #[must_use]
    pub(crate) fn relax_diff_ineq(&mut self, goal: &Ineq) -> Option<(i128, Recipe)> {
        let (bound, combo) = self.diff_graph.tightest_bound(goal)?;
        if bound <= goal.rhs {
            return None;
        }
        let recipe = self.materialize_recipe(&combo);
        let relaxed_goal = Ineq::new(goal.lhs.clone(), bound);
        debug_assert!(denim_certify::linear::check_recipe(
            self.bank,
            &recipe,
            &relaxed_goal
        ));
        Some((bound, recipe))
    }

    /// Finds a `FactProof` for `body` (`is_eq` = equality or inequality) from the current bank.
    #[must_use]
    pub(crate) fn prove_fact(&mut self, body: &Ineq, is_eq: bool) -> Option<FactProof> {
        let pos = self.prove_ineq(body)?;
        if !is_eq {
            return Some(FactProof::single(pos));
        }
        let neg_body = body.checked_neg()?;
        let neg = self.prove_ineq(&neg_body)?;
        Some(FactProof::both(pos, neg))
    }

    /// Finds a `NeProof` for `lhs != rhs` from the current bank (linear `<`/`>`, dead path, or `bank.ne_facts`).
    #[must_use]
    pub(crate) fn prove_ne(&mut self, lhs: &Affine, rhs: &Affine) -> Option<NeProof> {
        if let Some(lt) = lhs.lt(rhs)
            && let Some(r) = self.prove_ineq(&lt)
        {
            return Some(NeProof::Lt(r));
        }
        if let Some(gt) = rhs.lt(lhs)
            && let Some(r) = self.prove_ineq(&gt)
        {
            return Some(NeProof::Gt(r));
        }
        if let Some(r) = self.prove_dead() {
            return Some(NeProof::Contradiction(r));
        }
        let goal_diff = lhs.checked_sub(rhs)?;
        // First pass: direct version/constant matches (zero equality-recipe work).
        for (ne_idx, nf) in self.bank.ne_facts.iter().enumerate() {
            let Some(ne_diff) = nf.lhs.checked_sub(&nf.rhs) else {
                continue;
            };
            for negated in [false, true] {
                let Some(eq_ineq) = Self::ne_diff_eq_ineq(&goal_diff, &ne_diff, negated) else {
                    continue;
                };
                if eq_ineq.lhs.is_zero()
                    && eq_ineq.rhs == 0
                    && let Some(guard_proofs) = self.prove_all_guards(&nf.guards)
                {
                    return Some(NeProof::FromBank {
                        ne_idx,
                        guard_proofs,
                        negated,
                        eq_proof: None,
                    });
                }
            }
        }
        // Second pass: equality-bridged matches (e.g. copy temporary `_t = b`).
        for (ne_idx, nf) in self.bank.ne_facts.iter().enumerate() {
            let Some(ne_diff) = nf.lhs.checked_sub(&nf.rhs) else {
                continue;
            };
            let Some(guard_proofs) = self.prove_all_guards(&nf.guards) else {
                continue;
            };
            for negated in [false, true] {
                let Some(eq_ineq) = Self::ne_diff_eq_ineq(&goal_diff, &ne_diff, negated) else {
                    continue;
                };
                if let Some(fp) = self.prove_fact(&eq_ineq, true) {
                    return Some(NeProof::FromBank {
                        ne_idx,
                        guard_proofs,
                        negated,
                        eq_proof: Some(fp),
                    });
                }
            }
        }
        None
    }

    fn prove_all_guards(&mut self, guards: &[Ineq]) -> Option<Vec<Recipe>> {
        let mut proofs = Vec::with_capacity(guards.len());
        for g in guards {
            proofs.push(self.prove_ineq(g)?);
        }
        Some(proofs)
    }

    fn ne_diff_eq_ineq(goal_diff: &Affine, ne_diff: &Affine, negated: bool) -> Option<Ineq> {
        let combined = if negated {
            goal_diff.checked_add(ne_diff)?
        } else {
            goal_diff.checked_sub(ne_diff)?
        };
        Some(Ineq::new(combined.expr, combined.constant.checked_neg()?))
    }

    fn register_bank_slot(&mut self, bank_idx: usize, fact_ref: FactRef) {
        let fact = &self.bank.facts[bank_idx];
        self.register_slot(Cow::Borrowed(&fact.body), fact.is_eq, fact_ref);
    }

    pub(in crate::recipe) fn register_slot(
        &mut self,
        ineq: Cow<'a, Ineq>,
        is_eq: bool,
        fact_ref: FactRef,
    ) {
        let id = self.slots.len();
        if !is_diff_shape(&ineq) {
            if is_eq {
                self.non_diff_eq_slots.push(id);
            }
            if !is_min_max_axiom(&ineq) {
                self.has_general_non_diff = true;
                self.cached_fm_contradiction = None;
            }
        }
        let avail = AvailableFact {
            id,
            ineq: ineq.as_ref(),
            is_eq,
        };
        self.diff_graph.add_fact(&avail);
        self.slots.push(FactSlot {
            ineq,
            is_eq,
            fact_ref,
        });
        if !is_diff_shape(self.slots[id].ineq.as_ref()) {
            self.derive_scaled_bound_from_slot(id);
        }
    }

    /// Projects a 2-term scaled inequality/equality (`±x + k*y <= rhs`, `|k| > 1`) or a 3-term
    /// scaled difference bound (`±x + k*y - k*z <= rhs`, `|k| > 1`) into a unit bound on `x`
    /// whenever `DiffGraph` already knows a matching bound on `y` or `y - z`.
    fn derive_scaled_bound_from_slot(&mut self, slot_id: usize) {
        let ineq = self.slots[slot_id].ineq.as_ref().clone();
        let is_eq = self.slots[slot_id].is_eq;
        if ineq.lhs.terms.len() == 2 {
            let mut iter = ineq.lhs.terms.iter();
            let (v1, &c1) = iter.next().unwrap();
            let (v2, &c2) = iter.next().unwrap();
            let (x, cx, y, cy) = if c1.abs() == 1 && c2.abs() > 1 {
                (v1.clone(), c1, v2.clone(), c2)
            } else if c2.abs() == 1 && c1.abs() > 1 {
                (v2.clone(), c2, v1.clone(), c1)
            } else {
                return;
            };
            self.project_scaled_dir(slot_id, 1, &x, cx, &y, cy, ineq.rhs);
            if is_eq
                && let (Some(ncx), Some(ncy), Some(nrhs)) =
                    (cx.checked_neg(), cy.checked_neg(), ineq.rhs.checked_neg())
            {
                self.project_scaled_dir(slot_id, -1, &x, ncx, &y, ncy, nrhs);
            }
            return;
        }
        if ineq.lhs.terms.len() == 3 {
            let terms: Vec<(Var, i128)> = ineq
                .lhs
                .terms
                .iter()
                .map(|(v, &c)| (v.clone(), c))
                .collect();
            let triples = [
                (&terms[0], &terms[1], &terms[2]),
                (&terms[1], &terms[0], &terms[2]),
                (&terms[2], &terms[0], &terms[1]),
            ];
            for ((x, cx), (y, cy), (z, cz)) in triples {
                if cx.abs() != 1 || cy.abs() <= 1 || *cy != -*cz {
                    continue;
                }
                self.project_scaled_diff_dir(slot_id, 1, x, *cx, y, *cy, z, ineq.rhs);
                if is_eq
                    && let (Some(ncx), Some(ncy), Some(nrhs)) =
                        (cx.checked_neg(), cy.checked_neg(), ineq.rhs.checked_neg())
                {
                    self.project_scaled_diff_dir(slot_id, -1, x, ncx, y, ncy, z, nrhs);
                }
            }
        }
    }

    fn reproject_scaled_slots(&mut self, count: usize) {
        for slot_id in 0..count {
            let term_len = self.slots[slot_id].ineq.lhs.terms.len();
            if term_len == 2 || term_len == 3 {
                self.derive_scaled_bound_from_slot(slot_id);
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn project_scaled_diff_dir(
        &mut self,
        slot_id: usize,
        slot_weight: i128,
        x: &Var,
        cx: i128,
        y: &Var,
        cy: i128,
        z: &Var,
        rhs: i128,
    ) {
        let (scale, pos, neg) = if cy < 0 {
            let Some(k) = cy.checked_neg() else {
                return;
            };
            (k, y, z)
        } else {
            (cy, z, y)
        };
        let Some((diff_bound, diff_combo)) = self.diff_graph.tightest_bound_diff(pos, neg) else {
            return;
        };
        if diff_combo.needs_round {
            return;
        }
        let Some(new_rhs) = scale
            .checked_mul(diff_bound)
            .and_then(|p| rhs.checked_add(p))
        else {
            return;
        };
        let mut scaled_weights = Vec::with_capacity(diff_combo.weights.len() + 1);
        scaled_weights.push((slot_id, slot_weight));
        for &(fid, w) in &diff_combo.weights {
            let Some(sw) = w.checked_mul(scale) else {
                return;
            };
            scaled_weights.push((fid, sw));
        }
        let combo = RawCombination::from_weights(scaled_weights);
        let fact_ref = self.append_guard_combo(&combo);
        let derived = Ineq::new(LinExpr::term(x.clone(), cx), new_rhs);
        let new_id = self.slots.len();
        let avail = AvailableFact {
            id: new_id,
            ineq: &derived,
            is_eq: false,
        };
        self.diff_graph.add_fact(&avail);
        self.slots.push(FactSlot {
            ineq: Cow::Owned(derived),
            is_eq: false,
            fact_ref,
        });
    }

    #[allow(clippy::too_many_arguments)]
    fn project_scaled_dir(
        &mut self,
        slot_id: usize,
        slot_weight: i128,
        x: &Var,
        cx: i128,
        y: &Var,
        cy: i128,
        rhs: i128,
    ) {
        let (scale, bound_opt) = if cy < 0 {
            let Some(k) = cy.checked_neg() else {
                return;
            };
            (k, self.diff_graph.tightest_bound_upper(y))
        } else {
            (cy, self.diff_graph.tightest_bound_lower(y))
        };
        let Some((y_bound, y_combo)) = bound_opt else {
            return;
        };
        if y_combo.needs_round {
            return;
        }
        let Some(new_rhs) = scale.checked_mul(y_bound).and_then(|p| rhs.checked_add(p)) else {
            return;
        };
        let mut scaled_weights = Vec::with_capacity(y_combo.weights.len() + 1);
        scaled_weights.push((slot_id, slot_weight));
        for &(fid, w) in &y_combo.weights {
            let Some(sw) = w.checked_mul(scale) else {
                return;
            };
            scaled_weights.push((fid, sw));
        }
        let combo = RawCombination::from_weights(scaled_weights);
        let fact_ref = self.append_guard_combo(&combo);
        let derived = Ineq::new(LinExpr::term(x.clone(), cx), new_rhs);
        let new_id = self.slots.len();
        let avail = AvailableFact {
            id: new_id,
            ineq: &derived,
            is_eq: false,
        };
        self.diff_graph.add_fact(&avail);
        self.slots.push(FactSlot {
            ineq: Cow::Owned(derived),
            is_eq: false,
            fact_ref,
        });
    }

    /// Derives `MININT <= -2^31` once from the bank's `-MAXINT <= -(2^31 - 1)` and
    /// `MININT + MAXINT == -1` axioms so `DiffGraph` handles `MININT` bounds directly
    /// without invoking Fourier–Motzkin.
    fn register_derived_min_int_bound(&mut self) {
        let max_var = Var::max_int();
        let min_var = Var::min_int();
        let mut max_ge: Option<(usize, i128)> = None;
        let mut min_plus_max: Option<(usize, i128)> = None;
        for (idx, fact) in self.bank.facts.iter().enumerate() {
            if !fact.guards.is_empty() {
                continue;
            }
            let terms = &fact.body.lhs.terms;
            if terms.len() == 1 && terms.get(&max_var) == Some(&-1) {
                max_ge = Some((idx, fact.body.rhs));
            } else if fact.is_eq
                && terms.len() == 2
                && terms.get(&min_var) == Some(&1)
                && terms.get(&max_var) == Some(&1)
            {
                min_plus_max = Some((idx, fact.body.rhs));
            }
        }
        let (Some((max_idx, max_rhs)), Some((sum_idx, sum_rhs))) = (max_ge, min_plus_max) else {
            return;
        };
        let Some(min_upper) = max_rhs.checked_add(sum_rhs) else {
            return;
        };
        let step_idx = self.guard_steps.len();
        self.guard_steps.push(Step::Add(vec![
            (FactRef::Bank(max_idx), 1),
            (FactRef::Bank(sum_idx), 1),
        ]));
        self.register_slot(
            Cow::Owned(Ineq::var_le(min_var, min_upper)),
            false,
            FactRef::Step(step_idx),
        );
    }

    /// Works out the range of each variable from the ranges of the others in every fact, and
    /// adds each better limit as a fact: `4096 * q <= n` and `n <= 1000000000` give
    /// `q <= 244140`. For sums of many terms, whose elimination passes the cap.
    pub(crate) fn derive_ranges(&mut self) {
        const ROUNDS: usize = 2;
        for _ in 0..ROUNDS {
            let mut improved = false;
            for slot_id in 0..self.slots.len() {
                let slot = &self.slots[slot_id];
                let ineq = slot.ineq.as_ref().clone();
                if ineq.lhs.terms.len() < 2 || mentions_min_max(&ineq) || is_diff_shape(&ineq) {
                    continue;
                }
                let reversed = slot.is_eq.then(|| ineq.checked_neg()).flatten();
                for (side, weight) in [(Some(ineq), 1), (reversed, -1)] {
                    let Some(side) = side else {
                        continue;
                    };
                    for var in side.lhs.terms.keys() {
                        improved |= self.derive_limit(slot_id, weight, &side, var).is_some();
                    }
                }
            }
            if !improved {
                return;
            }
        }
    }

    /// The limit that `fact` puts on `var` when every other variable is at its own limit.
    fn derive_limit(
        &mut self,
        slot_id: usize,
        slot_weight: i128,
        fact: &Ineq,
        var: &Var,
    ) -> Option<()> {
        let coeff = *fact.lhs.terms.get(var)?;
        let mut weights = BTreeMap::from([(slot_id, slot_weight)]);
        let mut rhs = fact.rhs;
        for (other, &c) in &fact.lhs.terms {
            if other == var {
                continue;
            }
            // Both bounds are of the form `±other <= bound`.
            let (bound, combo) = if c < 0 {
                self.diff_graph.tightest_bound_upper(other)?
            } else {
                self.diff_graph.tightest_bound_lower(other)?
            };
            if combo.needs_round {
                return None;
            }
            let scale = c.checked_abs()?;
            rhs = rhs.checked_add(bound.checked_mul(scale)?)?;
            for (id, w) in combo.weights {
                let sum = weights.entry(id).or_insert(0);
                *sum = sum.checked_add(w.checked_mul(scale)?)?;
            }
        }
        let limit = rhs.div_euclid(coeff.checked_abs()?);
        let known = if coeff > 0 {
            self.diff_graph.tightest_bound_upper(var)
        } else {
            self.diff_graph.tightest_bound_lower(var)
        };
        if known.is_some_and(|(bound, _)| bound <= limit) {
            return None;
        }
        let mut combo = RawCombination::from_map(weights);
        combo.needs_round = coeff.abs() > 1;
        let fact_ref = self.append_guard_combo(&combo);
        let derived = Ineq::new(LinExpr::term(var.clone(), coeff.signum()), limit);
        self.register_slot(Cow::Owned(derived), false, fact_ref);
        Some(())
    }

    fn available_facts(&self) -> Vec<AvailableFact<'_>> {
        self.slots
            .iter()
            .enumerate()
            .map(|(id, slot)| AvailableFact {
                id,
                ineq: slot.ineq.as_ref(),
                is_eq: slot.is_eq,
            })
            .collect()
    }

    /// Iteratively opens guarded bank facts whose guards can be proved from already-open facts.
    /// Groups facts that share identical guard lists so each distinct guard is proved at most once.
    fn open_guards(&mut self) {
        let mut guard_groups: Vec<(Vec<Ineq>, Vec<usize>)> = Vec::new();
        for (bi, fact) in self.bank.facts.iter().enumerate() {
            if fact.guards.is_empty() {
                continue;
            }
            if let Some(group) = guard_groups.iter_mut().find(|(g, _)| *g == fact.guards) {
                group.1.push(bi);
            } else {
                guard_groups.push((fact.guards.clone(), vec![bi]));
            }
        }
        if guard_groups.is_empty() || self.diff_graph.find_negative_cycle().is_some() {
            return;
        }
        let mut group_opened = vec![false; guard_groups.len()];

        loop {
            let mut opened_any = false;
            // Fast pass: try opening guard groups with direct match + difference graph only.
            for (gi, (guards, members)) in guard_groups.iter().enumerate() {
                if !group_opened[gi] && self.try_open_group(guards, members, false) {
                    group_opened[gi] = true;
                    opened_any = true;
                }
            }
            if opened_any {
                if self.diff_graph.find_negative_cycle().is_some() {
                    return;
                }
                continue;
            }
            // Fallback pass: allow Fourier–Motzkin when general non-difference facts exist
            // (e.g. `_t2 == hi - lo` for midpoint division guard) or a guard touches MinInt/MaxInt.
            for (gi, (guards, members)) in guard_groups.iter().enumerate() {
                if !group_opened[gi]
                    && (self.has_general_non_diff || guards.iter().any(mentions_min_max))
                    && self.try_open_group(guards, members, true)
                {
                    group_opened[gi] = true;
                    opened_any = true;
                }
            }
            if !opened_any {
                break;
            }
        }
    }

    fn try_open_group(&mut self, guards: &[Ineq], members: &[usize], allow_fm: bool) -> bool {
        let mut combos = Vec::with_capacity(guards.len());
        for guard in guards {
            let Some(combo) = self.find_combination(guard, allow_fm, false) else {
                return false;
            };
            combos.push(combo);
        }

        let mut guard_proofs = Vec::with_capacity(combos.len());
        for combo in combos {
            guard_proofs.push(self.append_guard_combo(&combo));
        }
        for &bank_idx in members {
            let use_idx = self.guard_steps.len();
            self.guard_steps.push(Step::Use {
                fact: bank_idx,
                guard_proofs: guard_proofs.clone(),
            });
            self.opened_bank[bank_idx] = true;
            self.register_bank_slot(bank_idx, FactRef::Step(use_idx));
        }
        true
    }

    /// Appends steps for a guard proof into `self.guard_steps` and returns the resulting `FactRef`.
    pub(in crate::recipe) fn append_guard_combo(&mut self, combo: &RawCombination) -> FactRef {
        if !combo.needs_round && combo.weights.len() == 1 && combo.weights[0].1 == 1 {
            return self.slots[combo.weights[0].0].fact_ref;
        }
        let terms: Vec<(FactRef, i128)> = combo
            .weights
            .iter()
            .filter(|&&(_, w)| w != 0)
            .map(|&(id, w)| (self.slots[id].fact_ref, w))
            .collect();
        let add_idx = self.guard_steps.len();
        self.guard_steps.push(Step::Add(terms));
        if !combo.needs_round {
            return FactRef::Step(add_idx);
        }
        let round_idx = self.guard_steps.len();
        self.guard_steps.push(Step::Round(FactRef::Step(add_idx)));
        if combo.post_round_scale > 1 {
            let scale_idx = self.guard_steps.len();
            self.guard_steps.push(Step::Add(vec![(
                FactRef::Step(round_idx),
                combo.post_round_scale,
            )]));
            FactRef::Step(scale_idx)
        } else {
            FactRef::Step(round_idx)
        }
    }

    /// Runs the exact search tiers: direct match -> Bellman-Ford -> additive diff decomposition
    /// (+ defining-equality substitution) -> capped Fourier–Motzkin.
    fn find_combination(
        &mut self,
        goal: &Ineq,
        allow_fm: bool,
        allow_fm_contradiction: bool,
    ) -> Option<RawCombination> {
        if goal.lhs.is_zero() && goal.rhs >= 0 {
            return Some(RawCombination::empty());
        }
        if let Some(direct) = self.find_direct_match(goal) {
            return Some(direct);
        }
        if let Some(diff_combo) = self.diff_graph.prove(goal) {
            return Some(diff_combo);
        }
        if let Some(scaled_combo) = self.try_scaled_single_var(goal) {
            return Some(scaled_combo);
        }
        if let Some(decomp) = self.try_diff_decompose(goal) {
            return Some(decomp);
        }
        if let Some(subst) = self.try_eq_subst_diff(goal) {
            return Some(subst);
        }
        if !allow_fm {
            return None;
        }
        // Bellman-Ford is complete when both the goal and every open fact have difference shape
        // (and neither touches `MININT + MAXINT == -1`).
        if !self.has_general_non_diff && is_diff_shape(goal) && !mentions_min_max(goal) {
            return None;
        }
        let fm_result = {
            let available = self.available_facts();
            fourier_motzkin::prove_with_cap(&available, goal, self.fm_cap)
        };
        if let Some(combo) = fm_result {
            return Some(combo);
        }
        if allow_fm_contradiction && !goal.lhs.is_zero() && self.has_general_non_diff {
            if self.cached_fm_contradiction.is_none() {
                let contradiction = {
                    let available = self.available_facts();
                    fourier_motzkin::find_contradiction_with_cap(&available, self.fm_cap)
                };
                self.cached_fm_contradiction = Some(contradiction);
            }
            return self.cached_fm_contradiction.clone().flatten();
        }
        None
    }

    /// Proves a single-variable scaled goal (`k * v <= rhs`, `|k| > 1`) via `DiffGraph`.
    fn try_scaled_single_var(&mut self, goal: &Ineq) -> Option<RawCombination> {
        if goal.lhs.terms.len() != 1 {
            return None;
        }
        let (var, &coeff) = goal.lhs.terms.iter().next()?;
        if coeff.abs() <= 1 {
            return None;
        }
        let scale = coeff.checked_abs()?;
        let unit_rhs = goal.rhs.div_euclid(scale);
        let unit_goal = Ineq::new(LinExpr::term(var.clone(), coeff.signum()), unit_rhs);
        let combo = self.diff_graph.prove(&unit_goal)?;
        if combo.needs_round {
            return None;
        }
        let mut weights = Vec::with_capacity(combo.weights.len());
        for (fid, w) in combo.weights {
            weights.push((fid, w.checked_mul(scale)?));
        }
        Some(RawCombination::from_weights(weights))
    }

    /// Proves a small unit-coefficient goal (`±1` terms, 2..=4 variables) by partitioning it
    /// into difference queries answered directly by `DiffGraph` (e.g. `out.len - at <= MAXINT`).
    fn try_diff_decompose(&mut self, goal: &Ineq) -> Option<RawCombination> {
        let n = goal.lhs.terms.len();
        if !(2..=4).contains(&n) {
            return None;
        }
        let mut pos = Vec::with_capacity(n);
        let mut neg = Vec::with_capacity(n);
        for (var, &coeff) in &goal.lhs.terms {
            match coeff {
                1 => pos.push(var.clone()),
                -1 => neg.push(var.clone()),
                _ => return None,
            }
        }
        let mut parts = Vec::with_capacity(n);
        if !self.match_diff_terms(&pos, &neg, goal.rhs, &mut parts) {
            return None;
        }
        merge_raw_combinations(&parts)
    }

    fn match_diff_terms(
        &mut self,
        pos: &[Var],
        neg: &[Var],
        budget: i128,
        out: &mut Vec<RawCombination>,
    ) -> bool {
        if pos.is_empty() {
            let mut sum: i128 = 0;
            let saved = out.len();
            for n_var in neg {
                let Some((b, combo)) = self.diff_graph.tightest_bound_lower(n_var) else {
                    out.truncate(saved);
                    return false;
                };
                let Some(next) = sum.checked_add(b) else {
                    out.truncate(saved);
                    return false;
                };
                sum = next;
                out.push(combo);
            }
            if sum <= budget {
                return true;
            }
            out.truncate(saved);
            return false;
        }

        let p = &pos[0];
        let rest_pos = &pos[1..];
        for (ni, n_var) in neg.iter().enumerate() {
            if let Some((b, combo)) = self.diff_graph.tightest_bound_diff(p, n_var)
                && let Some(rem) = budget.checked_sub(b)
            {
                let mut rest_neg = Vec::with_capacity(neg.len() - 1);
                rest_neg.extend_from_slice(&neg[..ni]);
                rest_neg.extend_from_slice(&neg[ni + 1..]);
                out.push(combo);
                if self.match_diff_terms(rest_pos, &rest_neg, rem, out) {
                    return true;
                }
                out.pop();
            }
        }
        if let Some((b, combo)) = self.diff_graph.tightest_bound_upper(p)
            && let Some(rem) = budget.checked_sub(b)
        {
            out.push(combo);
            if self.match_diff_terms(rest_pos, neg, rem, out) {
                return true;
            }
            out.pop();
        }
        false
    }

    /// Eliminates one variable from `goal` using a 3+ variable defining equality (e.g.
    /// `d == a + b` or `t == at - d`) and solves the rewritten goal via `DiffGraph`.
    fn try_eq_subst_diff(&mut self, goal: &Ineq) -> Option<RawCombination> {
        if self.non_diff_eq_slots.is_empty() || goal.lhs.terms.len() > 3 {
            return None;
        }
        let eq_ids = self.non_diff_eq_slots.clone();
        for eq_id in eq_ids {
            let eq_ineq = self.slots[eq_id].ineq.as_ref().clone();
            for (var, &g_coeff) in &goal.lhs.terms {
                if g_coeff.abs() != 1 {
                    continue;
                }
                let Some(&e_coeff) = eq_ineq.lhs.terms.get(var) else {
                    continue;
                };
                if e_coeff.abs() != 1 {
                    continue;
                }
                // `G' = G - w * E` cancels `var` when `w = g_coeff * e_coeff`; then `G' + w * E == G`.
                let w = g_coeff * e_coeff;
                let mut new_lhs = goal.lhs.clone();
                if new_lhs.add_scaled(&eq_ineq.lhs, -w).is_none() {
                    continue;
                }
                let Some(new_rhs) = eq_ineq
                    .rhs
                    .checked_mul(w)
                    .and_then(|s| goal.rhs.checked_sub(s))
                else {
                    continue;
                };
                if new_lhs.terms.len() > 4 {
                    continue;
                }
                let rewritten = Ineq::new(new_lhs, new_rhs);
                if let Some((sub_combo, scale)) = self.find_direct_match_scaled(&rewritten)
                    && let Some(scaled_w) = w.checked_mul(scale)
                {
                    let eq_part = RawCombination::from_weights(vec![(eq_id, scaled_w)]);
                    return merge_raw_combinations(&[sub_combo, eq_part]);
                }
                let sub = self
                    .diff_graph
                    .prove(&rewritten)
                    .or_else(|| self.try_diff_decompose(&rewritten));
                if let Some(sub_combo) = sub {
                    let eq_part = RawCombination::from_weights(vec![(eq_id, w)]);
                    return merge_raw_combinations(&[sub_combo, eq_part]);
                }
            }
        }
        None
    }

    fn find_direct_match_scaled(&self, goal: &Ineq) -> Option<(RawCombination, i128)> {
        for (id, slot) in self.slots.iter().enumerate() {
            let body = slot.ineq.as_ref();
            if let Some(scale) = single_ineq_scale(body, goal) {
                return Some((RawCombination::from_weights(vec![(id, 1)]), scale));
            }
            if slot.is_eq
                && let Some(neg) = body.checked_neg()
                && let Some(scale) = single_ineq_scale(&neg, goal)
            {
                return Some((RawCombination::from_weights(vec![(id, -1)]), scale));
            }
        }
        None
    }

    fn find_direct_match(&self, goal: &Ineq) -> Option<RawCombination> {
        for (id, slot) in self.slots.iter().enumerate() {
            let body = slot.ineq.as_ref();
            if body.lhs.is_zero() {
                if body.rhs < 0 {
                    return Some(RawCombination::from_weights(vec![(id, 1)]));
                }
                if slot.is_eq && body.rhs > 0 {
                    return Some(RawCombination::from_weights(vec![(id, -1)]));
                }
            }
            if single_ineq_meets(body, goal) {
                return Some(RawCombination::from_weights(vec![(id, 1)]));
            }
            if slot.is_eq
                && let Some(neg) = body.checked_neg()
                && single_ineq_meets(&neg, goal)
            {
                return Some(RawCombination::from_weights(vec![(id, -1)]));
            }
        }
        None
    }

    /// Converts a `RawCombination` into a compact `Recipe` containing only referenced `guard_steps`.
    fn materialize_recipe(&self, combo: &RawCombination) -> Recipe {
        if !combo.needs_round && combo.weights.is_empty() {
            return Recipe::default();
        }
        if !combo.needs_round && combo.weights.len() == 1 && combo.weights[0].1 == 1 {
            let fref = self.slots[combo.weights[0].0].fact_ref;
            return match fref {
                FactRef::Bank(idx) => Recipe::bank(idx),
                FactRef::Step(step_idx) => {
                    let mut out_steps = Vec::new();
                    let mut remap = BTreeMap::new();
                    let mapped = self.compact_step(step_idx, &mut remap, &mut out_steps);
                    Recipe {
                        steps: out_steps,
                        result: Some(mapped),
                    }
                }
            };
        }

        let mut out_steps = Vec::new();
        let mut remap = BTreeMap::new();
        let mut add_terms = Vec::with_capacity(combo.weights.len());
        for &(id, weight) in &combo.weights {
            if weight == 0 {
                continue;
            }
            let mapped = self.compact_ref(self.slots[id].fact_ref, &mut remap, &mut out_steps);
            add_terms.push((mapped, weight));
        }

        let add_idx = out_steps.len();
        out_steps.push(Step::Add(add_terms));
        if combo.needs_round {
            let round_idx = out_steps.len();
            out_steps.push(Step::Round(FactRef::Step(add_idx)));
            if combo.post_round_scale > 1 {
                out_steps.push(Step::Add(vec![(
                    FactRef::Step(round_idx),
                    combo.post_round_scale,
                )]));
            }
        }
        Recipe::from_steps(out_steps)
    }

    fn compact_ref(
        &self,
        fref: FactRef,
        remap: &mut BTreeMap<usize, usize>,
        out_steps: &mut Vec<Step>,
    ) -> FactRef {
        match fref {
            FactRef::Bank(idx) => FactRef::Bank(idx),
            FactRef::Step(idx) => self.compact_step(idx, remap, out_steps),
        }
    }

    fn compact_step(
        &self,
        old_idx: usize,
        remap: &mut BTreeMap<usize, usize>,
        out_steps: &mut Vec<Step>,
    ) -> FactRef {
        if let Some(&new_idx) = remap.get(&old_idx) {
            return FactRef::Step(new_idx);
        }
        let cloned = match &self.guard_steps[old_idx] {
            Step::Add(terms) => {
                let mapped = terms
                    .iter()
                    .map(|&(r, w)| (self.compact_ref(r, remap, out_steps), w))
                    .collect();
                Step::Add(mapped)
            }
            Step::Round(r) => Step::Round(self.compact_ref(*r, remap, out_steps)),
            Step::Use { fact, guard_proofs } => {
                let mapped = guard_proofs
                    .iter()
                    .map(|&r| self.compact_ref(r, remap, out_steps))
                    .collect();
                Step::Use {
                    fact: *fact,
                    guard_proofs: mapped,
                }
            }
            Step::Mul(a, b) => Step::Mul(
                self.compact_ref(*a, remap, out_steps),
                self.compact_ref(*b, remap, out_steps),
            ),
        };
        let new_idx = out_steps.len();
        out_steps.push(cloned);
        remap.insert(old_idx, new_idx);
        FactRef::Step(new_idx)
    }
}

/// Proves a possibly-guarded target fact (`guards`, `body`, `is_eq`) against `bank`.
/// Temporarily pushes `guards` onto `bank` and truncates afterwards, matching `check_guarded_fact`.
pub(crate) fn prove_guarded_fact(
    bank: &mut FactBank,
    guards: &[Ineq],
    body: &Ineq,
    is_eq: bool,
) -> Option<FactProof> {
    let saved_len = bank.facts.len();
    for guard in guards {
        bank.facts.push(Fact {
            guards: Vec::new(),
            body: guard.clone(),
            is_eq: false,
        });
    }
    let proof = {
        let mut finder = RecipeFinder::new(bank);
        finder.prove_fact(body, is_eq)
    };
    bank.facts.truncate(saved_len);
    proof
}

fn merge_raw_combinations(parts: &[RawCombination]) -> Option<RawCombination> {
    let mut weights: BTreeMap<usize, i128> = BTreeMap::new();
    for part in parts {
        if part.needs_round {
            return None;
        }
        for &(id, w) in &part.weights {
            let next = weights.get(&id).copied().unwrap_or(0).checked_add(w)?;
            if next == 0 {
                weights.remove(&id);
            } else {
                weights.insert(id, next);
            }
        }
    }
    Some(RawCombination::from_map(weights))
}

fn is_diff_shape(ineq: &Ineq) -> bool {
    let mut iter = ineq.lhs.terms.values().copied();
    matches!(
        (iter.next(), iter.next(), iter.next()),
        (None, _, _)
            | (Some(1 | -1), None, _)
            | (Some(1), Some(-1), None)
            | (Some(-1), Some(1), None)
    )
}

fn mentions_min_max(ineq: &Ineq) -> bool {
    ineq.lhs.terms.keys().any(Var::is_min_or_max)
}

fn is_min_max_axiom(ineq: &Ineq) -> bool {
    !ineq.lhs.terms.is_empty() && ineq.lhs.terms.keys().all(Var::is_min_or_max)
}

fn single_ineq_meets(derived: &Ineq, goal: &Ineq) -> bool {
    single_ineq_scale(derived, goal).is_some()
}

fn single_ineq_scale(derived: &Ineq, goal: &Ineq) -> Option<i128> {
    if derived.lhs.terms.len() != goal.lhs.terms.len() {
        return None;
    }
    let Some((first_var, &first_goal)) = goal.lhs.terms.iter().next() else {
        return (goal.rhs >= 0).then_some(1);
    };
    let &first_derived = derived.lhs.terms.get(first_var)?;
    let rem = first_derived.checked_rem(first_goal)?;
    if rem != 0 {
        return None;
    }
    let scale = first_derived.checked_div(first_goal)?;
    if scale <= 0 {
        return None;
    }
    for (var, &g_coeff) in &goal.lhs.terms {
        let expected = g_coeff.checked_mul(scale)?;
        if derived.lhs.terms.get(var) != Some(&expected) {
            return None;
        }
    }
    let scaled_rhs = goal.rhs.checked_mul(scale)?;
    (derived.rhs <= scaled_rhs).then_some(scale)
}

#[cfg(test)]
mod tests {
    use denim_certify::linear::{
        BaseVar, FactBank, Ineq, LinExpr, PlacePath, Step, Var, check_dead, check_recipe,
    };

    use super::{DEFAULT_FM_CAP, RecipeFinder};

    fn local_var(id: usize) -> Var {
        Var::new(BaseVar::place_val(PlacePath::local(id)), 0)
    }

    #[test]
    fn diff_graph_finds_shortest_path_and_negative_cycle() {
        // Shortest path: 0 <= i, i - j <= -1, j == len  ==>  i - len <= -1 and len >= 1.
        let i = local_var(0);
        let j = local_var(1);
        let len = local_var(2);

        let mut bank = FactBank::new();
        bank.add_ineq(Ineq::var_ge(i.clone(), 0).unwrap());
        bank.add_ineq(Ineq::diff_le(i.clone(), j.clone(), -1));
        bank.add_eq(Ineq::diff_le(j.clone(), len.clone(), 0));

        let mut finder = RecipeFinder::new(&bank);
        let goal_lt = Ineq::diff_le(i.clone(), len.clone(), -1);
        let recipe_lt = finder.prove_ineq(&goal_lt).expect("shortest path recipe");
        assert!(check_recipe(&bank, &recipe_lt, &goal_lt));

        let goal_ge = Ineq::var_ge(len.clone(), 1).unwrap();
        let recipe_ge = finder.prove_ineq(&goal_ge).expect("anchored path recipe");
        assert!(check_recipe(&bank, &recipe_ge, &goal_ge));

        // Negative cycle: x - y <= -1, y - z <= 0, z - x <= 0  ==>  dead (0 <= -1).
        let mut dead_bank = FactBank::new();
        dead_bank.add_ineq(Ineq::diff_le(i.clone(), j.clone(), -1));
        dead_bank.add_ineq(Ineq::diff_le(j.clone(), len.clone(), 0));
        dead_bank.add_ineq(Ineq::diff_le(len, i, 0));

        let mut dead_finder = RecipeFinder::new(&dead_bank);
        let dead_recipe = dead_finder.prove_dead().expect("negative cycle recipe");
        assert!(check_dead(&dead_bank, &dead_recipe));
    }

    #[test]
    fn fourier_motzkin_finds_midpoint_with_round_step() {
        // Binary-search midpoint:
        // lo - hi <= -1, hi - len <= 0, diff == hi - lo,
        // guarded (diff >= 0 => 2 * half <= diff), mid == lo + half  ==>  mid - len <= -1.
        let lo = local_var(0);
        let hi = local_var(1);
        let diff = local_var(2);
        let half = local_var(3);
        let mid = local_var(4);
        let len = local_var(5);

        let mut bank = FactBank::new();
        bank.add_ineq(Ineq::diff_le(lo.clone(), hi.clone(), -1));
        bank.add_ineq(Ineq::diff_le(hi.clone(), len.clone(), 0));

        let mut diff_eq = LinExpr::single(diff.clone());
        diff_eq.add_term(hi, -1);
        diff_eq.add_term(lo.clone(), 1);
        bank.add_eq(Ineq::new(diff_eq, 0));

        let mut div_lhs = LinExpr::term(half.clone(), 2);
        div_lhs.add_term(diff.clone(), -1);
        bank.add_guarded(
            vec![Ineq::var_ge(diff, 0).unwrap()],
            Ineq::new(div_lhs, 0),
            false,
        );

        let mut mid_eq = LinExpr::single(mid.clone());
        mid_eq.add_term(lo, -1);
        mid_eq.add_term(half, -1);
        bank.add_eq(Ineq::new(mid_eq, 0));

        let goal = Ineq::diff_le(mid, len, -1);
        let mut finder = RecipeFinder::new(&bank);
        let recipe = finder.prove_ineq(&goal).expect("midpoint recipe");
        assert!(
            recipe.steps.iter().any(|s| matches!(s, Step::Round(_))),
            "expected a Round step in midpoint recipe: {recipe:?}"
        );
        assert!(check_recipe(&bank, &recipe, &goal));
    }

    #[test]
    fn fourier_motzkin_gives_up_cleanly_past_cap() {
        // A chain of 2-variable non-difference inequalities requiring multiple FM steps:
        // 2*x0 <= x1, 2*x1 <= x2, 2*x2 <= x3, 2*x3 <= x4, x4 <= 15  ==>  x0 <= 0.
        let vars: Vec<Var> = (0..5).map(local_var).collect();
        let mut bank = FactBank::new();
        for k in 0..4 {
            let mut lhs = LinExpr::term(vars[k].clone(), 2);
            lhs.add_term(vars[k + 1].clone(), -1);
            bank.add_ineq(Ineq::new(lhs, 0));
        }
        bank.add_ineq(Ineq::var_le(vars[4].clone(), 15));

        let goal = Ineq::var_le(vars[0].clone(), 0);

        // Tight cap gives up cleanly without panicking.
        let mut capped = RecipeFinder::with_cap(&bank, 2);
        assert!(capped.prove_ineq(&goal).is_none());

        // Default cap solves the exact same problem and passes the trusted checker.
        let mut full = RecipeFinder::with_cap(&bank, DEFAULT_FM_CAP);
        let recipe = full.prove_ineq(&goal).expect("uncapped recipe");
        assert!(check_recipe(&bank, &recipe, &goal));
    }

    #[test]
    fn diff_decompose_and_eq_subst_prove_minint_and_sub_overflow_without_fm() {
        // Proves `MININT - sym <= -257`, `MININT + at - len <= 0` (via `MININT + MAXINT == -1`),
        // `len - at - MAXINT <= 0`, `0 <= d` (from `d == a + b`), and `t - len <= -1`
        // (from `t == at - d`) even when FM cap is 0.
        let sym = local_var(0);
        let at = local_var(1);
        let len = local_var(2);
        let a = local_var(3);
        let b = local_var(4);
        let d = local_var(5);
        let t = local_var(6);

        let mut bank = FactBank::new();
        bank.add_ineq(Ineq::var_ge(sym.clone(), 0).unwrap());
        bank.add_ineq(Ineq::var_ge(at.clone(), 0).unwrap());
        bank.add_ineq(Ineq::diff_le(at.clone(), Var::max_int(), 0));
        bank.add_ineq(Ineq::var_ge(len.clone(), 0).unwrap());
        bank.add_ineq(Ineq::diff_le(len.clone(), Var::max_int(), 0));
        bank.add_ineq(Ineq::var_ge(a.clone(), 0).unwrap());
        bank.add_ineq(Ineq::var_ge(b.clone(), 0).unwrap());

        let mut d_eq = LinExpr::single(d.clone());
        d_eq.add_term(a, -1);
        d_eq.add_term(b, -1);
        bank.add_eq(Ineq::new(d_eq, 0));

        let mut t_eq = LinExpr::single(t.clone());
        t_eq.add_term(at.clone(), -1);
        t_eq.add_term(d.clone(), 1);
        bank.add_eq(Ineq::new(t_eq, 0));

        let mut finder = RecipeFinder::with_cap(&bank, 0);

        let g_sym = Ineq::diff_le(Var::min_int(), sym, -257);
        let r_sym = finder.prove_ineq(&g_sym).expect("MININT - sym <= -257");
        assert!(check_recipe(&bank, &r_sym, &g_sym));

        let mut g_min_sub = LinExpr::single(Var::min_int());
        g_min_sub.add_term(at.clone(), 1);
        g_min_sub.add_term(len.clone(), -1);
        let g_min_sub = Ineq::new(g_min_sub, 0);
        let r_min_sub = finder
            .prove_ineq(&g_min_sub)
            .expect("MININT + at - len <= 0");
        assert!(check_recipe(&bank, &r_min_sub, &g_min_sub));

        let mut g_max_sub = LinExpr::single(len.clone());
        g_max_sub.add_term(at.clone(), -1);
        g_max_sub.add_term(Var::max_int(), -1);
        let g_max_sub = Ineq::new(g_max_sub, 0);
        let r_max_sub = finder
            .prove_ineq(&g_max_sub)
            .expect("len - at - MAXINT <= 0");
        assert!(check_recipe(&bank, &r_max_sub, &g_max_sub));

        let g_d_ge = Ineq::var_ge(d.clone(), 0).unwrap();
        let r_d_ge = finder.prove_ineq(&g_d_ge).expect("d >= 0");
        assert!(check_recipe(&bank, &r_d_ge, &g_d_ge));

        // Now add `at - len <= -1` and `d >= 0` and prove `t - len <= -1` via `t == at - d`.
        bank.add_ineq(Ineq::diff_le(at, len.clone(), -1));
        bank.add_ineq(g_d_ge);
        let mut finder2 = RecipeFinder::with_cap(&bank, 0);
        let g_t_lt = Ineq::diff_le(t, len, -1);
        let r_t_lt = finder2.prove_ineq(&g_t_lt).expect("t - len <= -1");
        assert!(check_recipe(&bank, &r_t_lt, &g_t_lt));
    }
}
