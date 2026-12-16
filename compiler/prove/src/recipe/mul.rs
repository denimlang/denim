//! Non-linear product step (`Step::Mul`) search for `RecipeFinder`.
//!
//! Invoked only when linear search fails on a goal that involves a product term `x * y`
//! (either directly in the goal or linked via open defining equalities).

use std::borrow::Cow;
use std::collections::{BTreeSet, VecDeque};

use denim_certify::linear::{FactRef, Ineq, LinExpr, Step, Var};

use super::RecipeFinder;

struct BoundFact {
    ineq: Ineq,
    fref: FactRef,
    /// Tight bound `rhs` of `var <= rhs` (for upper) or `-var <= rhs` (for lower).
    rhs: i128,
}

pub(super) fn seed_mul_facts_for_goal(finder: &mut RecipeFinder<'_>, goal: &Ineq) -> bool {
    let prods = collect_goal_product_vars(finder, goal);
    if prods.is_empty() {
        return false;
    }
    let existing_prods = collect_existing_product_vars(finder);
    let slots_before = finder.slots.len();
    for prod_var in prods {
        if !finder.mul_seeded.insert(prod_var.clone()) {
            continue;
        }
        let Some((a, b)) = prod_var.as_prod() else {
            continue;
        };
        let va = Var::Single(a.clone());
        let vb = Var::Single(b.clone());
        seed_interval_products(finder, &va, &vb);
        seed_relational_products(finder, &prod_var, &va, &vb, &existing_prods);
    }
    finder.slots.len() > slots_before
}

fn collect_goal_product_vars(finder: &RecipeFinder<'_>, goal: &Ineq) -> Vec<Var> {
    let mut found = BTreeSet::new();
    let mut visited = BTreeSet::new();
    let mut frontier: VecDeque<(Var, u8)> = VecDeque::new();
    for var in goal.lhs.terms.keys() {
        if var.is_prod() {
            if !finder.mul_seeded.contains(var) {
                found.insert(var.clone());
            }
        } else if visited.insert(var.clone()) {
            frontier.push_back((var.clone(), 0));
        }
    }
    while let Some((cur, depth)) = frontier.pop_front() {
        if depth >= 2 {
            continue;
        }
        for slot in &finder.slots {
            if !slot.is_eq || slot.ineq.lhs.terms.len() > 4 {
                continue;
            }
            if !slot.ineq.lhs.terms.contains_key(&cur) {
                continue;
            }
            for other in slot.ineq.lhs.terms.keys() {
                if other.is_prod() {
                    if !finder.mul_seeded.contains(other) {
                        found.insert(other.clone());
                    }
                } else if visited.insert(other.clone()) {
                    frontier.push_back((other.clone(), depth + 1));
                }
            }
        }
    }
    found.into_iter().collect()
}

fn collect_existing_product_vars(finder: &RecipeFinder<'_>) -> Vec<Var> {
    let mut prods = BTreeSet::new();
    for slot in &finder.slots {
        for var in slot.ineq.lhs.terms.keys() {
            if var.is_prod() {
                prods.insert(var.clone());
            }
        }
    }
    prods.into_iter().collect()
}

fn query_lower_bound(finder: &mut RecipeFinder<'_>, var: &Var) -> Option<BoundFact> {
    let (rhs, combo) = finder.diff_graph.tightest_bound_lower(var)?;
    let fref = finder.append_guard_combo(&combo);
    let ineq = Ineq::new(LinExpr::term(var.clone(), -1), rhs);
    Some(BoundFact { ineq, fref, rhs })
}

fn query_upper_bound(finder: &mut RecipeFinder<'_>, var: &Var) -> Option<BoundFact> {
    let (rhs, combo) = finder.diff_graph.tightest_bound_upper(var)?;
    let fref = finder.append_guard_combo(&combo);
    let ineq = Ineq::var_le(var.clone(), rhs);
    Some(BoundFact { ineq, fref, rhs })
}

fn seed_interval_products(finder: &mut RecipeFinder<'_>, va: &Var, vb: &Var) {
    let a_lo = query_lower_bound(finder, va);
    let a_hi = query_upper_bound(finder, va);
    let b_lo = query_lower_bound(finder, vb);
    let b_hi = query_upper_bound(finder, vb);

    let a_bounds: Vec<&BoundFact> = [a_lo.as_ref(), a_hi.as_ref()]
        .into_iter()
        .flatten()
        .collect();
    let b_bounds: Vec<&BoundFact> = [b_lo.as_ref(), b_hi.as_ref()]
        .into_iter()
        .flatten()
        .collect();

    for ba in &a_bounds {
        for bb in &b_bounds {
            let Some(mul_ineq) = mul_linear_ineqs(&ba.ineq, &bb.ineq) else {
                continue;
            };
            let mul_ref = push_step(finder, Step::Mul(ba.fref, bb.fref));
            finder.register_slot(Cow::Owned(mul_ineq.clone()), false, mul_ref);
            project_mccormick_to_unit(
                finder,
                &mul_ineq,
                mul_ref,
                va,
                vb,
                a_lo.as_ref(),
                a_hi.as_ref(),
                b_lo.as_ref(),
                b_hi.as_ref(),
            );
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn project_mccormick_to_unit(
    finder: &mut RecipeFinder<'_>,
    mul_ineq: &Ineq,
    mul_ref: FactRef,
    va: &Var,
    vb: &Var,
    a_lo: Option<&BoundFact>,
    a_hi: Option<&BoundFact>,
    b_lo: Option<&BoundFact>,
    b_hi: Option<&BoundFact>,
) {
    let mut terms = vec![(mul_ref, 1i128)];
    let mut lhs = mul_ineq.lhs.clone();
    let mut rhs = mul_ineq.rhs;
    for (var, lo, hi) in [(va, a_lo, a_hi), (vb, b_lo, b_hi)] {
        let Some(&coeff) = lhs.terms.get(var) else {
            continue;
        };
        if coeff == 0 {
            continue;
        }
        let chosen = if coeff > 0 { lo } else { hi };
        let Some(bf) = chosen else {
            return;
        };
        let Some(weight) = coeff.checked_abs() else {
            return;
        };
        let Some(add_rhs) = bf.rhs.checked_mul(weight) else {
            return;
        };
        let Some(next_rhs) = rhs.checked_add(add_rhs) else {
            return;
        };
        if lhs.add_scaled(&bf.ineq.lhs, weight).is_none() {
            return;
        }
        rhs = next_rhs;
        terms.push((bf.fref, weight));
    }
    if terms.len() == 1 {
        return;
    }
    let unit_ref = push_step(finder, Step::Add(terms));
    finder.register_slot(Cow::Owned(Ineq::new(lhs, rhs)), false, unit_ref);
}

fn seed_relational_products(
    finder: &mut RecipeFinder<'_>,
    prod_var: &Var,
    va: &Var,
    vb: &Var,
    existing_prods: &[Var],
) {
    let mut seen_pairs: BTreeSet<(Var, Var, Var)> = BTreeSet::new();
    for other_prod in existing_prods {
        if other_prod == prod_var {
            continue;
        }
        let Some((ou, ov)) = other_prod.as_prod() else {
            continue;
        };
        let vu = Var::Single(ou.clone());
        let vv = Var::Single(ov.clone());
        let candidates = [
            (va, vb, &vu, &vv),
            (va, vb, &vv, &vu),
            (vb, va, &vu, &vv),
            (vb, va, &vv, &vu),
        ];
        for (my_var, shared, other_var, other_shared) in candidates {
            if shared != other_shared || my_var == other_var {
                continue;
            }
            if !seen_pairs.insert((shared.clone(), my_var.clone(), other_var.clone())) {
                continue;
            }
            seed_shared_factor_relation(finder, shared, my_var, other_var);
        }
    }
}

fn seed_shared_factor_relation(
    finder: &mut RecipeFinder<'_>,
    shared: &Var,
    my_var: &Var,
    other_var: &Var,
) {
    if let Some(shared_lo) = query_lower_bound(finder, shared)
        && shared_lo.rhs <= 0
    {
        for (dst, src) in [(my_var, other_var), (other_var, my_var)] {
            emit_relational_mul(finder, dst, src, shared, &shared_lo, true);
        }
    }
    if let Some(shared_hi) = query_upper_bound(finder, shared)
        && shared_hi.rhs <= 0
    {
        for (dst, src) in [(my_var, other_var), (other_var, my_var)] {
            emit_relational_mul(finder, dst, src, shared, &shared_hi, false);
        }
    }
}

fn emit_relational_mul(
    finder: &mut RecipeFinder<'_>,
    dst: &Var,
    src: &Var,
    shared: &Var,
    shared_bound: &BoundFact,
    is_nonneg_shared: bool,
) {
    let Some((k, diff_combo)) = finder.diff_graph.tightest_bound_diff(dst, src) else {
        return;
    };
    let diff_ref = finder.append_guard_combo(&diff_combo);
    let diff_ineq = Ineq::diff_le(dst.clone(), src.clone(), k);
    let Some(mul_ineq) = mul_linear_ineqs(&diff_ineq, &shared_bound.ineq) else {
        return;
    };
    let mul_ref = push_step(finder, Step::Mul(diff_ref, shared_bound.fref));

    // Cancel `s_abs * (dst - src)` using `s_abs * (dst - src <= k)` where `s_abs = -shared_bound.rhs >= 0`.
    let Some(s_abs) = shared_bound.rhs.checked_neg() else {
        return;
    };
    let (clean_ineq, clean_ref) = if s_abs > 0 {
        let mut lhs = mul_ineq.lhs;
        if lhs.add_scaled(&diff_ineq.lhs, s_abs).is_none() {
            return;
        }
        let Some(add_rhs) = diff_ineq.rhs.checked_mul(s_abs) else {
            return;
        };
        let Some(rhs) = mul_ineq.rhs.checked_add(add_rhs) else {
            return;
        };
        let step_ref = push_step(finder, Step::Add(vec![(mul_ref, 1), (diff_ref, s_abs)]));
        (Ineq::new(lhs, rhs), step_ref)
    } else {
        (mul_ineq, mul_ref)
    };
    finder.register_slot(Cow::Owned(clean_ineq.clone()), false, clean_ref);

    // When `k < 0`, also project out the `(-k) * shared` term using `shared_bound` so `DiffGraph`
    // gets a direct 2-term edge `(dst * shared) - (src * shared) <= k * s_abs` (or mirrored sign).
    if k < 0
        && let Some(neg_k) = k.checked_neg()
    {
        let mut lhs = clean_ineq.lhs;
        if lhs.add_scaled(&shared_bound.ineq.lhs, neg_k).is_some()
            && let Some(add_rhs) = shared_bound.rhs.checked_mul(neg_k)
            && let Some(rhs) = clean_ineq.rhs.checked_add(add_rhs)
        {
            debug_assert!(
                !lhs.terms.contains_key(shared),
                "expected shared factor to cancel (is_nonneg_shared={is_nonneg_shared})"
            );
            let edge_ref = push_step(
                finder,
                Step::Add(vec![(clean_ref, 1), (shared_bound.fref, neg_k)]),
            );
            finder.register_slot(Cow::Owned(Ineq::new(lhs, rhs)), false, edge_ref);
        }
    }
}

fn push_step(finder: &mut RecipeFinder<'_>, step: Step) -> FactRef {
    let idx = finder.guard_steps.len();
    finder.guard_steps.push(step);
    FactRef::Step(idx)
}

fn mul_linear_ineqs(fa: &Ineq, fb: &Ineq) -> Option<Ineq> {
    if fa.lhs.terms.keys().any(Var::is_prod) || fb.lhs.terms.keys().any(Var::is_prod) {
        return None;
    }
    let rhs = fa.rhs.checked_mul(fb.rhs)?;
    let mut lhs = LinExpr::zero();
    lhs.add_scaled(&fa.lhs, fb.rhs)?;
    lhs.add_scaled(&fb.lhs, fa.rhs)?;
    for (va, &ca) in &fa.lhs.terms {
        for (vb, &cb) in &fb.lhs.terms {
            let prod_var = Var::prod(va, vb)?;
            let neg_coeff = ca.checked_mul(cb)?.checked_neg()?;
            lhs.add_term(prod_var, neg_coeff)?;
        }
    }
    Some(Ineq::new(lhs, rhs))
}
