//! Proof recipes: replays the steps of a proof over known facts and checks that they reach the goal.

use super::facts::{Affine, FactBank, Ineq, LinExpr};
use super::vars::Var;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FactRef {
    Bank(usize),
    Step(usize),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Step {
    Add(Vec<(FactRef, i128)>),
    Round(FactRef),
    Use {
        fact: usize,
        guard_proofs: Vec<FactRef>,
    },
    Mul(FactRef, FactRef),
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Recipe {
    pub steps: Vec<Step>,
    pub result: Option<FactRef>,
}

impl Recipe {
    #[must_use]
    pub const fn bank(idx: usize) -> Self {
        Self {
            steps: Vec::new(),
            result: Some(FactRef::Bank(idx)),
        }
    }

    #[must_use]
    pub const fn from_steps(steps: Vec<Step>) -> Self {
        Self {
            steps,
            result: None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FactProof {
    pub body: Recipe,
    pub neg_body: Option<Recipe>,
}

impl FactProof {
    #[must_use]
    pub const fn single(body: Recipe) -> Self {
        Self {
            body,
            neg_body: None,
        }
    }

    #[must_use]
    pub const fn both(body: Recipe, neg_body: Recipe) -> Self {
        Self {
            body,
            neg_body: Some(neg_body),
        }
    }
}

#[derive(Debug, Clone)]
struct DerivedFact {
    ineq: Ineq,
    is_eq: bool,
}

#[must_use]
pub fn check_recipe(bank: &FactBank, recipe: &Recipe, goal: &Ineq) -> bool {
    if bank.version_overflow {
        return false;
    }
    let Some(derived) = run_steps(bank, &recipe.steps) else {
        return false;
    };
    let final_ref = match recipe.result {
        Some(r) => r,
        None => match derived.len().checked_sub(1) {
            Some(last) => FactRef::Step(last),
            None => return goal.lhs.is_zero() && goal.rhs >= 0,
        },
    };
    let Some(final_fact) = lookup_unguarded(bank, &derived, final_ref) else {
        return false;
    };
    derived_meets_ineq(&final_fact, goal)
}

#[must_use]
pub fn check_dead(bank: &FactBank, recipe: &Recipe) -> bool {
    check_recipe(bank, recipe, &Ineq::constant(-1))
}

#[must_use]
pub fn check_guarded_fact(
    bank: &mut FactBank,
    guards: &[Ineq],
    body: &Ineq,
    is_eq: bool,
    proof: &FactProof,
) -> bool {
    let saved_len = bank.facts.len();
    for guard in guards {
        bank.facts.push(super::facts::Fact {
            guards: Vec::new(),
            body: guard.clone(),
            is_eq: false,
        });
    }
    let ok = if !is_eq {
        check_recipe(bank, &proof.body, body)
    } else if let Some(neg_recipe) = &proof.neg_body {
        body.checked_neg().is_some_and(|neg| {
            check_recipe(bank, &proof.body, body) && check_recipe(bank, neg_recipe, &neg)
        })
    } else {
        check_eq_recipe(bank, &proof.body, body)
    };
    bank.facts.truncate(saved_len);
    ok
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NeProof {
    Contradiction(Recipe),
    Lt(Recipe),
    Gt(Recipe),
    FromBank {
        ne_idx: usize,
        guard_proofs: Vec<Recipe>,
        negated: bool,
        eq_proof: Option<FactProof>,
    },
}

#[must_use]
pub fn check_ne_proof(bank: &FactBank, lhs: &Affine, rhs: &Affine, proof: &NeProof) -> bool {
    if bank.version_overflow {
        return false;
    }
    match proof {
        NeProof::Contradiction(recipe) => check_dead(bank, recipe),
        NeProof::Lt(recipe) => lhs
            .lt(rhs)
            .is_some_and(|goal| check_recipe(bank, recipe, &goal)),
        NeProof::Gt(recipe) => rhs
            .lt(lhs)
            .is_some_and(|goal| check_recipe(bank, recipe, &goal)),
        NeProof::FromBank {
            ne_idx,
            guard_proofs,
            negated,
            eq_proof,
        } => {
            let Some(nf) = bank.ne_facts.get(*ne_idx) else {
                return false;
            };
            if guard_proofs.len() != nf.guards.len() {
                return false;
            }
            for (guard, recipe) in nf.guards.iter().zip(guard_proofs.iter()) {
                if !check_recipe(bank, recipe, guard) {
                    return false;
                }
            }
            let Some(goal_diff) = lhs.checked_sub(rhs) else {
                return false;
            };
            let Some(ne_diff) = nf.lhs.checked_sub(&nf.rhs) else {
                return false;
            };
            let combined = if *negated {
                goal_diff.checked_add(&ne_diff)
            } else {
                goal_diff.checked_sub(&ne_diff)
            };
            let Some(combined) = combined else {
                return false;
            };
            let Some(rhs_const) = combined.constant.checked_neg() else {
                return false;
            };
            let eq_ineq = Ineq::new(combined.expr, rhs_const);
            match eq_proof {
                None => eq_ineq.lhs.is_zero() && eq_ineq.rhs == 0,
                Some(fp) => {
                    if let Some(neg_recipe) = &fp.neg_body {
                        eq_ineq.checked_neg().is_some_and(|neg| {
                            check_recipe(bank, &fp.body, &eq_ineq)
                                && check_recipe(bank, neg_recipe, &neg)
                        })
                    } else {
                        check_eq_recipe(bank, &fp.body, &eq_ineq)
                    }
                }
            }
        }
    }
}

#[must_use]
pub fn check_guarded_ne(
    bank: &mut FactBank,
    guards: &[Ineq],
    lhs: &Affine,
    rhs: &Affine,
    proof: &NeProof,
) -> bool {
    let saved_len = bank.facts.len();
    for guard in guards {
        bank.facts.push(super::facts::Fact {
            guards: Vec::new(),
            body: guard.clone(),
            is_eq: false,
        });
    }
    let ok = check_ne_proof(bank, lhs, rhs, proof);
    bank.facts.truncate(saved_len);
    ok
}

fn check_eq_recipe(bank: &FactBank, recipe: &Recipe, goal: &Ineq) -> bool {
    if bank.version_overflow {
        return false;
    }
    let Some(derived) = run_steps(bank, &recipe.steps) else {
        return false;
    };
    let final_ref = match recipe.result {
        Some(r) => r,
        None => match derived.len().checked_sub(1) {
            Some(last) => FactRef::Step(last),
            None => return goal.lhs.is_zero() && goal.rhs == 0,
        },
    };
    let Some(final_fact) = lookup_unguarded(bank, &derived, final_ref) else {
        return false;
    };
    if is_contradiction(&final_fact) {
        return true;
    }
    let Some(neg_goal) = goal.checked_neg() else {
        return false;
    };
    final_fact.is_eq
        && derived_meets_ineq(&final_fact, goal)
        && derived_meets_ineq(&final_fact, &neg_goal)
}

fn run_steps(bank: &FactBank, steps: &[Step]) -> Option<Vec<DerivedFact>> {
    let mut derived = Vec::with_capacity(steps.len());
    for step in steps {
        let next = match step {
            Step::Add(terms) => eval_add(bank, &derived, terms)?,
            Step::Round(fref) => eval_round(bank, &derived, *fref)?,
            Step::Use { fact, guard_proofs } => eval_use(bank, &derived, *fact, guard_proofs)?,
            Step::Mul(a, b) => eval_mul(bank, &derived, *a, *b)?,
        };
        derived.push(next);
    }
    Some(derived)
}

fn lookup_unguarded(
    bank: &FactBank,
    derived: &[DerivedFact],
    fref: FactRef,
) -> Option<DerivedFact> {
    match fref {
        FactRef::Bank(idx) => {
            let f = bank.facts.get(idx)?;
            if !f.guards.is_empty() {
                return None;
            }
            Some(DerivedFact {
                ineq: f.body.clone(),
                is_eq: f.is_eq,
            })
        }
        FactRef::Step(idx) => derived.get(idx).cloned(),
    }
}

fn eval_add(
    bank: &FactBank,
    derived: &[DerivedFact],
    terms: &[(FactRef, i128)],
) -> Option<DerivedFact> {
    let mut lhs = LinExpr::zero();
    let mut rhs: i128 = 0;
    let mut all_eq = true;
    for &(fref, weight) in terms {
        if weight == 0 {
            continue;
        }
        let fact = lookup_unguarded(bank, derived, fref)?;
        if !fact.is_eq && weight < 0 {
            return None;
        }
        if !fact.is_eq {
            all_eq = false;
        }
        lhs.add_scaled(&fact.ineq.lhs, weight)?;
        let scaled_rhs = fact.ineq.rhs.checked_mul(weight)?;
        rhs = rhs.checked_add(scaled_rhs)?;
    }
    Some(DerivedFact {
        ineq: Ineq::new(lhs, rhs),
        is_eq: all_eq,
    })
}

fn eval_round(bank: &FactBank, derived: &[DerivedFact], fref: FactRef) -> Option<DerivedFact> {
    let fact = lookup_unguarded(bank, derived, fref)?;
    let mut g: u128 = 0;
    for &coeff in fact.ineq.lhs.terms.values() {
        g = gcd_u128(g, coeff.unsigned_abs());
    }
    if g == 0 {
        return None;
    }
    let g_i128 = i128::try_from(g).ok()?;
    let mut lhs = LinExpr::zero();
    for (var, &coeff) in &fact.ineq.lhs.terms {
        lhs.terms.insert(var.clone(), coeff.checked_div(g_i128)?);
    }
    let rhs = fact.ineq.rhs.checked_div_euclid(g_i128)?;
    Some(DerivedFact {
        ineq: Ineq::new(lhs, rhs),
        is_eq: false,
    })
}

fn eval_use(
    bank: &FactBank,
    derived: &[DerivedFact],
    fact_idx: usize,
    guard_proofs: &[FactRef],
) -> Option<DerivedFact> {
    let fact = bank.facts.get(fact_idx)?;
    if fact.guards.len() != guard_proofs.len() {
        return None;
    }
    for (guard, &proof_ref) in fact.guards.iter().zip(guard_proofs.iter()) {
        let candidate = lookup_unguarded(bank, derived, proof_ref)?;
        if !derived_meets_ineq(&candidate, guard) {
            return None;
        }
    }
    Some(DerivedFact {
        ineq: fact.body.clone(),
        is_eq: fact.is_eq,
    })
}

fn eval_mul(
    bank: &FactBank,
    derived: &[DerivedFact],
    a_ref: FactRef,
    b_ref: FactRef,
) -> Option<DerivedFact> {
    let fa = lookup_unguarded(bank, derived, a_ref)?;
    let fb = lookup_unguarded(bank, derived, b_ref)?;
    if fa.ineq.lhs.terms.keys().any(Var::is_prod) || fb.ineq.lhs.terms.keys().any(Var::is_prod) {
        return None;
    }
    let rhs = fa.ineq.rhs.checked_mul(fb.ineq.rhs)?;
    let mut lhs = LinExpr::zero();
    lhs.add_scaled(&fa.ineq.lhs, fb.ineq.rhs)?;
    lhs.add_scaled(&fb.ineq.lhs, fa.ineq.rhs)?;
    for (va, &ca) in &fa.ineq.lhs.terms {
        for (vb, &cb) in &fb.ineq.lhs.terms {
            let prod_var = Var::prod(va, vb)?;
            let neg_coeff = ca.checked_mul(cb)?.checked_neg()?;
            lhs.add_term(prod_var, neg_coeff)?;
        }
    }
    Some(DerivedFact {
        ineq: Ineq::new(lhs, rhs),
        is_eq: false,
    })
}

fn is_contradiction(fact: &DerivedFact) -> bool {
    if !fact.ineq.lhs.is_zero() {
        return false;
    }
    fact.ineq.rhs < 0 || (fact.is_eq && fact.ineq.rhs != 0)
}

fn derived_meets_ineq(derived: &DerivedFact, goal: &Ineq) -> bool {
    if is_contradiction(derived) {
        return true;
    }
    if ineq_meets_ineq(&derived.ineq, goal) {
        return true;
    }
    if derived.is_eq
        && let Some(neg) = derived.ineq.checked_neg()
        && ineq_meets_ineq(&neg, goal)
    {
        return true;
    }
    false
}

fn ineq_meets_ineq(derived: &Ineq, goal: &Ineq) -> bool {
    if goal.lhs.is_zero() {
        return goal.rhs >= 0;
    }
    if derived.lhs.terms.len() != goal.lhs.terms.len() {
        return false;
    }
    let Some((first_var, &first_goal)) = goal.lhs.terms.iter().next() else {
        return false;
    };
    let Some(&first_derived) = derived.lhs.terms.get(first_var) else {
        return false;
    };
    let Some(rem) = first_derived.checked_rem(first_goal) else {
        return false;
    };
    if rem != 0 {
        return false;
    }
    let Some(scale) = first_derived.checked_div(first_goal) else {
        return false;
    };
    if scale <= 0 {
        return false;
    }
    for (var, &g_coeff) in &goal.lhs.terms {
        let Some(expected) = g_coeff.checked_mul(scale) else {
            return false;
        };
        if derived.lhs.terms.get(var) != Some(&expected) {
            return false;
        }
    }
    let Some(scaled_rhs) = goal.rhs.checked_mul(scale) else {
        return false;
    };
    derived.rhs <= scaled_rhs
}

const fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}
