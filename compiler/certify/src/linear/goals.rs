//! What must be proved before a runtime check may go, and the certificate that proves it.

use denim_mir::{CheckFact, MirModule, MirType, Operand};
use denim_sema::{BinaryOp, IntKind};

use super::facts::{Affine, FactBank, Ineq, int_kind_bounds_ineqs};
use super::recipe::{NeProof, Recipe, check_dead, check_ne_proof, check_recipe};
use super::vars::{BaseVar, PlacePath, Var};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Goal {
    All(Vec<Ineq>),
    Any(Vec<Ineq>),
    AnyAll(Vec<Vec<Ineq>>),
    Dead,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckCert {
    pub branch: usize,
    pub recipes: Vec<Recipe>,
    pub ne_proof: Option<NeProof>,
}

impl CheckCert {
    #[must_use]
    pub const fn all(recipes: Vec<Recipe>) -> Self {
        Self {
            branch: 0,
            recipes,
            ne_proof: None,
        }
    }

    #[must_use]
    pub fn choice(branch: usize, recipe: Recipe) -> Self {
        Self {
            branch,
            recipes: vec![recipe],
            ne_proof: None,
        }
    }

    #[must_use]
    pub const fn ne(proof: NeProof) -> Self {
        Self {
            branch: 0,
            recipes: Vec::new(),
            ne_proof: Some(proof),
        }
    }
}

#[must_use]
pub fn operand_affine(bank: &FactBank, op: &Operand, mir: &MirModule) -> Option<Affine> {
    match op {
        Operand::ConstInt(v, _) => Some(Affine::constant(*v)),
        Operand::ConstIntLimit { is_max, .. } => Some(Affine::var(if *is_max {
            Var::max_int()
        } else {
            Var::min_int()
        })),
        Operand::ConstBool(b) => Some(Affine::constant(i128::from(*b))),
        Operand::ConstRef(cid) => match &mir.consts.get(cid.0)?.init {
            denim_mir::MirConstInit::Int(v, _) => Some(Affine::constant(*v)),
            denim_mir::MirConstInit::Bool(b) => Some(Affine::constant(i128::from(*b))),
            _ => None,
        },
        Operand::Copy(place) | Operand::Move(place) => {
            if !matches!(place.ty, MirType::Int(_) | MirType::Bool) {
                return None;
            }
            let path = PlacePath::from_place(place)?;
            let var = bank.current_var(&BaseVar::place_val(path));
            Some(Affine::var(var))
        }
        Operand::ConstString(_) | Operand::AddrOf(_) | Operand::FnRef(_) => None,
    }
}

#[must_use]
pub fn operand_const_int(op: &Operand, mir: &MirModule) -> Option<i128> {
    match op {
        Operand::ConstInt(v, _) => Some(*v),
        Operand::ConstRef(cid) => match &mir.consts.get(cid.0)?.init {
            denim_mir::MirConstInit::Int(v, _) => Some(*v),
            _ => None,
        },
        _ => None,
    }
}

#[must_use]
pub fn check_goal(bank: &FactBank, fact: &CheckFact, mir: &MirModule) -> Option<Goal> {
    match fact {
        CheckFact::InBounds { index, len } => {
            let i = operand_affine(bank, index, mir)?;
            let n = operand_affine(bank, len, mir)?;
            Some(Goal::All(vec![Affine::constant(0).le(&i)?, i.lt(&n)?]))
        }
        CheckFact::SliceInBounds {
            start,
            end,
            len,
            inclusive,
        } => {
            let s = operand_affine(bank, start, mir)?;
            let e = operand_affine(bank, end, mir)?;
            let n = operand_affine(bank, len, mir)?;
            let end_bound = if *inclusive { e.lt(&n)? } else { e.le(&n)? };
            Some(Goal::All(vec![
                Affine::constant(0).le(&s)?,
                s.le(&e)?,
                end_bound,
            ]))
        }
        CheckFact::ArithNoOverflow { op, kind, lhs, rhs } => {
            arith_overflow_goal(bank, *op, *kind, lhs, rhs, mir)
        }
        CheckFact::NegNoOverflow { kind, operand } => {
            let a = operand_affine(bank, operand, mir)?;
            Some(Goal::All(vec![signed_min_plus_one(*kind)?.le(&a)?]))
        }
        CheckFact::NonZero { divisor, .. } => {
            let b = operand_affine(bank, divisor, mir)?;
            Some(Goal::Any(vec![
                b.le(&Affine::constant(-1))?,
                Affine::constant(1).le(&b)?,
            ]))
        }
        CheckFact::DisjointRanges {
            a_start,
            a_end,
            a_incl,
            b_start,
            b_end,
            b_incl,
        } => disjoint_ranges_goal(bank, a_start, a_end, *a_incl, b_start, b_end, *b_incl, mir),
        CheckFact::DivNoOverflow { kind, lhs, rhs } => {
            if !kind.is_signed() {
                return Some(Goal::All(Vec::new()));
            }
            let a = operand_affine(bank, lhs, mir)?;
            let b = operand_affine(bank, rhs, mir)?;
            Some(Goal::Any(vec![
                signed_min_plus_one(*kind)?.le(&a)?,
                b.le(&Affine::constant(-2))?,
                Affine::constant(0).le(&b)?,
            ]))
        }
        CheckFact::ShiftInRange { kind, shift } => {
            let s = operand_affine(bank, shift, mir)?;
            let max_shift = i128::from(kind.bit_width_for(bank.int_width())).checked_sub(1)?;
            Some(Goal::All(vec![
                Affine::constant(0).le(&s)?,
                s.le(&Affine::constant(max_shift))?,
            ]))
        }
        CheckFact::ShlNoOverflow { kind, lhs, rhs } => {
            let Some(k) = operand_const_int(rhs, mir) else {
                return variable_shl_goal(bank, *kind, lhs, rhs, mir);
            };
            if !(0..126).contains(&k) {
                return None;
            }
            let factor = 1i128.checked_shl(u32::try_from(k).ok()?)?;
            let shifted = operand_affine(bank, lhs, mir)?.checked_scale(factor)?;
            Some(Goal::All(int_kind_bounds_ineqs(&shifted, *kind)))
        }
        CheckFact::InIntRange { value, to, .. } => {
            let v = operand_affine(bank, value, mir)?;
            Some(Goal::All(int_kind_bounds_ineqs(&v, *to)))
        }
        CheckFact::Assert { cond, .. } => {
            let b = operand_affine(bank, cond, mir)?;
            Some(Goal::All(vec![Affine::constant(1).le(&b)?]))
        }
        CheckFact::Panic { .. } => Some(Goal::Dead),
        CheckFact::StackDepth { .. } => None,
    }
}

fn variable_shl_goal(
    bank: &FactBank,
    kind: IntKind,
    lhs: &Operand,
    rhs: &Operand,
    mir: &MirModule,
) -> Option<Goal> {
    let a = operand_affine(bank, lhs, mir)?;
    let b = operand_affine(bank, rhs, mir)?;
    let mut branches = Vec::new();
    for max_shift in 0..kind.bit_width_for(bank.int_width()) {
        let largest = a.checked_scale(1i128.checked_shl(max_shift)?)?;
        let mut ineqs = vec![
            Affine::constant(0).le(&b)?,
            b.le(&Affine::constant(i128::from(max_shift)))?,
        ];
        ineqs.extend(int_kind_bounds_ineqs(&largest, kind));
        branches.push(ineqs);
    }
    Some(Goal::AnyAll(branches))
}

#[allow(clippy::too_many_arguments)]
fn disjoint_ranges_goal(
    bank: &FactBank,
    a_start: &Operand,
    a_end: &Operand,
    a_incl: bool,
    b_start: &Operand,
    b_end: &Operand,
    b_incl: bool,
    mir: &MirModule,
) -> Option<Goal> {
    let a0 = operand_affine(bank, a_start, mir)?;
    let a1 = operand_affine(bank, a_end, mir)?;
    let b0 = operand_affine(bank, b_start, mir)?;
    let b1 = operand_affine(bank, b_end, mir)?;
    let a1_excl = if a_incl {
        a1.checked_add(&Affine::constant(1))?
    } else {
        a1
    };
    let b1_excl = if b_incl {
        b1.checked_add(&Affine::constant(1))?
    } else {
        b1
    };
    Some(Goal::Any(vec![
        a1_excl.le(&b0)?,
        b1_excl.le(&a0)?,
        a1_excl.le(&a0)?,
        b1_excl.le(&b0)?,
    ]))
}

fn signed_min_plus_one(kind: IntKind) -> Option<Affine> {
    if kind == IntKind::Int {
        Affine::var(Var::min_int()).checked_add(&Affine::constant(1))
    } else {
        Some(Affine::constant(kind.min_value().checked_add(1)?))
    }
}

fn arith_overflow_goal(
    bank: &FactBank,
    op: BinaryOp,
    kind: IntKind,
    lhs: &Operand,
    rhs: &Operand,
    mir: &MirModule,
) -> Option<Goal> {
    let a = operand_affine(bank, lhs, mir)?;
    let b = operand_affine(bank, rhs, mir)?;
    let result = match op {
        BinaryOp::Add => a.checked_add(&b)?,
        BinaryOp::Sub => a.checked_sub(&b)?,
        BinaryOp::Mul => {
            if let Some(k) = operand_const_int(lhs, mir) {
                b.checked_scale(k)?
            } else if let Some(k) = operand_const_int(rhs, mir) {
                a.checked_scale(k)?
            } else {
                let va = a.as_single_var()?;
                let vb = b.as_single_var()?;
                Affine::var(Var::prod(va, vb)?)
            }
        }
        _ => return None,
    };
    Some(Goal::All(int_kind_bounds_ineqs(&result, kind)))
}

#[must_use]
pub fn verify_check_cert(
    bank: &FactBank,
    fact: &CheckFact,
    cert: &CheckCert,
    mir: &MirModule,
) -> bool {
    if let Some(ne_proof) = &cert.ne_proof {
        return match fact {
            CheckFact::NonZero { divisor, .. } => operand_affine(bank, divisor, mir)
                .is_some_and(|b| check_ne_proof(bank, &b, &Affine::constant(0), ne_proof)),
            CheckFact::DivNoOverflow { kind, rhs, .. } if kind.is_signed() => {
                operand_affine(bank, rhs, mir)
                    .is_some_and(|b| check_ne_proof(bank, &b, &Affine::constant(-1), ne_proof))
            }
            CheckFact::DisjointRanges { .. } => fact.as_point_pair().is_some_and(|(lhs, rhs)| {
                operand_affine(bank, lhs, mir).is_some_and(|a| {
                    operand_affine(bank, rhs, mir)
                        .is_some_and(|b| check_ne_proof(bank, &a, &b, ne_proof))
                })
            }),
            _ => false,
        };
    }
    let Some(goal) = check_goal(bank, fact, mir) else {
        return cert.recipes.len() == 1 && check_dead(bank, &cert.recipes[0]);
    };
    match goal {
        Goal::All(ineqs) => verify_all(bank, &ineqs, &cert.recipes),
        Goal::AnyAll(branches) => branches
            .get(cert.branch)
            .is_some_and(|ineqs| verify_all(bank, ineqs, &cert.recipes)),
        Goal::Any(branches) => {
            if cert.recipes.len() != 1 {
                return false;
            }
            if check_dead(bank, &cert.recipes[0]) {
                return true;
            }
            let Some(chosen) = branches.get(cert.branch) else {
                return false;
            };
            check_recipe(bank, &cert.recipes[0], chosen)
        }
        Goal::Dead => cert.recipes.len() == 1 && check_dead(bank, &cert.recipes[0]),
    }
}

fn verify_all(bank: &FactBank, ineqs: &[Ineq], recipes: &[Recipe]) -> bool {
    if recipes.len() == 1 && check_dead(bank, &recipes[0]) {
        return true;
    }
    recipes.len() == ineqs.len()
        && ineqs
            .iter()
            .zip(recipes)
            .all(|(ineq, recipe)| check_recipe(bank, recipe, ineq))
}
