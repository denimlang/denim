//! How deep a function that calls itself can go, where its own parameter says so.
//!
//! `fn fib(n: int in 0..=90)` that only calls `fib(n - 1)` and `fib(n - 2)` is never more than
//! 91 calls deep: every call checks the rule on `n`, by proof or as it runs, and every call
//! made from inside has a smaller `n`. That needs nothing from the prover.

use denim_sema::BinaryOp;

use crate::ir::{MirFactAtom, MirFn, MirLocalId, PlaceBase};

use super::calls::{Call, CallKind};
use super::quantity::{Definitions, Trend};

/// The most calls of `f` that can be open at once, given every call it makes to itself.
pub(super) fn most_calls(f: &MirFn, to_itself: &[&Call]) -> Option<u64> {
    let definitions = Definitions::of(f);
    let step = |call: &&Call| {
        let CallKind::Direct(args) = &call.kind else {
            return Vec::new();
        };
        let steps = args.iter().enumerate();
        steps
            .filter_map(|(i, arg)| {
                let (param, trend) = definitions.exact_step(arg)?;
                (param == i).then_some((param, trend))
            })
            .collect()
    };
    let mut calls = to_itself.iter().map(step);
    let mut moved: Vec<(usize, Trend)> = calls.next()?;
    for steps in calls {
        moved.retain(|m| steps.contains(m));
    }
    let depths = moved.into_iter().filter_map(|(param, _)| {
        let (low, high) = range(f, f.params[param])?;
        u64::try_from(high.checked_sub(low)?.checked_add(1)?).ok()
    });
    depths.min()
}

/// The constants that a parameter is known to lie between on entry.
fn range(f: &MirFn, param: MirLocalId) -> Option<(i128, i128)> {
    let is_param = |atom: &MirFactAtom| {
        matches!(atom, MirFactAtom::Place(p)
            if p.base == PlaceBase::Local(param) && p.projections.is_empty())
    };
    let (mut low, mut high) = (None::<i128>, None::<i128>);
    for fact in &f.entry_facts {
        let (value, op) = match (&fact.lhs, &fact.rhs) {
            (atom, MirFactAtom::Int(v, _)) if is_param(atom) => (*v, fact.op),
            (MirFactAtom::Int(v, _), atom) if is_param(atom) => (*v, turned(fact.op)),
            _ => continue,
        };
        let at_least = |low: Option<i128>, v| Some(low.map_or(v, |l| l.max(v)));
        let at_most = |high: Option<i128>, v| Some(high.map_or(v, |h| h.min(v)));
        match op {
            BinaryOp::GtEq => low = at_least(low, value),
            BinaryOp::Gt => low = at_least(low, value + 1),
            BinaryOp::LtEq => high = at_most(high, value),
            BinaryOp::Lt => high = at_most(high, value - 1),
            _ => {}
        }
    }
    Some((low?, high?))
}

fn turned(op: BinaryOp) -> BinaryOp {
    match op {
        BinaryOp::Lt => BinaryOp::Gt,
        BinaryOp::LtEq => BinaryOp::GtEq,
        BinaryOp::Gt => BinaryOp::Lt,
        BinaryOp::GtEq => BinaryOp::LtEq,
        other => other,
    }
}
