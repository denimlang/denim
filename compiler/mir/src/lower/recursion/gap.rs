//! The gap `hi - lo` between two integers of a function, for a binary search or a quicksort:
//! one call raises `lo` and another lowers `hi`, so neither moves on every call, but the
//! distance between them does.
//!
//! As in `measure`, the choice only has to be a good guess. `emit` asks the prover to show
//! that the caller's gap is not below 0 and that the callee's `lo..hi` lies inside it and is
//! smaller. The two ends are compared and never subtracted, so no gap can overflow.

use std::collections::HashMap;

use crate::ir::{MirModule, Operand};

use super::calls::{Call, CallKind};
use super::measure::{
    Measure, Measures, Relation, compared_with, measured_calls, relate, spread, stays_put,
};
use super::quantity::{Definitions, Quantity, Trend, candidates};

/// How good a pair is; smaller is better. Calls that move an end the wrong way come first,
/// then whether the body compares the two, then how little the calls show, and last whether
/// `hi` comes before `lo` in the parameters.
type Score = (usize, bool, usize, bool);

/// Where a quantity stands in its function's parameters.
fn position(q: &Quantity) -> (usize, Option<usize>) {
    (q.param, q.field.as_ref().map(|f| f.index))
}

/// Whether the argument a call passes for `to` looks like it moves away from the other end.
fn moves_outwards(
    module: &MirModule,
    call: &Call,
    to: &Quantity,
    relation: Relation,
    outwards: Trend,
) -> bool {
    let CallKind::Direct(args) = &call.kind else {
        return false;
    };
    let definitions = Definitions::of(&module.functions[call.caller]);
    let step: Option<Trend> = args
        .get(to.param)
        .filter(|_| to.field.is_none() && to.len.is_none())
        .and_then(|arg: &Operand| definitions.constant_step(arg));
    relation == Relation::Known(outwards) || step == Some(outwards)
}

fn try_pair<'a>(
    module: &MirModule,
    members: &[usize],
    inside: &[&'a Call],
    hi: &Quantity,
    lo: &Quantity,
) -> Option<(Score, Measures<'a>)> {
    let first = &module.functions[members[0]];
    let kind = hi.kind(first)?;
    let highs = spread(module, members, inside, hi.clone())?;
    let lows = spread(module, members, inside, lo.clone())?;
    let usable = members.iter().all(|f| {
        let func = &module.functions[*f];
        highs[f] != lows[f] && highs[f].kind(func) == Some(kind) && lows[f].kind(func) == Some(kind)
    });
    if !usable {
        return None;
    }
    let relations: Vec<(Relation, Relation)> = inside
        .iter()
        .map(|c| {
            (
                relate(module, c, &highs[&c.caller], &highs[&c.callee]),
                relate(module, c, &lows[&c.caller], &lows[&c.callee]),
            )
        })
        .collect();
    let same = Relation::Known(Trend::Same);
    let unchanged: Vec<bool> = relations
        .iter()
        .map(|&(h, l)| h == same && l == same)
        .collect();
    // An end that no call changes is left to `measure`, as the bound of the other one.
    if relations.iter().all(|&(h, _)| h == same) || relations.iter().all(|&(_, l)| l == same) {
        return None;
    }
    let calls = measured_calls(module, inside, &unchanged);
    let hopeless = calls.iter().zip(&relations).any(|(c, &(h, l))| {
        stays_put(module, c, &highs[&c.call.caller], h)
            && stays_put(module, c, &lows[&c.call.caller], l)
    });
    if hopeless {
        return None;
    }
    let mut outwards = 0;
    let mut unknown = 0;
    for (call, &(h, l)) in inside.iter().zip(&relations) {
        outwards += usize::from(moves_outwards(
            module,
            call,
            &highs[&call.callee],
            h,
            Trend::Up,
        ));
        outwards += usize::from(moves_outwards(
            module,
            call,
            &lows[&call.callee],
            l,
            Trend::Down,
        ));
        unknown += usize::from(h == Relation::Unknown) + usize::from(l == Relation::Unknown);
    }
    let compared = members.iter().any(|&f| {
        compared_with(module, f, &highs[&f])
            .iter()
            .any(|b| matches!(b, super::measure::Bound::Quantity(q) if *q == lows[&f]))
    });
    let score = (outwards, !compared, unknown, position(hi) < position(lo));
    let of: HashMap<usize, Measure> = highs
        .into_iter()
        .map(|(f, quantity)| {
            let measure = Measure {
                quantity,
                bound: None,
                minus: Some(lows[&f].clone()),
            };
            (f, measure)
        })
        .collect();
    Some((score, Measures { of, calls, kind }))
}

pub(super) fn find<'a>(
    module: &MirModule,
    members: &[usize],
    inside: &[&'a Call],
) -> Option<Measures<'a>> {
    let ends = candidates(module, &module.functions[members[0]]);
    let mut pairs = Vec::new();
    for hi in &ends {
        for lo in &ends {
            if hi != lo {
                pairs.extend(try_pair(module, members, inside, hi, lo));
            }
        }
    }
    pairs
        .into_iter()
        .min_by_key(|(score, _)| *score)
        .map(|(_, measures)| measures)
}
