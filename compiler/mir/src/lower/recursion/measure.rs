//! Chooses, for each function of a cycle, the integer its recursive calls move.
//!
//! The choice only has to be a good guess: `emit` asks the prover to show for every call
//! that the callee's integer, read from the arguments, is closer to its bound than the
//! caller's was on entry. A wrong choice leaves that unproved.

use std::collections::HashMap;

use denim_sema::{BinaryOp, IntKind};

use crate::ir::{MirModule, MirStmt, Rvalue};

use super::calls::{Call, CallKind};
use super::quantity::{Definitions, Quantity, Trend, Value, by_reference, candidates};
use super::writes;

/// What an integer that grows must stay at or below.
#[derive(Clone, PartialEq, Eq)]
pub(super) enum Bound {
    Const(i128, IntKind),
    Quantity(Quantity),
}

#[derive(Clone)]
pub(super) struct Measure {
    pub(super) quantity: Quantity,
    /// `None` for an integer that shrinks towards 0.
    pub(super) bound: Option<Bound>,
    /// For a gap (`gap`), the integer taken from `quantity`; the difference shrinks.
    pub(super) minus: Option<Quantity>,
}

pub(super) struct MeasuredCall<'a> {
    pub(super) call: &'a Call,
    /// Whether the integer must move; if not, it only may not move back.
    pub(super) must_move: bool,
}

pub(super) struct Measures<'a> {
    pub(super) of: HashMap<usize, Measure>,
    pub(super) calls: Vec<MeasuredCall<'a>>,
    pub(super) kind: IntKind,
}

/// How the value a call passes relates to the caller's quantity.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Relation {
    Known(Trend),
    Unknown,
}

pub(super) fn relate(module: &MirModule, call: &Call, from: &Quantity, to: &Quantity) -> Relation {
    let CallKind::Direct(args) = &call.kind else {
        return Relation::Unknown;
    };
    let caller = &module.functions[call.caller];
    let Some(arg) = args.get(to.param) else {
        return Relation::Unknown;
    };
    let field = from.field.as_ref().map(|f| f.index);
    // A field is measured inside the object passed, the rest is the argument itself.
    let (wanted_field, wanted_len) = match &to.field {
        Some(to_field) if from.field.as_ref() == Some(to_field) => (None, false),
        Some(_) => return Relation::Unknown,
        None => (field, from.len.is_some() && to.len.is_none()),
    };
    match Definitions::of(caller).operand(arg) {
        Value::Read {
            param,
            field,
            len,
            trend,
        } if param == from.param && field == wanted_field && len == wanted_len => {
            if trend == Trend::Same && by_reference(caller, param) {
                Relation::Known(writes::before_call(module, call, from))
            } else {
                Relation::Known(trend)
            }
        }
        _ => Relation::Unknown,
    }
}

/// The values compared with `q` anywhere in the function.
pub(super) fn compared_with(module: &MirModule, func: usize, q: &Quantity) -> Vec<Bound> {
    let f = &module.functions[func];
    let definitions = Definitions::of(f);
    let is_q = |v: &Value| {
        matches!(v, Value::Read { param, field, len, .. }
            if *param == q.param
                && *field == q.field.as_ref().map(|f| f.index)
                && *len == q.len.is_some())
    };
    let mut out = Vec::new();
    for stmt in f.blocks.iter().flat_map(|bb| &bb.stmts) {
        let MirStmt::Assign { rvalue, .. } = stmt else {
            continue;
        };
        let Rvalue::Binary {
            op:
                BinaryOp::Lt
                | BinaryOp::LtEq
                | BinaryOp::Gt
                | BinaryOp::GtEq
                | BinaryOp::Eq
                | BinaryOp::NotEq,
            lhs,
            rhs,
            ..
        } = rvalue.as_ref()
        else {
            continue;
        };
        let (left, right) = (definitions.operand(lhs), definitions.operand(rhs));
        for (this, other) in [(&left, &right), (&right, &left)] {
            if !is_q(this) || is_q(other) {
                continue;
            }
            match other {
                Value::Const(v, k) => out.push(Bound::Const(*v, *k)),
                Value::Read {
                    param, field, len, ..
                } => out.extend(
                    candidates(module, f)
                        .into_iter()
                        .find(|c| {
                            c.param == *param
                                && c.field.as_ref().map(|f| f.index) == *field
                                && c.len.is_some() == *len
                        })
                        .map(Bound::Quantity),
                ),
                Value::Other => {}
            }
        }
    }
    out
}

/// A length or another parameter before a constant, and the larger of two constants.
fn best_bound(bounds: Vec<Bound>) -> Option<Bound> {
    bounds.into_iter().max_by_key(|b| match b {
        Bound::Quantity(q) => (1, i128::from(q.len.is_some())),
        Bound::Const(v, _) => (0, *v),
    })
}

/// The bound of each function's growing integer: one its own body compares it with, else
/// one a method of the same type compares the field with, else one a caller passes on.
fn find_bounds(
    module: &MirModule,
    inside: &[&Call],
    chosen: &HashMap<usize, Quantity>,
) -> Option<HashMap<usize, Bound>> {
    let mut bounds = HashMap::new();
    for (&func, q) in chosen {
        let mut found = compared_with(module, func, q);
        if found.is_empty() && q.field.is_some() {
            let owner = module.functions[func].owner;
            for (other, f) in module.functions.iter().enumerate() {
                if f.owner == owner && !f.is_generic_template && !f.params.is_empty() {
                    found.extend(compared_with(module, other, q));
                }
            }
        }
        if let Some(bound) = best_bound(found) {
            bounds.insert(func, bound);
        }
    }
    while bounds.len() < chosen.len() {
        let next = inside.iter().find_map(|call| {
            let CallKind::Direct(args) = &call.kind else {
                return None;
            };
            if bounds.contains_key(&call.callee) {
                return None;
            }
            match bounds.get(&call.caller)? {
                Bound::Const(v, k) => Some((call.callee, Bound::Const(*v, *k))),
                Bound::Quantity(from) => {
                    let callee = &module.functions[call.callee];
                    let definitions = Definitions::of(&module.functions[call.caller]);
                    candidates(module, callee)
                        .into_iter()
                        .find(|to| {
                            to.len.is_some() == from.len.is_some()
                                && match (&to.field, &from.field) {
                                    (Some(a), Some(b)) => a == b,
                                    (None, field) => matches!(
                                        args.get(to.param).map(|a| definitions.operand(a)),
                                        Some(Value::Read { param, field: f, trend: Trend::Same, .. })
                                            if param == from.param
                                                && f == field.as_ref().map(|f| f.index)
                                    ),
                                    (Some(_), None) => false,
                                }
                        })
                        .map(|to| (call.callee, Bound::Quantity(to)))
                }
            }
        })?;
        bounds.insert(next.0, next.1);
    }
    Some(bounds)
}

/// Starting from one quantity of the first function, picks for every other the one that the
/// calls into it pass best.
pub(super) fn spread(
    module: &MirModule,
    members: &[usize],
    inside: &[&Call],
    start: Quantity,
) -> Option<HashMap<usize, Quantity>> {
    let mut chosen = HashMap::from([(members[0], start)]);
    while chosen.len() < members.len() {
        let call = inside
            .iter()
            .find(|c| chosen.contains_key(&c.caller) && !chosen.contains_key(&c.callee))?;
        let from = &chosen[&call.caller];
        let caller = &module.functions[call.caller];
        let callee = &module.functions[call.callee];
        let kind = from.kind(caller);
        let best = candidates(module, callee)
            .into_iter()
            .filter(|to| to.kind(callee) == kind)
            .min_by_key(|to| {
                (
                    relate(module, call, from, to) == Relation::Unknown,
                    to.name(module, callee) != from.name(module, caller),
                )
            })?;
        chosen.insert(call.callee, best);
    }
    Some(chosen)
}

/// The calls with whether each must move the measure. One that passes it on unchanged need
/// not, unless a round of such calls could go on for ever.
pub(super) fn measured_calls<'a>(
    module: &MirModule,
    inside: &[&'a Call],
    unchanged: &[bool],
) -> Vec<MeasuredCall<'a>> {
    let whole: Vec<(usize, usize)> = inside
        .iter()
        .zip(unchanged)
        .filter(|&(_, &same)| same)
        .map(|(c, _)| (c.caller, c.callee))
        .collect();
    let mut cyclic = super::on_a_cycle(module.functions.len(), &whole).into_iter();
    inside
        .iter()
        .zip(unchanged)
        .map(|(&call, &same)| MeasuredCall {
            call,
            must_move: !same || cyclic.next() != Some(false),
        })
        .collect()
}

/// Whether some call that must move the integer passes it on as it was. A parameter that is
/// not `mut` cannot have changed, so no proof of this choice exists.
pub(super) fn stays_put(
    module: &MirModule,
    call: &MeasuredCall<'_>,
    from: &Quantity,
    relation: Relation,
) -> bool {
    call.must_move
        && relation == Relation::Known(Trend::Same)
        && !by_reference(&module.functions[call.call.caller], from.param)
}

/// How good a choice is; smaller is better.
type Score = (usize, bool, bool, usize);

struct Choice<'a> {
    score: Score,
    /// Whether it is certain to fail, so that a gap is worth a try.
    hopeless: bool,
    measures: Measures<'a>,
}

fn try_start<'a>(
    module: &MirModule,
    members: &[usize],
    inside: &[&'a Call],
    start: Quantity,
) -> Option<Choice<'a>> {
    let kind = start.kind(&module.functions[members[0]])?;
    let chosen = spread(module, members, inside, start)?;
    if chosen
        .iter()
        .any(|(&f, q)| q.kind(&module.functions[f]) != Some(kind))
    {
        return None;
    }
    let relations: Vec<Relation> = inside
        .iter()
        .map(|c| relate(module, c, &chosen[&c.caller], &chosen[&c.callee]))
        .collect();
    let written: Vec<Trend> = chosen
        .iter()
        .filter_map(|(&f, q)| writes::anywhere(module, &[f], q))
        .collect();
    let stepped = |way| relations.contains(&Relation::Known(way));
    let mut down = stepped(Trend::Down);
    let mut up = stepped(Trend::Up);
    // No call shows a step: take the way a cursor is written on some path.
    if !down && !up {
        down = written.contains(&Trend::Down);
        up = written.contains(&Trend::Up);
    }
    let compared = chosen
        .iter()
        .filter(|&(&f, q)| !compared_with(module, f, q).is_empty())
        .count();
    // With no step to be seen, a comparison with something other than a constant suggests a
    // count upwards.
    let grows = up
        || (!down
            && chosen.iter().any(|(&f, q)| {
                q.len.is_none()
                    && compared_with(module, f, q)
                        .iter()
                        .any(|b| matches!(b, Bound::Quantity(_)))
            }));
    if up && down {
        return None;
    }
    let bounds = if grows {
        Some(find_bounds(module, inside, &chosen)?)
    } else {
        None
    };
    let unchanged: Vec<bool> = relations
        .iter()
        .map(|&r| r == Relation::Known(Trend::Same))
        .collect();
    let calls = measured_calls(module, inside, &unchanged);
    // Also hopeless in practice: a `mut` integer that nothing in sight ever changes.
    let untouched = written.is_empty() && unchanged.iter().all(|&same| same);
    let hopeless = untouched
        || calls
            .iter()
            .zip(&relations)
            .any(|(c, &r)| stays_put(module, c, &chosen[&c.call.caller], r));
    let unknown = relations
        .iter()
        .filter(|&&r| r == Relation::Unknown)
        .count();
    let score = (
        unknown,
        !(up || down),
        written.is_empty(),
        members.len() - compared,
    );
    let of = chosen
        .into_iter()
        .map(|(f, quantity)| {
            let bound = bounds.as_ref().map(|b| b[&f].clone());
            let measure = Measure {
                quantity,
                bound,
                minus: None,
            };
            (f, measure)
        })
        .collect();
    let measures = Measures { of, calls, kind };
    Some(Choice {
        score,
        hopeless,
        measures,
    })
}

/// `None` when some function has nothing to measure, or a call is not one that passes
/// arguments. A gap between two integers is tried only when no single one can work.
pub(super) fn find<'a>(
    module: &MirModule,
    members: &[usize],
    inside: &[&'a Call],
) -> Option<Measures<'a>> {
    if inside
        .iter()
        .any(|c| !matches!(c.kind, CallKind::Direct(_)))
    {
        return None;
    }
    let single = candidates(module, &module.functions[members[0]])
        .into_iter()
        .filter_map(|start| try_start(module, members, inside, start))
        .min_by_key(|choice| (choice.hopeless, choice.score));
    if let Some(choice) = &single
        && !choice.hopeless
    {
        return single.map(|choice| choice.measures);
    }
    super::gap::find(module, members, inside).or(single.map(|choice| choice.measures))
}
