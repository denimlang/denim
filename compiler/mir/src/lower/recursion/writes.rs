//! What has happened to a `mut` parameter, such as the cursor of a parser, by the time a
//! call passes it on.

use crate::ir::{MirModule, MirStmt, Operand, PlaceBase, Projection};

use super::calls::Call;
use super::quantity::{Definitions, Quantity, Trend, Value, by_reference};

/// The ways `func` moves the quantity `q` it holds by reference, at statement `stmt`.
fn move_at(
    module: &MirModule,
    func: usize,
    q: &Quantity,
    stmt: &MirStmt,
    seen: &mut Vec<usize>,
) -> Option<Trend> {
    let f = &module.functions[func];
    let object = f.params[q.param];
    let field = q.field.as_ref().map(|field| field.index);
    match stmt {
        MirStmt::Assign { place, rvalue, .. }
            if place.base == PlaceBase::Deref(object)
                && match (place.projections.as_slice(), field) {
                    ([], None) => true,
                    ([Projection::Field { field_idx, .. }], Some(index)) => *field_idx == index,
                    _ => false,
                } =>
        {
            written_trend(&Definitions::of(f), rvalue, q)
        }
        MirStmt::Call { callee, args, .. } => {
            // The whole parameter lent on: whatever the callee does to it.
            let lent = args.iter().position(|a| {
                matches!(a, Operand::AddrOf(p)
                    if p.base == PlaceBase::Deref(object) && p.projections.is_empty())
            })?;
            if seen.contains(&callee.0) {
                return None;
            }
            seen.push(callee.0);
            let target = module.functions.get(callee.0)?;
            if lent >= target.params.len() || !by_reference(target, lent) {
                return None;
            }
            let theirs = Quantity {
                param: lent,
                ..q.clone()
            };
            target
                .blocks
                .iter()
                .flat_map(|bb| &bb.stmts)
                .find_map(|s| move_at(module, callee.0, &theirs, s, seen))
        }
        _ => None,
    }
}

fn written_trend(
    definitions: &Definitions<'_>,
    rvalue: &crate::ir::Rvalue,
    q: &Quantity,
) -> Option<Trend> {
    use crate::ir::Rvalue;
    use denim_sema::BinaryOp;
    let is_itself = |value: Value| {
        matches!(value, Value::Read { param, field, .. }
            if param == q.param && field == q.field.as_ref().map(|f| f.index))
    };
    match rvalue {
        Rvalue::Binary { op, lhs, .. } if is_itself(definitions.operand(lhs)) => match op {
            BinaryOp::Add => Some(Trend::Up),
            BinaryOp::Sub => Some(Trend::Down),
            _ => None,
        },
        Rvalue::Slice { .. } => Some(Trend::Down),
        Rvalue::Use(op) => match definitions.operand(op) {
            Value::Read { trend, .. } if trend != Trend::Same => Some(trend),
            _ => None,
        },
        _ => None,
    }
}

/// The way `q` is written anywhere in the functions of the cycle, which tells a cursor from
/// a field that stays put even when not every path moves it.
pub(super) fn anywhere(module: &MirModule, members: &[usize], q: &Quantity) -> Option<Trend> {
    members.iter().find_map(|&func| {
        let f = &module.functions[func];
        if q.param >= f.params.len() || !by_reference(f, q.param) {
            return None;
        }
        f.blocks
            .iter()
            .flat_map(|bb| &bb.stmts)
            .find_map(|s| move_at(module, func, q, s, &mut Vec::new()))
    })
}

/// The trend of the writes every path to `call` goes through, or `Same` when some path
/// reaches it without one.
pub(super) fn before_call(module: &MirModule, call: &Call, q: &Quantity) -> Trend {
    let func = &module.functions[call.caller];
    let mut visited = vec![false; func.blocks.len()];
    let mut stack = vec![0];
    let mut trend = Trend::Same;
    while let Some(block) = stack.pop() {
        if std::mem::replace(&mut visited[block], true) {
            continue;
        }
        let stmts = &func.blocks[block].stmts;
        let until = if block == call.block {
            call.stmt.min(stmts.len())
        } else {
            stmts.len()
        };
        let moved = stmts[..until]
            .iter()
            .find_map(|s| move_at(module, call.caller, q, s, &mut Vec::new()));
        if let Some(moved) = moved {
            trend = moved;
        } else if block == call.block {
            return Trend::Same;
        } else {
            stack.extend(successors(&func.blocks[block].terminator));
        }
    }
    trend
}

fn successors(terminator: &crate::ir::Terminator) -> Vec<usize> {
    use crate::ir::Terminator;
    match terminator {
        Terminator::Goto(b) => vec![b.0],
        Terminator::Branch {
            then_bb, else_bb, ..
        } => vec![then_bb.0, else_bb.0],
        Terminator::Return(_) | Terminator::Unreachable => Vec::new(),
    }
}
