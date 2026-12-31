//! Recursion that walks into its argument: every call passes a parameter, or something held
//! inside it. Values cannot hold themselves (a cycle needs `Lock`, a pointer or `weak`, and
//! none of those is followed here), so going further in has to end.

use std::collections::HashMap;

use crate::ParamMode;
use crate::ir::{
    MirFn, MirLocalId, MirModule, MirStmt, MirType, Operand, Place, PlaceBase, Projection, Rvalue,
};

use super::calls::{Call, CallKind};
use super::on_a_cycle;

/// How a value relates to a parameter.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Part {
    /// The parameter itself, or a slice of it.
    Whole,
    /// Something held inside it, which is smaller.
    Inside,
}

/// The assignments of each local, and whether it can change some other way.
struct Sources<'a> {
    param: MirLocalId,
    values: HashMap<MirLocalId, Vec<&'a Rvalue>>,
    changed: Vec<bool>,
}

impl<'a> Sources<'a> {
    fn of(func: &'a MirFn, param: MirLocalId) -> Self {
        let mut sources = Self {
            param,
            values: HashMap::new(),
            changed: vec![false; func.locals.len()],
        };
        for bb in &func.blocks {
            for stmt in &bb.stmts {
                sources.record(stmt);
            }
        }
        sources
    }

    fn mark(&mut self, place: &Place) {
        if let PlaceBase::Local(id) = place.base {
            self.changed[id.0] = true;
        }
    }

    fn record(&mut self, stmt: &'a MirStmt) {
        match stmt {
            MirStmt::Assign { place, rvalue, .. } => {
                // Anything not known to only read may change what it is given.
                if !only_reads(rvalue) {
                    rvalue.visit_places(|p| self.mark(p));
                }
                rvalue.visit_operands(|op| {
                    if let Operand::AddrOf(p) = op {
                        self.mark(p);
                    }
                });
                match place.base {
                    PlaceBase::Local(id) if place.projections.is_empty() => {
                        self.values.entry(id).or_default().push(rvalue);
                    }
                    _ => self.mark(place),
                }
            }
            MirStmt::Call { dest, args, .. } | MirStmt::CallIndirect { dest, args, .. } => {
                if let Some(dest) = dest {
                    self.mark(dest);
                }
                for arg in args {
                    if let Operand::AddrOf(p) = arg {
                        self.mark(p);
                    }
                }
            }
            MirStmt::ListPush { place, .. }
            | MirStmt::ListInsert { place, .. }
            | MirStmt::LockSet { place, .. } => self.mark(place),
            MirStmt::Swap { a, b, .. } => {
                self.mark(a);
                self.mark(b);
            }
            _ => {}
        }
    }

    /// `None` when the value may have nothing to do with the parameter.
    fn operand(&self, op: &Operand, seen: &mut Vec<MirLocalId>) -> Option<Part> {
        match op {
            Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => self.place(p, seen),
            _ => None,
        }
    }

    fn place(&self, place: &Place, seen: &mut Vec<MirLocalId>) -> Option<Part> {
        let PlaceBase::Local(id) = place.base else {
            return None;
        };
        let mut part = self.local(id, seen)?;
        for step in &place.projections {
            match step {
                Projection::Field { .. }
                | Projection::Index { .. }
                | Projection::RefDeref { .. } => part = Part::Inside,
                Projection::PtrDeref { .. } => return None,
            }
        }
        Some(part)
    }

    fn local(&self, id: MirLocalId, seen: &mut Vec<MirLocalId>) -> Option<Part> {
        if self.changed[id.0] {
            return None;
        }
        if id == self.param {
            return Some(Part::Whole);
        }
        // A local that is built from itself, as a cursor walking a list, is not followed.
        if seen.contains(&id) {
            return None;
        }
        seen.push(id);
        let mut all = None;
        for value in self.values.get(&id)? {
            let part = match value {
                Rvalue::Use(op) => self.operand(op, seen),
                Rvalue::ReadPayload { place, .. } | Rvalue::RefGet { place, .. } => {
                    self.place(place, seen).map(|_| Part::Inside)
                }
                // A new handle of the same shared value.
                Rvalue::RefClone { place, .. } => self.place(place, seen),
                Rvalue::ListToView { place, .. }
                | Rvalue::ArrayToView { place, .. }
                | Rvalue::Slice { place, .. }
                | Rvalue::ReadString(place) => self.place(place, seen),
                _ => None,
            }?;
            all = Some(match all {
                None => part,
                Some(other) if other == part => part,
                Some(_) => Part::Whole,
            });
        }
        seen.pop();
        all
    }
}

fn only_reads(rvalue: &Rvalue) -> bool {
    matches!(
        rvalue,
        Rvalue::Use(_)
            | Rvalue::Len { .. }
            | Rvalue::ReadTag(_)
            | Rvalue::ReadPayload {
                move_out: false,
                ..
            }
            | Rvalue::ReadString(_)
            | Rvalue::ListToView { .. }
            | Rvalue::ArrayToView { .. }
            | Rvalue::Slice { .. }
            | Rvalue::RefClone { .. }
            | Rvalue::RefGet { .. }
            | Rvalue::ValueClone { .. }
            | Rvalue::ListClone { .. }
    )
}

/// Whether values of the type hold other values that a call could walk into.
fn has_parts(ty: &MirType) -> bool {
    matches!(
        ty,
        MirType::Struct(_)
            | MirType::Enum(_)
            | MirType::Option(_)
            | MirType::Result { .. }
            | MirType::Ref { .. }
            | MirType::List { .. }
            | MirType::View { .. }
            | MirType::Array { .. }
    )
}

/// The parameters a function could be measured by: read-only, so that nothing grows them
/// while the recursion runs.
fn walkable(func: &MirFn) -> Vec<usize> {
    func.params
        .iter()
        .enumerate()
        .filter(|&(i, local)| {
            func.param_modes[i] == ParamMode::Read && has_parts(&func.locals[local.0].ty)
        })
        .map(|(i, _)| i)
        .collect()
}

/// Whether one parameter per function can be chosen so that every call passes it on whole or
/// in part, and no round of calls passes it on whole all the way.
pub(super) fn every_call_takes_a_part(
    module: &MirModule,
    members: &[usize],
    inside: &[&Call],
) -> bool {
    let mut chosen = HashMap::new();
    let mut tries = 0;
    choose(module, members, inside, &mut chosen, &mut tries)
}

fn choose(
    module: &MirModule,
    members: &[usize],
    inside: &[&Call],
    chosen: &mut HashMap<usize, usize>,
    tries: &mut usize,
) -> bool {
    *tries += 1;
    if *tries > 1000 {
        return false;
    }
    let Some(&next) = members.iter().find(|&f| !chosen.contains_key(f)) else {
        return no_round_passes_it_whole(module, inside, chosen);
    };
    for param in walkable(&module.functions[next]) {
        chosen.insert(next, param);
        if every_known_call_is_part(module, inside, chosen)
            && choose(module, members, inside, chosen, tries)
        {
            return true;
        }
        chosen.remove(&next);
    }
    false
}

fn part_passed(module: &MirModule, call: &Call, chosen: &HashMap<usize, usize>) -> Option<Part> {
    let func = &module.functions[call.caller];
    let from = func.params[chosen[&call.caller]];
    let to = chosen[&call.callee];
    let value = match &call.kind {
        CallKind::Direct(args) => args.get(to)?,
        CallKind::OnValue(value) if to == 0 => value,
        CallKind::OnValue(_) | CallKind::Hidden => return None,
    };
    Sources::of(func, from).operand(value, &mut Vec::new())
}

fn every_known_call_is_part(
    module: &MirModule,
    inside: &[&Call],
    chosen: &HashMap<usize, usize>,
) -> bool {
    inside
        .iter()
        .filter(|c| chosen.contains_key(&c.caller) && chosen.contains_key(&c.callee))
        .all(|c| part_passed(module, c, chosen).is_some())
}

fn no_round_passes_it_whole(
    module: &MirModule,
    inside: &[&Call],
    chosen: &HashMap<usize, usize>,
) -> bool {
    let whole: Vec<(usize, usize)> = inside
        .iter()
        .filter(|c| part_passed(module, c, chosen) != Some(Part::Inside))
        .map(|c| (c.caller, c.callee))
        .collect();
    !on_a_cycle(module.functions.len(), &whole).contains(&true)
}
