//! How much stack each recursive function needs to still be there when its entry test passes,
//! beyond the small reserve the runtime always keeps.
//!
//! The test runs after the function's own frame is set up, so what has to be ruled out is the
//! next frames: a call whose frame is too large faults before any test of its own. Only large
//! frames matter. They are estimated from the sizes of the values a function holds, which are
//! known here for the widest target, so both backends get the same number.

use std::collections::{HashMap, HashSet};

use denim_sema::{FloatKind, IntWidth};

use crate::FnId;
use crate::ir::{MirFn, MirModule, MirStmt, MirType, Operand};

use super::calls::{self, Call};
use super::{cycles, depth};

/// Frames estimated below this are left to the runtime's reserve.
const LARGE: u64 = 4096;

/// Values smaller than this are not counted when a statement copies them.
const COPIED: u64 = 64;

/// The most stack that recursion of a known depth may take without testing for it: a quarter
/// of the runtime's reserve, since frames are only estimated.
const UNTESTED: u64 = 64 * 1024;

/// What a call takes beyond its locals: the return address, saved registers and padding.
const PER_CALL: u64 = 256;

fn size_align(module: &MirModule, ty: &MirType) -> (u64, u64) {
    let pair = |ty: &MirType| size_align(module, ty);
    match ty {
        MirType::Void => (0, 1),
        MirType::Bool => (1, 1),
        MirType::Int(kind) => {
            let bytes = u64::from(kind.bit_width_for(IntWidth::Pin64) / 8);
            (bytes, bytes)
        }
        MirType::Float(FloatKind::F32) => (4, 4),
        MirType::Array { len, elem } => {
            let (size, align) = pair(elem);
            (size.saturating_mul(*len as u64), align)
        }
        MirType::Struct(id) => fields(module, module.structs[id.0].fields.iter().map(|f| &f.ty)),
        // The payloads of an enum share their bytes, so adding them up is an upper bound.
        MirType::Enum(id) => {
            let payloads = module.enums[id.0].variants.iter();
            tagged(
                module,
                payloads.flat_map(|v| v.fields.iter().map(|f| &f.ty)),
            )
        }
        MirType::Option(inner) => tagged(module, [inner.as_ref()].into_iter()),
        MirType::Result { ok, err } => tagged(module, [ok.as_ref(), err.as_ref()].into_iter()),
        MirType::Lock { inner } | MirType::Atomic { inner } => {
            let (size, align) = pair(inner);
            (size.saturating_add(64), align.max(8))
        }
        // Views, lists, strings, function values and the rest are a few words.
        _ => (32, 8),
    }
}

fn fields<'a>(module: &MirModule, types: impl Iterator<Item = &'a MirType>) -> (u64, u64) {
    let mut end: u64 = 0;
    let mut widest = 1;
    for ty in types {
        let (size, align) = size_align(module, ty);
        end = end.next_multiple_of(align).saturating_add(size);
        widest = widest.max(align);
    }
    (end.next_multiple_of(widest), widest)
}

/// A tag, padded, before the payload.
fn tagged<'a>(module: &MirModule, types: impl Iterator<Item = &'a MirType>) -> (u64, u64) {
    let (size, align) = fields(module, types);
    (size.saturating_add(align.max(8)), align.max(8))
}

/// The type of the value an operand reads, when it reads a place.
fn operand_types(op: &Operand, copied: &mut impl FnMut(&MirType)) {
    if let Operand::Copy(p) | Operand::Move(p) = op {
        copied(&p.ty);
    }
}

/// The bytes of a function's frame: its locals, and again each large value a statement
/// copies, since without optimization every such copy has a temporary of its own.
fn frame(module: &MirModule, f: &MirFn) -> u64 {
    let size = |ty: &MirType| size_align(module, ty).0;
    let mut bytes: u64 = 0;
    for local in f.locals.iter().filter(|l| !l.is_ghost) {
        bytes = bytes.saturating_add(size(&local.ty));
    }
    let mut copied = |ty: &MirType| {
        if size(ty) >= COPIED {
            bytes = bytes.saturating_add(size(ty));
        }
    };
    for stmt in f.blocks.iter().flat_map(|b| &b.stmts) {
        match stmt {
            MirStmt::Assign { place, rvalue, .. } => {
                copied(&place.ty);
                rvalue.visit_operands(|op| operand_types(op, &mut copied));
                rvalue.visit_places(|p| copied(&p.ty));
            }
            MirStmt::Call { dest, args, .. } | MirStmt::CallIndirect { dest, args, .. } => {
                if let Some(place) = dest {
                    copied(&place.ty);
                }
                for arg in args {
                    operand_types(arg, &mut copied);
                }
            }
            _ => {}
        }
    }
    bytes
}

/// The stack that all open calls of a function take together, when it calls only itself, to a
/// depth its parameter bounds, and that is little enough to go untested.
fn untested(module: &MirModule, members: &[usize], calls: &[Call]) -> Option<u64> {
    let &[f] = members else {
        return None;
    };
    let to_itself: Vec<&Call> = calls
        .iter()
        .filter(|c| c.caller == f && c.callee == f)
        .collect();
    let func = &module.functions[f];
    let one = frame(module, func).checked_mul(2)?.checked_add(PER_CALL)?;
    let all = depth::most_calls(func, &to_itself)?.checked_mul(one)?;
    (all <= UNTESTED).then_some(all)
}

/// The functions that each function may run, through function values too.
fn callees(module: &MirModule, calls: &[Call]) -> Vec<Vec<usize>> {
    let mut callees: Vec<Vec<usize>> = vec![Vec::new(); module.functions.len()];
    for call in calls {
        callees[call.caller].push(call.callee);
    }
    // A function value may have been made by another function than the one calling it.
    let held = calls::functions_used_as_values(module);
    for (caller, f) in module.functions.iter().enumerate() {
        let mut stmts = f.blocks.iter().flat_map(|b| &b.stmts);
        if stmts.any(|s| matches!(s, MirStmt::CallIndirect { .. })) {
            callees[caller].extend(held.iter().map(|id| id.0));
        }
    }
    for list in &mut callees {
        list.sort_unstable();
        list.dedup();
        list.retain(|&c| c < module.functions.len());
    }
    callees
}

/// Whether `f` can come to run itself other than by its own direct calls.
fn returns_through_another(f: usize, callees: &[Vec<usize>]) -> bool {
    let mut seen = HashSet::from([f]);
    let mut open: Vec<usize> = callees[f].iter().copied().filter(|&c| c != f).collect();
    while let Some(next) = open.pop() {
        if seen.insert(next) {
            if callees[next].contains(&f) {
                return true;
            }
            open.extend(&callees[next]);
        }
    }
    false
}

struct Graph {
    frames: Vec<u64>,
    callees: Vec<Vec<usize>>,
    /// For a function of a cycle, the frames of the whole cycle.
    cycle: HashMap<usize, u64>,
    needs: HashMap<usize, u64>,
}

impl Graph {
    /// `untested` are the functions that call themselves and need no test, with the stack
    /// that they take. A caller sees each as one call with a frame of that size.
    fn new(
        module: &MirModule,
        callees: Vec<Vec<usize>>,
        cycles: &[Vec<usize>],
        untested: &HashMap<usize, u64>,
    ) -> Self {
        let counted = |bytes: u64| if bytes < LARGE { 0 } else { bytes };
        let mut frames: Vec<u64> = module
            .functions
            .iter()
            .map(|f| counted(frame(module, f)))
            .collect();
        for (&f, &bytes) in untested {
            frames[f] = counted(bytes);
        }
        let mut cycle = HashMap::new();
        for members in cycles {
            let total = sum(members.iter().map(|&m| frames[m]));
            cycle.extend(members.iter().map(|&m| (m, total)));
        }
        Self {
            frames,
            callees,
            cycle,
            needs: HashMap::new(),
        }
    }

    /// The stack that a call of `f` takes before anything is tested again. A function of a
    /// cycle tests for itself, so only its frame counts.
    fn need(&mut self, f: usize, seen: &mut HashSet<usize>) -> u64 {
        if let Some(&total) = self.cycle.get(&f) {
            return total;
        }
        if let Some(&known) = self.needs.get(&f) {
            return known;
        }
        // Only a cycle leads back, and those are answered above.
        if !seen.insert(f) {
            return 0;
        }
        let mut deeper = 0;
        for callee in self.callees[f].clone() {
            deeper = deeper.max(self.need(callee, seen));
        }
        let need = self.frames[f].saturating_add(deeper);
        self.needs.insert(f, need);
        need
    }
}

fn sum(values: impl Iterator<Item = u64>) -> u64 {
    values.fold(0, u64::saturating_add)
}

/// Every function that can come to run itself again, hidden calls included, with the bytes
/// below the runtime's reserve that must be free when it is entered. How deep such a function
/// goes depends on its input, so each of them tests the stack on entry, unless its own
/// parameter bounds it (`depth`) and all its calls together take little.
///
/// A function needs room for two rounds of its cycle, this frame and the next one, since an
/// optimizer may put one function of a cycle into another, and for the deepest chain of
/// calls that leave the cycle. All functions of a cycle need the same.
#[must_use]
pub fn stack_needs(module: &MirModule) -> Vec<(FnId, u64)> {
    let calls = calls::all_calls(module);
    let mut cycles = cycles(module, &calls);
    let callees = callees(module, &calls);
    let mut bounded = HashMap::new();
    cycles.retain(|members| {
        let bytes = untested(module, members, &calls)
            .filter(|_| !returns_through_another(members[0], &callees));
        bounded.extend(bytes.map(|bytes| (members[0], bytes)));
        bytes.is_none()
    });
    let mut graph = Graph::new(module, callees, &cycles, &bounded);
    let mut needs = Vec::new();
    for members in &cycles {
        let inside: HashSet<usize> = members.iter().copied().collect();
        let mut outside = 0;
        for &member in members {
            for callee in graph.callees[member].clone() {
                if !inside.contains(&callee) {
                    outside = outside.max(graph.need(callee, &mut HashSet::new()));
                }
            }
        }
        let own = sum(members.iter().map(|&m| graph.frames[m]));
        let need = own.saturating_mul(2).saturating_add(outside);
        needs.extend(members.iter().map(|&m| (FnId(m), need)));
    }
    needs
}
