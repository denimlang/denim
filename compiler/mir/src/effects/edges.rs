//! Which functions each function can come to run: the calls the termination check follows,
//! and the ones that only matter for what a run does.

use std::collections::HashSet;

use denim_sema::StdIntrinsic;

use super::{Effect, FnEffects, Trap};
use crate::FnId;
use crate::ir::{MirFn, MirModule, MirStmt, MirType, Operand, PlaceBase, Rvalue};
use crate::lower::recursion::calls::{Call, calls_of, functions_used_as_values};

/// The calls between functions, in two lists.
pub(super) struct Edges {
    /// What the code does, directly or hidden.
    pub(super) code: Vec<Call>,
    /// From each function that allocates or frees to the program's allocators. These are kept
    /// apart because they are no sign of recursion: an allocator that asks another one for
    /// memory is not entered again.
    pub(super) allocators: Vec<Call>,
}

/// Also adds to `effects` the trap that the program's own allocators bring.
pub(super) fn all(module: &MirModule, effects: &mut [FnEffects]) -> Edges {
    let taken = functions_used_as_values(module);
    // The runtime calls these from C for every allocation through an allocator written in
    // Denim: nothing in the MIR shows that call.
    let thunks: Vec<FnId> = taken
        .iter()
        .copied()
        .filter(|id| is_allocator_thunk(module, &module.functions[id.0]))
        .collect();
    for thunk in &thunks {
        effects[thunk.0].add(Effect::Traps(Trap::AllocatorReentry));
    }
    let captured = Captured::of(module);
    let mut edges = Edges {
        code: Vec::new(),
        allocators: Vec::new(),
    };
    for (caller, func) in module.functions.iter().enumerate() {
        calls_of(module, caller, &taken, &mut edges.code);
        let dropped = dropped_types(func);
        let mut hidden = Vec::new();
        for ty in &dropped {
            module.push_drop_fns_in_type(ty, &mut hidden, &HashSet::new());
            if holds_fn(module, ty, &mut HashSet::new()) {
                hidden.extend(&captured.drops);
            }
        }
        if clones_fn(module, func) {
            hidden.extend(&captured.clones);
        }
        push_unseen(&mut edges.code, caller, func, hidden);
        let allocates = effects[caller]
            .effects
            .keys()
            .any(|e| matches!(e, Effect::Allocates(_)));
        if (allocates || frees(func) || !dropped.is_empty()) && !is_allocator_thunk(module, func) {
            push_unseen(&mut edges.allocators, caller, func, thunks.clone());
        }
    }
    edges
}

/// Whether `func` gives memory back through an `Alloc` itself: operations 2 and 3 of the
/// intrinsic that goes to the allocator. Its `free` then runs.
fn frees(func: &MirFn) -> bool {
    func.blocks.iter().flat_map(|b| &b.stmts).any(|stmt| {
        matches!(stmt, MirStmt::Assign { rvalue, .. }
            if matches!(&**rvalue, Rvalue::StdIntrinsic { kind: StdIntrinsic::AllocThrough, args, .. }
                if matches!(args.get(1), Some(Operand::ConstInt(2 | 3, _)))))
    })
}

fn push_unseen(calls: &mut Vec<Call>, caller: usize, func: &MirFn, mut callees: Vec<FnId>) {
    callees.sort_unstable_by_key(|id| id.0);
    callees.dedup();
    calls.extend(
        callees
            .into_iter()
            .map(|callee| Call::unseen(caller, callee, func)),
    );
}

/// The closures `std.mem` hands to the runtime for an allocator the program wrote. std's own
/// allocators are left out: they use no capability and their checks are proved.
fn is_allocator_thunk(module: &MirModule, func: &MirFn) -> bool {
    func.is_closure
        && called(module, func).any(|forwarder| {
            // The closure in the generic template runs for no allocator.
            !forwarder.is_generic_template
                && forwarder.pkg.as_deref() == Some("std_mem")
                && forwarder.name.starts_with("call_")
                && called(module, forwarder).any(|method| !method.is_std)
        })
}

/// The functions `func` calls by name.
fn called<'a>(module: &'a MirModule, func: &'a MirFn) -> impl Iterator<Item = &'a MirFn> {
    let statements = func.blocks.iter().flat_map(|b| &b.stmts);
    statements.filter_map(|stmt| match stmt {
        MirStmt::Call { callee, .. } => module.functions.get(callee.0),
        _ => None,
    })
}

/// The `drop` and `clone` functions of what `own` closures hold. A closure value does not say
/// what it captured, so dropping or cloning any of them may run any of these.
struct Captured {
    drops: Vec<FnId>,
    clones: Vec<FnId>,
}

impl Captured {
    fn of(module: &MirModule) -> Self {
        let mut drops = Vec::new();
        let mut clones = Vec::new();
        for func in module.functions.iter().filter(|f| f.is_own_closure) {
            for capture in &func.closure_captures {
                module.push_drop_fns_in_type(&capture.ty, &mut drops, &HashSet::new());
                module.push_clone_fns_in_type(&capture.ty, &mut clones, &HashSet::new());
            }
        }
        Self { drops, clones }
    }
}

/// The types of the values `func` can drop, by going out of scope or by being written over.
fn dropped_types(func: &MirFn) -> Vec<&MirType> {
    let mut types = Vec::new();
    for stmt in func.blocks.iter().flat_map(|b| &b.stmts) {
        match stmt {
            MirStmt::Drop { ty, .. }
            | MirStmt::ListClear { elem_ty: ty, .. }
            | MirStmt::ListTruncate { elem_ty: ty, .. }
            | MirStmt::LockSet { inner_ty: ty, .. } => types.push(ty),
            MirStmt::Assign { place, .. }
                if !place.projections.is_empty() || matches!(place.base, PlaceBase::Deref(_)) =>
            {
                types.push(&place.ty);
            }
            _ => {}
        }
    }
    types
}

fn clones_fn(module: &MirModule, func: &MirFn) -> bool {
    func.blocks.iter().flat_map(|b| &b.stmts).any(|stmt| {
        let MirStmt::Assign { rvalue, .. } = stmt else {
            return false;
        };
        match rvalue.as_ref() {
            Rvalue::ValueClone { ty, .. }
            | Rvalue::ValueTryClone { ty, .. }
            | Rvalue::CloneIn { ty, .. }
            | Rvalue::TryCloneIn { ty, .. }
            | Rvalue::ListClone { elem_ty: ty, .. }
            | Rvalue::ListTryClone { elem_ty: ty, .. }
            | Rvalue::RefMakeMut { inner_ty: ty, .. }
            | Rvalue::RefTryMakeMut { inner_ty: ty, .. } => {
                holds_fn(module, ty, &mut HashSet::new())
            }
            _ => false,
        }
    })
}

/// Whether a value of `ty` can hold a function value. `seen` stops at a type held by itself.
fn holds_fn(module: &MirModule, ty: &MirType, seen: &mut HashSet<MirType>) -> bool {
    match ty {
        MirType::Fn { .. } => true,
        MirType::Array { elem: inner, .. }
        | MirType::List { elem: inner }
        | MirType::Ref { inner }
        | MirType::Lock { inner }
        | MirType::Option(inner) => holds_fn(module, inner, seen),
        MirType::Result { ok, err } => holds_fn(module, ok, seen) || holds_fn(module, err, seen),
        MirType::Struct(id) => {
            seen.insert(ty.clone())
                && module.structs[id.0]
                    .fields
                    .iter()
                    .any(|f| holds_fn(module, &f.ty, seen))
        }
        MirType::Enum(id) => {
            seen.insert(ty.clone())
                && module.enums[id.0]
                    .variants
                    .iter()
                    .flat_map(|v| &v.fields)
                    .any(|f| holds_fn(module, &f.ty, seen))
        }
        _ => false,
    }
}
