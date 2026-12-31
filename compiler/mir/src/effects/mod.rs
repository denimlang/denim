//! What each function can do when it runs: what it allocates, which capabilities it touches
//! and what it may trap on, through every function it can come to run.
//!
//! These are facts for `denim report --effects`, which writes the words. They may name more
//! than a run does, never less: what cannot be followed is listed as `Unknown`.

mod direct;
mod edges;

use std::collections::BTreeMap;

use denim_sema::InferredCaps;

use crate::FnId;
use crate::ir::{MirModule, MirStmt, Rvalue};
use crate::lower::recursion;

/// One thing a function can do.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Effect {
    Allocates(Allocation),
    Traps(Trap),
    Unknown(Unknown),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Allocation {
    ListGrowth,
    ListLiteral,
    Ref,
    Clone,
    OwnClosure,
    StringFormat,
    /// Writing into a `fmt.Writer`, which may be building a string.
    Writer,
    /// `allocate` or `resize` on an `Alloc`.
    Raw,
    /// A std function that allocates in a way its body does not show.
    Std(&'static str),
    /// Whatever a C function of a facts file does.
    C(String),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Trap {
    Overflow,
    Bounds,
    DivisionByZero,
    ShiftCount,
    Conversion,
    Panic,
    /// An `assert` or a rule of a type or a function.
    Assert,
    /// Two borrows of one container that must not be the same elements.
    Overlap,
    NegativeLength,
    OutOfMemory,
    /// A recursive function running out of stack.
    Stack,
    /// An allocator of the program entered while it is running.
    AllocatorReentry,
    /// std ends the program where `panic` cannot be used.
    Abort,
    /// Memory reached through `unsafe` code, where a mistake is a crash and not a trap.
    RawMemory,
    /// A C function, which nothing checks.
    C(String),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Unknown {
    /// A call through a function value made somewhere else.
    FunctionValue,
    /// A method of a type parameter in a generic function that nothing instantiates.
    Generic,
    /// A function with no body to look at.
    NoBody,
}

/// The effects of one function. Each comes with the function called to reach it, or `None`
/// when the function does it itself.
#[derive(Debug, Clone, Default)]
pub struct FnEffects {
    pub effects: BTreeMap<Effect, Option<FnId>>,
    /// Capabilities, each with the function called to reach it, as `effects`.
    pub caps: BTreeMap<&'static str, Option<FnId>>,
}

impl FnEffects {
    fn add(&mut self, effect: Effect) {
        self.effects.insert(effect, None);
    }

    fn add_caps(&mut self, caps: InferredCaps) {
        for name in caps.to_lockfile_list() {
            self.caps.insert(name, None);
        }
    }

    /// Takes over what `callee` does. Returns whether anything was new.
    fn take_from(&mut self, callee: &Self, id: FnId) -> bool {
        let before = (self.effects.len(), self.caps.len());
        for effect in callee.effects.keys() {
            self.effects.entry(effect.clone()).or_insert(Some(id));
        }
        for cap in callee.caps.keys() {
            self.caps.entry(cap).or_insert(Some(id));
        }
        before != (self.effects.len(), self.caps.len())
    }
}

/// Whether each function is std's. A closure does not say, so it goes by what makes it.
fn std_functions(module: &MirModule) -> Vec<bool> {
    let mut in_std: Vec<bool> = module.functions.iter().map(|f| f.is_std).collect();
    loop {
        let mut changed = false;
        for f in &module.functions {
            for stmt in f.blocks.iter().flat_map(|b| &b.stmts) {
                if let MirStmt::Assign { rvalue, .. } = stmt
                    && let Rvalue::MakeClosure { fn_id, .. } = rvalue.as_ref()
                    && in_std[f.id.0]
                    && !in_std[fn_id.0]
                {
                    in_std[fn_id.0] = true;
                    changed = true;
                }
            }
        }
        if !changed {
            return in_std;
        }
    }
}

/// The effects of every function, indexed by `FnId`. Call it after drops are inserted and
/// checks are certified.
#[must_use]
pub fn function_effects(module: &MirModule) -> Vec<FnEffects> {
    let in_std = std_functions(module);
    let mut all: Vec<FnEffects> = module
        .functions
        .iter()
        .map(|f| direct::of_function(module, f, in_std[f.id.0]))
        .collect();
    let edges::Edges {
        code: mut calls,
        allocators,
    } = edges::all(module, &mut all);
    for members in recursion::cycles(module, &calls) {
        for f in members {
            all[f].add(Effect::Traps(Trap::Stack));
        }
    }
    calls.extend(allocators);
    loop {
        let mut changed = false;
        for call in &calls {
            if call.caller != call.callee {
                let callee = all[call.callee].clone();
                changed |= all[call.caller].take_from(&callee, FnId(call.callee));
            }
        }
        if !changed {
            return all;
        }
    }
}
