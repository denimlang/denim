//! The `hint:` wording of each `denim-check` fix kind that needs no look at the source.
//!
//! The checker says what failed and hands over the names and lines; the words are written here.

use denim_check::CheckFix;
use denim_mir::LoanKind;

/// `None` for the kinds whose wording depends on the source or the MIR (`arena_fix`).
pub(super) fn hint_for(kind: &CheckFix) -> Option<String> {
    moved_value_hint(kind)
        .or_else(|| loan_hint(kind))
        .or_else(|| fixed_hint(kind).map(str::to_string))
}

fn moved_value_hint(kind: &CheckFix) -> Option<String> {
    Some(match kind {
        CheckFix::CloneBeforeMove { name } => {
            format!("call `{name}.clone()` before moving `{name}`")
        }
        CheckFix::CloneBeforeMovingField { field } => {
            format!("call `{field}.clone()` before moving it")
        }
        CheckFix::CloneLocal { name } => format!("call `{name}.clone()` instead"),
        CheckFix::MovedTwice {
            name,
            in_call: true,
        } => {
            format!("call `{name}.clone()` for one of the arguments")
        }
        CheckFix::MovedTwice {
            name,
            in_call: false,
        } => {
            format!("call `{name}.clone()` for one of the uses")
        }
        CheckFix::MovedInPreviousPass { name } => {
            format!("call `{name}.clone()` on each pass, or move `{name}` after the loop ends")
        }
        CheckFix::MovedOnLine { name, line } => format!(
            "call `{name}.clone()` before moving it, or do not use `{name}` after line {line}"
        ),
        CheckFix::FieldMovedInPreviousPass { field } => {
            format!("call `{field}.clone()` on each pass, or move it after the loop ends")
        }
        CheckFix::FieldMovedEarlier { field, whole } => format!(
            "call `{field}.clone()` before moving it, or use the remaining fields of `{whole}` directly"
        ),
        CheckFix::OwnParamOrClone { name } => {
            format!("mark the parameter `own {name}` or call `{name}.clone()`")
        }
        CheckFix::OwnClosureOrDeclareOuter { name } => format!(
            "write `own (...) => ...` to move its captures, or declare `{name}` in the outer scope"
        ),
        CheckFix::BindTemporaryFirst { dest_name } => {
            format!("bind the value to a variable before {dest_name} so it outlives {dest_name}")
        }
        CheckFix::GhostKeepPure { name } => {
            format!("keep `{name}` pure, or move the impure operation into a separate statement")
        }
        CheckFix::FreedWhileBorrowed { holder, target } => match target {
            Some(target) => {
                format!("declare {target} before {holder}, so that it is freed after it")
            }
            None => format!("bind the value to a variable declared before {holder}"),
        },
        _ => return None,
    })
}

/// What to do about a use that conflicts with a borrow still alive.
fn loan_hint(kind: &CheckFix) -> Option<String> {
    let CheckFix::LoanConflict {
        kind,
        mutable,
        holder,
        holder_is_temp,
        used_until,
        target_name: target,
    } = kind
    else {
        return None;
    };
    if let Some(line) = used_until {
        return Some(format!(
            "{holder} is still used on line {line}: move this after that line, or copy what you need first"
        ));
    }
    Some(match (kind, mutable) {
        (LoanKind::With, true) => {
            format!("use {holder} inside the `with mut` block, or move this after the block")
        }
        (LoanKind::With, false) => {
            format!("move this after the `with` block, or copy what you need from `{target}` first")
        }
        (LoanKind::For, true) => {
            format!("mutate {holder} inside the `for mut` loop, or move this after the loop")
        }
        (LoanKind::For, false) => {
            "collect changes into a separate list, or update after the `for` loop".to_string()
        }
        (LoanKind::Switch, true) => {
            format!("mutate {holder} inside the `case`, or move this after the `switch`")
        }
        (LoanKind::Switch, false) => {
            format!("move this after the `switch`, or copy what you need from `{target}` first")
        }
        (LoanKind::Closure, _) if *holder_is_temp => format!(
            "copy what you need from `{target}` before the call, or mutate `{target}` after the call"
        ),
        (LoanKind::Closure, _) => format!(
            "move this after {holder} is last called, or copy what you need from `{target}` first"
        ),
        (LoanKind::View, _) => {
            format!("move this after {holder} is last used, or copy what you need first")
        }
        (LoanKind::Call, _) => format!(
            "copy what you need from `{target}` before the call, or mutate `{target}` after the call"
        ),
        (LoanKind::Comparison, _) => format!(
            "copy what you need from `{target}` before the comparison, or mutate `{target}` after the comparison"
        ),
    })
}

/// The hints that name nothing from the program.
fn fixed_hint(kind: &CheckFix) -> Option<&'static str> {
    arena_hint(kind).or_else(|| value_hint(kind))
}

/// Memory taken inside an arena block, or views that would outlive what they borrow.
fn arena_hint(kind: &CheckFix) -> Option<&'static str> {
    Some(match kind {
        CheckFix::ArenaCallMut => {
            "this call may store an arena allocation into the `mut` argument; copy values out with `.clone_in(mem.heap)`"
        }
        CheckFix::ArenaMixedValues { .. } => {
            "make the container and everything put in it inside this block, not copied or moved in from outside"
        }
        CheckFix::ArenaCallClosure => {
            "this `mut` closure may store an arena allocation into an outer captured variable; copy values out with `.clone_in(mem.heap)`"
        }
        CheckFix::ArenaCallLock => {
            "this call may store an arena allocation in a `Lock`; copy values out with `.clone_in(mem.heap)`"
        }
        CheckFix::ArenaOpaqueFnCall => {
            "this stored function value may store an arena allocation into an outer variable or `Lock`; move the call outside the arena block or copy values out with `.clone_in(mem.heap)`"
        }
        CheckFix::CalleeArenaCallback => {
            "the callback runs inside the callee's arena; copy values out with `.clone_in(mem.heap)` before storing them"
        }
        CheckFix::CalleeLocalCallback => {
            "the callback receives a value that dies when the callee returns; copy the data out instead of storing it"
        }
        CheckFix::OwnParamViewReturn => "return the list itself or a copy",
        CheckFix::OwnParamViewStore => {
            "borrow from a non-`own` parameter, or copy the elements out with `.clone()`"
        }
        CheckFix::NestedElemRule => {
            "store one row at a time, `to[i] = from[i]` in a loop, or write the rows out as `[[a, b], [c, d]]`"
        }
        CheckFix::ViewInOwnedSlot => {
            "copy the view with `.clone()` before storing it in a `ref`, `Lock`, or other owned slot"
        }
        CheckFix::ViewInOwnedSlotParam => {
            "copy the view with `.clone()` before passing it to this function"
        }
        CheckFix::OwnClosureMovesCaptures => "write `own (...) => ...` to move its captures",
        CheckFix::OwnClosureOwnsCaptures => {
            "write `own (...) => ...` so the closure owns its captures"
        }
        CheckFix::OwnCapturedClosure => "make the captured closure `own (...) => ...` as well",
        CheckFix::BorrowingClosureOrCopy => {
            "remove `own` to make a borrowing closure, or copy the data into an owned `[..]T`"
        }
        CheckFix::StoreOwnedList => "store an owned `[..]T` instead of a view",
        CheckFix::ReturnOwnedValue => "return an owned value, adding `.clone()` where it borrows",
        CheckFix::BorrowFromParam => "borrow from a parameter instead of a local variable",
        CheckFix::CloneBeforeLock => "copy it with `.clone_in(mem.heap)` before storing in `Lock`",
        CheckFix::CopyOrDeclareInner => {
            "copy it with `.clone_in(mem.heap)` or declare the destination in the inner scope"
        }
        CheckFix::MakeWithCurrentAlloc => {
            "make the value with `mem.current()` inside a `with Alloc = x.alloc()` block"
        }
        CheckFix::DropWeakHandles => {
            "upgrade or drop `weak` handles instead of copying them into another allocator"
        }
        CheckFix::CloneNotCloneIn => {
            "use `.clone()` instead of `.clone_in(...)` so the shared `ref` handle is not duplicated"
        }
        _ => return None,
    })
}

/// Values read, moved, copied or borrowed where they may not be.
fn value_hint(kind: &CheckFix) -> Option<&'static str> {
    Some(match kind {
        CheckFix::CellMethods => "use `.get()`, `.load()`, or `.replace(...)`",
        CheckFix::CloneInstead => "call `.clone()` instead",
        CheckFix::CloneOrPop => "call `.clone()` or `.pop()` instead",
        CheckFix::CloneSelfInFormat { is_string: true } => {
            "remove `own` to take a read-only view, or call `self.clone()`"
        }
        CheckFix::CloneSelfInFormat { is_string: false } => "call `self.clone()` instead",
        CheckFix::CloneViewThere => "take a copy there: call `.clone()` on the view",
        CheckFix::CopyFirst => {
            "copy what you need into a local first, or pass two different places"
        }
        CheckFix::DifferentIndices => "pass two different indices",
        CheckFix::UseDifferentIndices => "use two different indices",
        CheckFix::DisjointRanges => "use non-overlapping ranges",
        CheckFix::GhostCallNamedFn => "call a pure named function to compute the ghost value",
        CheckFix::GhostCallPureFn => {
            "call a pure function to compute the ghost value, or use its result in real code"
        }
        CheckFix::SeparateStatement => {
            "make the change in a statement of its own, before or after this one"
        }
        CheckFix::StoreOwnText { holds_text: true } => "store a copy: call `.clone()` on the value",
        CheckFix::StoreOwnText { holds_text: false } => {
            "store positions in place of the view, or a `[..]T` with a copy of the elements"
        }
        _ => return None,
    })
}
