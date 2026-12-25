//! ARC/destructor insertion, overwrite drops, and ghost / `test assert` erasure.

mod alloc_none_ghosts;
mod delete_checks;
mod drops;
mod ghosts;
mod target;

#[cfg(test)]
mod tests;

use denim_mir::{
    AssertOrigin, CheckFact, CheckKind, MirFn, MirModule, MirPrintPart, MirStmt, MirType,
    Terminator,
};

pub use alloc_none_ghosts::check_alloc_none_ghosts;
pub use ghosts::kept_ghost_locals_for_check;
pub use target::TargetOs;

/// Options controlling MIR lowering (`denim-lower`).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct LowerOptions {
    /// When `true` (`denim test`), keep `test assert(...)` checks; otherwise erase them.
    pub is_test_build: bool,
    /// What `target.os` is in the program; the host by default.
    pub os: TargetOs,
}

/// Inserts `MirStmt::Drop` for `LiveEnd`, overwrites, and discarded call returns.
/// Keeps `LoanStart` / `LoanEnd` markers intact so `denim-check` can verify drops.
/// Drops can run user code, so `mir.exposure` is found again afterwards.
pub fn insert_drops(mir: &mut MirModule) {
    let mut functions = std::mem::take(&mut mir.functions);
    let fn_ret_types: Vec<MirType> = functions.iter().map(|f| f.return_type.clone()).collect();

    for f in &mut functions {
        if f.is_generic_template {
            continue;
        }
        drops::insert_drops(mir, &fn_ret_types, f);
    }

    mir.functions = functions;
    mir.exposure = denim_mir::exposure::analyze(mir);
}

/// Lowers a `MirModule` in place before C code generation:
/// 1. Erases `test assert(...)` checks in non-test builds.
/// 2. Erases `is_ghost` locals whose assertions have all been proved or erased.
/// 3. Deletes certified checks (unless safety-net mode).
/// 4. Strips borrow-checker-only `LoanStart` / `LoanEnd` markers.
pub fn lower_module(mir: &mut MirModule, opts: LowerOptions) {
    lower_module_inner(mir, opts, false);
}

/// Safety-net lowering: keeps all proved/certified checks and all `EntryAssume` checks
/// (including `elems.rs`, `forall.rs`, and `structs.rs` assumptions) as runtime asserts.
pub fn lower_module_safety_net(mir: &mut MirModule, opts: LowerOptions) {
    lower_module_inner(mir, opts, true);
}

fn lower_module_inner(mir: &mut MirModule, opts: LowerOptions, safety_net: bool) {
    for f in &mut mir.functions {
        if f.is_generic_template {
            continue;
        }
        lower_fn(f, opts, safety_net);
    }
    target::fold_target_os(mir, opts.os);
}

fn lower_fn(f: &mut MirFn, opts: LowerOptions, safety_net: bool) {
    // 0. Strip prover-only `EntryAssume` checks in normal builds; in safety-net mode,
    //    turn certified checks and `EntryAssume`s into runtime checks so every assumption
    //    is executed on every run.
    if safety_net {
        keep_checks_and_assumes_as_runtime(f);
    } else {
        erase_entry_assumes(f);
    }

    // 1. Erase entire `test assert` regions (condition evaluation + checks) in non-test builds (`H-02`).
    if !opts.is_test_build {
        erase_test_asserts(f);
    }

    // 2. Erase ghost locals only when no remaining uncertified runtime assert depends on them.
    ghosts::erase_proved_ghosts(f);

    // 2b. Delete ONLY checks certified by `denim-certify` (`proved` alone deletes nothing).
    if !safety_net {
        delete_checks::delete_certified_checks(f);
    }

    // 3. Strip borrow-checker-only `LoanStart` / `LoanEnd` markers.
    drops::strip_loans(f);
}

fn keep_checks_and_assumes_as_runtime(f: &mut MirFn) {
    for bb in &mut f.blocks {
        for stmt in &mut bb.stmts {
            if let MirStmt::Check {
                certified, fact, ..
            } = stmt
            {
                *certified = false;
                if let CheckFact::Assert {
                    origin, message, ..
                } = fact.as_mut()
                    && *origin == AssertOrigin::EntryAssume
                {
                    *origin = AssertOrigin::Body;
                    if message.is_empty() {
                        message.push(MirPrintPart::Literal("assumption failed".to_string()));
                    }
                }
            }
        }
    }
}

fn erase_entry_assumes(f: &mut MirFn) {
    for &(entry_bb, after_bb) in &f.entry_assume_regions {
        if let Some(bb) = f.blocks.get_mut(entry_bb.0) {
            bb.stmts.clear();
            bb.terminator = Terminator::Goto(after_bb);
        }
    }
    for bb in &mut f.blocks {
        bb.stmts.retain(|stmt| {
            !matches!(
                stmt,
                MirStmt::Check { fact, .. }
                    if matches!(fact.as_ref(), CheckFact::Assert { origin: AssertOrigin::EntryAssume, .. })
            )
        });
    }
}

fn erase_test_asserts(f: &mut MirFn) {
    for &(entry_bb, after_bb) in &f.test_assert_regions {
        if let Some(bb) = f.blocks.get_mut(entry_bb.0) {
            bb.stmts.clear();
            bb.terminator = Terminator::Goto(after_bb);
        }
    }
    for bb in &mut f.blocks {
        bb.stmts.retain(|stmt| {
            !matches!(
                stmt,
                MirStmt::Check {
                    kind: CheckKind::TestAssert,
                    ..
                }
            )
        });
    }
}
