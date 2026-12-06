//! ARC/destructor insertion, overwrite drops, and ghost / `test assert` erasure (`TYP-18`, `CNT-05`).

mod alloc_none_ghosts;
mod delete_checks;
mod drops;
mod ghosts;

#[cfg(test)]
mod tests;

use proto_mir::{
    AssertOrigin, CheckFact, CheckKind, MirFn, MirModule, MirStmt, MirType, Terminator,
};

pub use alloc_none_ghosts::check_alloc_none_ghosts;

/// Options controlling MIR lowering (`proto-lower`).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct LowerOptions {
    /// When `true` (`proto test`), keep `test assert(...)` checks; otherwise erase them.
    pub is_test_build: bool,
}

/// Lowers a `MirModule` in place before C code generation:
/// 1. Erases `test assert(...)` checks in non-test builds.
/// 2. Erases `is_ghost` locals whose assertions have all been proved or erased (`CNT-05`).
/// 3. Converts `MirStmt::LiveEnd` into `MirStmt::Drop` for owning types (`TYP-18`).
/// 4. Inserts `MirStmt::Drop` before overwrites of owning places (evaluating self-referential
///    or aliasing right-hand sides into a fresh temporary first to prevent UAF).
/// 5. Drops discarded owning return values from calls with `dest: None`.
/// 6. Strips borrow-checker-only `LoanStart` / `LoanEnd` markers.
pub fn lower_module(mir: &mut MirModule, opts: LowerOptions) {
    let mut functions = std::mem::take(&mut mir.functions);
    let fn_ret_types: Vec<MirType> = functions.iter().map(|f| f.return_type.clone()).collect();

    for f in &mut functions {
        lower_fn(mir, &fn_ret_types, f, opts);
    }

    mir.functions = functions;
}

fn lower_fn(mir: &MirModule, fn_ret_types: &[MirType], f: &mut MirFn, opts: LowerOptions) {
    // 0. Strip prover-only `EntryAssume` checks (never run at runtime; callers check requirements).
    erase_entry_assumes(f);

    // 1. Erase entire `test assert` regions (condition evaluation + checks) in non-test builds (`H-02`).
    if !opts.is_test_build {
        erase_test_asserts(f);
    }

    // 2. Erase ghost locals only when no remaining uncertified runtime assert depends on them.
    ghosts::erase_proved_ghosts(f);

    // 2b. Delete ONLY checks certified by `proto-certify` (`proved` alone deletes nothing).
    delete_checks::delete_certified_checks(f);

    // 3. Lower `LiveEnd` to `Drop`, insert overwrite/discard drops, and strip loan markers.
    drops::lower_drops_and_loans(mir, fn_ret_types, f);
}

fn erase_entry_assumes(f: &mut MirFn) {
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
