//! ARC/destructor insertion, overwrite drops, and ghost / `test assert` erasure.

mod alloc_none_ghosts;
mod delete_checks;
mod drop_flags;
mod drops;
mod ghosts;
mod stack_checks;
mod target;

#[cfg(test)]
mod tests;

use std::collections::HashMap;

use denim_mir::{
    AssertOrigin, BinaryOp, CheckFact, CheckKind, MirEntryFact, MirFactAtom, MirFn, MirLocalId,
    MirModule, MirPrintPart, MirStmt, MirType, Operand, Place, PlaceBase, Rvalue, Terminator,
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
/// 5. Decides where each `drop` written in Denim runs, since no value records it.
/// 6. Adds the stack test to recursive functions.
pub fn lower_module(mir: &mut MirModule, opts: LowerOptions) {
    lower_module_inner(mir, opts, false);
}

/// Safety-net lowering: keeps all proved/certified checks and all `EntryAssume` checks
/// (including `elems.rs`, `forall.rs`, and `structs.rs` assumptions) as runtime asserts.
pub fn lower_module_safety_net(mir: &mut MirModule, opts: LowerOptions) {
    lower_module_inner(mir, opts, true);
}

fn lower_module_inner(mir: &mut MirModule, opts: LowerOptions, safety_net: bool) {
    let mut functions = std::mem::take(&mut mir.functions);
    for f in &mut functions {
        if f.is_generic_template {
            continue;
        }
        lower_fn(f, opts, safety_net);
        drop_flags::add_drop_flags(mir, f);
    }
    mir.functions = functions;
    target::fold_target_os(mir, opts.os);
    // After the target is folded, so that only calls this build makes are followed.
    stack_checks::add_stack_checks(mir);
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
    extract_entry_facts(f);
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

/// Extracts pure, side-effect-free entry comparisons (`x >= 0`, `x in lo..=hi`, `a <= b.len`)
/// from `bb0`'s `EntryAssume` checks before they are erased, so backends can emit `assume` hints.
fn extract_entry_facts(f: &mut MirFn) {
    if f.is_rule_check_fn() || f.is_test || f.blocks.is_empty() {
        return;
    }
    let mut bool_defs: HashMap<MirLocalId, Vec<MirEntryFact>> = HashMap::new();
    let mut atom_defs: HashMap<MirLocalId, MirFactAtom> = HashMap::new();
    let mut facts = Vec::new();
    for stmt in &f.blocks[0].stmts {
        match stmt {
            MirStmt::Assign { place, rvalue, .. } => {
                if !place.projections.is_empty() {
                    break;
                }
                let PlaceBase::Local(id) = place.base else {
                    break;
                };
                if f.locals[id.0].is_param {
                    break;
                }
                match rvalue.as_ref() {
                    Rvalue::Use(op) => {
                        if let Some(a) = operand_to_fact_atom(f, op, &atom_defs) {
                            atom_defs.insert(id, a);
                        }
                    }
                    Rvalue::Len { place: lp, .. } if is_pure_entry_place(f, lp) => {
                        atom_defs.insert(id, MirFactAtom::Len(lp.clone()));
                    }
                    Rvalue::Binary {
                        op,
                        lhs,
                        rhs,
                        result_ty,
                        ..
                    } => match op {
                        BinaryOp::Lt
                        | BinaryOp::LtEq
                        | BinaryOp::Gt
                        | BinaryOp::GtEq
                        | BinaryOp::Eq
                        | BinaryOp::NotEq => {
                            if let (Some(l), Some(r)) = (
                                operand_to_fact_atom(f, lhs, &atom_defs),
                                operand_to_fact_atom(f, rhs, &atom_defs),
                            ) {
                                bool_defs.insert(
                                    id,
                                    vec![MirEntryFact {
                                        lhs: l,
                                        op: *op,
                                        rhs: r,
                                    }],
                                );
                            }
                        }
                        BinaryOp::Shl => {
                            if let MirType::Int(k) = result_ty
                                && let (Some(l), Some(r)) = (
                                    operand_to_fact_atom(f, lhs, &atom_defs),
                                    operand_to_fact_atom(f, rhs, &atom_defs),
                                )
                            {
                                atom_defs
                                    .insert(id, MirFactAtom::Shl(Box::new(l), Box::new(r), *k));
                            }
                        }
                        BinaryOp::And => {
                            if let (Some(l_id), Some(r_id)) =
                                (operand_local(lhs), operand_local(rhs))
                                && let (Some(lf), Some(rf)) =
                                    (bool_defs.get(&l_id), bool_defs.get(&r_id))
                            {
                                let mut combined = lf.clone();
                                combined.extend(rf.iter().cloned());
                                bool_defs.insert(id, combined);
                            }
                        }
                        _ => {}
                    },
                    _ => {}
                }
            }
            MirStmt::Check {
                fact, certified, ..
            } => {
                if let CheckFact::Assert {
                    origin: AssertOrigin::EntryAssume,
                    cond,
                    ..
                } = fact.as_ref()
                {
                    if let Some(cid) = operand_local(cond)
                        && let Some(fs) = bool_defs.get(&cid)
                    {
                        facts.extend(fs.iter().cloned());
                    }
                } else if !*certified {
                    break;
                }
            }
            _ => break,
        }
    }
    f.entry_facts = facts;
}

fn operand_local(op: &Operand) -> Option<MirLocalId> {
    match op {
        Operand::Copy(p) | Operand::Move(p) if p.projections.is_empty() => match p.base {
            PlaceBase::Local(id) => Some(id),
            _ => None,
        },
        _ => None,
    }
}

fn is_pure_entry_place(f: &MirFn, p: &Place) -> bool {
    let is_param_base = match p.base {
        PlaceBase::Local(id) | PlaceBase::Deref(id) => f.locals[id.0].is_param,
        PlaceBase::Global(_) => false,
    };
    is_param_base
        && p.projections
            .iter()
            .all(|proj| matches!(proj, denim_mir::Projection::Field { .. }))
}

fn operand_to_fact_atom(
    f: &MirFn,
    op: &Operand,
    atom_defs: &HashMap<MirLocalId, MirFactAtom>,
) -> Option<MirFactAtom> {
    match op {
        Operand::ConstInt(v, k) => Some(MirFactAtom::Int(*v, *k)),
        Operand::Copy(p) | Operand::Move(p) => {
            if p.projections.is_empty()
                && let PlaceBase::Local(id) = p.base
                && let Some(atom) = atom_defs.get(&id)
            {
                return Some(atom.clone());
            }
            if is_pure_entry_place(f, p) && matches!(p.ty, MirType::Int(_)) {
                Some(MirFactAtom::Place(p.clone()))
            } else {
                None
            }
        }
        _ => None,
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
