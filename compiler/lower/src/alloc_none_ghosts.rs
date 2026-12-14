//! Post-prove check for allocating ghosts inside `with Alloc.none`.
//!
//! Lives outside the trusted core (`check/`, `prove/`, `lower/ghosts.rs`): at runtime
//! `with Alloc.none` installs a refusing allocator as the safety backstop.

use std::collections::{HashMap, HashSet};

use proto_mir::{CapKind, FnId, MirFn, MirLocalId, MirModule, MirStmt, Place, PlaceBase};
use proto_syntax::SyntaxError;

use crate::LowerOptions;
use crate::ghosts::{compute_ghost_runtime_live, compute_reachable_blocks};

/// Rejects any allocating ghost inside `with Alloc.none` whose assertions were not
/// proved or erased.
#[must_use]
pub fn check_alloc_none_ghosts(mir: &MirModule, opts: LowerOptions) -> Vec<SyntaxError> {
    let allocating_fns = compute_allocating_mir_fns(mir);
    let mut errors = Vec::new();
    for f in &mir.functions {
        if f.pkg.as_deref().is_some_and(|p| p.starts_with("std_")) {
            continue;
        }
        check_fn_alloc_none_ghosts(f, opts, &allocating_fns, &mut errors);
    }
    errors
}

fn compute_allocating_mir_fns(mir: &MirModule) -> HashSet<FnId> {
    let mut allocs: HashSet<FnId> = HashSet::new();
    let mut edges: HashMap<FnId, Vec<FnId>> = HashMap::new();
    for f in &mir.functions {
        let mut called = Vec::new();
        for bb in &f.blocks {
            for stmt in &bb.stmts {
                match stmt {
                    MirStmt::ListPush { .. }
                    | MirStmt::ListInsert { .. }
                    | MirStmt::ListReserve { .. } => {
                        allocs.insert(f.id);
                    }
                    MirStmt::Assign { rvalue, .. } if rvalue.allocates_in_context() => {
                        allocs.insert(f.id);
                    }
                    MirStmt::Call { callee, .. } => called.push(*callee),
                    _ => {}
                }
            }
        }
        edges.insert(f.id, called);
    }
    loop {
        let mut changed = false;
        for (&fid, cs) in &edges {
            if !allocs.contains(&fid) && cs.iter().any(|c| allocs.contains(c)) {
                allocs.insert(fid);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    allocs
}

fn check_fn_alloc_none_ghosts(
    f: &MirFn,
    opts: LowerOptions,
    allocating_fns: &HashSet<FnId>,
    errors: &mut Vec<SyntaxError>,
) {
    let ghost_candidates: HashSet<MirLocalId> = f
        .locals
        .iter()
        .filter(|loc| loc.is_ghost)
        .map(|loc| loc.id)
        .collect();
    if ghost_candidates.is_empty() {
        return;
    }
    let has_alloc_none = f.blocks.iter().any(|bb| {
        bb.in_alloc_none
            || bb.stmts.iter().any(|s| {
                matches!(
                    s,
                    MirStmt::ContextPush {
                        kind: CapKind::Alloc,
                        is_alloc_none: true,
                        ..
                    }
                )
            })
    });
    if !has_alloc_none {
        return;
    }

    let skip_test = (!opts.is_test_build).then_some(f.test_assert_regions.as_slice());
    let reachable = compute_reachable_blocks(f, skip_test);
    let runtime_live = compute_ghost_runtime_live(f, &reachable, &ghost_candidates);

    let ghost_by_line: HashMap<u32, MirLocalId> = ghost_candidates
        .iter()
        .filter(|id| runtime_live.contains(id) && f.locals[id.0].decl_line > 0)
        .map(|&id| (f.locals[id.0].decl_line, id))
        .collect();
    if ghost_by_line.is_empty() {
        return;
    }

    let mut reported: HashSet<MirLocalId> = HashSet::new();
    for (bb_idx, bb) in f.blocks.iter().enumerate() {
        if !reachable[bb_idx] {
            continue;
        }
        let mut cur_none = bb.in_alloc_none;
        for stmt in &bb.stmts {
            match stmt {
                MirStmt::ContextPush {
                    kind: CapKind::Alloc,
                    is_alloc_none,
                    ..
                } => cur_none = *is_alloc_none,
                MirStmt::ContextPop {
                    kind: CapKind::Alloc,
                    prev_alloc_none,
                    ..
                } => cur_none = *prev_alloc_none,
                _ if !cur_none => {}
                MirStmt::Assign {
                    place,
                    rvalue,
                    line,
                    ..
                } if rvalue.allocates_in_context() => {
                    report_ghost_alloc(f, place, *line, &ghost_by_line, &mut reported, errors);
                }
                MirStmt::Call {
                    dest: Some(place),
                    callee,
                    line,
                    ..
                } if allocating_fns.contains(callee) => {
                    report_ghost_alloc(f, place, *line, &ghost_by_line, &mut reported, errors);
                }
                _ => {}
            }
        }
    }
}

fn report_ghost_alloc(
    f: &MirFn,
    place: &Place,
    line: u32,
    ghost_by_line: &HashMap<u32, MirLocalId>,
    reported: &mut HashSet<MirLocalId>,
    errors: &mut Vec<SyntaxError>,
) {
    let ghost_id = match place.base {
        PlaceBase::Local(id) if f.locals[id.0].is_ghost => Some(id),
        _ => ghost_by_line.get(&line).copied(),
    };
    let Some(gid) = ghost_id else { return };
    if !reported.insert(gid) {
        return;
    }
    let loc = &f.locals[gid.0];
    let err = SyntaxError::new(
        format!(
            "ghost `{}` allocates inside `with Alloc = mem.none` because its assertion is not proved",
            loc.name
        ),
        loc.decl_span,
    )
    .with_label("not erased because an assertion depending on it runs at runtime")
    .with_fix("prove the assertion or mark it `test assert`");
    errors.push(err);
}
