//! Post-proof folding of built-in `target.os` and dead OS branch pruning.
//!
//! `target.os` stays symbolic through type-checking, proving, and certification so
//! every OS branch is checked and proved on every host. Here, after proving, we
//! substitute the build target's `os.Kind` variant, fold branches that become
//! constant, and drop unreachable blocks so C codegen never emits dead OS branches.

use std::collections::{HashMap, HashSet, VecDeque};

use denim_mir::{
    AssertOrigin, BinaryOp, BlockId, CheckFact, EnumId, MirEnum, MirFn, MirLocalId, MirModule,
    MirStmt, MirType, Operand, Place, PlaceBase, Rvalue, StdIntrinsic, Terminator, UnaryOp,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ConstVal {
    EnumTag(usize),
    Int(i128),
    Bool(bool),
    Top,
}

/// The system a program is built for: what `target.os` says in it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TargetOs {
    Windows,
    MacOs,
    Linux,
}

impl TargetOs {
    /// The system this compiler runs on, which a build is for unless it names another.
    #[must_use]
    pub const fn host() -> Self {
        if cfg!(target_os = "windows") {
            Self::Windows
        } else if cfg!(target_os = "macos") {
            Self::MacOs
        } else {
            Self::Linux
        }
    }

    /// The variant of `os.Kind`.
    const fn variant_name(self) -> &'static str {
        match self {
            Self::Windows => "Windows",
            Self::MacOs => "MacOs",
            Self::Linux => "Linux",
        }
    }
}

impl Default for TargetOs {
    fn default() -> Self {
        Self::host()
    }
}

fn variant_idx_of(enums: &[MirEnum], eid: EnumId, os: TargetOs) -> usize {
    let target_name = os.variant_name();
    enums
        .get(eid.0)
        .and_then(|e| e.variants.iter().position(|v| v.name == target_name))
        .unwrap_or(0)
}

/// Replaces `StdIntrinsic::TargetOs` with the build target's `os.Kind` variant,
/// folds constant branches driven by it, and prunes unreachable blocks.
pub(super) fn fold_target_os(mir: &mut MirModule, os: TargetOs) {
    let enums = mir.enums.clone();
    for f in &mut mir.functions {
        if f.is_generic_template {
            continue;
        }
        if replace_target_os_in_fn(f, &enums, os) {
            fold_constant_branches(f);
            prune_unreachable_blocks(f);
        }
    }
}

fn replace_target_os_in_fn(f: &mut MirFn, enums: &[MirEnum], os: TargetOs) -> bool {
    let mut found = false;
    for bb in &mut f.blocks {
        for stmt in &mut bb.stmts {
            if let MirStmt::Assign { rvalue, .. } = stmt
                && let Rvalue::StdIntrinsic {
                    kind: StdIntrinsic::TargetOs,
                    ret_ty: MirType::Enum(eid),
                    ..
                } = rvalue.as_ref()
            {
                let variant_idx = variant_idx_of(enums, *eid, os);
                *rvalue.as_mut() = Rvalue::EnumLit {
                    enum_id: *eid,
                    variant_idx,
                    args: Vec::new(),
                };
                found = true;
            }
        }
    }
    found
}

fn fold_constant_branches(f: &mut MirFn) {
    for _ in 0..8 {
        let exit_states = propagate_constants(f);
        let mut changed = false;
        for (idx, bb) in f.blocks.iter_mut().enumerate() {
            if let Terminator::Branch {
                cond,
                then_bb,
                else_bb,
                ..
            } = &bb.terminator
                && let Some(ConstVal::Bool(b)) = eval_operand(cond, &exit_states[idx])
            {
                let live = if b { *then_bb } else { *else_bb };
                bb.terminator = Terminator::Goto(live);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
}

fn propagate_constants(f: &MirFn) -> Vec<HashMap<MirLocalId, ConstVal>> {
    let n = f.blocks.len();
    let mut in_states: Vec<Option<HashMap<MirLocalId, ConstVal>>> = vec![None; n];
    let mut out_states: Vec<HashMap<MirLocalId, ConstVal>> = vec![HashMap::new(); n];
    if n == 0 {
        return out_states;
    }
    in_states[0] = Some(HashMap::new());
    let elsewhere = written_elsewhere(f);
    let mut queue = VecDeque::new();
    queue.push_back(0usize);

    while let Some(b_idx) = queue.pop_front() {
        let Some(mut state) = in_states[b_idx].clone() else {
            continue;
        };
        for stmt in &f.blocks[b_idx].stmts {
            transfer_stmt(stmt, &mut state);
            for id in &elsewhere {
                state.insert(*id, ConstVal::Top);
            }
        }
        let succs = block_successors(&f.blocks[b_idx].terminator, &state);
        out_states[b_idx] = state.clone();
        for succ in succs {
            if merge_into(&mut in_states[succ.0], &state) {
                queue.push_back(succ.0);
            }
        }
    }
    out_states
}

/// Locals that something besides an assignment can write: lent as `mut`, pointed at, or
/// captured by a closure. What one of them holds is never known from the assignments alone.
fn written_elsewhere(f: &MirFn) -> HashSet<MirLocalId> {
    let mut out = HashSet::new();
    let mut note = |place: &Place| {
        if let PlaceBase::Local(id) = place.base {
            out.insert(id);
        }
    };
    for stmt in f.blocks.iter().flat_map(|bb| &bb.stmts) {
        match stmt {
            MirStmt::Assign { rvalue, .. } => {
                rvalue.visit_operands(|op| {
                    if let Operand::AddrOf(place) = op {
                        note(place);
                    }
                });
                match rvalue.as_ref() {
                    Rvalue::AddrOfPayload { place, .. } | Rvalue::ViewAddrOf { place, .. } => {
                        note(place);
                    }
                    Rvalue::MakeClosure { captures, .. } => {
                        for capture in captures {
                            note(&capture.outer_place);
                        }
                    }
                    _ => {}
                }
            }
            MirStmt::Call { args, .. }
            | MirStmt::CallIndirect { args, .. }
            | MirStmt::ConceptCall { args, .. } => {
                for op in args {
                    if let Operand::AddrOf(place) = op {
                        note(place);
                    }
                }
            }
            _ => {}
        }
    }
    out
}

fn transfer_stmt(stmt: &MirStmt, state: &mut HashMap<MirLocalId, ConstVal>) {
    match stmt {
        MirStmt::Assign { place, rvalue, .. } => {
            if place.projections.is_empty()
                && let PlaceBase::Local(id) = place.base
            {
                let val = eval_rvalue(rvalue, state);
                if let Some(v) = val {
                    state.insert(id, v);
                } else {
                    state.insert(id, ConstVal::Top);
                }
            } else {
                invalidate_place(place, state);
            }
        }
        MirStmt::Call { dest: Some(p), .. }
        | MirStmt::CallIndirect { dest: Some(p), .. }
        | MirStmt::ConceptCall { dest: Some(p), .. } => {
            invalidate_place(p, state);
        }
        MirStmt::Drop { place, .. } => invalidate_place(place, state),
        MirStmt::LiveEnd { local } => {
            state.insert(*local, ConstVal::Top);
        }
        _ => {}
    }
}

fn invalidate_place(place: &Place, state: &mut HashMap<MirLocalId, ConstVal>) {
    if let PlaceBase::Local(id) | PlaceBase::Deref(id) = place.base {
        state.insert(id, ConstVal::Top);
    }
}

fn eval_rvalue(rvalue: &Rvalue, state: &HashMap<MirLocalId, ConstVal>) -> Option<ConstVal> {
    match rvalue {
        Rvalue::Use(op) => eval_operand(op, state),
        Rvalue::EnumLit {
            variant_idx, args, ..
        } if args.is_empty() => Some(ConstVal::EnumTag(*variant_idx)),
        Rvalue::ReadTag(place) => {
            if place.projections.is_empty()
                && let PlaceBase::Local(id) = place.base
                && let Some(ConstVal::EnumTag(idx)) = state.get(&id)
            {
                return Some(ConstVal::Int(i128::try_from(*idx).unwrap_or(0)));
            }
            None
        }
        Rvalue::Unary {
            op: UnaryOp::Not,
            operand,
            ..
        } => match eval_operand(operand, state) {
            Some(ConstVal::Bool(b)) => Some(ConstVal::Bool(!b)),
            _ => None,
        },
        Rvalue::Binary { op, lhs, rhs, .. } => {
            let lv = eval_operand(lhs, state)?;
            let rv = eval_operand(rhs, state)?;
            match (op, lv, rv) {
                (BinaryOp::Eq, ConstVal::Int(a), ConstVal::Int(b)) => Some(ConstVal::Bool(a == b)),
                (BinaryOp::NotEq, ConstVal::Int(a), ConstVal::Int(b)) => {
                    Some(ConstVal::Bool(a != b))
                }
                (BinaryOp::Eq, ConstVal::EnumTag(a), ConstVal::EnumTag(b)) => {
                    Some(ConstVal::Bool(a == b))
                }
                (BinaryOp::NotEq, ConstVal::EnumTag(a), ConstVal::EnumTag(b)) => {
                    Some(ConstVal::Bool(a != b))
                }
                (BinaryOp::Eq, ConstVal::Bool(a), ConstVal::Bool(b)) => {
                    Some(ConstVal::Bool(a == b))
                }
                (BinaryOp::NotEq, ConstVal::Bool(a), ConstVal::Bool(b)) => {
                    Some(ConstVal::Bool(a != b))
                }
                (BinaryOp::And, ConstVal::Bool(a), ConstVal::Bool(b)) => {
                    Some(ConstVal::Bool(a && b))
                }
                (BinaryOp::Or, ConstVal::Bool(a), ConstVal::Bool(b)) => {
                    Some(ConstVal::Bool(a || b))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn eval_operand(op: &Operand, state: &HashMap<MirLocalId, ConstVal>) -> Option<ConstVal> {
    match op {
        Operand::ConstInt(v, _) => Some(ConstVal::Int(*v)),
        Operand::ConstBool(b) => Some(ConstVal::Bool(*b)),
        Operand::Copy(p) | Operand::Move(p) if p.projections.is_empty() => {
            if let PlaceBase::Local(id) = p.base {
                let v = *state.get(&id)?;
                (v != ConstVal::Top).then_some(v)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn block_successors(term: &Terminator, state: &HashMap<MirLocalId, ConstVal>) -> Vec<BlockId> {
    match term {
        Terminator::Goto(b) => vec![*b],
        Terminator::Branch {
            cond,
            then_bb,
            else_bb,
            ..
        } => match eval_operand(cond, state) {
            Some(ConstVal::Bool(true)) => vec![*then_bb],
            Some(ConstVal::Bool(false)) => vec![*else_bb],
            _ => vec![*then_bb, *else_bb],
        },
        Terminator::Return(_) | Terminator::Unreachable => Vec::new(),
    }
}

fn merge_into(
    dest: &mut Option<HashMap<MirLocalId, ConstVal>>,
    src: &HashMap<MirLocalId, ConstVal>,
) -> bool {
    let Some(cur) = dest else {
        *dest = Some(src.clone());
        return true;
    };
    let mut changed = false;
    for (&k, &sv) in src {
        match cur.get(&k).copied() {
            Some(cv) if cv == sv => {}
            Some(ConstVal::Top) => {}
            _ => {
                cur.insert(k, ConstVal::Top);
                changed = true;
            }
        }
    }
    let missing: Vec<MirLocalId> = cur
        .keys()
        .copied()
        .filter(|k| !src.contains_key(k) && cur[k] != ConstVal::Top)
        .collect();
    for k in missing {
        cur.insert(k, ConstVal::Top);
        changed = true;
    }
    changed
}

fn prune_unreachable_blocks(f: &mut MirFn) {
    let n = f.blocks.len();
    if n == 0 {
        return;
    }
    let mut reachable = vec![false; n];
    let mut queue = VecDeque::new();
    reachable[0] = true;
    queue.push_back(0usize);
    while let Some(idx) = queue.pop_front() {
        let succs = match &f.blocks[idx].terminator {
            Terminator::Goto(b) => vec![b.0],
            Terminator::Branch {
                then_bb, else_bb, ..
            } => vec![then_bb.0, else_bb.0],
            Terminator::Return(_) | Terminator::Unreachable => Vec::new(),
        };
        for s in succs {
            if s < n && !reachable[s] {
                reachable[s] = true;
                queue.push_back(s);
            }
        }
    }
    if reachable.iter().all(|&r| r) {
        return;
    }
    let mut remap: Vec<Option<BlockId>> = vec![None; n];
    let mut new_blocks = Vec::new();
    for (old_idx, bb) in f.blocks.drain(..).enumerate() {
        if reachable[old_idx] {
            let new_id = BlockId(new_blocks.len());
            remap[old_idx] = Some(new_id);
            let mut bb = bb;
            bb.id = new_id;
            new_blocks.push(bb);
        }
    }
    for bb in &mut new_blocks {
        match &mut bb.terminator {
            Terminator::Goto(b) => {
                if let Some(nb) = remap[b.0] {
                    *b = nb;
                }
            }
            Terminator::Branch {
                then_bb, else_bb, ..
            } => {
                if let Some(nb) = remap[then_bb.0] {
                    *then_bb = nb;
                }
                if let Some(nb) = remap[else_bb.0] {
                    *else_bb = nb;
                }
            }
            Terminator::Return(_) | Terminator::Unreachable => {}
        }
        for stmt in &mut bb.stmts {
            if let MirStmt::Check { fact, .. } = stmt
                && let CheckFact::Assert {
                    origin: AssertOrigin::LoopInvariant { header_bb },
                    ..
                } = fact.as_mut()
                && let Some(nb) = remap.get(header_bb.0).copied().flatten()
            {
                *header_bb = nb;
            }
        }
    }
    f.blocks = new_blocks;
    f.entry_assume_regions.retain(|&(a, b)| {
        remap.get(a.0).copied().flatten().is_some() && remap.get(b.0).copied().flatten().is_some()
    });
    for (a, b) in &mut f.entry_assume_regions {
        *a = remap[a.0].unwrap_or(*a);
        *b = remap[b.0].unwrap_or(*b);
    }
    f.test_assert_regions.retain(|&(a, b)| {
        remap.get(a.0).copied().flatten().is_some() && remap.get(b.0).copied().flatten().is_some()
    });
    for (a, b) in &mut f.test_assert_regions {
        *a = remap[a.0].unwrap_or(*a);
        *b = remap[b.0].unwrap_or(*b);
    }
}
