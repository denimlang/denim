//! View provenance and borrowing-closure tracking (`TYP-09`, `EXP-14`, `C-07`, `C-10`).

use std::collections::{HashMap, HashSet};

use proto_mir::{
    CapKind, MirFn, MirLocalId, MirModule, MirStmt, MirType, Operand, ParamMode, Place, PlaceBase,
    Rvalue,
};

/// Provenance of a view `[]T` or `Option[[]T]` value: whether it borrows a parameter's buffer
/// (legal to return from a function) or a local stack/owned buffer (forbidden to return/escape).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum ViewOrigin {
    Param,
    Local(MirLocalId),
}

impl ViewOrigin {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Local(id), _) | (_, Self::Local(id)) => Self::Local(id),
            (Self::Param, Self::Param) => Self::Param,
        }
    }
}

pub(super) struct ViewFlowInfo {
    pub borrowing_closures: HashSet<MirLocalId>,
    pub closure_cap_depth: HashMap<MirLocalId, (u32, String)>,
    pub view_origins: HashMap<MirLocalId, ViewOrigin>,
    pub arena_origins: HashMap<MirLocalId, MirLocalId>,
}

pub(super) fn propagate_origins(mir: &MirModule, func: &MirFn) -> ViewFlowInfo {
    let mut info = seed_origins(func);
    for _ in 0..8 {
        let mut changed = false;
        for bb in &func.blocks {
            let mut cur_arena = bb.alloc_holder;
            for stmt in &bb.stmts {
                if let MirStmt::ContextPush { kind: CapKind::Alloc, holder, .. } = stmt {
                    cur_arena = *holder;
                } else if let MirStmt::ContextPop { kind: CapKind::Alloc, prev_holder, .. } = stmt {
                    cur_arena = *prev_holder;
                }
                if step_origin_stmt(mir, func, stmt, cur_arena, &mut info) {
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    info
}

fn seed_origins(func: &MirFn) -> ViewFlowInfo {
    let mut borrowing_closures = HashSet::new();
    let mut view_origins = HashMap::new();
    for (&pid, &mode) in func.params.iter().zip(func.param_modes.iter()) {
        if matches!(strip_ptr(&func.locals[pid.0].ty), MirType::Fn { .. })
            && mode != ParamMode::Own
        {
            borrowing_closures.insert(pid);
        }
        view_origins.insert(pid, ViewOrigin::Param);
    }
    for cap in &func.closure_captures {
        view_origins.insert(cap.local, ViewOrigin::Param);
    }
    for loc in &func.locals {
        if !loc.is_param && !loc.is_temp {
            view_origins.entry(loc.id).or_insert(ViewOrigin::Local(loc.id));
        }
    }
    ViewFlowInfo {
        borrowing_closures,
        closure_cap_depth: HashMap::new(),
        view_origins,
        arena_origins: HashMap::new(),
    }
}

fn step_origin_stmt(
    mir: &MirModule,
    func: &MirFn,
    stmt: &MirStmt,
    cur_arena: Option<MirLocalId>,
    info: &mut ViewFlowInfo,
) -> bool {
    let mut changed = false;
    match stmt {
        MirStmt::Assign { place, rvalue, .. }
            if place.projections.is_empty()
                && let PlaceBase::Local(dest_id) = place.base =>
        {
            if rvalue_is_borrowing_closure(rvalue, &info.borrowing_closures)
                && info.borrowing_closures.insert(dest_id)
            {
                changed = true;
            }
            if let Some((depth, cname)) =
                rvalue_closure_cap_depth(func, rvalue, &info.closure_cap_depth)
                && info
                    .closure_cap_depth
                    .get(&dest_id)
                    .is_none_or(|(prev_d, _)| depth > *prev_d)
            {
                info.closure_cap_depth.insert(dest_id, (depth, cname));
                changed = true;
            }
            if let Some(orig) = rvalue_view_origin(mir, func, rvalue, &info.view_origins)
                && update_view_origin(
                    func,
                    dest_id,
                    orig,
                    is_view_or_cap(mir, &func.locals[dest_id.0].ty),
                    &mut info.view_origins,
                )
            {
                changed = true;
            }
            let dty = &func.locals[dest_id.0].ty;
            if (!mir.is_copy_type(dty) || mir.is_view_type(dty))
                && let Some(h) = rvalue_arena_holder(func, rvalue, cur_arena, &info.arena_origins)
                && update_arena_origin(func, dest_id, h, &mut info.arena_origins)
            {
                changed = true;
            }
        }
        MirStmt::Call { dest: Some(d), args, .. }
        | MirStmt::CallIndirect { dest: Some(d), args, .. }
            if d.projections.is_empty() && let PlaceBase::Local(dest_id) = d.base =>
        {
            if is_view_or_cap(mir, &d.ty)
                && let Some(orig) = call_args_view_origin(mir, func, args, &info.view_origins)
                && update_view_origin(func, dest_id, orig, true, &mut info.view_origins)
            {
                changed = true;
            }
            if !mir.is_copy_type(&d.ty) && let Some(h) = cur_arena {
                changed |= update_arena_origin(func, dest_id, h, &mut info.arena_origins);
            }
        }
        _ => {}
    }
    changed
}

fn update_view_origin(
    func: &MirFn,
    dest_id: MirLocalId,
    orig: ViewOrigin,
    overwrite_self_local: bool,
    origins: &mut HashMap<MirLocalId, ViewOrigin>,
) -> bool {
    let next = match origins.get(&dest_id) {
        Some(&prev)
            if overwrite_self_local
                && !func.locals[dest_id.0].is_temp
                && prev == ViewOrigin::Local(dest_id) =>
        {
            orig
        }
        Some(&prev) => prev.join(orig),
        None => orig,
    };
    if origins.get(&dest_id) != Some(&next) {
        origins.insert(dest_id, next);
        true
    } else {
        false
    }
}

pub(super) fn strip_ptr(ty: &MirType) -> &MirType {
    match ty {
        MirType::Ptr(inner) => inner,
        other => other,
    }
}

pub(super) fn rvalue_is_borrowing_closure(
    rv: &Rvalue,
    borrowing_closures: &HashSet<MirLocalId>,
) -> bool {
    match rv {
        Rvalue::MakeClosure {
            is_own: false,
            captures,
            ..
        } => !captures.is_empty(),
        Rvalue::Use(op) => operand_is_borrowing_closure(op, borrowing_closures),
        _ => false,
    }
}

pub(super) fn operand_is_borrowing_closure(
    op: &Operand,
    borrowing_closures: &HashSet<MirLocalId>,
) -> bool {
    match op {
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => match p.base {
            PlaceBase::Local(id) | PlaceBase::Deref(id) if p.projections.is_empty() => {
                borrowing_closures.contains(&id)
            }
            _ => false,
        },
        _ => false,
    }
}

pub(super) fn rvalue_closure_cap_depth(
    func: &MirFn,
    rv: &Rvalue,
    closure_cap_depth: &HashMap<MirLocalId, (u32, String)>,
) -> Option<(u32, String)> {
    match rv {
        Rvalue::MakeClosure {
            is_own: false,
            captures,
            ..
        } => {
            let mut best: Option<(u32, String)> = None;
            for c in captures {
                if let PlaceBase::Local(cid) | PlaceBase::Deref(cid) = c.outer_place.base {
                    let loc = &func.locals[cid.0];
                    if best.as_ref().is_none_or(|(d, _)| loc.scope_depth > *d) {
                        best = Some((loc.scope_depth, loc.name.clone()));
                    }
                }
            }
            best
        }
        Rvalue::Use(Operand::Copy(p) | Operand::Move(p)) if p.projections.is_empty() => {
            match p.base {
                PlaceBase::Local(id) | PlaceBase::Deref(id) => {
                    closure_cap_depth.get(&id).cloned()
                }
                PlaceBase::Global(_) => None,
            }
        }
        _ => None,
    }
}

pub(super) fn is_view_or_cap(mir: &MirModule, ty: &MirType) -> bool {
    mir.is_view_type(ty) || matches!(ty, MirType::Cap(_))
}

fn type_can_supply_view(mir: &MirModule, ty: &MirType) -> bool {
    match strip_ptr(ty) {
        MirType::View { .. } | MirType::Array { .. } | MirType::List { .. } | MirType::Cap(_) => {
            true
        }
        MirType::Struct(sid) if mir.structs[sid.0].is_resource => true,
        MirType::Option(inner) | MirType::Ref { inner } => type_can_supply_view(mir, inner),
        other => mir.is_view_type(other),
    }
}

fn call_args_view_origin(
    mir: &MirModule,
    func: &MirFn,
    args: &[Operand],
    origins: &HashMap<MirLocalId, ViewOrigin>,
) -> Option<ViewOrigin> {
    let mut acc: Option<ViewOrigin> = None;
    for arg in args {
        if let Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) = arg
            && type_can_supply_view(mir, &p.ty)
            && let Some(o) = place_view_origin(func, p, origins)
        {
            acc = Some(acc.map_or(o, |prev| prev.join(o)));
        }
    }
    acc
}

pub(super) fn rvalue_view_origin(
    mir: &MirModule,
    func: &MirFn,
    rv: &Rvalue,
    origins: &HashMap<MirLocalId, ViewOrigin>,
) -> Option<ViewOrigin> {
    match rv {
        Rvalue::Use(op) | Rvalue::OptionSome(op) => operand_view_origin(mir, func, op, origins),
        Rvalue::OptionNone
        | Rvalue::StdIntrinsic {
            kind: proto_mir::StdIntrinsic::OsArgs,
            ..
        } => Some(ViewOrigin::Param),
        Rvalue::ArrayToView { place, .. }
        | Rvalue::ListToView { place, .. }
        | Rvalue::Slice { place, .. }
        | Rvalue::ReadPayload { place, .. }
        | Rvalue::AddrOfPayload { place, .. } => place_view_origin(func, place, origins),
        Rvalue::StructLit { fields, .. } => {
            let mut acc: Option<ViewOrigin> = None;
            for (_, op) in fields {
                if let Some(o) = operand_view_origin(mir, func, op, origins) {
                    acc = Some(acc.map_or(o, |prev| prev.join(o)));
                }
            }
            acc
        }
        _ => None,
    }
}

pub(super) fn operand_view_origin(
    mir: &MirModule,
    func: &MirFn,
    op: &Operand,
    origins: &HashMap<MirLocalId, ViewOrigin>,
) -> Option<ViewOrigin> {
    match op {
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => {
            if is_view_or_cap(mir, &p.ty) {
                place_view_origin(func, p, origins)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn place_view_origin(
    func: &MirFn,
    place: &Place,
    origins: &HashMap<MirLocalId, ViewOrigin>,
) -> Option<ViewOrigin> {
    match place.base {
        PlaceBase::Local(id) | PlaceBase::Deref(id) => {
            if let Some(&orig) = origins.get(&id) {
                Some(orig)
            } else if func.locals[id.0].is_param {
                Some(ViewOrigin::Param)
            } else if !func.locals[id.0].is_temp {
                Some(ViewOrigin::Local(id))
            } else {
                None
            }
        }
        PlaceBase::Global(_) => Some(ViewOrigin::Param),
    }
}

fn update_arena_origin(func: &MirFn, dst: MirLocalId, h: MirLocalId, map: &mut HashMap<MirLocalId, MirLocalId>) -> bool {
    let d = func.locals[h.0].scope_depth;
    map.get(&dst).is_none_or(|&p| d > func.locals[p.0].scope_depth) && { map.insert(dst, h); true }
}

pub(super) fn operand_arena_holder(op: &Operand, origins: &HashMap<MirLocalId, MirLocalId>) -> Option<MirLocalId> {
    let (Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p)) = op else { return None };
    match p.base {
        PlaceBase::Local(id) | PlaceBase::Deref(id) => origins.get(&id).copied(),
        PlaceBase::Global(_) => None,
    }
}

pub(super) fn rvalue_arena_holder(
    func: &MirFn,
    rv: &Rvalue,
    cur_arena: Option<MirLocalId>,
    origins: &HashMap<MirLocalId, MirLocalId>,
) -> Option<MirLocalId> {
    let mut best = rv.allocates_in_context().then_some(cur_arena).flatten();
    rv.visit_origin_locals(|id| {
        if let Some(&h) = origins.get(&id)
            && best.is_none_or(|p| func.locals[h.0].scope_depth > func.locals[p.0].scope_depth)
        {
            best = Some(h);
        }
    });
    best
}
