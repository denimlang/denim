//! Runs a `drop` only where a value still is: decided here where it is known, and by a `bool`
//! local of the function where a value was moved on one path only.
//!
//! A moved value leaves zero bits behind. Dropping a list or an `Option` made of zero bits does
//! nothing, but a struct with its own `drop` cannot tell zeros from a value, and holds no mark
//! of its own. So every `Drop` of such a local is rewritten from what is known at that point.

use std::collections::{HashMap, HashSet};

use denim_mir::{
    BasicBlock, BlockId, FnId, MirFn, MirLocal, MirLocalId, MirModule, MirStmt, MirType, Operand,
    ParamMode, PayloadKind, Place, PlaceBase, Projection, Rvalue, Span, Terminator,
};

/// One step from a local down to a part of it that can be moved out on its own.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Step {
    Field(usize),
    Payload { variant: usize, field: usize },
}

/// A local, or a part of one that is moved or dropped on its own.
struct Node {
    local: MirLocalId,
    path: Vec<Step>,
}

/// Whether a part may hold a value here, and whether it may be gone. Both are set where the
/// paths that meet here disagree.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
struct State {
    may_hold: bool,
    may_be_gone: bool,
}

/// What one `Drop` turns into.
enum Plan {
    Nothing,
    /// The statements as they are: a whole drop, a call of an enum's `drop`, a payload drop.
    Stmts(Vec<MirStmt>),
    Seq(Vec<Plan>),
    IfSet {
        node: usize,
        set: Box<Plan>,
        unset: Box<Plan>,
    },
}

pub(crate) fn add_drop_flags(mir: &MirModule, f: &mut MirFn) {
    let mut pass = Pass {
        mir,
        nodes: Vec::new(),
        flags: HashMap::new(),
        added: Vec::new(),
    };
    pass.replace_whole_self_drops(f);
    pass.collect_nodes(f);
    if pass.nodes.is_empty() {
        return;
    }
    let entry_states = pass.solve(f);
    let plans = pass.plan_drops(f, &entry_states);
    pass.rewrite(f, plans);
}

/// Whether dropping a value of `ty` that is all zero bits would run a `drop` written in Denim.
fn zeros_run_drop(mir: &MirModule, ty: &MirType, seen: &mut HashSet<MirType>) -> bool {
    if !seen.insert(ty.clone()) {
        return false;
    }
    let result = match ty {
        MirType::Array { elem: inner, .. } | MirType::Option(inner) | MirType::Lock { inner } => {
            zeros_run_drop(mir, inner, seen)
        }
        MirType::Result { ok, err } => {
            zeros_run_drop(mir, ok, seen) || zeros_run_drop(mir, err, seen)
        }
        MirType::Struct(sid) => {
            let s = &mir.structs[sid.0];
            (s.drop_fn.is_some() && !s.is_std_resource_struct())
                || s.fields.iter().any(|f| zeros_run_drop(mir, &f.ty, seen))
        }
        MirType::Enum(eid) => mir.enums[eid.0]
            .variants
            .iter()
            .flat_map(|v| &v.fields)
            .any(|f| zeros_run_drop(mir, &f.ty, seen)),
        _ => false,
    };
    seen.remove(ty);
    result
}

/// The fields of a struct or variant that need a drop, last first, as they are dropped.
fn droppable_fields(mir: &MirModule, fields: &[denim_mir::MirField]) -> Vec<(usize, MirType)> {
    fields
        .iter()
        .enumerate()
        .rev()
        .filter(|(_, f)| mir.needs_drop(&f.ty))
        .map(|(idx, f)| (idx, f.ty.clone()))
        .collect()
}

/// The local and field chain a place names, or `None` for elements, pointees and globals.
fn field_path(place: &Place) -> Option<(MirLocalId, Vec<Step>)> {
    let PlaceBase::Local(local) = place.base else {
        return None;
    };
    let mut path = Vec::with_capacity(place.projections.len());
    for proj in &place.projections {
        let Projection::Field { field_idx, .. } = proj else {
            return None;
        };
        path.push(Step::Field(*field_idx));
    }
    Some((local, path))
}

/// Calls `visit` for every operand of `stmt` that moves its place away.
fn for_each_move(stmt: &MirStmt, mut visit: impl FnMut(&Place)) {
    let mut op = |op: &Operand| {
        if let Operand::Move(place) = op {
            visit(place);
        }
    };
    match stmt {
        MirStmt::Assign { rvalue, .. } => rvalue.visit_operands(op),
        MirStmt::Call { args, .. } => args.iter().for_each(op),
        MirStmt::CallIndirect { callee, args, .. } => {
            op(callee);
            args.iter().for_each(op);
        }
        MirStmt::ListPush { value, .. }
        | MirStmt::AtomicStore { value, .. }
        | MirStmt::LockSet { value, .. }
        | MirStmt::RawWrite { value, .. }
        | MirStmt::ContextPush { value, .. } => op(value),
        MirStmt::ListInsert { index, value, .. } => {
            op(index);
            op(value);
        }
        _ => {}
    }
}

/// The place `stmt` writes a new value to.
fn written_place(stmt: &MirStmt) -> Option<&Place> {
    match stmt {
        MirStmt::Assign { place, .. } => Some(place),
        MirStmt::Call { dest, .. } | MirStmt::CallIndirect { dest, .. } => dest.as_ref(),
        _ => None,
    }
}

fn successors(t: &Terminator) -> Vec<BlockId> {
    match t {
        Terminator::Goto(next) => vec![*next],
        Terminator::Branch {
            then_bb, else_bb, ..
        } => vec![*then_bb, *else_bb],
        Terminator::Return(_) | Terminator::Unreachable => Vec::new(),
    }
}

struct Pass<'a> {
    mir: &'a MirModule,
    nodes: Vec<Node>,
    /// The `bool` local of each node that is tested at runtime.
    flags: HashMap<usize, MirLocalId>,
    /// The locals added to the function: the flags, and one per payload field dropped alone.
    added: Vec<MirLocal>,
}

impl Pass<'_> {
    /// Inside a `drop`, `self = x` replaces the value being dropped. Its fields are dropped, but
    /// its `drop` is the one that is running and must not be entered again.
    fn replace_whole_self_drops(&self, f: &mut MirFn) {
        let Some(sid) = self
            .mir
            .structs
            .iter()
            .position(|s| s.drop_fn == Some(f.id))
        else {
            return;
        };
        let Some(&self_param) = f.params.first() else {
            return;
        };
        let fields = droppable_fields(self.mir, &self.mir.structs[sid].fields);
        for bb in &mut f.blocks {
            let mut stmts = Vec::with_capacity(bb.stmts.len());
            for stmt in std::mem::take(&mut bb.stmts) {
                let MirStmt::Drop { place, .. } = &stmt else {
                    stmts.push(stmt);
                    continue;
                };
                if place.base != PlaceBase::Deref(self_param) || !place.projections.is_empty() {
                    stmts.push(stmt);
                    continue;
                }
                for (field_idx, field_ty) in &fields {
                    let mut field = place.clone();
                    field.projections.push(Projection::Field {
                        struct_id: denim_mir::StructId(sid),
                        field_idx: *field_idx,
                        field_ty: field_ty.clone(),
                    });
                    field.ty = field_ty.clone();
                    stmts.push(MirStmt::Drop {
                        place: field,
                        ty: field_ty.clone(),
                    });
                }
            }
            bb.stmts = stmts;
        }
    }

    /// Makes a node for every dropped local that zero bits would not be safe for, then one for
    /// each part of it that is moved or dropped on its own.
    fn collect_nodes(&mut self, f: &MirFn) {
        for stmt in f.blocks.iter().flat_map(|bb| &bb.stmts) {
            if let MirStmt::Drop { place, .. } = stmt
                && let Some((local, _)) = field_path(place)
            {
                let ty = &f.locals[local.0].ty;
                if zeros_run_drop(self.mir, ty, &mut HashSet::new()) {
                    self.node(local, &[]);
                }
            }
        }
        if self.nodes.is_empty() {
            return;
        }
        for stmt in f.blocks.iter().flat_map(|bb| &bb.stmts) {
            let mut places = Vec::new();
            for_each_move(stmt, |place| places.push(place.clone()));
            if let MirStmt::Drop { place, .. } = stmt {
                places.push(place.clone());
            }
            for place in places {
                if let Some((local, path)) = field_path(&place)
                    && self.find(local, &[]).is_some()
                {
                    self.node(local, &path);
                }
            }
            if let Some((local, path)) = self.payload_move(stmt)
                && self.find(local, &[]).is_some()
            {
                self.node(local, &path);
            }
        }
    }

    fn find(&self, local: MirLocalId, path: &[Step]) -> Option<usize> {
        self.nodes
            .iter()
            .position(|n| n.local == local && n.path == path)
    }

    /// Adds the node at `path`, and every one on the way down to it.
    fn node(&mut self, local: MirLocalId, path: &[Step]) {
        for len in 0..=path.len() {
            if self.find(local, &path[..len]).is_none() {
                self.nodes.push(Node {
                    local,
                    path: path[..len].to_vec(),
                });
            }
        }
    }

    /// What a `ReadPayload` that moves takes away. Where nothing else in the holder would be
    /// left to drop (an `Option`, a `Result`, a variant with one such field and an enum without
    /// its own `drop`), that is the whole holder.
    fn payload_move(&self, stmt: &MirStmt) -> Option<(MirLocalId, Vec<Step>)> {
        let MirStmt::Assign {
            place: dest,
            rvalue,
            ..
        } = stmt
        else {
            return None;
        };
        let Rvalue::ReadPayload {
            place,
            kind,
            field_idx,
            move_out: true,
        } = rvalue.as_ref()
        else {
            return None;
        };
        if !self.mir.needs_drop(&dest.ty) {
            return None;
        }
        let (local, mut path) = field_path(place)?;
        if let PayloadKind::Enum {
            enum_id,
            variant_idx,
        } = kind
        {
            let def = &self.mir.enums[enum_id.0];
            let fields = droppable_fields(self.mir, &def.variants[*variant_idx].fields);
            if def.drop_fn.is_some() || fields.len() > 1 {
                path.push(Step::Payload {
                    variant: *variant_idx,
                    field: *field_idx,
                });
            }
        }
        Some((local, path))
    }

    /// The nodes at `path` and below it.
    fn under<'s>(
        &'s self,
        local: MirLocalId,
        path: &'s [Step],
    ) -> impl Iterator<Item = usize> + 's {
        (0..self.nodes.len())
            .filter(move |&i| self.nodes[i].local == local && self.nodes[i].path.starts_with(path))
    }

    /// The effect of one statement on what is held where.
    fn step(&self, stmt: &MirStmt, states: &mut [State]) {
        let gone = State {
            may_hold: false,
            may_be_gone: true,
        };
        let held = State {
            may_hold: true,
            may_be_gone: false,
        };
        let mut moved = Vec::new();
        for_each_move(stmt, |place| moved.extend(field_path(place)));
        moved.extend(self.payload_move(stmt));
        if let MirStmt::Drop { place, .. } = stmt {
            moved.extend(field_path(place));
        }
        for (local, path) in moved {
            for i in self.under(local, &path) {
                states[i] = gone;
            }
        }
        let Some((local, path)) = written_place(stmt).and_then(field_path) else {
            return;
        };
        for i in self.under(local, &path) {
            states[i] = held;
        }
        // Writing one part of a value makes the value around it exist.
        for len in 0..path.len() {
            if let Some(i) = self.find(local, &path[..len]) {
                states[i].may_hold = true;
            }
        }
    }

    /// The state of every node at the start of every block that can run.
    fn solve(&self, f: &MirFn) -> Vec<Option<Vec<State>>> {
        let captures: HashSet<MirLocalId> = f.closure_captures.iter().map(|c| c.local).collect();
        let entry: Vec<State> = self
            .nodes
            .iter()
            .map(|n| {
                let param = f.locals[n.local.0].is_param || captures.contains(&n.local);
                State {
                    may_hold: param,
                    may_be_gone: !param,
                }
            })
            .collect();
        let mut at_entry: Vec<Option<Vec<State>>> = vec![None; f.blocks.len()];
        at_entry[0] = Some(entry);
        let mut pending = vec![0];
        while let Some(idx) = pending.pop() {
            let Some(mut states) = at_entry[idx].clone() else {
                continue;
            };
            for stmt in &f.blocks[idx].stmts {
                self.step(stmt, &mut states);
            }
            for next in successors(&f.blocks[idx].terminator) {
                let merged = match &at_entry[next.0] {
                    None => states.clone(),
                    Some(old) => old
                        .iter()
                        .zip(&states)
                        .map(|(a, b)| State {
                            may_hold: a.may_hold || b.may_hold,
                            may_be_gone: a.may_be_gone || b.may_be_gone,
                        })
                        .collect(),
                };
                if at_entry[next.0].as_ref() != Some(&merged) {
                    at_entry[next.0] = Some(merged);
                    pending.push(next.0);
                }
            }
        }
        at_entry
    }

    /// A plan for every `Drop` of a node, by block and statement.
    fn plan_drops(
        &mut self,
        f: &MirFn,
        at_entry: &[Option<Vec<State>>],
    ) -> HashMap<(usize, usize), Plan> {
        let mut plans = HashMap::new();
        for (bb_idx, bb) in f.blocks.iter().enumerate() {
            let Some(mut states) = at_entry[bb_idx].clone() else {
                continue;
            };
            for (stmt_idx, stmt) in bb.stmts.iter().enumerate() {
                if let MirStmt::Drop { place, .. } = stmt
                    && let Some((local, path)) = field_path(place)
                    && let Some(node) = self.find(local, &path)
                {
                    let plan = self.plan_node(f, node, place, &states);
                    plans.insert((bb_idx, stmt_idx), plan);
                }
                self.step(stmt, &mut states);
            }
        }
        plans
    }

    fn flag(&mut self, f: &MirFn, node: usize) -> MirLocalId {
        if let Some(&id) = self.flags.get(&node) {
            return id;
        }
        let id = self.add_local(f, "_live", MirType::Bool);
        self.flags.insert(node, id);
        id
    }

    fn add_local(&mut self, f: &MirFn, prefix: &str, ty: MirType) -> MirLocalId {
        let id = MirLocalId(f.locals.len() + self.added.len());
        self.added
            .push(new_local(id, format!("{prefix}{}", id.0), ty));
        id
    }

    fn guarded(&mut self, f: &MirFn, node: usize, state: State, body: Plan) -> Plan {
        if !state.may_hold {
            return Plan::Nothing;
        }
        if !state.may_be_gone {
            return body;
        }
        self.flag(f, node);
        Plan::IfSet {
            node,
            set: Box::new(body),
            unset: Box::new(Plan::Nothing),
        }
    }

    /// Drops the node's value at `place`, or what is left of it.
    fn plan_node(&mut self, f: &MirFn, node: usize, place: &Place, states: &[State]) -> Plan {
        let state = states[node];
        if !state.may_hold {
            return Plan::Nothing;
        }
        let (local, path) = (self.nodes[node].local, self.nodes[node].path.clone());
        let partial = self
            .under(local, &path)
            .any(|i| i != node && states[i].may_be_gone);
        let whole = drop_stmt(place.clone());
        // A struct with its own `drop` never has a part moved out. A part of one is gone only
        // where the whole struct is, so it is dropped whole.
        let body = match place.ty {
            MirType::Struct(sid) if partial && self.mir.structs[sid.0].drop_fn.is_none() => {
                self.plan_fields(f, node, place, sid, states)
            }
            MirType::Enum(eid) if partial => self.plan_enum(f, node, place, eid, states),
            _ => Plan::Stmts(vec![whole]),
        };
        self.guarded(f, node, state, body)
    }

    /// A struct with a part moved out has no `drop` of its own, so its other fields are
    /// dropped one by one.
    fn plan_fields(
        &mut self,
        f: &MirFn,
        node: usize,
        place: &Place,
        sid: denim_mir::StructId,
        states: &[State],
    ) -> Plan {
        let mut parts = Vec::new();
        for (field_idx, field_ty) in droppable_fields(self.mir, &self.mir.structs[sid.0].fields) {
            let mut field = place.clone();
            field.projections.push(Projection::Field {
                struct_id: sid,
                field_idx,
                field_ty: field_ty.clone(),
            });
            field.ty = field_ty;
            let mut path = self.nodes[node].path.clone();
            path.push(Step::Field(field_idx));
            parts.push(match self.find(self.nodes[node].local, &path) {
                Some(child) => self.plan_node(f, child, &field, states),
                None => Plan::Stmts(vec![drop_stmt(field)]),
            });
        }
        Plan::Seq(parts)
    }

    /// An enum with a payload moved out runs its own `drop`, if it has one, and then drops the
    /// payloads that are left. A moved payload also says which variant the value is.
    fn plan_enum(
        &mut self,
        f: &MirFn,
        node: usize,
        place: &Place,
        eid: denim_mir::EnumId,
        states: &[State],
    ) -> Plan {
        let local = self.nodes[node].local;
        let path = self.nodes[node].path.clone();
        let moved: Vec<(usize, usize)> = self
            .under(local, &path)
            .filter(|&i| i != node && states[i].may_be_gone)
            .filter_map(|i| match self.nodes[i].path[path.len()] {
                Step::Payload { variant, .. } => Some((i, variant)),
                Step::Field(_) => None,
            })
            .collect();
        let mut plan = Plan::Stmts(vec![drop_stmt(place.clone())]);
        for (child, variant) in moved.into_iter().rev() {
            let rest = self.plan_variant(f, node, place, eid, variant, states);
            plan = if states[child].may_hold {
                self.flag(f, child);
                Plan::IfSet {
                    node: child,
                    set: Box::new(plan),
                    unset: Box::new(rest),
                }
            } else {
                rest
            };
        }
        plan
    }

    fn plan_variant(
        &mut self,
        f: &MirFn,
        node: usize,
        place: &Place,
        eid: denim_mir::EnumId,
        variant: usize,
        states: &[State],
    ) -> Plan {
        let mut parts = Vec::new();
        if let Some(drop_fn) = self.mir.enums[eid.0].drop_fn {
            parts.push(Plan::Stmts(vec![call_drop(drop_fn, place.clone())]));
        }
        let fields = droppable_fields(self.mir, &self.mir.enums[eid.0].variants[variant].fields);
        for (field_idx, field_ty) in fields {
            let mut path = self.nodes[node].path.clone();
            path.push(Step::Payload {
                variant,
                field: field_idx,
            });
            let kind = PayloadKind::Enum {
                enum_id: eid,
                variant_idx: variant,
            };
            let drop_payload = self.drop_payload(f, place, kind, field_idx, field_ty);
            parts.push(match self.find(self.nodes[node].local, &path) {
                Some(child) => self.guarded(f, child, states[child], drop_payload),
                None => drop_payload,
            });
        }
        Plan::Seq(parts)
    }

    /// Moves one payload field into a new local and drops it there.
    fn drop_payload(
        &mut self,
        f: &MirFn,
        place: &Place,
        kind: PayloadKind,
        field_idx: usize,
        ty: MirType,
    ) -> Plan {
        let id = self.add_local(f, "_dp", ty.clone());
        let dest = Place::local(id, ty);
        let read = MirStmt::Assign {
            place: dest.clone(),
            rvalue: Box::new(Rvalue::ReadPayload {
                place: place.clone(),
                kind,
                field_idx,
                move_out: true,
            }),
            span: Span::new(0, 0),
            line: 0,
        };
        Plan::Stmts(vec![read, drop_stmt(dest)])
    }

    /// Rewrites each block with its plans, keeping every flag in step with its node.
    fn rewrite(&self, f: &mut MirFn, mut plans: HashMap<(usize, usize), Plan>) {
        f.locals.extend(self.added.iter().cloned());
        let entry_flags = self.entry_flags(f);
        for bb_idx in 0..f.blocks.len() {
            let mut block = Builder {
                current: bb_idx,
                stmts: Vec::new(),
            };
            let old = std::mem::take(&mut f.blocks[bb_idx].stmts);
            for (stmt_idx, stmt) in old.into_iter().enumerate() {
                let changes = self.flag_writes(&stmt);
                match plans.remove(&(bb_idx, stmt_idx)) {
                    Some(plan) => self.emit(f, &mut block, &plan),
                    None => block.stmts.push(stmt),
                }
                block.stmts.extend(changes);
            }
            f.blocks[block.current].stmts = block.stmts;
        }
        if !entry_flags.is_empty() {
            prepend_to_entry(f, entry_flags);
        }
    }

    /// Flags of parameters start out set: the caller handed the value over.
    fn entry_flags(&self, f: &MirFn) -> Vec<MirStmt> {
        let mut nodes: Vec<usize> = self.flags.keys().copied().collect();
        nodes.sort_unstable();
        nodes
            .into_iter()
            .filter(|&n| {
                let local = self.nodes[n].local;
                f.locals[local.0].is_param || f.closure_captures.iter().any(|c| c.local == local)
            })
            .map(|n| set_flag(self.flags[&n], true))
            .collect()
    }

    /// The assignments that bring the flags up to date after `stmt`.
    fn flag_writes(&self, stmt: &MirStmt) -> Vec<MirStmt> {
        // Run the statement from a state no statement produces, to see which nodes it sets.
        let mut states = vec![State::default(); self.nodes.len()];
        self.step(stmt, &mut states);
        let mut nodes: Vec<usize> = self.flags.keys().copied().collect();
        nodes.sort_unstable();
        nodes
            .into_iter()
            .filter(|&n| states[n] != State::default())
            .map(|n| set_flag(self.flags[&n], !states[n].may_be_gone))
            .collect()
    }

    fn emit(&self, f: &mut MirFn, block: &mut Builder, plan: &Plan) {
        match plan {
            Plan::Nothing => {}
            Plan::Stmts(stmts) => block.stmts.extend(stmts.iter().cloned()),
            Plan::Seq(parts) => {
                for part in parts {
                    self.emit(f, block, part);
                }
            }
            Plan::IfSet { node, set, unset } => {
                let from = block.current;
                let then_bb = new_block(f, from);
                let else_bb = new_block(f, from);
                let join = new_block(f, from);
                // The join block takes over what ended the block being split.
                let end = &f.blocks[from];
                let (terminator, term_line, term_span) =
                    (end.terminator.clone(), end.term_line, end.term_span);
                let flag = Place::local(self.flags[node], MirType::Bool);
                let end = &mut f.blocks[from];
                end.stmts = std::mem::take(&mut block.stmts);
                end.terminator = Terminator::Branch {
                    cond: Operand::Copy(flag),
                    then_bb,
                    else_bb,
                    line: 0,
                };
                end.term_line = 0;
                end.term_span = Span::new(0, 0);
                f.blocks[join.0].terminator = terminator;
                f.blocks[join.0].term_line = term_line;
                f.blocks[join.0].term_span = term_span;
                for (start, arm) in [(then_bb, set), (else_bb, unset)] {
                    let mut inner = Builder {
                        current: start.0,
                        stmts: Vec::new(),
                    };
                    self.emit(f, &mut inner, arm);
                    f.blocks[inner.current].stmts = inner.stmts;
                    f.blocks[inner.current].terminator = Terminator::Goto(join);
                }
                block.current = join.0;
            }
        }
    }
}

/// The block being filled; a runtime test ends it and goes on in a new one.
struct Builder {
    current: usize,
    stmts: Vec<MirStmt>,
}

/// A new empty block under the same allocator scope as `like`.
fn new_block(f: &mut MirFn, like: usize) -> BlockId {
    let id = BlockId(f.blocks.len());
    let like = &f.blocks[like];
    let block = BasicBlock {
        id,
        stmts: Vec::new(),
        terminator: Terminator::Unreachable,
        term_line: 0,
        term_span: Span::new(0, 0),
        alloc_holder: like.alloc_holder,
        in_alloc_none: like.in_alloc_none,
    };
    f.blocks.push(block);
    id
}

/// Puts `stmts` where they run once, before anything else.
fn prepend_to_entry(f: &mut MirFn, mut stmts: Vec<MirStmt>) {
    let entry_is_a_loop = f
        .blocks
        .iter()
        .any(|bb| successors(&bb.terminator).contains(&BlockId(0)));
    if !entry_is_a_loop {
        stmts.append(&mut f.blocks[0].stmts);
        f.blocks[0].stmts = stmts;
        return;
    }
    let moved = new_block(f, 0);
    f.blocks.swap(0, moved.0);
    f.blocks[0].id = BlockId(0);
    f.blocks[moved.0].id = moved;
    for bb in &mut f.blocks {
        match &mut bb.terminator {
            Terminator::Goto(next) if *next == BlockId(0) => *next = moved,
            Terminator::Branch {
                then_bb, else_bb, ..
            } => {
                for next in [then_bb, else_bb] {
                    if *next == BlockId(0) {
                        *next = moved;
                    }
                }
            }
            _ => {}
        }
    }
    f.blocks[0].stmts = stmts;
    f.blocks[0].terminator = Terminator::Goto(moved);
}

fn new_local(id: MirLocalId, name: String, ty: MirType) -> MirLocal {
    MirLocal {
        id,
        name,
        ty,
        is_param: false,
        is_temp: true,
        is_mut: false,
        mode: ParamMode::Read,
        is_ghost: false,
        is_with_loan: false,
        is_borrowed: false,
        decl_depth: 0,
        source_expr: None,
        elem_rule: None,
        decl_span: Span::new(0, 0),
        decl_line: 0,
    }
}

fn drop_stmt(place: Place) -> MirStmt {
    MirStmt::Drop {
        ty: place.ty.clone(),
        place,
    }
}

fn call_drop(callee: FnId, place: Place) -> MirStmt {
    MirStmt::Call {
        dest: None,
        callee,
        args: vec![Operand::AddrOf(place)],
        arg_spans: vec![Span::new(0, 0)],
        span: Span::new(0, 0),
        line: 0,
    }
}

fn set_flag(flag: MirLocalId, value: bool) -> MirStmt {
    MirStmt::Assign {
        place: Place::local(flag, MirType::Bool),
        rvalue: Box::new(Rvalue::Use(Operand::ConstBool(value))),
        span: Span::new(0, 0),
        line: 0,
    }
}
