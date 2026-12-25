//! Works out where each view comes from: which parameters, locals and scopes it may point into.

use std::collections::{BTreeSet, HashMap, HashSet};

use denim_mir::{
    CapKind, FnId, FormatKind, IndexContainer, LoanKind, MirFn, MirLocalId, MirModule, MirStmt,
    MirType, Operand, ParamMode, Place, PlaceBase, Projection, Rvalue, Span, StdIntrinsic,
};

use crate::liveness::{collect_operand_locals, collect_rvalue_locals};

use super::IndirectCall;
use super::summary::{
    CallArgOrigins, CallSubst, FnEscapeSummary, WriteTarget, call_arg_origins,
    closure_capture_origins, held_written_elsewhere, opaque_stored_worst_case, substitute_invoke,
    substitute_origin, substitute_write_origin,
};

pub(super) const LOCAL_ESCAPE: u32 = u32::MAX;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum OriginSource {
    Param(usize),
    ParamSlot(usize),
    ClosureParam(usize),
    CtxAlloc,
    Held(usize),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum BorrowCopy {
    None,
    Clone,
    CloneIn,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum ScopeCause {
    Borrow {
        local: MirLocalId,
        span: Span,
        is_closure: bool,
        copy: BorrowCopy,
        read_string_span: Option<Span>,
    },
    Arena {
        holder: MirLocalId,
        alloc_span: Span,
    },
    CalleeLocal {
        callee_id: FnId,
        invoke_span: Span,
        is_arena: bool,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Origin {
    pub sources: BTreeSet<OriginSource>,
    pub(super) max_scope: u32,
    pub(super) cause: Option<ScopeCause>,
    pub is_view: bool,
    pub may_own: bool,
    pub(super) min_sink: Option<u32>,
    pub(super) lent: bool,
}

impl Origin {
    pub(crate) fn empty() -> Self {
        Self {
            sources: BTreeSet::new(),
            max_scope: 0,
            cause: None,
            is_view: false,
            may_own: false,
            min_sink: None,
            lent: false,
        }
    }

    pub(super) fn join(&self, other: &Self) -> Self {
        let mut sources = self.sources.clone();
        sources.extend(other.sources.iter().copied());
        let (max_scope, cause) = if other.max_scope > self.max_scope {
            (other.max_scope, other.cause)
        } else if other.max_scope == self.max_scope && self.max_scope > 0 {
            (self.max_scope, pick_better_cause(self.cause, other.cause))
        } else {
            (self.max_scope, self.cause)
        };
        let min_sink = match (self.min_sink, other.min_sink) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (a, b) => a.or(b),
        };
        Self {
            sources,
            max_scope,
            cause,
            is_view: self.is_view || other.is_view,
            may_own: self.may_own || other.may_own,
            min_sink,
            lent: self.lent || other.lent,
        }
    }
}

fn pick_better_cause(a: Option<ScopeCause>, b: Option<ScopeCause>) -> Option<ScopeCause> {
    match (a, b) {
        (None, other) => other,
        (
            Some(ScopeCause::Arena {
                holder: h1,
                alloc_span: s1,
            }),
            Some(ScopeCause::Arena {
                holder: h2,
                alloc_span: s2,
            }),
        ) if h1 == h2 && s1.start == s1.end && s2.end > s2.start => Some(ScopeCause::Arena {
            holder: h2,
            alloc_span: s2,
        }),
        (first, _) => first,
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ClosureRefInfo {
    pub(crate) fn_id: FnId,
    pub(crate) is_own: bool,
    pub(super) owner_depth: u32,
    pub(super) capture_depths: Vec<u32>,
    pub(crate) capture_places: Vec<Place>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum FnTarget {
    Closure(ClosureRefInfo),
    DirectFn(FnId),
    Param(usize),
    ClosureParam(usize),
}

pub(crate) struct FlowInfo {
    pub(super) params: Vec<MirLocalId>,
    addressed: HashSet<MirLocalId>,
    pub(crate) origins: HashMap<MirLocalId, Origin>,
    pub(super) loan_roots: HashMap<MirLocalId, MirLocalId>,
    pub(super) owned_slot_locals: HashSet<MirLocalId>,
    pub(super) fn_targets: HashMap<MirLocalId, Vec<FnTarget>>,
    pub(super) opaque_stored_fns: HashSet<MirLocalId>,
    pub(crate) ptr_targets: HashMap<MirLocalId, BTreeSet<MirLocalId>>,
    pub(crate) raw: RawPointers,
    pub(crate) counts_unowned_text: bool,
}

#[derive(Default)]
pub(crate) struct RawPointers {
    pub(crate) targets: HashMap<MirLocalId, BTreeSet<MirLocalId>>,
    globals: HashSet<MirLocalId>,
    derived: HashSet<MirLocalId>,
    outside: HashSet<MirLocalId>,
    handed_to_outside: HashMap<MirLocalId, BTreeSet<MirLocalId>>,
}

#[derive(Default)]
struct Pointees {
    locals: BTreeSet<MirLocalId>,
    global: bool,
    raw: bool,
}

struct RawScan<'a> {
    mir: &'a MirModule,
    func: &'a MirFn,
    summaries: &'a [FnEscapeSummary],
    loan_roots: &'a HashMap<MirLocalId, MirLocalId>,
}

impl RawPointers {
    fn is_raw(&self, mir: &MirModule, func: &MirFn, id: MirLocalId) -> bool {
        self.derived.contains(&id) || type_contains_raw_ptr(mir, &func.locals[id.0].ty)
    }
}

impl RawScan<'_> {
    fn add_value(&self, place: &Place, known: &RawPointers, out: &mut Pointees) {
        let (PlaceBase::Local(id) | PlaceBase::Deref(id)) = place.base else {
            out.global = true;
            return;
        };
        let root = root_local_of_place(place, self.loan_roots).unwrap_or(id);
        for local in [id, root] {
            if let Some(reached) = known.targets.get(&local) {
                out.locals.extend(reached.iter().copied());
            }
            out.global |= known.globals.contains(&local);
            out.raw |= known.is_raw(self.mir, self.func, local);
        }
    }

    fn add_address(&self, place: &Place, known: &RawPointers, out: &mut Pointees) {
        if let Some(root) = root_local_of_place(place, self.loan_roots) {
            out.locals.insert(root);
            out.raw |= known.is_raw(self.mir, self.func, root);
        }
        if place_traverses_view(self.func, place) {
            self.add_value(place, known, out);
        }
    }

    fn add_operand(&self, op: &Operand, known: &RawPointers, out: &mut Pointees) {
        if let Some(place) = operand_place(op) {
            self.add_value(place, known, out);
        }
    }

    fn add_argument(&self, op: &Operand, known: &RawPointers, out: &mut Pointees) {
        if let Some(place) = operand_place(op) {
            self.add_value(place, known, out);
            self.add_address(place, known, out);
        }
    }

    fn rvalue_pointees(&self, rvalue: &Rvalue, known: &RawPointers, out: &mut Pointees) {
        match rvalue {
            Rvalue::ViewAddrOf { place, .. }
            | Rvalue::ArrayToView { place, .. }
            | Rvalue::ListToView { place, .. }
            | Rvalue::Slice { place, .. } => self.add_address(place, known, out),
            Rvalue::MakeClosure { captures, .. } => {
                for capture in captures {
                    self.add_value(&capture.outer_place, known, out);
                    self.add_address(&capture.outer_place, known, out);
                }
            }
            Rvalue::PtrCast { operand, from, to } => {
                if is_number_cast(from, to) {
                    return;
                }
                if matches!(
                    strip_ptr(from),
                    MirType::List { .. } | MirType::String | MirType::Array { .. }
                ) {
                    self.add_argument(operand, known, out);
                } else {
                    self.add_operand(operand, known, out);
                }
                out.raw = true;
            }
            Rvalue::RawRead { ptr, .. } => {
                self.add_operand(ptr, known, out);
                for inner in out.locals.clone() {
                    if let Some(reached) = known.targets.get(&inner) {
                        out.locals.extend(reached.iter().copied());
                    }
                }
            }
            Rvalue::RawSlice { ptr, .. } => {
                self.add_operand(ptr, known, out);
                out.raw = true;
            }
            _ => {
                rvalue.visit_operands(|op| self.add_operand(op, known, out));
                rvalue.visit_places(|place| self.add_value(place, known, out));
            }
        }
    }

    fn record(&self, holder: MirLocalId, from: &Pointees, known: &mut RawPointers) -> bool {
        if !self.mir.ty_may_borrow(&self.func.locals[holder.0].ty)
            && !is_fn_type(&self.func.locals[holder.0].ty)
        {
            return false;
        }
        let mut changed = false;
        if from.global {
            changed |= known.globals.insert(holder);
        }
        if from.raw {
            changed |= known.derived.insert(holder);
        }
        if !from.locals.is_empty() {
            let reached = known.targets.entry(holder).or_default();
            for &local in &from.locals {
                changed |= reached.insert(local);
            }
        }
        changed
    }

    fn mark_fresh(&self, dest: &Place, from: &mut Pointees, known: &mut RawPointers) {
        if from.locals.is_empty()
            && !from.global
            && type_contains_raw_ptr(self.mir, &dest.ty)
            && let Some(root) = root_local_of_place(dest, self.loan_roots)
        {
            from.locals.insert(root);
            known.outside.insert(root);
        }
    }

    fn record_place(&self, place: &Place, from: &Pointees, known: &mut RawPointers) -> bool {
        let mut changed = false;
        if let Some(holder) = root_local_of_place(place, self.loan_roots) {
            changed |= self.record(holder, from, known);
        }
        if let Some((locals, _)) = known.written(self.mir, self.func, self.loan_roots, place, false)
        {
            for local in locals {
                changed |= self.record(local, from, known);
            }
        }
        changed
    }

    fn step_direct_call(
        &self,
        dest: Option<&Place>,
        callee: FnId,
        args: &[Operand],
        known: &mut RawPointers,
    ) -> bool {
        let Some(summary) = self.summaries.get(callee.0) else {
            return false;
        };
        let from_sources = |origin: &Origin, known: &RawPointers| {
            let mut from = Pointees::default();
            for source in &origin.sources {
                if let OriginSource::Param(k) | OriginSource::ParamSlot(k) | OriginSource::Held(k) =
                    source
                    && let Some(arg) = args.get(*k)
                {
                    self.add_argument(arg, known, &mut from);
                }
            }
            from
        };
        let mut changed = false;
        if let Some(dest) = dest {
            let mut from = from_sources(&summary.ret_origin, known);
            self.mark_fresh(dest, &mut from, known);
            changed |= self.record_place(dest, &from, known);
        }
        let modes = self
            .mir
            .functions
            .get(callee.0)
            .map_or(&[][..], |f| &f.param_modes);
        changed | self.link_args(None, args, modes, known)
    }

    fn link_args(
        &self,
        callee: Option<&Operand>,
        args: &[Operand],
        modes: &[ParamMode],
        known: &mut RawPointers,
    ) -> bool {
        let from = self.handed_in(callee, args, modes, known);
        if !from.raw {
            return false;
        }
        let mut into = Pointees::default();
        if let Some(callee) = callee {
            self.add_operand(callee, known, &mut into);
        }
        for (arg, &mode) in args.iter().zip(modes) {
            if mode == ParamMode::Mut {
                self.add_argument(arg, known, &mut into);
            } else {
                self.add_operand(arg, known, &mut into);
            }
        }
        let mut changed = false;
        for local in into.locals {
            if !type_contains_raw_ptr(self.mir, &self.func.locals[local.0].ty) {
                continue;
            }
            if known.outside.contains(&local) {
                let handed = known.handed_to_outside.entry(local).or_default();
                for &target in &from.locals {
                    changed |= handed.insert(target);
                }
            } else {
                changed |= self.record(local, &from, known);
            }
        }
        changed
    }

    fn handed_in(
        &self,
        callee: Option<&Operand>,
        args: &[Operand],
        modes: &[ParamMode],
        known: &RawPointers,
    ) -> Pointees {
        let mut from = Pointees::default();
        if let Some(callee) = callee {
            self.add_operand(callee, known, &mut from);
        }
        for (i, arg) in args.iter().enumerate() {
            if modes.get(i) == Some(&ParamMode::Own) {
                self.add_operand(arg, known, &mut from);
            } else {
                self.add_argument(arg, known, &mut from);
            }
        }
        from
    }

    fn step_unknown_call(
        &self,
        dest: Option<&Place>,
        callee: Option<&Operand>,
        args: &[Operand],
        arg_modes: &[ParamMode],
        known: &mut RawPointers,
    ) -> bool {
        let mut changed = false;
        if let Some(dest) = dest {
            let from = self.handed_in(callee, args, arg_modes, known);
            changed |= self.record_place(dest, &from, known);
        }
        changed | self.link_args(callee, args, arg_modes, known)
    }

    fn step(&self, stmt: &MirStmt, known: &mut RawPointers) -> bool {
        let mut from = Pointees::default();
        match stmt {
            MirStmt::Assign { place, rvalue, .. } => {
                self.rvalue_pointees(rvalue, known, &mut from);
                if matches!(**rvalue, Rvalue::StdIntrinsic { .. }) {
                    self.mark_fresh(place, &mut from, known);
                }
                let mut changed = self.record_place(place, &from, known);
                if let Rvalue::Replace {
                    place: replaced,
                    value,
                    ..
                } = &**rvalue
                {
                    let mut stored = Pointees::default();
                    self.add_operand(value, known, &mut stored);
                    changed |= self.record_place(replaced, &stored, known);
                }
                changed
            }
            MirStmt::ListPush { place, value, .. }
            | MirStmt::ListInsert { place, value, .. }
            | MirStmt::LockSet { place, value, .. } => {
                self.add_operand(value, known, &mut from);
                self.record_place(place, &from, known)
            }
            MirStmt::RawWrite { ptr, value, .. } => {
                self.add_operand(value, known, &mut from);
                let mut into = Pointees::default();
                self.add_operand(ptr, known, &mut into);
                let mut changed = false;
                for local in into.locals {
                    changed |= self.record(local, &from, known);
                }
                changed
            }
            MirStmt::Call {
                dest, callee, args, ..
            } => self.step_direct_call(dest.as_ref(), *callee, args, known),
            MirStmt::CallIndirect {
                dest,
                callee,
                args,
                arg_modes,
                ..
            } => self.step_unknown_call(dest.as_ref(), Some(callee), args, arg_modes, known),
            MirStmt::ConceptCall {
                dest,
                args,
                arg_modes,
                ..
            } => self.step_unknown_call(dest.as_ref(), None, args, arg_modes, known),
            _ => false,
        }
    }
}

impl RawPointers {
    pub(super) fn reached_from(&self, start: MirLocalId) -> BTreeSet<MirLocalId> {
        let mut seen = BTreeSet::new();
        let mut todo = vec![start];
        while let Some(local) = todo.pop() {
            for links in [&self.targets, &self.handed_to_outside] {
                for &next in links.get(&local).into_iter().flatten() {
                    if seen.insert(next) {
                        todo.push(next);
                    }
                }
            }
        }
        seen.remove(&start);
        seen
    }

    pub(super) fn knows_memory(
        &self,
        place: &Place,
        loan_roots: &HashMap<MirLocalId, MirLocalId>,
    ) -> bool {
        let (PlaceBase::Local(id) | PlaceBase::Deref(id)) = place.base else {
            return false;
        };
        let root = root_local_of_place(place, loan_roots).unwrap_or(id);
        [id, root].iter().any(|local| {
            self.targets
                .get(local)
                .is_some_and(|reached| reached.iter().any(|t| !self.outside.contains(t)))
        })
    }

    fn written(
        &self,
        mir: &MirModule,
        func: &MirFn,
        loan_roots: &HashMap<MirLocalId, MirLocalId>,
        place: &Place,
        by_callee: bool,
    ) -> Option<(Vec<MirLocalId>, bool)> {
        let (PlaceBase::Local(id) | PlaceBase::Deref(id)) = place.base else {
            return type_contains_raw_ptr(mir, &place.ty).then(|| (Vec::new(), true));
        };
        let root = root_local_of_place(place, loan_roots).unwrap_or(id);
        if !self.is_raw(mir, func, id) && !self.is_raw(mir, func, root) {
            return None;
        }
        let through_mut_ptr = matches!(place.base, PlaceBase::Deref(_))
            && matches!(strip_ptr(&func.locals[id.0].ty), MirType::ViewPtr { .. });
        let into =
            through_mut_ptr || (!place.projections.is_empty() && place_traverses_view(func, place));
        let through = into
            || (by_callee
                && (type_contains_raw_ptr(mir, strip_ptr(&place.ty))
                    || mir.is_view_type(strip_ptr(&place.ty))));
        if !through {
            return None;
        }
        let mut locals = BTreeSet::new();
        let mut global = false;
        for local in [id, root] {
            if let Some(reached) = self.targets.get(&local) {
                locals.extend(reached.iter().copied());
            }
            global |= self.globals.contains(&local);
        }
        if locals.is_empty() && !global {
            locals.insert(root);
        }
        Some((locals.into_iter().collect(), global))
    }
}

fn collect_raw_pointers(
    mir: &MirModule,
    func: &MirFn,
    summaries: &[FnEscapeSummary],
    loan_roots: &HashMap<MirLocalId, MirLocalId>,
) -> RawPointers {
    let mut known = RawPointers::default();
    let captures = func.closure_captures.iter().map(|c| c.local);
    for id in func.params.iter().copied().chain(captures) {
        if mir.ty_may_borrow(&func.locals[id.0].ty) {
            known.targets.entry(id).or_default().insert(id);
            if !matches!(
                strip_ptr(&func.locals[id.0].ty),
                MirType::Struct(_) | MirType::Enum(_)
            ) {
                known.outside.insert(id);
            }
        }
    }
    let scan = RawScan {
        mir,
        func,
        summaries,
        loan_roots,
    };
    loop {
        let mut changed = false;
        for stmt in func.blocks.iter().flat_map(|bb| &bb.stmts) {
            changed |= scan.step(stmt, &mut known);
        }
        if !changed {
            return known;
        }
    }
}

fn collect_mut_ptr_targets(
    mir: &MirModule,
    func: &MirFn,
    loan_roots: &HashMap<MirLocalId, MirLocalId>,
) -> HashMap<MirLocalId, BTreeSet<MirLocalId>> {
    let mut targets: HashMap<MirLocalId, BTreeSet<MirLocalId>> = HashMap::new();
    loop {
        let mut changed = false;
        for stmt in func.blocks.iter().flat_map(|bb| &bb.stmts) {
            changed |= step_mut_ptr_targets(mir, stmt, loan_roots, &mut targets);
        }
        if !changed {
            return targets;
        }
    }
}

fn step_mut_ptr_targets(
    mir: &MirModule,
    stmt: &MirStmt,
    loan_roots: &HashMap<MirLocalId, MirLocalId>,
    targets: &mut HashMap<MirLocalId, BTreeSet<MirLocalId>>,
) -> bool {
    let mut read = HashSet::new();
    let mut pointed = BTreeSet::new();
    let mut written: Vec<&Place> = Vec::new();
    match stmt {
        MirStmt::Assign { place, rvalue, .. } => {
            written.push(place);
            collect_rvalue_locals(rvalue, &mut read);
            if let Rvalue::ViewAddrOf {
                place: target,
                mutable: true,
            } = rvalue.as_ref()
            {
                pointed.extend(root_local_of_place(target, loan_roots));
            }
            if let Rvalue::ListTryPush { place, .. }
            | Rvalue::ListTryInsert { place, .. }
            | Rvalue::Replace { place, .. } = rvalue.as_ref()
            {
                written.push(place);
            }
        }
        MirStmt::ListPush { place, value, .. } | MirStmt::ListInsert { place, value, .. } => {
            written.push(place);
            collect_operand_locals(value, &mut read);
        }
        MirStmt::Call { dest, args, .. } | MirStmt::ConceptCall { dest, args, .. } => {
            written.extend(dest);
            written.extend(args.iter().filter_map(operand_place));
            for arg in args {
                collect_operand_locals(arg, &mut read);
            }
        }
        MirStmt::CallIndirect {
            dest, callee, args, ..
        } => {
            written.extend(dest);
            written.extend(args.iter().filter_map(operand_place));
            collect_operand_locals(callee, &mut read);
            for arg in args {
                collect_operand_locals(arg, &mut read);
            }
        }
        _ => {}
    }
    for id in read {
        if let Some(reached) = targets.get(&id) {
            pointed.extend(reached);
        }
    }
    let mut changed = false;
    for place in written {
        if mir.contains_mut_ptr(&place.ty)
            && let Some(holder) = root_local_of_place(place, loan_roots)
        {
            let known = targets.entry(holder).or_default();
            for &target in &pointed {
                changed |= target != holder && known.insert(target);
            }
        }
    }
    changed
}

fn operand_place(op: &Operand) -> Option<&Place> {
    match op {
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => Some(p),
        _ => None,
    }
}

impl FlowInfo {
    pub(super) fn is_unaddressed_temp(&self, func: &MirFn, id: MirLocalId) -> bool {
        func.locals[id.0].is_temp && !self.addressed.contains(&id)
    }

    pub(crate) fn pointees_written(
        &self,
        mir: &MirModule,
        place: &Place,
        is_call_arg: bool,
    ) -> Vec<MirLocalId> {
        let through_ptr = place
            .projections
            .iter()
            .any(|p| matches!(p, Projection::PtrDeref { .. }));
        let is_mut_ptr_arg = is_call_arg
            && (mir.contains_mut_ptr(&place.ty) || type_contains_raw_mut_ptr(mir, &place.ty));
        if !through_ptr && !is_mut_ptr_arg {
            return Vec::new();
        }
        let mut out = BTreeSet::new();
        if let Some(root) = root_local_of_place(place, &self.loan_roots) {
            if let Some(targets) = self.ptr_targets.get(&root) {
                out.extend(targets.iter().copied());
            }
            if is_call_arg
                && type_contains_raw_mut_ptr(mir, &place.ty)
                && let Some(targets) = self.raw.targets.get(&root)
            {
                out.extend(targets.iter().filter(|t| !self.raw.outside.contains(t)));
            }
        }
        out.into_iter().collect()
    }

    pub(crate) fn raw_written(
        &self,
        mir: &MirModule,
        func: &MirFn,
        place: &Place,
        by_callee: bool,
    ) -> Option<(Vec<MirLocalId>, bool)> {
        self.raw
            .written(mir, func, &self.loan_roots, place, by_callee)
    }
}

pub(super) fn collect_owned_slot_locals(func: &MirFn) -> HashSet<MirLocalId> {
    let mut owned = HashSet::new();
    for bb in &func.blocks {
        for stmt in &bb.stmts {
            match stmt {
                MirStmt::Assign { place, rvalue, .. }
                    if place.projections.is_empty()
                        && let PlaceBase::Local(id) = place.base
                        && matches!(
                            rvalue.as_ref(),
                            Rvalue::RefMakeMut { .. } | Rvalue::RefTryMakeMut { .. }
                        ) =>
                {
                    owned.insert(id);
                }
                MirStmt::LoanStart {
                    holder,
                    target,
                    mutable: true,
                    kind: LoanKind::With | LoanKind::For | LoanKind::Switch,
                    ..
                } if matches!(
                    strip_ptr(&target.ty),
                    MirType::Ref { .. } | MirType::Lock { .. }
                ) =>
                {
                    owned.insert(*holder);
                }
                _ => {}
            }
        }
    }
    loop {
        let mut changed = false;
        for bb in &func.blocks {
            for stmt in &bb.stmts {
                match stmt {
                    MirStmt::LoanStart {
                        holder,
                        target,
                        mutable: true,
                        kind: LoanKind::With | LoanKind::For | LoanKind::Switch,
                        ..
                    } if matches!(
                        target.base,
                        PlaceBase::Local(t) | PlaceBase::Deref(t) if owned.contains(&t)
                    ) =>
                    {
                        changed |= owned.insert(*holder);
                    }
                    MirStmt::Assign { place, rvalue, .. }
                        if place.projections.is_empty()
                            && let PlaceBase::Local(id) = place.base
                            && let Rvalue::Use(Operand::AddrOf(p))
                            | Rvalue::AddrOfPayload { place: p, .. } = rvalue.as_ref()
                            && matches!(
                                p.base,
                                PlaceBase::Local(t) | PlaceBase::Deref(t) if owned.contains(&t)
                            ) =>
                    {
                        changed |= owned.insert(id);
                    }
                    _ => {}
                }
            }
        }
        if !changed {
            break;
        }
    }
    owned
}

pub(super) fn is_owned_slot_place(
    func: &MirFn,
    place: &Place,
    owned_slot_locals: &HashSet<MirLocalId>,
) -> bool {
    match place.base {
        PlaceBase::Global(_) => true,
        PlaceBase::Local(id) | PlaceBase::Deref(id) => {
            owned_slot_locals.contains(&id)
                || matches!(
                    strip_ptr(&func.locals[id.0].ty),
                    MirType::Ref { .. } | MirType::Lock { .. } | MirType::Weak { .. }
                )
        }
    }
}

pub(crate) fn collect_mut_loan_roots(func: &MirFn) -> HashMap<MirLocalId, MirLocalId> {
    let mut direct = HashMap::new();
    for bb in &func.blocks {
        for stmt in &bb.stmts {
            if let MirStmt::LoanStart {
                holder,
                target,
                mutable: true,
                kind: LoanKind::With | LoanKind::For | LoanKind::Switch,
                ..
            } = stmt
                && let PlaceBase::Local(t) | PlaceBase::Deref(t) = target.base
            {
                direct.insert(*holder, t);
            }
        }
    }
    direct
        .keys()
        .map(|&h| {
            let mut cur = h;
            let mut visited = HashSet::new();
            visited.insert(cur);
            while let Some(&n) = direct.get(&cur) {
                if !visited.insert(n) {
                    break;
                }
                cur = n;
            }
            (h, cur)
        })
        .collect()
}

pub(crate) fn root_local_of_place(
    p: &Place,
    roots: &HashMap<MirLocalId, MirLocalId>,
) -> Option<MirLocalId> {
    match p.base {
        PlaceBase::Local(id) | PlaceBase::Deref(id) => Some(roots.get(&id).copied().unwrap_or(id)),
        PlaceBase::Global(_) => None,
    }
}

struct OriginCtx<'a> {
    mir: &'a MirModule,
    func: &'a MirFn,
    summaries: &'a [FnEscapeSummary],
}

pub(crate) struct CallbackCall<'a> {
    pub(crate) operands: Option<&'a [Operand]>,
    pub(crate) alloc: &'a Origin,
    pub(crate) args: &'a [Origin],
    pub(crate) borrows: &'a [Origin],
    pub(crate) slot_borrows: &'a [Origin],
    pub(crate) mut_places: &'a [Vec<Place>],
}

pub(crate) trait ClosureEnv {
    fn captures(
        &mut self,
        closure: &ClosureRefInfo,
        callee_place: Option<&Place>,
    ) -> (Vec<Origin>, Vec<Origin>);

    fn callee(&mut self, callee: &Operand, written_ty: &MirType) -> Origin;

    fn tracks_kept_args(&self) -> bool;
}

struct FlowEnv<'a> {
    mir: &'a MirModule,
    func: &'a MirFn,
    info: &'a FlowInfo,
}

impl ClosureEnv for FlowEnv<'_> {
    fn captures(
        &mut self,
        closure: &ClosureRefInfo,
        callee_place: Option<&Place>,
    ) -> (Vec<Origin>, Vec<Origin>) {
        closure_capture_origins(self.mir, self.func, closure, callee_place, self.info)
    }

    fn callee(&mut self, callee: &Operand, written_ty: &MirType) -> Origin {
        operand_origin(self.mir, self.func, callee, self.info).join(&closure_env_borrow(
            self.mir, self.func, callee, written_ty, self.info,
        ))
    }

    fn tracks_kept_args(&self) -> bool {
        false
    }
}

pub(crate) fn propagate_origins(
    mir: &MirModule,
    func: &MirFn,
    summaries: &[FnEscapeSummary],
) -> FlowInfo {
    let ctx = OriginCtx {
        mir,
        func,
        summaries,
    };
    let mut info = seed_origins(mir, func, summaries);
    loop {
        let mut changed = false;
        for bb in &func.blocks {
            let mut cur_arena = bb.alloc_holder;
            for stmt in &bb.stmts {
                if let MirStmt::ContextPush {
                    kind: CapKind::Alloc,
                    holder,
                    ..
                } = stmt
                {
                    cur_arena = *holder;
                } else if let MirStmt::ContextPop {
                    kind: CapKind::Alloc,
                    prev_holder,
                    ..
                } = stmt
                {
                    cur_arena = *prev_holder;
                }
                if step_origin_stmt(&ctx, stmt, cur_arena, &mut info) {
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

fn seed_origins(mir: &MirModule, func: &MirFn, summaries: &[FnEscapeSummary]) -> FlowInfo {
    let mut origins = HashMap::new();
    let mut fn_targets: HashMap<MirLocalId, Vec<FnTarget>> = HashMap::new();

    for (k, &pid) in func.params.iter().enumerate() {
        let pty = strip_ptr(&func.locals[pid.0].ty);
        if is_fn_type(pty) {
            fn_targets.insert(pid, vec![FnTarget::Param(k)]);
        }
        if !owns_nothing(mir, pty) {
            let mode = func.param_modes.get(k).copied().unwrap_or(ParamMode::Read);
            let is_view = mir.is_view_type(pty)
                || matches!(pty, MirType::Cap(_))
                || (is_fn_type(pty) && mode != ParamMode::Own);
            let min_sink =
                if matches!(pty, MirType::Fn { is_mut: true, .. }) || mir.contains_mut_ptr(pty) {
                    Some(0)
                } else {
                    None
                };
            origins.insert(
                pid,
                Origin {
                    sources: BTreeSet::from([OriginSource::Param(k)]),
                    max_scope: 0,
                    cause: None,
                    is_view,
                    may_own: false,
                    min_sink,
                    lent: false,
                },
            );
        }
    }

    for (a, cap) in func.closure_captures.iter().enumerate() {
        let cty = strip_ptr(&cap.ty);
        if is_fn_type(cty) {
            fn_targets.insert(cap.local, vec![FnTarget::ClosureParam(a)]);
        }
        if !owns_nothing(mir, cty) {
            let is_view = mir.is_view_type(cty)
                || matches!(cty, MirType::Cap(_))
                || (is_fn_type(cty) && !cap.by_move);
            let min_sink =
                if matches!(cty, MirType::Fn { is_mut: true, .. }) || mir.contains_mut_ptr(cty) {
                    Some(0)
                } else {
                    None
                };
            origins.insert(
                cap.local,
                Origin {
                    sources: BTreeSet::from([OriginSource::ClosureParam(a)]),
                    max_scope: 0,
                    cause: None,
                    is_view,
                    may_own: false,
                    min_sink,
                    lent: false,
                },
            );
        }
    }

    let loan_roots = collect_mut_loan_roots(func);
    let ptr_targets = collect_mut_ptr_targets(mir, func, &loan_roots);
    let raw = collect_raw_pointers(mir, func, summaries, &loan_roots);
    FlowInfo {
        params: func.params.clone(),
        addressed: collect_addressed(mir, func, summaries, &loan_roots),
        origins,
        loan_roots,
        owned_slot_locals: collect_owned_slot_locals(func),
        fn_targets,
        opaque_stored_fns: HashSet::new(),
        ptr_targets,
        raw,
        counts_unowned_text: false,
    }
}

fn step_origin_stmt(
    ctx: &OriginCtx<'_>,
    stmt: &MirStmt,
    cur_arena: Option<MirLocalId>,
    info: &mut FlowInfo,
) -> bool {
    let mut changed = false;
    match stmt {
        MirStmt::Assign {
            place,
            rvalue,
            span,
            ..
        } => {
            if place.projections.is_empty()
                && let PlaceBase::Local(dest_id) = place.base
            {
                changed |= track_fn_targets(ctx.func, dest_id, rvalue, info);
            }
            let rv_orig = if place.projections.is_empty()
                && matches!(place.base, PlaceBase::Local(id) if ctx.func.locals[id.0].is_borrowed)
                && !ctx.mir.is_copy_type(&place.ty)
                && let Rvalue::Use(Operand::Copy(src)) = rvalue.as_ref()
            {
                place_borrow_origin(ctx.mir, ctx.func, src, info)
            } else {
                rvalue_origin(
                    &RvalueSite {
                        mir: ctx.mir,
                        summaries: ctx.summaries,
                        func: ctx.func,
                        info,
                        cur_arena,
                        stmt_span: *span,
                    },
                    rvalue,
                    &place.ty,
                )
            };
            changed |= join_place_write_origin(ctx.mir, ctx.func, place, &rv_orig, info);

            if let Rvalue::ListTryPush {
                place: lp, value, ..
            }
            | Rvalue::ListTryInsert {
                place: lp, value, ..
            }
            | Rvalue::Replace {
                place: lp, value, ..
            } = rvalue.as_ref()
            {
                let vo = operand_origin(ctx.mir, ctx.func, value, info);
                changed |= join_place_write_origin(ctx.mir, ctx.func, lp, &vo, info);
            }
        }
        MirStmt::ListPush { place, value, .. } | MirStmt::ListInsert { place, value, .. } => {
            let vo = operand_origin(ctx.mir, ctx.func, value, info);
            changed |= join_place_write_origin(ctx.mir, ctx.func, place, &vo, info);
        }
        MirStmt::RawWrite { ptr, value, .. } => {
            let vo = operand_origin(ctx.mir, ctx.func, value, info);
            let written =
                operand_place(ptr).and_then(|p| info.raw_written(ctx.mir, ctx.func, p, true));
            for target in written.into_iter().flat_map(|(targets, _)| targets) {
                if !owns_nothing(ctx.mir, &ctx.func.locals[target.0].ty) {
                    changed |= update_origin(ctx.func, target, &vo, &mut info.origins);
                }
            }
        }
        MirStmt::Call {
            dest,
            callee,
            args,
            span,
            ..
        } => {
            changed |=
                step_direct_call_origin(ctx, dest.as_ref(), *callee, args, cur_arena, *span, info);
        }
        MirStmt::CallIndirect {
            dest,
            callee,
            args,
            arg_modes,
            span,
            ..
        } => {
            let call = IndirectCall {
                dest: dest.as_ref(),
                callee,
                args,
                arg_modes,
            };
            changed |= step_indirect_call_origin(ctx, &call, cur_arena, *span, info);
        }
        MirStmt::ConceptCall {
            dest,
            args,
            arg_modes,
            span,
            ..
        } => {
            changed |= step_concept_call_origin(
                ctx,
                dest.as_ref(),
                args,
                arg_modes,
                cur_arena,
                *span,
                info,
            );
        }
        _ => {}
    }
    changed
}

fn join_place_write_origin(
    mir: &MirModule,
    func: &MirFn,
    place: &Place,
    orig: &Origin,
    info: &mut FlowInfo,
) -> bool {
    join_write_origin(mir, func, place, orig, false, false, info)
}

fn join_arg_write_origin(
    mir: &MirModule,
    func: &MirFn,
    place: &Place,
    orig: &Origin,
    through: bool,
    info: &mut FlowInfo,
) -> bool {
    join_write_origin(mir, func, place, orig, true, through, info)
}

fn join_write_origin(
    mir: &MirModule,
    func: &MirFn,
    place: &Place,
    orig: &Origin,
    is_call_arg: bool,
    through: bool,
    info: &mut FlowInfo,
) -> bool {
    let through_ptr = place
        .projections
        .iter()
        .any(|p| matches!(p, Projection::PtrDeref { .. }));
    let eff_orig = if through_ptr {
        Origin {
            min_sink: None,
            ..orig.clone()
        }
    } else {
        orig.clone()
    };
    let mut changed = false;
    match place.base {
        PlaceBase::Local(dest_id) => {
            let dest = &func.locals[dest_id.0];
            if !owns_nothing(mir, &dest.ty) {
                changed |= update_origin(func, dest_id, &eff_orig, &mut info.origins);
            }
        }
        PlaceBase::Deref(ptr_id) => {
            if !owns_nothing(mir, &func.locals[ptr_id.0].ty) {
                changed |= update_origin(func, ptr_id, &eff_orig, &mut info.origins);
            }
            if let Some(&root_id) = info.loan_roots.get(&ptr_id)
                && !owns_nothing(mir, &func.locals[root_id.0].ty)
            {
                changed |= update_origin(func, root_id, &eff_orig, &mut info.origins);
            }
        }
        PlaceBase::Global(_) => {}
    }
    let written = Origin {
        min_sink: None,
        ..orig.clone()
    };
    let mut targets = info.pointees_written(mir, place, is_call_arg);
    if let Some((raw, _)) = info.raw_written(mir, func, place, through) {
        targets.extend(raw);
    }
    for target in targets {
        if !owns_nothing(mir, &func.locals[target.0].ty) {
            changed |= update_origin(func, target, &written, &mut info.origins);
        }
    }
    changed
}

pub(crate) fn pointed_elsewhere(
    mir: &MirModule,
    func: &MirFn,
    place: &Place,
    info: &FlowInfo,
) -> Vec<MirLocalId> {
    let own = root_local_of_place(place, &info.loan_roots);
    let mut targets = info.pointees_written(mir, place, true);
    if let Some((raw, _)) = info.raw_written(mir, func, place, true) {
        targets.extend(raw);
    }
    targets.retain(|&t| {
        Some(t) != own
            && !func.locals[t.0].is_temp
            && !owns_nothing(mir, &func.locals[t.0].ty)
            && is_separate_place(func, t, info)
    });
    targets
}

fn is_separate_place(func: &MirFn, id: MirLocalId, info: &FlowInfo) -> bool {
    let lent_param = func
        .params
        .iter()
        .zip(&func.param_modes)
        .any(|(&p, &mode)| p == id && mode != ParamMode::Own);
    lent_param
        || func.closure_captures.iter().any(|c| c.local == id)
        || info.addressed.contains(&id)
}

fn collect_addressed(
    mir: &MirModule,
    func: &MirFn,
    summaries: &[FnEscapeSummary],
    loan_roots: &HashMap<MirLocalId, MirLocalId>,
) -> HashSet<MirLocalId> {
    let mut addressed = HashSet::new();
    for stmt in func.blocks.iter().flat_map(|bb| &bb.stmts) {
        for place in addresses_kept(mir, stmt, summaries) {
            addressed.extend(root_local_of_place(place, loan_roots));
        }
    }
    addressed
}

fn addresses_kept<'a>(
    mir: &MirModule,
    stmt: &'a MirStmt,
    summaries: &[FnEscapeSummary],
) -> Vec<&'a Place> {
    match stmt {
        MirStmt::Assign { rvalue, .. } => match rvalue.as_ref() {
            Rvalue::ViewAddrOf { place, .. }
            | Rvalue::ArrayToView { place, .. }
            | Rvalue::ListToView { place, .. }
            | Rvalue::Slice { place, .. } => vec![place],
            Rvalue::MakeClosure { captures, .. } => {
                captures.iter().map(|c| &c.outer_place).collect()
            }
            Rvalue::PtrCast { operand, .. } => operand_place(operand).into_iter().collect(),
            _ => Vec::new(),
        },
        MirStmt::Call { callee, args, .. } => {
            let Some(summary) = summaries.get(callee.0) else {
                return Vec::new();
            };
            args.iter()
                .enumerate()
                .zip(&mir.functions[callee.0].param_modes)
                .filter(|&((k, _), &mode)| mode != ParamMode::Own && summary.keeps_address_of(k))
                .filter_map(|((_, a), _)| operand_place(a))
                .collect()
        }
        MirStmt::CallIndirect {
            args, arg_modes, ..
        }
        | MirStmt::ConceptCall {
            args, arg_modes, ..
        } => args
            .iter()
            .zip(arg_modes)
            .filter(|&(_, &mode)| mode != ParamMode::Own)
            .filter_map(|(a, _)| operand_place(a))
            .collect(),
        _ => Vec::new(),
    }
}

fn join_elsewhere_origin(
    mir: &MirModule,
    func: &MirFn,
    place: &Place,
    orig: &Origin,
    info: &mut FlowInfo,
) -> bool {
    let mut changed = false;
    for target in pointed_elsewhere(mir, func, place, info) {
        changed |= update_origin(func, target, orig, &mut info.origins);
    }
    changed
}

fn step_direct_call_origin(
    ctx: &OriginCtx<'_>,
    dest: Option<&Place>,
    callee: FnId,
    args: &[Operand],
    cur_arena: Option<MirLocalId>,
    span: Span,
    info: &mut FlowInfo,
) -> bool {
    let mut changed = false;
    let Some(cf) = ctx.mir.functions.get(callee.0) else {
        return false;
    };
    let Some(csum) = ctx.summaries.get(callee.0) else {
        return false;
    };
    let arg_origins = call_arg_origins(ctx.mir, ctx.func, args, info);
    let ctx_alloc = cur_alloc_origin(ctx.func, cur_arena, span);
    let subst = CallSubst::direct(
        &arg_origins.vals,
        &arg_origins.borrows,
        &arg_origins.slot_borrows,
        &cf.param_modes,
        &ctx_alloc,
    );

    if let Some(d) = dest {
        if d.projections.is_empty()
            && let PlaceBase::Local(dest_id) = d.base
            && is_fn_type(&d.ty)
        {
            changed |= info.opaque_stored_fns.insert(dest_id);
        }
        if !owns_nothing(ctx.mir, &d.ty) {
            let ret_orig = substitute_origin(&csum.ret_origin, &subst);
            changed |= join_place_write_origin(ctx.mir, ctx.func, d, &ret_orig, info);
        }
    }

    for (k, mo) in csum.mut_write_origins.iter().enumerate() {
        if *mo == Origin::empty() {
            continue;
        }
        let written = substitute_write_origin(mo, &subst, k);
        if let Some(Operand::AddrOf(ap) | Operand::Copy(ap) | Operand::Move(ap)) = args.get(k) {
            let through = csum.writes_through_params[k] || !type_contains_raw_ptr(ctx.mir, &ap.ty);
            changed |= join_arg_write_origin(ctx.mir, ctx.func, ap, &written, through, info);
            if csum.held_through[k]
                && let Some(held) = held_written_elsewhere(mo, &subst, k)
            {
                changed |= join_elsewhere_origin(ctx.mir, ctx.func, ap, &held, info);
            }
        }
    }

    let mut_places = arg_places(args);
    let call = CallbackCall {
        operands: Some(args),
        alloc: &ctx_alloc,
        args: &arg_origins.vals,
        borrows: &arg_origins.borrows,
        slot_borrows: &arg_origins.slot_borrows,
        mut_places: &mut_places,
    };
    let mut writes = Vec::new();
    collect_param_callback_writes(
        ctx.mir,
        ctx.summaries,
        info,
        callee,
        None,
        &subst,
        &call,
        &mut FlowEnv {
            mir: ctx.mir,
            func: ctx.func,
            info,
        },
        &mut HashSet::new(),
        &mut writes,
    );
    for (p, o) in writes {
        changed |= join_arg_write_origin(ctx.mir, ctx.func, &p, &o, true, info);
    }
    changed
}

pub(crate) fn arg_places(args: &[Operand]) -> Vec<Vec<Place>> {
    args.iter()
        .map(|arg| match arg {
            Operand::AddrOf(p) | Operand::Copy(p) | Operand::Move(p) => vec![p.clone()],
            _ => Vec::new(),
        })
        .collect()
}

pub(crate) fn mut_arg_places(
    mir: &MirModule,
    args: &[Operand],
    arg_modes: &[ParamMode],
) -> Vec<Vec<Place>> {
    let mut places = arg_places(args);
    for (k, slot) in places.iter_mut().enumerate() {
        slot.retain(|p| {
            arg_modes.get(k) == Some(&ParamMode::Mut) || mir.contains_mut_ptr(strip_ptr(&p.ty))
        });
    }
    places
}

fn step_indirect_call_origin(
    ctx: &OriginCtx<'_>,
    call: &IndirectCall<'_>,
    cur_arena: Option<MirLocalId>,
    span: Span,
    info: &mut FlowInfo,
) -> bool {
    let arg_origins = call_arg_origins(ctx.mir, ctx.func, call.args, info);
    let ctx_alloc = cur_alloc_origin(ctx.func, cur_arena, span);
    let mut changed = false;
    if let Some(d) = call.dest {
        if d.projections.is_empty()
            && let PlaceBase::Local(dest_id) = d.base
            && is_fn_type(&d.ty)
        {
            changed |= info.opaque_stored_fns.insert(dest_id);
        }
        if !owns_nothing(ctx.mir, &d.ty) {
            let result = indirect_result_origin(
                ctx.mir,
                ctx.func,
                ctx.summaries,
                call,
                &arg_origins,
                &ctx_alloc,
                info,
            );
            changed |= join_place_write_origin(ctx.mir, ctx.func, d, &result, info);
        }
    }

    let mut_places = mut_arg_places(ctx.mir, call.args, call.arg_modes);
    let callback = CallbackCall {
        operands: Some(call.args),
        alloc: &ctx_alloc,
        args: &arg_origins.vals,
        borrows: &arg_origins.borrows,
        slot_borrows: &arg_origins.slot_borrows,
        mut_places: &mut_places,
    };
    let mut writes = Vec::new();
    collect_callback_writes(
        ctx.mir,
        ctx.summaries,
        info,
        call.callee,
        &callback,
        &mut FlowEnv {
            mir: ctx.mir,
            func: ctx.func,
            info,
        },
        &mut HashSet::new(),
        &mut writes,
    );
    for (p, o) in writes {
        changed |= join_arg_write_origin(ctx.mir, ctx.func, &p, &o, true, info);
    }
    changed
}

pub(super) fn indirect_result_origin(
    mir: &MirModule,
    func: &MirFn,
    summaries: &[FnEscapeSummary],
    call: &IndirectCall<'_>,
    arg_origins: &CallArgOrigins,
    ctx_alloc: &Origin,
    info: &FlowInfo,
) -> Origin {
    let Some(d) = call.dest else {
        return Origin::empty();
    };
    let (targets, is_opaque_stored) = extract_fn_targets(call.callee, info);
    let callee_place = match call.callee {
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => Some(p),
        _ => None,
    };
    let mut result = Origin::empty();
    let mut needs_opaque_fallback = is_opaque_stored || targets.is_empty();

    for target in &targets {
        let (fn_id, closure) = match target {
            FnTarget::DirectFn(fn_id) => (*fn_id, None),
            FnTarget::Closure(cr) => (cr.fn_id, Some(cr)),
            FnTarget::Param(_) | FnTarget::ClosureParam(_) => {
                needs_opaque_fallback = true;
                continue;
            }
        };
        let (Some(cf), Some(csum)) = (mir.functions.get(fn_id.0), summaries.get(fn_id.0)) else {
            continue;
        };
        let (cap_vals, cap_borrows) = match closure {
            Some(cr) => closure_capture_origins(mir, func, cr, callee_place, info),
            None => (Vec::new(), Vec::new()),
        };
        let subst = CallSubst {
            arg_vals: &arg_origins.vals,
            arg_borrows: &arg_origins.borrows,
            arg_slot_borrows: &arg_origins.slot_borrows,
            param_modes: &cf.param_modes,
            cap_vals: &cap_vals,
            cap_borrows: &cap_borrows,
            ctx_alloc,
        };
        result = result.join(&substitute_origin(&csum.ret_origin, &subst));
    }

    if needs_opaque_fallback {
        result = result
            .join(&opaque_stored_worst_case(
                mir,
                &arg_origins.vals,
                &arg_origins.tys,
                ctx_alloc,
            ))
            .join(&operand_origin(mir, func, call.callee, info))
            .join(&closure_env_borrow(mir, func, call.callee, &d.ty, info));
        if owns_nothing(mir, &d.ty) {
            return result;
        }
        result.lent |= mir.holds_cap(&d.ty);
        if mir.holds_type_param_without_view(&d.ty) {
            result.is_view = false;
            return result;
        }
        for ((ab, (asb, aty)), &mode) in arg_origins
            .borrows
            .iter()
            .zip(arg_origins.slot_borrows.iter().zip(&arg_origins.tys))
            .zip(call.arg_modes)
        {
            if mode != ParamMode::Own {
                result = result.join(ab);
                if needs_slot_borrow(mir, &d.ty, aty) {
                    result = result.join(asb);
                }
            }
        }
        if mir.is_view_type(&d.ty) || matches!(d.ty, MirType::Cap(_)) {
            result.is_view = true;
        }
    }
    result
}

pub(crate) fn callee_env_place<'a>(
    mir: &MirModule,
    func: &MirFn,
    callee: &'a Operand,
    result_ty: &MirType,
    info: &FlowInfo,
) -> Option<&'a Place> {
    let (Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p)) = callee else {
        return None;
    };
    let holds_env = place_may_own(mir, func, p, info)
        || place_origin(mir, p, info).may_own
        || mir.holds_cap(result_ty);
    (holds_env && mir.ty_may_borrow(result_ty)).then_some(p)
}

pub(crate) fn result_may_point_into_callee(
    callee: &Operand,
    summaries: &[FnEscapeSummary],
    info: &FlowInfo,
) -> bool {
    let (targets, is_opaque_stored) = extract_fn_targets(callee, info);
    is_opaque_stored
        || targets.is_empty()
        || targets.iter().any(|target| match target {
            FnTarget::DirectFn(_) => false,
            FnTarget::Closure(cr) => summaries.get(cr.fn_id.0).is_none_or(|s| {
                s.ret_origin
                    .sources
                    .iter()
                    .any(|source| matches!(source, OriginSource::ClosureParam(_)))
            }),
            FnTarget::Param(_) | FnTarget::ClosureParam(_) => true,
        })
}

pub(super) fn closure_env_borrow(
    mir: &MirModule,
    func: &MirFn,
    callee: &Operand,
    result_ty: &MirType,
    info: &FlowInfo,
) -> Origin {
    let Some(p) = callee_env_place(mir, func, callee, result_ty, info) else {
        return Origin::empty();
    };
    let orig = place_borrow_origin(mir, func, p, info);
    let PlaceBase::Local(id) = p.base else {
        return orig;
    };
    let local = &func.locals[id.0];
    if !local.is_borrowed || local.is_param || local.decl_depth == 0 {
        return orig;
    }
    orig.join(&Origin {
        sources: BTreeSet::new(),
        max_scope: local.decl_depth,
        cause: Some(ScopeCause::Borrow {
            local: id,
            span: local.decl_span,
            is_closure: false,
            copy: BorrowCopy::None,
            read_string_span: None,
        }),
        is_view: true,
        may_own: false,
        min_sink: None,
        lent: false,
    })
}

pub(super) fn concept_result_origin(
    mir: &MirModule,
    result_ty: &MirType,
    arg_origins: &CallArgOrigins,
    arg_modes: &[ParamMode],
    worst: &Origin,
) -> Origin {
    let mut result = worst.clone();
    if matches!(result_ty, MirType::TypeParam { .. }) {
        result.is_view = false;
        return result;
    }
    result.lent |= mir.holds_cap(result_ty);
    for ((ab, (asb, aty)), &mode) in arg_origins
        .borrows
        .iter()
        .zip(arg_origins.slot_borrows.iter().zip(&arg_origins.tys))
        .zip(arg_modes)
    {
        if mode != ParamMode::Own {
            result = result.join(ab);
            if needs_slot_borrow(mir, result_ty, aty) {
                result = result.join(asb);
            }
        }
    }
    if mir.is_view_type(result_ty) || matches!(result_ty, MirType::Cap(_)) {
        result.is_view = true;
    }
    result
}

fn raw_param_behind(func: &MirFn, arg: &Operand) -> Option<MirLocalId> {
    let is_raw_ptr = |ty: &MirType| matches!(ty, MirType::RawPtr(_) | MirType::RawMutPtr(_));
    let mut arg = arg;
    let mut seen = HashSet::new();
    loop {
        let (Operand::Copy(place) | Operand::Move(place)) = arg else {
            return None;
        };
        let PlaceBase::Local(id) = place.base else {
            return None;
        };
        if !place.projections.is_empty()
            || !is_raw_ptr(&place.ty)
            || func.locals[id.0].is_mut
            || !seen.insert(id)
        {
            return None;
        }
        let mut assigned = None;
        for stmt in func.blocks.iter().flat_map(|bb| &bb.stmts) {
            let (written, rvalue) = match stmt {
                MirStmt::Assign { place, rvalue, .. } => (Some(place), Some(rvalue.as_ref())),
                MirStmt::Call { dest, .. }
                | MirStmt::CallIndirect { dest, .. }
                | MirStmt::ConceptCall { dest, .. } => (dest.as_ref(), None),
                _ => (None, None),
            };
            if written.is_some_and(|w| w.base == PlaceBase::Local(id)) {
                if assigned.is_some() {
                    return None;
                }
                assigned = Some(rvalue?);
            }
        }
        let is_param = func.params.contains(&id);
        arg = match assigned {
            None if is_param => return Some(id),
            Some(Rvalue::Use(from)) if !is_param => from,
            Some(Rvalue::Binary { lhs, .. }) if !is_param => lhs,
            Some(Rvalue::PtrCast { operand, from, to })
                if !is_param && is_raw_ptr(from) && is_raw_ptr(to) =>
            {
                operand
            }
            _ => return None,
        };
    }
}

pub(super) fn concept_raw_write_origin(
    mir: &MirModule,
    func: &MirFn,
    info: &FlowInfo,
    (args, written_idx): (&[Operand], usize),
    arg_origins: &CallArgOrigins,
    arg_modes: &[ParamMode],
    ctx_alloc: &Origin,
) -> Option<Origin> {
    let written = operand_place(&args[written_idx])?;
    if !type_contains_raw_mut_ptr(mir, &written.ty) {
        return None;
    }
    let written_param = raw_param_behind(func, &args[written_idx]);
    let same_memory: Vec<bool> = args
        .iter()
        .map(|arg| written_param.is_some() && raw_param_behind(func, arg) == written_param)
        .collect();
    let (targets, _) = info.raw_written(mir, func, written, true)?;
    let pointee = match strip_ptr(&written.ty) {
        MirType::RawMutPtr(inner) => Some(inner.as_ref()),
        _ => None,
    };
    let is_local = |id: &MirLocalId| {
        !func.params.contains(id) && !func.closure_captures.iter().any(|c| c.local == *id)
    };
    let memory_may = |holds: &dyn Fn(&MirType) -> bool| {
        pointee.is_none_or(holds)
            || targets.iter().filter(|&id| is_local(id)).any(|id| {
                match strip_ptr(&func.locals[id.0].ty) {
                    MirType::List { elem } | MirType::Array { elem, .. } => holds(elem),
                    ty => holds(ty),
                }
            })
    };
    let mut stored = Origin::empty();
    if memory_may(&|ty| !owns_nothing(mir, ty)) {
        let vals: Vec<Origin> = arg_origins
            .vals
            .iter()
            .zip(&same_memory)
            .map(|(val, &same)| if same { Origin::empty() } else { val.clone() })
            .collect();
        stored = opaque_stored_worst_case(mir, &vals, &arg_origins.tys, ctx_alloc);
    }
    if memory_may(&|ty| mir.ty_may_borrow(ty) || type_contains_raw_ptr(mir, ty)) {
        for (k, ty) in arg_origins.tys.iter().enumerate() {
            if same_memory[k] || (k == written_idx && pointee.is_some()) {
                continue;
            }
            stored = stored.join(&arg_origins.vals[k]);
            if arg_modes[k] != ParamMode::Own && !mir.is_copy_type(strip_ptr(ty)) {
                stored = stored.join(&arg_origins.borrows[k]);
            }
        }
    }
    Some(stored)
}

fn step_concept_call_origin(
    ctx: &OriginCtx<'_>,
    dest: Option<&Place>,
    args: &[Operand],
    arg_modes: &[ParamMode],
    cur_arena: Option<MirLocalId>,
    span: Span,
    info: &mut FlowInfo,
) -> bool {
    let mut changed = false;
    let arg_origins = call_arg_origins(ctx.mir, ctx.func, args, info);
    let ctx_alloc = cur_alloc_origin(ctx.func, cur_arena, span);
    let worst = opaque_stored_worst_case(ctx.mir, &arg_origins.vals, &arg_origins.tys, &ctx_alloc);
    if let Some(d) = dest
        && !owns_nothing(ctx.mir, &d.ty)
    {
        let ret_orig = concept_result_origin(ctx.mir, &d.ty, &arg_origins, arg_modes, &worst);
        changed |= join_place_write_origin(ctx.mir, ctx.func, d, &ret_orig, info);
    }
    for (i, (arg, &mode)) in args.iter().zip(arg_modes).enumerate() {
        if mode == ParamMode::Mut
            && let Operand::AddrOf(ap) = arg
            && !owns_nothing(ctx.mir, &ap.ty)
        {
            let mut mw = worst.clone();
            for (j, ((ab, (asb, aty)), &amode)) in arg_origins
                .borrows
                .iter()
                .zip(arg_origins.slot_borrows.iter().zip(&arg_origins.tys))
                .zip(arg_modes)
                .enumerate()
            {
                if j != i && amode != ParamMode::Own {
                    mw = mw.join(ab);
                    if needs_slot_borrow(ctx.mir, &ap.ty, aty) {
                        mw = mw.join(asb);
                    }
                }
            }
            changed |= join_arg_write_origin(ctx.mir, ctx.func, ap, &mw, true, info);
        } else if let Some(ap) = operand_place(arg)
            && let Some(stored) = concept_raw_write_origin(
                ctx.mir,
                ctx.func,
                info,
                (args, i),
                &arg_origins,
                arg_modes,
                &ctx_alloc,
            )
        {
            changed |= join_arg_write_origin(ctx.mir, ctx.func, ap, &stored, true, info);
        }
    }
    changed
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn collect_callback_writes(
    mir: &MirModule,
    summaries: &[FnEscapeSummary],
    info: &FlowInfo,
    callback: &Operand,
    call: &CallbackCall<'_>,
    env: &mut dyn ClosureEnv,
    visited: &mut HashSet<FnId>,
    writes: &mut Vec<(Place, Origin)>,
) {
    let (targets, is_opaque_stored) = extract_fn_targets(callback, info);
    let callee_place = match callback {
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => Some(p),
        _ => None,
    };
    let mut is_unknown = is_opaque_stored || targets.is_empty();
    for target in &targets {
        let (fn_id, closure) = match target {
            FnTarget::DirectFn(fn_id) => (*fn_id, None),
            FnTarget::Closure(cr) => (cr.fn_id, Some(cr)),
            FnTarget::Param(_) | FnTarget::ClosureParam(_) => {
                is_unknown = true;
                continue;
            }
        };
        if visited.insert(fn_id) {
            collect_known_callback_writes(
                mir,
                summaries,
                info,
                fn_id,
                closure.map(|cr| (cr, callee_place)),
                call,
                env,
                visited,
                writes,
            );
            visited.remove(&fn_id);
        }
    }
    if is_unknown && let Some(p) = callee_place {
        collect_unknown_callback_writes(mir, &p.ty, call, writes, |ty| env.callee(callback, ty));
        if env.tracks_kept_args()
            && let Some(kept) = args_a_mut_fn_may_keep(mir, &p.ty, call)
        {
            writes.push((p.clone(), kept));
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_known_callback_writes(
    mir: &MirModule,
    summaries: &[FnEscapeSummary],
    info: &FlowInfo,
    fn_id: FnId,
    closure: Option<(&ClosureRefInfo, Option<&Place>)>,
    call: &CallbackCall<'_>,
    env: &mut dyn ClosureEnv,
    visited: &mut HashSet<FnId>,
    writes: &mut Vec<(Place, Origin)>,
) {
    let (Some(cf), Some(csum)) = (mir.functions.get(fn_id.0), summaries.get(fn_id.0)) else {
        return;
    };
    let (cap_vals, cap_borrows) = match closure {
        Some((cr, callee_place)) => env.captures(cr, callee_place),
        None => (Vec::new(), Vec::new()),
    };
    let subst = CallSubst {
        arg_vals: call.args,
        arg_borrows: call.borrows,
        arg_slot_borrows: call.slot_borrows,
        param_modes: &cf.param_modes,
        cap_vals: &cap_vals,
        cap_borrows: &cap_borrows,
        ctx_alloc: call.alloc,
    };
    for (written, places) in csum.mut_write_origins.iter().zip(call.mut_places) {
        if *written != Origin::empty() {
            let written = substitute_origin(written, &subst);
            writes.extend(places.iter().map(|p| (p.clone(), written.clone())));
        }
    }
    if let Some((cr, callee_place)) = closure {
        for (a, written) in csum.capture_write_origins.iter().enumerate() {
            if *written != Origin::empty()
                && let Some(p) = capture_write_place(cr, callee_place, a)
            {
                writes.push((p.clone(), substitute_origin(written, &subst)));
            }
        }
        for (invoke, captured) in csum
            .capture_fn_invoke_origins
            .iter()
            .zip(&cr.capture_places)
        {
            let Some(invoke) = invoke else { continue };
            let inner = substitute_invoke(invoke, &subst, |_, _, _| {});
            let mut_places = invoke_mut_places(invoke, closure, call.mut_places);
            let inner_call = CallbackCall {
                operands: None,
                alloc: &inner.alloc_origin,
                args: &inner.arg_origins,
                borrows: &inner.arg_borrow_origins,
                slot_borrows: &inner.arg_slot_borrow_origins,
                mut_places: &mut_places,
            };
            collect_callback_writes(
                mir,
                summaries,
                info,
                &Operand::Copy(captured.clone()),
                &inner_call,
                env,
                visited,
                writes,
            );
        }
    }
    collect_param_callback_writes(
        mir, summaries, info, fn_id, closure, &subst, call, env, visited, writes,
    );
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn collect_param_callback_writes(
    mir: &MirModule,
    summaries: &[FnEscapeSummary],
    info: &FlowInfo,
    fn_id: FnId,
    closure: Option<(&ClosureRefInfo, Option<&Place>)>,
    subst: &CallSubst<'_>,
    call: &CallbackCall<'_>,
    env: &mut dyn ClosureEnv,
    visited: &mut HashSet<FnId>,
    writes: &mut Vec<(Place, Origin)>,
) {
    let (Some(cf), Some(csum)) = (mir.functions.get(fn_id.0), summaries.get(fn_id.0)) else {
        return;
    };
    for (k, invoke) in csum.fn_invoke_origins.iter().enumerate() {
        let Some(invoke) = invoke else { continue };
        let inner = substitute_invoke(invoke, subst, |_, _, _| {});
        let mut_places = invoke_mut_places(invoke, closure, call.mut_places);
        let inner_call = CallbackCall {
            operands: None,
            alloc: &inner.alloc_origin,
            args: &inner.arg_origins,
            borrows: &inner.arg_borrow_origins,
            slot_borrows: &inner.arg_slot_borrow_origins,
            mut_places: &mut_places,
        };
        if let Some(operands) = call.operands {
            if let Some(callback) = operands.get(k) {
                collect_callback_writes(
                    mir,
                    summaries,
                    info,
                    callback,
                    &inner_call,
                    env,
                    visited,
                    writes,
                );
            }
        } else if let Some(param) = cf.params.get(k) {
            let callback_origin = passed_callback_origin(call.args, call.borrows, k);
            collect_unknown_callback_writes(
                mir,
                &cf.locals[param.0].ty,
                &inner_call,
                writes,
                |_| callback_origin.clone(),
            );
        }
    }
}

pub(super) fn passed_callback_origin(args: &[Origin], borrows: &[Origin], k: usize) -> Origin {
    let value = args.get(k).cloned().unwrap_or_else(Origin::empty);
    borrows.get(k).map_or(value.clone(), |b| value.join(b))
}

fn collect_unknown_callback_writes(
    mir: &MirModule,
    fn_ty: &MirType,
    call: &CallbackCall<'_>,
    writes: &mut Vec<(Place, Origin)>,
    mut callee: impl FnMut(&MirType) -> Origin,
) {
    let MirType::Fn { params, .. } = strip_ptr(fn_ty) else {
        return;
    };
    let arg_tys: Vec<MirType> = params.iter().map(|p| p.ty.clone()).collect();
    let owned = opaque_stored_worst_case(mir, call.args, &arg_tys, call.alloc);
    for (i, places) in call.mut_places.iter().enumerate() {
        for place in places {
            if owns_nothing(mir, &place.ty) {
                continue;
            }
            let mut written = owned.join(&callee(&place.ty));
            for (j, param) in params.iter().enumerate() {
                if j == i || param.mode == ParamMode::Own {
                    continue;
                }
                if (!owns_nothing(mir, &param.ty) || type_always_owns_storage(mir, &param.ty))
                    && let Some(borrow) = call.borrows.get(j)
                {
                    written = written.join(borrow);
                }
                if needs_slot_borrow(mir, &place.ty, &param.ty)
                    && let Some(borrow) = call.slot_borrows.get(j)
                {
                    written = written.join(borrow);
                }
            }
            writes.push((place.clone(), written));
        }
    }
}

fn args_a_mut_fn_may_keep(
    mir: &MirModule,
    fn_ty: &MirType,
    call: &CallbackCall<'_>,
) -> Option<Origin> {
    let MirType::Fn {
        is_mut: true,
        params,
        ..
    } = strip_ptr(fn_ty)
    else {
        return None;
    };
    let mut kept = Origin::empty();
    for (j, param) in params.iter().enumerate() {
        if owns_nothing(mir, &param.ty) && !type_always_owns_storage(mir, &param.ty) {
            continue;
        }
        let borrows = if param.mode == ParamMode::Own {
            call.args.get(j)
        } else {
            call.borrows.get(j)
        };
        if let Some(borrow) = borrows {
            kept = kept.join(borrow);
        }
    }
    Some(kept)
}

fn capture_write_place<'a>(
    closure: &'a ClosureRefInfo,
    callee_place: Option<&'a Place>,
    capture: usize,
) -> Option<&'a Place> {
    if closure.is_own {
        callee_place
    } else {
        closure.capture_places.get(capture)
    }
}

fn invoke_mut_places(
    invoke: &super::summary::FnInvokeSummary,
    closure: Option<(&ClosureRefInfo, Option<&Place>)>,
    mut_places: &[Vec<Place>],
) -> Vec<Vec<Place>> {
    invoke
        .mut_arg_targets
        .iter()
        .map(|targets| {
            let mut places = Vec::new();
            for target in targets {
                match *target {
                    WriteTarget::MutParam(j) => {
                        places.extend(mut_places.get(j).into_iter().flatten().cloned());
                    }
                    WriteTarget::Capture(a) => {
                        places.extend(
                            closure
                                .and_then(|(cr, callee)| capture_write_place(cr, callee, a))
                                .cloned(),
                        );
                    }
                    WriteTarget::ThroughParam(_)
                    | WriteTarget::ThroughCapture(_)
                    | WriteTarget::Shared
                    | WriteTarget::OwnedSlot
                    | WriteTarget::CalleeOuter => {}
                }
            }
            places
        })
        .collect()
}

fn push_unique_target(list: &mut Vec<FnTarget>, target: FnTarget) -> bool {
    if list.iter().any(|existing| existing == &target) {
        return false;
    }
    list.push(target);
    true
}

fn track_fn_targets(func: &MirFn, dest_id: MirLocalId, rv: &Rvalue, info: &mut FlowInfo) -> bool {
    match rv {
        Rvalue::MakeClosure {
            fn_id,
            is_own,
            captures,
            ..
        } => {
            let cap_depths: Vec<u32> = captures
                .iter()
                .map(|c| write_dest_depth(func, &c.outer_place, &info.loan_roots))
                .collect();
            let cap_places: Vec<Place> = captures.iter().map(|c| c.outer_place.clone()).collect();
            let entry = info.fn_targets.entry(dest_id).or_default();
            push_unique_target(
                entry,
                FnTarget::Closure(ClosureRefInfo {
                    fn_id: *fn_id,
                    is_own: *is_own,
                    owner_depth: func.locals[dest_id.0].decl_depth,
                    capture_depths: cap_depths,
                    capture_places: cap_places,
                }),
            )
        }
        Rvalue::Use(Operand::FnRef(fid)) => {
            let entry = info.fn_targets.entry(dest_id).or_default();
            push_unique_target(entry, FnTarget::DirectFn(*fid))
        }
        Rvalue::Use(Operand::Copy(p) | Operand::Move(p)) => {
            if p.projections.is_empty()
                && let PlaceBase::Local(src_id) | PlaceBase::Deref(src_id) = p.base
            {
                let mut changed = false;
                if info.opaque_stored_fns.contains(&src_id) {
                    changed |= info.opaque_stored_fns.insert(dest_id);
                }
                if let Some(src_targets) = info.fn_targets.get(&src_id).cloned() {
                    let entry = info.fn_targets.entry(dest_id).or_default();
                    let dest_depth = func.locals[dest_id.0].decl_depth;
                    for t in src_targets {
                        let mapped = match t {
                            FnTarget::Closure(cr) => FnTarget::Closure(ClosureRefInfo {
                                owner_depth: dest_depth,
                                ..cr
                            }),
                            other => other,
                        };
                        changed |= push_unique_target(entry, mapped);
                    }
                }
                changed
            } else if is_fn_type(&func.locals[dest_id.0].ty) {
                info.opaque_stored_fns.insert(dest_id)
            } else {
                false
            }
        }
        _ => {
            if is_fn_type(&func.locals[dest_id.0].ty) {
                info.opaque_stored_fns.insert(dest_id)
            } else {
                false
            }
        }
    }
}

pub(super) fn extract_fn_targets(op: &Operand, info: &FlowInfo) -> (Vec<FnTarget>, bool) {
    match op {
        Operand::FnRef(fid) => (vec![FnTarget::DirectFn(*fid)], false),
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => {
            if p.projections.is_empty()
                && let PlaceBase::Local(id) | PlaceBase::Deref(id) = p.base
            {
                let targets = info.fn_targets.get(&id).cloned().unwrap_or_default();
                let is_opaque = info.opaque_stored_fns.contains(&id);
                (targets, is_opaque)
            } else {
                (Vec::new(), true)
            }
        }
        _ => (Vec::new(), true),
    }
}

pub(super) fn write_dest_depth(
    func: &MirFn,
    place: &Place,
    loan_roots: &HashMap<MirLocalId, MirLocalId>,
) -> u32 {
    match root_local_of_place(place, loan_roots) {
        Some(id) => func.locals[id.0].decl_depth,
        None => 0,
    }
}

pub(super) fn write_dest_depth_with_origins(
    func: &MirFn,
    place: &Place,
    loan_roots: &HashMap<MirLocalId, MirLocalId>,
    origins: &HashMap<MirLocalId, Origin>,
) -> u32 {
    if place
        .projections
        .iter()
        .any(|p| matches!(p, Projection::PtrDeref { .. }))
    {
        return match place.base {
            PlaceBase::Local(id) | PlaceBase::Deref(id) => {
                origins.get(&id).and_then(|o| o.min_sink).unwrap_or(0)
            }
            PlaceBase::Global(_) => 0,
        };
    }
    write_dest_depth(func, place, loan_roots)
}

fn update_origin(
    func: &MirFn,
    dst: MirLocalId,
    orig: &Origin,
    origins: &mut HashMap<MirLocalId, Origin>,
) -> bool {
    if !func.locals[dst.0].is_temp && func.locals[dst.0].decl_depth < orig.max_scope {
        return false;
    }
    let next = match origins.get(&dst) {
        Some(prev) => prev.join(orig),
        None => orig.clone(),
    };
    if origins.get(&dst) != Some(&next) {
        origins.insert(dst, next);
        true
    } else {
        false
    }
}

pub(crate) fn strip_ptr(ty: &MirType) -> &MirType {
    match ty {
        MirType::Ptr(inner) => inner,
        other => other,
    }
}

pub(super) fn is_fn_type(ty: &MirType) -> bool {
    matches!(strip_ptr(ty), MirType::Fn { .. })
}

#[derive(Clone, Copy, Default)]
struct RawPtrQuery {
    mut_only: bool,
    skip_custom_clone: bool,
}

pub(crate) fn type_contains_raw_ptr(mir: &MirModule, ty: &MirType) -> bool {
    let wanted = RawPtrQuery::default();
    type_contains_raw_ptr_inner(mir, ty, wanted, &mut HashSet::new(), &mut HashSet::new())
}

pub(crate) fn type_contains_raw_mut_ptr(mir: &MirModule, ty: &MirType) -> bool {
    let wanted = RawPtrQuery {
        mut_only: true,
        ..RawPtrQuery::default()
    };
    type_contains_raw_ptr_inner(mir, ty, wanted, &mut HashSet::new(), &mut HashSet::new())
}

fn holds_raw_ptr_outside_custom_clone(mir: &MirModule, ty: &MirType) -> bool {
    let wanted = RawPtrQuery {
        skip_custom_clone: true,
        ..RawPtrQuery::default()
    };
    type_contains_raw_ptr_inner(mir, ty, wanted, &mut HashSet::new(), &mut HashSet::new())
}

fn type_contains_raw_ptr_inner(
    mir: &MirModule,
    ty: &MirType,
    wanted: RawPtrQuery,
    visited_s: &mut HashSet<usize>,
    visited_e: &mut HashSet<usize>,
) -> bool {
    match ty {
        MirType::RawMutPtr(_) => true,
        MirType::RawPtr(_) => !wanted.mut_only,
        MirType::Ptr(inner)
        | MirType::Array { elem: inner, .. }
        | MirType::View { elem: inner }
        | MirType::ViewPtr { inner, .. }
        | MirType::Option(inner)
        | MirType::List { elem: inner }
        | MirType::Ref { inner }
        | MirType::Weak { inner }
        | MirType::Lock { inner }
        | MirType::Atomic { inner } => {
            type_contains_raw_ptr_inner(mir, inner, wanted, visited_s, visited_e)
        }
        MirType::Result { ok, err } => {
            type_contains_raw_ptr_inner(mir, ok, wanted, visited_s, visited_e)
                || type_contains_raw_ptr_inner(mir, err, wanted, visited_s, visited_e)
        }
        MirType::Struct(sid) => {
            visited_s.insert(sid.0)
                && mir.structs.get(sid.0).is_some_and(|s| {
                    !(wanted.skip_custom_clone
                        && (s.clone_fn.is_some() || s.try_clone_fn.is_some()))
                        && s.fields.iter().any(|f| {
                            type_contains_raw_ptr_inner(mir, &f.ty, wanted, visited_s, visited_e)
                        })
                })
        }
        MirType::Enum(eid) => {
            visited_e.insert(eid.0)
                && mir.enums.get(eid.0).is_some_and(|e| {
                    !(wanted.skip_custom_clone
                        && (e.clone_fn.is_some() || e.try_clone_fn.is_some()))
                        && e.variants.iter().flat_map(|v| &v.fields).any(|f| {
                            type_contains_raw_ptr_inner(mir, &f.ty, wanted, visited_s, visited_e)
                        })
                })
        }
        _ => false,
    }
}

pub(crate) fn is_number_cast(from: &MirType, to: &MirType) -> bool {
    matches!(from, MirType::Int(_)) || matches!(to, MirType::Int(_))
}

pub(crate) fn owns_nothing(mir: &MirModule, ty: &MirType) -> bool {
    let inner = strip_ptr(ty);
    mir.is_copy_type(inner) && !mir.is_view_type(inner) && !type_contains_raw_ptr(mir, inner)
}

pub(crate) fn holds_text(mir: &MirModule, ty: &MirType) -> bool {
    holds_text_inner(mir, ty, &mut HashSet::new())
}

fn holds_text_inner(mir: &MirModule, ty: &MirType, seen: &mut HashSet<MirType>) -> bool {
    match ty {
        MirType::String => true,
        MirType::Ptr(inner)
        | MirType::Array { elem: inner, .. }
        | MirType::List { elem: inner }
        | MirType::Option(inner)
        | MirType::Ref { inner }
        | MirType::Weak { inner }
        | MirType::Lock { inner } => holds_text_inner(mir, inner, seen),
        MirType::Result { ok, err } => {
            holds_text_inner(mir, ok, seen) || holds_text_inner(mir, err, seen)
        }
        MirType::Struct(id) => {
            seen.insert(ty.clone())
                && mir
                    .structs
                    .get(id.0)
                    .is_some_and(|s| s.fields.iter().any(|f| holds_text_inner(mir, &f.ty, seen)))
        }
        MirType::Enum(id) => {
            seen.insert(ty.clone())
                && mir.enums.get(id.0).is_some_and(|e| {
                    e.variants
                        .iter()
                        .flat_map(|v| &v.fields)
                        .any(|f| holds_text_inner(mir, &f.ty, seen))
                })
        }
        _ => false,
    }
}

pub(crate) fn type_holds_view_below_top(mir: &MirModule, ty: &MirType) -> bool {
    match strip_ptr(ty) {
        MirType::View { elem } => mir.is_view_type(elem),
        other => mir.is_view_type(other),
    }
}

fn mark_borrow_copy(mut orig: Origin, copy: BorrowCopy) -> Origin {
    if let Some(ScopeCause::Borrow {
        local,
        span,
        is_closure,
        ..
    }) = orig.cause
    {
        orig.cause = Some(ScopeCause::Borrow {
            local,
            span,
            is_closure,
            copy,
            read_string_span: None,
        });
    }
    orig
}

fn type_has_ref_or_weak(mir: &MirModule, ty: &MirType) -> bool {
    type_contains_rc(mir, ty, true, true)
}

pub(super) fn type_has_weak(mir: &MirModule, ty: &MirType) -> bool {
    type_contains_rc(mir, ty, false, some_closure_holds_weak(mir))
}

fn some_closure_holds_weak(mir: &MirModule) -> bool {
    mir.functions
        .iter()
        .filter(|f| f.is_own_closure)
        .flat_map(|f| &f.closure_captures)
        .any(|c| type_contains_rc(mir, &c.ty, false, false))
}

pub(super) fn type_has_fn_with_resource(mir: &MirModule, ty: &MirType) -> bool {
    some_closure_holds_ref_resource(mir) && type_contains_fn(mir, ty)
}

fn some_closure_holds_ref_resource(mir: &MirModule) -> bool {
    mir.functions
        .iter()
        .filter(|f| f.is_own_closure)
        .flat_map(|f| &f.closure_captures)
        .any(|c| type_holds_resource(mir, &c.ty))
}

pub(super) fn type_holds_resource(mir: &MirModule, ty: &MirType) -> bool {
    let mut visited_s = HashSet::new();
    let mut visited_e = HashSet::new();
    type_holds_resource_inner(mir, ty, &mut visited_s, &mut visited_e)
}

fn type_holds_resource_inner(
    mir: &MirModule,
    ty: &MirType,
    visited_s: &mut HashSet<usize>,
    visited_e: &mut HashSet<usize>,
) -> bool {
    match ty {
        MirType::Struct(sid) => {
            visited_s.insert(sid.0)
                && mir.structs.get(sid.0).is_some_and(|s| {
                    let has_clone = s.clone_fn.is_some() || s.try_clone_fn.is_some();
                    !has_clone
                        && (s.is_resource
                            || s.drop_fn.is_some()
                            || s.fields.iter().any(|f| {
                                type_holds_resource_inner(mir, &f.ty, visited_s, visited_e)
                            }))
                })
        }
        MirType::Enum(eid) => {
            visited_e.insert(eid.0)
                && mir.enums.get(eid.0).is_some_and(|e| {
                    let has_clone = e.clone_fn.is_some() || e.try_clone_fn.is_some();
                    !has_clone
                        && (e.drop_fn.is_some()
                            || e.variants.iter().any(|v| {
                                v.fields.iter().any(|f| {
                                    type_holds_resource_inner(mir, &f.ty, visited_s, visited_e)
                                })
                            }))
                })
        }
        MirType::List { elem }
        | MirType::View { elem }
        | MirType::ViewPtr { inner: elem, .. }
        | MirType::Array { elem, .. }
        | MirType::Option(elem)
        | MirType::Ref { inner: elem }
        | MirType::Lock { inner: elem }
        | MirType::Ptr(elem) => type_holds_resource_inner(mir, elem, visited_s, visited_e),
        MirType::Result { ok, err } => {
            type_holds_resource_inner(mir, ok, visited_s, visited_e)
                || type_holds_resource_inner(mir, err, visited_s, visited_e)
        }
        _ => false,
    }
}

fn type_contains_fn(mir: &MirModule, ty: &MirType) -> bool {
    let mut visited_s = HashSet::new();
    let mut visited_e = HashSet::new();
    type_contains_fn_inner(mir, ty, &mut visited_s, &mut visited_e)
}

fn type_contains_fn_inner(
    mir: &MirModule,
    ty: &MirType,
    visited_s: &mut HashSet<usize>,
    visited_e: &mut HashSet<usize>,
) -> bool {
    match ty {
        MirType::Fn { .. } => true,
        MirType::Struct(sid) => {
            visited_s.insert(sid.0)
                && mir.structs.get(sid.0).is_some_and(|s| {
                    s.fields
                        .iter()
                        .any(|f| type_contains_fn_inner(mir, &f.ty, visited_s, visited_e))
                })
        }
        MirType::Enum(eid) => {
            visited_e.insert(eid.0)
                && mir.enums.get(eid.0).is_some_and(|e| {
                    e.variants.iter().any(|v| {
                        v.fields
                            .iter()
                            .any(|f| type_contains_fn_inner(mir, &f.ty, visited_s, visited_e))
                    })
                })
        }
        MirType::List { elem }
        | MirType::View { elem }
        | MirType::ViewPtr { inner: elem, .. }
        | MirType::Array { elem, .. }
        | MirType::Option(elem)
        | MirType::Ref { inner: elem }
        | MirType::Lock { inner: elem }
        | MirType::Ptr(elem) => type_contains_fn_inner(mir, elem, visited_s, visited_e),
        MirType::Result { ok, err } => {
            type_contains_fn_inner(mir, ok, visited_s, visited_e)
                || type_contains_fn_inner(mir, err, visited_s, visited_e)
        }
        _ => false,
    }
}

fn type_contains_rc(mir: &MirModule, ty: &MirType, include_ref: bool, fn_counts: bool) -> bool {
    let mut visited_s = HashSet::new();
    let mut visited_e = HashSet::new();
    type_contains_rc_inner(
        mir,
        ty,
        include_ref,
        fn_counts,
        &mut visited_s,
        &mut visited_e,
    )
}

fn type_contains_rc_inner(
    mir: &MirModule,
    ty: &MirType,
    include_ref: bool,
    fn_counts: bool,
    visited_s: &mut HashSet<usize>,
    visited_e: &mut HashSet<usize>,
) -> bool {
    match ty {
        MirType::Weak { .. } => true,
        MirType::Ref { inner } => {
            include_ref
                || type_contains_rc_inner(mir, inner, false, fn_counts, visited_s, visited_e)
        }
        MirType::List { elem }
        | MirType::View { elem }
        | MirType::ViewPtr { inner: elem, .. }
        | MirType::Array { elem, .. }
        | MirType::Option(elem)
        | MirType::Lock { inner: elem }
        | MirType::Atomic { inner: elem }
        | MirType::Ptr(elem) => {
            type_contains_rc_inner(mir, elem, include_ref, fn_counts, visited_s, visited_e)
        }
        MirType::Result { ok, err } => {
            type_contains_rc_inner(mir, ok, include_ref, fn_counts, visited_s, visited_e)
                || type_contains_rc_inner(mir, err, include_ref, fn_counts, visited_s, visited_e)
        }
        MirType::Struct(sid) => {
            visited_s.insert(sid.0)
                && mir.structs.get(sid.0).is_some_and(|s| {
                    s.fields.iter().any(|f| {
                        type_contains_rc_inner(
                            mir,
                            &f.ty,
                            include_ref,
                            fn_counts,
                            visited_s,
                            visited_e,
                        )
                    })
                })
        }
        MirType::Enum(eid) => {
            visited_e.insert(eid.0)
                && mir.enums.get(eid.0).is_some_and(|e| {
                    e.variants.iter().any(|v| {
                        v.fields.iter().any(|f| {
                            type_contains_rc_inner(
                                mir,
                                &f.ty,
                                include_ref,
                                fn_counts,
                                visited_s,
                                visited_e,
                            )
                        })
                    })
                })
        }
        MirType::Int(_)
        | MirType::Float(_)
        | MirType::Bool
        | MirType::String
        | MirType::Void
        | MirType::Cap(_)
        | MirType::RawPtr(_)
        | MirType::RawMutPtr(_)
        | MirType::TypeParam { .. } => false,
        MirType::Fn { .. } => fn_counts,
    }
}

pub(super) fn arena_alloc_origin(func: &MirFn, holder: MirLocalId, alloc_span: Span) -> Origin {
    Origin {
        sources: BTreeSet::new(),
        max_scope: func.locals[holder.0].decl_depth,
        cause: Some(ScopeCause::Arena { holder, alloc_span }),
        is_view: false,
        may_own: true,
        min_sink: None,
        lent: false,
    }
}

pub(super) fn cur_alloc_origin(
    func: &MirFn,
    cur_arena: Option<MirLocalId>,
    stmt_span: Span,
) -> Origin {
    if let Some(holder) = cur_arena {
        arena_alloc_origin(func, holder, stmt_span)
    } else {
        Origin {
            sources: BTreeSet::from([OriginSource::CtxAlloc]),
            max_scope: 0,
            cause: None,
            is_view: false,
            may_own: true,
            min_sink: None,
            lent: false,
        }
    }
}

pub(super) struct RvalueSite<'a> {
    pub mir: &'a MirModule,
    pub summaries: &'a [FnEscapeSummary],
    pub func: &'a MirFn,
    pub info: &'a FlowInfo,
    pub cur_arena: Option<MirLocalId>,
    pub stmt_span: Span,
}

pub(super) fn rvalue_origin(site: &RvalueSite<'_>, rv: &Rvalue, dest_ty: &MirType) -> Origin {
    let &RvalueSite {
        mir,
        summaries,
        func,
        info,
        cur_arena,
        stmt_span,
    } = site;
    if owns_nothing(mir, dest_ty) {
        return Origin::empty();
    }
    let alloc = || cur_alloc_origin(func, cur_arena, stmt_span);
    match rv {
        Rvalue::Use(op) | Rvalue::OptionSome(op) | Rvalue::ResultErr(op) => {
            operand_origin(mir, func, op, info)
        }
        Rvalue::ResultOk(Some(op)) => operand_origin(mir, func, op, info),
        Rvalue::OptionNone | Rvalue::ResultOk(None) | Rvalue::PtrSame { .. } => Origin::empty(),
        Rvalue::ArrayToView { place, .. } => fixed_array_borrow_origin(mir, func, place, info),
        Rvalue::ListToView { place, .. } => place_borrow_origin(mir, func, place, info),
        Rvalue::ViewAddrOf { place, mutable } => {
            view_addr_of_origin(mir, func, place, *mutable, info)
        }
        Rvalue::ReadString(place) => read_string_origin(mir, func, place, stmt_span, info),
        Rvalue::Slice {
            place,
            container: IndexContainer::View,
            ..
        } => {
            let mut orig = place_origin(mir, place, info);
            orig.is_view = true;
            orig.may_own = false;
            orig
        }
        Rvalue::Slice {
            place,
            container: IndexContainer::FixedArray(_),
            ..
        } => fixed_array_borrow_origin(mir, func, place, info),
        Rvalue::Slice { place, .. } => place_borrow_origin(mir, func, place, info),
        Rvalue::ReadPayload { place, .. } | Rvalue::AddrOfPayload { place, .. } => {
            if let Some(orig) = field_raw_ptr_borrow_origin(mir, func, place, info) {
                orig
            } else {
                place_origin(mir, place, info)
            }
        }
        Rvalue::StructLit { struct_id, fields } => {
            struct_lit_origin(mir, func, struct_id.0, fields, info)
        }
        Rvalue::EnumLit { args, .. } | Rvalue::ArrayLit { elems: args, .. } => {
            join_operand_origins(mir, func, args.iter(), info)
        }
        Rvalue::ListZero { .. } => cur_alloc_origin(func, cur_arena, stmt_span),
        Rvalue::Format { kind, .. } => match kind {
            FormatKind::String => cur_alloc_origin(func, cur_arena, stmt_span),
            FormatKind::Writer { .. } => Origin::empty(),
        },
        Rvalue::ListClone { place, .. } | Rvalue::ListTryClone { place, .. } => {
            clone_rvalue_origin(mir, summaries, place, None, dest_ty, &alloc(), info)
        }
        Rvalue::ValueClone { place, ty } | Rvalue::ValueTryClone { place, ty, .. } => {
            clone_rvalue_origin(mir, summaries, place, Some(ty), dest_ty, &alloc(), info)
        }
        Rvalue::ListLit { elems, .. } => {
            alloc().join(&join_operand_origins(mir, func, elems.iter(), info))
        }
        Rvalue::RefNew { value, .. } | Rvalue::RefTryNew { value, .. } => {
            alloc().join(&operand_origin(mir, func, value, info))
        }
        Rvalue::LockNew { value, .. } => operand_origin(mir, func, value, info),
        Rvalue::ListPop { place, .. }
        | Rvalue::Replace { place, .. }
        | Rvalue::RefClone { place, .. }
        | Rvalue::RefGet { place, .. }
        | Rvalue::RefMakeMut { place, .. }
        | Rvalue::RefTryMakeMut { place, .. }
        | Rvalue::WeakNew { place, .. }
        | Rvalue::WeakUpgrade { place, .. }
        | Rvalue::WeakClone { place, .. }
        | Rvalue::LockGet { place, .. }
        | Rvalue::LockReplace { place, .. } => place_origin(mir, place, info),
        Rvalue::CloneIn { place, ty } | Rvalue::TryCloneIn { place, ty, .. } => {
            clone_in_rvalue_origin(mir, summaries, place, ty, dest_ty, info)
        }
        Rvalue::StdIntrinsic { kind, args, .. } => {
            std_intrinsic_origin(mir, func, *kind, args, cur_arena, stmt_span, info)
        }
        Rvalue::MakeClosure { .. } => closure_origin(mir, func, rv, &alloc(), info),
        Rvalue::Binary { lhs, .. } if type_contains_raw_ptr(mir, dest_ty) => {
            operand_origin(mir, func, lhs, info)
        }
        Rvalue::RawRead { ptr, .. } => {
            let mut orig = operand_origin(mir, func, ptr, info);
            if !mir.is_view_type(dest_ty) && !type_contains_raw_ptr(mir, dest_ty) {
                orig.is_view = false;
            }
            orig
        }
        Rvalue::RawSlice { ptr, .. } => {
            let mut orig = operand_origin(mir, func, ptr, info);
            orig.is_view = true;
            orig.may_own = false;
            orig
        }
        Rvalue::PtrCast { operand, from, to } => {
            if is_number_cast(from, to) {
                Origin::empty()
            } else if matches!(
                strip_ptr(from),
                MirType::List { .. } | MirType::String | MirType::Array { .. }
            ) {
                arg_borrow_origin(mir, func, operand, info)
            } else {
                operand_origin(mir, func, operand, info)
            }
        }
        Rvalue::ConstFloat { .. }
        | Rvalue::Unary { .. }
        | Rvalue::Binary { .. }
        | Rvalue::Widen { .. }
        | Rvalue::Convert { .. }
        | Rvalue::IntFits { .. }
        | Rvalue::Len { .. }
        | Rvalue::ArrayZero { .. }
        | Rvalue::ReadTag(_)
        | Rvalue::ListTryPush { .. }
        | Rvalue::ListTryInsert { .. }
        | Rvalue::ListTryReserve { .. }
        | Rvalue::RefSame { .. }
        | Rvalue::AtomicNew { .. }
        | Rvalue::AtomicLoad { .. }
        | Rvalue::AtomicAdd { .. }
        | Rvalue::AtomicCompareExchange { .. }
        | Rvalue::SizeOf(_)
        | Rvalue::AlignOf(_) => Origin::empty(),
    }
}

fn read_string_origin(
    mir: &MirModule,
    func: &MirFn,
    place: &Place,
    stmt_span: Span,
    info: &FlowInfo,
) -> Origin {
    let mut orig = place_borrow_origin(mir, func, place, info);
    let can_mark_own = !place_traverses_view(func, place)
        && place
            .projections
            .iter()
            .all(|p| matches!(p, Projection::Field { .. }))
        && matches!(place.base, PlaceBase::Local(id) if {
            let loc = &func.locals[id.0];
            !loc.is_temp
                && !loc.is_borrowed
                && !(loc.is_param && loc.mode != ParamMode::Own)
        });
    if can_mark_own
        && stmt_span.end > stmt_span.start
        && let Some(ScopeCause::Borrow {
            local,
            span,
            is_closure: false,
            copy: BorrowCopy::None,
            read_string_span: None,
        }) = orig.cause
    {
        orig.cause = Some(ScopeCause::Borrow {
            local,
            span,
            is_closure: false,
            copy: BorrowCopy::None,
            read_string_span: Some(stmt_span),
        });
    }
    orig
}

fn struct_lit_origin(
    mir: &MirModule,
    func: &MirFn,
    struct_idx: usize,
    fields: &[(usize, Operand)],
    info: &FlowInfo,
) -> Origin {
    let sdef = &mir.structs[struct_idx];
    let mut acc = Origin::empty();
    for (fidx, op) in fields {
        let op_orig = operand_origin(mir, func, op, info);
        if op_orig.is_view && is_fn_type(&sdef.fields[*fidx].ty) {
            continue;
        }
        acc = acc.join(&op_orig);
    }
    acc
}

fn std_intrinsic_origin(
    mir: &MirModule,
    func: &MirFn,
    kind: StdIntrinsic,
    args: &[Operand],
    cur_arena: Option<MirLocalId>,
    stmt_span: Span,
    info: &FlowInfo,
) -> Origin {
    match kind {
        StdIntrinsic::MemHeap
        | StdIntrinsic::AllocNone
        | StdIntrinsic::ListCap
        | StdIntrinsic::FmtWriterWriteStr
        | StdIntrinsic::FmtWriterWriteBytes
        | StdIntrinsic::FmtWriterWriteByte
        | StdIntrinsic::OsExit
        | StdIntrinsic::TargetOs
        | StdIntrinsic::FsExists
        | StdIntrinsic::FsIsDir
        | StdIntrinsic::FloatSqrt
        | StdIntrinsic::FloatAbs
        | StdIntrinsic::FloatFloor
        | StdIntrinsic::FloatCeil
        | StdIntrinsic::FloatTrunc
        | StdIntrinsic::FloatRound
        | StdIntrinsic::FloatIsNan
        | StdIntrinsic::FloatIsFinite
        | StdIntrinsic::FloatToBits
        | StdIntrinsic::FloatFromBits
        | StdIntrinsic::FloatCheckedInt
        | StdIntrinsic::FloatTotalLt
        | StdIntrinsic::IntToFloat
        | StdIntrinsic::FloatToFloat
        | StdIntrinsic::FloatInIntRange
        | StdIntrinsic::FloatToInt
        | StdIntrinsic::ParseF64 => Origin::empty(),
        StdIntrinsic::OsArgs => Origin {
            sources: BTreeSet::new(),
            max_scope: 0,
            cause: None,
            is_view: true,
            may_own: false,
            min_sink: None,
            lent: false,
        },
        StdIntrinsic::AllocCurrent
        | StdIntrinsic::FsStat
        | StdIntrinsic::FsRead
        | StdIntrinsic::FsWrite
        | StdIntrinsic::FsOpen
        | StdIntrinsic::FsDir
        | StdIntrinsic::FsDirNext
        | StdIntrinsic::FsLink
        | StdIntrinsic::FsReadLink
        | StdIntrinsic::FsSetMode
        | StdIntrinsic::FsSetLen
        | StdIntrinsic::FsTempDir => cur_alloc_origin(func, cur_arena, stmt_span),
        StdIntrinsic::SimDiskFs => cap_view_intrinsic_origin(func, args, info),
        StdIntrinsic::AllocFrom => Origin {
            lent: true,
            ..cap_view_intrinsic_origin(func, args, info)
        },
        StdIntrinsic::AllocThrough => args
            .first()
            .map_or_else(Origin::empty, |a| operand_origin(mir, func, a, info)),
        StdIntrinsic::BytesToStr => args
            .first()
            .map_or_else(Origin::empty, |a| arg_borrow_origin(mir, func, a, info)),
        StdIntrinsic::StreamWrite
        | StdIntrinsic::StreamRead
        | StdIntrinsic::StreamClose
        | StdIntrinsic::SimDiskNew
        | StdIntrinsic::SimDiskAdd
        | StdIntrinsic::BytesIntoStr => join_operand_origins(mir, func, args.iter(), info),
    }
}

fn cap_view_intrinsic_origin(func: &MirFn, args: &[Operand], info: &FlowInfo) -> Origin {
    let mut orig = Origin::empty();
    for arg in args {
        if let Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) = arg
            && let Some(root) = root_local_of_place(p, &info.loan_roots)
            && let Some(o) = info.origins.get(&root)
        {
            orig = orig.join(o);
        }
    }
    if orig.sources.is_empty()
        && let Some(&self_id) = func.params.first()
        && let Some(o) = info.origins.get(&self_id)
    {
        orig = orig.join(o);
    }
    orig.is_view = true;
    orig
}

pub(crate) fn clone_keeps_original(
    mir: &MirModule,
    summaries: &[FnEscapeSummary],
    ty: &MirType,
) -> bool {
    type_holds_view_below_top(mir, ty)
        || mir.holds_cap_outside_custom_clone(ty)
        || holds_raw_ptr_outside_custom_clone(mir, ty)
        || custom_clone_summaries(mir, summaries, ty).any(|s| {
            s.ret_origin.sources.iter().any(|src| {
                matches!(
                    src,
                    OriginSource::Param(0) | OriginSource::ParamSlot(0) | OriginSource::Held(0)
                )
            })
        })
}

pub(crate) fn custom_clone_origins<'a>(
    mir: &MirModule,
    summaries: &'a [FnEscapeSummary],
    ty: &MirType,
) -> impl Iterator<Item = &'a Origin> {
    custom_clone_summaries(mir, summaries, ty).map(|s| &s.ret_origin)
}

fn custom_clone_summaries<'a>(
    mir: &MirModule,
    summaries: &'a [FnEscapeSummary],
    ty: &MirType,
) -> impl Iterator<Item = &'a FnEscapeSummary> {
    let mut fns = Vec::new();
    mir.push_clone_fns_in_type(ty, &mut fns, &HashSet::new());
    fns.into_iter().filter_map(|f| summaries.get(f.0))
}

pub(super) fn clone_shared_write_origin(site: &RvalueSite<'_>, rv: &Rvalue) -> Origin {
    let &RvalueSite {
        mir,
        summaries,
        func,
        info,
        cur_arena,
        stmt_span,
    } = site;
    let (place, ty, ctx_alloc) = match rv {
        Rvalue::ValueClone { place, ty } | Rvalue::ValueTryClone { place, ty, .. } => {
            (place, ty, cur_alloc_origin(func, cur_arena, stmt_span))
        }
        Rvalue::CloneIn { place, ty } | Rvalue::TryCloneIn { place, ty, .. } => {
            (place, ty, Origin::empty())
        }
        Rvalue::ListClone { place, .. } | Rvalue::ListTryClone { place, .. } => (
            place,
            &place.ty,
            cur_alloc_origin(func, cur_arena, stmt_span),
        ),
        _ => return Origin::empty(),
    };
    let values = [place_origin(mir, place, info)];
    let borrows = [place_borrow_origin(mir, func, place, info)];
    let subst = CallSubst::direct(&values, &borrows, &borrows, &[ParamMode::Read], &ctx_alloc);
    let mut shared = Origin::empty();
    for summary in custom_clone_summaries(mir, summaries, ty) {
        if summary.shared_write_origin != Origin::empty() {
            shared = shared.join(&substitute_origin(&summary.shared_write_origin, &subst));
        }
    }
    shared
}

fn clone_in_rvalue_origin(
    mir: &MirModule,
    summaries: &[FnEscapeSummary],
    place: &Place,
    ty: &MirType,
    dest_ty: &MirType,
    info: &FlowInfo,
) -> Origin {
    let mut orig = if clone_keeps_original(mir, summaries, &place.ty)
        || clone_keeps_original(mir, summaries, ty)
    {
        mark_borrow_copy(place_origin(mir, place, info), BorrowCopy::CloneIn)
    } else {
        Origin::empty()
    };
    if !mir.is_copy_type(dest_ty) {
        orig.may_own = true;
    }
    orig
}

fn clone_rvalue_origin(
    mir: &MirModule,
    summaries: &[FnEscapeSummary],
    place: &Place,
    extra_ty: Option<&MirType>,
    dest_ty: &MirType,
    ctx_alloc: &Origin,
    info: &FlowInfo,
) -> Origin {
    let keeps_original = clone_keeps_original(mir, summaries, &place.ty)
        || extra_ty.is_some_and(|t| clone_keeps_original(mir, summaries, t));
    if keeps_original {
        let base = if mir.is_copy_type(dest_ty) {
            Origin::empty()
        } else {
            ctx_alloc.clone()
        };
        return base.join(&mark_borrow_copy(
            place_origin(mir, place, info),
            BorrowCopy::Clone,
        ));
    }
    let mut orig = ctx_alloc.clone();
    if type_has_ref_or_weak(mir, &place.ty)
        || extra_ty.is_some_and(|t| type_has_ref_or_weak(mir, t))
    {
        let mut p_orig = place_origin(mir, place, info);
        p_orig.is_view = false;
        orig = orig.join(&p_orig);
    }
    orig
}

fn join_operand_origins<'a>(
    mir: &MirModule,
    func: &MirFn,
    ops: impl Iterator<Item = &'a Operand>,
    info: &FlowInfo,
) -> Origin {
    let mut acc = Origin::empty();
    for op in ops {
        acc = acc.join(&operand_origin(mir, func, op, info));
    }
    acc
}

fn closure_origin(
    mir: &MirModule,
    func: &MirFn,
    rv: &Rvalue,
    ctx_alloc: &Origin,
    info: &FlowInfo,
) -> Origin {
    let Rvalue::MakeClosure {
        fn_id,
        is_own,
        captures,
        fn_ty,
        ..
    } = rv
    else {
        return Origin::empty();
    };
    let is_own = *is_own;
    let min_sink = closure_min_sink(mir, func, *fn_id, is_own, captures, fn_ty, &info.loan_roots);
    if is_own {
        let mut orig = if captures.is_empty() {
            Origin::empty()
        } else {
            ctx_alloc.clone()
        };
        for c in captures {
            let c_orig = place_origin(mir, &c.outer_place, info)
                .join(&operand_origin(mir, func, &c.operand, info));
            if mir.is_view_type(&c.ty) || c_orig.is_view {
                continue;
            }
            orig = orig.join(&c_orig);
        }
        orig.is_view = false;
        orig.min_sink = min_sink;
        return orig;
    }

    if captures.is_empty() {
        let mut orig = Origin::empty();
        orig.min_sink = min_sink;
        return orig;
    }

    let mut orig = Origin {
        sources: BTreeSet::new(),
        max_scope: 1,
        cause: None,
        is_view: true,
        may_own: false,
        min_sink,
        lent: false,
    };
    for c in captures {
        orig = orig.join(&place_origin(mir, &c.outer_place, info));
        if let PlaceBase::Local(id) | PlaceBase::Deref(id) = c.outer_place.base {
            let d = func.locals[id.0].decl_depth;
            let cap_orig = Origin {
                sources: BTreeSet::new(),
                max_scope: d,
                cause: Some(ScopeCause::Borrow {
                    local: id,
                    span: func.locals[id.0].decl_span,
                    is_closure: true,
                    copy: BorrowCopy::None,
                    read_string_span: None,
                }),
                is_view: true,
                may_own: false,
                min_sink: None,
                lent: false,
            };
            orig = orig.join(&cap_orig);
        }
    }
    if orig.cause.is_none()
        && let Some(c) = captures.first()
        && let PlaceBase::Local(id) | PlaceBase::Deref(id) = c.outer_place.base
    {
        orig.cause = Some(ScopeCause::Borrow {
            local: id,
            span: c.span,
            is_closure: true,
            copy: BorrowCopy::None,
            read_string_span: None,
        });
    }
    orig
}

fn closure_min_sink(
    mir: &MirModule,
    func: &MirFn,
    fn_id: FnId,
    is_own: bool,
    captures: &[denim_mir::MirCaptureInit],
    fn_ty: &MirType,
    loan_roots: &HashMap<MirLocalId, MirLocalId>,
) -> Option<u32> {
    if !matches!(fn_ty, MirType::Fn { is_mut: true, .. }) {
        return None;
    }
    let mut min_sink: Option<u32> = None;
    if !is_own {
        for c in captures {
            if c.mutated && !owns_nothing(mir, &c.ty) {
                let d = write_dest_depth(func, &c.outer_place, loan_roots);
                min_sink = Some(min_sink.map_or(d, |prev| prev.min(d)));
            }
        }
    }
    if let Some(cf) = mir.functions.get(fn_id.0) {
        for bb in &cf.blocks {
            for stmt in &bb.stmts {
                let touches_global = match stmt {
                    MirStmt::Assign { place, .. }
                    | MirStmt::ListPush { place, .. }
                    | MirStmt::ListInsert { place, .. } => {
                        matches!(place.base, PlaceBase::Global(_)) && !owns_nothing(mir, &place.ty)
                    }
                    MirStmt::LockSet { .. } => true,
                    _ => false,
                };
                if touches_global {
                    return Some(0);
                }
            }
        }
    }
    min_sink
}

fn field_raw_ptr_borrow_origin(
    mir: &MirModule,
    func: &MirFn,
    place: &Place,
    info: &FlowInfo,
) -> Option<Origin> {
    if place.projections.is_empty() || !type_contains_raw_ptr(mir, &place.ty) {
        return None;
    }
    let base_id = match place.base {
        PlaceBase::Local(id) | PlaceBase::Deref(id) => id,
        PlaceBase::Global(_) => return None,
    };
    let base_place = Place {
        base: place.base,
        projections: Vec::new(),
        ty: func.locals[base_id.0].ty.clone(),
    };
    let mut orig = place_borrow_origin(mir, func, &base_place, info);
    mark_held_by_param(&mut orig, place.base, info);
    Some(orig)
}

fn mark_held_by_param(orig: &mut Origin, base: PlaceBase, info: &FlowInfo) {
    let (PlaceBase::Local(id) | PlaceBase::Deref(id)) = base else {
        return;
    };
    let Some(k) = info.params.iter().position(|&p| p == id) else {
        return;
    };
    if orig.sources.remove(&OriginSource::Param(k)) {
        orig.sources.insert(OriginSource::Held(k));
    }
}

pub(super) fn operand_origin(
    mir: &MirModule,
    func: &MirFn,
    op: &Operand,
    info: &FlowInfo,
) -> Origin {
    match op {
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => {
            if let Some(orig) = field_raw_ptr_borrow_origin(mir, func, p, info) {
                orig
            } else {
                place_origin(mir, p, info)
            }
        }
        Operand::ConstInt(_, _)
        | Operand::ConstIntLimit { .. }
        | Operand::ConstBool(_)
        | Operand::ConstString(_)
        | Operand::ConstRef(_)
        | Operand::FnRef(_) => Origin::empty(),
    }
}

pub(super) fn arg_borrow_origin(
    mir: &MirModule,
    func: &MirFn,
    op: &Operand,
    info: &FlowInfo,
) -> Origin {
    let (Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p)) = op else {
        return Origin::empty();
    };
    if owns_nothing(mir, &p.ty) && !type_always_owns_storage(mir, strip_ptr(&p.ty)) {
        return Origin::empty();
    }
    if matches!(strip_ptr(&p.ty), MirType::Cap(CapKind::Alloc)) {
        return place_origin(mir, p, info);
    }
    place_borrow_origin(mir, func, p, info)
}

pub(super) fn place_origin(mir: &MirModule, place: &Place, info: &FlowInfo) -> Origin {
    if owns_nothing(mir, &place.ty) {
        return Origin::empty();
    }
    let mut orig = match place.base {
        PlaceBase::Local(id) | PlaceBase::Deref(id) => {
            info.origins.get(&id).cloned().unwrap_or_else(Origin::empty)
        }
        PlaceBase::Global(_) => Origin::empty(),
    };
    if !place.projections.is_empty() && matches!(strip_ptr(&place.ty), MirType::Cap(CapKind::Alloc))
    {
        mark_held_by_param(&mut orig, place.base, info);
    }
    if matches!(
        strip_ptr(&place.ty),
        MirType::View { .. } | MirType::ViewPtr { .. }
    ) {
        orig.may_own = false;
    }
    orig
}

pub(crate) fn type_always_owns_storage(mir: &MirModule, ty: &MirType) -> bool {
    type_always_owns_storage_inner(mir, ty, &mut HashSet::new(), &mut HashSet::new())
}

fn type_always_owns_storage_inner(
    mir: &MirModule,
    ty: &MirType,
    visited_s: &mut HashSet<usize>,
    visited_e: &mut HashSet<usize>,
) -> bool {
    match strip_ptr(ty) {
        MirType::Array { .. }
        | MirType::List { .. }
        | MirType::Ref { .. }
        | MirType::Weak { .. }
        | MirType::Atomic { .. }
        | MirType::Lock { .. } => true,
        MirType::Option(inner) => type_always_owns_storage_inner(mir, inner, visited_s, visited_e),
        MirType::Result { ok, err } => {
            type_always_owns_storage_inner(mir, ok, visited_s, visited_e)
                || type_always_owns_storage_inner(mir, err, visited_s, visited_e)
        }
        MirType::Struct(sid) => {
            if !visited_s.insert(sid.0) {
                return false;
            }
            let Some(sdef) = mir.structs.get(sid.0) else {
                return false;
            };
            sdef.is_resource
                || sdef
                    .fields
                    .iter()
                    .any(|f| type_always_owns_storage_inner(mir, &f.ty, visited_s, visited_e))
        }
        MirType::Enum(eid) => {
            if !visited_e.insert(eid.0) {
                return false;
            }
            let Some(edef) = mir.enums.get(eid.0) else {
                return false;
            };
            edef.drop_fn.is_some()
                || edef.variants.iter().any(|v| {
                    v.fields
                        .iter()
                        .any(|f| type_always_owns_storage_inner(mir, &f.ty, visited_s, visited_e))
                })
        }
        MirType::TypeParam { is_copy, .. } => !*is_copy,
        MirType::Int(_)
        | MirType::Float(_)
        | MirType::Bool
        | MirType::Void
        | MirType::View { .. }
        | MirType::ViewPtr { .. }
        | MirType::String
        | MirType::Cap(_)
        | MirType::Fn { .. }
        | MirType::Ptr(_)
        | MirType::RawPtr(_)
        | MirType::RawMutPtr(_) => false,
    }
}

pub(crate) fn place_traverses_view(func: &MirFn, place: &Place) -> bool {
    let base_is_view = match place.base {
        PlaceBase::Local(id) | PlaceBase::Deref(id) => matches!(
            strip_ptr(&func.locals[id.0].ty),
            MirType::View { .. } | MirType::ViewPtr { .. }
        ),
        PlaceBase::Global(_) => false,
    };
    if base_is_view {
        return true;
    }
    for proj in &place.projections {
        match proj {
            Projection::Index {
                container: IndexContainer::View,
                ..
            }
            | Projection::PtrDeref { .. } => return true,
            Projection::Field { field_ty, .. }
                if matches!(
                    strip_ptr(field_ty),
                    MirType::View { .. } | MirType::ViewPtr { .. }
                ) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn place_derefs_heap(place: &Place) -> bool {
    place.projections.iter().any(|p| {
        matches!(
            p,
            Projection::Index {
                container: IndexContainer::List | IndexContainer::View,
                ..
            } | Projection::RefDeref { .. }
                | Projection::PtrDeref { .. }
        )
    })
}

fn view_addr_of_origin(
    mir: &MirModule,
    func: &MirFn,
    place: &Place,
    mutable: bool,
    info: &FlowInfo,
) -> Origin {
    if place_traverses_view(func, place) {
        let mut orig = match place.base {
            PlaceBase::Local(id) | PlaceBase::Deref(id) => {
                info.origins.get(&id).cloned().unwrap_or_else(Origin::empty)
            }
            PlaceBase::Global(_) => Origin::empty(),
        };
        orig.is_view = true;
        orig.may_own = false;
        if mutable {
            let sink = write_dest_depth_with_origins(func, place, &info.loan_roots, &info.origins);
            orig.min_sink = Some(orig.min_sink.map_or(sink, |prev| prev.min(sink)));
        }
        return orig;
    }
    let mut orig = place_origin(mir, place, info);
    orig.is_view = true;
    orig.may_own = false;
    if let Some(src) = own_capture_source(func, place, info) {
        orig.sources.insert(src);
    }
    if let Some(root_id) = root_local_of_place(place, &info.loan_roots) {
        let loc = &func.locals[root_id.0];
        let d = loc.decl_depth;
        if d > 0 {
            let borrow = Origin {
                sources: BTreeSet::new(),
                max_scope: d,
                cause: Some(ScopeCause::Borrow {
                    local: root_id,
                    span: loc.decl_span,
                    is_closure: false,
                    copy: BorrowCopy::None,
                    read_string_span: None,
                }),
                is_view: true,
                may_own: false,
                min_sink: None,
                lent: false,
            };
            orig = orig.join(&borrow);
        } else if is_byval_param_slot_borrow(mir, func, place, root_id, false) {
            let borrow = Origin {
                sources: BTreeSet::new(),
                max_scope: 1,
                cause: Some(ScopeCause::Borrow {
                    local: root_id,
                    span: loc.decl_span,
                    is_closure: false,
                    copy: BorrowCopy::None,
                    read_string_span: None,
                }),
                is_view: true,
                may_own: false,
                min_sink: None,
                lent: false,
            };
            orig = orig.join(&borrow);
        } else if let Some(src) = local_param_source(func, root_id) {
            let mapped = match src {
                OriginSource::Param(k) if !place_derefs_heap(place) => OriginSource::ParamSlot(k),
                other => other,
            };
            orig.sources.insert(mapped);
        }
    }
    if mutable {
        let sink = write_dest_depth_with_origins(func, place, &info.loan_roots, &info.origins);
        orig.min_sink = Some(orig.min_sink.map_or(sink, |prev| prev.min(sink)));
    }
    orig
}

fn local_param_source(func: &MirFn, id: MirLocalId) -> Option<OriginSource> {
    if let Some(k) = func.params.iter().position(|&pid| pid == id)
        && func.param_modes.get(k).copied().unwrap_or(ParamMode::Read) != ParamMode::Own
    {
        return Some(OriginSource::Param(k));
    }
    if let Some(a) = func
        .closure_captures
        .iter()
        .position(|c| c.local == id && !c.by_move)
    {
        return Some(OriginSource::ClosureParam(a));
    }
    None
}

fn own_capture_source(func: &MirFn, place: &Place, info: &FlowInfo) -> Option<OriginSource> {
    if place_traverses_view(func, place) || place_derefs_heap(place) {
        return None;
    }
    let root = root_local_of_place(place, &info.loan_roots)?;
    func.closure_captures
        .iter()
        .position(|c| c.local == root && c.by_move)
        .map(OriginSource::ClosureParam)
}

fn is_own_drop_param(mir: &MirModule, func: &MirFn, id: MirLocalId) -> bool {
    let Some(k) = func.params.iter().position(|&pid| pid == id) else {
        return false;
    };
    func.param_modes.get(k) == Some(&ParamMode::Own)
        && mir.needs_drop(strip_ptr(&func.locals[id.0].ty))
}

pub(crate) fn place_may_own(mir: &MirModule, func: &MirFn, place: &Place, info: &FlowInfo) -> bool {
    if info.counts_unowned_text && holds_text(mir, &place.ty) {
        return true;
    }
    if matches!(place.base, PlaceBase::Local(id) if func.locals[id.0].is_borrowed) {
        return false;
    }
    if place_traverses_view(func, place) {
        return false;
    }
    if type_always_owns_storage(mir, strip_ptr(&place.ty)) {
        return true;
    }
    let orig = place_origin(mir, place, info);
    // A local initialized by moving out of an own dropping parameter may still own heap
    // storage that this function will drop on exit.
    if orig.may_own
        || orig.sources.iter().any(|s| {
            matches!(
                s,
                OriginSource::Param(k) | OriginSource::Held(k)
                    if func.params.get(*k).is_some_and(|&pid| is_own_drop_param(mir, func, pid))
            )
        })
    {
        return true;
    }
    root_local_of_place(place, &info.loan_roots).is_some_and(|root| {
        is_own_drop_param(mir, func, root) || info.origins.get(&root).is_some_and(|o| o.may_own)
    })
}

pub(super) fn place_borrow_origin(
    mir: &MirModule,
    func: &MirFn,
    place: &Place,
    info: &FlowInfo,
) -> Origin {
    let mut orig = place_origin(mir, place, info);
    orig.is_view = true;
    orig.may_own = false;
    if let Some(src) = own_capture_source(func, place, info) {
        orig.sources.insert(src);
    }
    if !place_may_own(mir, func, place, info) {
        if let Some(root_id) = root_local_of_place(place, &info.loan_roots)
            && func.locals[root_id.0].decl_depth == 0
            && let Some(src) = local_param_source(func, root_id)
            && !matches!(strip_ptr(&place.ty), MirType::View { .. })
            && !place_traverses_view(func, place)
            && !owns_nothing(mir, &place.ty)
        {
            orig.sources.insert(src);
        }
        return orig;
    }
    if let Some(root_id) = root_local_of_place(place, &info.loan_roots) {
        let d = func.locals[root_id.0].decl_depth;
        if d > 0 {
            let borrow = Origin {
                sources: BTreeSet::new(),
                max_scope: d,
                cause: Some(ScopeCause::Borrow {
                    local: root_id,
                    span: func.locals[root_id.0].decl_span,
                    is_closure: false,
                    copy: BorrowCopy::None,
                    read_string_span: None,
                }),
                is_view: true,
                may_own: false,
                min_sink: None,
                lent: false,
            };
            orig = orig.join(&borrow);
        } else if let Some(src) = local_param_source(func, root_id) {
            orig.sources.insert(src);
        }
    }
    orig
}

fn is_byval_param_slot_borrow(
    mir: &MirModule,
    func: &MirFn,
    place: &Place,
    root_id: MirLocalId,
    allow_type_param: bool,
) -> bool {
    let loc = &func.locals[root_id.0];
    if !(loc.decl_depth == 0
        && loc.is_param
        && loc.mode != ParamMode::Mut
        && !place_derefs_heap(place))
    {
        return false;
    }
    let ty_passes = matches!(
        strip_ptr(&loc.ty),
        MirType::Struct(_) | MirType::Array { .. }
    ) || (allow_type_param
        && matches!(strip_ptr(&loc.ty), MirType::TypeParam { .. }));
    let passed_by_borrow_ptr =
        loc.mode == ParamMode::Read && ty_passes && mir.ty_may_borrow(&func.return_type);
    !passed_by_borrow_ptr
}

fn fixed_array_borrow_origin(
    mir: &MirModule,
    func: &MirFn,
    place: &Place,
    info: &FlowInfo,
) -> Origin {
    if place_traverses_view(func, place) {
        let mut orig = match place.base {
            PlaceBase::Local(id) | PlaceBase::Deref(id) => {
                info.origins.get(&id).cloned().unwrap_or_else(Origin::empty)
            }
            PlaceBase::Global(_) => Origin::empty(),
        };
        orig.is_view = true;
        orig.may_own = false;
        return orig;
    }
    if !place_traverses_view(func, place)
        && !place_derefs_heap(place)
        && let Some(root_id) = root_local_of_place(place, &info.loan_roots)
    {
        let mut orig = place_origin(mir, place, info);
        orig.is_view = true;
        orig.may_own = false;
        let loc = &func.locals[root_id.0];
        let d = loc.decl_depth;
        if d > 0 {
            let borrow = Origin {
                sources: BTreeSet::new(),
                max_scope: d,
                cause: Some(ScopeCause::Borrow {
                    local: root_id,
                    span: loc.decl_span,
                    is_closure: false,
                    copy: BorrowCopy::None,
                    read_string_span: None,
                }),
                is_view: true,
                may_own: false,
                min_sink: None,
                lent: false,
            };
            return orig.join(&borrow);
        }
        if is_byval_param_slot_borrow(mir, func, place, root_id, false) {
            let borrow = Origin {
                sources: BTreeSet::new(),
                max_scope: 1,
                cause: Some(ScopeCause::Borrow {
                    local: root_id,
                    span: loc.decl_span,
                    is_closure: false,
                    copy: BorrowCopy::None,
                    read_string_span: None,
                }),
                is_view: true,
                may_own: false,
                min_sink: None,
                lent: false,
            };
            return orig.join(&borrow);
        }
        if let Some(OriginSource::Param(k)) = local_param_source(func, root_id) {
            orig.sources.insert(OriginSource::ParamSlot(k));
            return orig;
        }
    }
    place_borrow_origin(mir, func, place, info)
}

pub(super) fn arg_slot_borrow_origin(
    mir: &MirModule,
    func: &MirFn,
    op: &Operand,
    info: &FlowInfo,
) -> Origin {
    match op {
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => {
            place_slot_borrow_origin(mir, func, p, info)
        }
        _ => Origin::empty(),
    }
}

pub(super) fn place_slot_borrow_origin(
    mir: &MirModule,
    func: &MirFn,
    place: &Place,
    info: &FlowInfo,
) -> Origin {
    if place_traverses_view(func, place) {
        let mut orig = match place.base {
            PlaceBase::Local(id) | PlaceBase::Deref(id) => {
                info.origins.get(&id).cloned().unwrap_or_else(Origin::empty)
            }
            PlaceBase::Global(_) => Origin::empty(),
        };
        orig.is_view = true;
        orig.may_own = false;
        return orig;
    }
    let mut orig = place_origin(mir, place, info);
    orig.is_view = true;
    orig.may_own = false;
    if let Some(root_id) = root_local_of_place(place, &info.loan_roots) {
        let loc = &func.locals[root_id.0];
        let d = loc.decl_depth;
        if d > 0 {
            let borrow = Origin {
                sources: BTreeSet::new(),
                max_scope: d,
                cause: Some(ScopeCause::Borrow {
                    local: root_id,
                    span: loc.decl_span,
                    is_closure: false,
                    copy: BorrowCopy::None,
                    read_string_span: None,
                }),
                is_view: true,
                may_own: false,
                min_sink: None,
                lent: false,
            };
            orig = orig.join(&borrow);
        } else if is_byval_param_slot_borrow(mir, func, place, root_id, true) {
            let borrow = Origin {
                sources: BTreeSet::new(),
                max_scope: 1,
                cause: Some(ScopeCause::Borrow {
                    local: root_id,
                    span: loc.decl_span,
                    is_closure: false,
                    copy: BorrowCopy::None,
                    read_string_span: None,
                }),
                is_view: true,
                may_own: false,
                min_sink: None,
                lent: false,
            };
            orig = orig.join(&borrow);
        } else if let Some(src) = local_param_source(func, root_id) {
            let mapped = match src {
                OriginSource::Param(k) if !place_derefs_heap(place) => OriginSource::ParamSlot(k),
                other => other,
            };
            orig.sources.insert(mapped);
        }
    }
    orig
}

pub(super) fn type_contains_view_ptr(mir: &MirModule, ty: &MirType) -> bool {
    type_contains_view_ptr_inner(mir, ty, &mut HashSet::new(), &mut HashSet::new())
}

fn type_contains_view_ptr_inner(
    mir: &MirModule,
    ty: &MirType,
    seen_s: &mut HashSet<usize>,
    seen_e: &mut HashSet<usize>,
) -> bool {
    match ty {
        MirType::ViewPtr { .. } => true,
        MirType::Ptr(inner)
        | MirType::Array { elem: inner, .. }
        | MirType::View { elem: inner }
        | MirType::Option(inner)
        | MirType::List { elem: inner }
        | MirType::Ref { inner }
        | MirType::Weak { inner }
        | MirType::Lock { inner }
        | MirType::Atomic { inner } => type_contains_view_ptr_inner(mir, inner, seen_s, seen_e),
        MirType::Result { ok, err } => {
            type_contains_view_ptr_inner(mir, ok, seen_s, seen_e)
                || type_contains_view_ptr_inner(mir, err, seen_s, seen_e)
        }
        MirType::Struct(sid) => {
            seen_s.insert(sid.0)
                && mir.structs.get(sid.0).is_some_and(|s| {
                    s.fields
                        .iter()
                        .any(|f| type_contains_view_ptr_inner(mir, &f.ty, seen_s, seen_e))
                })
        }
        MirType::Enum(eid) => {
            seen_e.insert(eid.0)
                && mir.enums.get(eid.0).is_some_and(|e| {
                    e.variants.iter().any(|v| {
                        v.fields
                            .iter()
                            .any(|f| type_contains_view_ptr_inner(mir, &f.ty, seen_s, seen_e))
                    })
                })
        }
        _ => false,
    }
}

pub(super) fn needs_slot_borrow(mir: &MirModule, target_ty: &MirType, arg_ty: &MirType) -> bool {
    type_contains_view_ptr(mir, target_ty)
        || (mir.ty_may_borrow(target_ty)
            && matches!(
                strip_ptr(arg_ty),
                MirType::Struct(_) | MirType::Array { .. } | MirType::TypeParam { .. }
            ))
}
