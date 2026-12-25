//! Works out which strings may own their text, by field and across calls.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use denim_mir::{
    FnId, MirFn, MirLocalId, MirModule, MirStmt, MirType, Operand, ParamMode, Place, PlaceBase,
    Projection, Rvalue, Span,
};

use crate::views::{
    FlowInfo, FnEscapeSummary, collect_mut_loan_roots, holds_text, place_traverses_view,
    propagate_origins, strip_ptr, type_contains_raw_ptr,
};

use super::borrows::{base_local, collect_place_borrows, holds_type, operand_place};

const LONGEST_FIELD_PATH: usize = 8;

pub(crate) type FieldPath = Vec<usize>;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum TextOwner {
    Here,
    Param(usize, FieldPath),
}

type OwnedText = (FieldPath, TextOwner);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum ViewUse {
    StoredAt(Span),
    UsedAfter(Span),
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub(crate) struct TextSummary {
    pub(super) ret_views: BTreeSet<(usize, Option<FieldPath>)>,
    pub(super) ret_owned: BTreeSet<OwnedText>,
    pub(super) stored_owned: Vec<BTreeSet<OwnedText>>,
    pub(super) replaced: BTreeSet<(usize, FieldPath)>,
    pub(super) must_not_own: BTreeMap<(usize, FieldPath), ViewUse>,
}

pub(super) struct Root {
    pub(super) local: MirLocalId,
    pub(super) path: FieldPath,
    pub(super) is_exact: bool,
    pub(super) is_through_view: bool,
}

pub(super) struct TextFlow<'a> {
    pub(super) mir: &'a MirModule,
    pub(super) func: &'a MirFn,
    pub(super) summaries: &'a [FnEscapeSummary],
    pub(super) info: FlowInfo,
    pub(super) loan_roots: HashMap<MirLocalId, MirLocalId>,
    pub(super) borrows: HashMap<MirLocalId, Vec<Place>>,
    pub(super) pointed_at: HashMap<MirLocalId, Vec<Place>>,
    pub(super) loan_holders: HashSet<MirLocalId>,
    pub(super) owned: HashMap<MirLocalId, BTreeSet<OwnedText>>,
    pub(super) runs_unseen: bool,
}

pub(super) fn field_path(place: &Place) -> (FieldPath, bool) {
    let mut path = Vec::new();
    for proj in &place.projections {
        match proj {
            Projection::Field { field_idx, .. } if path.len() < LONGEST_FIELD_PATH => {
                path.push(*field_idx);
            }
            _ => return (path, false),
        }
    }
    (path, true)
}

pub(super) fn held_by(id: MirLocalId) -> Place {
    let nothing = MirType::ViewPtr {
        inner: Box::new(MirType::Void),
        mutable: false,
    };
    Place::local(id, nothing)
}

pub(super) fn given_locals(func: &MirFn) -> impl Iterator<Item = MirLocalId> {
    let captures = func.closure_captures.iter().map(|c| c.local);
    func.params.iter().copied().chain(captures)
}

pub(super) fn is_given(func: &MirFn, id: MirLocalId) -> bool {
    given_locals(func).any(|given| given == id)
}

pub(super) fn collect_pointed_at(mir: &MirModule, func: &MirFn) -> HashMap<MirLocalId, Vec<Place>> {
    let mut found: HashMap<MirLocalId, Vec<Place>> =
        given_locals(func).map(|id| (id, Vec::new())).collect();
    let mut unknown: HashSet<MirLocalId> = HashSet::new();
    for stmt in func.blocks.iter().flat_map(|bb| &bb.stmts) {
        let mut lent = Vec::new();
        let mut written = Vec::new();
        let mut see = |op: &Operand| match op {
            Operand::AddrOf(p) => lent.push(p.clone()),
            Operand::Copy(p) | Operand::Move(p) if matches!(p.ty, MirType::Ptr(_)) => {
                lent.push(p.clone());
            }
            _ => {}
        };
        match stmt {
            MirStmt::Assign { place, rvalue, .. } => {
                rvalue.visit_operands(&mut see);
                match (rvalue.as_ref(), place.base) {
                    (
                        Rvalue::Use(Operand::AddrOf(target) | Operand::Copy(target))
                        | Rvalue::ViewAddrOf { place: target, .. }
                        | Rvalue::ListToView { place: target, .. }
                        | Rvalue::ArrayToView { place: target, .. }
                        | Rvalue::Slice { place: target, .. },
                        PlaceBase::Local(id),
                    ) if place.projections.is_empty() => {
                        found.entry(id).or_default().push(target.clone());
                    }
                    _ => written.push(place.clone()),
                }
            }
            MirStmt::Call { dest, args, .. }
            | MirStmt::CallIndirect { dest, args, .. }
            | MirStmt::ConceptCall { dest, args, .. } => {
                args.iter().for_each(&mut see);
                written.extend(dest.clone());
            }
            MirStmt::Swap { a, b, .. } => written.extend([a.clone(), b.clone()]),
            _ => {}
        }
        for changed in lent.iter().chain(&written) {
            let Some(id) = base_local(changed) else {
                continue;
            };
            let local = &func.locals[id.0];
            let is_new_ptr = written.contains(changed)
                && changed.projections.is_empty()
                && changed.base == PlaceBase::Local(id);
            let holds_changed = is_given(func, id) || !matches!(local.ty, MirType::Ptr(_));
            if is_new_ptr || (holds_changed && mir.is_view_type(&changed.ty)) {
                unknown.insert(id);
            }
        }
    }
    found.retain(|id, _| !unknown.contains(id));
    found
}

pub(super) fn pointee(place: &Place) -> Place {
    match &place.ty {
        MirType::Ptr(inner) => Place {
            ty: (**inner).clone(),
            ..place.clone()
        },
        _ => place.clone(),
    }
}

pub(super) fn is_drop_fn(mir: &MirModule, id: FnId) -> bool {
    mir.structs.iter().any(|s| s.drop_fn == Some(id))
        || mir.enums.iter().any(|e| e.drop_fn == Some(id))
}

pub(super) fn joined_path(start: &[usize], rest: &[usize]) -> FieldPath {
    start
        .iter()
        .chain(rest)
        .copied()
        .take(LONGEST_FIELD_PATH)
        .collect()
}

pub(super) fn field_of_place(mir: &MirModule, place: &Place, path: &[usize]) -> Place {
    let mut out = place.clone();
    for &field_idx in path {
        let MirType::Struct(struct_id) = strip_ptr(&out.ty) else {
            break;
        };
        let struct_id = *struct_id;
        let Some(field) = mir
            .structs
            .get(struct_id.0)
            .and_then(|s| s.fields.get(field_idx))
        else {
            break;
        };
        out.projections.push(Projection::Field {
            struct_id,
            field_idx,
            field_ty: field.ty.clone(),
        });
        out.ty = field.ty.clone();
    }
    out
}

pub(super) fn below(owner: &TextOwner, rest: &[usize]) -> TextOwner {
    match owner {
        TextOwner::Here => TextOwner::Here,
        TextOwner::Param(k, path) => TextOwner::Param(*k, joined_path(path, rest)),
    }
}

pub(super) fn at_top(found: BTreeSet<OwnedText>) -> BTreeSet<OwnedText> {
    found
        .into_iter()
        .map(|(_, owner)| (Vec::new(), owner))
        .collect()
}

impl<'a> TextFlow<'a> {
    pub(super) fn new(
        mir: &'a MirModule,
        func: &'a MirFn,
        summaries: &'a [FnEscapeSummary],
    ) -> Self {
        let mut info = propagate_origins(mir, func, summaries);
        info.counts_unowned_text = true;
        let (borrows, _) = collect_place_borrows(mir, func, summaries, Some(&info));
        let mut owned = HashMap::new();
        for (k, id) in given_locals(func).enumerate() {
            let unknown = (Vec::new(), TextOwner::Param(k, Vec::new()));
            owned.insert(id, BTreeSet::from([unknown]));
        }
        Self {
            mir,
            func,
            summaries,
            info,
            loan_roots: collect_mut_loan_roots(func),
            borrows,
            loan_holders: func
                .blocks
                .iter()
                .flat_map(|bb| &bb.stmts)
                .filter_map(|stmt| match stmt {
                    MirStmt::LoanStart { holder, .. } => Some(*holder),
                    _ => None,
                })
                .collect(),
            pointed_at: collect_pointed_at(mir, func),
            owned,
            runs_unseen: is_drop_fn(mir, func.id),
        }
    }

    pub(super) fn roots(&self, place: &Place, as_value: bool) -> Vec<Root> {
        let mut out = Vec::new();
        self.collect_roots(place, as_value, true, &mut Vec::new(), &mut out);
        out
    }

    pub(super) fn collect_roots(
        &self,
        place: &Place,
        as_value: bool,
        is_exact: bool,
        seen: &mut Vec<Place>,
        out: &mut Vec<Root>,
    ) {
        let Some(id) = base_local(place) else {
            return;
        };
        let holds_text_only = !self.mir.is_view_type(&self.func.locals[id.0].ty);
        if seen.contains(place) || (holds_text_only && *place == held_by(id)) {
            return;
        }
        seen.push(place.clone());
        let (path, only_fields) = field_path(place);
        let is_through_view = if as_value {
            place_traverses_view(self.func, place)
                || matches!(
                    strip_ptr(&place.ty),
                    MirType::View { .. } | MirType::ViewPtr { .. }
                )
        } else {
            self.writes_through_view(place)
        };
        out.push(Root {
            local: id,
            path,
            is_exact: is_exact && only_fields,
            is_through_view,
        });
        let local_ty = &self.func.locals[id.0].ty;
        let is_local_ptr = matches!(local_ty, MirType::Ptr(_)) && !is_given(self.func, id);
        if !is_local_ptr && !is_through_view {
            return;
        }
        let known = self.pointed_at.get(&id);
        let viewed_ty = self.viewed_type(place);
        let targets = known.or_else(|| self.borrows.get(&id));
        for target in targets.into_iter().flatten() {
            if known.is_none() && !self.may_be_viewed_as(target, viewed_ty.as_ref()) {
                continue;
            }
            let same_value = matches!(local_ty, MirType::Ptr(inner) if **inner == target.ty);
            if same_value {
                let mut whole = target.clone();
                whole.projections.extend_from_slice(&place.projections);
                whole.ty = place.ty.clone();
                self.collect_roots(&whole, as_value, is_exact, seen, out);
            } else {
                self.collect_roots(target, true, false, seen, out);
            }
        }
        let mut elsewhere = self.info.pointees_written(self.mir, place, false);
        elsewhere.extend(self.loan_roots.get(&id));
        for local in elsewhere {
            if !out.iter().any(|root| root.local == local) {
                out.push(Root {
                    local,
                    path: Vec::new(),
                    is_exact: false,
                    is_through_view: false,
                });
            }
        }
    }

    pub(super) fn viewed_type(&self, place: &Place) -> Option<MirType> {
        let id = base_local(place)?;
        let of_view = |ty: &MirType| match strip_ptr(ty) {
            MirType::View { elem } => Some((**elem).clone()),
            MirType::ViewPtr { inner, .. } => Some((**inner).clone()),
            _ => None,
        };
        of_view(&self.func.locals[id.0].ty).or_else(|| {
            place.projections.iter().find_map(|proj| match proj {
                Projection::Field { field_ty, .. } => of_view(field_ty),
                Projection::Index { elem_ty, .. } => of_view(elem_ty),
                _ => None,
            })
        })
    }

    pub(super) fn may_be_viewed_as(&self, target: &Place, viewed_ty: Option<&MirType>) -> bool {
        let target_ty = strip_ptr(&target.ty);
        let is_unsure = self.mir.is_view_type(target_ty)
            || type_contains_raw_ptr(self.mir, target_ty)
            || target_ty.contains_type_param();
        is_unsure
            || viewed_ty.is_none_or(|ty| {
                holds_type(self.mir, target_ty, strip_ptr(ty), &mut HashSet::new())
            })
    }

    pub(super) fn writes_through_view(&self, place: &Place) -> bool {
        let mut holder = place.clone();
        holder.projections.pop().is_some() && place_traverses_view(self.func, &holder)
    }

    pub(super) fn place_owned(&self, place: &Place) -> BTreeSet<OwnedText> {
        let is_address = matches!(
            place.ty,
            MirType::View { .. } | MirType::ViewPtr { .. } | MirType::Ptr(_)
        );
        if is_address || !holds_text(self.mir, &place.ty) {
            return BTreeSet::new();
        }
        if matches!(place.base, PlaceBase::Global(_)) {
            return self.unknown_text(&place.ty);
        }
        let mut found = BTreeSet::new();
        for root in self.roots(place, true) {
            for (at, owner) in self.owned.get(&root.local).into_iter().flatten() {
                if let Some(rest) = root.path.strip_prefix(at.as_slice()) {
                    found.insert((Vec::new(), below(owner, rest)));
                } else if let Some(rest) = at.strip_prefix(root.path.as_slice()) {
                    let at = if root.is_exact {
                        rest.to_vec()
                    } else {
                        Vec::new()
                    };
                    found.insert((at, owner.clone()));
                }
            }
        }
        found
    }

    pub(super) fn operand_owned(&self, op: &Operand) -> BTreeSet<OwnedText> {
        match op {
            Operand::Copy(p) | Operand::Move(p) => self.place_owned(p),
            _ => BTreeSet::new(),
        }
    }

    pub(super) fn unknown_text(&self, ty: &MirType) -> BTreeSet<OwnedText> {
        if self.func.is_generic_template || !holds_text(self.mir, ty) {
            return BTreeSet::new();
        }
        BTreeSet::from([(Vec::new(), TextOwner::Here)])
    }

    pub(super) fn store_owned(&mut self, place: &Place, value: &BTreeSet<OwnedText>) -> bool {
        if value.is_empty() {
            return false;
        }
        let mut changed = false;
        for root in self.roots(place, false) {
            let entry = self.owned.entry(root.local).or_default();
            for (at, owner) in value {
                let at = if root.is_exact {
                    joined_path(&root.path, at)
                } else {
                    root.path.clone()
                };
                changed |= entry.insert((at, owner.clone()));
            }
        }
        changed
    }

    pub(super) fn step_owned(&mut self) -> bool {
        let func = self.func;
        let mut changed = false;
        for stmt in func.blocks.iter().flat_map(|bb| &bb.stmts) {
            changed |= self.step_owned_stmt(stmt);
        }
        changed
    }

    pub(super) fn step_owned_stmt(&mut self, stmt: &MirStmt) -> bool {
        match stmt {
            MirStmt::Assign { place, rvalue, .. } => {
                let value = self.rvalue_owned(rvalue, &place.ty);
                let mut changed = self.store_owned(place, &value);
                match rvalue.as_ref() {
                    Rvalue::ListTryPush { place, value, .. }
                    | Rvalue::ListTryInsert { place, value, .. } => {
                        let value = at_top(self.operand_owned(value));
                        changed |= self.store_owned(place, &value);
                    }
                    Rvalue::Replace { place, value, .. } => {
                        let value = self.operand_owned(value);
                        changed |= self.store_owned(place, &value);
                    }
                    Rvalue::MakeClosure {
                        fn_id,
                        captures,
                        is_own: false,
                        ..
                    } => {
                        let args: Vec<Option<&Place>> = captures
                            .iter()
                            .map(|c| c.mutated.then_some(&c.outer_place))
                            .collect();
                        let first = self.mir.functions[fn_id.0].params.len();
                        changed |= self.store_callee_owned(*fn_id, first, &args);
                    }
                    _ => {}
                }
                changed
            }
            MirStmt::ListPush { place, value, .. } | MirStmt::ListInsert { place, value, .. } => {
                let value = at_top(self.operand_owned(value));
                self.store_owned(place, &value)
            }
            MirStmt::Swap { a, b, .. } => {
                let (in_a, in_b) = (self.place_owned(a), self.place_owned(b));
                self.store_owned(a, &in_b) | self.store_owned(b, &in_a)
            }
            MirStmt::RawWrite { ptr, value, .. } => {
                let value = at_top(self.operand_owned(value));
                let Some(id) = operand_place(ptr).and_then(base_local) else {
                    return false;
                };
                let targets = self.borrows.get(&id).cloned().unwrap_or_default();
                let mut changed = false;
                for target in targets {
                    changed |= self.store_owned(&target, &value);
                }
                changed
            }
            MirStmt::Call {
                dest, callee, args, ..
            } => {
                let places: Vec<Option<&Place>> = args.iter().map(operand_place).collect();
                let mut changed = false;
                if let Some(dest) = dest {
                    let returned = match self.callee_text(*callee) {
                        Some(text) => self.owned_at_call(&text.ret_owned, 0, &places),
                        None => self.unknown_text(&dest.ty),
                    };
                    changed |= self.store_owned(dest, &returned);
                }
                changed | self.store_callee_owned(*callee, 0, &places)
            }
            MirStmt::CallIndirect {
                dest,
                args,
                arg_modes,
                ..
            }
            | MirStmt::ConceptCall {
                dest,
                args,
                arg_modes,
                ..
            } => {
                let mut changed = false;
                if let Some(dest) = dest {
                    let returned = self.unknown_text(&dest.ty);
                    changed |= self.store_owned(dest, &returned);
                }
                for (arg, mode) in args.iter().zip(arg_modes) {
                    if *mode == ParamMode::Mut
                        && let Some(place) = operand_place(arg)
                    {
                        let written = self.unknown_text(&place.ty);
                        changed |= self.store_owned(place, &written);
                    }
                }
                changed
            }
            _ => false,
        }
    }

    pub(super) fn callee_text(&self, callee: FnId) -> Option<&'a TextSummary> {
        self.summaries.get(callee.0)?.text.as_ref()
    }

    pub(super) fn store_callee_owned(
        &mut self,
        callee: FnId,
        first: usize,
        places: &[Option<&Place>],
    ) -> bool {
        let mut changed = false;
        for (k, place) in places.iter().enumerate() {
            let Some(place) = place else { continue };
            let written = match self.callee_text(callee) {
                Some(text) => text
                    .stored_owned
                    .get(first + k)
                    .map(|stored| self.owned_at_call(stored, first, places))
                    .unwrap_or_default(),
                None if self.mir.functions[callee.0].param_modes.get(k)
                    == Some(&ParamMode::Mut) =>
                {
                    self.unknown_text(&place.ty)
                }
                None => BTreeSet::new(),
            };
            changed |= self.store_owned(place, &written);
        }
        changed
    }

    pub(super) fn owned_at_call(
        &self,
        in_callee: &BTreeSet<OwnedText>,
        first: usize,
        places: &[Option<&Place>],
    ) -> BTreeSet<OwnedText> {
        let mut out = BTreeSet::new();
        for (at, owner) in in_callee {
            let TextOwner::Param(k, path) = owner else {
                out.insert((at.clone(), TextOwner::Here));
                continue;
            };
            let Some(arg) = k.checked_sub(first).and_then(|k| places.get(k)) else {
                out.insert((at.clone(), TextOwner::Here));
                continue;
            };
            if let Some(arg) = arg {
                for (rest, owner) in self.place_owned(&field_of_place(self.mir, arg, path)) {
                    out.insert((joined_path(at, &rest), owner));
                }
            }
        }
        out
    }

    pub(super) fn rvalue_owned(&self, rvalue: &Rvalue, ty: &MirType) -> BTreeSet<OwnedText> {
        if !holds_text(self.mir, ty) {
            return BTreeSet::new();
        }
        match rvalue {
            Rvalue::Use(op) => self.operand_owned(op),
            Rvalue::OptionSome(op) | Rvalue::ResultOk(Some(op)) | Rvalue::ResultErr(op) => {
                at_top(self.operand_owned(op))
            }
            Rvalue::StructLit { fields, .. } => fields
                .iter()
                .flat_map(|(idx, op)| {
                    self.operand_owned(op)
                        .into_iter()
                        .map(|(at, owner)| (joined_path(&[*idx], &at), owner))
                })
                .collect(),
            Rvalue::ListLit { elems, .. }
            | Rvalue::ArrayLit { elems, .. }
            | Rvalue::EnumLit { args: elems, .. } => elems
                .iter()
                .flat_map(|op| at_top(self.operand_owned(op)))
                .collect(),
            Rvalue::ReadPayload { place, .. } | Rvalue::ListPop { place, .. } => {
                at_top(self.place_owned_whole(place))
            }
            Rvalue::Replace { place, .. } => self.place_owned(place),
            Rvalue::Slice { .. }
            | Rvalue::ReadString(_)
            | Rvalue::ListToView { .. }
            | Rvalue::ArrayToView { .. }
            | Rvalue::ViewAddrOf { .. }
            | Rvalue::AddrOfPayload { .. }
            | Rvalue::RawSlice { .. }
            | Rvalue::PtrCast { .. }
            | Rvalue::Binary { .. }
            | Rvalue::MakeClosure { .. }
            | Rvalue::OptionNone
            | Rvalue::ResultOk(None)
            | Rvalue::ArrayZero { .. }
            | Rvalue::ListZero { .. }
            | Rvalue::ListTryPush { .. }
            | Rvalue::ListTryInsert { .. }
            | Rvalue::ListTryReserve { .. }
            | Rvalue::StdIntrinsic {
                kind: denim_mir::StdIntrinsic::BytesToStr,
                ..
            } => BTreeSet::new(),
            _ => self.unknown_text(ty),
        }
    }

    pub(super) fn place_owned_whole(&self, place: &Place) -> BTreeSet<OwnedText> {
        match &place.ty {
            MirType::Ptr(inner) => {
                let mut target = place.clone();
                target.ty = (**inner).clone();
                self.place_owned(&target)
            }
            _ => self.place_owned(place),
        }
    }

    pub(super) fn may_hold_view(&self, ty: &MirType) -> bool {
        self.mir.is_view_type(ty) || holds_text(self.mir, ty)
    }

    pub(super) fn owners_at(&self, root: &Root) -> BTreeSet<TextOwner> {
        let mut out = BTreeSet::new();
        for (at, owner) in self.owned.get(&root.local).into_iter().flatten() {
            if let Some(rest) = root.path.strip_prefix(at.as_slice()) {
                out.insert(below(owner, rest));
            } else if at.starts_with(&root.path) {
                out.insert(owner.clone());
            }
        }
        out
    }
}
