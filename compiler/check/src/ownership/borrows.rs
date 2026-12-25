//! Works out which places each local borrows, and adds the loans that views and calls imply.

use std::collections::{BTreeSet, HashMap, HashSet};

use denim_mir::{
    BlockId, CapKind, CheckFact, CheckKind, FnId, IndexContainer, LoanKind, MirFn, MirLocalId,
    MirModule, MirStmt, MirType, Operand, ParamMode, Place, PlaceBase, Projection, Rvalue, Span,
};

use crate::liveness::compute_view_holder_liveness;
use crate::views::{
    CallSubst, CallbackCall, ClosureEnv, ClosureRefInfo, FlowInfo, FnEscapeSummary, Origin,
    OriginSource, arg_places, callee_env_place, collect_callback_writes, collect_mut_loan_roots,
    collect_param_callback_writes, is_number_cast, mut_arg_places, only_held, owns_nothing,
    place_may_own, place_traverses_view, pointed_elsewhere, result_may_point_into_callee,
    root_local_of_place, strip_ptr, type_always_owns_storage, type_contains_raw_mut_ptr,
    type_contains_raw_ptr, without_held,
};
use crate::{CheckError, push_unique};

use super::diag::{move_path_display, place_display};
use super::ranges::{
    RangeOverlap, SliceOrigin, SliceRange, compare_ranges, disjoint_ranges_check,
    holder_slice_range_for_target, push_unique_borrow_check, same_container_place,
    split_trailing_index,
};
use super::text_owner::{FieldPath, field_of_place, given_locals, held_by};
use super::verify::{VerifyCtx, check_operand_use, check_place_access};
use super::{ActiveLoan, FlowState, MovePath, Pos};

pub(super) type SyntheticLoanMap =
    HashMap<(BlockId, usize), Vec<(u32, MirLocalId, Place, Option<Place>, bool)>>;

pub(super) struct ViewTracker<'a> {
    mir: &'a MirModule,
    func: &'a MirFn,
    summaries: &'a [FnEscapeSummary],
    flow_info: Option<&'a FlowInfo>,
    place_borrows: &'a HashMap<MirLocalId, Vec<Place>>,
    loan_roots: HashMap<MirLocalId, MirLocalId>,
    live_before: Vec<Vec<HashSet<MirLocalId>>>,
}

fn is_element_place(place: &Place) -> bool {
    place
        .projections
        .iter()
        .any(|p| matches!(p, Projection::Index { .. }))
}

fn widen_element_place(place: &Place) -> Place {
    let Some(idx) = place
        .projections
        .iter()
        .position(|p| matches!(p, Projection::Index { .. }))
    else {
        return place.clone();
    };
    Place {
        base: place.base,
        projections: place.projections[..idx].to_vec(),
        ty: place.ty.clone(),
    }
}

#[derive(Debug, Clone)]
pub(super) struct Access {
    pub arg_idx: usize,
    pub place: Place,
    pub is_write: bool,
    pub slice_range: Option<SliceRange>,
    pub span: Span,
    pub line: u32,
    pub mut_arg: bool,
    pub borrowed: bool,
}

pub(super) enum Overlap {
    Disjoint,
    Same,
    IndexedPair { lhs: Operand, rhs: Operand },
}

pub(super) fn collect_closure_mut_captures(func: &MirFn) -> HashMap<MirLocalId, Vec<Place>> {
    let mut map: HashMap<MirLocalId, Vec<Place>> = HashMap::new();
    for bb in &func.blocks {
        for stmt in &bb.stmts {
            if let MirStmt::Assign { place, rvalue, .. } = stmt
                && place.projections.is_empty()
                && let PlaceBase::Local(id) = place.base
                && let Rvalue::MakeClosure {
                    is_own: false,
                    mutates_capture: true,
                    captures,
                    ..
                } = rvalue.as_ref()
            {
                let places: Vec<Place> = captures
                    .iter()
                    .filter(|c| c.mutated)
                    .map(|c| c.outer_place.clone())
                    .collect();
                if !places.is_empty() {
                    map.insert(id, places);
                }
            }
        }
    }
    map
}

pub(super) fn collect_mut_borrowed_places(func: &MirFn) -> HashMap<MirLocalId, Vec<Place>> {
    let mut map: HashMap<MirLocalId, Vec<Place>> = HashMap::new();
    for bb in &func.blocks {
        for stmt in &bb.stmts {
            if let MirStmt::LoanStart {
                holder,
                target,
                mutable: true,
                kind: LoanKind::View | LoanKind::With | LoanKind::For | LoanKind::Switch,
                ..
            } = stmt
            {
                push_unique_place(map.entry(*holder).or_default(), target.clone());
            }
        }
    }
    map
}

pub(super) fn collect_place_borrows(
    mir: &MirModule,
    func: &MirFn,
    summaries: &[FnEscapeSummary],
    flow_info: Option<&FlowInfo>,
) -> (
    HashMap<MirLocalId, Vec<Place>>,
    HashMap<MirLocalId, Vec<Place>>,
) {
    let loan_roots = collect_mut_loan_roots(func);
    let mut borrows: HashMap<MirLocalId, Vec<Place>> = HashMap::new();
    let mut mut_borrows: HashMap<MirLocalId, Vec<Place>> = HashMap::new();
    if flow_info.is_some_and(|info| info.counts_unowned_text) {
        for id in given_locals(func) {
            if mir.ty_may_borrow(&func.locals[id.0].ty) {
                borrows.insert(id, vec![held_by(id)]);
            }
        }
    }
    for bb in &func.blocks {
        for stmt in &bb.stmts {
            if let MirStmt::LoanStart {
                holder,
                target,
                mutable,
                kind: LoanKind::View | LoanKind::With,
                ..
            } = stmt
            {
                push_unique_place(borrows.entry(*holder).or_default(), target.clone());
                if *mutable {
                    push_unique_place(mut_borrows.entry(*holder).or_default(), target.clone());
                }
            }
        }
    }

    loop {
        let mut changed = false;
        for bb in &func.blocks {
            for stmt in &bb.stmts {
                if step_place_borrows_stmt(
                    mir,
                    func,
                    stmt,
                    summaries,
                    flow_info,
                    &loan_roots,
                    &mut borrows,
                    &mut mut_borrows,
                ) {
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    (borrows, mut_borrows)
}

fn join_borrows_into(
    dest_id: MirLocalId,
    found: Vec<Place>,
    borrows: &mut HashMap<MirLocalId, Vec<Place>>,
) -> bool {
    if found.is_empty() {
        return false;
    }
    let mut changed = false;
    let entry = borrows.entry(dest_id).or_default();
    for p in found {
        if !same_base(p.base, PlaceBase::Local(dest_id)) && push_unique_place(entry, p) {
            changed = true;
        }
    }
    changed
}

#[allow(clippy::too_many_arguments)]
fn step_place_borrows_stmt(
    mir: &MirModule,
    func: &MirFn,
    stmt: &MirStmt,
    summaries: &[FnEscapeSummary],
    flow_info: Option<&FlowInfo>,
    loan_roots: &HashMap<MirLocalId, MirLocalId>,
    borrows: &mut HashMap<MirLocalId, Vec<Place>>,
    mut_borrows: &mut HashMap<MirLocalId, Vec<Place>>,
) -> bool {
    let mut changed = false;
    match stmt {
        MirStmt::Assign { place, rvalue, .. } => {
            let is_ptr_init = place.projections.is_empty()
                && matches!(place.base, PlaceBase::Local(_))
                && matches!(place.ty, MirType::Ptr(_));
            let target_id = if is_ptr_init {
                match place.base {
                    PlaceBase::Local(id) => Some(id),
                    _ => None,
                }
            } else {
                root_local_of_place(place, loan_roots)
            };
            if let Some(dest_id) = target_id {
                let found = rvalue_borrowed_places(
                    mir, func, rvalue, &place.ty, summaries, flow_info, borrows,
                );
                changed |= join_borrows_into(dest_id, found, borrows);
                let mut_found =
                    rvalue_mut_borrowed_places(mir, func, rvalue, &place.ty, borrows, mut_borrows);
                changed |= join_borrows_into(dest_id, mut_found, mut_borrows);
            }
            if let Rvalue::ListTryPush {
                place: lp, value, ..
            }
            | Rvalue::ListTryInsert {
                place: lp, value, ..
            }
            | Rvalue::Replace {
                place: lp, value, ..
            } = rvalue.as_ref()
                && let Some(dest_id) = root_local_of_place(lp, loan_roots)
            {
                let mut found = Vec::new();
                collect_operand_existing_borrows(mir, value, mut_borrows, &mut found);
                changed |= join_borrows_into(dest_id, found, mut_borrows);
            }
        }
        MirStmt::Call { .. } | MirStmt::CallIndirect { .. } | MirStmt::ConceptCall { .. } => {
            let writable = places_lent_for_writing(mir, stmt, mut_borrows);
            for mut write in call_borrows(mir, func, stmt, summaries, flow_info, borrows) {
                if write.is_call_arg {
                    write
                        .borrowed
                        .retain(|p| writable.iter().any(|w| same_base(w.base, p.base)));
                }
                if write.may_store_mut_ptr(mir)
                    && let Some(holder) = root_local_of_place(&write.place, loan_roots)
                {
                    changed |= join_borrows_into(holder, write.borrowed, mut_borrows);
                }
            }
        }
        _ => {}
    }
    for write in stmt_borrow_writes(mir, func, stmt, summaries, flow_info, borrows) {
        for holder in write.holders(mir, func, flow_info, loan_roots) {
            changed |= join_borrows_into(holder, write.borrowed.clone(), borrows);
        }
    }
    changed
}

fn places_lent_for_writing(
    mir: &MirModule,
    stmt: &MirStmt,
    mut_borrows: &HashMap<MirLocalId, Vec<Place>>,
) -> Vec<Place> {
    let (callee, args) = match stmt {
        MirStmt::Call { args, .. } | MirStmt::ConceptCall { args, .. } => (None, args),
        MirStmt::CallIndirect { callee, args, .. } => (Some(callee), args),
        _ => return Vec::new(),
    };
    let mut writable = Vec::new();
    for op in args.iter().chain(callee) {
        collect_operand_existing_borrows(mir, op, mut_borrows, &mut writable);
        if let Operand::AddrOf(p) = op {
            push_unique_place(&mut writable, p.clone());
        }
    }
    writable
}

pub(super) struct BorrowWrite {
    pub(super) place: Place,
    pub(super) borrowed: Vec<Place>,
    pub(super) is_call_arg: bool,
}

impl BorrowWrite {
    fn stored(place: &Place, borrowed: Vec<Place>) -> Self {
        Self {
            place: place.clone(),
            borrowed,
            is_call_arg: false,
        }
    }

    fn call_arg(place: Place, borrowed: Vec<Place>) -> Self {
        Self {
            place,
            borrowed,
            is_call_arg: true,
        }
    }

    fn may_store_mut_ptr(&self, mir: &MirModule) -> bool {
        match strip_ptr(&self.place.ty) {
            MirType::ViewPtr { inner, .. } if self.is_call_arg => {
                mir.contains_mut_ptr(inner) || type_contains_raw_mut_ptr(mir, inner)
            }
            ty => mir.contains_mut_ptr(ty) || type_contains_raw_mut_ptr(mir, ty),
        }
    }

    fn holders(
        &self,
        mir: &MirModule,
        func: &MirFn,
        flow_info: Option<&FlowInfo>,
        loan_roots: &HashMap<MirLocalId, MirLocalId>,
    ) -> Vec<MirLocalId> {
        let mut holders: Vec<MirLocalId> = root_local_of_place(&self.place, loan_roots)
            .into_iter()
            .collect();
        if let Some(info) = flow_info {
            let written = match strip_ptr(&self.place.ty) {
                MirType::RawMutPtr(inner) | MirType::ViewPtr { inner, .. } => inner,
                other => other,
            };
            let writes_alloc = matches!(written, MirType::Cap(CapKind::Alloc));
            for id in info.pointees_written(mir, &self.place, self.is_call_arg) {
                let ty = &func.locals[id.0].ty;
                let is_alloc = matches!(strip_ptr(ty), MirType::Cap(CapKind::Alloc));
                if is_alloc && !writes_alloc {
                    continue;
                }
                if mir.ty_may_borrow(ty) || mir.contains_mut_ptr(ty) {
                    holders.push(id);
                }
            }
        }
        holders
    }
}

pub(super) fn stmt_borrow_writes(
    mir: &MirModule,
    func: &MirFn,
    stmt: &MirStmt,
    summaries: &[FnEscapeSummary],
    flow_info: Option<&FlowInfo>,
    borrows: &HashMap<MirLocalId, Vec<Place>>,
) -> Vec<BorrowWrite> {
    let mut out = Vec::new();
    match stmt {
        MirStmt::Assign { place, rvalue, .. } => {
            let is_ptr_init = place.projections.is_empty()
                && matches!(place.base, PlaceBase::Local(_))
                && matches!(place.ty, MirType::Ptr(_));
            if !is_ptr_init && !owns_nothing(mir, &place.ty) {
                let found = rvalue_borrowed_places(
                    mir, func, rvalue, &place.ty, summaries, flow_info, borrows,
                );
                out.push(BorrowWrite::stored(place, found));
            }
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
                let mut found = Vec::new();
                collect_operand_existing_borrows(mir, value, borrows, &mut found);
                out.push(BorrowWrite::stored(lp, found));
            }
        }
        MirStmt::ListPush { place, value, .. } | MirStmt::ListInsert { place, value, .. } => {
            let mut found = Vec::new();
            collect_operand_existing_borrows(mir, value, borrows, &mut found);
            out.push(BorrowWrite::stored(place, found));
        }
        _ => out = call_borrows(mir, func, stmt, summaries, flow_info, borrows),
    }
    out
}

fn call_borrows(
    mir: &MirModule,
    func: &MirFn,
    stmt: &MirStmt,
    summaries: &[FnEscapeSummary],
    flow_info: Option<&FlowInfo>,
    borrows: &HashMap<MirLocalId, Vec<Place>>,
) -> Vec<BorrowWrite> {
    let call = CallBorrows {
        mir,
        func,
        summaries,
        flow_info,
        borrows,
    };
    match stmt {
        MirStmt::Call {
            dest, callee, args, ..
        } => call.direct(dest.as_ref(), *callee, args),
        MirStmt::CallIndirect {
            dest,
            callee,
            args,
            arg_modes,
            ..
        } => call.indirect(dest.as_ref(), callee, args, arg_modes),
        MirStmt::ConceptCall {
            dest,
            args,
            arg_modes,
            ..
        } => call.concept(dest.as_ref(), args, arg_modes),
        _ => Vec::new(),
    }
}

struct CallBorrows<'a> {
    mir: &'a MirModule,
    func: &'a MirFn,
    summaries: &'a [FnEscapeSummary],
    flow_info: Option<&'a FlowInfo>,
    borrows: &'a HashMap<MirLocalId, Vec<Place>>,
}

impl CallBorrows<'_> {
    fn direct(&self, dest: Option<&Place>, callee: FnId, args: &[Operand]) -> Vec<BorrowWrite> {
        let (Some(cf), Some(csum)) = (
            self.mir.functions.get(callee.0),
            self.summaries.get(callee.0),
        ) else {
            return Vec::new();
        };
        let borrowed = |orig: &Origin| {
            summary_origin_borrowed_places(
                self.mir,
                self.func,
                orig,
                args,
                &cf.param_modes,
                self.flow_info,
                self.borrows,
            )
        };
        let mut found = Vec::new();
        if let Some(d) = dest
            && !owns_nothing(self.mir, &d.ty)
        {
            let viewed = match (self.flow_info, &csum.text) {
                (Some(info), Some(text)) if info.counts_unowned_text => {
                    self.returned_views(&text.ret_views, args, &cf.param_modes)
                }
                _ => borrowed(&csum.ret_origin),
            };
            found.push(BorrowWrite::stored(d, viewed));
        }
        let own_views_apart = self.flow_info.is_some_and(|info| info.counts_unowned_text);
        for (k, (written, arg)) in csum.mut_write_origins.iter().zip(args).enumerate() {
            if !written.sources.is_empty()
                && let Some(place) = operand_place(arg)
                && let Some(mut written) = without_held(written, k)
            {
                if own_views_apart {
                    written.sources.remove(&OriginSource::Param(k));
                    written.sources.remove(&OriginSource::ParamSlot(k));
                }
                found.push(BorrowWrite::call_arg(place.clone(), borrowed(&written)));
            }
        }
        let Some(info) = self.flow_info else {
            return found;
        };
        for (k, (written, arg)) in csum.mut_write_origins.iter().zip(args).enumerate() {
            if csum.held_through[k]
                && !own_views_apart
                && let Some(place) = operand_place(arg)
                && let Some(held) = only_held(written, k)
            {
                for target in pointed_elsewhere(self.mir, self.func, place, info) {
                    let elsewhere = Place {
                        base: PlaceBase::Local(target),
                        projections: Vec::new(),
                        ty: self.func.locals[target.0].ty.clone(),
                    };
                    found.push(BorrowWrite::stored(&elsewhere, borrowed(&held)));
                }
            }
        }
        let mut env = PlaceEnv::new(self, info);
        let (values, borrows, slots) = env.args(args, &cf.param_modes);
        let no_alloc = Origin::empty();
        let subst = CallSubst::direct(&values, &borrows, &slots, &cf.param_modes, &no_alloc);
        let mut_places = arg_places(args);
        let call = CallbackCall {
            operands: Some(args),
            alloc: &no_alloc,
            args: &values,
            borrows: &borrows,
            slot_borrows: &slots,
            mut_places: &mut_places,
        };
        let mut writes = Vec::new();
        collect_param_callback_writes(
            self.mir,
            self.summaries,
            info,
            callee,
            None,
            &subst,
            &call,
            &mut env,
            &mut HashSet::new(),
            &mut writes,
        );
        found.extend(env.borrowed_writes(writes));
        found
    }

    fn returned_views(
        &self,
        views: &BTreeSet<(usize, Option<FieldPath>)>,
        args: &[Operand],
        param_modes: &[ParamMode],
    ) -> Vec<Place> {
        let mut out = Vec::new();
        for (k, path) in views {
            let Some(arg) = args.get(*k).and_then(operand_place) else {
                continue;
            };
            collect_place_existing_borrows(self.mir, arg, self.borrows, &mut out);
            if let Some(path) = path
                && param_modes.get(*k) != Some(&ParamMode::Own)
            {
                push_unique_place(&mut out, field_of_place(self.mir, arg, path));
            }
        }
        out
    }

    fn indirect(
        &self,
        dest: Option<&Place>,
        callee: &Operand,
        args: &[Operand],
        arg_modes: &[ParamMode],
    ) -> Vec<BorrowWrite> {
        let mut found = Vec::new();
        if let Some(d) = dest
            && !owns_nothing(self.mir, &d.ty)
        {
            let mut places = indirect_call_dest_borrows(
                self.mir,
                self.func,
                &d.ty,
                args,
                arg_modes,
                self.flow_info,
                self.borrows,
            );
            if let Some(info) = self.flow_info
                && result_may_point_into_callee(callee, self.summaries, info)
            {
                collect_callee_env_places(self, info, callee, &d.ty, &mut places);
            }
            found.push(BorrowWrite::stored(d, places));
        }
        let Some(info) = self.flow_info else {
            return found;
        };
        let mut env = PlaceEnv::new(self, info);
        let (values, borrows, slots) = env.args(args, arg_modes);
        let mut_places = mut_arg_places(self.mir, args, arg_modes);
        let call = CallbackCall {
            operands: Some(args),
            alloc: &Origin::empty(),
            args: &values,
            borrows: &borrows,
            slot_borrows: &slots,
            mut_places: &mut_places,
        };
        let mut writes = Vec::new();
        collect_callback_writes(
            self.mir,
            self.summaries,
            info,
            callee,
            &call,
            &mut env,
            &mut HashSet::new(),
            &mut writes,
        );
        found.extend(env.borrowed_writes(writes));
        found
    }

    fn concept(
        &self,
        dest: Option<&Place>,
        args: &[Operand],
        arg_modes: &[ParamMode],
    ) -> Vec<BorrowWrite> {
        let mut found = Vec::new();
        if let Some(d) = dest
            && !owns_nothing(self.mir, &d.ty)
        {
            let places = indirect_call_dest_borrows(
                self.mir,
                self.func,
                &d.ty,
                args,
                arg_modes,
                self.flow_info,
                self.borrows,
            );
            found.push(BorrowWrite::stored(d, places));
        }
        for (i, written) in mut_arg_places(self.mir, args, arg_modes)
            .into_iter()
            .enumerate()
        {
            for place in written {
                if owns_nothing(self.mir, &place.ty) || !self.mir.ty_may_borrow(&place.ty) {
                    continue;
                }
                let mut places = Vec::new();
                for (j, (arg, &mode)) in args.iter().zip(arg_modes).enumerate() {
                    let holds_nothing = operand_place(arg).is_some_and(|p| {
                        owns_nothing(self.mir, &p.ty)
                            && !type_always_owns_storage(self.mir, strip_ptr(&p.ty))
                    });
                    if j != i && !holds_nothing {
                        let is_slot = operand_place(arg).is_some_and(|p| is_inline_storage(&p.ty));
                        self.arg_borrows(arg, mode, is_slot, &mut places);
                    }
                }
                found.push(BorrowWrite::call_arg(place, places));
            }
        }
        found
    }

    fn arg_borrows(&self, arg: &Operand, mode: ParamMode, is_slot: bool, out: &mut Vec<Place>) {
        if mode == ParamMode::Own {
            collect_operand_existing_borrows(self.mir, arg, self.borrows, out);
            return;
        }
        let is_only_views =
            operand_place(arg).is_some_and(|p| self.mir.is_view_type(strip_ptr(&p.ty)));
        let mode = if mode == ParamMode::Mut && is_only_views {
            ParamMode::Read
        } else {
            mode
        };
        collect_arg_borrowed_places(
            self.mir,
            self.func,
            arg,
            mode,
            is_slot,
            self.flow_info,
            self.borrows,
            out,
        );
    }
}

fn collect_callee_env_places(
    call: &CallBorrows<'_>,
    info: &FlowInfo,
    callee: &Operand,
    written_ty: &MirType,
    out: &mut Vec<Place>,
) {
    if call.mir.ty_may_borrow(written_ty) {
        collect_operand_existing_borrows(call.mir, callee, call.borrows, out);
    }
    if let Some(p) = callee_env_place(call.mir, call.func, callee, written_ty, info) {
        push_unique_place(out, p.clone());
    }
}

struct PlaceEnv<'a> {
    call: &'a CallBorrows<'a>,
    info: &'a FlowInfo,
    groups: Vec<Vec<Place>>,
}

impl<'a> PlaceEnv<'a> {
    fn new(call: &'a CallBorrows<'a>, info: &'a FlowInfo) -> Self {
        Self {
            call,
            info,
            groups: Vec::new(),
        }
    }

    fn origin(&mut self, places: Vec<Place>) -> Origin {
        let mut orig = Origin::empty();
        if !places.is_empty() {
            orig.sources.insert(OriginSource::Param(self.groups.len()));
            self.groups.push(places);
        }
        orig
    }

    fn borrowed_writes(&self, writes: Vec<(Place, Origin)>) -> Vec<BorrowWrite> {
        let mir = self.call.mir;
        writes
            .into_iter()
            .filter(|(p, _)| {
                mir.ty_may_borrow(&p.ty) || mir.contains_mut_ptr(&p.ty) || p.ty.contains_fn_or_cap()
            })
            .map(|(p, written)| {
                let mut places = self.places(&written);
                if self.info.counts_unowned_text {
                    places.retain(|viewed| *viewed != p);
                }
                BorrowWrite::call_arg(p, places)
            })
            .collect()
    }

    fn places(&self, orig: &Origin) -> Vec<Place> {
        let mut out = Vec::new();
        for source in &orig.sources {
            if let OriginSource::Param(group) | OriginSource::Held(group) = source {
                for p in &self.groups[*group] {
                    push_unique_place(&mut out, p.clone());
                }
            }
        }
        out
    }

    fn args(
        &mut self,
        args: &[Operand],
        modes: &[ParamMode],
    ) -> (Vec<Origin>, Vec<Origin>, Vec<Origin>) {
        let mut values = Vec::new();
        let mut borrows = Vec::new();
        let mut slots = Vec::new();
        for (k, arg) in args.iter().enumerate() {
            let mode = modes.get(k).copied().unwrap_or(ParamMode::Read);
            let mut found = Vec::new();
            collect_operand_existing_borrows(self.call.mir, arg, self.call.borrows, &mut found);
            values.push(self.origin(found));
            let mut found = Vec::new();
            self.call.arg_borrows(arg, mode, false, &mut found);
            borrows.push(self.origin(found));
            let mut found = Vec::new();
            if let Some(p) = operand_place(arg) {
                collect_place_existing_borrows(self.call.mir, p, self.call.borrows, &mut found);
                push_unique_place(&mut found, p.clone());
            }
            slots.push(self.origin(found));
        }
        (values, borrows, slots)
    }
}

impl ClosureEnv for PlaceEnv<'_> {
    fn captures(
        &mut self,
        closure: &ClosureRefInfo,
        callee_place: Option<&Place>,
    ) -> (Vec<Origin>, Vec<Origin>) {
        let mut values = Vec::new();
        let mut borrows = Vec::new();
        for captured in &closure.capture_places {
            let mut found = Vec::new();
            collect_place_existing_borrows(self.call.mir, captured, self.call.borrows, &mut found);
            values.push(self.origin(found.clone()));
            if closure.is_own {
                if let Some(p) = callee_place {
                    collect_place_existing_borrows(self.call.mir, p, self.call.borrows, &mut found);
                    push_unique_place(&mut found, p.clone());
                }
            } else if place_may_own(self.call.mir, self.call.func, captured, self.info)
                || is_inline_storage(&captured.ty)
            {
                push_unique_place(&mut found, captured.clone());
            }
            borrows.push(self.origin(found));
        }
        (values, borrows)
    }

    fn callee(&mut self, callee: &Operand, written_ty: &MirType) -> Origin {
        let mut found = Vec::new();
        collect_operand_existing_borrows(self.call.mir, callee, self.call.borrows, &mut found);
        collect_callee_env_places(self.call, self.info, callee, written_ty, &mut found);
        self.origin(found)
    }

    fn tracks_kept_args(&self) -> bool {
        true
    }
}

fn is_inline_storage(ty: &MirType) -> bool {
    matches!(
        strip_ptr(ty),
        MirType::Struct(_) | MirType::Array { .. } | MirType::TypeParam { .. }
    )
}

fn indirect_call_dest_borrows(
    mir: &MirModule,
    func: &MirFn,
    dest_ty: &MirType,
    args: &[Operand],
    arg_modes: &[ParamMode],
    flow_info: Option<&FlowInfo>,
    borrows: &HashMap<MirLocalId, Vec<Place>>,
) -> Vec<Place> {
    let mut found = Vec::new();
    let may_borrow_dest = mir.ty_may_borrow(dest_ty);
    for (idx, arg) in args.iter().enumerate() {
        let mode = arg_modes.get(idx).copied().unwrap_or(ParamMode::Read);
        if mode != ParamMode::Own && may_borrow_dest {
            let is_slot = operand_place(arg).is_some_and(|p| is_inline_storage(&p.ty));
            collect_arg_borrowed_places(
                mir, func, arg, mode, is_slot, flow_info, borrows, &mut found,
            );
        } else {
            collect_operand_existing_borrows(mir, arg, borrows, &mut found);
        }
    }
    found
}

fn summary_origin_borrowed_places(
    mir: &MirModule,
    func: &MirFn,
    orig: &Origin,
    args: &[Operand],
    param_modes: &[ParamMode],
    flow_info: Option<&FlowInfo>,
    borrows: &HashMap<MirLocalId, Vec<Place>>,
) -> Vec<Place> {
    let mut out = Vec::new();
    for &src in &orig.sources {
        let (j, is_slot) = match src {
            OriginSource::Param(j) | OriginSource::Held(j) => (j, false),
            OriginSource::ParamSlot(j) => (j, true),
            _ => continue,
        };
        let Some(arg) = args.get(j) else { continue };
        let mode = param_modes.get(j).copied().unwrap_or(ParamMode::Read);
        if mode != ParamMode::Own && (orig.is_view || is_slot) {
            collect_arg_borrowed_places(
                mir, func, arg, mode, is_slot, flow_info, borrows, &mut out,
            );
        } else {
            collect_operand_existing_borrows(mir, arg, borrows, &mut out);
        }
    }
    out
}

impl<'a> ViewTracker<'a> {
    pub(super) fn new(
        mir: &'a MirModule,
        func: &'a MirFn,
        summaries: &'a [FnEscapeSummary],
        flow_info: Option<&'a FlowInfo>,
        place_borrows: &'a HashMap<MirLocalId, Vec<Place>>,
    ) -> Option<Self> {
        let info = flow_info?;
        let writes_through_ptr = func.blocks.iter().flat_map(|bb| &bb.stmts).any(|stmt| {
            stmt_borrow_writes(mir, func, stmt, summaries, flow_info, place_borrows)
                .iter()
                .any(|w| {
                    !info
                        .pointees_written(mir, &w.place, w.is_call_arg)
                        .is_empty()
                })
        });
        if !writes_through_ptr {
            return None;
        }
        let all_locals = (0..func.locals.len()).map(MirLocalId).collect();
        Some(Self {
            mir,
            func,
            summaries,
            flow_info,
            place_borrows,
            loan_roots: collect_mut_loan_roots(func),
            live_before: compute_view_holder_liveness(mir, func, &all_locals),
        })
    }

    fn views_made(
        &self,
        stmt: &MirStmt,
        borrows: &HashMap<MirLocalId, Vec<Place>>,
    ) -> Vec<(MirLocalId, MirLocalId)> {
        let mut made = Vec::new();
        if let MirStmt::LoanStart { holder, target, .. } = stmt {
            made.extend(base_local(target).map(|viewed| (*holder, viewed)));
        }
        for write in stmt_borrow_writes(
            self.mir,
            self.func,
            stmt,
            self.summaries,
            self.flow_info,
            borrows,
        ) {
            for holder in write.holders(self.mir, self.func, self.flow_info, &self.loan_roots) {
                let viewed = write.borrowed.iter().filter_map(base_local);
                made.extend(viewed.map(|v| (holder, v)));
            }
        }
        made
    }

    pub(super) fn record(&self, state: &mut FlowState, stmt: &MirStmt) {
        let mut borrows_now: HashMap<MirLocalId, Vec<Place>> = HashMap::new();
        for (holder, places) in self.place_borrows {
            let held: Vec<Place> = places
                .iter()
                .filter(|p| base_local(p).is_none_or(|v| state.views.contains(&(*holder, v))))
                .cloned()
                .collect();
            if !held.is_empty() {
                borrows_now.insert(*holder, held);
            }
        }
        state.views.extend(self.views_made(stmt, &borrows_now));
    }

    pub(super) fn forget_unreachable(&self, state: &mut FlowState, bb: BlockId, stmt_idx: usize) {
        let mut reachable = self.live_before[bb.0][stmt_idx].clone();
        reachable.extend(state.loans.values().map(|loan| loan.holder));
        loop {
            let before = reachable.len();
            for (holder, viewed) in &state.views {
                if reachable.contains(holder) {
                    reachable.insert(*viewed);
                }
            }
            if reachable.len() == before {
                break;
            }
        }
        state
            .views
            .retain(|(holder, viewed)| holder == viewed || reachable.contains(holder));
    }
}

pub(super) fn views_never_tracked(
    tracker: Option<&ViewTracker<'_>>,
    func: &MirFn,
    place_borrows: &HashMap<MirLocalId, Vec<Place>>,
) -> BTreeSet<(MirLocalId, MirLocalId)> {
    let mut untracked: BTreeSet<MirLocalId> = place_borrows
        .values()
        .flatten()
        .filter_map(base_local)
        .collect();
    if let Some(tracker) = tracker {
        let nothing_borrowed = HashMap::new();
        for stmt in func.blocks.iter().flat_map(|bb| &bb.stmts) {
            for (_, viewed) in tracker.views_made(stmt, &nothing_borrowed) {
                untracked.remove(&viewed);
            }
        }
    }
    untracked.into_iter().map(|id| (id, id)).collect()
}

pub(super) fn base_local(place: &Place) -> Option<MirLocalId> {
    match place.base {
        PlaceBase::Local(id) | PlaceBase::Deref(id) => Some(id),
        PlaceBase::Global(_) => None,
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn collect_synthetic_view_loans(
    mir: &MirModule,
    func: &MirFn,
    summaries: &[FnEscapeSummary],
    flow_info: Option<&FlowInfo>,
    borrows: &HashMap<MirLocalId, Vec<Place>>,
    mut_borrows: &HashMap<MirLocalId, Vec<Place>>,
) -> (SyntheticLoanMap, HashSet<MirLocalId>) {
    let loan_roots = collect_mut_loan_roots(func);
    let mut max_loan_id = 0u32;
    let mut existing_pairs: HashMap<MirLocalId, Vec<Place>> = HashMap::new();
    let mut assign_counts = vec![0usize; func.locals.len()];
    let mut other_writes = vec![0usize; func.locals.len()];
    for bb in &func.blocks {
        for stmt in &bb.stmts {
            match stmt {
                MirStmt::LoanStart {
                    loan_id,
                    holder,
                    target,
                    ..
                } => {
                    max_loan_id = max_loan_id.max(*loan_id);
                    push_unique_place(existing_pairs.entry(*holder).or_default(), target.clone());
                }
                MirStmt::Assign { place, rvalue, .. } => {
                    if place.projections.is_empty()
                        && let PlaceBase::Local(dst) = place.base
                        && let Some(c) = assign_counts.get_mut(dst.0)
                    {
                        *c += 1;
                    }
                    if let Rvalue::Replace { place: lp, .. } = rvalue.as_ref()
                        && let PlaceBase::Local(dst) = lp.base
                        && let Some(c) = other_writes.get_mut(dst.0)
                    {
                        *c += 1;
                    }
                }
                MirStmt::Call {
                    dest: Some(place), ..
                }
                | MirStmt::CallIndirect {
                    dest: Some(place), ..
                } if place.projections.is_empty()
                    && let PlaceBase::Local(dst) = place.base =>
                {
                    if let Some(c) = other_writes.get_mut(dst.0) {
                        *c += 1;
                    }
                }
                _ => {}
            }
        }
    }
    let mut next_id = max_loan_id.saturating_add(1);
    let mut map: SyntheticLoanMap = HashMap::new();
    let mut extra_tracked: HashSet<MirLocalId> = HashSet::new();

    for (bb_idx, bb) in func.blocks.iter().enumerate() {
        for (stmt_idx, stmt) in bb.stmts.iter().enumerate() {
            let mut pairs = Vec::new();
            for write in stmt_borrow_writes(mir, func, stmt, summaries, flow_info, borrows) {
                for holder in write.holders(mir, func, flow_info, &loan_roots) {
                    pairs.extend(write.borrowed.iter().map(|p| (holder, p.clone())));
                }
            }
            let mut entries = Vec::new();
            for (holder, mut target) in pairs {
                let is_mut = mut_borrows
                    .get(&holder)
                    .is_some_and(|ms| ms.contains(&target))
                    || is_mut_view_holder(func, holder);
                let mut rule_target = None;
                if is_element_place(&target)
                    && (assign_counts.get(holder.0).copied().unwrap_or(0) > 1
                        || borrows.get(&holder).is_some_and(|ps| ps.len() > 1))
                {
                    rule_target = Some(target.clone());
                    target = widen_element_place(&target);
                }
                let written_again = assign_counts.get(holder.0).copied().unwrap_or(0)
                    + other_writes.get(holder.0).copied().unwrap_or(0)
                    > 1;
                let already_loaned = !written_again
                    && existing_pairs
                        .get(&holder)
                        .is_some_and(|ps| ps.contains(&target));
                if (func.locals[holder.0].is_temp
                    && !mir.drop_runs_user_code(&func.locals[holder.0].ty))
                    || same_base(target.base, PlaceBase::Local(holder))
                    || already_loaned
                {
                    continue;
                }
                if !entries.iter().any(
                    |&(_, h, ref t, ref rt, _): &(u32, MirLocalId, Place, Option<Place>, bool)| {
                        h == holder && t == &target && rt == &rule_target
                    },
                ) {
                    let id = next_id;
                    next_id = next_id.saturating_add(1);
                    extra_tracked.insert(holder);
                    entries.push((id, holder, target, rule_target, is_mut));
                }
            }
            if !entries.is_empty() {
                map.insert((BlockId(bb_idx), stmt_idx), entries);
            }
        }
    }
    (map, extra_tracked)
}

fn is_mut_view_holder(func: &MirFn, holder: MirLocalId) -> bool {
    let Some(local) = func.locals.get(holder.0) else {
        return false;
    };
    if !local.is_mut {
        return false;
    }
    match &local.ty {
        MirType::View { .. } => true,
        MirType::Option(inner) => matches!(inner.as_ref(), MirType::View { .. }),
        _ => false,
    }
}

pub(super) fn insert_synthetic_loans(
    func: &MirFn,
    synthetic_loans: &SyntheticLoanMap,
    slice_origins: &HashMap<MirLocalId, Vec<SliceOrigin>>,
    pos: Pos,
    span: Span,
    line: u32,
    state: &mut FlowState,
) {
    let Some(entries) = synthetic_loans.get(&(pos.bb, pos.stmt_idx)) else {
        return;
    };
    let _ = func;
    for (loan_id, holder, target, rule_target, is_mut) in entries {
        let dup = state.loans.values().any(|l| {
            l.kind == LoanKind::View
                && l.holder == *holder
                && l.target == *target
                && l.rule_target == *rule_target
        });
        if !dup {
            state.loans.insert(
                *loan_id,
                ActiveLoan {
                    loan_id: *loan_id,
                    holder: *holder,
                    target: target.clone(),
                    rule_target: rule_target.clone(),
                    mutable: *is_mut,
                    kind: LoanKind::View,
                    slice_range: holder_slice_range_for_target(slice_origins, *holder, target),
                    start_pos: pos,
                    span,
                    line,
                },
            );
        }
    }
}

fn collect_operand_existing_borrows(
    mir: &MirModule,
    op: &Operand,
    borrows: &HashMap<MirLocalId, Vec<Place>>,
    out: &mut Vec<Place>,
) {
    if let Some(p) = operand_place(op) {
        collect_place_existing_borrows(mir, p, borrows, out);
    }
}

pub(super) fn collect_place_existing_borrows(
    mir: &MirModule,
    p: &Place,
    borrows: &HashMap<MirLocalId, Vec<Place>>,
    out: &mut Vec<Place>,
) {
    if !p.projections.is_empty() && owns_nothing(mir, &p.ty) {
        return;
    }
    if let PlaceBase::Local(id) | PlaceBase::Deref(id) = p.base
        && let Some(sources) = borrows.get(&id)
    {
        for s in sources {
            push_unique_place(out, s.clone());
        }
    }
}

fn push_unique_place(vec: &mut Vec<Place>, place: Place) -> bool {
    if vec.contains(&place) {
        false
    } else {
        vec.push(place);
        true
    }
}

pub(super) fn expand_place_borrows(
    mir: &MirModule,
    place: &Place,
    borrows: &HashMap<MirLocalId, Vec<Place>>,
    out: &mut Vec<Place>,
) {
    if place.projections.is_empty()
        && let PlaceBase::Local(id) | PlaceBase::Deref(id) = place.base
        && let Some(sources) = borrows.get(&id)
    {
        for s in sources {
            push_unique_place(out, s.clone());
        }
        if type_always_owns_storage(mir, &place.ty) {
            push_unique_place(out, place.clone());
        }
        return;
    }
    push_unique_place(out, place.clone());
}

#[allow(clippy::too_many_arguments)]
fn collect_arg_borrowed_places(
    mir: &MirModule,
    func: &MirFn,
    arg: &Operand,
    mode: ParamMode,
    is_slot: bool,
    flow_info: Option<&FlowInfo>,
    borrows: &HashMap<MirLocalId, Vec<Place>>,
    out: &mut Vec<Place>,
) {
    if let Some(p) = operand_place(arg) {
        collect_place_existing_borrows(mir, p, borrows, out);
        let may_own = flow_info.map_or_else(
            || {
                let base_ty = match &p.ty {
                    MirType::Ptr(inner) => inner.as_ref(),
                    other => other,
                };
                matches!(
                    base_ty,
                    MirType::Array { .. } | MirType::List { .. } | MirType::String
                )
            },
            |info| place_may_own(mir, func, p, info),
        );
        let is_alloc_value = matches!(strip_ptr(&p.ty), MirType::Cap(CapKind::Alloc));
        if is_slot || mode == ParamMode::Mut || (may_own && !is_alloc_value) {
            push_unique_place(out, p.clone());
        }
    }
}

fn collect_string_view_borrows(
    mir: &MirModule,
    func: &MirFn,
    place: &Place,
    flow_info: Option<&FlowInfo>,
    borrows: &HashMap<MirLocalId, Vec<Place>>,
    out: &mut Vec<Place>,
) {
    collect_place_existing_borrows(mir, place, borrows, out);
    let source = behind_local_ptr(func, place);
    let may_own = match (&source, flow_info) {
        (Some(source), Some(info)) => place_may_own(mir, func, source, info),
        (None, Some(info)) => {
            is_behind_local_ptr(func, place) || place_may_own(mir, func, place, info)
        }
        (_, None) => true,
    };
    if may_own {
        push_unique_place(out, place.clone());
    }
}

fn collect_read_string_borrows(
    mir: &MirModule,
    func: &MirFn,
    place: &Place,
    flow_info: Option<&FlowInfo>,
    borrows: &HashMap<MirLocalId, Vec<Place>>,
    out: &mut Vec<Place>,
) {
    collect_string_view_borrows(mir, func, place, flow_info, borrows, out);
    let mut_direct = !place_traverses_view(func, place)
        && match place.base {
            PlaceBase::Local(id) | PlaceBase::Deref(id) => {
                let loc = &func.locals[id.0];
                loc.is_mut || loc.mode == ParamMode::Mut
            }
            PlaceBase::Global(_) => true,
        };
    if mut_direct {
        push_unique_place(out, place.clone());
    }
}

fn collect_use_place_borrows(
    mir: &MirModule,
    p: &Place,
    dest_ty: &MirType,
    borrows: &HashMap<MirLocalId, Vec<Place>>,
    out: &mut Vec<Place>,
) {
    let is_view_copy = mir.is_view_type(dest_ty) || mir.is_view_type(&p.ty);
    let has_raw = type_contains_raw_ptr(mir, dest_ty);
    if !p.projections.is_empty() {
        if is_view_copy || !owns_nothing(mir, dest_ty) {
            collect_place_existing_borrows(mir, p, borrows, &mut *out);
        }
        if matches!(dest_ty, MirType::Ptr(_)) || mir.contains_mut_ptr(dest_ty) || has_raw {
            push_unique_place(out, p.clone());
        }
    } else if is_view_copy || matches!(dest_ty, MirType::Ptr(_)) || has_raw {
        expand_place_borrows(mir, p, borrows, out);
    } else if !owns_nothing(mir, dest_ty) {
        collect_place_existing_borrows(mir, p, borrows, out);
    }
}

pub(super) fn is_behind_local_ptr(func: &MirFn, place: &Place) -> bool {
    matches!(place.base, PlaceBase::Deref(id)
        if !func.locals[id.0].is_param && matches!(func.locals[id.0].ty, MirType::Ptr(_)))
}

fn behind_local_ptr(func: &MirFn, place: &Place) -> Option<Place> {
    let PlaceBase::Deref(ptr) = place.base else {
        return None;
    };
    if !is_behind_local_ptr(func, place) {
        return None;
    }
    let mut pointed_at = None;
    for stmt in func.blocks.iter().flat_map(|bb| &bb.stmts) {
        match stmt {
            MirStmt::Assign { place, rvalue, .. } if place.base == PlaceBase::Local(ptr) => {
                match rvalue.as_ref() {
                    Rvalue::Use(Operand::AddrOf(target))
                        if place.projections.is_empty()
                            && pointed_at.is_none()
                            && !matches!(target.base, PlaceBase::Global(_)) =>
                    {
                        pointed_at = Some(target);
                    }
                    _ => return None,
                }
            }
            MirStmt::Call {
                dest: Some(dest), ..
            }
            | MirStmt::CallIndirect {
                dest: Some(dest), ..
            }
            | MirStmt::ConceptCall {
                dest: Some(dest), ..
            } if dest.base == PlaceBase::Local(ptr) => {
                return None;
            }
            _ => {}
        }
    }
    let mut whole = pointed_at?.clone();
    whole.projections.extend_from_slice(&place.projections);
    whole.ty = place.ty.clone();
    Some(whole)
}

fn rvalue_borrowed_places(
    mir: &MirModule,
    func: &MirFn,
    rv: &Rvalue,
    dest_ty: &MirType,
    summaries: &[FnEscapeSummary],
    flow_info: Option<&FlowInfo>,
    borrows: &HashMap<MirLocalId, Vec<Place>>,
) -> Vec<Place> {
    let mut out = Vec::new();
    match rv {
        Rvalue::Slice {
            place,
            container: IndexContainer::String,
            ..
        } => {
            collect_string_view_borrows(mir, func, place, flow_info, borrows, &mut out);
        }
        Rvalue::ReadString(place) => {
            collect_read_string_borrows(mir, func, place, flow_info, borrows, &mut out);
        }
        Rvalue::ListToView { place, .. } if place.ty == MirType::String => {
            collect_string_view_borrows(mir, func, place, flow_info, borrows, &mut out);
        }
        Rvalue::Slice {
            place,
            container: IndexContainer::View,
            ..
        } => {
            expand_place_borrows(mir, place, borrows, &mut out);
            if !place.projections.is_empty() {
                collect_place_existing_borrows(mir, place, borrows, &mut out);
            }
        }
        Rvalue::ListToView { place, .. }
        | Rvalue::ArrayToView { place, .. }
        | Rvalue::Slice { place, .. } => {
            collect_place_existing_borrows(mir, place, borrows, &mut out);
            push_unique_place(&mut out, place.clone());
        }
        Rvalue::ViewAddrOf { place, .. } => {
            if let PlaceBase::Local(id) | PlaceBase::Deref(id) = place.base
                && let Some(sources) = borrows.get(&id)
            {
                for s in sources {
                    push_unique_place(&mut out, s.clone());
                }
            }
            push_unique_place(&mut out, place.clone());
        }
        Rvalue::OptionSome(op) | Rvalue::ResultOk(Some(op)) | Rvalue::ResultErr(op) => {
            collect_operand_existing_borrows(mir, op, borrows, &mut out);
        }
        Rvalue::StructLit { fields, .. } => {
            for (_, op) in fields {
                collect_operand_existing_borrows(mir, op, borrows, &mut out);
            }
            if out.len() > 1 {
                for p in &mut out {
                    if is_element_place(p) {
                        *p = widen_element_place(p);
                    }
                }
            }
        }
        Rvalue::ListLit { elems, .. }
        | Rvalue::ArrayLit { elems, .. }
        | Rvalue::EnumLit { args: elems, .. } => {
            for op in elems {
                collect_operand_existing_borrows(mir, op, borrows, &mut out);
            }
        }
        Rvalue::ReadPayload { place, .. } if !owns_nothing(mir, dest_ty) => {
            collect_place_existing_borrows(mir, place, borrows, &mut out);
            if mir.contains_mut_ptr(dest_ty) {
                push_unique_place(&mut out, place.clone());
            }
        }
        Rvalue::AddrOfPayload { place, .. } if !owns_nothing(mir, dest_ty) => {
            collect_place_existing_borrows(mir, place, borrows, &mut out);
        }
        Rvalue::ListPop { place, .. } | Rvalue::Replace { place, .. }
            if !owns_nothing(mir, dest_ty) =>
        {
            let source = behind_local_ptr(func, place);
            let source = source.as_ref().unwrap_or(place);
            collect_place_existing_borrows(mir, source, borrows, &mut out);
        }
        Rvalue::MakeClosure {
            is_own: false,
            captures,
            ..
        } => {
            for c in captures {
                expand_place_borrows(mir, &c.outer_place, borrows, &mut out);
            }
        }
        Rvalue::ListClone { place, .. }
        | Rvalue::ListTryClone { place, .. }
        | Rvalue::ValueClone { place, .. }
        | Rvalue::ValueTryClone { place, .. }
        | Rvalue::CloneIn { place, .. }
        | Rvalue::TryCloneIn { place, .. } => {
            let cloned_ty = match rv {
                Rvalue::ValueClone { ty, .. }
                | Rvalue::ValueTryClone { ty, .. }
                | Rvalue::CloneIn { ty, .. }
                | Rvalue::TryCloneIn { ty, .. } => ty,
                _ => &place.ty,
            };
            for ty in [&place.ty, cloned_ty] {
                if crate::views::clone_keeps_original(mir, summaries, ty) {
                    collect_place_existing_borrows(mir, place, borrows, &mut out);
                }
                for returned in crate::views::custom_clone_origins(mir, summaries, ty) {
                    for p in summary_origin_borrowed_places(
                        mir,
                        func,
                        returned,
                        &[Operand::Copy(place.clone())],
                        &[ParamMode::Read],
                        flow_info,
                        borrows,
                    ) {
                        push_unique_place(&mut out, p);
                    }
                }
            }
        }
        Rvalue::StdIntrinsic {
            kind: denim_mir::StdIntrinsic::BytesToStr,
            args,
            ..
        } => {
            for op in args {
                collect_operand_existing_borrows(mir, op, borrows, &mut out);
            }
        }
        Rvalue::StdIntrinsic {
            kind: denim_mir::StdIntrinsic::AllocThrough,
            args,
            ..
        } => {
            if let Some(op) = args.first() {
                collect_operand_existing_borrows(mir, op, borrows, &mut out);
                if let Operand::Copy(p) | Operand::Move(p) = op {
                    push_unique_place(&mut out, p.clone());
                }
            }
        }
        Rvalue::PtrCast { operand, from, to } if !is_number_cast(from, to) => {
            collect_operand_existing_borrows(mir, operand, borrows, &mut out);
            if let Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) = operand
                && matches!(
                    strip_ptr(&p.ty),
                    MirType::List { .. } | MirType::String | MirType::Array { .. }
                )
            {
                push_unique_place(&mut out, p.clone());
            }
        }
        Rvalue::Binary { lhs, rhs, .. } if type_contains_raw_ptr(mir, dest_ty) => {
            collect_operand_existing_borrows(mir, lhs, borrows, &mut out);
            collect_operand_existing_borrows(mir, rhs, borrows, &mut out);
        }
        Rvalue::RawRead { ptr, .. } | Rvalue::RawSlice { ptr, .. } => {
            collect_operand_existing_borrows(mir, ptr, borrows, &mut out);
        }
        Rvalue::Use(Operand::AddrOf(p)) => {
            collect_place_existing_borrows(mir, p, borrows, &mut out);
            push_unique_place(&mut out, p.clone());
        }
        Rvalue::Use(Operand::Move(p))
            if p.projections.is_empty() && mir.drop_runs_user_code(&p.ty) =>
        {
            collect_place_existing_borrows(mir, p, borrows, &mut out);
        }
        Rvalue::Use(Operand::Copy(p) | Operand::Move(p)) => {
            collect_use_place_borrows(mir, p, dest_ty, borrows, &mut out);
            if flow_info.is_some_and(|info| info.counts_unowned_text)
                && matches!(rv, Rvalue::Use(Operand::Copy(_)))
                && !mir.is_copy_type(dest_ty)
            {
                push_unique_place(&mut out, p.clone());
            }
        }
        _ => {}
    }
    out
}

pub(super) fn write_reaches_borrowed(mir: &MirModule, func: &MirFn, place: &Place) -> bool {
    place_traverses_view(func, place)
        || matches!(
            place.base,
            PlaceBase::Local(id) | PlaceBase::Deref(id)
                if mir.is_view_type(strip_ptr(&func.locals[id.0].ty))
        )
}

fn rvalue_mut_borrowed_places(
    mir: &MirModule,
    func: &MirFn,
    rv: &Rvalue,
    dest_ty: &MirType,
    borrows: &HashMap<MirLocalId, Vec<Place>>,
    mut_borrows: &HashMap<MirLocalId, Vec<Place>>,
) -> Vec<Place> {
    let mut out = Vec::new();
    match rv {
        Rvalue::ViewAddrOf {
            place,
            mutable: true,
        } => {
            let writable = if write_reaches_borrowed(mir, func, place) {
                borrows
            } else {
                mut_borrows
            };
            if let PlaceBase::Local(id) | PlaceBase::Deref(id) = place.base
                && let Some(sources) = writable.get(&id)
            {
                for s in sources {
                    push_unique_place(&mut out, s.clone());
                }
            }
            push_unique_place(&mut out, place.clone());
        }
        Rvalue::ReadPayload { place, .. }
            if mir.contains_mut_ptr(dest_ty) || type_contains_raw_mut_ptr(mir, dest_ty) =>
        {
            collect_place_existing_borrows(mir, place, mut_borrows, &mut out);
            collect_place_existing_borrows(mir, place, borrows, &mut out);
            push_unique_place(&mut out, place.clone());
        }
        Rvalue::OptionSome(op) | Rvalue::ResultOk(Some(op)) | Rvalue::ResultErr(op) => {
            collect_operand_existing_borrows(mir, op, mut_borrows, &mut out);
        }
        Rvalue::StructLit { fields, .. } => {
            for (_, op) in fields {
                collect_operand_existing_borrows(mir, op, mut_borrows, &mut out);
            }
        }
        Rvalue::ListLit { elems, .. }
        | Rvalue::ArrayLit { elems, .. }
        | Rvalue::EnumLit { args: elems, .. } => {
            for op in elems {
                collect_operand_existing_borrows(mir, op, mut_borrows, &mut out);
            }
        }
        Rvalue::MakeClosure {
            is_own: false,
            captures,
            ..
        } => {
            for c in captures {
                if c.mutated {
                    collect_place_existing_borrows(mir, &c.outer_place, borrows, &mut out);
                    push_unique_place(&mut out, c.outer_place.clone());
                } else {
                    collect_place_existing_borrows(mir, &c.outer_place, mut_borrows, &mut out);
                }
            }
        }
        Rvalue::PtrCast { operand, from, to }
            if type_contains_raw_mut_ptr(mir, dest_ty) && !is_number_cast(from, to) =>
        {
            collect_operand_existing_borrows(mir, operand, mut_borrows, &mut out);
        }
        Rvalue::Binary { lhs, rhs, .. } if type_contains_raw_mut_ptr(mir, dest_ty) => {
            collect_operand_existing_borrows(mir, lhs, mut_borrows, &mut out);
            collect_operand_existing_borrows(mir, rhs, mut_borrows, &mut out);
        }
        Rvalue::RawRead { ptr, .. }
            if mir.contains_mut_ptr(dest_ty) || type_contains_raw_mut_ptr(mir, dest_ty) =>
        {
            collect_operand_existing_borrows(mir, ptr, mut_borrows, &mut out);
        }
        Rvalue::Use(op)
            if mir.contains_mut_ptr(dest_ty) || type_contains_raw_mut_ptr(mir, dest_ty) =>
        {
            collect_operand_existing_borrows(mir, op, mut_borrows, &mut out);
            if let Operand::Copy(p) | Operand::Move(p) = op
                && !p.projections.is_empty()
            {
                push_unique_place(&mut out, p.clone());
            }
        }
        _ => {}
    }
    out
}

/// The type of an argument that is a raw pointer or an `Alloc` passed by value.
fn raw_memory_arg<'a>(
    args: &'a [Operand],
    param_modes: &[ParamMode],
    access: &Access,
) -> Option<&'a MirType> {
    if param_modes.get(access.arg_idx) == Some(&ParamMode::Mut) {
        return None;
    }
    match args.get(access.arg_idx) {
        Some(Operand::Copy(p) | Operand::Move(p)) => matches!(
            p.ty,
            MirType::RawPtr(_) | MirType::RawMutPtr(_) | MirType::Cap(CapKind::Alloc)
        )
        .then_some(&p.ty),
        _ => None,
    }
}

fn both_raw_memory_values(
    mir: &MirModule,
    args: &[Operand],
    param_modes: &[ParamMode],
    a: &Access,
    b: &Access,
) -> bool {
    let (Some(first), Some(second)) = (
        raw_memory_arg(args, param_modes, a),
        raw_memory_arg(args, param_modes, b),
    ) else {
        return false;
    };
    let (pointee, other) = match (first, second) {
        (MirType::RawPtr(inner) | MirType::RawMutPtr(inner), other)
        | (other, MirType::RawPtr(inner) | MirType::RawMutPtr(inner)) => (inner, other),
        _ => return false,
    };
    if !matches!(other, MirType::Cap(CapKind::Alloc)) {
        return true;
    }
    [a, b].iter().all(|access| {
        !holds_type(
            mir,
            pointee,
            strip_ptr(&access.place.ty),
            &mut HashSet::new(),
        )
    })
}

/// Whether a value of type `ty` is, holds or points at a value of type `wanted`.
pub(super) fn holds_type(
    mir: &MirModule,
    ty: &MirType,
    wanted: &MirType,
    seen: &mut HashSet<MirType>,
) -> bool {
    if ty == wanted {
        return true;
    }
    if !seen.insert(ty.clone()) {
        return false;
    }
    let parts: Vec<&MirType> = match ty {
        MirType::Ptr(inner)
        | MirType::RawPtr(inner)
        | MirType::RawMutPtr(inner)
        | MirType::Array { elem: inner, .. }
        | MirType::List { elem: inner }
        | MirType::Option(inner)
        | MirType::Ref { inner }
        | MirType::Weak { inner }
        | MirType::Lock { inner } => vec![inner],
        MirType::Result { ok, err } => vec![ok, err],
        MirType::Struct(id) => mir
            .structs
            .get(id.0)
            .map_or_else(Vec::new, |s| s.fields.iter().map(|f| &f.ty).collect()),
        MirType::Enum(id) => mir.enums.get(id.0).map_or_else(Vec::new, |e| {
            e.variants
                .iter()
                .flat_map(|v| v.fields.iter().map(|f| &f.ty))
                .collect()
        }),
        _ => Vec::new(),
    };
    parts
        .into_iter()
        .any(|part| holds_type(mir, part, wanted, seen))
}

pub(super) fn check_aggregate_aliasing(
    ctx: &mut VerifyCtx<'_>,
    rvalue: &Rvalue,
    span: Span,
    line: u32,
) {
    let ops: Vec<Operand> = match rvalue {
        Rvalue::StructLit { fields, .. } => fields.iter().map(|(_, op)| op.clone()).collect(),
        Rvalue::EnumLit { args, .. }
        | Rvalue::ArrayLit { elems: args, .. }
        | Rvalue::ListLit { elems: args, .. } => args.clone(),
        _ => return,
    };
    if ops.len() < 2 {
        return;
    }
    let accesses = collect_call_accesses(ctx, &ops, &[], &[], span, line);
    for i in 0..accesses.len() {
        for j in (i + 1)..accesses.len() {
            if accesses[i].arg_idx != accesses[j].arg_idx
                && (accesses[i].is_write || accesses[j].is_write)
                && !both_raw_memory_values(ctx.mir, &ops, &[], &accesses[i], &accesses[j])
            {
                check_pair_conflict(ctx, &accesses[i], &accesses[j]);
            }
        }
    }
    check_call_move_conflicts(ctx, &ops, &[], &accesses, "value", span, line);
}

#[allow(clippy::too_many_arguments)]
pub(super) fn check_call_aliasing_and_uses(
    ctx: &mut VerifyCtx<'_>,
    args: &[Operand],
    arg_spans: &[Span],
    param_modes: &[ParamMode],
    pos: Pos,
    span: Span,
    line: u32,
) {
    let accesses = collect_call_accesses(ctx, args, arg_spans, param_modes, span, line);
    for i in 0..accesses.len() {
        for j in (i + 1)..accesses.len() {
            if accesses[i].arg_idx != accesses[j].arg_idx
                && (accesses[i].is_write || accesses[j].is_write)
                && !both_raw_memory_values(ctx.mir, args, param_modes, &accesses[i], &accesses[j])
            {
                check_pair_conflict(ctx, &accesses[i], &accesses[j]);
            }
        }
    }
    check_call_move_conflicts(ctx, args, arg_spans, &accesses, "call", span, line);
    for (idx, arg) in args.iter().enumerate() {
        let mode = param_modes.get(idx).copied().unwrap_or(ParamMode::Read);
        if mode == ParamMode::Mut || matches!(arg, Operand::AddrOf(_)) {
            if let Some(p) = operand_place(arg) {
                check_place_access(ctx, p, true, pos, span, line);
            }
        } else {
            check_operand_use(ctx, arg, pos, span, line);
        }
    }
}
/// Rejects moving a local in the same call where another argument borrows or accesses it (in either order), while leaving
// double-moves (f(own x, own x)) to report_moved_twice_in_call.
/// Rejects moving a local in the same call where another argument borrows or accesses it
/// (in either order), while leaving double moves (`f(own x, own x)`) to
/// `report_moved_twice_in_call`.
fn check_call_move_conflicts(
    ctx: &mut VerifyCtx<'_>,
    args: &[Operand],
    arg_spans: &[Span],
    accesses: &[Access],
    used_in: &str,
    fallback_span: Span,
    line: u32,
) {
    for (move_idx, arg) in args.iter().enumerate() {
        let Operand::Move(p) = arg else {
            continue;
        };
        if ctx.mir.is_copy_type(&p.ty) {
            continue;
        }
        let Some(move_path) = MovePath::from_field_move_place(p) else {
            continue;
        };
        if ctx.func.locals[move_path.local.0].is_temp {
            continue;
        }
        let conflicts = accesses.iter().any(|acc| {
            if acc.arg_idx == move_idx {
                return false;
            }
            let Some(acc_path) = MovePath::from_place_prefix(&acc.place) else {
                return false;
            };
            if !move_path.overlaps(&acc_path) {
                return false;
            }
            let other_is_move = matches!(
                args.get(acc.arg_idx),
                Some(Operand::Move(mp))
                    if MovePath::from_field_move_place(mp)
                        .is_some_and(|omp| move_path.overlaps(&omp))
            );
            !other_is_move
        });
        if conflicts {
            let name = move_path_display(ctx.mir, ctx.func, &move_path);
            let move_span = arg_spans
                .get(move_idx)
                .copied()
                .filter(|s| s.end > s.start)
                .unwrap_or(fallback_span);
            let err = CheckError::new(
                format!("`{name}` is moved and also used in this {used_in}"),
                move_span,
            )
            .with_fix(format!("call `{name}.clone()` before moving `{name}`"));
            push_unique(
                ctx.errors,
                ctx.reported,
                line,
                format!("use_after_move_{name}"),
                err,
            );
        }
    }
}

fn collect_call_accesses(
    ctx: &VerifyCtx<'_>,
    args: &[Operand],
    arg_spans: &[Span],
    param_modes: &[ParamMode],
    fallback_span: Span,
    line: u32,
) -> Vec<Access> {
    let mut accesses: Vec<Access> = Vec::new();
    for (idx, arg) in args.iter().enumerate() {
        let mode = param_modes.get(idx).copied().unwrap_or(ParamMode::Read);
        let arg_span = arg_spans
            .get(idx)
            .copied()
            .filter(|s| s.end > s.start)
            .unwrap_or(fallback_span);
        let Some(p) = operand_place(arg) else {
            continue;
        };
        let base_arg_ty = match &p.ty {
            MirType::Ptr(inner) => inner.as_ref(),
            other => other,
        };
        let has_mut_ptr = ctx.mir.contains_mut_ptr(base_arg_ty);
        let mut_arg = mode == ParamMode::Mut || matches!(arg, Operand::AddrOf(_));
        let is_write = mut_arg || has_mut_ptr;
        accesses.push(Access {
            arg_idx: idx,
            place: p.clone(),
            is_write,
            slice_range: None,
            span: arg_span,
            line,
            mut_arg,
            borrowed: false,
        });
        if (p.projections.is_empty() || !owns_nothing(ctx.mir, &p.ty))
            && let PlaceBase::Local(id) | PlaceBase::Deref(id) = p.base
        {
            let mut active: Vec<&crate::ownership::ActiveLoan> = ctx
                .state
                .loans
                .values()
                .filter(|loan| loan.holder == id)
                .collect();
            if !active.is_empty() {
                active.sort_by_key(|loan| loan.loan_id);
                let view_write = is_write && is_view_or_opt_view(&p.ty);
                for loan in active {
                    let bp_is_write = view_write || (loan.mutable && (is_write || has_mut_ptr));
                    let slice_range = loan.slice_range.clone().or_else(|| {
                        holder_slice_range_for_target(ctx.slice_origins, id, &loan.target)
                    });
                    accesses.push(Access {
                        arg_idx: idx,
                        place: loan.target.clone(),
                        is_write: bp_is_write,
                        slice_range,
                        span: arg_span,
                        line,
                        mut_arg,
                        borrowed: true,
                    });
                }
            } else if let Some(borrowed) = ctx.place_borrows.get(&id) {
                let mut_targets = ctx.mut_borrowed_places.get(&id);
                let view_write = is_write && is_view_or_opt_view(&p.ty);
                for bp in borrowed {
                    let starts_after_this_call =
                        ctx.borrows_made_here
                            .iter()
                            .any(|(_, holder, target, rule_target, _)| {
                                *holder == id && (target == bp || rule_target.as_ref() == Some(bp))
                            });
                    if starts_after_this_call {
                        continue;
                    }
                    let bp_is_write = view_write
                        || ((is_write || has_mut_ptr)
                            && mut_targets.is_some_and(|ms| ms.iter().any(|m| m == bp)));
                    accesses.push(Access {
                        arg_idx: idx,
                        place: bp.clone(),
                        is_write: bp_is_write,
                        slice_range: holder_slice_range_for_target(ctx.slice_origins, id, bp),
                        span: arg_span,
                        line,
                        mut_arg,
                        borrowed: true,
                    });
                }
            }
        }
        if p.projections.is_empty()
            && let PlaceBase::Local(cid) = p.base
            && let Some(caps) = ctx.closure_mut_captures.get(&cid)
        {
            for cp in caps {
                accesses.push(Access {
                    arg_idx: idx,
                    place: cp.clone(),
                    is_write: true,
                    slice_range: None,
                    span: arg_span,
                    line,
                    mut_arg: false,
                    borrowed: true,
                });
            }
        }
    }
    accesses
}

fn is_view_or_opt_view(ty: &MirType) -> bool {
    match ty {
        MirType::View { .. } => true,
        MirType::Option(inner) => matches!(inner.as_ref(), MirType::View { .. }),
        _ => false,
    }
}

pub(super) fn check_pair_conflict(ctx: &mut VerifyCtx<'_>, a: &Access, b: &Access) {
    if check_ranged_pair_conflict(ctx, a, b) {
        return;
    }
    match places_overlap(ctx.func, &a.place, &b.place) {
        Overlap::Disjoint => {}
        Overlap::Same => {
            let name = place_display(ctx.mir, ctx.func, &a.place);
            if a.is_write && b.is_write && !(a.mut_arg && b.mut_arg) {
                report_borrowed_by_argument(ctx, a, b, &name);
                return;
            }
            let (msg, primary, secondary, primary_label, secondary_label) =
                if a.is_write && b.is_write {
                    (
                        format!("cannot pass `{name}` as `mut` more than once in the same call"),
                        a,
                        b,
                        "first `mut` argument here",
                        "second `mut` argument here",
                    )
                } else if a.is_write {
                    (
                        format!("cannot both read and mutate `{name}` in the same call"),
                        a,
                        b,
                        "mutated here",
                        "also read here",
                    )
                } else {
                    (
                        format!("cannot both read and mutate `{name}` in the same call"),
                        b,
                        a,
                        "mutated here",
                        "also read here",
                    )
                };
            let mut err = CheckError::new(msg, primary.span)
                .with_label(primary_label)
                .with_fix("copy what you need into a local first, or pass two different places");
            if secondary.span != primary.span {
                err = err.with_secondary(secondary.span, secondary_label);
            }
            push_unique(
                ctx.errors,
                ctx.reported,
                primary.line,
                format!("alias_call_{name}"),
                err,
            );
        }
        Overlap::IndexedPair { lhs, rhs } => {
            if operands_statically_equal(ctx.func, &lhs, &rhs) {
                let name = place_display(ctx.mir, ctx.func, &a.place);
                let mut err = CheckError::new(
                    format!("cannot pass the same index of `{name}` twice while mutating"),
                    a.span,
                )
                .with_label("first use of this index")
                .with_fix("pass two different indices");
                if b.span != a.span {
                    err = err.with_secondary(b.span, "same index used here");
                }
                push_unique(
                    ctx.errors,
                    ctx.reported,
                    a.line,
                    format!("alias_call_same_idx_{name}"),
                    err,
                );
            } else {
                push_unique_borrow_check(
                    ctx.chk08_out,
                    MirStmt::Check {
                        kind: CheckKind::BorrowDistinct,
                        span: a.span,
                        line: a.line,
                        fact: Box::new(CheckFact::point_not_equal(lhs, rhs)),
                        proved: false,
                        certified: false,
                        check_id: 0,
                        template_check_idx: None,
                    },
                );
            }
        }
    }
}

fn report_borrowed_by_argument(ctx: &mut VerifyCtx<'_>, a: &Access, b: &Access, name: &str) {
    let (first, second) = if b.borrowed && !a.borrowed {
        (b, a)
    } else {
        (a, b)
    };
    let passed = format!("`{name}` is passed here");
    let borrows = format!("borrows `{name}`");
    let (msg, first_label, second_label) = match (first.borrowed, second.borrowed) {
        (true, true) => (
            format!("two arguments of this call borrow `{name}`, and one may write it"),
            borrows.clone(),
            borrows,
        ),
        (true, false) => (
            format!("`{name}` is passed to this call and also borrowed by another argument"),
            borrows,
            passed,
        ),
        _ => (
            format!("`{name}` is passed twice to this call and may be written through"),
            passed.clone(),
            passed,
        ),
    };
    let mut err = CheckError::new(msg, first.span)
        .with_label(first_label)
        .with_fix("copy what you need into a local first, or pass two different places");
    if second.span != first.span {
        err = err.with_secondary(second.span, second_label);
    }
    let key = format!("alias_call_{name}");
    let pair = format!("alias_args_{}_{}", a.arg_idx, b.arg_idx);
    if ctx.reported.insert((first.line, pair)) {
        push_unique(ctx.errors, ctx.reported, first.line, key, err);
    } else {
        ctx.reported.insert((first.line, key));
    }
}

fn access_container_and_range(a: &Access) -> Option<(Place, SliceRange)> {
    if let Some(r) = &a.slice_range {
        Some((a.place.clone(), r.clone()))
    } else {
        split_trailing_index(&a.place)
    }
}

fn check_ranged_pair_conflict(ctx: &mut VerifyCtx<'_>, a: &Access, b: &Access) -> bool {
    if a.slice_range.is_none() && b.slice_range.is_none() {
        return false;
    }
    let (Some((ca, ra)), Some((cb, rb))) =
        (access_container_and_range(a), access_container_and_range(b))
    else {
        return false;
    };
    if !same_container_place(&ca, &cb) {
        return false;
    }
    match compare_ranges(ctx.func, Some(&ra), Some(&rb)) {
        RangeOverlap::Disjoint => {}
        RangeOverlap::StaticOverlap => {
            let name = place_display(ctx.mir, ctx.func, &ca);
            let mut err = CheckError::new(
                format!("cannot pass overlapping slices of `{name}` while mutating"),
                a.span,
            )
            .with_label("first slice here")
            .with_fix("use non-overlapping ranges");
            if b.span != a.span {
                err = err.with_secondary(b.span, "overlapping slice here");
            }
            push_unique(
                ctx.errors,
                ctx.reported,
                a.line,
                format!("alias_call_overlap_{name}"),
                err,
            );
        }
        RangeOverlap::Dynamic(pair) => {
            let (ra, rb) = *pair;
            push_unique_borrow_check(ctx.chk08_out, disjoint_ranges_check(ra, rb, a.span, a.line));
        }
    }
    true
}

pub(super) fn same_base(a: PlaceBase, b: PlaceBase) -> bool {
    match (a, b) {
        (PlaceBase::Local(x) | PlaceBase::Deref(x), PlaceBase::Local(y) | PlaceBase::Deref(y)) => {
            x == y
        }
        (PlaceBase::Global(x), PlaceBase::Global(y)) => x == y,
        _ => false,
    }
}

pub(super) fn places_overlap(_func: &MirFn, a: &Place, b: &Place) -> Overlap {
    if !same_base(a.base, b.base) {
        return Overlap::Disjoint;
    }
    let min_len = a.projections.len().min(b.projections.len());
    let mut dynamic_pair: Option<(Operand, Operand)> = None;
    for i in 0..min_len {
        match (&a.projections[i], &b.projections[i]) {
            (Projection::Field { field_idx: fa, .. }, Projection::Field { field_idx: fb, .. })
                if fa != fb =>
            {
                return Overlap::Disjoint;
            }
            (Projection::Field { .. }, Projection::Field { .. })
            | (Projection::RefDeref { .. }, Projection::RefDeref { .. })
            | (Projection::PtrDeref { .. }, Projection::PtrDeref { .. }) => {}
            (Projection::Index { index: ia, .. }, Projection::Index { index: ib, .. }) => {
                if let (Operand::ConstInt(ca, _), Operand::ConstInt(cb, _)) = (ia, ib) {
                    if ca != cb {
                        return Overlap::Disjoint;
                    }
                } else if dynamic_pair.is_none() {
                    dynamic_pair = Some((ia.clone(), ib.clone()));
                }
            }
            _ => {
                return match dynamic_pair {
                    Some((lhs, rhs)) => Overlap::IndexedPair { lhs, rhs },
                    None => Overlap::Same,
                };
            }
        }
    }
    match dynamic_pair {
        Some((lhs, rhs)) => Overlap::IndexedPair { lhs, rhs },
        None => Overlap::Same,
    }
}

pub(super) fn operands_statically_equal(func: &MirFn, a: &Operand, b: &Operand) -> bool {
    match (a, b) {
        (Operand::ConstInt(x, _), Operand::ConstInt(y, _)) => x == y,
        (Operand::Copy(pa) | Operand::Move(pa), Operand::Copy(pb) | Operand::Move(pb)) => {
            if pa.base == pb.base && pa.projections.is_empty() && pb.projections.is_empty() {
                return true;
            }
            if let (PlaceBase::Local(la), PlaceBase::Local(lb)) = (pa.base, pb.base)
                && pa.projections.is_empty()
                && pb.projections.is_empty()
            {
                let loc_a = &func.locals[la.0];
                let loc_b = &func.locals[lb.0];
                if let (Some(sa), Some(sb)) = (&loc_a.source_expr, &loc_b.source_expr)
                    && sa == sb
                {
                    let any_mut_named = func
                        .locals
                        .iter()
                        .any(|l| !l.is_temp && l.name == *sa && l.is_mut);
                    return !any_mut_named && !loc_a.is_mut && !loc_b.is_mut;
                }
            }
            false
        }
        _ => false,
    }
}

pub(super) fn operand_place(op: &Operand) -> Option<&Place> {
    match op {
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => Some(p),
        _ => None,
    }
}
