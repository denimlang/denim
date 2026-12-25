//! Refuses a value that would hold a view of text or elements it owns, and text freed while a view of it is used.

use std::collections::HashSet;

use denim_mir::{
    CallGraphEdges, FnId, MirFn, MirLocalId, MirModule, MirStmt, MirType, Operand, ParamMode,
    Place, PlaceBase, Rvalue, Span, Terminator, build_call_graph, compute_sccs,
};

use crate::liveness::{block_successors, compute_view_holder_liveness};
use crate::views::{
    FnEscapeSummary, holds_text, owns_nothing, strip_ptr, type_always_owns_storage,
};
use crate::{CheckError, line_of_offset, push_unique};

use super::borrows::{
    BorrowWrite, base_local, collect_place_existing_borrows, operand_place, stmt_borrow_writes,
};
use super::diag::{exact_stmt_span, place_display, stmt_line};
use super::text_owner::{
    Root, TextFlow, TextOwner, TextSummary, ViewUse, field_of_place, given_locals, held_by, pointee,
};

pub(crate) fn check_self_views(
    source: &str,
    mir: &MirModule,
    summaries: &mut [FnEscapeSummary],
    errors: &mut Vec<CheckError>,
) {
    let sccs = compute_sccs(&build_call_graph(
        &mir.functions,
        CallGraphEdges::CallsAndFnRefs,
    ));
    for scc in sccs {
        for &fid in &scc.members {
            if !mir.functions[fid].blocks.is_empty() {
                summaries[fid].text = Some(TextSummary::default());
            }
        }
        loop {
            let mut changed = false;
            let mut found = Vec::new();
            for &fid in &scc.members {
                let func = &mir.functions[fid];
                if func.blocks.is_empty() || func.is_global_init {
                    continue;
                }
                let next = TextFlow::new(mir, func, summaries).summarize(source, &mut found);
                if summaries[fid].text.as_ref() != Some(&next) {
                    summaries[fid].text = Some(next);
                    changed = true;
                }
            }
            if !changed || !scc.is_cyclic {
                errors.append(&mut found);
                break;
            }
        }
    }
}

fn block_repeats(func: &MirFn, start: usize) -> bool {
    let mut seen = HashSet::new();
    let mut todo = vec![start];
    while let Some(bb) = todo.pop() {
        for next in block_successors(&func.blocks[bb].terminator) {
            if next.0 == start {
                return true;
            }
            if seen.insert(next.0) {
                todo.push(next.0);
            }
        }
    }
    false
}
impl TextFlow<'_> {
    fn summarize(mut self, source: &str, errors: &mut Vec<CheckError>) -> TextSummary {
        while self.step_owned() {}
        let mut out = TextSummary::default();
        for (k, id) in given_locals(self.func).enumerate() {
            let mut stored = self.owned.get(&id).cloned().unwrap_or_default();
            stored.remove(&(Vec::new(), TextOwner::Param(k, Vec::new())));
            out.stored_owned.push(stored);
        }
        let mut reported = HashSet::new();
        let all_locals = (0..self.func.locals.len()).map(MirLocalId).collect();
        let live_before = compute_view_holder_liveness(self.mir, self.func, &all_locals);
        for ((bb_idx, bb), live_in_block) in self.func.blocks.iter().enumerate().zip(&live_before) {
            let is_in_loop = block_repeats(self.func, bb_idx);
            let mut line = line_of_offset(source, self.func.span.start);
            for (stmt, live_after) in bb.stmts.iter().zip(&live_in_block[1..]) {
                if stmt_line(stmt) > 0 {
                    line = stmt_line(stmt);
                }
                let span = exact_stmt_span(source, stmt, line);
                let mut found = Vec::new();
                self.check_stores(stmt, span, &mut found, &mut out);
                self.check_calls(stmt, span, &mut found, &mut out);
                self.check_replaced(stmt, live_after, is_in_loop, span, &mut found, &mut out);
                self.check_changed_under_temp(stmt, live_after, span, &mut found);
                for (key, err) in found {
                    push_unique(errors, &mut reported, line, key, err);
                }
            }
            if let Terminator::Return(Some(op)) = &bb.terminator {
                out.ret_owned.extend(self.operand_owned(op));
                self.collect_returned_views(op, &mut out);
            }
        }
        out
    }

    fn collect_returned_views(&self, op: &Operand, out: &mut TextSummary) {
        let Some(place) = operand_place(op) else {
            return;
        };
        let mut viewed = vec![place.clone()];
        collect_place_existing_borrows(self.mir, place, &self.borrows, &mut viewed);
        let params = &self.func.params;
        for place in viewed {
            if let Some(k) = params.iter().position(|&p| place == held_by(p)) {
                out.ret_views.insert((k, None));
                continue;
            }
            let is_raw = matches!(
                strip_ptr(&place.ty),
                MirType::RawPtr(_) | MirType::RawMutPtr(_)
            );
            for mut root in self.roots(&place, true) {
                let Some(k) = params.iter().position(|&p| p == root.local) else {
                    continue;
                };
                if is_raw {
                    root.path.pop();
                }
                out.ret_views.insert((k, Some(root.path)));
            }
        }
    }

    fn check_stores(
        &self,
        stmt: &MirStmt,
        span: Span,
        errors: &mut Vec<(String, CheckError)>,
        out: &mut TextSummary,
    ) {
        if let MirStmt::Assign { place, .. } = stmt
            && place.projections.is_empty()
            && matches!(place.base, PlaceBase::Local(id) if self.func.locals[id.0].is_borrowed)
        {
            return;
        }
        for write in stmt_borrow_writes(
            self.mir,
            self.func,
            stmt,
            self.summaries,
            Some(&self.info),
            &self.borrows,
        ) {
            if owns_nothing(self.mir, &write.place.ty) || !self.may_hold_view(&write.place.ty) {
                continue;
            }
            let mut found = self.own_views(&write);
            if found.iter().any(|(_, owner)| *owner == TextOwner::Here) {
                found.retain(|(_, owner)| *owner == TextOwner::Here);
            }
            for (viewed, owner) in found {
                match owner {
                    TextOwner::Param(k, path) if !self.runs_unseen => {
                        out.must_not_own
                            .entry((k, path))
                            .or_insert(ViewUse::StoredAt(span));
                    }
                    _ => {
                        let holder = place_display(self.mir, self.func, &write.place);
                        let viewed = place_display(self.mir, self.func, &viewed);
                        errors.push((
                            format!("self_view_{holder}"),
                            CheckError::new(own_view_message(&holder, &viewed), span)
                                .with_fix(if holds_text(self.mir, &write.place.ty) {
                                    "store a copy: call `.clone()` on the value"
                                } else {
                                    "store positions in place of the view, or a `[..]T` with a copy of the elements"
                                }),
                        ));
                    }
                }
            }
        }
    }

    fn own_views(&self, write: &BorrowWrite) -> Vec<(Place, TextOwner)> {
        let holds_through = match strip_ptr(&write.place.ty) {
            MirType::View { elem } => self.may_hold_view(elem),
            MirType::ViewPtr { inner, .. } => self.may_hold_view(inner),
            _ => false,
        };
        let holders: HashSet<(MirLocalId, bool)> = self
            .roots(&write.place, write.is_call_arg && holds_through)
            .into_iter()
            .map(|root| (root.local, root.is_through_view))
            .collect();
        let mut found = Vec::new();
        for viewed in &write.borrowed {
            let viewed_ty = strip_ptr(&viewed.ty);
            if matches!(viewed_ty, MirType::Fn { .. } | MirType::Cap(_)) {
                continue;
            }
            let is_view = matches!(viewed_ty, MirType::View { .. } | MirType::ViewPtr { .. });
            let is_always_owned = type_always_owns_storage(self.mir, viewed_ty)
                || matches!(viewed_ty, MirType::RawPtr(_) | MirType::RawMutPtr(_))
                || (*viewed_ty != MirType::String
                    && !is_view
                    && self.mir.is_view_type(&write.place.ty));
            for root in self.roots(viewed, true) {
                if !holders.contains(&(root.local, root.is_through_view)) {
                    continue;
                }
                if is_always_owned && !root.is_through_view {
                    found.push((viewed.clone(), TextOwner::Here));
                } else {
                    let owners = self.owners_at(&root);
                    found.extend(owners.into_iter().map(|owner| (viewed.clone(), owner)));
                }
            }
        }
        found
    }

    fn check_calls(
        &self,
        stmt: &MirStmt,
        span: Span,
        errors: &mut Vec<(String, CheckError)>,
        out: &mut TextSummary,
    ) {
        let mut passed_on = Vec::new();
        match stmt {
            MirStmt::Call { callee, args, .. } => {
                let places: Vec<Option<&Place>> = args.iter().map(operand_place).collect();
                self.check_callee(*callee, 0, &places, span, errors, out);
                args.iter().for_each(|op| passed_on.extend(fn_ref(op)));
            }
            MirStmt::CallIndirect { callee, args, .. } => {
                passed_on.extend(fn_ref(callee));
                args.iter().for_each(|op| passed_on.extend(fn_ref(op)));
            }
            MirStmt::ConceptCall { args, .. } => {
                args.iter().for_each(|op| passed_on.extend(fn_ref(op)));
            }
            MirStmt::ListPush { value, .. }
            | MirStmt::ListInsert { value, .. }
            | MirStmt::RawWrite { value, .. } => passed_on.extend(fn_ref(value)),
            MirStmt::Assign { rvalue, .. } => {
                if let Rvalue::MakeClosure {
                    fn_id, captures, ..
                } = rvalue.as_ref()
                {
                    let places: Vec<Option<&Place>> =
                        captures.iter().map(|c| Some(&c.outer_place)).collect();
                    let first = self.mir.functions[fn_id.0].params.len();
                    self.check_callee(*fn_id, first, &places, span, errors, out);
                    passed_on.push(*fn_id);
                }
                rvalue.visit_operands(|op| passed_on.extend(fn_ref(op)));
            }
            _ => {}
        }
        for fn_id in passed_on {
            self.check_fn_value(fn_id, span, errors);
        }
    }

    fn replaced_places(&self, stmt: &MirStmt) -> Vec<Place> {
        let mut out = Vec::new();
        match stmt {
            MirStmt::Assign { place, rvalue, .. } => {
                out.push(place.clone());
                match rvalue.as_ref() {
                    Rvalue::Replace { place, .. } | Rvalue::ListPop { place, .. } => {
                        out.push(place.clone());
                    }
                    Rvalue::MakeClosure {
                        fn_id, captures, ..
                    } => {
                        let places: Vec<Option<&Place>> =
                            captures.iter().map(|c| Some(&c.outer_place)).collect();
                        let first = self.mir.functions[fn_id.0].params.len();
                        self.collect_replaced_by(*fn_id, first, &places, &mut out);
                    }
                    _ => {}
                }
            }
            MirStmt::ListClear { place, .. } | MirStmt::ListTruncate { place, .. } => {
                out.push(place.clone());
            }
            MirStmt::Call {
                dest, callee, args, ..
            } => {
                out.extend(dest.clone());
                let places: Vec<Option<&Place>> = args.iter().map(operand_place).collect();
                self.collect_replaced_by(*callee, 0, &places, &mut out);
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
                out.extend(dest.clone());
                let lent = args.iter().zip(arg_modes);
                out.extend(
                    lent.filter(|(_, mode)| **mode == ParamMode::Mut)
                        .filter_map(|(arg, _)| operand_place(arg).cloned())
                        .map(|place| pointee(&place)),
                );
            }
            _ => {}
        }
        out.retain(|place| {
            let names_borrowed = matches!(place.base, PlaceBase::Local(id)
                if place.projections.is_empty() && self.func.locals[id.0].is_borrowed);
            !names_borrowed
                && !matches!(place.ty, MirType::Ptr(_))
                && holds_text(self.mir, &place.ty)
        });
        out
    }

    fn collect_replaced_by(
        &self,
        callee: FnId,
        first: usize,
        places: &[Option<&Place>],
        out: &mut Vec<Place>,
    ) {
        let Some(text) = self.callee_text(callee) else {
            return;
        };
        for (k, path) in &text.replaced {
            if let Some(Some(arg)) = k.checked_sub(first).and_then(|k| places.get(k)) {
                out.push(field_of_place(self.mir, &pointee(arg), path));
            }
        }
    }

    fn check_replaced(
        &self,
        stmt: &MirStmt,
        live_after: &HashSet<MirLocalId>,
        is_in_loop: bool,
        span: Span,
        errors: &mut Vec<(String, CheckError)>,
        out: &mut TextSummary,
    ) {
        let result = match stmt {
            MirStmt::Call { dest, .. }
            | MirStmt::CallIndirect { dest, .. }
            | MirStmt::ConceptCall { dest, .. } => dest.as_ref().and_then(base_local),
            _ => None,
        };
        let lent_here = if is_in_loop {
            HashSet::new()
        } else {
            self.locals_lent_by(stmt)
        };
        for place in self.replaced_places(stmt) {
            for root in self.roots(&place, false) {
                if let Some(k) = given_locals(self.func).position(|id| id == root.local) {
                    out.replaced.insert((k, root.path.clone()));
                }
                let holders = self
                    .borrows
                    .iter()
                    .filter(|&(&id, _)| {
                        id != root.local
                            && Some(id) != result
                            && (live_after.contains(&id) || self.outlives_call(id))
                    })
                    .filter(|(_, viewed)| self.views_part_of(viewed, &root))
                    .filter(|&(&id, _)| {
                        !lent_here.contains(&id) || self.viewed_by_other_stmt(id, &root, stmt)
                    });
                for (&holder, _) in holders {
                    for owner in self.owners_at(&root) {
                        match owner {
                            TextOwner::Param(k, path) => {
                                let used = ViewUse::UsedAfter(span);
                                out.must_not_own.entry((k, path)).or_insert(used);
                            }
                            TextOwner::Here if self.func.locals[holder.0].is_temp => {
                                let name = place_display(self.mir, self.func, &place);
                                let err = changed_while_viewed(&name, span);
                                errors.push((format!("replaced_{name}"), err));
                            }
                            TextOwner::Here => {}
                        }
                    }
                }
            }
        }
    }

    fn check_changed_under_temp(
        &self,
        stmt: &MirStmt,
        live_after: &HashSet<MirLocalId>,
        span: Span,
        errors: &mut Vec<(String, CheckError)>,
    ) {
        let (changed, result) = self.changed_places(stmt);
        for place in changed {
            for root in self.roots(&place, false) {
                let is_viewed = self.borrows.iter().any(|(&id, viewed)| {
                    let local = &self.func.locals[id.0];
                    let owned: Vec<Place> = viewed
                        .iter()
                        .filter(|p| type_always_owns_storage(self.mir, &p.ty))
                        .cloned()
                        .collect();
                    local.is_temp
                        && !self.loan_holders.contains(&id)
                        && !self.mir.drop_runs_user_code(&local.ty)
                        && !matches!(local.ty, MirType::Ptr(_))
                        && self.may_hold_view(&local.ty)
                        && id != root.local
                        && Some(id) != result
                        && live_after.contains(&id)
                        && self.views_part_of(&owned, &root)
                });
                if is_viewed {
                    let name = place_display(self.mir, self.func, &place);
                    errors.push((
                        format!("replaced_{name}"),
                        changed_while_viewed(&name, span),
                    ));
                }
            }
        }
    }

    fn changed_places(&self, stmt: &MirStmt) -> (Vec<Place>, Option<MirLocalId>) {
        let mut result = None;
        let mut changed = Vec::new();
        match stmt {
            MirStmt::ListPush { place, .. }
            | MirStmt::ListInsert { place, .. }
            | MirStmt::ListClear { place, .. }
            | MirStmt::ListTruncate { place, .. }
            | MirStmt::ListReserve { place, .. } => changed.push(place.clone()),
            MirStmt::Assign { place, rvalue, .. } => {
                result = base_local(place);
                changed.push(place.clone());
                if let Rvalue::Replace { place, .. }
                | Rvalue::ListPop { place, .. }
                | Rvalue::ListTryPush { place, .. }
                | Rvalue::ListTryInsert { place, .. }
                | Rvalue::ListTryReserve { place, .. } = rvalue.as_ref()
                {
                    changed.push(place.clone());
                }
            }
            MirStmt::Call { dest, args, .. }
            | MirStmt::CallIndirect { dest, args, .. }
            | MirStmt::ConceptCall { dest, args, .. } => {
                result = dest.as_ref().and_then(base_local);
                changed.extend(dest.clone());
                let modes = match stmt {
                    MirStmt::Call { callee, .. } => &self.mir.functions[callee.0].param_modes,
                    MirStmt::CallIndirect { arg_modes, .. }
                    | MirStmt::ConceptCall { arg_modes, .. } => arg_modes,
                    _ => return (changed, result),
                };
                let lent = args
                    .iter()
                    .zip(modes)
                    .filter(|(_, mode)| **mode == ParamMode::Mut);
                changed.extend(lent.filter_map(|(arg, _)| operand_place(arg).map(pointee)));
            }
            _ => {}
        }
        changed.retain(|place| type_always_owns_storage(self.mir, &place.ty));
        (changed, result)
    }

    fn locals_lent_by(&self, stmt: &MirStmt) -> HashSet<MirLocalId> {
        let (MirStmt::Call { args, .. }
        | MirStmt::CallIndirect { args, .. }
        | MirStmt::ConceptCall { args, .. }) = stmt
        else {
            return HashSet::new();
        };
        let callee = match stmt {
            MirStmt::CallIndirect { callee, .. } => Some(callee),
            _ => None,
        };
        args.iter()
            .chain(callee)
            .filter_map(operand_place)
            .flat_map(|place| self.roots(place, true))
            .map(|root| root.local)
            .collect()
    }

    fn viewed_by_other_stmt(&self, holder: MirLocalId, replaced: &Root, stmt: &MirStmt) -> bool {
        let stmts = self.func.blocks.iter().flat_map(|bb| &bb.stmts);
        stmts
            .filter(|other| !std::ptr::eq(*other, stmt))
            .any(|other| {
                stmt_borrow_writes(
                    self.mir,
                    self.func,
                    other,
                    self.summaries,
                    Some(&self.info),
                    &self.borrows,
                )
                .iter()
                .any(|write| {
                    self.views_part_of(&write.borrowed, replaced)
                        && self
                            .roots(&write.place, true)
                            .iter()
                            .any(|root| root.local == holder)
                })
            })
    }

    fn outlives_call(&self, id: MirLocalId) -> bool {
        let is_mut_param = self
            .func
            .params
            .iter()
            .zip(&self.func.param_modes)
            .any(|(&param, mode)| param == id && *mode == ParamMode::Mut);
        is_mut_param || self.func.closure_captures.iter().any(|c| c.local == id)
    }

    fn views_part_of(&self, viewed: &[Place], replaced: &Root) -> bool {
        viewed.iter().any(|place| {
            self.roots(place, true).iter().any(|root| {
                root.local == replaced.local
                    && *place != held_by(root.local)
                    && (root.path.starts_with(&replaced.path)
                        || replaced.path.starts_with(&root.path))
            })
        })
    }

    fn check_callee(
        &self,
        callee: FnId,
        first: usize,
        places: &[Option<&Place>],
        span: Span,
        errors: &mut Vec<(String, CheckError)>,
        out: &mut TextSummary,
    ) {
        let Some(text) = self.callee_text(callee) else {
            return;
        };
        for ((k, path), used) in &text.must_not_own {
            let Some(Some(arg)) = k.checked_sub(first).and_then(|k| places.get(k)) else {
                continue;
            };
            let kept = field_of_place(self.mir, arg, path);
            for root in self.roots(&kept, true) {
                for owner in self.owners_at(&root) {
                    match owner {
                        TextOwner::Param(k, path) if !self.runs_unseen => {
                            out.must_not_own.entry((k, path)).or_insert(*used);
                        }
                        _ => {
                            let name = place_display(self.mir, self.func, &kept);
                            let (message, at, label) = match *used {
                                ViewUse::StoredAt(at) => (
                                    format!(
                                        "this call stores a view of `{name}` in the value that owns its text"
                                    ),
                                    at,
                                    "the view is stored here",
                                ),
                                ViewUse::UsedAfter(at) => (
                                    format!(
                                        "this call frees the text of `{name}` while a view of it is still used"
                                    ),
                                    at,
                                    "the text is freed here",
                                ),
                            };
                            let err = CheckError::new(message, span)
                                .with_secondary(at, label)
                                .with_fix("take a copy there: call `.clone()` on the view");
                            errors.push((format!("self_view_call_{name}"), err));
                        }
                    }
                }
            }
        }
    }

    fn check_fn_value(&self, fn_id: FnId, span: Span, errors: &mut Vec<(String, CheckError)>) {
        let Some(text) = self.callee_text(fn_id) else {
            return;
        };
        let func = &self.mir.functions[fn_id.0];
        for ((k, _), used) in &text.must_not_own {
            let Some(param) = func.params.get(*k) else {
                continue;
            };
            let name = &func.locals[param.0].name;
            let (ViewUse::StoredAt(at) | ViewUse::UsedAfter(at)) = *used;
            let err = CheckError::new(
                format!(
                    "this function needs a `{name}` that does not own its text, so it cannot be a value"
                ),
                span,
            )
            .with_secondary(at, format!("a view of `{name}` outlives its text here"))
            .with_fix("take a copy there: call `.clone()` on the view");
            errors.push((format!("self_view_fn_{}_{name}", fn_id.0), err));
        }
    }
}

fn changed_while_viewed(name: &str, span: Span) -> CheckError {
    CheckError::new(
        format!("`{name}` is changed here while a view of it is still used in this statement"),
        span,
    )
    .with_fix("make the change in a statement of its own, before or after this one")
}

fn own_view_message(holder: &str, viewed: &str) -> String {
    if holder == viewed {
        format!("`{holder}` cannot hold a view of its own text or elements")
    } else {
        format!("`{holder}` cannot hold a view of `{viewed}`, which is part of the same value")
    }
}

fn fn_ref(op: &Operand) -> Option<FnId> {
    match op {
        Operand::FnRef(id) => Some(*id),
        _ => None,
    }
}
