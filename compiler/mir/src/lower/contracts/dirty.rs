//! Dirty-struct tracking: structs may break rules inside one function body
//! and are checked wherever a broken value leaves (call, return, store, `mut` param exit,
//! or `Lock` unlock); writes through list/array elements, `ref`s, `for mut`, or globals
//! are checked immediately.

use std::collections::HashMap;

use denim_sema::hir::{HirBlock, HirExpr, HirExprKind, HirField, HirFn, HirMethod, HirStmtKind};
use denim_sema::hir_walk::{HirNode, walk_block_nodes, walk_expr_nodes};
use denim_sema::{Span, StructId, Type};

use crate::ir::{MirLocalId, MirType, Operand, Place, PlaceBase, Projection};

use super::super::FnBuilder;
use super::super::builder::DirtyFields;

impl FnBuilder<'_, '_> {
    pub(in crate::lower) fn resolve_with_mut_place(&self, place: &Place) -> Place {
        if let PlaceBase::Deref(id) = place.base
            && let Some(target) = self.with_mut_targets.get(&id)
        {
            let mut out = self.resolve_with_mut_place(target);
            out.projections.extend(place.projections.iter().cloned());
            out.ty = place.ty.clone();
            return out;
        }
        place.clone()
    }

    fn place_base_is_indirect(&self, base: PlaceBase) -> bool {
        match base {
            PlaceBase::Global(_) => true,
            PlaceBase::Local(_) => false,
            PlaceBase::Deref(id) => {
                if self.container_ptr_locals.contains(&id) {
                    return true;
                }
                if let Some(target) = self.with_mut_targets.get(&id) {
                    return self.place_base_is_indirect(target.base)
                        || target.projections.iter().any(|p| {
                            matches!(p, Projection::Index { .. } | Projection::RefDeref { .. })
                        });
                }
                false
            }
        }
    }

    fn record_dirty_ancestors(&mut self, place: &Place) {
        let resolved = self.resolve_with_mut_place(place);
        let resolved_base_indirect = match resolved.base {
            PlaceBase::Global(_) => true,
            PlaceBase::Deref(id) => self.container_ptr_locals.contains(&id),
            PlaceBase::Local(_) => false,
        };
        if resolved_base_indirect {
            return;
        }
        let rid = match resolved.base {
            PlaceBase::Local(rid) | PlaceBase::Deref(rid) => rid,
            PlaceBase::Global(_) => return,
        };
        let skip_leading_ptr_deref = matches!(resolved.base, PlaceBase::Local(_))
            && matches!(
                self.locals[rid.0].ty,
                MirType::ViewPtr { mutable: true, .. }
            )
            && matches!(
                resolved.projections.first(),
                Some(Projection::PtrDeref { .. })
            );
        let projs = if skip_leading_ptr_deref {
            &resolved.projections[1..]
        } else {
            resolved.projections.as_slice()
        };
        let mut field_prefix: Vec<usize> = Vec::new();
        for proj in projs {
            match proj {
                Projection::Field {
                    struct_id,
                    field_idx,
                    ..
                } => {
                    if self
                        .hir_mod
                        .structs
                        .get(struct_id.0)
                        .is_some_and(|s| s.has_rules)
                    {
                        self.record_dirty_struct_field(rid, field_prefix.clone(), *field_idx);
                    }
                    field_prefix.push(*field_idx);
                }
                Projection::Index { .. }
                | Projection::RefDeref { .. }
                | Projection::PtrDeref { .. } => break,
            }
        }
    }

    /// If `place` directly writes a field with a value rule on a struct behind an indirect
    /// projection (`Index`, `RefDeref`, `Global`, or indirect `with mut`/`for mut` pointer),
    /// returns `(struct_id, enclosing_struct_place, field_idx)`.
    pub(in crate::lower) fn indirect_ruled_field_target(
        &self,
        place: &Place,
    ) -> Option<(StructId, Place, usize)> {
        let (last, prefix) = place.projections.split_last()?;
        let Projection::Field {
            struct_id,
            field_idx,
            ..
        } = last
        else {
            return None;
        };
        let behind_indirect = self.place_base_is_indirect(place.base)
            || prefix
                .iter()
                .any(|p| matches!(p, Projection::Index { .. } | Projection::RefDeref { .. }));
        if !behind_indirect {
            return None;
        }
        let sdef = self.hir_mod.structs.get(struct_id.0)?;
        if !sdef.has_rules || sdef.fields.get(*field_idx)?.rule.is_none() {
            return None;
        }
        let struct_place = Place {
            base: place.base,
            projections: prefix.to_vec(),
            ty: MirType::Struct(*struct_id),
        };
        Some((*struct_id, struct_place, *field_idx))
    }

    /// Records a write to `place` for struct rules:
    /// - Writes to a ruled struct behind an index, `ref`, `for mut` container pointer, or global
    ///   are checked immediately (incrementally for the mutated field) through `place` itself
    ///   (so `with mut` aliases do not read the borrowed container).
    /// - Writes to a field of a local or `mut` parameter struct mark that struct dirty until it
    ///   crosses a boundary (call, return, store, `mut` param exit, or `Lock` unlock).
    pub(in crate::lower) fn mark_place_write_for_structs(
        &mut self,
        place: &Place,
        span: Span,
        hir_fn: &HirFn,
    ) {
        self.mark_place_write_for_structs_inner(place, false, span, hir_fn);
    }

    pub(in crate::lower) fn mark_place_write_for_structs_inner(
        &mut self,
        place: &Place,
        skip_inner_field_rule: bool,
        span: Span,
        hir_fn: &HirFn,
    ) {
        // 1. Dirty-track non-indirect local/param ancestors through alias resolution (no MIR reads).
        self.record_dirty_ancestors(place);

        // 2. Emit immediate checks through `place` (using alias resolution only to detect indirection).
        let mut behind_indirect = self.place_base_is_indirect(place.base);
        let base_ty = match place.base {
            PlaceBase::Local(id) => self.locals[id.0].ty.clone(),
            PlaceBase::Deref(id) => match &self.locals[id.0].ty {
                MirType::Ptr(inner) => (**inner).clone(),
                other => other.clone(),
            },
            PlaceBase::Global(_) => place.ty.clone(),
        };
        let mut cur_place = Place {
            base: place.base,
            projections: Vec::new(),
            ty: base_ty,
        };
        let mut immediate_checks: Vec<(StructId, Place, usize)> = Vec::new();

        let base_is_mut_view_ptr = matches!(
            place.base,
            PlaceBase::Local(id) if matches!(self.locals[id.0].ty, MirType::ViewPtr { mutable: true, .. })
        );
        for (proj_idx, proj) in place.projections.iter().enumerate() {
            match proj {
                Projection::Field {
                    struct_id,
                    field_idx,
                    field_ty,
                } => {
                    if behind_indirect
                        && self
                            .hir_mod
                            .structs
                            .get(struct_id.0)
                            .is_some_and(|s| s.has_rules)
                    {
                        cur_place.ty = MirType::Struct(*struct_id);
                        immediate_checks.push((*struct_id, cur_place.clone(), *field_idx));
                    }
                    cur_place.projections.push(proj.clone());
                    cur_place.ty = field_ty.clone();
                }
                Projection::Index { elem_ty, .. } => {
                    behind_indirect = true;
                    cur_place.projections.push(proj.clone());
                    cur_place.ty = elem_ty.clone();
                }
                Projection::RefDeref { inner_ty } => {
                    behind_indirect = true;
                    cur_place.projections.push(proj.clone());
                    cur_place.ty = inner_ty.clone();
                }
                Projection::PtrDeref { inner_ty } => {
                    if proj_idx > 0 || !base_is_mut_view_ptr {
                        behind_indirect = true;
                    }
                    cur_place.projections.push(proj.clone());
                    cur_place.ty = inner_ty.clone();
                }
            }
        }

        // Check container/ref/global struct writes immediately, innermost struct first.
        for (rev_idx, (sid, splace, f_idx)) in immediate_checks.into_iter().rev().enumerate() {
            if self.terminated {
                break;
            }
            let st = self.structs.get(sid.0);
            if rev_idx == 0
                && skip_inner_field_rule
                && st.is_some_and(|s| !s.is_cross_ruled_field(f_idx))
            {
                continue;
            }
            if st.is_some_and(|s| s.is_ruled_field(f_idx)) {
                self.emit_struct_rule_check_call(sid, &splace, span, hir_fn);
            }
        }
    }

    pub(in crate::lower) fn record_dirty_struct_field(
        &mut self,
        root: MirLocalId,
        prefix: Vec<usize>,
        field_idx: usize,
    ) {
        self.invalidate_imm_reads_for_root_prefix(root, &prefix);
        self.dirty_structs
            .entry((root, prefix))
            .and_modify(|d| d.merge(&DirtyFields::Fields(vec![field_idx])))
            .or_insert_with(|| DirtyFields::Fields(vec![field_idx]));
    }

    pub(in crate::lower) fn record_dirty_struct_all(
        &mut self,
        root: MirLocalId,
        prefix: Vec<usize>,
    ) {
        self.invalidate_imm_reads_for_root_prefix(root, &prefix);
        self.dirty_structs.insert((root, prefix), DirtyFields::All);
    }

    /// Returns `true` if `place`, any enclosing struct of it, or any field inside it is dirty
    /// under struct-rule boundary checking.
    pub(in crate::lower) fn place_touches_dirty(&self, place: &Place) -> bool {
        if self.dirty_structs.is_empty() {
            return false;
        }
        let resolved = self.resolve_with_mut_place(place);
        let Some((root, p_fields)) = place_root_and_leading_fields(&resolved) else {
            return false;
        };
        self.dirty_structs.keys().any(|(r, dirty_prefix)| {
            *r == root
                && (dirty_prefix.starts_with(&p_fields) || p_fields.starts_with(dirty_prefix))
        })
    }

    /// Returns `true` if two places share a root local and one's leading field chain is a prefix
    /// of the other's.
    pub(in crate::lower) fn places_overlap(&self, a: &Place, b: &Place) -> bool {
        let ra = self.resolve_with_mut_place(a);
        let rb = self.resolve_with_mut_place(b);
        let Some((root_a, fields_a)) = place_root_and_leading_fields(&ra) else {
            return false;
        };
        let Some((root_b, fields_b)) = place_root_and_leading_fields(&rb) else {
            return false;
        };
        root_a == root_b && (fields_a.starts_with(&fields_b) || fields_b.starts_with(&fields_a))
    }

    /// Returns `true` if `place`, any enclosing struct of it, or any field/element inside it
    /// has an active mutable loan (`with mut`, `for mut`, `mut` view slice, `make_mut`, or `mut`
    /// closure capture).
    pub(in crate::lower) fn place_is_mutably_lent(&self, place: &Place) -> bool {
        self.active_mut_loans
            .iter()
            .any(|(_, target)| self.places_overlap(place, target))
    }

    /// Clears dirty entries at or under `place` when `place` is wholesale overwritten by a valid value.
    pub(in crate::lower) fn clear_dirty_structs_under(&mut self, place: &Place) {
        let resolved = self.resolve_with_mut_place(place);
        let Some((root, prefix)) = place_root_and_field_prefix(&resolved) else {
            return;
        };
        self.dirty_structs
            .retain(|(r, p), _| *r != root || !p.starts_with(&prefix));
    }

    /// Checks any dirty local/param struct at or nested inside `place` before it leaves a boundary.
    pub(in crate::lower) fn emit_dirty_struct_checks_for_place(
        &mut self,
        place: &Place,
        span: Span,
        hir_fn: &HirFn,
    ) {
        if self.dirty_structs.is_empty() || self.in_contract_emit {
            return;
        }
        let resolved = self.resolve_with_mut_place(place);
        let Some((root, p_fields)) = place_root_and_field_prefix(&resolved) else {
            return;
        };
        let mut keys: Vec<(MirLocalId, Vec<usize>)> = self
            .dirty_structs
            .keys()
            .filter(|(r, prefix)| *r == root && prefix.starts_with(&p_fields))
            .cloned()
            .collect();
        if keys.is_empty() {
            return;
        }
        // Check innermost nested structs first, deterministically.
        keys.sort_by(|a, b| b.1.len().cmp(&a.1.len()).then_with(|| a.1.cmp(&b.1)));
        for key in keys {
            if self.terminated {
                break;
            }
            if let Some(dirty) = self.dirty_structs.remove(&key) {
                if let Some((sid, check_place)) =
                    self.extend_place_with_fields(place, &key.1[p_fields.len()..])
                {
                    if self.hir_mod.structs.get(sid.0).is_some_and(|s| s.has_rules)
                        && self.dirty_touches_ruled_field(sid, &dirty)
                    {
                        self.emit_struct_rule_check_call(sid, &check_place, span, hir_fn);
                    }
                } else {
                    self.emit_dirty_entry_check(key.0, &key.1, &dirty, span, hir_fn);
                }
            }
        }
    }

    pub(in crate::lower) fn emit_dirty_struct_checks_for_operand(
        &mut self,
        op: &Operand,
        span: Span,
        hir_fn: &HirFn,
    ) {
        if let Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) = op {
            self.emit_dirty_struct_checks_for_place(p, span, hir_fn);
        }
    }

    /// Checks all dirty `mut` struct parameters / captures at function exit.
    pub(in crate::lower) fn emit_mut_param_exit_struct_checks(&mut self, hir_fn: &HirFn) {
        if self.dirty_structs.is_empty() || self.mut_exit_roots.is_empty() {
            return;
        }
        let mut entries: Vec<((MirLocalId, Vec<usize>), DirtyFields)> = self
            .dirty_structs
            .iter()
            .filter(|((r, _), _)| self.mut_exit_roots.contains(r))
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        entries.sort_by(|a, b| {
            a.0.0
                .0
                .cmp(&b.0.0.0)
                .then_with(|| b.0.1.len().cmp(&a.0.1.len()))
                .then_with(|| a.0.1.cmp(&b.0.1))
        });
        for ((root, prefix), dirty) in entries {
            if self.terminated {
                break;
            }
            self.emit_dirty_entry_check(root, &prefix, &dirty, hir_fn.span, hir_fn);
        }
    }

    /// Checks any dirty structs inside a `with mut s := r.make_mut()` block on a non-trap exit.
    pub(in crate::lower) fn emit_with_make_mut_exit_struct_checks(
        &mut self,
        local: MirLocalId,
        end_span: Span,
        hir_fn: &HirFn,
    ) {
        if self.dirty_structs.is_empty() {
            return;
        }
        let mut entries: Vec<((MirLocalId, Vec<usize>), DirtyFields)> = self
            .dirty_structs
            .iter()
            .filter(|((r, _), _)| *r == local)
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        entries.sort_by(|a, b| {
            b.0.1
                .len()
                .cmp(&a.0.1.len())
                .then_with(|| a.0.1.cmp(&b.0.1))
        });
        let check_span = if self.current_span.end > self.current_span.start {
            self.current_span
        } else {
            end_span
        };
        for ((root, prefix), dirty) in entries {
            if self.terminated {
                break;
            }
            self.emit_dirty_entry_check(root, &prefix, &dirty, check_span, hir_fn);
        }
    }

    fn emit_dirty_entry_check(
        &mut self,
        root: MirLocalId,
        prefix: &[usize],
        dirty: &DirtyFields,
        span: Span,
        hir_fn: &HirFn,
    ) {
        let Some((sid, place)) = self.build_struct_place_for_prefix(root, prefix) else {
            return;
        };
        if self.hir_mod.structs.get(sid.0).is_some_and(|s| s.has_rules)
            && self.dirty_touches_ruled_field(sid, dirty)
        {
            self.emit_struct_rule_check_call(sid, &place, span, hir_fn);
        }
    }

    fn dirty_touches_ruled_field(&self, sid: StructId, dirty: &DirtyFields) -> bool {
        let Some(st) = self.structs.get(sid.0) else {
            return false;
        };
        match dirty.as_slice() {
            None => !st.ruled_fields.is_empty(),
            Some(chs) => chs.iter().any(|&f| st.is_ruled_field(f)),
        }
    }

    fn extend_place_with_fields(
        &self,
        base_place: &Place,
        extra_fields: &[usize],
    ) -> Option<(StructId, Place)> {
        let mut out = base_place.clone();
        for &f_idx in extra_fields {
            let MirType::Struct(sid) = out.ty else {
                return None;
            };
            let field_ty = self.structs.get(sid.0)?.fields.get(f_idx)?.ty.clone();
            out.projections.push(Projection::Field {
                struct_id: sid,
                field_idx: f_idx,
                field_ty: field_ty.clone(),
            });
            out.ty = field_ty;
        }
        let MirType::Struct(sid) = out.ty else {
            return None;
        };
        Some((sid, out))
    }

    fn build_struct_place_for_prefix(
        &self,
        root: MirLocalId,
        prefix: &[usize],
    ) -> Option<(StructId, Place)> {
        let loc_ty = &self.locals.get(root.0)?.ty;
        let (base, mut projs, mut cur_ty) = match loc_ty {
            MirType::Ptr(inner) => (
                PlaceBase::Deref(root),
                Vec::with_capacity(prefix.len()),
                (**inner).clone(),
            ),
            MirType::ViewPtr {
                inner,
                mutable: true,
            } => {
                let mut v = Vec::with_capacity(prefix.len() + 1);
                v.push(Projection::PtrDeref {
                    inner_ty: (**inner).clone(),
                });
                (PlaceBase::Local(root), v, (**inner).clone())
            }
            other => (
                PlaceBase::Local(root),
                Vec::with_capacity(prefix.len()),
                other.clone(),
            ),
        };
        for &f_idx in prefix {
            let MirType::Struct(sid) = cur_ty else {
                return None;
            };
            let field_ty = self.structs.get(sid.0)?.fields.get(f_idx)?.ty.clone();
            projs.push(Projection::Field {
                struct_id: sid,
                field_idx: f_idx,
                field_ty: field_ty.clone(),
            });
            cur_ty = field_ty;
        }
        let MirType::Struct(sid) = cur_ty else {
            return None;
        };
        Some((
            sid,
            Place {
                base,
                projections: projs,
                ty: MirType::Struct(sid),
            },
        ))
    }

    pub(in crate::lower) fn merge_dirty_structs(
        dst: &mut HashMap<(MirLocalId, Vec<usize>), DirtyFields>,
        src: &HashMap<(MirLocalId, Vec<usize>), DirtyFields>,
    ) {
        for (k, v) in src {
            dst.entry(k.clone())
                .and_modify(|cur| cur.merge(v))
                .or_insert_with(|| v.clone());
        }
    }

    /// Pre-marks any existing local/param ruled structs written anywhere inside a loop `cond` or
    /// `body` (at any expression/statement depth via `hir_walk`) so a leave site earlier in the
    /// loop still checks loop-carried dirty values.
    pub(in crate::lower) fn premark_loop_struct_writes(
        &mut self,
        cond: Option<&HirExpr>,
        body: &HirBlock,
    ) {
        let mut writes: Vec<(MirLocalId, Vec<usize>, Option<usize>)> = Vec::new();
        let mut on_node = |node: HirNode<'_>| match node {
            HirNode::Stmt(stmt) => match &stmt.kind {
                HirStmtKind::Assign { target, .. } => {
                    self.scan_target_write(target, false, &mut writes);
                }
                HirStmtKind::With {
                    mutable: true,
                    value,
                    ..
                } => self.scan_target_write(value, true, &mut writes),
                _ => {}
            },
            HirNode::Expr(expr) => self.scan_expr_writes(expr, &mut writes),
        };
        if let Some(c) = cond {
            walk_expr_nodes(c, &mut on_node);
        }
        walk_block_nodes(body, &mut on_node);
        for (root, prefix, field) in writes {
            match field {
                Some(f) => self.record_dirty_struct_field(root, prefix, f),
                None => self.record_dirty_struct_all(root, prefix),
            }
        }
    }

    fn scan_expr_writes(
        &self,
        expr: &HirExpr,
        out: &mut Vec<(MirLocalId, Vec<usize>, Option<usize>)>,
    ) {
        match &expr.kind {
            HirExprKind::MethodCall {
                receiver,
                method,
                args,
            } => {
                let mutates = matches!(
                    method,
                    HirMethod::ListPush
                        | HirMethod::ListTryPush
                        | HirMethod::ListInsert
                        | HirMethod::ListTryInsert
                        | HirMethod::ListAppend
                        | HirMethod::ListTryAppend
                        | HirMethod::ListPop
                        | HirMethod::Take
                        | HirMethod::MemReplace
                        | HirMethod::ListClear
                        | HirMethod::ListTruncate
                        | HirMethod::ListReserve
                        | HirMethod::ListTryReserve
                        | HirMethod::ListSwap
                        | HirMethod::Sort
                        | HirMethod::SortBy
                        | HirMethod::TrySort
                        | HirMethod::TrySortBy
                        | HirMethod::SortUnstable
                        | HirMethod::SortUnstableBy
                        | HirMethod::RefMakeMut
                        | HirMethod::RefTryMakeMut
                        | HirMethod::User(_)
                );
                if mutates {
                    self.scan_target_write(receiver, false, out);
                }
                for a in args {
                    if a.mutable {
                        self.scan_target_write(&a.value, false, out);
                    }
                }
            }
            HirExprKind::Call { args, .. }
            | HirExprKind::CallIndirect { args, .. }
            | HirExprKind::StdIntrinsic { args, .. } => {
                for a in args {
                    if a.mutable {
                        self.scan_target_write(&a.value, false, out);
                    }
                }
            }
            _ => {}
        }
    }

    fn scan_target_write(
        &self,
        target: &HirExpr,
        mark_target_self: bool,
        out: &mut Vec<(MirLocalId, Vec<usize>, Option<usize>)>,
    ) {
        let mut fields_rev = Vec::new();
        let mut cur = target;
        let mut hit_indirect = false;
        loop {
            match &cur.kind {
                HirExprKind::Field {
                    object,
                    field: HirField::StructField(f_idx),
                } => {
                    if let Type::Struct(sid) = object.ty {
                        fields_rev.push((sid, *f_idx));
                    }
                    cur = object;
                }
                HirExprKind::Index { object, .. } | HirExprKind::RefDeref(object) => {
                    fields_rev.clear();
                    hit_indirect = true;
                    cur = object;
                }
                HirExprKind::SelfRef => {
                    if let Some((sid_loc, _, _)) = self.self_local {
                        self.push_scanned_writes(
                            sid_loc,
                            &fields_rev,
                            hit_indirect,
                            mark_target_self,
                            out,
                        );
                    }
                    break;
                }
                HirExprKind::Local(lid) => {
                    if let Some(&(mir_id, _)) = self.hir_local_map.get(lid) {
                        self.push_scanned_writes(
                            mir_id,
                            &fields_rev,
                            hit_indirect,
                            mark_target_self,
                            out,
                        );
                    }
                    break;
                }
                _ => break,
            }
        }
    }

    fn push_scanned_writes(
        &self,
        root: MirLocalId,
        fields_rev: &[(StructId, usize)],
        hit_indirect: bool,
        mark_target_self: bool,
        out: &mut Vec<(MirLocalId, Vec<usize>, Option<usize>)>,
    ) {
        // Resolve `with mut` aliases so pre-marked dirty keys match boundary lookups.
        let (eff_root, mut prefix) = if let Some(target) = self.with_mut_targets.get(&root) {
            let resolved = self.resolve_with_mut_place(target);
            let Some((r, base_prefix)) = place_root_and_field_prefix(&resolved) else {
                return;
            };
            (r, base_prefix)
        } else {
            (root, Vec::new())
        };
        if !prefix.is_empty() {
            let mut cur_prefix = Vec::new();
            for &f_idx in &prefix {
                if let Some((sid, _)) = self.build_struct_place_for_prefix(eff_root, &cur_prefix)
                    && self.hir_mod.structs.get(sid.0).is_some_and(|s| s.has_rules)
                {
                    out.push((eff_root, cur_prefix.clone(), Some(f_idx)));
                }
                cur_prefix.push(f_idx);
            }
        }
        for &(sid, f_idx) in fields_rev.iter().rev() {
            if self.hir_mod.structs.get(sid.0).is_some_and(|s| s.has_rules) {
                out.push((eff_root, prefix.clone(), Some(f_idx)));
            }
            prefix.push(f_idx);
        }
        // Only mark the target struct itself dirty when a `with mut` alias may mutate
        // its fields directly without crossing a function boundary. A whole-struct
        // `mut` call argument or `mut self` method receiver is checked at callee exit,
        // so it returns whole and only enclosing ancestor structs (above) can be dirty.
        // C-interop: extern/C callees skip denim's exit checks, so when
        // C calls are implemented (M8), whole-struct `mut` arguments to extern/C callees
        // must pass `mark_target_self = true` (stay dirty) and be re-checked on return.
        if mark_target_self
            && !hit_indirect
            && fields_rev.is_empty()
            && let Some((sid, _)) = self.build_struct_place_for_prefix(eff_root, &prefix)
            && self.hir_mod.structs.get(sid.0).is_some_and(|s| s.has_rules)
        {
            out.push((eff_root, prefix, None));
        }
    }
}

fn place_root_and_field_prefix(place: &Place) -> Option<(MirLocalId, Vec<usize>)> {
    let root = match place.base {
        PlaceBase::Local(id) | PlaceBase::Deref(id) => id,
        PlaceBase::Global(_) => return None,
    };
    let mut prefix = Vec::new();
    for p in &place.projections {
        match p {
            Projection::Field { field_idx, .. } => prefix.push(*field_idx),
            Projection::Index { .. }
            | Projection::RefDeref { .. }
            | Projection::PtrDeref { .. } => return None,
        }
    }
    Some((root, prefix))
}

pub(in crate::lower) fn place_root_and_leading_fields(
    place: &Place,
) -> Option<(MirLocalId, Vec<usize>)> {
    let root = match place.base {
        PlaceBase::Local(id) | PlaceBase::Deref(id) => id,
        PlaceBase::Global(_) => return None,
    };
    let projs = if matches!(place.base, PlaceBase::Local(_))
        && matches!(place.projections.first(), Some(Projection::PtrDeref { .. }))
    {
        &place.projections[1..]
    } else {
        place.projections.as_slice()
    };
    let mut prefix = Vec::new();
    for p in projs {
        match p {
            Projection::Field { field_idx, .. } => prefix.push(*field_idx),
            Projection::Index { .. }
            | Projection::RefDeref { .. }
            | Projection::PtrDeref { .. } => break,
        }
    }
    Some((root, prefix))
}
