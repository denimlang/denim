//! Closure lowering (`(...) => ...` and `own (...) => ...`).

use denim_sema::hir::{HirClosure, HirFn};
use denim_sema::{FnId, ParamMode, Span};

use crate::ir::{
    LoanKind, MirCaptureInit, MirClosureCapture, MirFn, MirFnParamType, MirLocalId, MirStmt,
    MirType, Operand, Place, PlaceBase, Rvalue,
};

use super::FnBuilder;

impl FnBuilder<'_, '_> {
    pub(super) fn lower_closure_into(&mut self, closure: &HirClosure, dest: Place, hir_fn: &HirFn) {
        let (slot_idx, fn_id) = self.reserve_closure_slot(closure);
        let fn_ty = MirType::Fn {
            is_mut: closure.is_mut,
            params: closure
                .params
                .iter()
                .map(|p| MirFnParamType {
                    mode: p.mode,
                    ty: self.lower_ty(&p.ty),
                })
                .collect(),
            ret: Box::new(self.lower_ty(&closure.return_type)),
        };

        let (capture_inits, pending_loans) = self.prepare_closure_captures(closure, hir_fn);
        let mir_fn = self.build_closure_fn(fn_id, closure, hir_fn);
        self.extra_fns[slot_idx] = mir_fn;

        let holder = match dest.base {
            PlaceBase::Local(id) | PlaceBase::Deref(id) => id,
            PlaceBase::Global(_) => MirLocalId(0),
        };
        self.emit_assign(
            dest,
            Rvalue::MakeClosure {
                fn_id,
                is_own: closure.is_own,
                mutates_capture: closure.mutates_capture,
                captures: capture_inits,
                fn_ty,
            },
        );
        self.emit_closure_loans(holder, pending_loans);
    }

    fn reserve_closure_slot(&mut self, closure: &HirClosure) -> (usize, FnId) {
        // Reserve a slot in `self.extra_fns` BEFORE lowering the closure body so nested
        // closures receive distinct sequential `FnId`s (`H-01`).
        let slot_idx = self.extra_fns.len();
        let fn_id = FnId(self.base_fn_count + slot_idx);
        self.extra_fns.push(MirFn {
            id: fn_id,
            vis_pub: false,
            pkg: None,
            name: format!("__closure_{}", fn_id.0),
            owner: None,
            is_generic_template: false,
            type_params: Vec::new(),
            c_name: None,
            instantiated_from: None,
            params: Vec::new(),
            param_modes: Vec::new(),
            param_enters_type_param: Vec::new(),
            return_type: MirType::Void,
            returns_type_param: closure.returns_type_param,
            has_declared_return_rule: false,
            return_elem_rule: None,
            is_std: false,
            int_width: denim_sema::IntWidth::Portable32Or64,
            is_test: false,
            locals: Vec::new(),
            blocks: Vec::new(),
            is_closure: true,
            is_own_closure: closure.is_own,
            closure_captures: Vec::new(),
            is_global_init: false,
            rule_check_struct: None,
            rule_check_elem: None,
            rule_check_coll: None,
            test_assert_regions: Vec::new(),
            entry_assume_regions: Vec::new(),
            entry_facts: Vec::new(),
            written_reqs: Vec::new(),
            span: closure.span,
            decl_line: self.line_index.line_of(closure.span.start),
        });
        (slot_idx, fn_id)
    }

    fn prepare_closure_captures(
        &mut self,
        closure: &HirClosure,
        hir_fn: &HirFn,
    ) -> (Vec<MirCaptureInit>, Vec<(Place, bool, Span)>) {
        let mut capture_inits = Vec::with_capacity(closure.captures.len());
        let mut pending_loans = Vec::new();
        for cap in &closure.captures {
            let (outer_mir_id, outer_is_deref) = self.hir_local_map[&cap.outer_local];
            let cap_ty = self.lower_ty(&cap.ty);
            let outer_place = if outer_is_deref {
                Place::deref(outer_mir_id, cap_ty.clone())
            } else {
                Place::local(outer_mir_id, cap_ty.clone())
            };
            self.emit_dirty_struct_checks_for_place(&outer_place, cap.span, hir_fn);
            let operand = if closure.is_own {
                self.operand_for_move(outer_place.clone())
            } else {
                // Borrowing closure captures outer local by pointer (so mutations write through
                // and read captures don't copy owning types).
                Operand::AddrOf(outer_place.clone())
            };
            if !closure.is_own {
                pending_loans.push((outer_place.clone(), cap.mutated, cap.span));
            }
            capture_inits.push(MirCaptureInit {
                operand,
                outer_place,
                ty: cap_ty,
                mutable: cap.mutable,
                mutated: cap.mutated,
                by_move: closure.is_own,
                span: cap.span,
            });
        }
        (capture_inits, pending_loans)
    }

    fn build_closure_fn(&mut self, fn_id: FnId, closure: &HirClosure, hir_fn: &HirFn) -> MirFn {
        let synthetic_hir = HirFn {
            id: fn_id,
            vis: hir_fn.vis,
            pkg: None,
            owner: None,
            name: format!("__closure_{}", fn_id.0),
            is_unsafe: false,
            type_params: Vec::new(),
            is_generic_template: false,
            c_name: None,
            instantiated_from: None,
            receiver: None,
            params: closure.params.clone(),
            return_type: closure.return_type.clone(),
            return_rule: None,
            top_stmt_count: 0,
            has_loop: false,
            locals: closure.locals.clone(),
            body: closure.body.clone(),
            int_width: hir_fn.int_width,
            span: closure.span,
        };
        let mut cbuilder = FnBuilder::new(
            &synthetic_hir,
            self.hir_mod,
            self.source,
            self.structs,
            self.enums,
            self.line_index,
            self.fn_sigs,
            self.base_fn_count,
            self.extra_fns,
            self.wrapper_map,
            self.elem_rule_fns,
            self.next_loan_id,
        );
        cbuilder.check_termination = self.check_termination;
        // Bind captured locals inside the closure function (by pointer for borrowing closures,
        // by value for `own` closures).
        let mut mir_captures = Vec::with_capacity(closure.captures.len());
        for cap in &closure.captures {
            let cap_ty = cbuilder.lower_ty(&cap.ty);
            let by_ptr = !closure.is_own;
            let local_ty = if by_ptr {
                MirType::Ptr(Box::new(cap_ty.clone()))
            } else {
                cap_ty.clone()
            };
            let mir_cap_id = cbuilder.alloc_local_full(
                cap.name.clone(),
                local_ty,
                false,
                false,
                cap.mutable,
                if cap.mutable {
                    ParamMode::Mut
                } else {
                    ParamMode::Read
                },
                false,
                None,
                cap.span,
            );
            cbuilder
                .hir_local_map
                .insert(cap.inner_local, (mir_cap_id, by_ptr));
            if let Some(cap_loc) = synthetic_hir.locals.get(cap.inner_local.0) {
                cbuilder.locals[mir_cap_id.0].elem_rule = cbuilder.resolve_nested_mir_elem_rule(
                    cap_loc.elem_rule.as_ref(),
                    &cap.ty,
                    &synthetic_hir,
                );
            }
            if by_ptr && cap.mutable {
                cbuilder.mut_exit_roots.insert(mir_cap_id);
            }
            if let denim_sema::Type::Struct(sid) = cap.ty {
                let cap_place = if by_ptr {
                    Place::deref(mir_cap_id, cap_ty.clone())
                } else {
                    Place::local(mir_cap_id, cap_ty.clone())
                };
                cbuilder.emit_struct_entry_assumes(sid, &cap_place, &synthetic_hir);
            }
            mir_captures.push(MirClosureCapture {
                local: mir_cap_id,
                name: cap.name.clone(),
                ty: cap_ty,
                mutable: cap.mutable,
                by_move: closure.is_own,
            });
        }
        let mut mir_fn = cbuilder.lower_fn(&synthetic_hir);
        mir_fn.is_closure = true;
        mir_fn.is_own_closure = closure.is_own;
        mir_fn.returns_type_param = closure.returns_type_param;
        mir_fn.closure_captures = mir_captures;
        mir_fn
    }

    fn emit_closure_loans(&mut self, holder: MirLocalId, pending_loans: Vec<(Place, bool, Span)>) {
        for (target, mutable, cap_span) in pending_loans {
            let loan_id = self.fresh_loan_id();
            self.emit(MirStmt::LoanStart {
                loan_id,
                holder,
                target,
                mutable,
                kind: LoanKind::Closure,
                span: cap_span,
                line: self.line_index.line_of(cap_span.start),
            });
            let is_temp_holder = self.locals.get(holder.0).is_some_and(|l| l.is_temp);
            if is_temp_holder && let Some(call_frame) = self.call_temp_loans.last_mut() {
                call_frame.push(loan_id);
            } else {
                self.push_loan_end(loan_id);
            }
        }
    }
}
