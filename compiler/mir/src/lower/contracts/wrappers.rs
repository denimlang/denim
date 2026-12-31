//! Function-value requirement wrappers (opaque boundaries check requirements at runtime).

use denim_sema::hir::{HirBlock, HirFn, HirStmtKind};
use denim_sema::{FnId, ParamMode, Visibility};

use crate::ir::{MirFn, MirStmt, MirType, Operand, Place, Terminator};

use super::super::{DeferScope, FnBuilder};

impl FnBuilder<'_, '_> {
    /// Lowers a `HirExprKind::FnRef(fid)` into an `Operand::FnRef`, routing functions
    /// that carry caller requirements through a runtime-checking wrapper.
    pub(in crate::lower) fn lower_fn_ref_operand(&mut self, fid: FnId) -> Operand {
        if self.fn_has_requirements(fid) {
            let wrap_id = self.ensure_req_wrapper(fid);
            Operand::FnRef(wrap_id)
        } else {
            Operand::FnRef(fid)
        }
    }

    /// Returns `true` if `fid` has any caller-side requirement (parameter value rule,
    /// parameter element rule, or leading top `assert`).
    pub(in crate::lower) fn fn_has_requirements(&self, fid: FnId) -> bool {
        let Some(hir) = self.hir_mod.functions.get(fid.0) else {
            return false;
        };
        let top_stmts = &hir.body.stmts[..hir.top_stmt_count.min(hir.body.stmts.len())];
        let has_param_rule = hir
            .params
            .iter()
            .any(|p| p.rule.is_some() || p.elem_rule.is_some());
        let has_top_assert = !hir.checks_its_own_requirements()
            && top_stmts
                .iter()
                .any(|s| matches!(s.kind, HirStmtKind::Assert { is_test: false, .. }));
        has_param_rule || has_top_assert
    }

    /// Returns the cached requirement-checking wrapper `FnId` for `target_fid`,
    /// lazily building one on first use.
    fn ensure_req_wrapper(&mut self, target_fid: FnId) -> FnId {
        if let Some(&existing) = self.wrapper_map.get(&target_fid) {
            return existing;
        }
        let target_hir = &self.hir_mod.functions[target_fid.0];
        let slot_idx = self.extra_fns.len();
        let wrap_id = FnId(self.base_fn_count + slot_idx);
        self.wrapper_map.insert(target_fid, wrap_id);
        self.extra_fns.push(MirFn {
            id: wrap_id,
            vis_pub: false,
            pkg: target_hir.pkg.clone(),
            name: format!("__req_wrap_{}", wrap_id.0),
            owner: None,
            is_generic_template: false,
            type_params: Vec::new(),
            c_name: None,
            instantiated_from: None,
            params: Vec::new(),
            param_modes: Vec::new(),
            param_enters_type_param: Vec::new(),
            return_type: MirType::Void,
            returns_type_param: false,
            has_declared_return_rule: false,
            return_elem_rule: None,
            is_std: false,
            int_width: target_hir.int_width,
            is_test: false,
            locals: Vec::new(),
            blocks: Vec::new(),
            is_closure: false,
            is_own_closure: false,
            closure_captures: Vec::new(),
            is_global_init: false,
            rule_check_struct: None,
            rule_check_elem: None,
            rule_check_coll: None,
            test_assert_regions: Vec::new(),
            entry_assume_regions: Vec::new(),
            entry_facts: Vec::new(),
            written_reqs: Vec::new(),
            span: target_hir.span,
            decl_line: self.line_index.line_of(target_hir.span.start),
        });
        let mir_fn = self.build_req_wrapper_fn(wrap_id, target_fid);
        self.extra_fns[slot_idx] = mir_fn;
        wrap_id
    }

    fn build_req_wrapper_fn(&mut self, wrap_id: FnId, target_fid: FnId) -> MirFn {
        let target_hir = &self.hir_mod.functions[target_fid.0];
        let synthetic_hir = HirFn {
            id: wrap_id,
            vis: Visibility::Private,
            pkg: target_hir.pkg.clone(),
            owner: None,
            name: format!("__req_wrap_{}", wrap_id.0),
            is_unsafe: false,
            type_params: Vec::new(),
            is_generic_template: false,
            c_name: None,
            instantiated_from: None,
            receiver: None,
            params: target_hir.params.clone(),
            return_type: target_hir.return_type.clone(),
            return_rule: None,
            top_stmt_count: 0,
            has_loop: false,
            locals: Vec::new(),
            body: HirBlock {
                stmts: Vec::new(),
                span: target_hir.span,
            },
            int_width: target_hir.int_width,
            span: target_hir.span,
        };
        let mut wbuilder = FnBuilder::new(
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
        wbuilder.defer_scopes.push(DeferScope {
            cleanups: Vec::new(),
            depth: 1,
        });

        let check_args: Vec<Operand> = wbuilder
            .params
            .iter()
            .map(|&pid| {
                let ty = wbuilder.locals[pid.0].ty.clone();
                Operand::Copy(Place::local(pid, ty))
            })
            .collect();
        wbuilder.emit_call_site_requirements_inner(
            target_fid,
            None,
            &check_args,
            None,
            target_hir.span,
            true,
            &synthetic_hir,
        );
        wbuilder.pop_and_run_scope(&synthetic_hir);

        if !wbuilder.terminated {
            wbuilder.emit_wrapper_forward_call(target_fid, target_hir);
        }

        MirFn {
            id: wrap_id,
            vis_pub: false,
            pkg: target_hir.pkg.clone(),
            name: synthetic_hir.name,
            owner: None,
            is_generic_template: false,
            type_params: Vec::new(),
            c_name: None,
            instantiated_from: None,
            params: wbuilder.params,
            param_modes: wbuilder.param_modes,
            param_enters_type_param: wbuilder.param_enters_type_param,
            return_type: wbuilder.return_type,
            returns_type_param: false,
            has_declared_return_rule: false,
            return_elem_rule: None,
            is_std: false,
            int_width: target_hir.int_width,
            is_test: false,
            locals: wbuilder.locals,
            blocks: wbuilder.blocks,
            is_closure: false,
            is_own_closure: false,
            closure_captures: Vec::new(),
            is_global_init: false,
            rule_check_struct: None,
            rule_check_elem: None,
            rule_check_coll: None,
            test_assert_regions: wbuilder.test_assert_regions,
            entry_assume_regions: wbuilder.entry_assume_regions,
            entry_facts: Vec::new(),
            written_reqs: Vec::new(),
            span: target_hir.span,
            decl_line: wbuilder.line_index.line_of(target_hir.span.start),
        }
    }

    fn emit_wrapper_forward_call(&mut self, target_fid: FnId, target_hir: &HirFn) {
        let mut forward_args = Vec::with_capacity(target_hir.params.len());
        let mut arg_spans = Vec::with_capacity(target_hir.params.len());
        let param_ids = self.params.clone();
        for (&pid, p) in param_ids.iter().zip(&target_hir.params) {
            let base_ty = self.lower_ty(&p.ty);
            arg_spans.push(p.span);
            let op = match p.mode {
                ParamMode::Mut => Operand::AddrOf(Place::deref(pid, base_ty)),
                ParamMode::Own => self.operand_for_move(Place::local(pid, base_ty)),
                ParamMode::Read => Operand::Copy(Place::local(pid, base_ty)),
            };
            forward_args.push(op);
        }
        let call_line = self.line_index.line_of(target_hir.span.start);
        if self.return_type == MirType::Void {
            self.emit(MirStmt::Call {
                dest: None,
                callee: target_fid,
                args: forward_args,
                arg_spans,
                span: target_hir.span,
                line: call_line,
            });
            self.terminate(Terminator::Return(None));
        } else {
            let ret_ty = self.return_type.clone();
            let ret_tmp = self.alloc_temp_no_drop(ret_ty.clone());
            let ret_place = Place::local(ret_tmp, ret_ty);
            self.emit(MirStmt::Call {
                dest: Some(ret_place.clone()),
                callee: target_fid,
                args: forward_args,
                arg_spans,
                span: target_hir.span,
                line: call_line,
            });
            let ret_op = self.operand_for_move(ret_place);
            self.terminate(Terminator::Return(Some(ret_op)));
        }
    }
}
