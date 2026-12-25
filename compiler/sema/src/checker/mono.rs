//! Monomorphization of generic functions, methods, structs, and enums.

use std::collections::{HashMap, HashSet, VecDeque};

use denim_syntax::Span;
use denim_syntax::ast::ParamMode;

use crate::diagnostic::SemaError;
use crate::hir::{
    HirBlock, HirCallArg, HirClosure, HirConst, HirExpr, HirExprKind, HirFn, HirForKind, HirGlobal,
    HirIfExpr, HirInstantiation, HirLocal, HirMethod, HirOrFallback, HirParam, HirPattern, HirStmt,
    HirStmtKind, HirStringPart, HirSwitch, HirTryKind,
};
use crate::types::{ConceptId, FnId, Type, TypeOwner, TypeParamId};

use super::Checker;
use super::context::{FnSigInfo, ParamSig};
use super::generics::{MAX_INSTANTIATION_DEPTH, sanitize_c_piece};

struct PendingMono {
    concrete_id: FnId,
    template_id: FnId,
    subst: Vec<(TypeParamId, Type)>,
    depth: usize,
    root_call_span: Span,
}

struct MonoCtx<'w> {
    templates: &'w [HirFn],
    queue: VecDeque<PendingMono>,
    /// Tracks root call spans that already reported endless instantiation to emit one error.
    reported_depth_overflow: HashSet<Span>,
    /// Cache from `(template_fn, mangled_arg_keys)` -> concrete `FnId`.
    fn_cache: HashMap<(FnId, Vec<String>), FnId>,
    /// Newly allocated concrete functions (indexed by `id.0 - base_fn_count`).
    new_fns: Vec<Option<HirFn>>,
    base_fn_count: usize,
}

impl<'a> Checker<'a> {
    pub(super) fn monomorphize_workspace(
        &mut self,
        all_functions: &mut Vec<HirFn>,
        all_globals: &mut [HirGlobal],
        all_consts: &mut [HirConst],
    ) {
        if !all_functions.iter().any(|f| f.is_generic_template) {
            return;
        }
        let templates = all_functions.clone();
        let base_fn_count = all_functions.len();
        let mut mctx = MonoCtx {
            templates: &templates,
            queue: VecDeque::new(),
            reported_depth_overflow: HashSet::new(),
            fn_cache: HashMap::new(),
            new_fns: Vec::new(),
            base_fn_count,
        };

        for func in all_functions.iter_mut() {
            if func.is_generic_template {
                continue;
            }
            self.mono_block(&mut func.body, &[], 0, None, &mut mctx);
        }
        for g in all_globals.iter_mut() {
            self.mono_expr(&mut g.value, &[], 0, None, &mut mctx);
        }
        for c in all_consts.iter_mut() {
            self.mono_expr(&mut c.value, &[], 0, None, &mut mctx);
        }

        self.mono_drop_fns_on_concrete_types(&mut mctx);
        while let Some(job) = mctx.queue.pop_front() {
            let specialized = self.specialize_fn(&job, &mut mctx);
            let slot = job.concrete_id.0 - mctx.base_fn_count;
            mctx.new_fns[slot] = Some(specialized);
            self.mono_drop_fns_on_concrete_types(&mut mctx);
        }

        for f in mctx.new_fns.into_iter().flatten() {
            all_functions.push(f);
        }
        all_functions.sort_by_key(|f| f.id.0);
        crate::hir::compute_copy_and_drop_flags(
            &mut self.struct_defs,
            &mut self.enum_defs,
            &mut self.distinct_defs,
        );
    }

    fn all_template_type_params(&self, tmpl: &HirFn) -> Vec<TypeParamId> {
        let mut out = Vec::new();
        if let Some(owner) = tmpl.owner {
            match owner {
                TypeOwner::Struct(sid) => {
                    out.extend_from_slice(&self.struct_defs[sid.0].type_params);
                }
                TypeOwner::Enum(eid) => {
                    out.extend_from_slice(&self.enum_defs[eid.0].type_params);
                }
                _ => {}
            }
        }
        out.extend_from_slice(&tmpl.type_params);
        out
    }

    /// A failed bound is checked at the call and again when the call is instantiated; report it once.
    pub(super) fn drop_repeated_errors(&mut self) {
        let mut seen: Vec<SemaError> = Vec::new();
        self.errors.retain(|e| {
            if seen.contains(e) {
                return false;
            }
            seen.push(e.clone());
            true
        });
    }

    fn queue_mono_fn(
        &mut self,
        template_id: FnId,
        type_args: &[Type],
        depth: usize,
        call_span: Span,
        root_call_span: Span,
        mctx: &mut MonoCtx<'_>,
    ) -> FnId {
        let tmpl = &mctx.templates[template_id.0];
        let all_tps = self.all_template_type_params(tmpl);
        if all_tps.len() != type_args.len() {
            return template_id;
        }
        if depth > MAX_INSTANTIATION_DEPTH {
            if mctx.reported_depth_overflow.insert(root_call_span) {
                self.errors.push(
                    SemaError::new(
                        format!(
                            "generic instantiation depth limit reached while instantiating `{}`",
                            tmpl.name
                        ),
                        root_call_span,
                    )
                    .with_fix("avoid calling a generic function with a growing nested type"),
                );
            }
            return template_id;
        }
        let keys: Vec<String> = type_args.iter().map(|a| self.type_mangle_key(a)).collect();
        let cache_key = (template_id, keys.clone());
        if let Some(&existing) = mctx.fn_cache.get(&cache_key) {
            return existing;
        }
        for (&tp_id, arg) in all_tps.iter().zip(type_args.iter()) {
            self.validate_generic_type_arg(tp_id, arg, root_call_span);
        }
        let new_id = FnId(mctx.base_fn_count + mctx.new_fns.len());
        mctx.fn_cache.insert(cache_key, new_id);
        mctx.new_fns.push(None);
        let subst: Vec<(TypeParamId, Type)> =
            all_tps.into_iter().zip(type_args.iter().cloned()).collect();
        let concrete_sig = self.build_concrete_sig(tmpl, &subst, call_span);
        self.fn_sigs.push(concrete_sig);
        mctx.queue.push_back(PendingMono {
            concrete_id: new_id,
            template_id,
            subst,
            depth,
            root_call_span,
        });
        new_id
    }

    fn build_concrete_sig(
        &mut self,
        tmpl: &HirFn,
        subst: &[(TypeParamId, Type)],
        span: Span,
    ) -> FnSigInfo {
        let owner = tmpl.owner.map(|o| self.substitute_owner(o, subst, span));
        let params: Vec<ParamSig> = tmpl
            .params
            .iter()
            .map(|p| {
                let ty = self.substitute_type(&p.ty, subst, span);
                let elem_rule = p
                    .elem_rule
                    .as_ref()
                    .map(|r| self.substitute_rule(r, subst, span))
                    .or_else(|| self.collection_type_elem_rule(&ty));
                ParamSig {
                    mutable: p.mutable,
                    mode: p.mode,
                    name: p.name.clone(),
                    ty,
                    rule: p
                        .rule
                        .as_ref()
                        .map(|r| self.substitute_rule(r, subst, span)),
                    elem_rule,
                    span: p.span,
                    name_span: p.span,
                }
            })
            .collect();
        let return_type = self.substitute_type(&tmpl.return_type, subst, span);
        let return_rule = tmpl
            .return_rule
            .as_ref()
            .map(|rr| self.substitute_return_rule(rr, subst, span))
            .or_else(|| {
                self.collection_type_elem_rule(&return_type)
                    .map(crate::hir::HirReturnRule::Elem)
            });
        FnSigInfo {
            vis: tmpl.vis,
            pkg: tmpl.pkg.clone(),
            owner,
            name: tmpl.name.clone(),
            is_unsafe: tmpl.is_unsafe,
            type_params: Vec::new(),
            is_generic_template: false,
            receiver: tmpl.receiver,
            params,
            return_type,
            return_rule,
            span: tmpl.span,
        }
    }

    fn substitute_owner(
        &mut self,
        owner: TypeOwner,
        subst: &[(TypeParamId, Type)],
        span: Span,
    ) -> TypeOwner {
        match owner {
            TypeOwner::Struct(sid) => {
                if let Type::Struct(new_sid) = self.substitute_type(&Type::Struct(sid), subst, span)
                {
                    TypeOwner::Struct(new_sid)
                } else {
                    owner
                }
            }
            TypeOwner::Enum(eid) => {
                if let Type::Enum(new_eid) = self.substitute_type(&Type::Enum(eid), subst, span) {
                    TypeOwner::Enum(new_eid)
                } else {
                    owner
                }
            }
            other => other,
        }
    }

    fn substitute_hir_params(
        &mut self,
        params: &[HirParam],
        subst: &[(TypeParamId, Type)],
        span: Span,
    ) -> Vec<HirParam> {
        params
            .iter()
            .map(|p| {
                let ty = self.substitute_type(&p.ty, subst, span);
                let elem_rule = p
                    .elem_rule
                    .as_ref()
                    .map(|r| self.substitute_rule(r, subst, span))
                    .or_else(|| self.collection_type_elem_rule(&ty));
                HirParam {
                    local_id: p.local_id,
                    mutable: p.mutable,
                    mode: p.mode,
                    name: p.name.clone(),
                    ty: ty.clone(),
                    rule: p
                        .rule
                        .as_ref()
                        .map(|r| self.substitute_rule(r, subst, span)),
                    elem_rule,
                    enters_type_param: p.mode == ParamMode::Own && p.ty.contains_type_param(),
                    span: p.span,
                }
            })
            .collect()
    }

    fn substitute_hir_locals(
        &mut self,
        locals: &[HirLocal],
        subst: &[(TypeParamId, Type)],
        span: Span,
    ) -> Vec<HirLocal> {
        locals
            .iter()
            .map(|l| {
                let ty = self.substitute_type(&l.ty, subst, span);
                let elem_rule = l
                    .elem_rule
                    .as_ref()
                    .map(|r| self.substitute_rule(r, subst, span))
                    .or_else(|| self.collection_type_elem_rule(&ty));
                HirLocal {
                    id: l.id,
                    name: l.name.clone(),
                    mutable: l.mutable,
                    mode: l.mode,
                    ty,
                    elem_rule,
                    span: l.span,
                }
            })
            .collect()
    }

    fn specialize_fn(&mut self, job: &PendingMono, mctx: &mut MonoCtx<'_>) -> HirFn {
        let tmpl = mctx.templates[job.template_id.0].clone();
        let span = job.root_call_span;
        let owner = tmpl
            .owner
            .map(|o| self.substitute_owner(o, &job.subst, span));
        let owner_tp_count = match tmpl.owner {
            Some(TypeOwner::Struct(sid)) => self.struct_defs[sid.0].type_params.len(),
            Some(TypeOwner::Enum(eid)) => self.enum_defs[eid.0].type_params.len(),
            _ => 0,
        };
        let fn_only_args: Vec<Type> = job
            .subst
            .iter()
            .skip(owner_tp_count)
            .map(|(_, t)| t.clone())
            .collect();
        let display_name = if fn_only_args.is_empty() {
            tmpl.name.clone()
        } else {
            self.format_generic_display(&tmpl.name, &fn_only_args)
        };
        let c_name = if fn_only_args.is_empty() {
            None
        } else {
            let keys: Vec<String> = fn_only_args
                .iter()
                .map(|a| self.type_mangle_key(a))
                .collect();
            Some(format!(
                "{}_{}",
                sanitize_c_piece(&tmpl.name),
                keys.join("_")
            ))
        };

        let params = self.substitute_hir_params(&tmpl.params, &job.subst, span);
        let locals = self.substitute_hir_locals(&tmpl.locals, &job.subst, span);

        let return_type = self.substitute_type(&tmpl.return_type, &job.subst, span);
        let return_rule = tmpl
            .return_rule
            .as_ref()
            .map(|rr| self.substitute_return_rule(rr, &job.subst, span));
        let mut body = tmpl.body;
        self.mono_block(
            &mut body,
            &job.subst,
            job.depth,
            Some(job.root_call_span),
            mctx,
        );

        HirFn {
            id: job.concrete_id,
            vis: tmpl.vis,
            pkg: tmpl.pkg,
            owner,
            name: display_name,
            is_unsafe: tmpl.is_unsafe,
            type_params: Vec::new(),
            is_generic_template: false,
            c_name,
            instantiated_from: Some(HirInstantiation {
                template_fn: job.template_id,
                type_args: job.subst.clone(),
                call_span: job.root_call_span,
            }),
            receiver: tmpl.receiver,
            params,
            return_type,
            return_rule,
            top_stmt_count: tmpl.top_stmt_count,
            has_loop: tmpl.has_loop,
            locals,
            body,
            int_width: tmpl.int_width,
            span: tmpl.span,
        }
    }

    fn mono_block(
        &mut self,
        block: &mut HirBlock,
        subst: &[(TypeParamId, Type)],
        depth: usize,
        root: Option<Span>,
        mctx: &mut MonoCtx<'_>,
    ) {
        for stmt in &mut block.stmts {
            self.mono_stmt(stmt, subst, depth, root, mctx);
        }
    }

    fn mono_stmt(
        &mut self,
        stmt: &mut HirStmt,
        subst: &[(TypeParamId, Type)],
        depth: usize,
        root: Option<Span>,
        mctx: &mut MonoCtx<'_>,
    ) {
        match &mut stmt.kind {
            HirStmtKind::LocalDecl { value, .. } => {
                self.mono_expr(value, subst, depth, root, mctx);
            }
            HirStmtKind::Assign { target, value, .. } => {
                self.mono_expr(target, subst, depth, root, mctx);
                self.mono_expr(value, subst, depth, root, mctx);
            }
            HirStmtKind::If {
                branches,
                else_block,
            } => {
                for br in branches {
                    self.mono_expr(&mut br.cond, subst, depth, root, mctx);
                    self.mono_block(&mut br.body, subst, depth, root, mctx);
                }
                if let Some(eb) = else_block {
                    self.mono_block(eb, subst, depth, root, mctx);
                }
            }
            HirStmtKind::For { kind, body } => {
                self.mono_for_kind(kind, subst, depth, root, mctx);
                self.mono_block(body, subst, depth, root, mctx);
            }
            HirStmtKind::Switch(sw) => self.mono_switch(sw, subst, depth, root, mctx),
            HirStmtKind::Defer(b) => self.mono_block(b, subst, depth, root, mctx),
            HirStmtKind::With { value, body, .. }
            | HirStmtKind::WithContext { value, body, .. } => {
                self.mono_expr(value, subst, depth, root, mctx);
                self.mono_block(body, subst, depth, root, mctx);
            }
            HirStmtKind::Assert { cond, .. } | HirStmtKind::Expr(cond) => {
                self.mono_expr(cond, subst, depth, root, mctx);
            }
            HirStmtKind::Return(Some(e)) => self.mono_expr(e, subst, depth, root, mctx),
            HirStmtKind::Return(None)
            | HirStmtKind::DeclareLater { .. }
            | HirStmtKind::Break
            | HirStmtKind::Continue => {}
        }
    }

    fn mono_for_kind(
        &mut self,
        kind: &mut HirForKind,
        subst: &[(TypeParamId, Type)],
        depth: usize,
        root: Option<Span>,
        mctx: &mut MonoCtx<'_>,
    ) {
        match kind {
            HirForKind::Infinite => {}
            HirForKind::While(c) => self.mono_expr(c, subst, depth, root, mctx),
            HirForKind::ForRange { start, end, .. } => {
                self.mono_expr(start, subst, depth, root, mctx);
                self.mono_expr(end, subst, depth, root, mctx);
            }
            HirForKind::ForEach { iter, .. } => self.mono_expr(iter, subst, depth, root, mctx),
            HirForKind::ForCursor {
                iter,
                start_fn,
                start_type_args,
                next_fn,
                next_type_args,
                cursor_ty,
                elem_ty,
                ..
            } => {
                let sp = iter.span;
                let call_root = root.unwrap_or(sp);
                self.mono_expr(iter, subst, depth, root, mctx);
                *cursor_ty = self.substitute_type(cursor_ty, subst, sp);
                *elem_ty = self.substitute_type(elem_ty, subst, sp);
                if !start_type_args.is_empty() {
                    let concrete: Vec<Type> = start_type_args
                        .iter()
                        .map(|t| self.substitute_type(t, subst, sp))
                        .collect();
                    *start_fn =
                        self.queue_mono_fn(*start_fn, &concrete, depth + 1, sp, call_root, mctx);
                    start_type_args.clear();
                }
                if !next_type_args.is_empty() {
                    let concrete: Vec<Type> = next_type_args
                        .iter()
                        .map(|t| self.substitute_type(t, subst, sp))
                        .collect();
                    *next_fn =
                        self.queue_mono_fn(*next_fn, &concrete, depth + 1, sp, call_root, mctx);
                    next_type_args.clear();
                }
            }
            HirForKind::ForOpt { expr, .. } => self.mono_expr(expr, subst, depth, root, mctx),
        }
    }

    fn mono_switch(
        &mut self,
        sw: &mut HirSwitch,
        subst: &[(TypeParamId, Type)],
        depth: usize,
        root: Option<Span>,
        mctx: &mut MonoCtx<'_>,
    ) {
        self.mono_expr(&mut sw.scrutinee, subst, depth, root, mctx);
        sw.result_ty = self.substitute_type(&sw.result_ty, subst, sw.span);
        for case in &mut sw.cases {
            for pat in &mut case.patterns {
                self.mono_pattern(pat, subst, case.span);
            }
            self.mono_block(&mut case.body, subst, depth, root, mctx);
            if let Some(val) = &mut case.value {
                self.mono_expr(val, subst, depth, root, mctx);
            }
        }
    }

    fn mono_pattern(&mut self, pat: &mut HirPattern, subst: &[(TypeParamId, Type)], span: Span) {
        match pat {
            HirPattern::EnumVariant { enum_id, args, .. } => {
                if let Type::Enum(new_eid) =
                    self.substitute_type(&Type::Enum(*enum_id), subst, span)
                {
                    *enum_id = new_eid;
                }
                for a in args {
                    self.mono_pattern(a, subst, span);
                }
            }
            HirPattern::OptionSome(inner) | HirPattern::ResultErr(inner) => {
                self.mono_pattern(inner, subst, span);
            }
            HirPattern::ResultOk(Some(inner)) => self.mono_pattern(inner, subst, span),
            _ => {}
        }
    }

    fn mono_expr(
        &mut self,
        expr: &mut HirExpr,
        subst: &[(TypeParamId, Type)],
        depth: usize,
        root: Option<Span>,
        mctx: &mut MonoCtx<'_>,
    ) {
        let span = expr.span;
        let call_root = root.unwrap_or(span);
        expr.ty = self.substitute_type(&expr.ty, subst, span);
        match &mut expr.kind {
            HirExprKind::GenericCall {
                callee,
                type_args,
                args,
            } => {
                for a in args.iter_mut() {
                    self.mono_expr(&mut a.value, subst, depth, root, mctx);
                }
                let concrete_args: Vec<Type> = type_args
                    .iter()
                    .map(|t| self.substitute_type(t, subst, span))
                    .collect();
                let target =
                    self.queue_mono_fn(*callee, &concrete_args, depth + 1, span, call_root, mctx);
                let taken_args = std::mem::take(args);
                expr.kind = HirExprKind::Call {
                    callee: target,
                    args: taken_args,
                };
            }
            HirExprKind::ConceptMethodCall { .. } => {
                self.mono_concept_method_call(expr, subst, depth, root, mctx);
            }
            HirExprKind::MethodCall {
                receiver,
                method,
                args,
            } => {
                self.mono_expr(receiver, subst, depth, root, mctx);
                for a in args.iter_mut() {
                    self.mono_expr(&mut a.value, subst, depth, root, mctx);
                }
                if let HirMethod::UserGeneric { fn_id, type_args } = method {
                    let concrete_args: Vec<Type> = type_args
                        .iter()
                        .map(|t| self.substitute_type(t, subst, span))
                        .collect();
                    let target = self.queue_mono_fn(
                        *fn_id,
                        &concrete_args,
                        depth + 1,
                        span,
                        call_root,
                        mctx,
                    );
                    *method = HirMethod::User(target);
                } else if matches!(method, HirMethod::KeyHash) {
                    let rty = receiver.ty.clone();
                    self.mono_hash_fns_in_type(&rty, depth + 1, span, call_root, mctx);
                } else {
                    let clone_info = match method {
                        HirMethod::ValueClone | HirMethod::ValueTryClone => {
                            Some((receiver.ty.clone(), true))
                        }
                        HirMethod::CloneIn | HirMethod::TryCloneIn => {
                            Some((receiver.ty.clone(), false))
                        }
                        HirMethod::ListClone
                        | HirMethod::ListAppend
                        | HirMethod::ListTryClone
                        | HirMethod::ListTryAppend => match self.peel_distinct(&receiver.ty) {
                            Type::List(el) => Some(((**el).clone(), true)),
                            _ => None,
                        },
                        HirMethod::RefMakeMut | HirMethod::RefTryMakeMut => {
                            match self.peel_distinct(&receiver.ty) {
                                Type::Ref(inner) => Some(((**inner).clone(), true)),
                                _ => None,
                            }
                        }
                        _ => None,
                    };
                    if let Some((target_ty, allow_ref_shallow)) = clone_info {
                        self.check_type_is_clonable(&target_ty, allow_ref_shallow, call_root);
                        self.mono_clone_fns_in_type(
                            &target_ty,
                            allow_ref_shallow,
                            depth + 1,
                            span,
                            call_root,
                            mctx,
                        );
                    }
                }
            }
            _ => self.mono_expr_rest(expr, subst, depth, root, mctx),
        }
    }

    fn mono_concept_method_call(
        &mut self,
        expr: &mut HirExpr,
        subst: &[(TypeParamId, Type)],
        depth: usize,
        root: Option<Span>,
        mctx: &mut MonoCtx<'_>,
    ) {
        let span = expr.span;
        let call_root = root.unwrap_or(span);
        let HirExprKind::ConceptMethodCall {
            receiver,
            concept,
            method_idx,
            args,
        } = &mut expr.kind
        else {
            return;
        };
        self.mono_expr(receiver, subst, depth, root, mctx);
        for a in args.iter_mut() {
            self.mono_expr(&mut a.value, subst, depth, root, mctx);
        }
        let resolved = self.resolve_concrete_concept_call(
            *concept,
            *method_idx,
            &receiver.ty,
            depth + 1,
            span,
            call_root,
            mctx,
        );
        if let Some(method_fn) = resolved {
            let recv = std::mem::replace(
                receiver.as_mut(),
                HirExpr {
                    kind: HirExprKind::Error,
                    ty: Type::Error,
                    span,
                },
            );
            let taken_args = std::mem::take(args);
            expr.kind = HirExprKind::MethodCall {
                receiver: Box::new(recv),
                method: HirMethod::ConceptDispatched(method_fn),
                args: taken_args,
            };
        } else if self.is_format_method_sig(&self.concept_defs[concept.0].methods[*method_idx])
            && args.len() == 1
        {
            let recv = std::mem::replace(
                receiver.as_mut(),
                HirExpr {
                    kind: HirExprKind::Error,
                    ty: Type::Error,
                    span,
                },
            );
            let mut taken_args = std::mem::take(args);
            let writer_expr = taken_args.remove(0).value;
            if let Type::Struct(sid) = writer_expr.ty.peel_alias()
                && let Some(&write_fid) = self
                    .method_map
                    .get(&(TypeOwner::Struct(*sid), "write".to_string()))
            {
                let interp = HirExpr {
                    kind: HirExprKind::StringInterp(vec![HirStringPart::Expr {
                        expr: recv,
                        spec: None,
                        format_fn: None,
                    }]),
                    ty: Type::String,
                    span,
                };
                expr.kind = HirExprKind::MethodCall {
                    receiver: Box::new(writer_expr),
                    method: HirMethod::User(write_fid),
                    args: vec![HirCallArg {
                        mutable: false,
                        mode: ParamMode::Read,
                        value: interp,
                        span,
                    }],
                };
            }
        }
    }

    fn mono_expr_rest(
        &mut self,
        expr: &mut HirExpr,
        subst: &[(TypeParamId, Type)],
        depth: usize,
        root: Option<Span>,
        mctx: &mut MonoCtx<'_>,
    ) {
        let span = expr.span;
        let resolved_ty = expr.ty.clone();
        match &mut expr.kind {
            HirExprKind::IntLit(
                lit @ (crate::hir::HirIntLit::Min | crate::hir::HirIntLit::Max),
            ) => {
                if let Some(k) = resolved_ty.peel_alias().as_int()
                    && (k != crate::types::IntKind::Int
                        || self.active_int_width == crate::types::IntWidth::Pin64)
                {
                    let v = match lit {
                        crate::hir::HirIntLit::Max => k.max_value_for(self.active_int_width),
                        crate::hir::HirIntLit::Min => k.min_value_for(self.active_int_width),
                        crate::hir::HirIntLit::Val(v) => *v,
                    };
                    *lit = crate::hir::HirIntLit::Val(v);
                }
            }
            HirExprKind::StringInterp(parts)
            | HirExprKind::Print { parts, .. }
            | HirExprKind::Panic { parts } => {
                self.mono_string_parts(parts, subst, depth, root, mctx);
            }
            HirExprKind::Unary { expr: operand, .. }
            | HirExprKind::Widen { expr: operand, .. }
            | HirExprKind::Convert { expr: operand, .. }
            | HirExprKind::DistinctCast(operand)
            | HirExprKind::ArrayToView(operand)
            | HirExprKind::ListToView(operand)
            | HirExprKind::Ref(operand)
            | HirExprKind::RefTryNew(operand)
            | HirExprKind::Weak(operand)
            | HirExprKind::Own(operand)
            | HirExprKind::RefDeref(operand)
            | HirExprKind::AddrOf { place: operand, .. }
            | HirExprKind::Deref(operand)
            | HirExprKind::AtomicNew(operand)
            | HirExprKind::LockNew(operand)
            | HirExprKind::Field {
                object: operand, ..
            }
            | HirExprKind::OptionSome(operand)
            | HirExprKind::ResultErr(operand)
            | HirExprKind::RawRead(operand) => {
                self.mono_expr(operand, subst, depth, root, mctx);
            }
            HirExprKind::Unsafe { body, value } => {
                self.mono_block(body, subst, depth, root, mctx);
                if let Some(val) = value {
                    self.mono_expr(val, subst, depth, root, mctx);
                }
            }
            HirExprKind::SizeOf(ty) | HirExprKind::AlignOf(ty) => {
                *ty = self.substitute_type(ty, subst, span);
            }
            HirExprKind::RawWrite { ptr, value } => {
                self.mono_expr(ptr, subst, depth, root, mctx);
                self.mono_expr(value, subst, depth, root, mctx);
            }
            HirExprKind::RawSlice { ptr, len, .. } => {
                self.mono_expr(ptr, subst, depth, root, mctx);
                self.mono_expr(len, subst, depth, root, mctx);
            }
            HirExprKind::PtrCast { expr: operand, to } => {
                self.mono_expr(operand, subst, depth, root, mctx);
                *to = self.substitute_type(to, subst, span);
            }
            HirExprKind::FloatConv {
                expr: operand,
                from,
                to,
            } => {
                self.mono_expr(operand, subst, depth, root, mctx);
                *from = self.substitute_type(from, subst, span);
                *to = self.substitute_type(to, subst, span);
            }
            HirExprKind::ResultOk(Some(inner)) => {
                self.mono_expr(inner, subst, depth, root, mctx);
            }
            HirExprKind::Binary { op, lhs, rhs } => {
                self.mono_expr(lhs, subst, depth, root, mctx);
                self.mono_expr(rhs, subst, depth, root, mctx);
                if matches!(
                    op,
                    denim_syntax::ast::BinaryOp::Eq | denim_syntax::ast::BinaryOp::NotEq
                ) {
                    let call_root = root.unwrap_or(span);
                    let lty = lhs.ty.clone();
                    let rty = rhs.ty.clone();
                    self.mono_eq_fns_in_type(&lty, depth + 1, span, call_root, mctx);
                    self.mono_eq_fns_in_type(&rty, depth + 1, span, call_root, mctx);
                }
            }
            HirExprKind::RefSame { lhs, rhs }
            | HirExprKind::PtrSame { lhs, rhs }
            | HirExprKind::Index {
                object: lhs,
                index: rhs,
            } => {
                self.mono_expr(lhs, subst, depth, root, mctx);
                self.mono_expr(rhs, subst, depth, root, mctx);
            }
            HirExprKind::Slice {
                object, start, end, ..
            } => {
                self.mono_expr(object, subst, depth, root, mctx);
                if let Some(s) = start {
                    self.mono_expr(s, subst, depth, root, mctx);
                }
                if let Some(e) = end {
                    self.mono_expr(e, subst, depth, root, mctx);
                }
            }
            HirExprKind::ArrayLit(es) | HirExprKind::ListLit { elems: es, .. } => {
                for e in es {
                    self.mono_expr(e, subst, depth, root, mctx);
                }
            }
            HirExprKind::ListZero { elem, elem_rule }
            | HirExprKind::ArrayZero {
                elem, elem_rule, ..
            } => {
                *elem = self.substitute_type(elem, subst, span);
                if let Some(r) = elem_rule {
                    **r = self.substitute_rule(r, subst, span);
                }
            }
            HirExprKind::StructLit { .. }
            | HirExprKind::EnumVariant { .. }
            | HirExprKind::Call { .. }
            | HirExprKind::StdIntrinsic { .. }
            | HirExprKind::CallIndirect { .. }
            | HirExprKind::Closure(_)
            | HirExprKind::If(_)
            | HirExprKind::Switch(_)
            | HirExprKind::Try { .. }
            | HirExprKind::Or { .. }
            | HirExprKind::BindElse { .. } => self.mono_expr_tail(expr, subst, depth, root, mctx),
            _ => {}
        }
    }

    fn mono_expr_tail(
        &mut self,
        expr: &mut HirExpr,
        subst: &[(TypeParamId, Type)],
        depth: usize,
        root: Option<Span>,
        mctx: &mut MonoCtx<'_>,
    ) {
        let span = expr.span;
        match &mut expr.kind {
            HirExprKind::StructLit { struct_id, fields } => {
                if let Type::Struct(new_sid) =
                    self.substitute_type(&Type::Struct(*struct_id), subst, span)
                {
                    *struct_id = new_sid;
                }
                for (_, v) in fields {
                    self.mono_expr(v, subst, depth, root, mctx);
                }
            }
            HirExprKind::EnumVariant { enum_id, args, .. } => {
                if let Type::Enum(new_eid) =
                    self.substitute_type(&Type::Enum(*enum_id), subst, span)
                {
                    *enum_id = new_eid;
                }
                for a in args {
                    self.mono_expr(a, subst, depth, root, mctx);
                }
            }
            HirExprKind::Call { args, .. } | HirExprKind::StdIntrinsic { args, .. } => {
                for a in args {
                    self.mono_expr(&mut a.value, subst, depth, root, mctx);
                }
            }
            HirExprKind::CallIndirect { callee, args } => {
                self.mono_expr(callee, subst, depth, root, mctx);
                for a in args {
                    self.mono_expr(&mut a.value, subst, depth, root, mctx);
                }
            }
            HirExprKind::Closure(c) => self.mono_closure(c, subst, depth, root, mctx),
            HirExprKind::If(ie) => self.mono_if_expr(ie, subst, depth, root, mctx),
            HirExprKind::Switch(sw) => self.mono_switch(sw, subst, depth, root, mctx),
            HirExprKind::Try { expr: inner, kind } => {
                self.mono_expr(inner, subst, depth, root, mctx);
                self.mono_try_kind(kind, subst, span);
            }
            HirExprKind::Or {
                expr: inner,
                fallback,
            }
            | HirExprKind::BindElse {
                expr: inner,
                fallback,
            } => {
                self.mono_expr(inner, subst, depth, root, mctx);
                match fallback.as_mut() {
                    HirOrFallback::Default(d) => self.mono_expr(d, subst, depth, root, mctx),
                    HirOrFallback::Block { body, .. } => {
                        self.mono_block(body, subst, depth, root, mctx);
                    }
                }
            }
            _ => {}
        }
    }

    fn mono_string_parts(
        &mut self,
        parts: &mut [HirStringPart],
        subst: &[(TypeParamId, Type)],
        depth: usize,
        root: Option<Span>,
        mctx: &mut MonoCtx<'_>,
    ) {
        for part in parts {
            match part {
                HirStringPart::Literal(_) => {}
                HirStringPart::Expr {
                    expr, format_fn, ..
                } => {
                    self.mono_expr(expr, subst, depth, root, mctx);
                    let call_root = root.unwrap_or(expr.span);
                    if let Some(fid) = self.find_user_format_fn(&expr.ty) {
                        if mctx
                            .templates
                            .get(fid.0)
                            .is_some_and(|f| f.is_generic_template)
                        {
                            let owner_args = match expr.ty.peel_alias() {
                                Type::Struct(sid) => self.struct_defs[sid.0]
                                    .template
                                    .as_ref()
                                    .map(|(_, args)| args.clone())
                                    .unwrap_or_default(),
                                Type::Enum(eid) => self.enum_defs[eid.0]
                                    .template
                                    .as_ref()
                                    .map(|(_, args)| args.clone())
                                    .unwrap_or_default(),
                                _ => Vec::new(),
                            };
                            *format_fn = Some(self.queue_mono_fn(
                                fid,
                                &owner_args,
                                depth + 1,
                                expr.span,
                                call_root,
                                mctx,
                            ));
                        } else {
                            *format_fn = Some(fid);
                        }
                    } else {
                        *format_fn = None;
                    }
                }
                HirStringPart::DebugExpr { expr, .. } => {
                    self.mono_expr(expr, subst, depth, root, mctx);
                }
            }
        }
    }

    fn mono_closure(
        &mut self,
        c: &mut HirClosure,
        subst: &[(TypeParamId, Type)],
        depth: usize,
        root: Option<Span>,
        mctx: &mut MonoCtx<'_>,
    ) {
        let span = c.span;
        for p in &mut c.params {
            p.ty = self.substitute_type(&p.ty, subst, span);
        }
        c.return_type = self.substitute_type(&c.return_type, subst, span);
        for l in &mut c.locals {
            l.ty = self.substitute_type(&l.ty, subst, span);
        }
        for cap in &mut c.captures {
            cap.ty = self.substitute_type(&cap.ty, subst, span);
        }
        if c.is_own {
            let caps: Vec<(String, Type, Span)> = c
                .captures
                .iter()
                .map(|cap| (cap.name.clone(), cap.ty.clone(), cap.span))
                .collect();
            for (name, ty, cap_span) in caps {
                self.check_own_closure_capture_clonable(&name, &ty, cap_span);
            }
        }
        self.mono_block(&mut c.body, subst, depth, root, mctx);
    }

    fn mono_if_expr(
        &mut self,
        ie: &mut HirIfExpr,
        subst: &[(TypeParamId, Type)],
        depth: usize,
        root: Option<Span>,
        mctx: &mut MonoCtx<'_>,
    ) {
        for br in &mut ie.branches {
            self.mono_expr(&mut br.cond, subst, depth, root, mctx);
            self.mono_expr(&mut br.value, subst, depth, root, mctx);
        }
        self.mono_expr(&mut ie.else_expr, subst, depth, root, mctx);
    }

    fn mono_try_kind(&mut self, kind: &mut HirTryKind, subst: &[(TypeParamId, Type)], span: Span) {
        match kind {
            HirTryKind::Option => {}
            HirTryKind::Result { err_ty } => {
                *err_ty = self.substitute_type(err_ty, subst, span);
            }
            HirTryKind::ResultWrap {
                err_ty,
                target_enum,
                ..
            } => {
                *err_ty = self.substitute_type(err_ty, subst, span);
                if let Type::Enum(new_eid) =
                    self.substitute_type(&Type::Enum(*target_enum), subst, span)
                {
                    *target_enum = new_eid;
                }
            }
            HirTryKind::ResultWrapSet {
                source_enum,
                target_enum,
                ..
            } => {
                if let Type::Enum(new_s) =
                    self.substitute_type(&Type::Enum(*source_enum), subst, span)
                {
                    *source_enum = new_s;
                }
                if let Type::Enum(new_t) =
                    self.substitute_type(&Type::Enum(*target_enum), subst, span)
                {
                    *target_enum = new_t;
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn resolve_concrete_concept_call(
        &mut self,
        concept_id: ConceptId,
        method_idx: usize,
        recv_ty: &Type,
        depth: usize,
        call_span: Span,
        root_call_span: Span,
        mctx: &mut MonoCtx<'_>,
    ) -> Option<FnId> {
        let method_name = self.concept_defs[concept_id.0].methods[method_idx]
            .name
            .clone();
        let found = self.find_concept_method_impl(recv_ty, &method_name)?;
        if mctx
            .templates
            .get(found.0)
            .is_some_and(|f| f.is_generic_template)
        {
            let owner_args = match recv_ty.peel_alias() {
                Type::Struct(sid) => self.struct_defs[sid.0]
                    .template
                    .as_ref()
                    .map(|(_, args)| args.clone())
                    .unwrap_or_default(),
                Type::Enum(eid) => self.enum_defs[eid.0]
                    .template
                    .as_ref()
                    .map(|(_, args)| args.clone())
                    .unwrap_or_default(),
                _ => Vec::new(),
            };
            return Some(self.queue_mono_fn(
                found,
                &owner_args,
                depth,
                call_span,
                root_call_span,
                mctx,
            ));
        }
        Some(found)
    }

    fn mono_eq_fns_in_type(
        &mut self,
        ty: &Type,
        depth: usize,
        span: Span,
        root_call_span: Span,
        mctx: &mut MonoCtx<'_>,
    ) {
        let mut vs = HashSet::new();
        let mut ve = HashSet::new();
        self.mono_eq_fns_in_type_inner(ty, depth, span, root_call_span, mctx, &mut vs, &mut ve);
    }

    #[allow(clippy::too_many_arguments)]
    fn mono_eq_fns_in_type_inner(
        &mut self,
        ty: &Type,
        depth: usize,
        span: Span,
        root_call_span: Span,
        mctx: &mut MonoCtx<'_>,
        vs: &mut HashSet<crate::types::StructId>,
        ve: &mut HashSet<crate::types::EnumId>,
    ) {
        match ty.peel_alias() {
            Type::Struct(sid) => {
                if !vs.insert(*sid) || self.struct_defs[sid.0].is_generic_template {
                    return;
                }
                if let Some(eq_fid) = self.struct_defs[sid.0].eq_fn {
                    if mctx
                        .templates
                        .get(eq_fid.0)
                        .is_some_and(|f| f.is_generic_template)
                        && let Some((_, owner_args)) = self.struct_defs[sid.0].template.clone()
                    {
                        let concrete = self.queue_mono_fn(
                            eq_fid,
                            &owner_args,
                            depth,
                            span,
                            root_call_span,
                            mctx,
                        );
                        self.struct_defs[sid.0].eq_fn = Some(concrete);
                    }
                    return;
                }
                let field_tys: Vec<Type> = self.struct_defs[sid.0]
                    .fields
                    .iter()
                    .map(|f| f.ty.clone())
                    .collect();
                for fty in &field_tys {
                    self.mono_eq_fns_in_type_inner(fty, depth, span, root_call_span, mctx, vs, ve);
                }
            }
            Type::Enum(eid) => {
                if !ve.insert(*eid) || self.enum_defs[eid.0].is_generic_template {
                    return;
                }
                if let Some(eq_fid) = self.enum_defs[eid.0].eq_fn {
                    if mctx
                        .templates
                        .get(eq_fid.0)
                        .is_some_and(|f| f.is_generic_template)
                        && let Some((_, owner_args)) = self.enum_defs[eid.0].template.clone()
                    {
                        let concrete = self.queue_mono_fn(
                            eq_fid,
                            &owner_args,
                            depth,
                            span,
                            root_call_span,
                            mctx,
                        );
                        self.enum_defs[eid.0].eq_fn = Some(concrete);
                    }
                    return;
                }
                let field_tys: Vec<Type> = self.enum_defs[eid.0]
                    .variants
                    .iter()
                    .flat_map(|v| v.fields.iter().map(|f| f.ty.clone()))
                    .collect();
                for fty in &field_tys {
                    self.mono_eq_fns_in_type_inner(fty, depth, span, root_call_span, mctx, vs, ve);
                }
            }
            Type::Distinct(did) => {
                if self.distinct_defs[did.0].eq_fn.is_none() {
                    let base = self.distinct_defs[did.0].base_ty.clone();
                    self.mono_eq_fns_in_type_inner(
                        &base,
                        depth,
                        span,
                        root_call_span,
                        mctx,
                        vs,
                        ve,
                    );
                }
            }
            Type::Option(inner)
            | Type::List(inner)
            | Type::View(inner)
            | Type::Array { elem: inner, .. }
            | Type::Ref(inner)
            | Type::Ptr(inner)
            | Type::MutPtr(inner) => {
                self.mono_eq_fns_in_type_inner(inner, depth, span, root_call_span, mctx, vs, ve);
            }
            Type::Result { ok, err } => {
                self.mono_eq_fns_in_type_inner(ok, depth, span, root_call_span, mctx, vs, ve);
                self.mono_eq_fns_in_type_inner(err, depth, span, root_call_span, mctx, vs, ve);
            }
            _ => {}
        }
    }

    fn mono_hash_fns_in_type(
        &mut self,
        ty: &Type,
        depth: usize,
        span: Span,
        root_call_span: Span,
        mctx: &mut MonoCtx<'_>,
    ) {
        let mut vs = HashSet::new();
        let mut ve = HashSet::new();
        self.mono_hash_fns_in_type_inner(ty, depth, span, root_call_span, mctx, &mut vs, &mut ve);
    }

    #[allow(clippy::too_many_arguments)]
    fn mono_hash_fns_in_type_inner(
        &mut self,
        ty: &Type,
        depth: usize,
        span: Span,
        root_call_span: Span,
        mctx: &mut MonoCtx<'_>,
        vs: &mut HashSet<crate::types::StructId>,
        ve: &mut HashSet<crate::types::EnumId>,
    ) {
        match ty.peel_alias() {
            Type::Struct(sid) => {
                if !vs.insert(*sid) || self.struct_defs[sid.0].is_generic_template {
                    return;
                }
                if let Some(hash_fid) = self.struct_defs[sid.0].hash_fn {
                    if mctx
                        .templates
                        .get(hash_fid.0)
                        .is_some_and(|f| f.is_generic_template)
                        && let Some((_, owner_args)) = self.struct_defs[sid.0].template.clone()
                    {
                        let concrete = self.queue_mono_fn(
                            hash_fid,
                            &owner_args,
                            depth,
                            span,
                            root_call_span,
                            mctx,
                        );
                        self.struct_defs[sid.0].hash_fn = Some(concrete);
                    }
                    return;
                }
                let field_tys: Vec<Type> = self.struct_defs[sid.0]
                    .fields
                    .iter()
                    .map(|f| f.ty.clone())
                    .collect();
                for fty in &field_tys {
                    self.mono_hash_fns_in_type_inner(
                        fty,
                        depth,
                        span,
                        root_call_span,
                        mctx,
                        vs,
                        ve,
                    );
                }
            }
            Type::Enum(eid) => {
                if !ve.insert(*eid) || self.enum_defs[eid.0].is_generic_template {
                    return;
                }
                if let Some(hash_fid) = self.enum_defs[eid.0].hash_fn {
                    if mctx
                        .templates
                        .get(hash_fid.0)
                        .is_some_and(|f| f.is_generic_template)
                        && let Some((_, owner_args)) = self.enum_defs[eid.0].template.clone()
                    {
                        let concrete = self.queue_mono_fn(
                            hash_fid,
                            &owner_args,
                            depth,
                            span,
                            root_call_span,
                            mctx,
                        );
                        self.enum_defs[eid.0].hash_fn = Some(concrete);
                    }
                    return;
                }
                let field_tys: Vec<Type> = self.enum_defs[eid.0]
                    .variants
                    .iter()
                    .flat_map(|v| v.fields.iter().map(|f| f.ty.clone()))
                    .collect();
                for fty in &field_tys {
                    self.mono_hash_fns_in_type_inner(
                        fty,
                        depth,
                        span,
                        root_call_span,
                        mctx,
                        vs,
                        ve,
                    );
                }
            }
            Type::Distinct(did) => {
                if self.distinct_defs[did.0].hash_fn.is_none() {
                    let base = self.distinct_defs[did.0].base_ty.clone();
                    self.mono_hash_fns_in_type_inner(
                        &base,
                        depth,
                        span,
                        root_call_span,
                        mctx,
                        vs,
                        ve,
                    );
                }
            }
            Type::Option(inner)
            | Type::List(inner)
            | Type::View(inner)
            | Type::Array { elem: inner, .. }
            | Type::Ref(inner)
            | Type::Ptr(inner)
            | Type::MutPtr(inner) => {
                self.mono_hash_fns_in_type_inner(inner, depth, span, root_call_span, mctx, vs, ve);
            }
            Type::Result { ok, err } => {
                self.mono_hash_fns_in_type_inner(ok, depth, span, root_call_span, mctx, vs, ve);
                self.mono_hash_fns_in_type_inner(err, depth, span, root_call_span, mctx, vs, ve);
            }
            _ => {}
        }
    }

    fn mono_drop_fns_on_concrete_types(&mut self, mctx: &mut MonoCtx<'_>) {
        for sid_idx in 0..self.struct_defs.len() {
            if self.struct_defs[sid_idx].is_generic_template {
                continue;
            }
            if let Some(drop_fid) = self.struct_defs[sid_idx].drop_fn
                && mctx
                    .templates
                    .get(drop_fid.0)
                    .is_some_and(|f| f.is_generic_template)
                && let Some((_, owner_args)) = self.struct_defs[sid_idx].template.clone()
            {
                let span = self.struct_defs[sid_idx].span;
                let concrete = self.queue_mono_fn(drop_fid, &owner_args, 1, span, span, mctx);
                self.struct_defs[sid_idx].drop_fn = Some(concrete);
            }
        }
        for eid_idx in 0..self.enum_defs.len() {
            if self.enum_defs[eid_idx].is_generic_template {
                continue;
            }
            if let Some(drop_fid) = self.enum_defs[eid_idx].drop_fn
                && mctx
                    .templates
                    .get(drop_fid.0)
                    .is_some_and(|f| f.is_generic_template)
                && let Some((_, owner_args)) = self.enum_defs[eid_idx].template.clone()
            {
                let span = self.enum_defs[eid_idx].span;
                let concrete = self.queue_mono_fn(drop_fid, &owner_args, 1, span, span, mctx);
                self.enum_defs[eid_idx].drop_fn = Some(concrete);
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn mono_clone_fns_in_type(
        &mut self,
        ty: &Type,
        allow_ref_shallow: bool,
        depth: usize,
        span: Span,
        root_call_span: Span,
        mctx: &mut MonoCtx<'_>,
    ) {
        let mut vs = HashSet::new();
        let mut ve = HashSet::new();
        self.mono_clone_fns_in_type_inner(
            ty,
            allow_ref_shallow,
            depth,
            span,
            root_call_span,
            mctx,
            &mut vs,
            &mut ve,
        );
    }

    #[allow(clippy::too_many_arguments)]
    fn mono_clone_fns_in_type_inner(
        &mut self,
        ty: &Type,
        allow_ref_shallow: bool,
        depth: usize,
        span: Span,
        root_call_span: Span,
        mctx: &mut MonoCtx<'_>,
        vs: &mut HashSet<crate::types::StructId>,
        ve: &mut HashSet<crate::types::EnumId>,
    ) {
        match ty.peel_alias() {
            Type::Struct(sid) => {
                if !vs.insert(*sid) || self.struct_defs[sid.0].is_generic_template {
                    return;
                }
                if self.struct_defs[sid.0].clone_fn.is_some()
                    || self.struct_defs[sid.0].try_clone_fn.is_some()
                {
                    if let Some((_, owner_args)) = self.struct_defs[sid.0].template.clone() {
                        if let Some(fid) = self.struct_defs[sid.0].clone_fn
                            && mctx
                                .templates
                                .get(fid.0)
                                .is_some_and(|f| f.is_generic_template)
                        {
                            let concrete = self.queue_mono_fn(
                                fid,
                                &owner_args,
                                depth,
                                span,
                                root_call_span,
                                mctx,
                            );
                            self.struct_defs[sid.0].clone_fn = Some(concrete);
                        }
                        if let Some(fid) = self.struct_defs[sid.0].try_clone_fn
                            && mctx
                                .templates
                                .get(fid.0)
                                .is_some_and(|f| f.is_generic_template)
                        {
                            let concrete = self.queue_mono_fn(
                                fid,
                                &owner_args,
                                depth,
                                span,
                                root_call_span,
                                mctx,
                            );
                            self.struct_defs[sid.0].try_clone_fn = Some(concrete);
                        }
                    }
                    return;
                }
                let field_tys: Vec<Type> = self.struct_defs[sid.0]
                    .fields
                    .iter()
                    .map(|f| f.ty.clone())
                    .collect();
                for fty in &field_tys {
                    self.mono_clone_fns_in_type_inner(
                        fty,
                        allow_ref_shallow,
                        depth,
                        span,
                        root_call_span,
                        mctx,
                        vs,
                        ve,
                    );
                }
            }
            Type::Enum(eid) => {
                if !ve.insert(*eid) || self.enum_defs[eid.0].is_generic_template {
                    return;
                }
                if self.enum_defs[eid.0].clone_fn.is_some()
                    || self.enum_defs[eid.0].try_clone_fn.is_some()
                {
                    if let Some((_, owner_args)) = self.enum_defs[eid.0].template.clone() {
                        if let Some(fid) = self.enum_defs[eid.0].clone_fn
                            && mctx
                                .templates
                                .get(fid.0)
                                .is_some_and(|f| f.is_generic_template)
                        {
                            let concrete = self.queue_mono_fn(
                                fid,
                                &owner_args,
                                depth,
                                span,
                                root_call_span,
                                mctx,
                            );
                            self.enum_defs[eid.0].clone_fn = Some(concrete);
                        }
                        if let Some(fid) = self.enum_defs[eid.0].try_clone_fn
                            && mctx
                                .templates
                                .get(fid.0)
                                .is_some_and(|f| f.is_generic_template)
                        {
                            let concrete = self.queue_mono_fn(
                                fid,
                                &owner_args,
                                depth,
                                span,
                                root_call_span,
                                mctx,
                            );
                            self.enum_defs[eid.0].try_clone_fn = Some(concrete);
                        }
                    }
                    return;
                }
                let field_tys: Vec<Type> = self.enum_defs[eid.0]
                    .variants
                    .iter()
                    .flat_map(|v| v.fields.iter().map(|f| f.ty.clone()))
                    .collect();
                for fty in &field_tys {
                    self.mono_clone_fns_in_type_inner(
                        fty,
                        allow_ref_shallow,
                        depth,
                        span,
                        root_call_span,
                        mctx,
                        vs,
                        ve,
                    );
                }
            }
            Type::Distinct(did) => {
                let base = self.distinct_defs[did.0].base_ty.clone();
                self.mono_clone_fns_in_type_inner(
                    &base,
                    allow_ref_shallow,
                    depth,
                    span,
                    root_call_span,
                    mctx,
                    vs,
                    ve,
                );
            }
            Type::Option(inner)
            | Type::List(inner)
            | Type::View(inner)
            | Type::Array { elem: inner, .. } => {
                self.mono_clone_fns_in_type_inner(
                    inner,
                    allow_ref_shallow,
                    depth,
                    span,
                    root_call_span,
                    mctx,
                    vs,
                    ve,
                );
            }
            Type::Ref(inner) if !allow_ref_shallow => {
                self.mono_clone_fns_in_type_inner(
                    inner,
                    false,
                    depth,
                    span,
                    root_call_span,
                    mctx,
                    vs,
                    ve,
                );
            }
            Type::Result { ok, err } => {
                self.mono_clone_fns_in_type_inner(
                    ok,
                    allow_ref_shallow,
                    depth,
                    span,
                    root_call_span,
                    mctx,
                    vs,
                    ve,
                );
                self.mono_clone_fns_in_type_inner(
                    err,
                    allow_ref_shallow,
                    depth,
                    span,
                    root_call_span,
                    mctx,
                    vs,
                    ve,
                );
            }
            _ => {}
        }
    }
}
