//! Function signature resolution, `main` validation, body checking, and unused-local reporting.

use std::collections::HashMap;

use denim_syntax::Span;
use denim_syntax::ast::FnDecl;

use crate::diagnostic::SemaError;
use crate::hir::{
    HirExpr, HirExprKind, HirFn, HirParam, HirReturnRule, HirRule, HirRuleKind, HirStmt,
    HirStmtKind,
};
use crate::types::{FnId, IntKind, Type};

use super::Checker;
use super::context::{FnContext, LocalOrigin, ParamSig};
use super::control_flow::block_always_returns;
use super::lift::is_result_void;

impl<'a> Checker<'a> {
    pub(super) fn resolve_fn_signature(&mut self, fid: FnId, decl: &FnDecl) {
        let fn_tps = self.register_type_params(&decl.type_params);
        self.fn_sigs[fid.0].type_params = fn_tps.clone();
        if !fn_tps.is_empty() {
            self.push_type_params(&fn_tps);
        }
        let mut seen: HashMap<String, Span> = HashMap::new();
        let mut params = Vec::with_capacity(decl.params.len());

        for p in &decl.params {
            if p.name.name != "_"
                && !self.reject_reserved_builtin_name(&p.name, "a parameter", false)
            {
                if let Some(&prev_span) = seen.get(&p.name.name) {
                    self.errors.push(
                        SemaError::new(
                            format!("parameter `{}` is already declared", p.name.name),
                            p.name.span,
                        )
                        .with_secondary(prev_span, "first declared here")
                        .with_fix("rename one of the parameters"),
                    );
                } else {
                    seen.insert(p.name.name.clone(), p.name.span);
                }
            }
            let ty = self.resolve_type(&p.ty);
            params.push(ParamSig {
                mutable: p.mutable,
                mode: p.mode,
                name: p.name.name.clone(),
                ty,
                rule: None,
                elem_rule: None,
                span: p.span,
                name_span: p.name.span,
            });
        }

        let return_type = match &decl.return_type {
            Some(rt) => {
                if let Some((ok_ast, err_span)) = super::error_sets::split_inferred_result_type(rt)
                {
                    let ok_ty = self.resolve_type_inner(ok_ast, true);
                    if ok_ty.is_error() {
                        Type::Error
                    } else {
                        let errset_eid = self.alloc_inferred_error_enum(fid, err_span);
                        self.inferred_err_fns.insert(
                            fid,
                            super::error_sets::InferredErrInfo {
                                enum_id: errset_eid,
                                ok_ty: ok_ty.clone(),
                                err_span,
                                is_test_block: false,
                            },
                        );
                        Type::Result {
                            ok: Box::new(ok_ty),
                            err: Box::new(Type::Enum(errset_eid)),
                        }
                    }
                } else {
                    self.resolve_return_type(rt)
                }
            }
            None => Type::Void,
        };
        if let Some(rt) = &decl.return_type {
            self.check_no_writable_view_struct_returned(&return_type, rt.span);
        }

        self.fn_sigs[fid.0].params = params;
        self.fn_sigs[fid.0].return_type = return_type;
        self.resolve_fn_signature_rules(fid, decl);
        if !fn_tps.is_empty() {
            self.pop_type_params();
        }
    }

    pub(super) fn check_main_signature(&mut self, fid: FnId, decl: &FnDecl) {
        let sig = self.fn_sigs[fid.0].clone();
        if decl.is_unsafe {
            self.errors.push(
                SemaError::new("`main` cannot be declared `unsafe`", decl.name.span).with_fix(
                    "remove `unsafe` from `main` and use an `unsafe { ... }` block inside",
                ),
            );
        }
        if !sig.params.is_empty() {
            self.errors.push(
                SemaError::new("`main` takes no parameters", decl.name.span)
                    .with_fix("write `fn main()` and use `os.args()` or `print(...)`"),
            );
        }

        let is_exit_code_ty = |t: &Type| {
            matches!(
                t,
                Type::Void | Type::Int(IntKind::Int | IntKind::U8) | Type::Error
            )
        };
        let valid_ret = is_exit_code_ty(&sig.return_type)
            || matches!(
                &sig.return_type,
                Type::Result { ok, .. } if is_exit_code_ty(ok)
            );

        if !valid_ret {
            self.errors.push(
                SemaError::new(
                    format!(
                        "`main` cannot return `{}`",
                        self.type_name(&sig.return_type)
                    ),
                    decl.return_type.as_ref().map_or(decl.name.span, |t| t.span),
                )
                .with_fix(
                    "use `fn main()`, `fn main() -> u8`, `fn main() -> int`, or `fn main() -> Result[void, E]` / `Result[u8, E]` / `Result[int, E]`",
                ),
            );
        } else if sig.return_rule.is_none() {
            let needs_int_rule = sig.return_type == Type::Int(IntKind::Int);
            let needs_result_int_rule = matches!(
                &sig.return_type,
                Type::Result { ok, .. } if **ok == Type::Int(IntKind::Int)
            );
            if needs_int_rule || needs_result_int_rule {
                let ret_span = decl.return_type.as_ref().map_or(decl.name.span, |t| t.span);
                let lit = |v: i128| HirExpr {
                    kind: HirExprKind::IntLit(crate::hir::HirIntLit::Val(v)),
                    ty: Type::Int(IntKind::Int),
                    span: ret_span,
                };
                let rule = HirRule {
                    kind: HirRuleKind::Range {
                        lo: Box::new(lit(0)),
                        hi: Box::new(lit(255)),
                        inclusive: true,
                    },
                    text: "result in 0..=255".to_string(),
                    span: ret_span,
                };
                self.fn_sigs[fid.0].return_rule = Some(if needs_result_int_rule {
                    HirReturnRule::ResultOk(rule)
                } else {
                    HirReturnRule::Value(rule)
                });
            }
        }
    }

    fn check_fn_body_return(
        &mut self,
        sig: &super::context::FnSigInfo,
        decl: &FnDecl,
        body: &mut crate::hir::HirBlock,
    ) {
        if is_result_void(&sig.return_type) && !block_always_returns(body) {
            let end_span = Span::new(decl.body.span.end.saturating_sub(1), decl.body.span.end);
            body.stmts.push(HirStmt {
                kind: HirStmtKind::Return(Some(HirExpr {
                    kind: HirExprKind::ResultOk(None),
                    ty: sig.return_type.clone(),
                    span: end_span,
                })),
                span: end_span,
            });
        } else if !matches!(sig.return_type, Type::Void | Type::Error)
            && !block_always_returns(body)
        {
            if sig.return_type == Type::Never {
                self.errors.push(
                    SemaError::new(
                        format!("`{}` returns `never` and cannot reach the end", sig.name),
                        decl.name.span,
                    )
                    .with_fix(
                        "end every path with `os.exit(...)`, `panic(...)`, or an infinite loop",
                    ),
                );
            } else {
                let ret_name = self.type_name(&sig.return_type);
                let art = super::a_or_an(&ret_name);
                self.errors.push(
                    SemaError::new(
                        format!(
                            "`{}` can reach the end without returning {art} `{ret_name}`",
                            sig.name
                        ),
                        decl.name.span,
                    )
                    .with_fix(format!(
                        "add `return ...` returning `{ret_name}` on every path"
                    )),
                );
                self.note_trailing_call(decl.name.span, body);
            }
        }
    }

    pub(super) fn check_fn_body(&mut self, fid: FnId, decl: &FnDecl) -> HirFn {
        let sig = self.fn_sigs[fid.0].clone();
        let mut owner_tps = Vec::new();
        if let Some(owner) = sig.owner {
            match owner {
                crate::types::TypeOwner::Struct(sid) => {
                    owner_tps = self.struct_defs[sid.0].type_params.clone();
                }
                crate::types::TypeOwner::Enum(eid) => {
                    owner_tps = self.enum_defs[eid.0].type_params.clone();
                }
                _ => {}
            }
        }
        if !owner_tps.is_empty() {
            self.push_type_params(&owner_tps);
        }
        if !sig.type_params.is_empty() {
            self.push_type_params(&sig.type_params);
        }

        let mut predecided: HashMap<Span, (Type, Span)> = HashMap::new();
        let mut decider_spans: Vec<Span> = Vec::new();
        let mut final_out = None;
        for pass in 0..8 {
            let err_len = self.errors.len();
            let hint_len = self.hints.len();
            let def_len = self.definitions.len();
            if let Some(info) = self.inferred_err_fns.get(&fid) {
                self.enum_defs[info.enum_id.0].variants.clear();
            }

            let mut ctx = FnContext::new(sig.owner, sig.receiver, sig.return_type.clone());
            ctx.in_unsafe = sig.is_unsafe;
            ctx.predecided_locals = predecided.clone();
            ctx.decider_spans = decider_spans.clone();

            let mut hir_params = Vec::with_capacity(sig.params.len());
            for p in &sig.params {
                let local_id = ctx.declare_with_mode(
                    p.name.clone(),
                    p.mutable,
                    p.mode,
                    p.ty.clone(),
                    p.span,
                    LocalOrigin::Param,
                );
                ctx.set_name_span(local_id, p.name_span);
                self.record_def(p.name_span, p.name_span);
                let elem_rule = p
                    .elem_rule
                    .clone()
                    .or_else(|| self.collection_type_elem_rule(&p.ty));
                ctx.locals[local_id.0].elem_rule = elem_rule.clone();
                ctx.local_rules[local_id.0] = p.rule.clone();
                hir_params.push(HirParam {
                    local_id,
                    mutable: p.mutable,
                    mode: p.mode,
                    name: p.name.clone(),
                    ty: p.ty.clone(),
                    rule: p.rule.clone(),
                    elem_rule,
                    enters_type_param: p.mode == denim_syntax::ast::ParamMode::Own
                        && p.ty.contains_type_param(),
                    span: p.span,
                });
            }

            let body = self.check_fn_body_block(&decl.body, &mut ctx);
            let mut changed = false;
            for pend in ctx.pending_locals.values() {
                if let Some((ty, use_span)) = &pend.decided
                    && predecided.get(&pend.decl_span).map(|(t, _)| t) != Some(ty)
                {
                    predecided.insert(pend.decl_span, (ty.clone(), *use_span));
                    if let Some(ds) = pend.decider_span {
                        decider_spans.push(ds);
                    }
                    changed = true;
                }
            }
            if !changed
                && ctx.pending_locals.values().any(|p| {
                    p.decided.is_none()
                        && matches!(
                            p.kind,
                            super::first_use::PendingKind::EmptyList
                                | super::first_use::PendingKind::NoneLit
                        )
                })
            {
                for pend in ctx.pending_locals.values() {
                    if pend.decided.is_none()
                        && pend.kind == super::first_use::PendingKind::ForRangeLit
                    {
                        predecided.insert(
                            pend.decl_span,
                            (Type::Int(crate::types::IntKind::Int), pend.decl_span),
                        );
                        changed = true;
                    }
                }
            }
            if changed && pass + 1 < 8 {
                self.errors.truncate(err_len);
                self.hints.truncate(hint_len);
                self.definitions.truncate(def_len);
                continue;
            }
            self.finish_pending_locals(&ctx);
            self.annotate_decided_local_errors(err_len, &ctx);
            self.emit_redundant_decl_hints(&ctx);
            final_out = Some((ctx, hir_params, body));
            break;
        }
        let (ctx, hir_params, mut body) = final_out.expect("at least one pass");
        for &sp in &ctx.local_name_spans {
            self.record_def(sp, sp);
        }
        let top_stmt_count = if sig.owner.is_none() && sig.name == "main" {
            0
        } else {
            self.analyze_fn_top_contracts(sig.vis, &body, &ctx)
        };

        if let Some(info) = self.inferred_err_fns.get(&fid).cloned() {
            self.finalize_inferred_error_fn(decl, &info);
        }

        if !ctx.reported_implicit_return {
            self.report_unused_locals(&ctx);
            self.check_fn_body_return(&sig, decl, &mut body);
        }
        self.check_return_field_vs_defer(&body, &ctx);

        if !sig.type_params.is_empty() {
            self.pop_type_params();
        }
        if !owner_tps.is_empty() {
            self.pop_type_params();
        }

        HirFn {
            id: fid,
            vis: sig.vis,
            pkg: sig.pkg,
            owner: sig.owner,
            name: sig.name,
            is_unsafe: sig.is_unsafe,
            type_params: sig.type_params,
            is_generic_template: sig.is_generic_template,
            c_name: None,
            instantiated_from: None,
            receiver: sig.receiver,
            params: hir_params,
            return_type: sig.return_type,
            return_rule: sig.return_rule,
            top_stmt_count,
            has_loop: false,
            locals: ctx.locals,
            body,
            int_width: self.active_int_width,
            span: decl.span,
        }
    }

    fn check_return_field_vs_defer(&mut self, body: &crate::hir::HirBlock, ctx: &FnContext) {
        let mut active_defers: Vec<(crate::types::LocalId, Span)> = Vec::new();
        self.check_return_field_vs_defer_block(body, ctx, &mut active_defers);
    }

    fn check_return_field_vs_defer_block(
        &mut self,
        block: &crate::hir::HirBlock,
        ctx: &FnContext,
        active_defers: &mut Vec<(crate::types::LocalId, Span)>,
    ) {
        let saved = active_defers.len();
        for stmt in &block.stmts {
            match &stmt.kind {
                HirStmtKind::Defer(defer_blk) => {
                    let defer_span = stmt.span;
                    crate::hir_walk::walk_block_exprs(defer_blk, &mut |e| {
                        if let HirExprKind::Local(lid) = e.kind {
                            active_defers.push((lid, defer_span));
                        }
                    });
                }
                HirStmtKind::Return(Some(expr)) => {
                    self.check_return_field_against_defers(expr, ctx, active_defers);
                }
                HirStmtKind::If {
                    branches,
                    else_block,
                } => {
                    for br in branches {
                        self.check_return_field_vs_defer_block(&br.body, ctx, active_defers);
                    }
                    if let Some(eb) = else_block {
                        self.check_return_field_vs_defer_block(eb, ctx, active_defers);
                    }
                }
                HirStmtKind::For { body, .. }
                | HirStmtKind::With { body, .. }
                | HirStmtKind::WithContext { body, .. } => {
                    self.check_return_field_vs_defer_block(body, ctx, active_defers);
                }
                HirStmtKind::Switch(sw) => {
                    for arm in &sw.cases {
                        self.check_return_field_vs_defer_block(&arm.body, ctx, active_defers);
                    }
                }
                _ => {}
            }
        }
        active_defers.truncate(saved);
    }

    fn check_return_field_against_defers(
        &mut self,
        expr: &HirExpr,
        ctx: &FnContext,
        active_defers: &[(crate::types::LocalId, Span)],
    ) {
        if active_defers.is_empty() {
            return;
        }
        let mut val = expr;
        while let HirExprKind::OptionSome(inner)
        | HirExprKind::ResultOk(Some(inner))
        | HirExprKind::ResultErr(inner) = &val.kind
        {
            val = inner;
        }
        if !self.is_owning_type(&val.ty) {
            return;
        }
        let mut cur = val;
        let mut saw_field = false;
        while let HirExprKind::Field {
            object,
            field: crate::hir::HirField::StructField(_),
        } = &cur.kind
        {
            saw_field = true;
            cur = object;
        }
        if !saw_field {
            return;
        }
        let HirExprKind::Local(lid) = cur.kind else {
            return;
        };
        let is_owned_local = !(ctx.local_origins[lid.0] == LocalOrigin::Param
            && ctx.locals[lid.0].mode != denim_syntax::ast::ParamMode::Own)
            && !ctx.read_locals.contains(&lid);
        if !is_owned_local {
            return;
        }
        if let Some(&(_, defer_span)) = active_defers.iter().find(|(id, _)| *id == lid) {
            let name = &ctx.locals[lid.0].name;
            let ret_text = self.slice(val.span).trim();
            self.errors.push(
                SemaError::new(
                    format!("cannot return `{ret_text}` while a `defer` still reads `{name}`"),
                    val.span,
                )
                .with_secondary(defer_span, format!("`defer` reads `{name}` here"))
                .with_hint(format!(
                    "call `{ret_text}.clone()` or finish reading `{name}` before returning"
                )),
            );
        }
    }

    pub(super) fn report_unused_locals(&mut self, ctx: &FnContext) {
        for (idx, local) in ctx.locals.iter().enumerate() {
            if !ctx.local_used[idx]
                && ctx.local_origins[idx] != LocalOrigin::Param
                && local.name != "_"
                && !local.ty.is_error()
            {
                let mut err = SemaError::hint(
                    format!("unused local variable `{}`", local.name),
                    local.span,
                );
                if !ctx.local_written[idx] && ctx.local_origins[idx] != LocalOrigin::ForMut {
                    err = err.with_safe_fix(
                        ctx.local_decl_spans[idx],
                        "_",
                        format!("renamed `{}` to `_`", local.name),
                    );
                    if local.name.starts_with('_') {
                        err = err.with_hint("only `_` discards; a leading `_` is part of the name");
                    }
                } else if local.name.starts_with('_') {
                    err = err.with_hint(
                        "name it `_` (only `_` discards; a leading `_` is part of the name)",
                    );
                } else {
                    err = err.with_hint("name it `_`");
                }
                self.hints.push(err);
            }
        }
    }
}
