//! Function signature resolution, `main` validation, body checking, and unused-local reporting.

use std::collections::HashMap;

use proto_syntax::Span;
use proto_syntax::ast::FnDecl;

use crate::diagnostic::SemaError;
use crate::hir::{HirExpr, HirExprKind, HirFn, HirParam, HirReturnRule, HirRule, HirRuleKind};
use crate::types::{FnId, IntKind, Type};

use super::Checker;
use super::context::{FnContext, LocalOrigin, ParamSig};
use super::control_flow::block_always_returns;

impl<'a> Checker<'a> {
    pub(super) fn resolve_fn_signature(&mut self, fid: FnId, decl: &FnDecl) {
        let mut seen: HashMap<String, Span> = HashMap::new();
        let mut params = Vec::with_capacity(decl.params.len());

        for p in &decl.params {
            if p.name.name != "_" {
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

        self.fn_sigs[fid.0].params = params;
        self.fn_sigs[fid.0].return_type = return_type;
        self.resolve_fn_signature_rules(fid, decl);
    }

    pub(super) fn check_main_signature(&mut self, fid: FnId, decl: &FnDecl) {
        let sig = self.fn_sigs[fid.0].clone();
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
                    kind: HirExprKind::IntLit(v),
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

    pub(super) fn check_fn_body(&mut self, fid: FnId, decl: &FnDecl) -> HirFn {
        let sig = self.fn_sigs[fid.0].clone();
        let mut ctx = FnContext::new(sig.owner, sig.receiver, sig.return_type.clone());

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
            ctx.locals[local_id.0].elem_rule = p.elem_rule.clone();
            ctx.local_rules[local_id.0] = p.rule.clone();
            hir_params.push(HirParam {
                local_id,
                mutable: p.mutable,
                mode: p.mode,
                name: p.name.clone(),
                ty: p.ty.clone(),
                rule: p.rule.clone(),
                elem_rule: p.elem_rule.clone(),
                span: p.span,
            });
        }

        let body = self.check_fn_body_block(&decl.body, &mut ctx);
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
            if !matches!(sig.return_type, Type::Void | Type::Error) && !block_always_returns(&body)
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
                }
            }
        }

        HirFn {
            id: fid,
            vis: sig.vis,
            pkg: sig.pkg,
            owner: sig.owner,
            name: sig.name,
            receiver: sig.receiver,
            params: hir_params,
            return_type: sig.return_type,
            return_rule: sig.return_rule,
            top_stmt_count,
            has_loop: false,
            locals: ctx.locals,
            body,
            span: decl.span,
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
