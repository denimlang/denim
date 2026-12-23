//! Field access, enum unit variant paths, indexing, and slicing.

use denim_syntax::Span;
use denim_syntax::ast::{Expr, ExprKind, Ident, TypeExpr, TypeKind};

use crate::diagnostic::SemaError;
use crate::hir::{HirExpr, HirExprKind, HirField, HirIntLit};
use crate::std_lib::StdPkg;
use crate::types::{EnumId, FloatKind, IntKind, StructId, Type, TypeOwner};

use super::Checker;
use super::constructors::expr_to_type_expr;
use super::context::{FnContext, LocalOrigin};
use super::expr::hir_error;
use super::raw_ptr::layout_builtin_name;

impl<'a> Checker<'a> {
    pub(super) fn check_field_expr(
        &mut self,
        object: &Expr,
        field: &Ident,
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if let Some(variant_expr) =
            self.try_check_enum_unit_variant(object, field, span, expected, ctx)
        {
            return variant_expr;
        }
        if let Some(flt_const) = self.try_check_float_const(object, field, span, ctx) {
            return flt_const;
        }
        if let Some(int_const) = self.try_check_int_const(object, field, span, ctx) {
            return int_const;
        }
        if let Some(target_expr) = self.try_check_target_field(object, field, span, ctx) {
            return target_expr;
        }
        if let Some(pkg_expr) = self.try_check_pkg_field_access(object, field, span, ctx) {
            return pkg_expr;
        }
        if let ExprKind::Ident(ty_ident) = &object.kind
            && ty_ident.name == "Alloc"
            && field.name == "none"
            && ctx.lookup(&ty_ident.name).is_none()
            && !ctx.outer_locals.contains_key(&ty_ident.name)
            && !self.const_map.contains_key(&ty_ident.name)
            && !self.global_map.contains_key(&ty_ident.name)
        {
            self.errors.push(
                SemaError::new("`Alloc.none` has been replaced by `mem.none`", span).with_safe_fix(
                    span,
                    "mem.none",
                    "replace `Alloc.none` with `mem.none`",
                ),
            );
            return hir_error(span);
        }

        self.emit_redundant_deref_hint(object);
        let hir_obj = self.check_expr(object, None, ctx);
        if hir_obj.ty.is_error() {
            return hir_error(span);
        }
        let hir_obj = self.auto_deref_ptr(hir_obj);

        let err_before = self.errors.len();
        let res = match self.peel_distinct(&hir_obj.ty).clone() {
            Type::Array { .. } | Type::View(_) | Type::List(_) | Type::String => {
                if field.name == "len" {
                    HirExpr {
                        kind: HirExprKind::Field {
                            object: Box::new(hir_obj),
                            field: HirField::Len,
                        },
                        ty: Type::Int(IntKind::Int),
                        span,
                    }
                } else {
                    let ty_name = self.type_name(&hir_obj.ty);
                    self.errors.push(
                        SemaError::new(
                            format!("`{ty_name}` has no field `{}`", field.name),
                            field.span,
                        )
                        .with_fix("only `.len` is available on arrays, lists, views, and strings"),
                    );
                    hir_error(span)
                }
            }
            Type::Ref(inner) => match self.peel_distinct(&inner).clone() {
                Type::Struct(sid) => {
                    self.check_struct_field_access(hir_obj, sid, true, field, span, ctx)
                }
                _ => {
                    let ty_name = self.type_name(&hir_obj.ty);
                    self.errors.push(SemaError::new(
                        format!("`{ty_name}` has no field `{}`", field.name),
                        field.span,
                    ));
                    hir_error(span)
                }
            },
            Type::Struct(sid)
                if self.struct_defs[sid.0].is_cursor
                    && field.name == "len"
                    && !self.struct_defs[sid.0]
                        .fields
                        .iter()
                        .any(|f| f.name == "len")
                    && self.owner_has_method(TypeOwner::Struct(sid), "list") =>
            {
                let obj_text = self.slice(object.span).to_string();
                let ty_name = self.type_name(&hir_obj.ty);
                self.errors.push(
                    SemaError::new(format!("cursor `{ty_name}` has no `.len`"), field.span)
                        .with_safe_fix(
                            object.span,
                            format!("{obj_text}.list()"),
                            "added `.list()` to take `.len` of cursor",
                        ),
                );
                hir_error(span)
            }
            Type::Struct(sid) => {
                self.check_struct_field_access(hir_obj, sid, false, field, span, ctx)
            }
            _ => {
                let ty_name = self.type_name(&hir_obj.ty);
                self.errors.push(SemaError::new(
                    format!("`{ty_name}` has no field `{}`", field.name),
                    field.span,
                ));
                hir_error(span)
            }
        };
        self.maybe_annotate_hidden_pkg(err_before, object, field.span, "has no field", ctx);
        res
    }

    /// Resolves built-in float constants: `f64.NAN`, `f64.INF`, `f32.NAN`, `f32.INF`.
    fn try_check_float_const(
        &mut self,
        object: &Expr,
        field: &Ident,
        span: Span,
        ctx: &FnContext,
    ) -> Option<HirExpr> {
        let ExprKind::Ident(ty_ident) = &object.kind else {
            return None;
        };
        let kind = FloatKind::from_name(&ty_ident.name)?;
        if ctx.lookup(&ty_ident.name).is_some()
            || ctx.outer_locals.contains_key(&ty_ident.name)
            || self.const_map.contains_key(&ty_ident.name)
            || self.global_map.contains_key(&ty_ident.name)
        {
            return None;
        }
        let bits = match field.name.as_str() {
            "NAN" => kind.nan_bits(),
            "INF" => kind.inf_bits(),
            _ => {
                self.errors.push(
                    SemaError::new(
                        format!("`{}` has no constant `{}`", kind.name(), field.name),
                        field.span,
                    )
                    .with_fix(format!(
                        "available constants on `{}` are `NAN` and `INF`",
                        kind.name()
                    )),
                );
                return Some(hir_error(span));
            }
        };
        Some(HirExpr {
            kind: HirExprKind::FloatLit { bits, kind },
            ty: Type::Float(kind),
            span,
        })
    }

    /// Resolves built-in integer limit constants (`i8.MIN`, `int.MAX`, `T.MIN`/`T.MAX` for `T: Int`).
    fn try_check_int_const(
        &mut self,
        object: &Expr,
        field: &Ident,
        span: Span,
        ctx: &FnContext,
    ) -> Option<HirExpr> {
        let ExprKind::Ident(ty_ident) = &object.kind else {
            return None;
        };
        if ctx.lookup(&ty_ident.name).is_some()
            || ctx.outer_locals.contains_key(&ty_ident.name)
            || self.const_map.contains_key(&ty_ident.name)
            || self.global_map.contains_key(&ty_ident.name)
        {
            return None;
        }
        let (target_ty, type_label, concrete_kind) =
            if let Some(k) = IntKind::from_name(&ty_ident.name) {
                (Type::Int(k), k.name().to_string(), Some(k))
            } else if let Some(tp_ty @ Type::TypeParam { id, .. }) =
                self.lookup_type_param(&ty_ident.name)
                && self.type_param_bound(id) == Some(crate::types::ConceptBound::Int)
            {
                (tp_ty, ty_ident.name.clone(), None)
            } else {
                return None;
            };
        let is_max = match field.name.as_str() {
            "MIN" => false,
            "MAX" => true,
            _ => {
                self.errors.push(
                    SemaError::new(
                        format!("`{type_label}` has no constant `{}`", field.name),
                        field.span,
                    )
                    .with_fix(format!(
                        "available constants on `{type_label}` are `MIN` and `MAX`"
                    )),
                );
                return Some(hir_error(span));
            }
        };
        let lit = match concrete_kind {
            Some(k)
                if k != IntKind::Int || self.active_int_width == crate::types::IntWidth::Pin64 =>
            {
                let v = if is_max {
                    k.max_value_for(self.active_int_width)
                } else {
                    k.min_value_for(self.active_int_width)
                };
                HirIntLit::Val(v)
            }
            _ => {
                if is_max {
                    HirIntLit::Max
                } else {
                    HirIntLit::Min
                }
            }
        };
        Some(HirExpr {
            kind: HirExprKind::IntLit(lit),
            ty: target_ty,
            span,
        })
    }

    /// Resolves built-in `target.os` of type `os.Kind` without requiring `use std.os`.
    fn try_check_target_field(
        &mut self,
        object: &Expr,
        field: &Ident,
        span: Span,
        ctx: &FnContext,
    ) -> Option<HirExpr> {
        let ExprKind::Ident(ident) = &object.kind else {
            return None;
        };
        if ident.name != "target" {
            return None;
        }
        if ctx.lookup("target").is_some()
            || ctx.outer_locals.contains_key("target")
            || self.const_map.contains_key("target")
            || self.global_map.contains_key("target")
            || self.pkg_exports.contains_key("target")
        {
            return None;
        }
        if field.name == "os" {
            let Some(eid) = self.ensure_os_kind_enum() else {
                return Some(hir_error(span));
            };
            return Some(HirExpr {
                kind: HirExprKind::StdIntrinsic {
                    kind: crate::types::StdIntrinsic::TargetOs,
                    args: Vec::new(),
                },
                ty: Type::Enum(eid),
                span,
            });
        }
        self.errors.push(
            SemaError::new(
                format!("`target` has no field `{}`", field.name),
                field.span,
            )
            .with_fix("available field on `target` is `os`"),
        );
        Some(hir_error(span))
    }

    /// Resolves `pkg.item` accesses such as `mem.heap` or `helper.MAX`.
    fn try_check_pkg_field_access(
        &mut self,
        object: &Expr,
        field: &Ident,
        span: Span,
        ctx: &FnContext,
    ) -> Option<HirExpr> {
        let ExprKind::Ident(pkg_ident) = &object.kind else {
            return None;
        };
        if ctx.lookup(&pkg_ident.name).is_some()
            || ctx.outer_locals.contains_key(&pkg_ident.name)
            || self.const_map.contains_key(&pkg_ident.name)
            || self.global_map.contains_key(&pkg_ident.name)
        {
            return None;
        }
        if let Some(exports) = self.pkg_exports.get(&pkg_ident.name).cloned() {
            if exports.is_error {
                return Some(hir_error(span));
            }
            if exports.is_std
                && let Some(std_pkg) = StdPkg::from_name(&pkg_ident.name)
                && let Some(intr) = std_pkg.find_value_intrinsic(&field.name)
            {
                self.mark_pkg_used_at(&pkg_ident.name, pkg_ident.span);
                return Some(HirExpr {
                    kind: HirExprKind::StdIntrinsic {
                        kind: intr.kind,
                        args: Vec::new(),
                    },
                    ty: intr.ty(),
                    span,
                });
            }
            if let Some(&cid) = exports.consts.get(&field.name) {
                self.mark_pkg_used_at(&pkg_ident.name, pkg_ident.span);
                let def_span = self.const_infos[cid.0].span;
                self.record_def(field.span, def_span);
                let ty = self.const_infos[cid.0].ty.clone();
                return Some(HirExpr {
                    kind: HirExprKind::Const(cid),
                    ty,
                    span,
                });
            }
            if let Some(&fid) = exports.fns.get(&field.name) {
                self.mark_pkg_used_at(&pkg_ident.name, pkg_ident.span);
                let def_span = self.fn_sigs[fid.0].span;
                self.record_def(field.span, def_span);
                let sig = &self.fn_sigs[fid.0];
                let fn_ty = Type::Fn {
                    is_mut: false,
                    params: sig
                        .params
                        .iter()
                        .map(|p| crate::types::FnParamType {
                            mode: p.mode,
                            ty: p.ty.clone(),
                        })
                        .collect(),
                    ret: Box::new(sig.return_type.clone()),
                };
                return Some(HirExpr {
                    kind: HirExprKind::FnRef(fid),
                    ty: fn_ty,
                    span,
                });
            }
            if exports.private_names.contains(&field.name) {
                self.errors.push(
                    SemaError::new(
                        format!("`{}.{}` is private", pkg_ident.name, field.name),
                        field.span,
                    )
                    .with_fix(format!(
                        "mark `{}` as `pub` in package `{}`",
                        field.name, pkg_ident.name
                    )),
                );
                return Some(hir_error(span));
            }
            let ty = if let Some(&sid) = exports.structs.get(&field.name) {
                Some(Type::Struct(sid))
            } else if let Some(&eid) = exports.enums.get(&field.name) {
                Some(Type::Enum(eid))
            } else {
                None
            };
            if let Some(ty) = ty {
                self.mark_pkg_used_at(&pkg_ident.name, pkg_ident.span);
                let mut err = SemaError::new(
                    format!("`{}.{}` is a type, not a value", pkg_ident.name, field.name),
                    span,
                );
                if let Some(fix) = self.how_to_make(&ty) {
                    err = err.with_fix(fix);
                }
                self.errors.push(err);
                return Some(hir_error(span));
            }
            self.errors.push(
                SemaError::new(
                    format!("package `{}` has no item `{}`", pkg_ident.name, field.name),
                    field.span,
                )
                .with_fix(format!("check the items exported by `{}`", pkg_ident.name)),
            );
            return Some(hir_error(span));
        }
        if self.report_unimported_pkg(&pkg_ident.name, pkg_ident.span) {
            return Some(hir_error(span));
        }
        None
    }

    /// Plain enum variant construction: `Color.Red`, `Shape.Point`, `fs.Error.NotFound`.
    fn try_check_enum_unit_variant(
        &mut self,
        object: &Expr,
        field: &Ident,
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> Option<HirExpr> {
        let (eid, display_name) = if let ExprKind::Ident(type_ident) = &object.kind {
            if ctx.lookup(&type_ident.name).is_some()
                || self.const_map.contains_key(&type_ident.name)
            {
                return None;
            }
            let (eid, type_def_span) = if let Some(&eid) = self.enum_map.get(&type_ident.name) {
                (eid, self.enum_defs[eid.0].span)
            } else if let Some(td) = self.type_map.get(&type_ident.name)
                && td.distinct_id.is_none()
                && let Type::Enum(eid) = td.base_ty.peel_alias()
            {
                (*eid, td.span)
            } else {
                let core = self.core_exports()?;
                if let Some(&eid) = core.enums.get(&type_ident.name) {
                    (eid, self.enum_defs[eid.0].span)
                } else if let Some(td) = core.types.get(&type_ident.name)
                    && td.distinct_id.is_none()
                    && let Type::Enum(eid) = td.base_ty.peel_alias()
                {
                    (*eid, td.span)
                } else {
                    return None;
                }
            };
            self.record_def(type_ident.span, type_def_span);
            (eid, type_ident.name.clone())
        } else if let ExprKind::Field {
            object: pkg_expr,
            field: enum_ident,
        } = &object.kind
            && let ExprKind::Ident(pkg_ident) = &pkg_expr.kind
            && ctx.lookup(&pkg_ident.name).is_none()
            && !ctx.outer_locals.contains_key(&pkg_ident.name)
        {
            if let Some(exports) = self.pkg_exports.get(&pkg_ident.name) {
                if exports.is_error {
                    return Some(hir_error(span));
                }
                let &eid = exports.enums.get(&enum_ident.name)?;
                self.mark_pkg_used_at(&pkg_ident.name, pkg_ident.span);
                let def_span = self.enum_defs[eid.0].span;
                self.record_def(enum_ident.span, def_span);
                (eid, format!("{}.{}", pkg_ident.name, enum_ident.name))
            } else if self.report_unimported_pkg(&pkg_ident.name, pkg_ident.span) {
                return Some(hir_error(span));
            } else {
                return None;
            }
        } else if let ExprKind::GenericTypeRef(ty_expr) = &object.kind {
            if self
                .try_reparse_generic_type_ref_as_index(ty_expr, ctx)
                .is_some()
            {
                return None;
            }
            let resolved = self.resolve_type(ty_expr);
            if resolved.is_error() {
                return Some(hir_error(span));
            }
            if let Type::Enum(eid) = resolved.peel_alias() {
                let display_name = self.type_name(&resolved);
                (*eid, display_name)
            } else {
                return None;
            }
        } else {
            return None;
        };

        let res = self.resolve_enum_unit_variant(eid, &display_name, field, span);
        if !res.ty.is_error() {
            self.maybe_hint_redundant_enum_name(eid, object.span, field, expected);
        }
        Some(res)
    }

    pub(super) fn check_context_variant_expr(
        &mut self,
        variant: &Ident,
        args: Option<&[denim_syntax::ast::CallArg]>,
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let target_eid =
            expected.and_then(
                |t| match self.peel_distinct(super::lift::peel_lift_target(t)) {
                    Type::Enum(eid) if !self.is_error_set_enum(*eid) => Some(*eid),
                    _ => None,
                },
            );
        let Some(eid) = target_eid else {
            if let Some(call_args) = args {
                self.mark_call_args_used(call_args, ctx);
            }
            let candidates = self.find_enums_with_variant(&variant.name);
            let mut err = SemaError::new(
                format!("cannot tell which enum `.{}` belongs to here", variant.name),
                span,
            );
            if candidates.len() == 1 {
                let ename = &candidates[0];
                let src = self.slice(span);
                if !src.contains(['\n', '\r']) {
                    err = err.with_code_fix(span, format!("{ename}{src}"));
                } else {
                    err = err.with_fix(format!("write `{ename}.{}`", variant.name));
                }
            } else {
                err = err.with_fix(format!(
                    "write the enum name before the dot, e.g. `EnumName.{}`",
                    variant.name
                ));
            }
            self.errors.push(err);
            return hir_error(span);
        };
        let ename = self.enum_names[eid.0].clone();
        if let Some(call_args) = args {
            let Some(v_idx) = self.enum_defs[eid.0]
                .variants
                .iter()
                .position(|v| v.name == variant.name)
            else {
                self.mark_call_args_used(call_args, ctx);
                self.errors.push(
                    SemaError::new(
                        format!("enum `{ename}` has no variant `{}`", variant.name),
                        variant.span,
                    )
                    .with_fix(format!("check the variants defined in `enum {ename}`")),
                );
                return hir_error(span);
            };
            let vspan = self.enum_defs[eid.0].variants[v_idx].span;
            self.record_def(variant.span, vspan);
            return self.check_enum_variant_ctor(eid, v_idx, call_args, span, ctx);
        }
        self.resolve_enum_unit_variant(eid, &ename, variant, span)
    }

    pub(super) fn find_enums_with_variant(&self, variant_name: &str) -> Vec<String> {
        let mut found = Vec::new();
        for (ename, &eid) in &self.enum_map {
            if !self.is_error_set_enum(eid)
                && self.enum_defs[eid.0]
                    .variants
                    .iter()
                    .any(|v| v.name == variant_name)
            {
                found.push(ename.clone());
            }
        }
        for (pkg, exports) in &self.pkg_exports {
            for (ename, &eid) in &exports.enums {
                if !self.is_error_set_enum(eid)
                    && self.enum_defs[eid.0]
                        .variants
                        .iter()
                        .any(|v| v.name == variant_name)
                {
                    found.push(format!("{pkg}.{ename}"));
                }
            }
        }
        found.sort();
        found.dedup();
        found
    }

    pub(super) fn maybe_hint_redundant_enum_name(
        &mut self,
        eid: EnumId,
        qualifier_span: Span,
        variant: &Ident,
        expected: Option<&Type>,
    ) {
        if self.checking_std_pkg.is_some()
            || self.is_error_set_enum(eid)
            || self.suppress_lit_conv_hint
        {
            return;
        }
        let Some(exp_ty) = expected else {
            return;
        };
        let Type::Enum(exp_eid) = self.peel_distinct(super::lift::peel_lift_target(exp_ty)) else {
            return;
        };
        if *exp_eid != eid {
            return;
        }
        let qual_text = self.slice(qualifier_span).trim();
        if qual_text.is_empty() || qual_text.contains(['\n', '\r']) {
            return;
        }
        self.hints.push(
            SemaError::hint(
                format!(
                    "`{qual_text}` is not needed here; write `.{}`",
                    variant.name
                ),
                qualifier_span,
            )
            .with_safe_fix(
                qualifier_span,
                "",
                format!("removed redundant `{qual_text}`"),
            ),
        );
    }

    fn resolve_enum_unit_variant(
        &mut self,
        eid: EnumId,
        type_name: &str,
        field: &Ident,
        span: Span,
    ) -> HirExpr {
        if let Some(v_idx) = self.enum_defs[eid.0]
            .variants
            .iter()
            .position(|v| v.name == field.name)
        {
            let vspan = self.enum_defs[eid.0].variants[v_idx].span;
            self.record_def(field.span, vspan);
            let vdef = &self.enum_defs[eid.0].variants[v_idx];
            if !vdef.fields.is_empty() {
                let count = vdef.fields.len();
                let arg_s = if count == 1 {
                    "1 argument".to_string()
                } else {
                    format!("{count} arguments")
                };
                self.errors.push(
                    SemaError::new(format!("`{type_name}.{}` needs {arg_s}", field.name), span)
                        .with_fix(format!("write `{type_name}.{}(...)`", field.name)),
                );
                return hir_error(span);
            }
            return HirExpr {
                kind: HirExprKind::EnumVariant {
                    enum_id: eid,
                    variant_idx: v_idx,
                    args: Vec::new(),
                },
                ty: Type::Enum(eid),
                span,
            };
        }
        self.errors.push(
            SemaError::new(
                format!("enum `{type_name}` has no variant `{}`", field.name),
                field.span,
            )
            .with_fix(format!("check the variants defined in `enum {type_name}`")),
        );
        hir_error(span)
    }

    fn check_struct_field_access(
        &mut self,
        hir_obj: HirExpr,
        sid: StructId,
        through_ref: bool,
        field: &Ident,
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let sdef = &self.struct_defs[sid.0];
        if let Some((idx, fdef)) = sdef
            .fields
            .iter()
            .enumerate()
            .find(|(_, f)| f.name == field.name)
        {
            if sdef.pkg != self.active_pkg_prefix()
                && fdef.vis != denim_syntax::ast::Visibility::Pub
            {
                let sname = self.struct_names[sid.0].clone();
                let fname = fdef.name.clone();
                self.errors.push(
                    SemaError::new(
                        format!("field `{fname}` of `{sname}` is private"),
                        field.span,
                    )
                    .with_fix(format!(
                        "mark `pub {fname}: ...` in `{sname}`, or use a `pub fn` accessor"
                    )),
                );
                return hir_error(span);
            }
            let ty = fdef.ty.clone();
            let fspan = fdef.span;
            self.record_def(field.span, fspan);
            let base = if through_ref {
                let deref_span = hir_obj.span;
                HirExpr {
                    kind: HirExprKind::RefDeref(Box::new(hir_obj)),
                    ty: Type::Struct(sid),
                    span: deref_span,
                }
            } else {
                hir_obj
            };
            let base_ref = base.clone();
            let field_expr = HirExpr {
                kind: HirExprKind::Field {
                    object: Box::new(base),
                    field: HirField::StructField(idx),
                },
                ty,
                span,
            };
            self.degrade_mut_ptr_field(field_expr, &base_ref, ctx)
        } else {
            let sname = sdef.name.clone();
            self.errors.push(SemaError::new(
                format!("struct `{sname}` has no field `{}`", field.name),
                field.span,
            ));
            hir_error(span)
        }
    }

    pub(super) fn local_decl_span(name: &str, ctx: &FnContext) -> Option<Span> {
        if let Some(lid) = ctx.lookup(name) {
            return Some(ctx.locals[lid.0].span);
        }
        ctx.outer_locals.get(name).map(|o| o.span)
    }

    pub(super) fn local_word(name: &str, ctx: &FnContext) -> &'static str {
        let is_param = match ctx.lookup(name) {
            Some(lid) => ctx.local_origins.get(lid.0) == Some(&LocalOrigin::Param),
            None => ctx
                .outer_locals
                .get(name)
                .is_some_and(|o| o.origin == LocalOrigin::Param),
        };
        if is_param { "parameter" } else { "local" }
    }

    pub(super) fn maybe_annotate_hidden_pkg(
        &mut self,
        err_before: usize,
        expr: &Expr,
        member_span: Span,
        needle: &str,
        ctx: &FnContext,
    ) {
        if self.errors.len() > err_before
            && let Some(err) = self.errors.get(err_before)
            && err.span == member_span
            && err.message.contains(needle)
            && let ExprKind::Ident(id) = &expr.kind
            && self.pkg_exports.contains_key(&id.name)
            && let Some(decl_span) = Self::local_decl_span(&id.name, ctx)
        {
            self.mark_pkg_used(&id.name);
            let word = Self::local_word(&id.name, ctx);
            let orig = self.errors[err_before].clone();
            self.errors[err_before] = orig
                .with_secondary(
                    decl_span,
                    format!(
                        "`{}` here is the {word} from line {{line}}, which hides package `{}`",
                        id.name, id.name
                    ),
                )
                .with_hint(format!("rename the {word}"));
        }
    }

    fn owner_has_method(&self, owner: TypeOwner, name: &str) -> bool {
        let lookup = self
            .owner_type_bindings(owner)
            .map_or(owner, |(tmpl, _)| tmpl);
        self.method_map.contains_key(&(lookup, name.to_string()))
    }

    fn report_cursor_index(&mut self, hir_obj: &HirExpr, obj_span: Span, span: Span) -> HirExpr {
        let obj_text = self.slice(obj_span).to_string();
        let ty_name = self.type_name(&hir_obj.ty);
        self.errors.push(
            SemaError::new(format!("cannot index into cursor `{ty_name}`"), span).with_safe_fix(
                obj_span,
                format!("{obj_text}.list()"),
                "added `.list()` to index cursor",
            ),
        );
        hir_error(span)
    }

    pub(super) fn check_index_or_slice_expr(
        &mut self,
        object: &Expr,
        index: &Expr,
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if let ExprKind::Ident(ident) = &object.kind
            && let Some(name) = layout_builtin_name(&ident.name)
            && !self.is_user_value(&ident.name, ctx)
        {
            self.report_layout_builtin_misuse(name, span, Some(index), ctx);
            return hir_error(span);
        }
        if let ExprKind::Ident(ident) = &object.kind
            && ident.name.starts_with(|c: char| c.is_ascii_uppercase())
            && self.names_a_type(&ident.name, ctx)
        {
            let whole = Expr {
                kind: ExprKind::Index {
                    object: Box::new(object.clone()),
                    index: Box::new(index.clone()),
                },
                span,
            };
            let index_is_value =
                matches!(&index.kind, ExprKind::Ident(id) if self.is_value_ident(&id.name, ctx));
            match expr_to_type_expr(&whole) {
                Some(ty_expr) if !index_is_value => self.report_type_as_value(&ty_expr, span),
                _ => self.report_value_in_brackets(ident, index, span, ctx),
            }
            return hir_error(span);
        }
        self.emit_redundant_deref_hint(object);
        let hir_obj = self.check_expr(object, None, ctx);
        if hir_obj.ty.is_error() {
            return hir_error(span);
        }
        let hir_obj = self.auto_deref_ptr(hir_obj);

        let is_range = matches!(index.kind, ExprKind::Range { .. });
        let (fixed_len, elem_ty, _is_view_base, is_string_base) =
            match self.peel_distinct(&hir_obj.ty).clone() {
                Type::Array { len, elem } => (Some(len), *elem, false, false),
                Type::View(elem) => (None, *elem, true, false),
                Type::List(elem) => (None, *elem, false, false),
                Type::String if is_range => (None, Type::Int(IntKind::U8), true, true),
                Type::String => {
                    return self.report_string_index(object.span, index.span, span);
                }
                Type::Struct(sid)
                    if self.struct_defs[sid.0].is_cursor
                        && self.owner_has_method(TypeOwner::Struct(sid), "list") =>
                {
                    return self.report_cursor_index(&hir_obj, object.span, span);
                }
                _ => {
                    let ty_name = self.type_name(&hir_obj.ty);
                    self.errors.push(
                        SemaError::new(format!("cannot index into `{ty_name}`"), object.span)
                            .with_fix(
                                "only arrays `[N]T`, lists `[..]T`, and views `[]T` can be indexed",
                            ),
                    );
                    return hir_error(span);
                }
            };

        if let ExprKind::Range {
            start,
            end,
            inclusive,
        } = &index.kind
        {
            let int_ty = Type::Int(IntKind::Int);
            let h_start = start.as_deref().map(|s| {
                let e = self.check_expr(s, Some(&int_ty), ctx);
                Box::new(self.coerce_or_error(e, &int_ty))
            });
            let h_end = end.as_deref().map(|e_ast| {
                let e = self.check_expr(e_ast, Some(&int_ty), ctx);
                Box::new(self.coerce_or_error(e, &int_ty))
            });

            if let Some(arr_len) = fixed_len {
                self.check_const_slice_bounds(
                    arr_len,
                    h_start.as_deref(),
                    h_end.as_deref(),
                    *inclusive,
                    index.span,
                );
            }

            let slice_ty = if is_string_base {
                Type::String
            } else {
                Type::View(Box::new(elem_ty))
            };
            return HirExpr {
                kind: HirExprKind::Slice {
                    object: Box::new(hir_obj),
                    start: h_start,
                    end: h_end,
                    inclusive: *inclusive,
                },
                ty: slice_ty,
                span,
            };
        }

        let int_ty = Type::Int(IntKind::Int);
        let h_idx = self.check_expr(index, Some(&int_ty), ctx);
        let coerced_idx = self.coerce_or_error(h_idx, &int_ty);

        if let Some(arr_len) = fixed_len {
            self.check_const_index_bounds(arr_len, &coerced_idx, index.span);
        }

        HirExpr {
            kind: HirExprKind::Index {
                object: Box::new(hir_obj),
                index: Box::new(coerced_idx),
            },
            ty: elem_ty,
            span,
        }
    }

    fn report_string_index(&mut self, obj_span: Span, idx_span: Span, span: Span) -> HirExpr {
        let mut err = SemaError::new("cannot index into `string`", span);
        if let (Some(obj_src), Some(idx_src)) = (
            self.source.get(obj_span.start..obj_span.end),
            self.source.get(idx_span.start..idx_span.end),
        ) {
            err = err
                .with_code_fix(span, format!("[]u8({obj_src})[{idx_src}]"))
                .with_fix(
                    "strings are UTF-8 bytes; use `[]u8(s)[i]` for byte access or `s[a..b]` for a slice",
                );
        } else {
            err = err.with_fix(
                "strings are UTF-8 bytes; use `[]u8(s)[i]` for byte access or `s[a..b]` for a slice",
            );
        }
        self.errors.push(err);
        hir_error(span)
    }

    fn check_const_index_bounds(&mut self, arr_len: usize, coerced_idx: &HirExpr, idx_span: Span) {
        let Some(idx_val) = self.eval_hir_const_int(coerced_idx) else {
            return;
        };
        let len_i128 = i128::try_from(arr_len).unwrap_or(i128::MAX);
        if idx_val < 0 || idx_val >= len_i128 {
            let msg = if idx_val < 0 {
                format!("index `{idx_val}` cannot be negative")
            } else {
                format!("index `{idx_val}` is past the end of this array (length {arr_len})")
            };
            let fix = if arr_len == 0 {
                "this array is empty and has no elements".to_string()
            } else {
                format!("use an index in `0..{arr_len}`")
            };
            self.errors
                .push(SemaError::new(msg, idx_span).with_fix(fix));
        }
    }

    pub(super) fn try_reparse_generic_type_ref_as_index(
        &self,
        ty_expr: &TypeExpr,
        ctx: &FnContext,
    ) -> Option<Expr> {
        let is_value = match &ty_expr.kind {
            TypeKind::Generic(g) if g.args.len() == 1 => self.is_value_ident(&g.name.name, ctx),
            TypeKind::Qualified(q) if q.args.len() == 1 => {
                self.is_value_ident(&q.pkg.name, ctx)
                    || self
                        .pkg_exports
                        .get(&q.pkg.name)
                        .is_some_and(|exports| exports.consts.contains_key(&q.name.name))
            }
            _ => false,
        };
        if !is_value {
            return None;
        }
        type_expr_to_value_expr(ty_expr)
    }

    pub(super) fn is_value_ident(&self, name: &str, ctx: &FnContext) -> bool {
        ctx.lookup(name).is_some()
            || ctx.outer_locals.contains_key(name)
            || self.const_map.contains_key(name)
            || self.global_map.contains_key(name)
    }
}

pub(super) fn type_expr_to_value_expr(ty: &TypeExpr) -> Option<Expr> {
    match &ty.kind {
        TypeKind::Named(id) => Some(Expr {
            kind: ExprKind::Ident(id.clone()),
            span: id.span,
        }),
        TypeKind::Qualified(q) if q.args.is_empty() => Some(Expr {
            kind: ExprKind::Field {
                object: Box::new(Expr {
                    kind: ExprKind::Ident(q.pkg.clone()),
                    span: q.pkg.span,
                }),
                field: q.name.clone(),
            },
            span: ty.span,
        }),
        TypeKind::Qualified(q) if q.args.len() == 1 => {
            let idx = type_expr_to_value_expr(&q.args[0])?;
            let obj = Expr {
                kind: ExprKind::Field {
                    object: Box::new(Expr {
                        kind: ExprKind::Ident(q.pkg.clone()),
                        span: q.pkg.span,
                    }),
                    field: q.name.clone(),
                },
                span: Span::new(q.pkg.span.start, q.name.span.end),
            };
            Some(Expr {
                kind: ExprKind::Index {
                    object: Box::new(obj),
                    index: Box::new(idx),
                },
                span: ty.span,
            })
        }
        TypeKind::Generic(g) if g.args.len() == 1 => {
            let idx = type_expr_to_value_expr(&g.args[0])?;
            let obj = Expr {
                kind: ExprKind::Ident(g.name.clone()),
                span: g.name.span,
            };
            Some(Expr {
                kind: ExprKind::Index {
                    object: Box::new(obj),
                    index: Box::new(idx),
                },
                span: ty.span,
            })
        }
        _ => None,
    }
}
