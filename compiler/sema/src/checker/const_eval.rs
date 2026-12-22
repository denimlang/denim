//! Compile-time constant dependency resolution, evaluation, and bounds checking.

use std::collections::{HashMap, HashSet};

use denim_syntax::Span;
use denim_syntax::ast::{
    BinaryOp, ConstDecl, Expr, ExprKind, StringPart, TypeExpr, TypeKind, UnaryOp,
};

use crate::diagnostic::SemaError;
use crate::hir::{ConstValue, HirConst, HirExpr, HirExprKind};
use crate::types::{ConstId, EnumId, FloatKind, IntKind, StructId, Type};

use super::Checker;
use super::context::{EvalState, FnContext, PendingConsts};
use super::std_pkgs::PkgExports;

impl<'a> Checker<'a> {
    fn declared_int_kind(ty: Option<&TypeExpr>) -> Option<IntKind> {
        match ty.map(|t| &t.kind) {
            Some(TypeKind::Named(id)) => IntKind::from_name(&id.name),
            _ => None,
        }
    }

    pub(super) fn eval_const_decl_int(
        &mut self,
        idx: usize,
        const_ast: &[(usize, ConstId, &ConstDecl)],
        state: &mut [EvalState],
    ) -> Option<i128> {
        let (_, cid, decl) = const_ast[idx];
        match state[idx] {
            EvalState::Done => match &self.const_infos[cid.0].const_val {
                Some(ConstValue::Int(v)) => Some(*v),
                _ => None,
            },
            EvalState::Visiting => {
                self.errors.push(
                    SemaError::new(
                        format!("constant `{}` refers to itself in a cycle", decl.name.name),
                        decl.name.span,
                    )
                    .with_fix(format!(
                        "define `{}` without depending on itself",
                        decl.name.name
                    )),
                );
                None
            }
            EvalState::Unvisited => {
                state[idx] = EvalState::Visiting;
                let expected_kind = Self::declared_int_kind(decl.ty.as_ref());
                let val = self
                    .try_eval_const_int_typed(&decl.value, expected_kind, Some((const_ast, state)))
                    .map(|(v, _)| v);
                if let Some(v) = val {
                    self.const_infos[cid.0].const_val = Some(ConstValue::Int(v));
                }
                state[idx] = EvalState::Done;
                val
            }
        }
    }

    pub(super) fn try_eval_const_int(
        &mut self,
        expr: &Expr,
        pending_consts: Option<PendingConsts<'_, '_>>,
    ) -> Option<i128> {
        self.try_eval_const_int_typed(expr, None, pending_consts)
            .map(|(v, _)| v)
    }

    fn try_eval_const_int_call(
        &mut self,
        callee: &Expr,
        arg: &Expr,
        pending_consts: Option<PendingConsts<'_, '_>>,
    ) -> Option<(i128, Option<IntKind>)> {
        let ExprKind::Ident(id) = &callee.kind else {
            return None;
        };
        let (target_k, rule) = if let Some(k) = IntKind::from_name(&id.name) {
            (k, None)
        } else {
            let td = self.type_map.get(&id.name)?;
            (self.underlying_int_kind(&td.base_ty)?, td.rule.clone())
        };
        let (v, _) = self.try_eval_const_int_typed(arg, Some(target_k), pending_consts)?;
        let conv = if target_k.is_wrapping() {
            target_k.wrap_value(v)
        } else if target_k.fits_i128_for(v, self.active_int_width) {
            v
        } else {
            return None;
        };
        if let Some(r) = &rule
            && self.eval_const_rule_violation(r, conv)
        {
            return None;
        }
        Some((conv, Some(target_k)))
    }

    fn try_eval_const_int_typed(
        &mut self,
        expr: &Expr,
        expected_kind: Option<IntKind>,
        pending_consts: Option<PendingConsts<'_, '_>>,
    ) -> Option<(i128, Option<IntKind>)> {
        match &expr.kind {
            ExprKind::IntLit(v) => Some((i128::try_from(*v).ok()?, expected_kind)),
            ExprKind::Group(inner) => {
                self.try_eval_const_int_typed(inner, expected_kind, pending_consts)
            }
            ExprKind::Ident(id) => {
                let cid = *self.const_map.get(&id.name)?;
                let def_span = self.const_infos[cid.0].span;
                self.record_def(id.span, def_span);
                let local_idx = pending_consts
                    .as_ref()
                    .and_then(|(const_ast, _)| const_ast.iter().position(|(_, c, _)| *c == cid));
                let c_kind =
                    if let (Some(l_idx), Some((const_ast, _))) = (local_idx, &pending_consts) {
                        Self::declared_int_kind(const_ast[l_idx].2.ty.as_ref())
                    } else {
                        self.const_infos[cid.0].ty.as_int()
                    };
                let v = if let (Some(l_idx), Some((const_ast, state))) = (local_idx, pending_consts)
                {
                    self.eval_const_decl_int(l_idx, const_ast, state)?
                } else {
                    match &self.const_infos[cid.0].const_val {
                        Some(ConstValue::Int(v)) => *v,
                        _ => return None,
                    }
                };
                Some((v, c_kind.or(expected_kind)))
            }
            ExprKind::Field { object, field } => {
                let ExprKind::Ident(pkg_ident) = &object.kind else {
                    return None;
                };
                let exports = self.pkg_exports.get(&pkg_ident.name)?;
                let &cid = exports.consts.get(&field.name)?;
                self.mark_pkg_used_at(&pkg_ident.name, pkg_ident.span);
                let def_span = self.const_infos[cid.0].span;
                self.record_def(field.span, def_span);
                let c_kind = self.const_infos[cid.0].ty.as_int();
                let v = match &self.const_infos[cid.0].const_val {
                    Some(ConstValue::Int(v)) => *v,
                    _ => return None,
                };
                Some((v, c_kind.or(expected_kind)))
            }
            ExprKind::Call { callee, args } if args.len() == 1 => {
                self.try_eval_const_int_call(callee, &args[0].value, pending_consts)
            }
            ExprKind::Unary { op, expr: inner } => {
                let (v, inner_k) =
                    self.try_eval_const_int_typed(inner, expected_kind, pending_consts)?;
                let k = inner_k.or(expected_kind);
                let out = match op {
                    UnaryOp::Neg => v.checked_neg()?,
                    UnaryOp::BitNot => match k {
                        Some(ik) if !ik.is_signed() => ik.wrap_value(!v),
                        _ => !v,
                    },
                    UnaryOp::Not | UnaryOp::Deref => return None,
                };
                Some((out, k))
            }
            ExprKind::Binary { op, lhs, rhs } => {
                let ((a, lk), (b, rk)) = if let Some((const_ast, state)) = pending_consts {
                    let l = self.try_eval_const_int_typed(
                        lhs,
                        expected_kind,
                        Some((const_ast, state)),
                    )?;
                    let r = self.try_eval_const_int_typed(
                        rhs,
                        expected_kind,
                        Some((const_ast, state)),
                    )?;
                    (l, r)
                } else {
                    let l = self.try_eval_const_int_typed(lhs, expected_kind, None)?;
                    let r = self.try_eval_const_int_typed(rhs, expected_kind, None)?;
                    (l, r)
                };
                let k = match (lk, rk, expected_kind) {
                    (Some(a_k), Some(b_k), _) => {
                        IntKind::common_widened(a_k, b_k).or(expected_kind)
                    }
                    (Some(k), None, _) | (None, Some(k), _) => Some(k),
                    (None, None, ek) => ek,
                };
                let out = eval_const_binary_int(*op, k, a, b, self.active_int_width)?;
                Some((out, k))
            }
            _ => None,
        }
    }

    pub(super) fn collect_const_deps(
        &self,
        expr: &Expr,
        const_ast: &[(usize, ConstId, &ConstDecl)],
        deps: &mut Vec<usize>,
    ) {
        let mut stack = vec![expr];
        while let Some(e) = stack.pop() {
            match &e.kind {
                ExprKind::Ident(id) => {
                    if let Some(&cid) = self.const_map.get(&id.name)
                        && let Some(local_idx) = const_ast.iter().position(|(_, c, _)| *c == cid)
                        && !deps.contains(&local_idx)
                    {
                        deps.push(local_idx);
                    }
                }
                ExprKind::Group(inner)
                | ExprKind::Unary { expr: inner, .. }
                | ExprKind::Try(inner)
                | ExprKind::Ref(inner)
                | ExprKind::Weak(inner)
                | ExprKind::Own(inner) => stack.push(inner),
                ExprKind::Closure(_) => {}
                ExprKind::Binary { lhs, rhs, .. } => {
                    stack.push(rhs);
                    stack.push(lhs);
                }
                ExprKind::Call { callee, args } => {
                    for arg in args.iter().rev() {
                        stack.push(&arg.value);
                    }
                    stack.push(callee);
                }
                ExprKind::MethodCall { receiver, args, .. } => {
                    for arg in args.iter().rev() {
                        stack.push(&arg.value);
                    }
                    stack.push(receiver);
                }
                ExprKind::Field { object, .. } => stack.push(object),
                ExprKind::Index { object, index } => {
                    stack.push(index);
                    stack.push(object);
                }
                ExprKind::ArrayLit(elems) => {
                    for elem in elems.iter().rev() {
                        stack.push(elem);
                    }
                }
                ExprKind::StructLit { fields, .. } => {
                    for f in fields.iter().rev() {
                        stack.push(&f.value);
                    }
                }
                ExprKind::ListLit(lit) => {
                    for elem in lit.elems.iter().rev() {
                        stack.push(elem);
                    }
                }
                ExprKind::TypeConv(tc) => {
                    for arg in tc.args.iter().rev() {
                        stack.push(&arg.value);
                    }
                }
                ExprKind::PrefixBracket(pb) => {
                    if let denim_syntax::ast::PrefixBracketKind::Array(len) = &pb.kind {
                        stack.push(len);
                    }
                }
                ExprKind::StringInterp(parts) => {
                    for p in parts.iter().rev() {
                        if let StringPart::Expr { expr: inner, .. }
                        | StringPart::DebugExpr { expr: inner, .. } = p
                        {
                            stack.push(inner);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_const_in_order(
        &mut self,
        idx: usize,
        const_ast: &[(usize, ConstId, &ConstDecl)],
        declared_const_tys: &[Option<Type>],
        const_deps: &[Vec<usize>],
        file_imports: &[HashMap<String, PkgExports>],
        state: &mut [EvalState],
        slots: &mut [Option<HirConst>],
    ) {
        match state[idx] {
            EvalState::Done => return,
            EvalState::Visiting => {
                let (_, cid, decl) = const_ast[idx];
                // Avoid duplicate cycle error if Pass 2a already emitted one for this const.
                let already_reported = self
                    .errors
                    .iter()
                    .any(|e| e.span == decl.name.span && e.message.contains("cycle"));
                if !already_reported {
                    self.errors.push(
                        SemaError::new(
                            format!("constant `{}` refers to itself in a cycle", decl.name.name),
                            decl.name.span,
                        )
                        .with_fix(format!(
                            "define `{}` without depending on itself",
                            decl.name.name
                        )),
                    );
                }
                self.const_infos[cid.0].ty = Type::Error;
                return;
            }
            EvalState::Unvisited => {}
        }

        state[idx] = EvalState::Visiting;
        for &dep in &const_deps[idx] {
            self.check_const_in_order(
                dep,
                const_ast,
                declared_const_tys,
                const_deps,
                file_imports,
                state,
                slots,
            );
        }
        let (f_idx, cid, decl) = const_ast[idx];
        self.activate_file(file_imports, f_idx);
        let hc = self.check_const_decl(cid, decl, declared_const_tys[idx].clone());
        slots[idx] = Some(hc);
        state[idx] = EvalState::Done;
    }

    fn check_const_decl(
        &mut self,
        cid: ConstId,
        decl: &ConstDecl,
        declared_ty: Option<Type>,
    ) -> HirConst {
        let errors_before = self.errors.len();
        let mut ctx = FnContext::new(None, None, Type::Void);
        // Restored, not cleared: checking a value can load a package with constants of its own.
        let outer = self.global_value.replace((decl.value.span, true));
        let value = self.check_expr(&decl.value, declared_ty.as_ref(), &mut ctx);
        self.global_value = outer;
        let final_ty = match declared_ty.clone() {
            Some(dt) if !dt.is_error() => {
                if !value.ty.is_error() && value.ty != dt {
                    self.coerce_or_error(value, &dt)
                } else {
                    value
                }
            }
            _ => value,
        };

        let ty = final_ty.ty.clone();
        let check_ty = if !ty.is_error() {
            Some((&ty, Some(&final_ty)))
        } else {
            declared_ty
                .as_ref()
                .filter(|dt| !dt.is_error())
                .map(|dt| (dt, None))
        };
        let type_ok =
            check_ty.is_none_or(|(ct, val_opt)| self.check_const_value_type(ct, val_opt, decl));

        let is_valid_const = type_ok && self.validate_const_expr(&final_ty, &decl.name.name);
        let const_val = if is_valid_const {
            self.eval_hir_const_value(&final_ty)
        } else {
            None
        };
        let mut elem_rule = decl
            .ty
            .as_ref()
            .and_then(|ty_ast| self.extract_elem_rule(ty_ast, &ty, &mut ctx))
            .or_else(|| self.collection_type_elem_rule(&final_ty.ty));
        let mut elem_rule_inferred = false;
        if is_valid_const && self.errors.len() == errors_before {
            if let Some(ref rule) = elem_rule {
                self.validate_const_elem_rule(&final_ty, rule);
            } else {
                elem_rule = self.infer_const_int_array_elem_rule(&final_ty, &ty, decl.span);
                elem_rule_inferred = elem_rule.is_some();
            }
        }

        self.const_infos[cid.0].ty = ty.clone();
        self.const_infos[cid.0].elem_rule = elem_rule.clone();
        self.const_infos[cid.0].elem_rule_inferred = elem_rule_inferred;
        self.const_infos[cid.0].const_val = const_val.clone();

        HirConst {
            id: cid,
            vis: decl.vis,
            pkg: self.active_pkg_prefix(),
            name: decl.name.name.clone(),
            ty,
            elem_rule,
            value: final_ty,
            const_val,
            span: decl.span,
        }
    }

    fn check_const_value_type(
        &mut self,
        outer_ty: &Type,
        value: Option<&HirExpr>,
        decl: &ConstDecl,
    ) -> bool {
        let mut visited_s = HashSet::new();
        let mut visited_e = HashSet::new();
        let Some(bad) = self.find_bad_const_type(outer_ty, value, &mut visited_s, &mut visited_e)
        else {
            return true;
        };
        let outer_name = self.type_name(outer_ty);
        let leaf_name = self.type_name(&bad.leaf_ty);
        let path_desc = if bad.field_path.is_empty() {
            format!(" (`{leaf_name}`)")
        } else {
            format!(" (`{}: {leaf_name}`)", bad.field_path.join("."))
        };
        let is_nested = bad.is_nested;
        let err = match bad.kind {
            ConstTypeReject::Capability => {
                let msg = if is_nested {
                    format!(
                        "`{outer_name}` holds a capability{path_desc} and cannot be stored in a `const`"
                    )
                } else {
                    format!("`{outer_name}` cannot be stored in a `const`")
                };
                SemaError::new(msg, decl.name.span)
                    .with_fix("use the runtime context or pass the capability as a parameter")
            }
            ConstTypeReject::View => {
                let msg = if is_nested {
                    format!(
                        "`{outer_name}` holds a view{path_desc} and cannot be stored in a `const`"
                    )
                } else {
                    format!("`{outer_name}` is a view and cannot be stored in a `const`")
                };
                SemaError::new(msg, decl.name.span)
                    .with_fix("use a fixed array `[N]T` or `string` instead of a view")
            }
            ConstTypeReject::List { elem, inferred_len } => {
                let elem_name = self.type_name(&elem);
                let arr_ty = match inferred_len {
                    Some(n) => format!("[{n}]{elem_name}"),
                    None => format!("[N]{elem_name}"),
                };
                let msg = if is_nested {
                    let at = if bad.field_path.is_empty() {
                        format!("`{leaf_name}`")
                    } else {
                        format!("`{}` of type `{leaf_name}`", bad.field_path.join("."))
                    };
                    format!(
                        "`{outer_name}` holds {at}, which owns memory and cannot be stored in a `const`"
                    )
                } else {
                    format!("`{outer_name}` owns memory and cannot be stored in a `const`")
                };
                // A fixed array only stands in for a list that has elements of its own.
                let hint = if inferred_len.is_some_and(|n| n > 0) {
                    format!("use a fixed array `{arr_ty}`")
                } else {
                    self.mut_global_hint(&decl.name.name, decl.ty.as_ref(), outer_ty, &decl.value)
                };
                SemaError::new(msg, decl.name.span).with_fix(hint)
            }
            ConstTypeReject::Fn => {
                let msg = if is_nested {
                    format!(
                        "`{outer_name}` holds a function or closure{path_desc} and cannot be stored in a `const`"
                    )
                } else {
                    format!("`{outer_name}` cannot be stored in a `const`")
                };
                SemaError::new(msg, decl.name.span).with_fix("declare a top-level `fn` instead")
            }
            ConstTypeReject::SyncCell => {
                let msg = if is_nested {
                    format!(
                        "`{outer_name}` holds `{leaf_name}`{path_desc} and cannot be stored in a `const`"
                    )
                } else {
                    format!("`{outer_name}` cannot be stored in a `const`")
                };
                SemaError::new(msg, decl.name.span).with_fix(format!(
                    "declare a mutable global `mut {} := ...` instead",
                    decl.name.name
                ))
            }
            ConstTypeReject::OwnedResource => {
                let msg = if is_nested {
                    format!(
                        "`{outer_name}` holds `{leaf_name}`{path_desc}, which owns resources and cannot be stored in a `const`"
                    )
                } else {
                    format!("`{outer_name}` owns resources and cannot be stored in a `const`")
                };
                SemaError::new(msg, decl.name.span)
            }
            ConstTypeReject::NonValue => SemaError::new(
                format!("`{outer_name}` cannot be stored in a `const`"),
                decl.name.span,
            ),
        };
        self.errors.push(err);
        false
    }

    pub(super) fn find_bad_const_type(
        &self,
        ty: &Type,
        value: Option<&HirExpr>,
        visited_s: &mut HashSet<StructId>,
        visited_e: &mut HashSet<EnumId>,
    ) -> Option<BadConstType> {
        let value = peel_const_distinct_expr(value);
        match ty.peel_alias() {
            Type::Int(_)
            | Type::Float(_)
            | Type::Bool
            | Type::String
            | Type::Never
            | Type::Error => None,
            Type::Cap(_) => Some(BadConstType::leaf(ty.clone(), ConstTypeReject::Capability)),
            Type::View(_)
            | Type::Ptr(_)
            | Type::MutPtr(_)
            | Type::RawPtr(_)
            | Type::RawMutPtr(_) => Some(BadConstType::leaf(ty.clone(), ConstTypeReject::View)),
            Type::List(elem) => {
                let inferred_len = match value.map(|v| &v.kind) {
                    Some(HirExprKind::ListLit { elems, .. }) => Some(elems.len()),
                    Some(HirExprKind::ListZero { .. }) => Some(0),
                    _ => None,
                };
                Some(BadConstType::leaf(
                    ty.clone(),
                    ConstTypeReject::List {
                        elem: (**elem).clone(),
                        inferred_len,
                    },
                ))
            }
            Type::Fn { .. } => Some(BadConstType::leaf(ty.clone(), ConstTypeReject::Fn)),
            Type::Lock(_) | Type::Atomic(_) => {
                Some(BadConstType::leaf(ty.clone(), ConstTypeReject::SyncCell))
            }
            Type::Ref(_) | Type::Weak(_) => Some(BadConstType::leaf(
                ty.clone(),
                ConstTypeReject::OwnedResource,
            )),
            Type::Void | Type::TypeParam { .. } => {
                Some(BadConstType::leaf(ty.clone(), ConstTypeReject::NonValue))
            }
            Type::Array { elem, .. } => {
                let elem_expr = match value.map(|v| &v.kind) {
                    Some(HirExprKind::ArrayLit(elems)) => elems.first(),
                    _ => None,
                };
                self.find_bad_const_type(elem, elem_expr, visited_s, visited_e)
                    .map(BadConstType::nested)
            }
            Type::Option(inner) => {
                let inner_expr = match value.map(|v| &v.kind) {
                    Some(HirExprKind::OptionSome(e)) => Some(e.as_ref()),
                    _ => None,
                };
                self.find_bad_const_type(inner, inner_expr, visited_s, visited_e)
                    .map(BadConstType::nested)
            }
            Type::Result { ok, err } => {
                let (ok_expr, err_expr) = match value.map(|v| &v.kind) {
                    Some(HirExprKind::ResultOk(Some(e))) => (Some(e.as_ref()), None),
                    Some(HirExprKind::ResultErr(e)) => (None, Some(e.as_ref())),
                    _ => (None, None),
                };
                if !matches!(ok.peel_alias(), Type::Void) {
                    let mut s_ok = visited_s.clone();
                    let mut e_ok = visited_e.clone();
                    if let Some(b) = self.find_bad_const_type(ok, ok_expr, &mut s_ok, &mut e_ok) {
                        return Some(b.nested());
                    }
                }
                self.find_bad_const_type(err, err_expr, visited_s, visited_e)
                    .map(BadConstType::nested)
            }
            Type::Distinct(did) => {
                let d = self.distinct_defs.get(did.0)?;
                self.find_bad_const_type(&d.repr_ty, value, visited_s, visited_e)
            }
            Type::Struct(sid) => {
                if !visited_s.insert(*sid) {
                    return None;
                }
                let s = self.struct_defs.get(sid.0)?;
                if s.is_resource {
                    return Some(BadConstType::leaf(
                        ty.clone(),
                        ConstTypeReject::OwnedResource,
                    ));
                }
                let lit_fields = match value.map(|v| &v.kind) {
                    Some(HirExprKind::StructLit { fields, .. }) => Some(fields.as_slice()),
                    _ => None,
                };
                for (f_idx, f) in s.fields.iter().enumerate() {
                    let f_expr = lit_fields
                        .and_then(|fs| fs.iter().find(|(i, _)| *i == f_idx).map(|(_, e)| e));
                    if let Some(b) = self.find_bad_const_type(&f.ty, f_expr, visited_s, visited_e) {
                        return Some(b.with_field(f.name.clone()));
                    }
                }
                None
            }
            Type::Enum(eid) => {
                if !visited_e.insert(*eid) {
                    return None;
                }
                let e = self.enum_defs.get(eid.0)?;
                if e.drop_fn.is_some() {
                    return Some(BadConstType::leaf(
                        ty.clone(),
                        ConstTypeReject::OwnedResource,
                    ));
                }
                for (v_idx, v) in e.variants.iter().enumerate() {
                    let lit_args = match value.map(|val| &val.kind) {
                        Some(HirExprKind::EnumVariant {
                            variant_idx, args, ..
                        }) if *variant_idx == v_idx => Some(args.as_slice()),
                        _ => None,
                    };
                    for (f_idx, f) in v.fields.iter().enumerate() {
                        let a_expr = lit_args.and_then(|as_| as_.get(f_idx));
                        if let Some(b) =
                            self.find_bad_const_type(&f.ty, a_expr, visited_s, visited_e)
                        {
                            return Some(b.with_field(format!("{}.{}", v.name, f.name)));
                        }
                    }
                }
                None
            }
            Type::Alias { .. } => unreachable!("peeled above"),
        }
    }

    fn infer_const_int_array_elem_rule(
        &self,
        expr: &HirExpr,
        ty: &Type,
        span: Span,
    ) -> Option<crate::hir::HirRule> {
        let Type::Array { elem, len } = ty.peel_alias() else {
            return None;
        };
        if *len == 0 {
            return None;
        }
        let Type::Int(k) = elem.peel_alias() else {
            return None;
        };
        if k.is_wrapping() {
            return None;
        }
        let (min_v, max_v) = match &expr.kind {
            HirExprKind::ArrayLit(elems) if !elems.is_empty() => {
                let mut lo = i128::MAX;
                let mut hi = i128::MIN;
                for e in elems {
                    let ConstValue::Int(v) = self.eval_hir_const_value(e)? else {
                        return None;
                    };
                    lo = lo.min(v);
                    hi = hi.max(v);
                }
                (lo, hi)
            }
            HirExprKind::ArrayZero { .. } => (0, 0),
            _ => return None,
        };
        if *k != IntKind::Int && min_v == k.min_value() && max_v == k.max_value() {
            return None;
        }
        let elem_ty = Type::Int(*k);
        let lo_expr = HirExpr {
            kind: HirExprKind::IntLit(crate::hir::HirIntLit::Val(min_v)),
            ty: elem_ty.clone(),
            span,
        };
        let hi_expr = HirExpr {
            kind: HirExprKind::IntLit(crate::hir::HirIntLit::Val(max_v)),
            ty: elem_ty,
            span,
        };
        Some(crate::hir::HirRule {
            kind: crate::hir::HirRuleKind::Range {
                lo: Box::new(lo_expr),
                hi: Box::new(hi_expr),
                inclusive: true,
            },
            text: format!("element in {min_v}..={max_v}"),
            span,
        })
    }

    fn validate_const_elem_rule(&mut self, expr: &HirExpr, rule: &crate::hir::HirRule) {
        match &expr.kind {
            HirExprKind::ArrayLit(elems) => {
                for elem in elems {
                    if let Some(ConstValue::Int(v)) = self.eval_hir_const_value(elem) {
                        self.check_const_int_against_rule(v, rule, elem.span);
                    }
                }
            }
            HirExprKind::ArrayZero { .. } => {
                self.check_const_int_against_rule(0, rule, expr.span);
            }
            _ => {}
        }
    }

    fn check_const_int_against_rule(&mut self, v: i128, rule: &crate::hir::HirRule, span: Span) {
        let ok = match &rule.kind {
            crate::hir::HirRuleKind::Cmp { op, rhs } => {
                let Some(ConstValue::Int(r)) = self.eval_hir_const_value(rhs) else {
                    return;
                };
                match op {
                    BinaryOp::Lt => v < r,
                    BinaryOp::LtEq => v <= r,
                    BinaryOp::Gt => v > r,
                    BinaryOp::GtEq => v >= r,
                    BinaryOp::Eq => v == r,
                    _ => return,
                }
            }
            crate::hir::HirRuleKind::Range { lo, hi, inclusive } => {
                let (Some(ConstValue::Int(l)), Some(ConstValue::Int(h))) =
                    (self.eval_hir_const_value(lo), self.eval_hir_const_value(hi))
                else {
                    return;
                };
                if *inclusive {
                    v >= l && v <= h
                } else {
                    v >= l && v < h
                }
            }
        };
        if !ok {
            self.errors.push(
                SemaError::new(
                    format!("constant value `{v}` violates rule `{}`", rule.text),
                    span,
                )
                .with_fix(format!("use a value that satisfies `{}`", rule.text)),
            );
        }
    }

    fn validate_const_float_conv(
        &mut self,
        expr: &HirExpr,
        inner: &HirExpr,
        to: &Type,
        const_name: &str,
    ) -> bool {
        if !self.validate_const_expr(inner, const_name) {
            return false;
        }
        if let Some(ik) = to.as_int()
            && self.eval_hir_const_value(expr).is_none()
        {
            self.errors.push(
                SemaError::new(
                    format!(
                        "constant `{const_name}` is out of range for `{}`",
                        ik.name()
                    ),
                    expr.span,
                )
                .with_fix(format!(
                    "use a finite value within `{}` ({})",
                    ik.name(),
                    ik.range_desc_for(self.active_int_width)
                )),
            );
            return false;
        }
        true
    }

    fn validate_const_expr(&mut self, expr: &HirExpr, const_name: &str) -> bool {
        if expr.ty.is_error() {
            return false;
        }
        match &expr.kind {
            HirExprKind::IntLit(crate::hir::HirIntLit::Min | crate::hir::HirIntLit::Max) => {
                let bound = if matches!(expr.kind, HirExprKind::IntLit(crate::hir::HirIntLit::Max))
                {
                    "int.MAX"
                } else {
                    "int.MIN"
                };
                self.errors.push(
                    SemaError::new(
                        format!(
                            "`{bound}` depends on target pointer width and cannot be used in `const` `{const_name}`"
                        ),
                        expr.span,
                    )
                    .with_fix(
                        "use a fixed-width integer type or add `targets = [\"64-bit\"]` to `package.toml`",
                    ),
                );
                false
            }
            HirExprKind::IntLit(crate::hir::HirIntLit::Val(_))
            | HirExprKind::FloatLit { .. }
            | HirExprKind::BoolLit(_)
            | HirExprKind::StringLit(_)
            | HirExprKind::Const(_)
            | HirExprKind::ArrayZero { .. }
            | HirExprKind::OptionNone => true,
            HirExprKind::Error => false,
            HirExprKind::FloatConv {
                expr: inner, to, ..
            } => self.validate_const_float_conv(expr, inner, to, const_name),
            HirExprKind::Widen { expr: inner, .. }
            | HirExprKind::Convert { expr: inner, .. }
            | HirExprKind::DistinctCast(inner)
            | HirExprKind::Unary { expr: inner, .. }
            | HirExprKind::OptionSome(inner)
            | HirExprKind::ResultErr(inner) => self.validate_const_expr(inner, const_name),
            HirExprKind::ResultOk(inner) => inner
                .as_deref()
                .is_none_or(|e| self.validate_const_expr(e, const_name)),
            HirExprKind::Binary { lhs, rhs, .. } => {
                let l = self.validate_const_expr(lhs, const_name);
                let r = self.validate_const_expr(rhs, const_name);
                if l && r && expr.ty == Type::Bool && self.eval_hir_const_value(expr).is_none() {
                    self.errors.push(
                        SemaError::new(
                            format!("constant `{const_name}` cannot be evaluated at compile time"),
                            expr.span,
                        )
                        .with_fix("use only scalar literals, constants, and constant operations"),
                    );
                    return false;
                }
                l && r
            }
            HirExprKind::ArrayLit(elems) => {
                let mut ok = true;
                for e in elems {
                    if !self.validate_const_expr(e, const_name) {
                        ok = false;
                    }
                }
                ok
            }
            HirExprKind::StructLit { fields, .. } => {
                let mut ok = true;
                for (_, e) in fields {
                    if !self.validate_const_expr(e, const_name) {
                        ok = false;
                    }
                }
                ok
            }
            HirExprKind::EnumVariant { args, .. } => {
                let mut ok = true;
                for a in args {
                    if !self.validate_const_expr(a, const_name) {
                        ok = false;
                    }
                }
                ok
            }
            _ => {
                self.errors.push(
                    SemaError::new(
                        format!("constant `{const_name}` must be known at compile time"),
                        expr.span,
                    )
                    .with_fix("use literals, other constants, or constant expressions"),
                );
                false
            }
        }
    }

    pub(super) fn eval_hir_const_value(&self, expr: &HirExpr) -> Option<ConstValue> {
        match &expr.kind {
            HirExprKind::IntLit(lit) => lit.as_val().map(ConstValue::Int),
            HirExprKind::FloatLit { bits, kind } => Some(ConstValue::Float(*bits, *kind)),
            HirExprKind::BoolLit(b) => Some(ConstValue::Bool(*b)),
            HirExprKind::StringLit(s) => Some(ConstValue::String(s.clone())),
            HirExprKind::DistinctCast(inner) => self.eval_hir_const_value(inner),
            HirExprKind::Const(cid) => self.const_infos[cid.0].const_val.clone(),
            HirExprKind::FloatConv {
                expr: inner,
                from,
                to,
            } => self.eval_const_float_conv(inner, from, to),
            HirExprKind::Unary {
                op: UnaryOp::Not,
                expr: inner,
            } => match self.eval_hir_const_value(inner)? {
                ConstValue::Bool(b) => Some(ConstValue::Bool(!b)),
                _ => None,
            },
            HirExprKind::Unary {
                op: UnaryOp::Neg,
                expr: inner,
            } if self.peel_distinct(&expr.ty).is_float() => {
                match self.eval_hir_const_value(inner)? {
                    ConstValue::Float(bits, kind) => {
                        Some(ConstValue::Float(bits ^ kind.sign_bit(), kind))
                    }
                    _ => None,
                }
            }
            HirExprKind::Binary { op, lhs, rhs } => match op {
                BinaryOp::And => match (
                    self.eval_hir_const_value(lhs)?,
                    self.eval_hir_const_value(rhs)?,
                ) {
                    (ConstValue::Bool(a), ConstValue::Bool(b)) => Some(ConstValue::Bool(a && b)),
                    _ => None,
                },
                BinaryOp::Or => match (
                    self.eval_hir_const_value(lhs)?,
                    self.eval_hir_const_value(rhs)?,
                ) {
                    (ConstValue::Bool(a), ConstValue::Bool(b)) => Some(ConstValue::Bool(a || b)),
                    _ => None,
                },
                BinaryOp::Lt | BinaryOp::LtEq | BinaryOp::Gt | BinaryOp::GtEq => {
                    if let (Some((a, fk)), Some((b, _))) = (
                        self.eval_hir_const_float(lhs),
                        self.eval_hir_const_float(rhs),
                    ) {
                        return Some(ConstValue::Bool(eval_const_float_cmp(*op, a, b, fk)));
                    }
                    let a = self.eval_hir_const_int(lhs)?;
                    let b = self.eval_hir_const_int(rhs)?;
                    let res = match op {
                        BinaryOp::Lt => a < b,
                        BinaryOp::LtEq => a <= b,
                        BinaryOp::Gt => a > b,
                        BinaryOp::GtEq => a >= b,
                        _ => unreachable!(),
                    };
                    Some(ConstValue::Bool(res))
                }
                BinaryOp::Eq | BinaryOp::NotEq => {
                    if self.find_user_eq_fn(&lhs.ty).is_some()
                        || self.find_user_eq_fn(&rhs.ty).is_some()
                    {
                        return None;
                    }
                    let a = self.eval_hir_const_value(lhs)?;
                    let b = self.eval_hir_const_value(rhs)?;
                    let eq = match (&a, &b) {
                        (ConstValue::Float(ab, fk), ConstValue::Float(bb, _)) => {
                            eval_const_float_cmp(BinaryOp::Eq, *ab, *bb, *fk)
                        }
                        _ => a == b,
                    };
                    Some(ConstValue::Bool(if *op == BinaryOp::Eq { eq } else { !eq }))
                }
                BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div
                    if self.peel_distinct(&expr.ty).is_float() =>
                {
                    let (a, fk) = self.eval_hir_const_float(lhs)?;
                    let (b, _) = self.eval_hir_const_float(rhs)?;
                    Some(ConstValue::Float(eval_const_float_arith(*op, a, b, fk), fk))
                }
                _ => self.eval_hir_const_int(expr).map(ConstValue::Int),
            },
            _ => self.eval_hir_const_int(expr).map(ConstValue::Int),
        }
    }

    fn eval_hir_const_float(&self, expr: &HirExpr) -> Option<(u64, FloatKind)> {
        match self.eval_hir_const_value(expr)? {
            ConstValue::Float(bits, fk) => Some((bits, fk)),
            _ => None,
        }
    }

    fn eval_const_float_conv(&self, inner: &HirExpr, from: &Type, to: &Type) -> Option<ConstValue> {
        match (from.peel_alias(), to.peel_alias()) {
            (Type::Int(_), Type::Float(fk)) => {
                let v = self.eval_hir_const_int(inner)?;
                let bits = match fk {
                    FloatKind::F32 => u64::from((v as f32).to_bits()),
                    FloatKind::F64 => (v as f64).to_bits(),
                };
                Some(ConstValue::Float(bits, *fk))
            }
            (Type::Float(from_f), Type::Float(to_f)) => {
                let (b, _) = self.eval_hir_const_float(inner)?;
                let bits = match (from_f, to_f) {
                    (FloatKind::F32, FloatKind::F64) => {
                        (f64::from(f32::from_bits(b as u32))).to_bits()
                    }
                    (FloatKind::F64, FloatKind::F32) => {
                        u64::from((f64::from_bits(b) as f32).to_bits())
                    }
                    _ => b,
                };
                Some(ConstValue::Float(bits, *to_f))
            }
            (Type::Float(from_f), Type::Int(to_i)) => {
                let (b, _) = self.eval_hir_const_float(inner)?;
                let d = match from_f {
                    FloatKind::F32 => f64::from(f32::from_bits(b as u32)),
                    FloatKind::F64 => f64::from_bits(b),
                };
                if !d.is_finite() {
                    return None;
                }
                let t = d.trunc();
                let lo = to_i.min_value_for(self.active_int_width) as f64;
                let hi = (to_i.max_value_for(self.active_int_width) as f64) + 1.0;
                if !(lo <= t && t < hi) {
                    return None;
                }
                let iv = t as i128;
                to_i.fits_i128_for(iv, self.active_int_width)
                    .then_some(ConstValue::Int(iv))
            }
            _ => None,
        }
    }

    pub(super) fn eval_hir_const_int(&self, expr: &HirExpr) -> Option<i128> {
        match &expr.kind {
            HirExprKind::IntLit(lit) => lit.as_val(),
            HirExprKind::Const(cid) => match &self.const_infos[cid.0].const_val {
                Some(ConstValue::Int(v)) => Some(*v),
                _ => None,
            },
            HirExprKind::Widen { expr: inner, .. } | HirExprKind::DistinctCast(inner) => {
                self.eval_hir_const_int(inner)
            }
            HirExprKind::Convert {
                expr: inner, to, ..
            } => {
                let v = self.eval_hir_const_int(inner)?;
                if to.is_wrapping() {
                    Some(to.wrap_value(v))
                } else if to.fits_i128_for(v, self.active_int_width) {
                    Some(v)
                } else {
                    None
                }
            }
            HirExprKind::Unary { op, expr: inner } => {
                let v = self.eval_hir_const_int(inner)?;
                let k = self.underlying_int_kind(&expr.ty)?;
                match op {
                    UnaryOp::Neg => v.checked_neg(),
                    UnaryOp::BitNot => {
                        if k.is_signed() {
                            Some(!v)
                        } else {
                            Some(k.wrap_value(!v))
                        }
                    }
                    UnaryOp::Not | UnaryOp::Deref => None,
                }
            }
            HirExprKind::Binary { op, lhs, rhs } => {
                let a = self.eval_hir_const_int(lhs)?;
                let b = self.eval_hir_const_int(rhs)?;
                let k = self.underlying_int_kind(&expr.ty)?;
                if k.is_wrapping() {
                    return eval_wrapping_binary_int(*op, k, a, b);
                }
                let raw = match op {
                    BinaryOp::Add => a.checked_add(b)?,
                    BinaryOp::Sub => a.checked_sub(b)?,
                    BinaryOp::Mul => a.checked_mul(b)?,
                    BinaryOp::Div => {
                        if b == 0
                            || (k.is_signed()
                                && a == k.min_value_for(self.active_int_width)
                                && b == -1)
                        {
                            return None;
                        }
                        a.checked_div(b)?
                    }
                    BinaryOp::Rem => {
                        if b == 0 {
                            return None;
                        }
                        if b == -1 { 0 } else { a.checked_rem(b)? }
                    }
                    BinaryOp::BitAnd => a & b,
                    BinaryOp::BitOr => a | b,
                    BinaryOp::BitXor => a ^ b,
                    BinaryOp::Shl => {
                        let sh = u32::try_from(b).ok()?;
                        if sh >= k.bit_width_for(self.active_int_width) {
                            return None;
                        }
                        a.checked_shl(sh)?
                    }
                    BinaryOp::Shr => {
                        let sh = u32::try_from(b).ok()?;
                        if sh >= k.bit_width_for(self.active_int_width) {
                            return None;
                        }
                        a >> sh
                    }
                    _ => return None,
                };
                Some(raw)
            }
            _ => None,
        }
    }

    pub(super) fn report_const_overflow(&mut self, kind: IntKind, span: Span) {
        let mut err = SemaError::new(
            format!(
                "constant overflows `{}` ({})",
                kind.name(),
                kind.range_desc_for(self.active_int_width)
            ),
            span,
        );
        if kind == IntKind::Int && self.active_int_width == crate::types::IntWidth::Portable32Or64 {
            err = err.with_fix("`int` is only guaranteed to be 32 bits; use `i64`");
        } else if matches!(kind, IntKind::I64 | IntKind::U64 | IntKind::Int) {
            err = err.with_fix("reduce the value or use `w64`");
        } else {
            err = err.with_fix("use a wider integer type");
        }
        self.errors.push(err);
    }

    /// Returns `true` if the shift count is valid (or non-constant), `false` if an error was emitted.
    pub(super) fn check_const_shift_count(&mut self, lhs_kind: IntKind, rhs: &HirExpr) -> bool {
        let Some(shift) = self.eval_hir_const_int(rhs) else {
            return true;
        };
        let width = lhs_kind.bit_width_for(self.active_int_width);
        if shift < 0 {
            self.errors.push(
                SemaError::new(
                    format!("shift count `{shift}` cannot be negative"),
                    rhs.span,
                )
                .with_fix(format!("use a shift count in `0..{width}`")),
            );
            return false;
        }
        if shift >= i128::from(width) {
            let fix = if lhs_kind == IntKind::Int
                && self.active_int_width == crate::types::IntWidth::Portable32Or64
            {
                "`int` is only guaranteed to be 32 bits; use a shift count in `0..32`, or use `i64`"
                    .to_string()
            } else if width < 64 {
                format!("use a shift count in `0..{width}` or widen the left value")
            } else {
                "use a shift count in `0..64`".to_string()
            };
            let err = SemaError::new(
                format!(
                    "shift count `{shift}` is too large for `{}` ({width} bits)",
                    lhs_kind.name()
                ),
                rhs.span,
            );
            self.errors.push(err.with_fix(fix));
            return false;
        }
        true
    }

    pub(super) fn check_const_slice_bounds(
        &mut self,
        arr_len: usize,
        start: Option<&HirExpr>,
        end: Option<&HirExpr>,
        inclusive: bool,
        range_span: Span,
    ) {
        let len_i128 = i128::try_from(arr_len).unwrap_or(i128::MAX);
        let lo = start.and_then(|s| self.eval_hir_const_int(s));
        let hi = end.and_then(|e| self.eval_hir_const_int(e));

        if let (Some(s_expr), Some(v)) = (start, lo)
            && (v < 0 || v > len_i128)
        {
            let msg = if v < 0 {
                format!("slice start `{v}` cannot be negative")
            } else {
                format!("slice start `{v}` is past the end of this array (length {arr_len})")
            };
            self.errors.push(
                SemaError::new(msg, s_expr.span)
                    .with_fix(format!("use a start index in `0..={arr_len}`")),
            );
            return;
        }

        if let (Some(e_expr), Some(v)) = (end, hi) {
            let oob = if inclusive {
                v < 0 || v >= len_i128
            } else {
                v < 0 || v > len_i128
            };
            if oob {
                let msg = if v < 0 {
                    format!("slice end `{v}` cannot be negative")
                } else {
                    format!("slice end `{v}` is past the end of this array (length {arr_len})")
                };
                let fix = if inclusive {
                    if arr_len == 0 {
                        "this array is empty and cannot be sliced with `..=`".to_string()
                    } else {
                        format!("use an end index in `0..{arr_len}`")
                    }
                } else {
                    format!("use an end index in `0..={arr_len}`")
                };
                self.errors
                    .push(SemaError::new(msg, e_expr.span).with_fix(fix));
                return;
            }
        }

        if let (Some(l), Some(h)) = (lo, hi)
            && l > h
        {
            self.errors.push(
                SemaError::new(
                    format!("slice start `{l}` is after slice end `{h}`"),
                    range_span,
                )
                .with_fix("make sure the start index is less than or equal to the end index"),
            );
        }
    }
}

fn eval_const_binary_int(
    op: BinaryOp,
    k: Option<IntKind>,
    a: i128,
    b: i128,
    width: crate::types::IntWidth,
) -> Option<i128> {
    if let Some(wk) = k
        && wk.is_wrapping()
    {
        return eval_wrapping_binary_int(op, wk, a, b);
    }
    match op {
        BinaryOp::Add => a.checked_add(b),
        BinaryOp::Sub => a.checked_sub(b),
        BinaryOp::Mul => a.checked_mul(b),
        BinaryOp::Div => {
            if b == 0 {
                return None;
            }
            if let Some(ik) = k
                && ik.is_signed()
                && a == ik.min_value_for(width)
                && b == -1
            {
                return None;
            }
            a.checked_div(b)
        }
        BinaryOp::Rem => {
            if b == 0 {
                return None;
            }
            if b == -1 { Some(0) } else { a.checked_rem(b) }
        }
        BinaryOp::BitAnd => Some(a & b),
        BinaryOp::BitOr => Some(a | b),
        BinaryOp::BitXor => Some(a ^ b),
        BinaryOp::Shl => {
            let sh = u32::try_from(b).ok()?;
            if let Some(ik) = k
                && sh >= ik.bit_width_for(width)
            {
                return None;
            }
            a.checked_shl(sh)
        }
        BinaryOp::Shr => {
            let sh = u32::try_from(b).ok()?;
            if let Some(ik) = k
                && sh >= ik.bit_width_for(width)
            {
                return None;
            }
            a.checked_shr(sh)
        }
        _ => None,
    }
}

pub(super) fn eval_wrapping_binary_int(op: BinaryOp, k: IntKind, a: i128, b: i128) -> Option<i128> {
    let ua = u64::try_from(k.wrap_value(a)).ok()?;
    let ub = u64::try_from(k.wrap_value(b)).ok()?;
    let raw: u64 = match op {
        BinaryOp::Add => ua.wrapping_add(ub),
        BinaryOp::Sub => ua.wrapping_sub(ub),
        BinaryOp::Mul => ua.wrapping_mul(ub),
        BinaryOp::Div => {
            if ub == 0 {
                return None;
            }
            ua / ub
        }
        BinaryOp::Rem => {
            if ub == 0 {
                return None;
            }
            ua % ub
        }
        BinaryOp::BitAnd => ua & ub,
        BinaryOp::BitOr => ua | ub,
        BinaryOp::BitXor => ua ^ ub,
        BinaryOp::Shl => {
            let sh = u32::try_from(b).ok()?;
            if sh >= k.bit_width() {
                return None;
            }
            ua.wrapping_shl(sh)
        }
        BinaryOp::Shr => {
            let sh = u32::try_from(b).ok()?;
            if sh >= k.bit_width() {
                return None;
            }
            ua >> sh
        }
        _ => return None,
    };
    Some(k.wrap_value(i128::from(raw)))
}

fn eval_const_float_cmp(op: BinaryOp, a_bits: u64, b_bits: u64, kind: FloatKind) -> bool {
    match kind {
        FloatKind::F32 => {
            let a = f32::from_bits(a_bits as u32);
            let b = f32::from_bits(b_bits as u32);
            match op {
                BinaryOp::Eq => a == b,
                BinaryOp::NotEq => a != b,
                BinaryOp::Lt => a < b,
                BinaryOp::LtEq => a <= b,
                BinaryOp::Gt => a > b,
                BinaryOp::GtEq => a >= b,
                _ => false,
            }
        }
        FloatKind::F64 => {
            let a = f64::from_bits(a_bits);
            let b = f64::from_bits(b_bits);
            match op {
                BinaryOp::Eq => a == b,
                BinaryOp::NotEq => a != b,
                BinaryOp::Lt => a < b,
                BinaryOp::LtEq => a <= b,
                BinaryOp::Gt => a > b,
                BinaryOp::GtEq => a >= b,
                _ => false,
            }
        }
    }
}

fn eval_const_float_arith(op: BinaryOp, a_bits: u64, b_bits: u64, kind: FloatKind) -> u64 {
    match kind {
        FloatKind::F32 => {
            let a = f32::from_bits(a_bits as u32);
            let b = f32::from_bits(b_bits as u32);
            let r = match op {
                BinaryOp::Add => a + b,
                BinaryOp::Sub => a - b,
                BinaryOp::Mul => a * b,
                BinaryOp::Div => a / b,
                _ => unreachable!(),
            };
            u64::from(r.to_bits())
        }
        FloatKind::F64 => {
            let a = f64::from_bits(a_bits);
            let b = f64::from_bits(b_bits);
            let r = match op {
                BinaryOp::Add => a + b,
                BinaryOp::Sub => a - b,
                BinaryOp::Mul => a * b,
                BinaryOp::Div => a / b,
                _ => unreachable!(),
            };
            r.to_bits()
        }
    }
}

enum ConstTypeReject {
    Capability,
    View,
    List {
        elem: Type,
        inferred_len: Option<usize>,
    },
    Fn,
    SyncCell,
    OwnedResource,
    NonValue,
}

pub(super) struct BadConstType {
    leaf_ty: Type,
    kind: ConstTypeReject,
    field_path: Vec<String>,
    is_nested: bool,
}

impl BadConstType {
    fn leaf(leaf_ty: Type, kind: ConstTypeReject) -> Self {
        Self {
            leaf_ty,
            kind,
            field_path: Vec::new(),
            is_nested: false,
        }
    }

    fn nested(mut self) -> Self {
        self.is_nested = true;
        self
    }

    fn with_field(mut self, step: String) -> Self {
        self.is_nested = true;
        self.field_path.insert(0, step);
        self
    }
}

fn peel_const_distinct_expr(mut expr: Option<&HirExpr>) -> Option<&HirExpr> {
    while let Some(HirExpr {
        kind: HirExprKind::DistinctCast(inner),
        ..
    }) = expr
    {
        expr = Some(inner);
    }
    expr
}
