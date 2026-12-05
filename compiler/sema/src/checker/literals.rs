//! Array literals, struct literals, and zero-value composite literals (`[N]T{}`, `[..]T{}`, `Option[T]{}`).

use std::collections::HashMap;

use proto_syntax::Span;
use proto_syntax::ast::{Expr, FieldInit, TypeExpr};

use crate::diagnostic::SemaError;
use crate::hir::{HirExpr, HirExprKind, HirStruct, is_view_type};
use crate::types::{StructId, Type};

use super::Checker;
use super::context::FnContext;
use super::expr::hir_error;
use super::types::contains_capability;

impl<'a> Checker<'a> {
    pub(super) fn check_array_lit(
        &mut self,
        elems: &[Expr],
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let (expected_len, expected_elem) = match expected {
            Some(Type::Array { len, elem }) => (Some(*len), Some(elem.as_ref())),
            Some(Type::View(elem)) => (None, Some(elem.as_ref())),
            _ => (None, None),
        };

        if elems.is_empty() {
            if let Some(el_ty) = expected_elem {
                if let Some(exp_len) = expected_len
                    && exp_len != 0
                {
                    self.errors.push(
                        SemaError::new(
                            format!("expected {exp_len} elements, got empty array `[]`"),
                            span,
                        )
                        .with_fix(format!(
                            "write `[{exp_len}]{}{{}}` for a zero-filled array",
                            self.type_name(el_ty)
                        )),
                    );
                    return hir_error(span);
                }
                return HirExpr {
                    kind: HirExprKind::ArrayLit(Vec::new()),
                    ty: Type::Array {
                        len: 0,
                        elem: Box::new(el_ty.clone()),
                    },
                    span,
                };
            }
            self.errors.push(
                SemaError::new("cannot tell the element type of empty array `[]`", span)
                    .with_fix("write `[0]int{}` with an explicit type"),
            );
            return hir_error(span);
        }

        if let Some(exp_len) = expected_len
            && elems.len() != exp_len
        {
            self.errors.push(
                SemaError::new(
                    format!("expected {exp_len} elements, got {}", elems.len()),
                    span,
                )
                .with_fix(format!(
                    "provide {exp_len} elements or change the array length"
                )),
            );
            return hir_error(span);
        }

        let mut hir_elems = Vec::with_capacity(elems.len());
        let mut elem_ty: Option<Type> = expected_elem.cloned();

        for elem in elems {
            let checked = self.check_expr(elem, elem_ty.as_ref(), ctx);
            if checked.ty.is_error() {
                return hir_error(span);
            }
            match &elem_ty {
                None => {
                    elem_ty = Some(checked.ty.clone());
                    hir_elems.push(checked);
                }
                Some(target) => {
                    let coerced = self.coerce_or_error(checked, target);
                    hir_elems.push(coerced);
                }
            }
        }

        let final_elem = elem_ty.unwrap_or(Type::Error);
        if !final_elem.is_error() && is_view_type(&final_elem, &self.struct_defs, &self.enum_defs) {
            let name = self.type_name(&final_elem);
            self.errors.push(
                SemaError::new(format!("array cannot store view type `{name}`"), span)
                    .with_note("views are temporary borrows and cannot be stored in arrays")
                    .with_fix("use an owned type instead of a view"),
            );
            return hir_error(span);
        }
        HirExpr {
            kind: HirExprKind::ArrayLit(hir_elems),
            ty: Type::Array {
                len: elems.len(),
                elem: Box::new(final_elem),
            },
            span,
        }
    }

    pub(super) fn check_struct_or_array_zero_lit(
        &mut self,
        ty_expr: &TypeExpr,
        fields: &[FieldInit],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let resolved_ty = self.resolve_type(ty_expr);
        if resolved_ty.is_error() {
            return hir_error(span);
        }

        match resolved_ty {
            Type::Cap(_) => {
                let name = self.type_name(&resolved_ty);
                self.errors.push(
                    SemaError::new(format!("cannot create capability `{name}` directly"), span)
                        .with_note("capabilities cannot be forged from nothing")
                        .with_fix("use the runtime context or a test fake such as `fake.Disk.new().fs()`"),
                );
                hir_error(span)
            }
            Type::Array { len, elem } => {
                let elem_rule = self.extract_elem_rule(ty_expr, &Type::Array { len, elem: elem.clone() }, ctx);
                self.check_array_zero_lit(len, elem, elem_rule, fields, span)
            }
            Type::Struct(sid) => self.check_struct_lit(sid, fields, span, ctx),
            Type::List(elem) => {
                let elem_rule = self.extract_elem_rule(ty_expr, &Type::List(elem.clone()), ctx);
                self.check_list_zero_lit(elem, elem_rule, fields, span)
            }
            Type::Option(inner) => {
                if !fields.is_empty() {
                    let ty_name = self.type_name(&Type::Option(inner));
                    self.errors.push(
                        SemaError::new(format!("`{ty_name}{{}}` cannot have fields"), fields[0].span)
                            .with_fix("write `None` or `Some(...)`"),
                    );
                    return hir_error(span);
                }
                HirExpr {
                    kind: HirExprKind::OptionNone,
                    ty: Type::Option(inner),
                    span,
                }
            }
            Type::Enum(eid) => {
                let name = self.enum_names[eid.0].clone();
                let example = self.enum_defs[eid.0]
                    .variants
                    .first()
                    .map_or_else(|| format!("{name}.Variant"), |v| format!("{name}.{}", v.name));
                self.errors.push(
                    SemaError::new(
                        format!("cannot create enum `{name}` with `{name}{{}}`"),
                        span,
                    )
                    .with_fix(format!("pick a variant, e.g. `{example}`")),
                );
                hir_error(span)
            }
            other => {
                let name = self.type_name(&other);
                self.errors.push(
                    SemaError::new(format!("cannot create `{name}` with `{{...}}`"), span)
                        .with_fix("use `T{...}` with a struct or `[N]T{}` for a zero-filled array"),
                );
                hir_error(span)
            }
        }
    }

    fn check_array_zero_lit(
        &mut self,
        len: usize,
        elem: Box<Type>,
        elem_rule: Option<crate::hir::HirRule>,
        fields: &[FieldInit],
        span: Span,
    ) -> HirExpr {
        if !fields.is_empty() {
            self.errors.push(
                SemaError::new(
                    "array zero-value literal cannot have fields",
                    fields[0].span,
                )
                .with_fix(format!("write `[{len}]{}{{}}`", self.type_name(&elem))),
            );
            return hir_error(span);
        }
        if contains_capability(&elem, &self.struct_defs, &self.enum_defs) {
            self.errors.push(
                SemaError::new(
                    "cannot zero-initialize an array containing a capability",
                    span,
                )
                .with_fix("pass capabilities explicitly instead of zero-initializing them"),
            );
            return hir_error(span);
        }
        if let Some(reason) = self.find_no_zero_value(&elem) {
            let elem_name = self.type_name(&elem);
            let arr_desc = format!("[{len}]{elem_name}{{}}");
            let (label, cases) = self.describe_no_zero_type(&elem, &reason);
            let fix = if cases.is_empty() {
                format!("write an explicit array literal with {len} values of `{elem_name}`")
            } else {
                let lines: Vec<String> = cases
                    .into_iter()
                    .map(|c| {
                        if len == 0 {
                            format!("[{c}]")
                        } else {
                            let items = vec![c; len.min(3)];
                            if len > 3 {
                                format!("[{}, ...]", items.join(", "))
                            } else {
                                format!("[{}]", items.join(", "))
                            }
                        }
                    })
                    .collect();
                format!(
                    "give explicit elements, e.g.:\n  {}",
                    lines.join("\n  ")
                )
            };
            self.errors.push(
                SemaError::new(format!("`{arr_desc}` has no empty value"), span)
                    .with_label(label)
                    .with_fix(fix),
            );
            return hir_error(span);
        }
        HirExpr {
            kind: HirExprKind::ArrayZero {
                len,
                elem: (*elem).clone(),
                elem_rule: elem_rule.map(Box::new),
            },
            ty: Type::Array { len, elem },
            span,
        }
    }

    fn check_struct_lit(
        &mut self,
        sid: StructId,
        fields: &[FieldInit],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let sdef = self.struct_defs[sid.0].clone();
        if sdef.pkg != self.active_pkg_prefix() {
            let sname = self.struct_names[sid.0].clone();
            if let Some(priv_field) = sdef
                .fields
                .iter()
                .find(|f| f.vis != proto_syntax::ast::Visibility::Pub)
            {
                self.errors.push(
                    SemaError::new(
                        format!(
                            "cannot construct `{sname}` outside its package because field `{}` is private",
                            priv_field.name
                        ),
                        span,
                    )
                    .with_note(
                        "external `S{...}` literals are allowed only when every field of `S` is `pub`",
                    )
                    .with_fix("use a constructor function from the package"),
                );
                return hir_error(span);
            }
            if sdef.has_rules {
                self.errors.push(
                    SemaError::new(
                        format!(
                            "cannot construct `{sname}` with `{{...}}` outside its package because it has a struct rule"
                        ),
                        span,
                    )
                    .with_fix("use a constructor function from the package"),
                );
                return hir_error(span);
            }
        }
        let mut seen: HashMap<String, Span> = HashMap::new();
        let mut init_fields = Vec::with_capacity(fields.len());

        for f_init in fields {
            if let Some(&prev_span) = seen.get(&f_init.name.name) {
                self.errors.push(
                    SemaError::new(
                        format!(
                            "field `{}` is set more than once in `{}`",
                            f_init.name.name, sdef.name
                        ),
                        f_init.name.span,
                    )
                    .with_secondary(prev_span, "first set here")
                    .with_fix("remove the duplicate field"),
                );
                continue;
            }
            seen.insert(f_init.name.name.clone(), f_init.name.span);

            let Some((idx, fdef)) = sdef
                .fields
                .iter()
                .enumerate()
                .find(|(_, f)| f.name == f_init.name.name)
            else {
                self.errors.push(SemaError::new(
                    format!("struct `{}` has no field `{}`", sdef.name, f_init.name.name),
                    f_init.name.span,
                ));
                continue;
            };

            let val = self.check_expr(&f_init.value, Some(&fdef.ty), ctx);
            let coerced = self.coerce_or_error(val, &fdef.ty);
            init_fields.push((idx, coerced));
        }

        self.check_omitted_struct_fields(&sdef, fields, &seen, span);

        HirExpr {
            kind: HirExprKind::StructLit {
                struct_id: sid,
                fields: init_fields,
            },
            ty: Type::Struct(sid),
            span,
        }
    }

    /// Any omitted field that holds a capability or an enum (directly, nested, or
    /// inside an Option/Result payload) cannot be zero-initialized.
    fn check_omitted_struct_fields(
        &mut self,
        sdef: &HirStruct,
        fields: &[FieldInit],
        seen: &HashMap<String, Span>,
        span: Span,
    ) {
        let existing_fields_str: String = fields
            .iter()
            .map(|f| format!("{}: {}", f.name.name, self.slice(f.value.span)))
            .collect::<Vec<_>>()
            .join(", ");
        for fdef in &sdef.fields {
            if seen.contains_key(&fdef.name) {
                continue;
            }
            if contains_capability(&fdef.ty, &self.struct_defs, &self.enum_defs) {
                self.errors.push(
                    SemaError::new(
                        format!(
                            "field `{}` of `{}` holds a capability and must be set explicitly",
                            fdef.name, sdef.name
                        ),
                        span,
                    )
                    .with_fix(format!("add `{}: ...` to `{}{{...}}`", fdef.name, sdef.name)),
                );
            } else if let Some(reason) = self.find_no_zero_value(&fdef.ty) {
                let (label, cases) = self.describe_no_zero_field(&fdef.name, &fdef.ty, &reason);
                let mut err =
                    SemaError::new(format!("`{}` has no value", fdef.name), span).with_label(label);
                if !cases.is_empty() {
                    let fix_lines: Vec<String> = cases
                        .into_iter()
                        .map(|val_expr| {
                            if existing_fields_str.is_empty() {
                                format!("{}{{ {}: {val_expr} }}", sdef.name, fdef.name)
                            } else {
                                format!(
                                    "{}{{ {existing_fields_str}, {}: {val_expr} }}",
                                    sdef.name, fdef.name
                                )
                            }
                        })
                        .collect();
                    err = err.with_fix(format!(
                        "give it one of:\n  {}",
                        fix_lines.join("\n  ")
                    ));
                }
                self.errors.push(err);
            }
        }
    }

    fn check_list_zero_lit(
        &mut self,
        elem: Box<Type>,
        elem_rule: Option<crate::hir::HirRule>,
        fields: &[FieldInit],
        span: Span,
    ) -> HirExpr {
        if !fields.is_empty() {
            self.errors.push(
                SemaError::new("list literal `[..]T{}` cannot have fields", fields[0].span)
                    .with_fix(format!(
                        "write `[..]{}{{}}` and add elements with `.push(...)`",
                        self.type_name(&elem)
                    )),
            );
            return hir_error(span);
        }
        if is_view_type(&elem, &self.struct_defs, &self.enum_defs) {
            let name = self.type_name(&elem);
            self.errors.push(
                SemaError::new(format!("list `[..]{name}` cannot store a view type"), span)
                    .with_fix("use an owned element type instead of a view"),
            );
            return hir_error(span);
        }
        if contains_capability(&elem, &self.struct_defs, &self.enum_defs) {
            self.errors.push(
                SemaError::new("list cannot store a capability", span)
                    .with_fix("pass capabilities explicitly instead of storing them in a list"),
            );
            return hir_error(span);
        }
        HirExpr {
            kind: HirExprKind::ListZero {
                elem: (*elem).clone(),
                elem_rule: elem_rule.map(Box::new),
            },
            ty: Type::List(elem),
            span,
        }
    }
}
