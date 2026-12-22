//! How a value of a type is written, for every hint that has to show it.

use std::collections::HashSet;

use denim_syntax::ast::{
    CallArg, Expr, ExprKind, Ident, PrefixBracketKind, QualifiedType, TypeExpr, TypeKind,
};
use denim_syntax::span::Span;

use crate::diagnostic::SemaError;
use crate::types::{IntKind, StructId, Type, TypeOwner};

use super::Checker;
use super::context::FnContext;
use super::types::is_builtin_type_name;

impl Checker<'_> {
    /// Source text that makes a value of `ty`, or `None` when no short text does.
    pub(super) fn value_spelling(&mut self, ty: &Type) -> Option<String> {
        Some(match ty {
            Type::Int(IntKind::Int) => "0".to_string(),
            Type::Int(kind) => format!("{}(0)", kind.name()),
            Type::Float(_) if self.type_name(ty) == "f64" => "0.0".to_string(),
            Type::Float(_) => "f32(0.0)".to_string(),
            Type::Bool => "false".to_string(),
            Type::String => "\"\"".to_string(),
            Type::Lock(inner) => {
                let inner = self.value_spelling(inner);
                format!("Lock.new({})", inner.as_deref().unwrap_or("value"))
            }
            Type::Atomic(inner) => format!("Atomic.new({})", self.value_spelling(inner)?),
            Type::Array { .. } if self.find_no_zero_value(ty).is_none() => {
                format!("{}{{}}", self.type_name(ty))
            }
            Type::List(_) | Type::Option(_) => format!("{}{{}}", self.type_name(ty)),
            Type::Struct(sid) => return self.struct_spelling(*sid),
            Type::Enum(eid) => {
                let variant = self.enum_defs[eid.0].variants.first()?;
                let payload = if variant.fields.is_empty() {
                    ""
                } else {
                    "(...)"
                };
                format!("{}.{}{payload}", self.type_name(ty), variant.name)
            }
            _ => return None,
        })
    }

    /// `Name.new(...)` when the type has a `new` that returns it, else `Name{}` when
    /// this package may write that.
    fn struct_spelling(&mut self, sid: StructId) -> Option<String> {
        let template = self.struct_defs[sid.0]
            .template
            .as_ref()
            .map_or(sid, |(template, _)| *template);
        let mut name = self.type_name(&Type::Struct(sid));
        if let Some(short) = name.strip_prefix("core.") {
            name = short.to_string();
        }
        let type_params = &self.struct_defs[sid.0].type_params;
        if !type_params.is_empty() {
            let params: Vec<&str> = type_params
                .iter()
                .map(|id| self.type_params[id.0].name.as_str())
                .collect();
            name = format!("{name}[{}]", params.join(", "));
        }
        let new_fn = self
            .method_map
            .get(&(TypeOwner::Struct(template), "new".to_string()));
        if let Some(fid) = new_fn {
            let sig = &self.fn_sigs[fid.0];
            let visible = sig.pkg == self.active_pkg_prefix()
                || sig.vis == denim_syntax::ast::Visibility::Pub;
            let returns_self = matches!(&sig.return_type, Type::Struct(ret)
                if self.struct_defs[ret.0].template.as_ref().map_or(*ret, |(t, _)| *t) == template);
            if visible && returns_self && sig.receiver.is_none() && !sig.is_unsafe {
                let params: Vec<&str> = sig.params.iter().map(|p| p.name.as_str()).collect();
                return Some(format!("{name}.new({})", params.join(", ")));
            }
        }
        let def = &self.struct_defs[sid.0];
        let may_write_literal = def.pkg == self.active_pkg_prefix()
            || (!def.has_rules
                && def
                    .fields
                    .iter()
                    .all(|f| f.vis == denim_syntax::ast::Visibility::Pub));
        // A rule may reject the zero value, so the user has to fill such a literal in.
        let body = if def.has_rules { "{...}" } else { "{}" };
        (may_write_literal && self.find_no_zero_value(&Type::Struct(sid)).is_none())
            .then(|| format!("{name}{body}"))
    }

    /// The hint that tells how to make a value of `ty`.
    pub(super) fn how_to_make(&mut self, ty: &Type) -> Option<String> {
        if let Some(text) = self.value_spelling(ty) {
            return Some(format!("write `{text}`"));
        }
        match ty {
            Type::Result { .. } => self.how_to_make_named("Result"),
            Type::View(elem) => Some(format!(
                "write `[..]{}{{}}` for an empty list",
                self.type_name(elem)
            )),
            Type::Ptr(_) => self.how_to_make_named("Ptr"),
            Type::MutPtr(_) => self.how_to_make_named("MutPtr"),
            Type::RawPtr(_) => self.how_to_make_named("RawPtr"),
            Type::RawMutPtr(_) => self.how_to_make_named("RawMutPtr"),
            _ => None,
        }
    }

    /// The same hint when the user wrote only the type's name, without type arguments.
    pub(super) fn how_to_make_named(&mut self, name: &str) -> Option<String> {
        let text = match name {
            "Lock" => "write `Lock.new(value)`",
            "Atomic" => "write `Atomic.new(0)` or `Atomic.new(false)`",
            "Option" => "write `Some(value)` or `None`",
            "Result" => "write `Ok(value)` or `Err(error)` where a `Result` is expected",
            "Ptr" => "write `Ptr(x)`, where `x` is a local variable",
            "MutPtr" => "write `MutPtr(x)`, where `x` is a `mut` local variable",
            "RawPtr" => "write `RawPtr(x)` inside `unsafe`, where `x` is a local variable",
            "RawMutPtr" => {
                "write `RawMutPtr(x)` inside `unsafe`, where `x` is a `mut` local variable"
            }
            "bool" => "write `true` or `false`",
            "string" => "write a string such as `\"\"`",
            "f32" | "f64" => "write a number such as `0.0`",
            _ => {
                let sid = self
                    .struct_map
                    .get(name)
                    .copied()
                    .or_else(|| self.core_exports()?.structs.get(name).copied())?;
                let text = self.struct_spelling(sid)?;
                return Some(if self.struct_defs[sid.0].type_params.is_empty() {
                    format!("write `{text}`")
                } else {
                    format!("write `{text}`, with real types inside `[...]`")
                });
            }
        };
        Some(text.to_string())
    }

    /// Whether `name` is a type that no local, constant or global hides.
    pub(super) fn names_a_type(&mut self, name: &str, ctx: &FnContext) -> bool {
        !self.is_value_ident(name, ctx)
            && (is_builtin_type_name(name)
                || self.struct_map.contains_key(name)
                || self.enum_map.contains_key(name)
                || self.type_map.contains_key(name)
                || self.core_exports().is_some_and(|core| {
                    core.structs.contains_key(name) || core.enums.contains_key(name)
                }))
    }

    /// Reports a type written where a value belongs.
    pub(super) fn report_type_as_value(&mut self, ty_expr: &TypeExpr, span: Span) {
        let ty = self.resolve_type(ty_expr);
        if ty.is_error() {
            return;
        }
        let text = self.slice(span);
        let mut err = SemaError::new(format!("`{text}` is a type, not a value"), span);
        match self.value_spelling(&ty) {
            // Adding `{}` is the whole fix only where no wrapper or `mut` is needed too.
            Some(_) if is_plain_array(&ty) && self.global_needs(span, &ty) == (false, false) => {
                err = err.with_code_fix(span, format!("{text}{{}}"));
            }
            Some(value) => err = err.with_fix(self.write_hint(span, &ty, value)),
            None => {
                if let Some(hint) = self.how_to_make(&ty) {
                    err = err.with_fix(hint);
                }
            }
        }
        self.errors.push(err);
    }

    /// Whether a global whose value is at `span` needs `mut`, and needs a `Lock` or
    /// `Atomic` around a `ty`. Neither when `span` is not a global's value.
    fn global_needs(&self, span: Span, ty: &Type) -> (bool, bool) {
        let Some((_, is_const)) = self.global_value.filter(|(value, _)| *value == span) else {
            return (false, false);
        };
        let is_shared = matches!(ty, Type::Lock(_) | Type::Atomic(_));
        let needs_mut = is_const && (is_shared || !self.fits_in_const(ty));
        (needs_mut, !is_shared && (needs_mut || !is_const))
    }

    /// The hint to write `value`, a `ty`. In a global it also shows the wrapper and
    /// `mut` that the value needs there, so one change is enough.
    fn write_hint(&mut self, span: Span, ty: &Type, mut value: String) -> String {
        let (needs_mut, needs_wrapper) = self.global_needs(span, ty);
        if needs_wrapper {
            let wrapper = if matches!(ty, Type::Int(_) | Type::Bool) {
                "Atomic"
            } else {
                "Lock"
            };
            value = format!("{wrapper}.new({value})");
        }
        if needs_mut {
            format!("a `const` cannot hold this; make it `mut` and write `{value}`")
        } else {
            format!("write `{value}`")
        }
    }

    /// Reports a value written inside a type's brackets, as in `Lock[5]`.
    pub(super) fn report_value_in_brackets(
        &mut self,
        name: &Ident,
        value: &Expr,
        span: Span,
        ctx: &mut FnContext,
    ) {
        let hint = if matches!(name.name.as_str(), "Lock" | "Atomic" | "Option") {
            let Some((inner, text)) = self.bracket_value(value, ctx) else {
                return;
            };
            let inner = Box::new(inner);
            let (constructor, ty) = match (name.name.as_str(), inner.as_ref()) {
                ("Atomic", Type::Int(_) | Type::Bool) => ("Atomic.new", Type::Atomic(inner)),
                ("Option", _) => ("Some", Type::Option(inner)),
                _ => ("Lock.new", Type::Lock(inner)),
            };
            Some(self.write_hint(span, &ty, format!("{constructor}({text})")))
        } else {
            self.how_to_make_named(&name.name)
        };
        let mut err = SemaError::new(format!("`{}` is a type, not a value", name.name), name.span);
        if let Some(hint) = hint {
            err = err.with_fix(hint);
        }
        self.errors.push(err);
    }

    /// The type of a value found in type brackets, and the text that makes it. `None`
    /// when the value has an error of its own, already reported.
    fn bracket_value(&mut self, value: &Expr, ctx: &mut FnContext) -> Option<(Type, String)> {
        // `int{}` and the like are written from their type, since not all of them compile.
        if let ExprKind::StructLit { ty, fields } = &value.kind
            && fields.is_empty()
        {
            let ty = self.resolve_type(ty);
            if ty.is_error() {
                return None;
            }
            let text = self.value_spelling(&ty);
            return Some((ty, text.unwrap_or_else(|| self.argument_text(value))));
        }
        let checked = self.check_expr(value, None, ctx);
        (!checked.ty.is_error()).then(|| (checked.ty, self.argument_text(value)))
    }

    /// The hint for a type called like a function, such as `Lock(x)`.
    pub(super) fn how_to_call(
        &mut self,
        name: &str,
        ty: Option<&Type>,
        args: &[CallArg],
    ) -> Option<String> {
        let wrapper = match name {
            "Lock" => "Lock.new",
            "Atomic" => "Atomic.new",
            "Option" => "Some",
            _ => "",
        };
        if let ([arg], false) = (args, wrapper.is_empty()) {
            let text = self.argument_text(&arg.value);
            return Some(format!("write `{wrapper}({text})`"));
        }
        match ty {
            Some(ty) => self.how_to_make(ty),
            None => self.how_to_make_named(name),
        }
    }

    /// The hint for a conversion whose target is built by a constructor, not converted to.
    pub(super) fn how_to_construct(&mut self, ty: &Type, args: &[CallArg]) -> Option<String> {
        let head = match ty {
            Type::Lock(_) => "Lock",
            Type::Atomic(_) => "Atomic",
            Type::Option(_) => "Option",
            Type::Result { .. } => "Result",
            Type::Struct(_) => "",
            _ => return None,
        };
        self.how_to_call(head, Some(ty), args)
    }

    pub(super) fn report_type_called(&mut self, name: &str, span: Span, hint: String) {
        self.errors.push(
            SemaError::new(format!("`{name}` is a type, not a function"), span).with_fix(hint),
        );
    }

    /// The full initializer for a `mut` global whose value is not shared yet.
    pub(super) fn mut_global_hint(
        &mut self,
        global: &str,
        written: Option<&TypeExpr>,
        ty: &Type,
        value: &Expr,
    ) -> String {
        if matches!(ty, Type::View(_)) {
            return "a global cannot hold a view; use an owned type such as `[..]T` or `string`"
                .to_string();
        }
        let is_scalar = matches!(ty, Type::Int(_) | Type::Bool);
        let wrapper = if is_scalar { "Atomic" } else { "Lock" };
        let wrapped = if let Some(written) = written {
            // The written type stays, so the value has to have it without the annotation's help.
            let written = self.slice(written.span);
            let text = self.value_of_type(value, ty);
            format!("write `mut {global}: {wrapper}[{written}] = {wrapper}.new({text})`")
        } else {
            let text = self.value_without_annotation(value, ty);
            let other = if is_scalar {
                format!(" (or `Lock.new({text})`)")
            } else {
                String::new()
            };
            format!("write `mut {global} := {wrapper}.new({text})`{other}")
        };
        if self.fits_in_const(ty) {
            format!("{wrapped}, or use `const` if it does not change")
        } else {
            wrapped
        }
    }

    /// The text of `value` for a global with no written type.
    fn value_without_annotation(&mut self, value: &Expr, ty: &Type) -> String {
        // `None` and a generic `Name.new()` take their type from where they stand.
        let is_generic = matches!(ty, Type::Struct(sid)
            if self.struct_defs[sid.0].template.is_some()
                || !self.struct_defs[sid.0].type_params.is_empty());
        if (self.slice(value.span) == "None" || is_new_call(value) && is_generic)
            && let Some(text) = self.value_spelling(ty)
        {
            return text;
        }
        let mut text = self.argument_text(value);
        // A bare number would be read as `int` or `f64` inside `new`.
        let is_number = matches!(value.kind, ExprKind::IntLit(_) | ExprKind::FloatLit(_));
        let type_name = self.type_name(ty);
        if is_number && !matches!(type_name.as_str(), "int" | "f64") {
            text = format!("{type_name}({text})");
        }
        text
    }

    /// Text that has type `ty` on its own, made from `value` where that is possible.
    /// `...` stands for a value this cannot spell.
    fn value_of_type(&mut self, value: &Expr, ty: &Type) -> String {
        let text = self.argument_text(value);
        if self.type_on_its_own(value).as_ref() == Some(ty) {
            return text;
        }
        let type_name = self.type_name(ty);
        if text.starts_with('.') {
            return format!("{type_name}{text}");
        }
        match ty {
            _ if text == "None" => format!("{type_name}{{}}"),
            Type::Option(inner) => {
                let inner_value = match &value.kind {
                    ExprKind::Call { args, .. } if text.starts_with("Some(") && args.len() == 1 => {
                        self.argument_text(&args[0].value)
                    }
                    _ => text,
                };
                // Only a bare number or list needs the inner type written too.
                let inner_name = self.type_name(inner);
                if matches!(inner.as_ref(), Type::Array { .. }) {
                    format!("{type_name}(Some({inner_name}({inner_value})))")
                } else {
                    format!("{type_name}(Some({inner_value}))")
                }
            }
            Type::Array { .. } if matches!(value.kind, ExprKind::ArrayLit(_)) => {
                format!("{type_name}({text})")
            }
            Type::Int(_) | Type::Float(_) | Type::Alias { .. } | Type::Distinct(_) => {
                format!("{type_name}({text})")
            }
            _ if is_new_call(value) => self.value_spelling(ty).unwrap_or_else(|| "...".to_string()),
            _ => "...".to_string(),
        }
    }

    /// The type `value` gets with nothing around it to say which, or `None` if it has none.
    /// Any errors from asking are dropped: the caller is only choosing words.
    fn type_on_its_own(&mut self, value: &Expr) -> Option<Type> {
        let (errors, hints) = (self.errors.len(), self.hints.len());
        let mut ctx = FnContext::new(None, None, Type::Void);
        let checked = self.check_expr(value, None, &mut ctx);
        let clean = self.errors.len() == errors;
        self.errors.truncate(errors);
        self.hints.truncate(hints);
        (clean && !checked.ty.is_error()).then_some(checked.ty)
    }

    fn fits_in_const(&self, ty: &Type) -> bool {
        self.find_bad_const_type(ty, None, &mut HashSet::new(), &mut HashSet::new())
            .is_none()
    }

    /// An argument as it should appear inside a suggested call: a bare type gets
    /// its `{}`. `...` stands for text that does not fit on one line.
    pub(super) fn argument_text(&self, expr: &Expr) -> String {
        let text = self.slice(expr.span);
        if text.contains('\n') {
            "...".to_string()
        } else if matches!(
            expr.kind,
            ExprKind::GenericTypeRef(_) | ExprKind::PrefixBracket(_)
        ) {
            format!("{text}{{}}")
        } else {
            text.to_string()
        }
    }
}

/// Whether `value` is written as `Name.new(...)`.
fn is_new_call(value: &Expr) -> bool {
    matches!(&value.kind, ExprKind::MethodCall { receiver, method, .. }
        if method.name == "new" && matches!(receiver.kind, ExprKind::Ident(_)))
}

/// Reads an expression such as `Atomic[int]` back as the type it spells.
pub(super) fn expr_to_type_expr(expr: &Expr) -> Option<TypeExpr> {
    let kind = match &expr.kind {
        ExprKind::Ident(id) => TypeKind::Named(id.clone()),
        ExprKind::GenericTypeRef(ty) => return Some((**ty).clone()),
        ExprKind::Index { object, index } => {
            let args = vec![expr_to_type_expr(index)?];
            match &object.kind {
                ExprKind::Ident(name) => {
                    TypeKind::Generic(Box::new(denim_syntax::ast::GenericType {
                        name: name.clone(),
                        args,
                    }))
                }
                ExprKind::Field { object, field } => {
                    let ExprKind::Ident(pkg) = &object.kind else {
                        return None;
                    };
                    TypeKind::Qualified(Box::new(QualifiedType {
                        pkg: pkg.clone(),
                        name: field.clone(),
                        args,
                    }))
                }
                _ => return None,
            }
        }
        ExprKind::PrefixBracket(pb) => {
            let elem = Box::new(TypeExpr {
                kind: TypeKind::Named(pb.name.clone()),
                span: pb.name.span,
            });
            match &pb.kind {
                PrefixBracketKind::List => TypeKind::List { elem },
                PrefixBracketKind::View => TypeKind::View { elem },
                PrefixBracketKind::Array(len) => TypeKind::Array {
                    len: len.clone(),
                    elem,
                },
            }
        }
        _ => return None,
    };
    Some(TypeExpr {
        kind,
        span: expr.span,
    })
}

/// Whether `ty` is an array whose `{}` is sure to compile: no element can have a rule.
fn is_plain_array(ty: &Type) -> bool {
    let Type::Array { elem, .. } = ty else {
        return false;
    };
    match elem.as_ref() {
        Type::Array { .. } => is_plain_array(elem),
        Type::Int(_) | Type::Float(_) | Type::Bool | Type::String => true,
        Type::List(_) | Type::Option(_) => true,
        _ => false,
    }
}
