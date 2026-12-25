//! Type expression resolution and container/capability validity rules.

use std::collections::HashSet;

use denim_syntax::Span;
use denim_syntax::ast::{Expr, FnType, GenericType, Ident, QualifiedType, TypeExpr, TypeKind};

use crate::diagnostic::SemaError;
use crate::hir::{HirDistinct, HirEnum, HirStruct, contains_mut_ptr, is_view_type};
use crate::types::{CapKind, EnumId, FloatKind, FnParamType, IntKind, StructId, Type, TypeOwner};

use super::Checker;

impl<'a> Checker<'a> {
    pub(super) fn resolve_type(&mut self, ty_expr: &TypeExpr) -> Type {
        self.resolve_type_inner(ty_expr, false)
    }

    pub(super) fn resolve_return_type(&mut self, ty_expr: &TypeExpr) -> Type {
        self.resolve_type_with_flags(ty_expr, false, true)
    }

    pub(super) fn resolve_type_inner(&mut self, ty_expr: &TypeExpr, allow_void: bool) -> Type {
        self.resolve_type_with_flags(ty_expr, allow_void, false)
    }

    fn resolve_type_with_flags(
        &mut self,
        ty_expr: &TypeExpr,
        allow_void: bool,
        allow_never: bool,
    ) -> Type {
        match &ty_expr.kind {
            TypeKind::Named(ident) => self.resolve_named_type(ident, allow_void, allow_never),
            TypeKind::Qualified(qt) => self.resolve_qualified_type(qt, ty_expr.span),
            TypeKind::Generic(gty) => self.resolve_generic_type(gty, ty_expr.span),
            TypeKind::View { elem } => self.wrap_resolved_type(elem, Type::View),
            TypeKind::List { elem } => self.wrap_resolved_type(elem, Type::List),
            TypeKind::Ref { inner } => self.wrap_resolved_type(inner, Type::Ref),
            TypeKind::Weak { inner } => self.wrap_resolved_type(inner, Type::Weak),
            TypeKind::Fn(ft) => self.resolve_fn_type(ft),
            TypeKind::Array { len, elem } => self.resolve_array_type(len, elem),
            TypeKind::Ruled { base, .. } => {
                self.resolve_type_with_flags(base, allow_void, allow_never)
            }
        }
    }

    fn wrap_resolved_type(&mut self, inner: &TypeExpr, wrap: fn(Box<Type>) -> Type) -> Type {
        let resolved = self.resolve_type_inner(inner, false);
        if resolved.is_error() {
            Type::Error
        } else {
            wrap(Box::new(resolved))
        }
    }

    fn resolve_qualified_type(&mut self, qt: &QualifiedType, span: Span) -> Type {
        let pkg = qt.pkg.name.as_str();
        let name = qt.name.name.as_str();
        if let Some(exports) = self.pkg_exports.get(pkg).cloned() {
            return self.resolve_exported_type(&exports, qt, span);
        }
        if self.report_unimported_pkg(pkg, qt.pkg.span) {
            return Type::Error;
        }
        self.errors.push(
            SemaError::new(
                format!("unknown package `{pkg}` in type `{pkg}.{name}`"),
                span,
            )
            .with_fix(format!(
                "add `use {pkg}` (or `use std.{pkg}` for a standard package)"
            )),
        );
        Type::Error
    }

    fn resolve_exported_type(
        &mut self,
        exports: &super::PkgExports,
        qt: &QualifiedType,
        span: Span,
    ) -> Type {
        let pkg = qt.pkg.name.as_str();
        let name = qt.name.name.as_str();
        if exports.is_error {
            return Type::Error;
        }
        self.mark_pkg_used_at(pkg, qt.pkg.span);
        if let Some(&sid) = exports.structs.get(name) {
            self.record_def(qt.name.span, self.struct_defs[sid.0].span);
            if !qt.args.is_empty() {
                let args: Vec<Type> = qt.args.iter().map(|a| self.resolve_type(a)).collect();
                if args.iter().any(Type::is_error) {
                    return Type::Error;
                }
                return Type::Struct(self.instantiate_struct(sid, &args, span));
            }
            if !self.struct_defs[sid.0].type_params.is_empty() {
                self.errors.push(
                    SemaError::new(
                        format!("generic struct `{pkg}.{name}` needs type arguments"),
                        span,
                    )
                    .with_fix(format!("write `{pkg}.{name}[...]`")),
                );
                return Type::Error;
            }
            return Type::Struct(sid);
        }
        if let Some(&eid) = exports.enums.get(name) {
            self.record_def(qt.name.span, self.enum_defs[eid.0].span);
            if !qt.args.is_empty() {
                let args: Vec<Type> = qt.args.iter().map(|a| self.resolve_type(a)).collect();
                if args.iter().any(Type::is_error) {
                    return Type::Error;
                }
                return Type::Enum(self.instantiate_enum(eid, &args, span));
            }
            if !self.enum_defs[eid.0].type_params.is_empty() {
                self.errors.push(
                    SemaError::new(
                        format!("generic enum `{pkg}.{name}` needs type arguments"),
                        span,
                    )
                    .with_fix(format!("write `{pkg}.{name}[...]`")),
                );
                return Type::Error;
            }
            return Type::Enum(eid);
        }
        if exports.concepts.contains_key(name) {
            self.errors.push(
                SemaError::new(
                    format!(
                        "`{pkg}.{name}` is a concept and can only be used as a type parameter bound"
                    ),
                    span,
                )
                .with_fix(format!("use `[T: {pkg}.{name}]` on a generic declaration")),
            );
            return Type::Error;
        }
        if let Some(td) = exports.types.get(name) {
            self.record_def(qt.name.span, td.span);
            if let Some(did) = td.distinct_id {
                return Type::Distinct(did);
            }
            if td.base_ty.is_error() {
                return Type::Error;
            }
            return Type::Alias {
                name: format!("{pkg}.{name}"),
                target: Box::new(td.base_ty.clone()),
            };
        }
        if pkg == "io" && name == "Stream" && exports.structs.contains_key("Input") {
            self.report_split_io_stream(qt.name.span);
            return Type::Error;
        }
        if exports.private_names.contains(name) {
            self.errors.push(
                SemaError::new(format!("type `{pkg}.{name}` is private"), qt.name.span)
                    .with_fix(format!("mark `{name}` as `pub` in package `{pkg}`")),
            );
        } else {
            self.errors.push(
                SemaError::new(
                    format!("package `{pkg}` has no type `{name}`"),
                    qt.name.span,
                )
                .with_fix("check the type name exported by the package"),
            );
        }
        Type::Error
    }

    /// `io.Stream` is now two types. What the surrounding item does with the stream says which one.
    fn report_split_io_stream(&mut self, name_span: Span) {
        let err = SemaError::new("`io.Stream` is now `io.Input` or `io.Output`", name_span);
        let rest = &self.source[name_span.end..];
        let item_len = ["\n}\n", "\nfn ", "\npub "]
            .iter()
            .filter_map(|end| rest.find(end))
            .min()
            .unwrap_or(rest.len());
        let item = &rest[..item_len];
        let holder = self.source[..name_span.start]
            .strip_suffix("io.")
            .and_then(|before| before.strip_suffix(": "))
            .map(|before| {
                let start = before
                    .rfind(|c: char| !c.is_alphanumeric() && c != '_')
                    .map_or(0, |at| at + 1);
                &before[start..]
            });
        let (reads, writes) = match holder {
            Some(stream) => (
                [
                    format!("{stream}.read("),
                    format!("reader(own {stream}"),
                    format!("reader(own self.{stream}"),
                ],
                [
                    format!("{stream}.write("),
                    format!("{stream}.write_all("),
                    String::from("\0"),
                ],
            ),
            None => (
                ["fs.open(", "io.stdin(", "\0"].map(String::from),
                ["fs.create(", "fs.open_append(", "io.stdout("].map(String::from),
            ),
        };
        let is_input = reads.iter().any(|text| item.contains(text.as_str()));
        let is_output = writes.iter().any(|text| item.contains(text.as_str()));
        let err = match (is_input, is_output) {
            (true, false) => err.with_safe_fix(name_span, "Input", "renamed `io.Stream` to `io.Input`"),
            (false, true) => {
                err.with_safe_fix(name_span, "Output", "renamed `io.Stream` to `io.Output`")
            }
            _ => err.with_fix(
                "write `io.Input` for a stream you read (`stdin()`, `fs.open`) and `io.Output` for one you write",
            ),
        };
        self.errors.push(err);
    }

    fn resolve_named_type(&mut self, ident: &Ident, allow_void: bool, allow_never: bool) -> Type {
        if let Some(tp_ty) = self.lookup_type_param(&ident.name) {
            return tp_ty;
        }
        if let Some(int_k) = IntKind::from_name(&ident.name) {
            return Type::Int(int_k);
        }
        if let Some(flt_k) = FloatKind::from_name(&ident.name) {
            return Type::Float(flt_k);
        }
        if let Some(cap_k) = CapKind::from_name(&ident.name) {
            return Type::Cap(cap_k);
        }
        match ident.name.as_str() {
            "bool" => Type::Bool,
            "string" => Type::String,
            "never" => {
                if allow_never {
                    Type::Never
                } else {
                    self.errors.push(
                        SemaError::new(
                            "`never` can only be used as a function return type",
                            ident.span,
                        )
                        .with_fix("use `-> never` on a function that does not return"),
                    );
                    Type::Error
                }
            }
            "void" => {
                if allow_void {
                    Type::Void
                } else {
                    self.errors.push(
                        SemaError::new(
                            "`void` can only be used as the success type in `Result[void, E]`",
                            ident.span,
                        )
                        .with_fix("omit the return type if the function returns nothing, or use `Result[void, E]`"),
                    );
                    Type::Error
                }
            }
            "Option" | "Result" | "Atomic" | "Lock" | "Ptr" | "MutPtr" | "RawPtr" | "RawMutPtr" => {
                let (msg, fix) = match ident.name.as_str() {
                    "Option" => ("`Option` needs a type argument", "write `Option[T]`"),
                    "Result" => ("`Result` needs two type arguments", "write `Result[T, E]`"),
                    "Atomic" => ("`Atomic` needs a type argument", "write `Atomic[int]`"),
                    "Ptr" => ("`Ptr` needs a type argument", "write `Ptr[T]`"),
                    "MutPtr" => ("`MutPtr` needs a type argument", "write `MutPtr[T]`"),
                    "RawPtr" => ("`RawPtr` needs a type argument", "write `RawPtr[T]`"),
                    "RawMutPtr" => ("`RawMutPtr` needs a type argument", "write `RawMutPtr[T]`"),
                    _ => ("`Lock` needs a type argument", "write `Lock[T]`"),
                };
                self.errors
                    .push(SemaError::new(msg, ident.span).with_fix(fix));
                Type::Error
            }
            "AllocError" => Type::Enum(self.ensure_alloc_error_enum()),
            other => self.resolve_user_named_type(other, ident.span),
        }
    }

    fn resolve_user_named_type(&mut self, other: &str, span: Span) -> Type {
        if let Some(&sid) = self.struct_map.get(other) {
            let def_span = self.struct_defs[sid.0].span;
            self.record_def(span, def_span);
            if !self.struct_defs[sid.0].type_params.is_empty() {
                self.errors.push(
                    SemaError::new(
                        format!("generic struct `{other}` needs type arguments"),
                        span,
                    )
                    .with_fix(format!("write `{other}[...]`")),
                );
                return Type::Error;
            }
            Type::Struct(sid)
        } else if let Some(&eid) = self.enum_map.get(other) {
            let def_span = self.enum_defs[eid.0].span;
            self.record_def(span, def_span);
            if !self.enum_defs[eid.0].type_params.is_empty() {
                self.errors.push(
                    SemaError::new(format!("generic enum `{other}` needs type arguments"), span)
                        .with_fix(format!("write `{other}[...]`")),
                );
                return Type::Error;
            }
            Type::Enum(eid)
        } else if self.concept_map.contains_key(other)
            || super::generics::is_builtin_concept_name(other)
        {
            self.errors.push(
                SemaError::new(
                    format!(
                        "`{other}` is a concept and can only be used as a type parameter bound"
                    ),
                    span,
                )
                .with_fix(format!("use `[T: {other}]` on a generic declaration")),
            );
            Type::Error
        } else if let Some(td) = self.type_map.get(other).cloned() {
            self.record_def(span, td.span);
            if let Some(did) = td.distinct_id {
                Type::Distinct(did)
            } else if td.base_ty.is_error() {
                Type::Error
            } else {
                Type::Alias {
                    name: td.display_name,
                    target: Box::new(td.base_ty),
                }
            }
        } else if other == "_" {
            self.errors.push(
                SemaError::new(
                    "`_` can only be used as the error type in a function return `Result[T, _]`",
                    span,
                )
                .with_fix("write an explicit type here"),
            );
            Type::Error
        } else if let Some(core) = self.core_exports() {
            if let Some(&sid) = core.structs.get(other) {
                let def_span = self.struct_defs[sid.0].span;
                self.record_def(span, def_span);
                if !self.struct_defs[sid.0].type_params.is_empty() {
                    self.errors.push(
                        SemaError::new(
                            format!("generic struct `{other}` needs type arguments"),
                            span,
                        )
                        .with_fix(format!("write `{other}[...]`")),
                    );
                    return Type::Error;
                }
                Type::Struct(sid)
            } else if let Some(&eid) = core.enums.get(other) {
                let def_span = self.enum_defs[eid.0].span;
                self.record_def(span, def_span);
                if !self.enum_defs[eid.0].type_params.is_empty() {
                    self.errors.push(
                        SemaError::new(
                            format!("generic enum `{other}` needs type arguments"),
                            span,
                        )
                        .with_fix(format!("write `{other}[...]`")),
                    );
                    return Type::Error;
                }
                Type::Enum(eid)
            } else if core.concepts.contains_key(other) {
                self.errors.push(
                    SemaError::new(
                        format!(
                            "`{other}` is a concept and can only be used as a type parameter bound"
                        ),
                        span,
                    )
                    .with_fix(format!("use `[T: {other}]` on a generic declaration")),
                );
                Type::Error
            } else if let Some(td) = core.types.get(other).cloned() {
                self.record_def(span, td.span);
                if let Some(did) = td.distinct_id {
                    Type::Distinct(did)
                } else if td.base_ty.is_error() {
                    Type::Error
                } else {
                    Type::Alias {
                        name: td.display_name,
                        target: Box::new(td.base_ty),
                    }
                }
            } else {
                self.report_unknown_type(other, span);
                Type::Error
            }
        } else {
            self.report_unknown_type(other, span);
            Type::Error
        }
    }

    /// Reports an unknown type name; when a known type differs only in letter case, offers it as the fix.
    fn report_unknown_type(&mut self, name: &str, span: Span) {
        let mut known: Vec<String> = self.struct_map.keys().cloned().collect();
        known.extend(self.enum_map.keys().cloned());
        known.extend(self.type_map.keys().cloned());
        if let Some(core) = self.core_exports() {
            known.extend(core.structs.keys().cloned());
            known.extend(core.enums.keys().cloned());
            known.extend(core.types.keys().cloned());
        }
        known.sort();
        let same_but_case = known
            .into_iter()
            .find(|k| k.eq_ignore_ascii_case(name) && k != name);
        let err = SemaError::new(format!("unknown type `{name}`"), span);
        let err = if let Some(right) = same_but_case {
            err.with_code_fix(span, right.clone())
                .with_hint(format!("the type is `{right}`; names are case-sensitive"))
        } else {
            err.with_fix(format!(
                "define `struct {name} {{ ... }}` or `enum {name} {{ ... }}`, or check the spelling"
            ))
        };
        self.errors.push(err);
    }

    fn resolve_generic_type(&mut self, gty: &GenericType, span: Span) -> Type {
        match gty.name.name.as_str() {
            "Option" => {
                if !self.check_generic_arity("Option", 1, gty.args.len(), "Option[T]", span) {
                    return Type::Error;
                }
                self.wrap_resolved_type(&gty.args[0], Type::Option)
            }
            "Result" => {
                if !self.check_generic_arity("Result", 2, gty.args.len(), "Result[T, E]", span) {
                    return Type::Error;
                }
                let ok = self.resolve_type_inner(&gty.args[0], true);
                let err = self.resolve_type_inner(&gty.args[1], false);
                if ok.is_error() || err.is_error() {
                    Type::Error
                } else {
                    Type::Result {
                        ok: Box::new(ok),
                        err: Box::new(err),
                    }
                }
            }
            "Atomic" => {
                if !self.check_generic_arity("Atomic", 1, gty.args.len(), "Atomic[int]", span) {
                    return Type::Error;
                }
                let inner = self.resolve_type_inner(&gty.args[0], false);
                if inner.is_error() {
                    Type::Error
                } else if matches!(self.peel_distinct(&inner), Type::Int(_) | Type::Bool) {
                    Type::Atomic(Box::new(inner))
                } else {
                    let name = self.type_name(&inner);
                    self.errors.push(
                        SemaError::new(
                            format!(
                                "`Atomic` only supports integer types and `bool`, got `{name}`"
                            ),
                            gty.args[0].span,
                        )
                        .with_fix(format!("use `Lock[{name}]` for non-scalar shared state")),
                    );
                    Type::Error
                }
            }
            "Lock" => {
                if !self.check_generic_arity("Lock", 1, gty.args.len(), "Lock[T]", span) {
                    return Type::Error;
                }
                self.wrap_resolved_type(&gty.args[0], Type::Lock)
            }
            "Ptr" => {
                if !self.check_generic_arity("Ptr", 1, gty.args.len(), "Ptr[T]", span) {
                    return Type::Error;
                }
                self.wrap_resolved_type(&gty.args[0], Type::Ptr)
            }
            "MutPtr" => {
                if !self.check_generic_arity("MutPtr", 1, gty.args.len(), "MutPtr[T]", span) {
                    return Type::Error;
                }
                self.wrap_resolved_type(&gty.args[0], Type::MutPtr)
            }
            "RawPtr" => {
                if !self.check_generic_arity("RawPtr", 1, gty.args.len(), "RawPtr[T]", span) {
                    return Type::Error;
                }
                let resolved = self.resolve_type_inner(&gty.args[0], true);
                if resolved.is_error() {
                    Type::Error
                } else {
                    Type::RawPtr(Box::new(resolved))
                }
            }
            "RawMutPtr" => {
                if !self.check_generic_arity("RawMutPtr", 1, gty.args.len(), "RawMutPtr[T]", span) {
                    return Type::Error;
                }
                let resolved = self.resolve_type_inner(&gty.args[0], true);
                if resolved.is_error() {
                    Type::Error
                } else {
                    Type::RawMutPtr(Box::new(resolved))
                }
            }
            other => {
                if let Some(&sid) = self.struct_map.get(other) {
                    self.record_def(gty.name.span, self.struct_defs[sid.0].span);
                    if self.struct_defs[sid.0].type_params.is_empty() {
                        self.errors.push(
                            SemaError::new(format!("`{other}` does not take type arguments"), span)
                                .with_fix(format!("write `{other}` without `[...]`")),
                        );
                        return Type::Error;
                    }
                    let args: Vec<Type> = gty.args.iter().map(|a| self.resolve_type(a)).collect();
                    if args.iter().any(Type::is_error) {
                        return Type::Error;
                    }
                    return Type::Struct(self.instantiate_struct(sid, &args, span));
                }
                if let Some(&eid) = self.enum_map.get(other) {
                    self.record_def(gty.name.span, self.enum_defs[eid.0].span);
                    if self.enum_defs[eid.0].type_params.is_empty() {
                        self.errors.push(
                            SemaError::new(format!("`{other}` does not take type arguments"), span)
                                .with_fix(format!("write `{other}` without `[...]`")),
                        );
                        return Type::Error;
                    }
                    let args: Vec<Type> = gty.args.iter().map(|a| self.resolve_type(a)).collect();
                    if args.iter().any(Type::is_error) {
                        return Type::Error;
                    }
                    return Type::Enum(self.instantiate_enum(eid, &args, span));
                }
                if let Some(core) = self.core_exports() {
                    if let Some(&sid) = core.structs.get(other) {
                        self.record_def(gty.name.span, self.struct_defs[sid.0].span);
                        if self.struct_defs[sid.0].type_params.is_empty() {
                            self.errors.push(
                                SemaError::new(
                                    format!("`{other}` does not take type arguments"),
                                    span,
                                )
                                .with_fix(format!("write `{other}` without `[...]`")),
                            );
                            return Type::Error;
                        }
                        let args: Vec<Type> =
                            gty.args.iter().map(|a| self.resolve_type(a)).collect();
                        if args.iter().any(Type::is_error) {
                            return Type::Error;
                        }
                        return Type::Struct(self.instantiate_struct(sid, &args, span));
                    }
                    if let Some(&eid) = core.enums.get(other) {
                        self.record_def(gty.name.span, self.enum_defs[eid.0].span);
                        if self.enum_defs[eid.0].type_params.is_empty() {
                            self.errors.push(
                                SemaError::new(
                                    format!("`{other}` does not take type arguments"),
                                    span,
                                )
                                .with_fix(format!("write `{other}` without `[...]`")),
                            );
                            return Type::Error;
                        }
                        let args: Vec<Type> =
                            gty.args.iter().map(|a| self.resolve_type(a)).collect();
                        if args.iter().any(Type::is_error) {
                            return Type::Error;
                        }
                        return Type::Enum(self.instantiate_enum(eid, &args, span));
                    }
                }
                self.errors.push(
                    SemaError::new(format!("`{other}` does not take type arguments"), span)
                        .with_fix(format!("write `{other}` without `[...]`")),
                );
                Type::Error
            }
        }
    }

    fn check_generic_arity(
        &mut self,
        name: &str,
        expected: usize,
        got: usize,
        example: &str,
        span: Span,
    ) -> bool {
        if got == expected {
            return true;
        }
        let noun = if expected == 1 {
            "argument"
        } else {
            "arguments"
        };
        self.errors.push(
            SemaError::new(
                format!("`{name}` takes {expected} type {noun}, but got {got}"),
                span,
            )
            .with_fix(format!("write `{example}`")),
        );
        false
    }

    fn resolve_fn_type(&mut self, ft: &FnType) -> Type {
        let mut params = Vec::with_capacity(ft.params.len());
        let mut had_err = false;
        for p in &ft.params {
            let pty = self.resolve_type_inner(&p.ty, false);
            if pty.is_error() {
                had_err = true;
            }
            params.push(FnParamType {
                mode: p.mode,
                ty: pty,
            });
        }
        let ret = match &ft.return_type {
            Some(rt) => self.resolve_type_with_flags(rt, true, true),
            None => Type::Void,
        };
        if had_err || ret.is_error() {
            Type::Error
        } else {
            Type::Fn {
                is_mut: ft.is_mut,
                params,
                ret: Box::new(ret),
            }
        }
    }

    fn resolve_array_type(&mut self, len: &Expr, elem: &TypeExpr) -> Type {
        let elem_ty = self.resolve_type_inner(elem, false);
        let Some(n) = self.try_eval_const_int(len, None) else {
            self.errors.push(
                SemaError::new("array length must be known at compile time", len.span)
                    .with_fix("use a number or `const` expression"),
            );
            return Type::Error;
        };
        if n < 0 {
            self.errors.push(
                SemaError::new(format!("array length cannot be negative (`{n}`)"), len.span)
                    .with_fix("use `0` or a positive integer"),
            );
            return Type::Error;
        }
        let Ok(len_usize) = usize::try_from(n) else {
            self.errors.push(
                SemaError::new(format!("array length `{n}` is too large"), len.span)
                    .with_fix("use a smaller array length"),
            );
            return Type::Error;
        };
        if elem_ty.is_error() {
            Type::Error
        } else {
            Type::Array {
                len: len_usize,
                elem: Box::new(elem_ty),
            }
        }
    }

    /// Ensures `ref T`, `weak T`, `Lock[T]` never hold views, and containers never hold
    /// capabilities.
    pub(super) fn check_storable_container_fields(&mut self) {
        let mut checks: Vec<(Span, Type)> = Vec::new();
        for s in &self.struct_defs {
            for f in &s.fields {
                checks.push((f.span, f.ty.clone()));
            }
        }
        for e in &self.enum_defs {
            for v in &e.variants {
                for f in &v.fields {
                    if contains_mut_ptr(
                        &f.ty,
                        &self.struct_defs,
                        &self.enum_defs,
                        &self.distinct_defs,
                    ) {
                        let name = self.type_name(&f.ty);
                        self.errors.push(
                            SemaError::new(
                                format!("enum variant cannot store `{name}` (`MutPtr` cannot live in an enum)"),
                                f.span,
                            )
                            .with_fix("use `Ptr[T]` for a read-only pointer, or keep `MutPtr` in a local, parameter, or writable view struct"),
                        );
                    }
                    checks.push((f.span, f.ty.clone()));
                }
            }
        }
        for (span, ty) in checks {
            self.check_type_container_rules(&ty, span);
        }
    }

    pub(super) fn type_can_reach_mut_fn(
        &self,
        ty: &Type,
        seen_mut: bool,
        visiting: &mut HashSet<(TypeOwner, bool)>,
    ) -> bool {
        match ty.peel_alias() {
            Type::Weak(_) => false,
            Type::Fn { .. } => seen_mut,
            Type::Lock(inner) | Type::Atomic(inner) => {
                self.type_can_reach_mut_fn(inner, true, visiting)
            }
            Type::Ref(inner)
            | Type::List(inner)
            | Type::Array { elem: inner, .. }
            | Type::Option(inner)
            | Type::View(inner) => self.type_can_reach_mut_fn(inner, seen_mut, visiting),
            Type::Result { ok, err } => {
                self.type_can_reach_mut_fn(ok, seen_mut, visiting)
                    || self.type_can_reach_mut_fn(err, seen_mut, visiting)
            }
            Type::Struct(sid) => {
                if !visiting.insert((TypeOwner::Struct(*sid), seen_mut)) {
                    return false;
                }
                self.struct_defs[sid.0]
                    .fields
                    .iter()
                    .any(|f| self.type_can_reach_mut_fn(&f.ty, seen_mut, visiting))
            }
            Type::Enum(eid) => {
                if !visiting.insert((TypeOwner::Enum(*eid), seen_mut)) {
                    return false;
                }
                self.enum_defs[eid.0].variants.iter().any(|v| {
                    v.fields
                        .iter()
                        .any(|f| self.type_can_reach_mut_fn(&f.ty, seen_mut, visiting))
                })
            }
            Type::Distinct(did) => {
                if !visiting.insert((TypeOwner::Distinct(*did), seen_mut)) {
                    return false;
                }
                self.type_can_reach_mut_fn(&self.distinct_defs[did.0].repr_ty, seen_mut, visiting)
            }
            _ => false,
        }
    }

    /// Returns true if cloning `ty` by value would shallow-copy a `fn(...)` closure environment
    /// (closures behind `ref` are safe because cloning `ref` only bumps the refcount).
    pub(super) fn type_contains_unboxed_fn(&self, ty: &Type) -> bool {
        let mut visiting = HashSet::new();
        self.type_contains_unboxed_fn_inner(ty, &mut visiting)
    }

    fn type_contains_unboxed_fn_inner(&self, ty: &Type, visiting: &mut HashSet<TypeOwner>) -> bool {
        match ty.peel_alias() {
            Type::Fn { .. } => true,
            Type::Ref(_) | Type::Weak(_) => false,
            Type::Array { elem: inner, .. }
            | Type::Option(inner)
            | Type::View(inner)
            | Type::Atomic(inner) => self.type_contains_unboxed_fn_inner(inner, visiting),
            Type::Result { ok, err } => {
                self.type_contains_unboxed_fn_inner(ok, visiting)
                    || self.type_contains_unboxed_fn_inner(err, visiting)
            }
            Type::Distinct(did) => {
                if !visiting.insert(TypeOwner::Distinct(*did)) {
                    return false;
                }
                self.type_contains_unboxed_fn_inner(&self.distinct_defs[did.0].repr_ty, visiting)
            }
            _ => false,
        }
    }

    /// Returns true if `ty` contains any `weak T` handle (`clone_in` / `try_clone_in`
    /// cannot copy `weak` handles into another allocator).
    pub(super) fn type_contains_weak(&self, ty: &Type) -> bool {
        let mut visiting = HashSet::new();
        self.type_contains_weak_inner(ty, &mut visiting)
    }

    fn type_contains_weak_inner(&self, ty: &Type, visiting: &mut HashSet<TypeOwner>) -> bool {
        match ty.peel_alias() {
            Type::Weak(_) => true,
            Type::Ref(inner)
            | Type::List(inner)
            | Type::Array { elem: inner, .. }
            | Type::Option(inner)
            | Type::View(inner)
            | Type::Lock(inner)
            | Type::Atomic(inner) => self.type_contains_weak_inner(inner, visiting),
            Type::Result { ok, err } => {
                self.type_contains_weak_inner(ok, visiting)
                    || self.type_contains_weak_inner(err, visiting)
            }
            Type::Struct(sid) => {
                if !visiting.insert(TypeOwner::Struct(*sid)) {
                    return false;
                }
                self.struct_defs[sid.0]
                    .fields
                    .iter()
                    .any(|f| self.type_contains_weak_inner(&f.ty, visiting))
            }
            Type::Enum(eid) => {
                if !visiting.insert(TypeOwner::Enum(*eid)) {
                    return false;
                }
                self.enum_defs[eid.0].variants.iter().any(|v| {
                    v.fields
                        .iter()
                        .any(|f| self.type_contains_weak_inner(&f.ty, visiting))
                })
            }
            Type::Distinct(did) => {
                if !visiting.insert(TypeOwner::Distinct(*did)) {
                    return false;
                }
                self.type_contains_weak_inner(&self.distinct_defs[did.0].repr_ty, visiting)
            }
            _ => false,
        }
    }

    pub(super) fn check_type_container_rules(&mut self, ty: &Type, span: Span) {
        match ty.peel_alias() {
            Type::Ptr(inner) | Type::MutPtr(inner) => {
                let kw = if matches!(ty.peel_alias(), Type::MutPtr(_)) {
                    "MutPtr"
                } else {
                    "Ptr"
                };
                if is_view_type(
                    inner,
                    &self.struct_defs,
                    &self.enum_defs,
                    &self.distinct_defs,
                ) {
                    let name = self.type_name(inner);
                    self.errors.push(
                        SemaError::new(
                            format!("`{kw}[{name}]` cannot point to view type `{name}`"),
                            span,
                        )
                        .with_fix("point to an owned or value type, or pass the view directly"),
                    );
                } else if contains_capability(
                    inner,
                    &self.struct_defs,
                    &self.enum_defs,
                    &self.distinct_defs,
                ) {
                    self.errors.push(
                        SemaError::new(format!("`{kw}` cannot point to a capability"), span)
                            .with_fix("pass capabilities directly as parameters"),
                    );
                } else {
                    self.check_type_container_rules(inner, span);
                }
            }
            Type::List(inner) => {
                if contains_mut_ptr(
                    inner,
                    &self.struct_defs,
                    &self.enum_defs,
                    &self.distinct_defs,
                ) {
                    let name = self.type_name(inner);
                    self.errors.push(
                        SemaError::new(format!("list `[..]{name}` cannot store `MutPtr`"), span)
                            .with_fix("use `[..]Ptr[T]` for read-only pointers"),
                    );
                } else if contains_unstorable_capability(
                    inner,
                    &self.struct_defs,
                    &self.enum_defs,
                    &self.distinct_defs,
                ) {
                    self.errors.push(
                        SemaError::new("list `[..]T` cannot store a capability", span)
                            .with_fix("pass capabilities explicitly as parameters"),
                    );
                } else {
                    self.check_type_container_rules(inner, span);
                }
            }
            Type::Ref(inner) => self.check_ref_or_weak_container_rules(inner, true, span),
            Type::Weak(inner) => self.check_ref_or_weak_container_rules(inner, false, span),
            Type::Lock(inner) => {
                if is_view_type(
                    inner,
                    &self.struct_defs,
                    &self.enum_defs,
                    &self.distinct_defs,
                ) {
                    let name = self.type_name(inner);
                    self.errors.push(
                        SemaError::new(
                            format!("`Lock[{name}]` cannot store view type `{name}`"),
                            span,
                        )
                        .with_fix("use an owned type inside `Lock`"),
                    );
                } else if contains_capability(
                    inner,
                    &self.struct_defs,
                    &self.enum_defs,
                    &self.distinct_defs,
                ) {
                    self.errors.push(
                        SemaError::new("`Lock` cannot store a capability", span)
                            .with_fix("pass capabilities explicitly as parameters"),
                    );
                } else {
                    self.check_type_container_rules(inner, span);
                }
            }
            Type::Array { elem, .. } => {
                if contains_mut_ptr(
                    elem,
                    &self.struct_defs,
                    &self.enum_defs,
                    &self.distinct_defs,
                ) {
                    let name = self.type_name(elem);
                    self.errors.push(
                        SemaError::new(
                            format!(
                                "array cannot store `{name}` (`MutPtr` cannot live in an array)"
                            ),
                            span,
                        )
                        .with_fix("use `Ptr[T]` for read-only pointers"),
                    );
                }
                self.check_type_container_rules(elem, span);
            }
            Type::View(elem) => {
                if contains_mut_ptr(
                    elem,
                    &self.struct_defs,
                    &self.enum_defs,
                    &self.distinct_defs,
                ) {
                    let name = self.type_name(elem);
                    self.errors.push(
                        SemaError::new(format!("view `[]{name}` cannot hold `MutPtr`"), span)
                            .with_fix("use `[]Ptr[T]` for read-only pointers"),
                    );
                }
                self.check_type_container_rules(elem, span);
            }
            Type::Option(elem) => {
                if contains_mut_ptr(
                    elem,
                    &self.struct_defs,
                    &self.enum_defs,
                    &self.distinct_defs,
                ) && !elem.is_mut_ptr()
                {
                    let name = self.type_name(elem);
                    self.errors.push(
                        SemaError::new(
                            format!("`Option[{name}]` cannot wrap a `MutPtr` container; only `Option[MutPtr[T]]` is allowed"),
                            span,
                        )
                        .with_fix("use `Option[MutPtr[T]]` directly"),
                    );
                }
                self.check_type_container_rules(elem, span);
            }
            Type::Result { ok, err } => {
                if contains_mut_ptr(ok, &self.struct_defs, &self.enum_defs, &self.distinct_defs)
                    || contains_mut_ptr(
                        err,
                        &self.struct_defs,
                        &self.enum_defs,
                        &self.distinct_defs,
                    )
                {
                    self.errors.push(
                        SemaError::new("`Result` cannot store `MutPtr`", span).with_fix(
                            "use `Ptr[T]` for read-only pointers, or `Option[MutPtr[T]]`",
                        ),
                    );
                }
                self.check_type_container_rules(ok, span);
                self.check_type_container_rules(err, span);
            }
            Type::Distinct(did) => {
                let repr = self.distinct_defs[did.0].repr_ty.clone();
                self.check_type_container_rules(&repr, span);
            }
            _ => {}
        }
    }

    fn check_ref_or_weak_container_rules(&mut self, inner: &Type, is_ref: bool, span: Span) {
        let kw = if is_ref { "ref" } else { "weak" };
        if is_view_type(
            inner,
            &self.struct_defs,
            &self.enum_defs,
            &self.distinct_defs,
        ) {
            let name = self.type_name(inner);
            self.errors.push(
                SemaError::new(
                    format!("`{kw} {name}` cannot store view type `{name}`"),
                    span,
                )
                .with_fix("use an owned type instead of a view"),
            );
        } else if contains_unstorable_capability(
            inner,
            &self.struct_defs,
            &self.enum_defs,
            &self.distinct_defs,
        ) {
            self.errors.push(
                SemaError::new(format!("`{kw}` cannot store a capability"), span)
                    .with_fix("pass capabilities explicitly as parameters"),
            );
        } else if is_ref && self.type_can_reach_mut_fn(inner, false, &mut HashSet::new()) {
            let name = self.type_name(inner);
            self.errors.push(
                SemaError::new(
                    format!(
                        "`ref {name}` can form a reference cycle through `Lock` and a closure (`fn(...)`) that would leak memory"
                    ),
                    span,
                )
                .with_fix("break the cycle with `weak` or store nodes in a `Pool`"),
            );
        } else {
            self.check_type_container_rules(inner, span);
        }
    }
}

pub(super) use denim_syntax::is_builtin_type_name;

/// Which capabilities a type walk counts.
#[derive(Clone, Copy, PartialEq, Eq)]
enum CapWalk {
    /// Every capability.
    Every,
    /// Every capability but an `Alloc` that a struct or enum keeps: a value that remembers its
    /// allocator may be stored in a container. Where its `Alloc` came from is checked on MIR.
    BesidesKeptAlloc,
}

pub(super) fn contains_capability(
    ty: &Type,
    structs: &[HirStruct],
    enums: &[HirEnum],
    distincts: &[HirDistinct],
) -> bool {
    CapSearch::new(structs, enums, distincts, CapWalk::Every).find(ty, false)
}

/// Returns `true` if `ty` cannot be a list element, a `ref` target or a type argument because
/// of a capability.
pub(super) fn contains_unstorable_capability(
    ty: &Type,
    structs: &[HirStruct],
    enums: &[HirEnum],
    distincts: &[HirDistinct],
) -> bool {
    CapSearch::new(structs, enums, distincts, CapWalk::BesidesKeptAlloc).find(ty, false)
}

struct CapSearch<'a> {
    structs: &'a [HirStruct],
    enums: &'a [HirEnum],
    distincts: &'a [HirDistinct],
    walk: CapWalk,
    visited_structs: HashSet<StructId>,
    visited_enums: HashSet<EnumId>,
}

impl<'a> CapSearch<'a> {
    fn new(
        structs: &'a [HirStruct],
        enums: &'a [HirEnum],
        distincts: &'a [HirDistinct],
        walk: CapWalk,
    ) -> Self {
        Self {
            structs,
            enums,
            distincts,
            walk,
            visited_structs: HashSet::new(),
            visited_enums: HashSet::new(),
        }
    }

    /// `kept` says that a struct or enum holds `ty`.
    fn find(&mut self, ty: &Type, kept: bool) -> bool {
        match ty.peel_alias() {
            Type::Cap(cap) => {
                !(kept && self.walk == CapWalk::BesidesKeptAlloc && *cap == CapKind::Alloc)
            }
            Type::Array { elem, .. }
            | Type::View(elem)
            | Type::List(elem)
            | Type::Ref(elem)
            | Type::Weak(elem)
            | Type::Lock(elem)
            | Type::Atomic(elem)
            | Type::Option(elem) => self.find(elem, kept),
            Type::Result { ok, err } => self.find(ok, kept) || self.find(err, kept),
            Type::Struct(sid) => {
                let structs = self.structs;
                self.visited_structs.insert(*sid)
                    && structs
                        .get(sid.0)
                        .is_some_and(|s| s.fields.iter().any(|f| self.find(&f.ty, true)))
            }
            Type::Enum(eid) => {
                let enums = self.enums;
                self.visited_enums.insert(*eid)
                    && enums.get(eid.0).is_some_and(|e| {
                        e.variants
                            .iter()
                            .any(|v| v.fields.iter().any(|f| self.find(&f.ty, true)))
                    })
            }
            Type::Distinct(did) => {
                let distincts = self.distincts;
                distincts
                    .get(did.0)
                    .is_some_and(|d| self.find(&d.repr_ty, kept))
            }
            _ => false,
        }
    }
}
