//! Built-in container and concurrency method checking: `[..]T`, `ref`, `weak`, `Atomic`, `Lock`.

use denim_syntax::Span;
use denim_syntax::ast::{CallArg, Ident, ParamMode};

use crate::diagnostic::SemaError;
use crate::hir::{HirCallArg, HirExpr, HirExprKind, HirMethod, is_copy_type};
use crate::types::{CapKind, FloatKind, IntKind, StdIntrinsic, Type, TypeOwner};

use super::Checker;
use super::context::{FnContext, ParamSig};
use super::expr::hir_error;
use super::renamed::{current_sort_name, plain_sort_call};

impl<'a> Checker<'a> {
    pub(super) fn check_float_from_bits_call(
        &mut self,
        kind: FloatKind,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let bits_k = kind.bits_int_kind();
        let params = vec![ParamSig::plain(
            ParamMode::Read,
            "bits",
            Type::Int(bits_k),
            span,
        )];
        let name = format!("{}.from_bits", kind.name());
        let hir_args = self.check_call_args(&name, &params, args, span, ctx);
        HirExpr {
            kind: HirExprKind::StdIntrinsic {
                kind: StdIntrinsic::FloatFromBits,
                args: hir_args,
            },
            ty: Type::Float(kind),
            span,
        }
    }

    pub(super) fn check_float_method_call(
        &mut self,
        hir_recv: HirExpr,
        kind: FloatKind,
        method: &Ident,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if matches!(
            method.name.as_str(),
            "clone" | "try_clone" | "clone_in" | "try_clone_in"
        ) {
            return self.check_generic_clone_method(hir_recv, method, args, span, ctx);
        }
        if method.name == "total_lt" {
            let params = vec![ParamSig::plain(
                ParamMode::Read,
                "other",
                Type::Float(kind),
                span,
            )];
            let name = format!("{}.total_lt", kind.name());
            let mut hir_args = self.check_call_args(&name, &params, args, span, ctx);
            let recv_span = hir_recv.span;
            let mut all_args = Vec::with_capacity(1 + hir_args.len());
            all_args.push(HirCallArg {
                mutable: false,
                mode: ParamMode::Read,
                value: hir_recv,
                span: recv_span,
            });
            all_args.append(&mut hir_args);
            return HirExpr {
                kind: HirExprKind::StdIntrinsic {
                    kind: StdIntrinsic::FloatTotalLt,
                    args: all_args,
                },
                ty: Type::Bool,
                span,
            };
        }
        let (intrinsic, ret_ty) = match method.name.as_str() {
            "sqrt" => (StdIntrinsic::FloatSqrt, Type::Float(kind)),
            "abs" => (StdIntrinsic::FloatAbs, Type::Float(kind)),
            "floor" => (StdIntrinsic::FloatFloor, Type::Float(kind)),
            "ceil" => (StdIntrinsic::FloatCeil, Type::Float(kind)),
            "trunc" => (StdIntrinsic::FloatTrunc, Type::Float(kind)),
            "round" => (StdIntrinsic::FloatRound, Type::Float(kind)),
            "is_nan" => (StdIntrinsic::FloatIsNan, Type::Bool),
            "is_finite" => (StdIntrinsic::FloatIsFinite, Type::Bool),
            "to_bits" => (StdIntrinsic::FloatToBits, Type::Int(kind.bits_int_kind())),
            "checked_int" => (
                StdIntrinsic::FloatCheckedInt,
                Type::Option(Box::new(Type::Int(IntKind::Int))),
            ),
            _ => {
                self.mark_call_args_used(args, ctx);
                self.errors.push(
                    SemaError::new(
                        format!("`{}` has no method `{}`", kind.name(), method.name),
                        method.span,
                    )
                    .with_fix(
                        "available float methods: `sqrt`, `abs`, `floor`, `ceil`, `trunc`, `round`, `is_nan`, `is_finite`, `to_bits`, `checked_int`, `total_lt`",
                    ),
                );
                return hir_error(span);
            }
        };
        if !args.is_empty() {
            self.mark_call_args_used(args, ctx);
            self.errors.push(
                SemaError::new(
                    format!(
                        "`{}.{}` takes 0 arguments, but got {}",
                        kind.name(),
                        method.name,
                        args.len()
                    ),
                    span,
                )
                .with_fix(format!("call `.{}()` with no arguments", method.name)),
            );
            return hir_error(span);
        }
        let recv_span = hir_recv.span;
        HirExpr {
            kind: HirExprKind::StdIntrinsic {
                kind: intrinsic,
                args: vec![HirCallArg {
                    mutable: false,
                    mode: ParamMode::Read,
                    value: hir_recv,
                    span: recv_span,
                }],
            },
            ty: ret_ty,
            span,
        }
    }

    pub(super) fn check_list_method_call(
        &mut self,
        hir_recv: HirExpr,
        elem_ty: Type,
        method: &Ident,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        match method.name.as_str() {
            "clone" => self.check_list_clone_method(hir_recv, elem_ty, false, args, span, ctx),
            "try_clone" => self.check_list_clone_method(hir_recv, elem_ty, true, args, span, ctx),
            "clone_in" | "try_clone_in" => {
                self.check_generic_clone_method(hir_recv, method, args, span, ctx)
            }
            "take" => self.check_take_method(hir_recv, args, span, ctx),
            "push" | "try_push" | "insert" | "try_insert" | "append" | "try_append" | "pop"
            | "clear" | "truncate" | "reserve" | "try_reserve" | "swap" => {
                self.check_list_mut_method(hir_recv, elem_ty, method, args, span, ctx)
            }
            name if is_sort_or_search_name(name) => {
                self.report_sort_search_method_rewrite(&hir_recv, method, args, span, ctx)
            }
            "utf8" | "raw_str" if *elem_ty.peel_alias() == Type::Int(IntKind::U8) => {
                self.check_bytes_method_call(hir_recv, method, args, span, ctx)
            }
            _ => {
                self.mark_call_args_used(args, ctx);
                self.report_missing_method(&hir_recv, hir_recv.span, method, args);
                hir_error(span)
            }
        }
    }

    pub(super) fn check_option_method_call(
        &mut self,
        hir_recv: HirExpr,
        method: &Ident,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if method.name == "take" {
            return self.check_take_method(hir_recv, args, span, ctx);
        }
        if matches!(
            method.name.as_str(),
            "clone" | "try_clone" | "clone_in" | "try_clone_in"
        ) {
            return self.check_generic_clone_method(hir_recv, method, args, span, ctx);
        }
        if matches!(method.name.as_str(), "is_some" | "is_none") {
            let cmp_op = if method.name == "is_some" { "!=" } else { "==" };
            let recv_text = self.slice(hir_recv.span).trim();
            let prefix = self.source.get(..span.start).unwrap_or("").trim_end();
            let repl = if prefix.ends_with('!') {
                format!("({recv_text} {cmp_op} None)")
            } else {
                format!("{recv_text} {cmp_op} None")
            };
            let mut err = SemaError::new(
                format!(
                    "`Option` has no `.{}()` method; compare with `None` instead",
                    method.name
                ),
                span,
            );
            if args.is_empty() && !recv_text.contains(['\n', '\r']) {
                err = err.with_safe_fix(
                    span,
                    repl,
                    format!("replaced `.{}()` with `{cmp_op} None`", method.name),
                );
            } else {
                err = err.with_fix(format!("write `{recv_text} {cmp_op} None`"));
            }
            self.mark_call_args_used(args, ctx);
            self.errors.push(err);
            return hir_error(span);
        }
        self.mark_call_args_used(args, ctx);
        self.report_missing_method(&hir_recv, hir_recv.span, method, args);
        hir_error(span)
    }

    pub(super) fn check_result_method_call(
        &mut self,
        hir_recv: HirExpr,
        method: &Ident,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if matches!(
            method.name.as_str(),
            "clone" | "try_clone" | "clone_in" | "try_clone_in"
        ) {
            return self.check_generic_clone_method(hir_recv, method, args, span, ctx);
        }
        let hir_method = match method.name.as_str() {
            "is_ok" => HirMethod::ResultIsOk,
            "is_err" => HirMethod::ResultIsErr,
            _ => {
                self.mark_call_args_used(args, ctx);
                self.report_missing_method(&hir_recv, hir_recv.span, method, args);
                return hir_error(span);
            }
        };
        let hir_args = self.check_call_args(&method.name, &[], args, span, ctx);
        HirExpr {
            kind: HirExprKind::MethodCall {
                receiver: Box::new(hir_recv),
                method: hir_method,
                args: hir_args,
            },
            ty: Type::Bool,
            span,
        }
    }

    pub(super) fn check_string_method_call(
        &mut self,
        hir_recv: HirExpr,
        method: &Ident,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if method.name == "take" {
            return self.check_take_method(hir_recv, args, span, ctx);
        }
        if matches!(
            method.name.as_str(),
            "clone" | "try_clone" | "clone_in" | "try_clone_in"
        ) {
            return self.check_generic_clone_method(hir_recv, method, args, span, ctx);
        }
        if method.name == "split"
            && args.len() == 1
            && matches!(
                &args[0].value.kind,
                denim_syntax::ast::ExprKind::StringLit(s) if s.is_empty()
            )
        {
            let tail_span = Span::new(method.span.start, span.end);
            let mut err = SemaError::new(
                "`split(\"\")` cannot split on an empty separator; use `.chars()` instead",
                span,
            );
            if !self.slice(tail_span).contains('\n') {
                err = err.with_code_fix(tail_span, "chars()");
            } else {
                err = err.with_fix("use `.chars()` to iterate over characters");
            }
            self.errors.push(err);
            return hir_error(span);
        }
        self.ensure_core_loaded();
        if self
            .method_map
            .contains_key(&(TypeOwner::BuiltinString, method.name.clone()))
        {
            let recv_span = hir_recv.span;
            return self.check_owner_method_call(
                TypeOwner::BuiltinString,
                "string",
                hir_recv,
                recv_span,
                method,
                args,
                span,
                ctx,
            );
        }
        self.report_missing_method(&hir_recv, hir_recv.span, method, args);
        hir_error(span)
    }

    pub(super) fn check_int_method_call(
        &mut self,
        hir_recv: HirExpr,
        kind: IntKind,
        method: &Ident,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if matches!(
            method.name.as_str(),
            "clone" | "try_clone" | "clone_in" | "try_clone_in"
        ) {
            return self.check_generic_clone_method(hir_recv, method, args, span, ctx);
        }
        self.ensure_core_loaded();
        let owner = TypeOwner::BuiltinInt(kind);
        if self.method_map.contains_key(&(owner, method.name.clone())) {
            let recv_span = hir_recv.span;
            return self.check_owner_method_call(
                owner,
                kind.name(),
                hir_recv,
                recv_span,
                method,
                args,
                span,
                ctx,
            );
        }
        self.mark_call_args_used(args, ctx);
        self.report_missing_method(&hir_recv, hir_recv.span, method, args);
        hir_error(span)
    }

    pub(super) fn check_bytes_method_call(
        &mut self,
        hir_recv: HirExpr,
        method: &Ident,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        self.ensure_core_loaded();
        if self
            .method_map
            .contains_key(&(TypeOwner::BuiltinBytes, method.name.clone()))
        {
            let recv_span = hir_recv.span;
            let bytes_ty = Type::View(Box::new(Type::Int(IntKind::U8)));
            let coerced_recv = match self.peel_distinct(&hir_recv.ty) {
                Type::Array { .. } => HirExpr {
                    kind: HirExprKind::ArrayToView(Box::new(hir_recv)),
                    ty: bytes_ty,
                    span: recv_span,
                },
                Type::List(_) => HirExpr {
                    kind: HirExprKind::ListToView(Box::new(hir_recv)),
                    ty: bytes_ty,
                    span: recv_span,
                },
                _ => hir_recv,
            };
            return self.check_owner_method_call(
                TypeOwner::BuiltinBytes,
                "[]u8",
                coerced_recv,
                recv_span,
                method,
                args,
                span,
                ctx,
            );
        }
        self.report_missing_method(&hir_recv, hir_recv.span, method, args);
        hir_error(span)
    }

    pub(super) fn check_generic_clone_method(
        &mut self,
        hir_recv: HirExpr,
        method: &Ident,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let recv_ty = hir_recv.ty.clone();
        let is_stored_in_field = matches!(hir_recv.kind, HirExprKind::Field { .. });
        if !is_stored_in_field && self.type_contains_unboxed_fn(&recv_ty) {
            self.errors.push(
                SemaError::new(
                    format!(
                        "cannot clone `{}` because a `fn(...)` value outside a struct, enum or list may borrow",
                        self.type_name(&recv_ty)
                    ),
                    span,
                )
                .with_fix("store it in a struct field, or wrap it in `ref`"),
            );
        }
        let needs_alloc_arg = matches!(method.name.as_str(), "clone_in" | "try_clone_in");
        let fallible = matches!(method.name.as_str(), "try_clone" | "try_clone_in");
        self.check_type_is_clonable(&recv_ty, !needs_alloc_arg, span);
        if needs_alloc_arg && self.type_contains_weak(&recv_ty) {
            self.errors.push(
                SemaError::new(
                    format!(
                        "cannot copy `{}` into another allocator because it holds `weak`",
                        self.type_name(&recv_ty)
                    ),
                    span,
                )
                .with_fix(
                    "upgrade or drop `weak` handles instead of copying them into another allocator",
                ),
            );
        }
        let hir_args = if needs_alloc_arg {
            let Some(args) = self.check_clone_in_alloc_arg(method, args, span, ctx) else {
                return hir_error(span);
            };
            args
        } else {
            self.check_call_args(&method.name, &[], args, span, ctx)
        };
        let clone_ty = match self.peel_distinct(&recv_ty) {
            Type::View(elem) => Type::List(elem.clone()),
            _ => recv_ty,
        };
        let (hir_method, ty) = match (needs_alloc_arg, fallible) {
            (false, false) => (HirMethod::ValueClone, clone_ty),
            (false, true) => {
                let alloc_err = Type::Enum(self.ensure_alloc_error_enum());
                (
                    HirMethod::ValueTryClone,
                    Type::Result {
                        ok: Box::new(clone_ty),
                        err: Box::new(alloc_err),
                    },
                )
            }
            (true, false) => (HirMethod::CloneIn, clone_ty),
            (true, true) => {
                let alloc_err = Type::Enum(self.ensure_alloc_error_enum());
                (
                    HirMethod::TryCloneIn,
                    Type::Result {
                        ok: Box::new(clone_ty),
                        err: Box::new(alloc_err),
                    },
                )
            }
        };
        HirExpr {
            kind: HirExprKind::MethodCall {
                receiver: Box::new(hir_recv),
                method: hir_method,
                args: hir_args,
            },
            ty,
            span,
        }
    }

    fn check_clone_in_alloc_arg(
        &mut self,
        method: &Ident,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> Option<Vec<HirCallArg>> {
        let method_name = method.name.as_str();
        if args.len() != 1 {
            self.errors.push(
                SemaError::new(
                    format!(
                        "`{method_name}` expects 1 allocator argument, got {}",
                        args.len()
                    ),
                    span,
                )
                .with_fix(format!("pass `mem.heap`: `x.{method_name}(mem.heap)`")),
            );
            return None;
        }
        let raw = self.check_expr(&args[0].value, Some(&Type::Cap(CapKind::Alloc)), ctx);
        if !raw.ty.is_error() && !raw.ty.is_never() {
            if self.has_alloc_method(&raw.ty) {
                self.report_non_heap_clone_in(method, args[0].span, span, ctx.in_scoped_alloc);
            } else if raw.ty != Type::Cap(CapKind::Alloc) {
                let got = self.type_name(&raw.ty);
                self.errors.push(
                    SemaError::new(
                        format!("`{method_name}` expects `Alloc`, got `{got}`"),
                        args[0].span,
                    )
                    .with_fix("pass `mem.heap`"),
                );
            } else if !matches!(
                raw.kind,
                HirExprKind::StdIntrinsic {
                    kind: StdIntrinsic::MemHeap,
                    ..
                }
            ) {
                self.report_non_heap_clone_in(method, args[0].span, span, ctx.in_scoped_alloc);
            }
        }
        Some(vec![HirCallArg {
            mutable: false,
            mode: ParamMode::Read,
            value: raw,
            span: args[0].span,
        }])
    }

    /// Rejects `clone_in(a)` / `try_clone_in(a)` when `a` is not `mem.heap`
    /// (`spec/core-soundness.md`): scoped allocators only hand out memory inside `with Alloc = a`.
    fn report_non_heap_clone_in(
        &mut self,
        method: &Ident,
        arg_span: Span,
        call_span: Span,
        in_scoped_alloc: bool,
    ) {
        let method_name = method.name.as_str();
        let plain_clone = if method_name == "try_clone_in" {
            "try_clone"
        } else {
            "clone"
        };
        let mut err = SemaError::new(format!("`{method_name}` only takes `mem.heap`"), arg_span);
        if in_scoped_alloc {
            let call_tail = Span::new(method.span.start, call_span.end);
            if !self.slice(call_tail).contains('\n') {
                err = err.with_code_fix(call_tail, format!("{plain_clone}()"));
            }
            err = err.with_hint(format!(
                "inside `with Alloc = ...`, `.{plain_clone}()` already copies into that allocator"
            ));
        } else {
            if !self.slice(arg_span).contains('\n') {
                err = err.with_code_fix(arg_span, "mem.heap");
            }
            err = err.with_hint(format!(
                "an arena, `FixedBuf`, or `Limit` hands out memory only inside `with Alloc = ...`, where `.{plain_clone}()` copies into it"
            ));
        }
        self.errors.push(err);
    }

    pub(super) fn check_ref_new_call(
        &mut self,
        fallible: bool,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let name = if fallible { "ref.try_new" } else { "ref.new" };
        if args.len() != 1 {
            self.errors.push(
                SemaError::new(
                    format!("`{name}` expects 1 argument, got {}", args.len()),
                    span,
                )
                .with_fix(format!("call `{name}(value)`")),
            );
            return hir_error(span);
        }
        let arg = &args[0];
        let inner = self.check_expr(&arg.value, None, ctx);
        if inner.ty.is_error() {
            return hir_error(span);
        }
        if arg.mode == ParamMode::Own {
            self.maybe_hint_redundant_own(&inner.ty, arg.value.span, arg.span);
        } else {
            self.check_non_string_move_place(&format!("`{name}`"), &inner, arg.span, ctx);
        }
        let inner_ty = inner.ty.clone();
        if crate::hir::is_view_type(
            &inner_ty,
            &self.struct_defs,
            &self.enum_defs,
            &self.distinct_defs,
        ) {
            let ty_name = self.type_name(&inner_ty);
            self.errors.push(
                SemaError::new(
                    format!("cannot allocate view type `{ty_name}` inside `ref`"),
                    arg.span,
                )
                .with_fix("use an owned type such as `[..]T` instead of a view"),
            );
            return hir_error(span);
        }
        let ref_ty = Type::Ref(Box::new(inner_ty));
        if fallible {
            let alloc_err = Type::Enum(self.ensure_alloc_error_enum());
            HirExpr {
                kind: HirExprKind::RefTryNew(Box::new(inner)),
                ty: Type::Result {
                    ok: Box::new(ref_ty),
                    err: Box::new(alloc_err),
                },
                span,
            }
        } else {
            HirExpr {
                kind: HirExprKind::Ref(Box::new(inner)),
                ty: ref_ty,
                span,
            }
        }
    }

    fn list_append_signature(
        &mut self,
        elem_ty: Type,
        method: &Ident,
        span: Span,
    ) -> (HirMethod, Vec<ParamSig>, Type) {
        if !is_copy_type(
            &elem_ty,
            &self.struct_defs,
            &self.enum_defs,
            &self.distinct_defs,
        ) && self.type_contains_unboxed_fn(&elem_ty)
        {
            self.errors.push(
                SemaError::new(
                    format!(
                        "cannot `{}` elements of type `{}` because a `fn(...)` value outside a struct, enum or list may borrow",
                        method.name,
                        self.type_name(&elem_ty)
                    ),
                    span,
                )
                .with_fix("wrap the closure in `ref` or move elements with `push`"),
            );
        }
        self.check_type_is_clonable(&elem_ty, true, span);
        let view_ty = Type::View(Box::new(elem_ty));
        let params = vec![ParamSig::plain(
            ParamMode::Read,
            "items",
            view_ty,
            method.span,
        )];
        if method.name == "append" {
            (HirMethod::ListAppend, params, Type::Void)
        } else {
            let alloc_err = Type::Enum(self.ensure_alloc_error_enum());
            (
                HirMethod::ListTryAppend,
                params,
                Type::Result {
                    ok: Box::new(Type::Void),
                    err: Box::new(alloc_err),
                },
            )
        }
    }

    fn list_mut_method_signature(
        &mut self,
        elem_ty: Type,
        method: &Ident,
        span: Span,
    ) -> (HirMethod, Vec<ParamSig>, Type) {
        let int_ty = Type::Int(IntKind::Int);
        let alloc_result = |this: &mut Self| Type::Result {
            ok: Box::new(Type::Void),
            err: Box::new(Type::Enum(this.ensure_alloc_error_enum())),
        };
        let own_val = |ty: Type| ParamSig::plain(ParamMode::Own, "value", ty, method.span);
        let read_int = |name: &str| ParamSig::plain(ParamMode::Read, name, int_ty, method.span);
        match method.name.as_str() {
            "push" => (HirMethod::ListPush, vec![own_val(elem_ty)], Type::Void),
            "try_push" => (
                HirMethod::ListTryPush,
                vec![own_val(elem_ty)],
                alloc_result(self),
            ),
            "insert" => (
                HirMethod::ListInsert,
                vec![read_int("index"), own_val(elem_ty)],
                Type::Void,
            ),
            "try_insert" => (
                HirMethod::ListTryInsert,
                vec![read_int("index"), own_val(elem_ty)],
                alloc_result(self),
            ),
            "append" | "try_append" => self.list_append_signature(elem_ty, method, span),
            "pop" => (
                HirMethod::ListPop,
                Vec::new(),
                Type::Option(Box::new(elem_ty)),
            ),
            "clear" => (HirMethod::ListClear, Vec::new(), Type::Void),
            "swap" => list_swap_signature(method.span),
            "truncate" => (
                HirMethod::ListTruncate,
                vec![read_int("new_len")],
                Type::Void,
            ),
            "reserve" => (HirMethod::ListReserve, vec![read_int("cap")], Type::Void),
            "try_reserve" => (
                HirMethod::ListTryReserve,
                vec![read_int("cap")],
                alloc_result(self),
            ),
            _ => unreachable!(),
        }
    }

    pub(super) fn check_list_mut_method(
        &mut self,
        hir_recv: HirExpr,
        elem_ty: Type,
        method: &Ident,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if let Err(err) = self.check_place_mutability(&hir_recv, ctx) {
            self.errors.push(*err);
        }
        self.mark_capture_mutated(&hir_recv, ctx);
        if let HirExprKind::Local(lid) = hir_recv.kind
            && ctx
                .pending_locals
                .get(&lid)
                .is_some_and(|p| p.kind == super::first_use::PendingKind::RemovedEmptyList)
        {
            let elem_arg_idx = match method.name.as_str() {
                "push" | "try_push" if args.len() == 1 => Some((0, false)),
                "insert" | "try_insert" if args.len() == 2 => Some((1, false)),
                "append" | "try_append" if args.len() == 1 => Some((0, true)),
                _ => None,
            };
            if let Some((idx, is_seq)) = elem_arg_idx
                && !super::first_use::is_undecided_or_literal_expr(&args[idx].value, ctx)
            {
                let probe = self.check_expr(&args[idx].value, None, ctx);
                if !probe.ty.is_error() && !probe.ty.is_never() {
                    let elem = if is_seq {
                        match probe.ty.peel_alias() {
                            Type::Array { elem, .. } | Type::View(elem) | Type::List(elem) => {
                                Some((**elem).clone())
                            }
                            Type::String => Some(Type::Int(IntKind::U8)),
                            _ => None,
                        }
                    } else {
                        Some(probe.ty.clone())
                    };
                    if let Some(el) = elem {
                        self.note_list_local_elem_use(lid, &el, args[idx].span, ctx);
                    }
                }
                if elem_ty.is_error() {
                    return hir_error(span);
                }
            }
        }
        let (hir_method, params, ret_ty) = self.list_mut_method_signature(elem_ty, method, span);

        let err_before = self.errors.len();
        let hir_args = self.check_call_args(&method.name, &params, args, span, ctx);
        if matches!(method.name.as_str(), "append" | "try_append")
            && args.len() == 1
            && self.errors.len() > err_before
        {
            let push_name = if method.name == "append" {
                "push"
            } else {
                "try_push"
            };
            let arg_text = self.slice(args[0].span).to_string();
            if let Some(last) = self.errors.last_mut()
                && last.message.contains("expected `[]")
            {
                last.hint = Some(format!(
                    "to add one element, use `{push_name}({arg_text})`, or wrap it in `[{arg_text}]`"
                ));
            }
        }
        HirExpr {
            kind: HirExprKind::MethodCall {
                receiver: Box::new(hir_recv),
                method: hir_method,
                args: hir_args,
            },
            ty: ret_ty,
            span,
        }
    }

    fn check_list_clone_method(
        &mut self,
        hir_recv: HirExpr,
        elem_ty: Type,
        fallible: bool,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let name = if fallible { "try_clone" } else { "clone" };
        let hir_args = self.check_call_args(name, &[], args, span, ctx);
        if self.type_contains_unboxed_fn(&elem_ty) {
            self.errors.push(
                SemaError::new(
                    format!(
                        "cannot clone `[..]{}` because a `fn(...)` value outside a struct, enum or list may borrow",
                        self.type_name(&elem_ty)
                    ),
                    span,
                )
                .with_fix("wrap the closure in `ref` or avoid cloning the list"),
            );
        }
        self.check_type_is_clonable(&elem_ty, true, span);
        let recv_ty = hir_recv.ty.clone();
        let (method, ty) = if fallible {
            let alloc_err = Type::Enum(self.ensure_alloc_error_enum());
            (
                HirMethod::ListTryClone,
                Type::Result {
                    ok: Box::new(recv_ty),
                    err: Box::new(alloc_err),
                },
            )
        } else {
            (HirMethod::ListClone, recv_ty)
        };
        HirExpr {
            kind: HirExprKind::MethodCall {
                receiver: Box::new(hir_recv),
                method,
                args: hir_args,
            },
            ty,
            span,
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_ref_method_call(
        &mut self,
        hir_recv: HirExpr,
        inner_ty: Type,
        recv_span: Span,
        method: &Ident,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if method.name == "clone" {
            let hir_args = self.check_call_args("clone", &[], args, span, ctx);
            let recv_ty = hir_recv.ty.clone();
            return HirExpr {
                kind: HirExprKind::MethodCall {
                    receiver: Box::new(hir_recv),
                    method: HirMethod::RefClone,
                    args: hir_args,
                },
                ty: recv_ty,
                span,
            };
        }
        if matches!(method.name.as_str(), "clone_in" | "try_clone_in") {
            return self.check_generic_clone_method(hir_recv, method, args, span, ctx);
        }
        let old_make_mut = matches!(method.name.as_str(), "make_mut" | "try_make_mut")
            && self.ref_inner_method_owner(&inner_ty, method).is_none();
        if old_make_mut {
            let new = method.name.replace("make_mut", "clone_mut");
            self.errors.push(
                SemaError::new(format!("`{}` is now `{new}`", method.name), method.span)
                    .with_safe_fix(
                        method.span,
                        new.clone(),
                        format!("renamed `{}` to `{new}`", method.name),
                    ),
            );
        }
        if old_make_mut || matches!(method.name.as_str(), "clone_mut" | "try_clone_mut") {
            return self
                .check_ref_make_mut_call(hir_recv, inner_ty, recv_span, method, args, span, ctx);
        }
        if let Some((owner, owner_name, deref_ty)) = self.ref_inner_method_owner(&inner_ty, method)
        {
            let deref = HirExpr {
                kind: HirExprKind::RefDeref(Box::new(hir_recv)),
                ty: deref_ty,
                span: recv_span,
            };
            return self.check_owner_method_call(
                owner,
                &owner_name,
                deref,
                recv_span,
                method,
                args,
                span,
                ctx,
            );
        }
        if method.name == "get" {
            let hir_args = self.check_call_args("get", &[], args, span, ctx);
            if !is_copy_type(
                &inner_ty,
                &self.struct_defs,
                &self.enum_defs,
                &self.distinct_defs,
            ) {
                let name = self.type_name(&inner_ty);
                self.errors.push(
                    SemaError::new(
                        format!("cannot copy `{name}` out of `ref` with `.get()`"),
                        method.span,
                    )
                    .with_fix("access fields directly or call `.clone()` on the `ref`"),
                );
                return hir_error(span);
            }
            return HirExpr {
                kind: HirExprKind::MethodCall {
                    receiver: Box::new(hir_recv),
                    method: HirMethod::RefGet,
                    args: hir_args,
                },
                ty: inner_ty,
                span,
            };
        }
        self.report_missing_method(&hir_recv, recv_span, method, args);
        hir_error(span)
    }

    #[allow(clippy::too_many_arguments)]
    fn check_ref_make_mut_call(
        &mut self,
        hir_recv: HirExpr,
        inner_ty: Type,
        recv_span: Span,
        method: &Ident,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let fallible = method.name.starts_with("try_");
        let hir_args = self.check_call_args(&method.name, &[], args, span, ctx);
        if let Err(err) = self.check_place_mutability(&hir_recv, ctx) {
            self.errors.push(*err);
        }
        self.mark_capture_mutated(&hir_recv, ctx);
        if self.type_contains_unboxed_fn(&inner_ty) {
            self.errors.push(
                SemaError::new(
                    format!(
                        "cannot call `.{}()` on `ref {}` because a `fn(...)` value outside a struct, enum or list may borrow",
                        method.name,
                        self.type_name(&inner_ty)
                    ),
                    span,
                )
                .with_fix("wrap the closure in its own `ref` or avoid cloning it"),
            );
        }
        self.check_type_is_clonable(&inner_ty, true, span);
        if ctx.allowing_make_mut_span != Some(span) {
            let recv_raw = self.slice(recv_span).trim();
            let recv_text = if recv_raw.is_empty() || recv_raw.contains('\n') {
                "r"
            } else {
                recv_raw
            };
            let (msg, fix) = if fallible {
                (
                    "`.try_clone_mut()` can only be used as `with mut s := ...try_clone_mut()?`",
                    format!("write `with mut s := {recv_text}.try_clone_mut()? {{ ... }}`"),
                )
            } else {
                (
                    "`.clone_mut()` can only be used as the target of `with mut`",
                    format!("write `with mut s := {recv_text}.clone_mut() {{ ... }}`"),
                )
            };
            self.errors.push(SemaError::new(msg, span).with_fix(fix));
            return hir_error(span);
        }
        let (hir_method, ty) = if fallible {
            let alloc_err = Type::Enum(self.ensure_alloc_error_enum());
            (
                HirMethod::RefTryMakeMut,
                Type::Result {
                    ok: Box::new(inner_ty),
                    err: Box::new(alloc_err),
                },
            )
        } else {
            (HirMethod::RefMakeMut, inner_ty)
        };
        HirExpr {
            kind: HirExprKind::MethodCall {
                receiver: Box::new(hir_recv),
                method: hir_method,
                args: hir_args,
            },
            ty,
            span,
        }
    }

    fn ref_inner_method_owner(
        &self,
        inner_ty: &Type,
        method: &Ident,
    ) -> Option<(TypeOwner, String, Type)> {
        let (owner, name, deref_ty) = match inner_ty.peel_alias() {
            Type::Struct(sid) => (
                TypeOwner::Struct(*sid),
                self.struct_names[sid.0].clone(),
                Type::Struct(*sid),
            ),
            Type::Enum(eid) => (
                TypeOwner::Enum(*eid),
                self.enum_names[eid.0].clone(),
                Type::Enum(*eid),
            ),
            Type::Distinct(did) => (
                TypeOwner::Distinct(*did),
                self.distinct_names[did.0].clone(),
                Type::Distinct(*did),
            ),
            _ => return None,
        };
        if self.method_map.contains_key(&(owner, method.name.clone())) {
            Some((owner, name, deref_ty))
        } else {
            None
        }
    }

    pub(super) fn check_weak_method_call(
        &mut self,
        hir_recv: HirExpr,
        inner_ty: Type,
        method: &Ident,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        match method.name.as_str() {
            "upgrade" => {
                let hir_args = self.check_call_args("upgrade", &[], args, span, ctx);
                HirExpr {
                    kind: HirExprKind::MethodCall {
                        receiver: Box::new(hir_recv),
                        method: HirMethod::WeakUpgrade,
                        args: hir_args,
                    },
                    ty: Type::Option(Box::new(Type::Ref(Box::new(inner_ty)))),
                    span,
                }
            }
            "clone" => {
                let hir_args = self.check_call_args("clone", &[], args, span, ctx);
                HirExpr {
                    kind: HirExprKind::MethodCall {
                        receiver: Box::new(hir_recv),
                        method: HirMethod::WeakClone,
                        args: hir_args,
                    },
                    ty: Type::Weak(Box::new(inner_ty)),
                    span,
                }
            }
            _ => {
                self.mark_call_args_used(args, ctx);
                self.report_missing_method(&hir_recv, hir_recv.span, method, args);
                hir_error(span)
            }
        }
    }

    pub(super) fn check_atomic_method_call(
        &mut self,
        hir_recv: HirExpr,
        inner_ty: Type,
        method: &Ident,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        match method.name.as_str() {
            "load" => {
                let hir_args = self.check_call_args("load", &[], args, span, ctx);
                HirExpr {
                    kind: HirExprKind::MethodCall {
                        receiver: Box::new(hir_recv),
                        method: HirMethod::AtomicLoad,
                        args: hir_args,
                    },
                    ty: inner_ty,
                    span,
                }
            }
            "store" => {
                let params = [ParamSig {
                    mutable: false,
                    mode: ParamMode::Read,
                    name: "value".to_string(),
                    ty: inner_ty,
                    rule: None,
                    elem_rule: None,
                    span: method.span,
                    name_span: method.span,
                }];
                let hir_args = self.check_call_args("store", &params, args, span, ctx);
                HirExpr {
                    kind: HirExprKind::MethodCall {
                        receiver: Box::new(hir_recv),
                        method: HirMethod::AtomicStore,
                        args: hir_args,
                    },
                    ty: Type::Void,
                    span,
                }
            }
            "add" => {
                if inner_ty.as_int().is_none() {
                    let name = self.type_name(&inner_ty);
                    self.errors.push(
                        SemaError::new(
                            format!("`Atomic[{name}].add` only works on integer atomics"),
                            method.span,
                        )
                        .with_fix("use `.store(...)` on `Atomic[bool]`"),
                    );
                    return hir_error(span);
                }
                let params = [ParamSig {
                    mutable: false,
                    mode: ParamMode::Read,
                    name: "delta".to_string(),
                    ty: inner_ty.clone(),
                    rule: None,
                    elem_rule: None,
                    span: method.span,
                    name_span: method.span,
                }];
                let hir_args = self.check_call_args("add", &params, args, span, ctx);
                HirExpr {
                    kind: HirExprKind::MethodCall {
                        receiver: Box::new(hir_recv),
                        method: HirMethod::AtomicAdd,
                        args: hir_args,
                    },
                    ty: inner_ty,
                    span,
                }
            }
            "compare_exchange" => {
                let params = ["current", "new"].map(|name| ParamSig {
                    mutable: false,
                    mode: ParamMode::Read,
                    name: name.to_string(),
                    ty: inner_ty.clone(),
                    rule: None,
                    elem_rule: None,
                    span: method.span,
                    name_span: method.span,
                });
                let hir_args = self.check_call_args("compare_exchange", &params, args, span, ctx);
                HirExpr {
                    kind: HirExprKind::MethodCall {
                        receiver: Box::new(hir_recv),
                        method: HirMethod::AtomicCompareExchange,
                        args: hir_args,
                    },
                    ty: Type::Bool,
                    span,
                }
            }
            _ => {
                self.mark_call_args_used(args, ctx);
                self.report_missing_method(&hir_recv, hir_recv.span, method, args);
                hir_error(span)
            }
        }
    }

    pub(super) fn check_lock_method_call(
        &mut self,
        hir_recv: HirExpr,
        inner_ty: Type,
        method: &Ident,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        match method.name.as_str() {
            "get" => {
                let hir_args = self.check_call_args("get", &[], args, span, ctx);
                if !is_copy_type(
                    &inner_ty,
                    &self.struct_defs,
                    &self.enum_defs,
                    &self.distinct_defs,
                ) {
                    let name = self.type_name(&inner_ty);
                    self.errors.push(
                        SemaError::new(
                            format!("cannot copy `{name}` out of `Lock` with `.get()`"),
                            method.span,
                        )
                        .with_fix("use `.replace(...)` for non-copy values"),
                    );
                    return hir_error(span);
                }
                HirExpr {
                    kind: HirExprKind::MethodCall {
                        receiver: Box::new(hir_recv),
                        method: HirMethod::LockGet,
                        args: hir_args,
                    },
                    ty: inner_ty,
                    span,
                }
            }
            "set" => {
                let params = [ParamSig {
                    mutable: false,
                    mode: ParamMode::Own,
                    name: "value".to_string(),
                    ty: inner_ty,
                    rule: None,
                    elem_rule: None,
                    span: method.span,
                    name_span: method.span,
                }];
                let hir_args = self.check_call_args("set", &params, args, span, ctx);
                HirExpr {
                    kind: HirExprKind::MethodCall {
                        receiver: Box::new(hir_recv),
                        method: HirMethod::LockSet,
                        args: hir_args,
                    },
                    ty: Type::Void,
                    span,
                }
            }
            "replace" => {
                let params = [ParamSig {
                    mutable: false,
                    mode: ParamMode::Own,
                    name: "value".to_string(),
                    ty: inner_ty.clone(),
                    rule: None,
                    elem_rule: None,
                    span: method.span,
                    name_span: method.span,
                }];
                let hir_args = self.check_call_args("replace", &params, args, span, ctx);
                HirExpr {
                    kind: HirExprKind::MethodCall {
                        receiver: Box::new(hir_recv),
                        method: HirMethod::LockReplace,
                        args: hir_args,
                    },
                    ty: inner_ty,
                    span,
                }
            }
            _ => {
                self.mark_call_args_used(args, ctx);
                self.report_missing_method(&hir_recv, hir_recv.span, method, args);
                hir_error(span)
            }
        }
    }
    pub(super) fn check_take_method(
        &mut self,
        hir_recv: HirExpr,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let hir_args = self.check_call_args("take", &[], args, span, ctx);
        if let Err(err) = self.check_place_mutability(&hir_recv, ctx) {
            self.errors.push(*err);
        }
        self.mark_capture_mutated(&hir_recv, ctx);
        let ty = hir_recv.ty.clone();
        HirExpr {
            kind: HirExprKind::MethodCall {
                receiver: Box::new(hir_recv),
                method: HirMethod::Take,
                args: hir_args,
            },
            ty,
            span,
        }
    }

    pub(super) fn check_mem_replace_call(
        &mut self,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if args.len() != 2 {
            self.mark_call_args_used(args, ctx);
            self.errors.push(
                SemaError::new(
                    format!("`mem.replace` takes 2 arguments, but got {}", args.len()),
                    span,
                )
                .with_fix("write `mem.replace(mut place, value)`"),
            );
            return hir_error(span);
        }
        if args[0].mode != ParamMode::Mut {
            self.errors.push(
                SemaError::new(
                    "first argument of `mem.replace` must be marked `mut`",
                    args[0].span,
                )
                .with_safe_fix(
                    Span::new(args[0].span.start, args[0].span.start),
                    "mut ",
                    "added `mut` to `mem.replace` place",
                ),
            );
        }
        let hir_place = self.check_expr(&args[0].value, None, ctx);
        if hir_place.ty.is_error() {
            self.mark_call_args_used(&args[1..], ctx);
            return hir_error(span);
        }
        if let Err(err) = self.check_place_mutability(&hir_place, ctx) {
            self.errors.push(*err);
        }
        self.mark_capture_mutated(&hir_place, ctx);
        let place_ty = hir_place.ty.clone();
        if crate::hir::is_view_type(
            &place_ty,
            &self.struct_defs,
            &self.enum_defs,
            &self.distinct_defs,
        ) {
            let ty_name = self.type_name(&place_ty);
            self.mark_call_args_used(&args[1..], ctx);
            self.errors.push(
                SemaError::new(
                    format!("`mem.replace` cannot take view type `{ty_name}`"),
                    args[0].span,
                )
                .with_fix("assign the view directly instead"),
            );
            return hir_error(span);
        }
        let val_param = ParamSig::plain(ParamMode::Own, "value", place_ty.clone(), span);
        let hir_args = self.check_call_args("mem.replace", &[val_param], &args[1..2], span, ctx);
        HirExpr {
            kind: HirExprKind::MethodCall {
                receiver: Box::new(hir_place),
                method: HirMethod::MemReplace,
                args: hir_args,
            },
            ty: place_ty,
            span,
        }
    }
    pub(super) fn report_sort_search_method_rewrite(
        &mut self,
        hir_recv: &HirExpr,
        method: &Ident,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        self.mark_call_args_used(args, ctx);
        let name = method.name.as_str();
        let recv_src = self.slice(hir_recv.span).trim();
        let (is_mut, expected_arity) = match name {
            "sort" | "try_sort" | "sort_unstable" | "sort_in_place" => (true, 0usize),
            "binary_search" | "lower_bound" => (false, 1usize),
            _ => (true, 1usize),
        };
        // The function written instead, by the name it has now.
        let new_name = current_sort_name(name);
        let recv_arg = if is_mut {
            format!("mut {recv_src}")
        } else {
            recv_src.to_string()
        };
        let mut err = SemaError::new(format!("`{name}` is a function, not a method"), method.span);
        if args.len() == expected_arity {
            let (fix_span, replacement) = if name == "sort" {
                (span, plain_sort_call(&recv_arg, ctx))
            } else if expected_arity == 0 {
                (span, format!("{new_name}({recv_arg})"))
            } else {
                let prefix_span = Span::new(hir_recv.span.start, args[0].span.start);
                (prefix_span, format!("{new_name}({recv_arg}, "))
            };
            err = err.with_safe_fix(
                fix_span,
                replacement,
                format!("rewrote `.{name}(...)` to `{new_name}(...)`"),
            );
        } else if expected_arity == 0 {
            err = err.with_fix(format!("call `{new_name}({recv_arg})`"));
        } else {
            err = err.with_fix(format!("call `{new_name}({recv_arg}, ...)`"));
        }
        self.errors.push(err);
        hir_error(span)
    }
}

/// A sorting or searching function of `std.core`, under the name it has or had: written as a
/// method it is rewritten into the call.
pub(super) fn is_sort_or_search_name(name: &str) -> bool {
    matches!(
        name,
        "sort"
            | "try_sort"
            | "sort_by"
            | "try_sort_by"
            | "sort_unstable"
            | "sort_unstable_by"
            | "sort_in_place"
            | "sort_in_place_by"
            | "sort_stable_alloc_by"
            | "try_sort_stable_alloc_by"
            | "binary_search"
            | "lower_bound"
    )
}

/// `swap(mut self, i: int, j: int)` on a list or a mutable view.
fn list_swap_signature(span: Span) -> (HirMethod, Vec<ParamSig>, Type) {
    let int_ty = Type::Int(IntKind::Int);
    (
        HirMethod::ListSwap,
        vec![
            ParamSig::plain(ParamMode::Read, "i", int_ty.clone(), span),
            ParamSig::plain(ParamMode::Read, "j", int_ty, span),
        ],
        Type::Void,
    )
}
