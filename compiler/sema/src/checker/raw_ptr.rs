//! Type checking for `unsafe` blocks/functions, raw pointers (`RawPtr[T]` / `RawMutPtr[T]`),
//! `size_of[T]()` / `align_of[T]()`, and raw pointer methods.

use denim_syntax::Span;
use denim_syntax::ast::{
    BinaryOp, Block, CallArg, Expr, ExprKind, GenericCallExpr, Ident, Item, ParamMode, StmtKind,
    TypeExpr,
};

use crate::diagnostic::SemaError;
use crate::hir::{HirBlock, HirExpr, HirExprKind, HirStmt, HirStmtKind, is_copy_type};
use crate::types::{IntKind, Type};

use super::Checker;
use super::calls::is_named_place_for_own;
use super::context::FnContext;
use super::control_flow::block_always_returns;
use super::expr::hir_error;

/// The built-in a name stands for, including C's spellings `sizeof` and `alignof`.
pub(super) fn layout_builtin_name(name: &str) -> Option<&'static str> {
    match name {
        "size_of" | "sizeof" => Some("size_of"),
        "align_of" | "alignof" => Some("align_of"),
        _ => None,
    }
}

impl<'a> Checker<'a> {
    pub(super) fn require_unsafe(&mut self, op_desc: &str, span: Span, ctx: &FnContext) -> bool {
        if ctx.in_unsafe {
            return true;
        }
        self.errors.push(
            SemaError::new(
                format!("{op_desc} requires an `unsafe` block or `unsafe fn`"),
                span,
            )
            .with_fix("wrap this operation in `unsafe { ... }`"),
        );
        false
    }

    pub(super) fn check_unsafe_block_expr(
        &mut self,
        block: &Block,
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let prev_unsafe = ctx.in_unsafe;
        ctx.in_unsafe = true;
        ctx.push_scope();

        let mut stmts = Vec::with_capacity(block.stmts.len());
        let mut value = None;
        let mut result_ty = Type::Void;

        if let Some((last, prefix)) = block.stmts.split_last()
            && let StmtKind::Expr(tail_expr) = &last.kind
        {
            for s in prefix {
                stmts.push(self.check_stmt(s, ctx, false));
            }
            let tail = self.check_expr(tail_expr, expected, ctx);
            if tail.ty == Type::Void || tail.ty.is_never() {
                result_ty = tail.ty.clone();
                stmts.push(HirStmt {
                    kind: HirStmtKind::Expr(tail),
                    span: last.span,
                });
            } else {
                result_ty = tail.ty.clone();
                value = Some(Box::new(tail));
            }
        } else {
            for s in &block.stmts {
                stmts.push(self.check_stmt(s, ctx, false));
            }
        }

        ctx.pop_scope();
        ctx.in_unsafe = prev_unsafe;

        let hir_block = HirBlock {
            stmts,
            span: block.span,
        };
        if value.is_none() && !result_ty.is_error() && block_always_returns(&hir_block) {
            result_ty = Type::Never;
        }
        HirExpr {
            kind: HirExprKind::Unsafe {
                body: hir_block,
                value,
            },
            ty: result_ty,
            span,
        }
    }

    pub(super) fn check_size_or_align_of(
        &mut self,
        is_size: bool,
        gc: &GenericCallExpr,
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let name = if is_size { "size_of" } else { "align_of" };
        if gc.type_args.len() != 1 {
            self.mark_call_args_used(&gc.args, ctx);
            self.errors.push(
                SemaError::new(
                    format!("`{name}` takes 1 type argument, got {}", gc.type_args.len()),
                    span,
                )
                .with_fix(format!("write `{name}[T]()`")),
            );
            return hir_error(span);
        }
        if !gc.args.is_empty() {
            self.mark_call_args_used(&gc.args, ctx);
            self.errors.push(
                SemaError::new(
                    format!("`{name}` takes 0 arguments, got {}", gc.args.len()),
                    span,
                )
                .with_fix(format!("write `{name}[T]()`")),
            );
            return hir_error(span);
        }
        let ty = self.resolve_type(&gc.type_args[0]);
        if ty.is_error() {
            return hir_error(span);
        }
        HirExpr {
            kind: if is_size {
                HirExprKind::SizeOf(ty)
            } else {
                HirExprKind::AlignOf(ty)
            },
            ty: Type::Int(IntKind::Int),
            span,
        }
    }

    /// Reports `size_of` or `align_of` written without `[T]()`, with the corrected call when the
    /// type can be told from what was written.
    pub(super) fn report_layout_builtin_misuse(
        &mut self,
        name: &str,
        span: Span,
        written: Option<&Expr>,
        ctx: &mut FnContext,
    ) {
        let ty = written.and_then(|expr| self.type_meant_by(expr, ctx));
        let mut err = SemaError::new(
            format!("`{name}` takes a type in square brackets, then `()`"),
            span,
        );
        if let Some(ty) = ty {
            let already_called = self.source[span.end..].starts_with('(');
            let call = if already_called { "" } else { "()" };
            err = err.with_code_fix(span, format!("{name}[{ty}]{call}"));
        } else {
            err = err.with_fix(format!("write `{name}[T]()` with the type to measure"));
        }
        self.errors.push(err);
        if let Some(expr) = written {
            crate::hir_walk::walk_ast_expr_idents(expr, &mut |ident, ident_span| {
                if let Some(local) = ctx.lookup(ident) {
                    ctx.mark_used(local);
                } else {
                    let _ = ctx.capture_outer(ident, ident_span);
                }
            });
        }
    }

    /// The type someone meant: the type of a local, `[16]int` for `16 * int`, or a type as written.
    fn type_meant_by(&mut self, expr: &Expr, ctx: &FnContext) -> Option<String> {
        if let ExprKind::Ident(ident) = &expr.kind
            && let Some(local) = ctx.lookup(&ident.name)
        {
            return self.type_name_in_scope(&ctx.locals[local.0].ty);
        }
        if let ExprKind::Binary {
            op: BinaryOp::Mul,
            lhs,
            rhs,
        } = &expr.kind
        {
            let (count, elem) = match (&lhs.kind, &rhs.kind) {
                (ExprKind::IntLit(n), _) => (n, rhs),
                (_, ExprKind::IntLit(n)) => (n, lhs),
                _ => return None,
            };
            let elem = self.type_as_written(elem.span)?;
            return Some(format!("[{count}]{elem}"));
        }
        self.type_as_written(expr.span)
    }

    /// The source at `span` when it names a type that exists here.
    fn type_as_written(&mut self, span: Span) -> Option<String> {
        const DECL: &str = "type T = ";
        let text = self.slice(span).to_string();
        // The offset puts the parsed type at its place in the user's file.
        let offset = span.start.checked_sub(DECL.len())?;
        let parsed = denim_syntax::parse_with_offset(&format!("{DECL}{text}\n"), offset);
        if !parsed.errors.is_empty() {
            return None;
        }
        let [Item::Type(decl)] = parsed.file.items.as_slice() else {
            return None;
        };
        let errors_before = self.errors.len();
        let ty = self.resolve_type(&decl.ty);
        let is_type = !ty.is_error() && self.errors.len() == errors_before;
        self.errors.truncate(errors_before);
        is_type.then_some(text)
    }

    /// Whether the user declared a local, constant or function called `name`.
    pub(super) fn is_user_value(&self, name: &str, ctx: &FnContext) -> bool {
        ctx.lookup(name).is_some()
            || ctx.outer_locals.contains_key(name)
            || self.const_map.contains_key(name)
            || self.global_map.contains_key(name)
            || self.fn_map.contains_key(name)
    }

    pub(super) fn check_raw_ptr_ctor_call(
        &mut self,
        mutable: bool,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let ctor_name = if mutable { "RawMutPtr" } else { "RawPtr" };
        self.require_unsafe(&format!("creating a `{ctor_name}`"), span, ctx);
        if args.len() != 1 {
            self.mark_call_args_used(args, ctx);
            self.errors.push(
                SemaError::new(
                    format!("`{ctor_name}` takes 1 argument, got {}", args.len()),
                    span,
                )
                .with_fix(format!("write `{ctor_name}(place)`")),
            );
            return hir_error(span);
        }
        let arg = &args[0];
        let hir_arg = self.check_expr(&arg.value, None, ctx);
        if hir_arg.ty.is_error() || hir_arg.ty.is_never() {
            return hir_error(span);
        }
        if let Some((_, is_mut)) = hir_arg.ty.raw_ptr_inner() {
            self.error_already_raw(mutable, is_mut, &arg.value, span);
            return hir_error(span);
        }
        if let Some((inner, _)) = hir_arg.ty.ptr_inner() {
            let inner = inner.clone();
            let to = if mutable {
                Type::RawMutPtr(Box::new(inner))
            } else {
                Type::RawPtr(Box::new(inner))
            };
            return HirExpr {
                kind: HirExprKind::PtrCast {
                    expr: Box::new(hir_arg),
                    to: to.clone(),
                },
                ty: to,
                span,
            };
        }
        if !self.check_borrowable_place(&hir_arg, mutable, arg.value.span, ctx) {
            return hir_error(span);
        }
        let inner = hir_arg.ty.clone();
        let ptr_ty = if mutable {
            Type::MutPtr(Box::new(inner.clone()))
        } else {
            Type::Ptr(Box::new(inner.clone()))
        };
        let raw_ty = if mutable {
            Type::RawMutPtr(Box::new(inner))
        } else {
            Type::RawPtr(Box::new(inner))
        };
        let addr_of = HirExpr {
            kind: HirExprKind::AddrOf {
                place: Box::new(hir_arg),
                mutable,
            },
            ty: ptr_ty,
            span,
        };
        HirExpr {
            kind: HirExprKind::PtrCast {
                expr: Box::new(addr_of),
                to: raw_ty.clone(),
            },
            ty: raw_ty,
            span,
        }
    }

    /// `RawPtr(p)` of a raw pointer `p` could mean `p` or the address of the variable `p`.
    fn error_already_raw(&mut self, mutable: bool, is_mut: bool, value: &Expr, span: Span) {
        let ctor_name = if mutable { "RawMutPtr" } else { "RawPtr" };
        let cast = match (is_mut, mutable) {
            (false, true) => ".as_mut()",
            (true, false) => ".as_const()",
            _ => "",
        };
        let mut err = SemaError::new(
            format!("`{ctor_name}` takes a place, and this is already a raw pointer"),
            span,
        );
        err = match &value.kind {
            ExprKind::Ident(name) => err.with_safe_fix(
                span,
                format!("{}{cast}", name.name),
                "use the raw pointer itself",
            ),
            _ if cast.is_empty() => err.with_fix(format!("remove `{ctor_name}(...)`")),
            _ => err.with_fix(format!("write `{cast}` after the pointer instead")),
        };
        self.errors.push(err);
    }

    pub(super) fn check_raw_ptr_generic_cast(
        &mut self,
        mutable: bool,
        gc: &GenericCallExpr,
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let ctor_name = if mutable { "RawMutPtr" } else { "RawPtr" };
        self.require_unsafe(&format!("casting to `{ctor_name}`"), span, ctx);
        if gc.type_args.len() != 1 {
            self.mark_call_args_used(&gc.args, ctx);
            self.errors.push(
                SemaError::new(
                    format!(
                        "`{ctor_name}` takes 1 type argument, got {}",
                        gc.type_args.len()
                    ),
                    span,
                )
                .with_fix(format!("write `{ctor_name}[T](value)`")),
            );
            return hir_error(span);
        }
        if gc.args.len() != 1 {
            self.mark_call_args_used(&gc.args, ctx);
            self.errors.push(
                SemaError::new(
                    format!("`{ctor_name}` takes 1 argument, got {}", gc.args.len()),
                    span,
                )
                .with_fix(format!("write `{ctor_name}[T](value)`")),
            );
            return hir_error(span);
        }
        let target_inner = self.resolve_type_inner(&gc.type_args[0], true);
        if target_inner.is_error() {
            self.mark_call_args_used(&gc.args, ctx);
            return hir_error(span);
        }
        let target_ty = if mutable {
            Type::RawMutPtr(Box::new(target_inner))
        } else {
            Type::RawPtr(Box::new(target_inner))
        };
        let hir_arg = self.check_expr(&gc.args[0].value, None, ctx);
        if hir_arg.ty.is_error() {
            return hir_error(span);
        }
        let valid_src = hir_arg.ty.is_raw_ptr()
            || hir_arg.ty.is_ptr()
            || self.underlying_int_kind(&hir_arg.ty).is_some();
        if !valid_src {
            let found = self.type_name(&hir_arg.ty);
            let target_name = self.type_name(&target_ty);
            self.errors.push(
                SemaError::new(
                    format!("cannot cast `{found}` to `{target_name}`"),
                    gc.args[0].span,
                )
                .with_fix("only pointers and integers can be cast to a raw pointer"),
            );
            return hir_error(span);
        }
        HirExpr {
            kind: HirExprKind::PtrCast {
                expr: Box::new(hir_arg),
                to: target_ty.clone(),
            },
            ty: target_ty,
            span,
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_raw_ptr_method_call(
        &mut self,
        hir_recv: HirExpr,
        inner_ty: Type,
        is_mut: bool,
        method: &Ident,
        type_args: &[TypeExpr],
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        self.require_unsafe(
            &format!("calling `.{}` on a raw pointer", method.name),
            span,
            ctx,
        );
        match method.name.as_str() {
            "read" => self.check_raw_ptr_read(hir_recv, inner_ty, type_args, args, span, ctx),
            "write" => {
                self.check_raw_ptr_write(hir_recv, inner_ty, is_mut, type_args, args, span, ctx)
            }
            "slice" => {
                self.check_raw_ptr_slice(hir_recv, inner_ty, is_mut, type_args, args, span, ctx)
            }
            "cast" => self.check_raw_ptr_cast(hir_recv, is_mut, type_args, args, span, ctx),
            "as_const" | "as_mut" | "addr" => self
                .check_raw_ptr_simple_cast(hir_recv, inner_ty, method, type_args, args, span, ctx),
            "add" | "sub" | "offset" => {
                self.check_raw_ptr_offset(hir_recv, inner_ty, method, type_args, args, span, ctx)
            }
            _ => {
                self.mark_call_args_used(args, ctx);
                let ty_name = self.type_name(&hir_recv.ty);
                self.errors.push(
                    SemaError::new(
                        format!("`{ty_name}` has no method `{}`", method.name),
                        method.span,
                    )
                    .with_fix(
                        "raw pointer methods are `read`, `write`, `slice`, `cast`, `as_const`, `as_mut`, `addr`, `add`, `sub`, `offset`",
                    ),
                );
                hir_error(span)
            }
        }
    }

    fn check_raw_ptr_read(
        &mut self,
        hir_recv: HirExpr,
        inner_ty: Type,
        type_args: &[TypeExpr],
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if !type_args.is_empty() || !args.is_empty() {
            self.mark_call_args_used(args, ctx);
            self.errors.push(
                SemaError::new("`read` takes no arguments", span).with_fix("write `p.read()`"),
            );
            return hir_error(span);
        }
        if *inner_ty.peel_alias() == Type::Void {
            self.errors.push(
                SemaError::new("cannot read through a `void` raw pointer", span)
                    .with_fix("cast to a typed pointer first with `.cast[T]()`"),
            );
            return hir_error(span);
        }
        HirExpr {
            kind: HirExprKind::RawRead(Box::new(hir_recv)),
            ty: inner_ty,
            span,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_raw_ptr_write(
        &mut self,
        hir_recv: HirExpr,
        inner_ty: Type,
        is_mut: bool,
        type_args: &[TypeExpr],
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if !is_mut {
            self.mark_call_args_used(args, ctx);
            self.errors.push(
                SemaError::new("cannot call `write` on read-only `RawPtr`", span)
                    .with_fix("use `RawMutPtr[T]` or convert with `.as_mut()`"),
            );
            return hir_error(span);
        }
        if !type_args.is_empty() || args.len() != 1 {
            self.mark_call_args_used(args, ctx);
            self.errors.push(
                SemaError::new(
                    format!("`write` takes 1 argument, got {}", args.len()),
                    span,
                )
                .with_fix("write `p.write(value)` or `p.write(own value)`"),
            );
            return hir_error(span);
        }
        if *inner_ty.peel_alias() == Type::Void {
            self.mark_call_args_used(args, ctx);
            self.errors.push(
                SemaError::new("cannot write through a `void` raw pointer", span)
                    .with_fix("cast to a typed pointer first with `.cast[T]()`"),
            );
            return hir_error(span);
        }
        let arg = &args[0];
        let arg_text = self.slice(arg.value.span).to_string();
        if arg.mutable {
            self.errors.push(
                SemaError::new("`write` takes ownership (`own`), not `mut`", arg.span)
                    .with_fix(format!("write `own {arg_text}`")),
            );
        }
        let prev_own = ctx.needs_own_on_unwrap;
        ctx.needs_own_on_unwrap = arg.mode != ParamMode::Own;
        let checked = self.check_expr(&arg.value, Some(&inner_ty), ctx);
        ctx.needs_own_on_unwrap = prev_own;
        if checked.ty.is_error() {
            return hir_error(span);
        }
        let val = self.coerce_or_error(checked, &inner_ty);
        if val.ty.is_error() {
            return hir_error(span);
        }
        if arg.mode == ParamMode::Own {
            self.maybe_hint_redundant_own(&val.ty, arg.value.span, arg.span);
        }
        let is_copy = is_copy_type(
            &val.ty,
            &self.struct_defs,
            &self.enum_defs,
            &self.distinct_defs,
        );
        let is_index = matches!(val.kind, HirExprKind::Index { .. });
        if !is_copy && arg.mode != ParamMode::Own && (is_named_place_for_own(&val) || is_index) {
            let borrowed = is_index || self.expr_is_borrowed_place(&val, ctx);
            let mut err = SemaError::new(
                if borrowed {
                    format!("`write` moves `{arg_text}`, which is borrowed")
                } else {
                    format!("`write` moves `{arg_text}`, so mark it `own` here")
                },
                arg.span,
            );
            let repl = if borrowed {
                format!("{arg_text}.clone()")
            } else {
                format!("own {arg_text}")
            };
            err = if arg_text.contains('\n') {
                err.with_hint(format!("write `{repl}`"))
            } else if !borrowed {
                err.with_safe_fix(arg.span, repl, "marked move `own`")
            } else {
                err.with_code_fix(arg.span, repl)
            };
            self.errors.push(err);
        }
        let val = if arg.mode == ParamMode::Own {
            let ty = val.ty.clone();
            HirExpr {
                kind: HirExprKind::Own(Box::new(val)),
                ty,
                span: arg.span,
            }
        } else {
            val
        };
        HirExpr {
            kind: HirExprKind::RawWrite {
                ptr: Box::new(hir_recv),
                value: Box::new(val),
            },
            ty: Type::Void,
            span,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_raw_ptr_slice(
        &mut self,
        hir_recv: HirExpr,
        inner_ty: Type,
        is_mut: bool,
        type_args: &[TypeExpr],
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if !type_args.is_empty() || args.len() != 1 {
            self.mark_call_args_used(args, ctx);
            self.errors.push(
                SemaError::new(
                    format!("`slice` takes 1 argument, got {}", args.len()),
                    span,
                )
                .with_fix("write `p.slice(len)`"),
            );
            return hir_error(span);
        }
        if *inner_ty.peel_alias() == Type::Void {
            self.mark_call_args_used(args, ctx);
            self.errors.push(
                SemaError::new("cannot create a slice from a `void` raw pointer", span)
                    .with_fix("cast to a typed pointer first with `.cast[T]()`"),
            );
            return hir_error(span);
        }
        let len_raw = self.check_expr(&args[0].value, Some(&Type::Int(IntKind::Int)), ctx);
        if len_raw.ty.is_error() {
            return hir_error(span);
        }
        let len = self.coerce_or_error(len_raw, &Type::Int(IntKind::Int));
        HirExpr {
            kind: HirExprKind::RawSlice {
                ptr: Box::new(hir_recv),
                len: Box::new(len),
                mutable: is_mut,
            },
            ty: Type::View(Box::new(inner_ty)),
            span,
        }
    }

    fn check_raw_ptr_cast(
        &mut self,
        hir_recv: HirExpr,
        is_mut: bool,
        type_args: &[TypeExpr],
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if type_args.len() != 1 || !args.is_empty() {
            self.mark_call_args_used(args, ctx);
            self.errors.push(
                SemaError::new("`cast` takes 1 type argument and no value arguments", span)
                    .with_fix("write `p.cast[U]()`"),
            );
            return hir_error(span);
        }
        let target_inner = self.resolve_type_inner(&type_args[0], true);
        if target_inner.is_error() {
            return hir_error(span);
        }
        let to = if is_mut {
            Type::RawMutPtr(Box::new(target_inner))
        } else {
            Type::RawPtr(Box::new(target_inner))
        };
        HirExpr {
            kind: HirExprKind::PtrCast {
                expr: Box::new(hir_recv),
                to: to.clone(),
            },
            ty: to,
            span,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_raw_ptr_simple_cast(
        &mut self,
        hir_recv: HirExpr,
        inner_ty: Type,
        method: &Ident,
        type_args: &[TypeExpr],
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if !type_args.is_empty() || !args.is_empty() {
            self.mark_call_args_used(args, ctx);
            self.errors.push(
                SemaError::new(format!("`{}` takes no arguments", method.name), span)
                    .with_fix(format!("write `p.{}()`", method.name)),
            );
            return hir_error(span);
        }
        let to = match method.name.as_str() {
            "as_const" => Type::RawPtr(Box::new(inner_ty)),
            "as_mut" => Type::RawMutPtr(Box::new(inner_ty)),
            "addr" => Type::Int(IntKind::U64),
            _ => unreachable!(),
        };
        HirExpr {
            kind: HirExprKind::PtrCast {
                expr: Box::new(hir_recv),
                to: to.clone(),
            },
            ty: to,
            span,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_raw_ptr_offset(
        &mut self,
        hir_recv: HirExpr,
        inner_ty: Type,
        method: &Ident,
        type_args: &[TypeExpr],
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if !type_args.is_empty() || args.len() != 1 {
            self.mark_call_args_used(args, ctx);
            self.errors.push(
                SemaError::new(
                    format!("`{}` takes 1 argument, got {}", method.name, args.len()),
                    span,
                )
                .with_fix(format!("write `p.{}(n)`", method.name)),
            );
            return hir_error(span);
        }
        if *inner_ty.peel_alias() == Type::Void {
            self.mark_call_args_used(args, ctx);
            self.errors.push(
                SemaError::new("cannot do pointer arithmetic on a `void` raw pointer", span)
                    .with_fix("cast to a typed pointer first with `.cast[T]()`"),
            );
            return hir_error(span);
        }
        let n_raw = self.check_expr(&args[0].value, Some(&Type::Int(IntKind::Int)), ctx);
        if n_raw.ty.is_error() {
            return hir_error(span);
        }
        let n = self.coerce_or_error(n_raw, &Type::Int(IntKind::Int));
        let op = if method.name == "sub" {
            BinaryOp::Sub
        } else {
            BinaryOp::Add
        };
        let ty = hir_recv.ty.clone();
        HirExpr {
            kind: HirExprKind::Binary {
                op,
                lhs: Box::new(hir_recv),
                rhs: Box::new(n),
            },
            ty,
            span,
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_as_ptr_method_call(
        &mut self,
        hir_recv: HirExpr,
        mutable: bool,
        method: &Ident,
        type_args: &[TypeExpr],
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        self.require_unsafe(&format!("calling `.{}`", method.name), span, ctx);
        if !type_args.is_empty() || !args.is_empty() {
            self.mark_call_args_used(args, ctx);
            self.errors.push(
                SemaError::new(format!("`{}` takes no arguments", method.name), span)
                    .with_fix(format!("write `x.{}()`", method.name)),
            );
            return hir_error(span);
        }
        let recv_ty = hir_recv.ty.peel_alias().clone();
        let (source_expr, elem_ty) = match recv_ty {
            Type::View(el) => {
                if mutable {
                    if let Err(err) = self.check_place_mutability(&hir_recv, ctx) {
                        self.errors.push(*err);
                    } else if !self.expr_is_writable_view_source(&hir_recv, ctx) {
                        self.errors.push(
                            SemaError::new("cannot call `as_mut_ptr` on a read-only view", span)
                                .with_fix("use `.as_ptr()` for a read-only raw pointer"),
                        );
                    }
                    self.mark_capture_mutated(&hir_recv, ctx);
                }
                (hir_recv, *el)
            }
            Type::List(el) => {
                if mutable {
                    if let Err(err) = self.check_place_mutability(&hir_recv, ctx) {
                        self.errors.push(*err);
                    }
                    self.mark_capture_mutated(&hir_recv, ctx);
                }
                (hir_recv, *el)
            }
            Type::Array { elem, .. } => {
                if mutable {
                    if let Err(err) = self.check_place_mutability(&hir_recv, ctx) {
                        self.errors.push(*err);
                    }
                    self.mark_capture_mutated(&hir_recv, ctx);
                }
                let arr_span = hir_recv.span;
                let view_ty = Type::View(elem.clone());
                let as_view = HirExpr {
                    kind: HirExprKind::ArrayToView(Box::new(hir_recv)),
                    ty: view_ty,
                    span: arr_span,
                };
                (as_view, *elem)
            }
            Type::String => {
                if mutable {
                    self.errors.push(
                        SemaError::new("cannot call `as_mut_ptr` on immutable `string`", span)
                            .with_fix("use `.as_ptr()` to get a `RawPtr[u8]`"),
                    );
                    return hir_error(span);
                }
                (hir_recv, Type::Int(IntKind::U8))
            }
            _ => unreachable!("check_as_ptr_method_call called on unsupported type"),
        };
        let to = if mutable {
            Type::RawMutPtr(Box::new(elem_ty))
        } else {
            Type::RawPtr(Box::new(elem_ty))
        };
        HirExpr {
            kind: HirExprKind::PtrCast {
                expr: Box::new(source_expr),
                to: to.clone(),
            },
            ty: to,
            span,
        }
    }
}
