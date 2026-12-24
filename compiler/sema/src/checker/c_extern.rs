//! C functions declared by `extern fn` in facts files, and the rules for the C integer
//! types whose size differs between targets (spec/c-interop.md).

use std::collections::HashSet;

use denim_syntax::Span;
use denim_syntax::ast::{BinaryOp, CExtern, FnDecl, Ident, UnaryOp};

use crate::diagnostic::SemaError;
use crate::hir::{
    HirBlock, HirCCall, HirExpr, HirExprKind, HirExtern, HirFn, HirForKind, HirStmt, HirStmtKind,
};
use crate::hir_walk::{HirNode, walk_block_nodes};
use crate::types::{FnId, Type};

use super::Checker;

/// The capabilities a `caps [..]` line may name.
const C_CAPS: [&str; 5] = ["fs", "net", "proc", "vars", "random"];

impl<'a> Checker<'a> {
    /// The C function behind an `extern fn`: a signature and nothing to check inside.
    pub(super) fn check_c_function(&mut self, fid: FnId, decl: &FnDecl) -> HirFn {
        let sig = self.fn_sigs[fid.0].clone();
        let mut hir_params = Vec::with_capacity(sig.params.len());
        let mut locals = super::context::FnContext::new(None, None, sig.return_type.clone());
        for (p, ast) in sig.params.iter().zip(&decl.params) {
            if !is_c_param_type(&p.ty) {
                self.report_not_a_c_type(&p.ty, ast.ty.span);
            }
            let local_id = locals.declare_with_mode(
                p.name.clone(),
                p.mutable,
                p.mode,
                p.ty.clone(),
                p.span,
                super::context::LocalOrigin::Param,
            );
            hir_params.push(crate::hir::HirParam {
                local_id,
                mutable: p.mutable,
                mode: p.mode,
                name: p.name.clone(),
                ty: p.ty.clone(),
                rule: None,
                elem_rule: None,
                enters_type_param: false,
                span: p.span,
            });
        }
        if sig.return_type != Type::Void
            && !is_c_param_type(&sig.return_type)
            && let Some(ty) = &decl.return_type
        {
            self.report_not_a_c_type(&sig.return_type, ty.span);
        }
        if let Some(CExtern::Function { c_name, caps }) = decl.c_extern.as_deref() {
            let caps = caps.as_ref().map(|list| self.check_c_caps(list));
            let pkg = match self.std_c_lib_of_active_file() {
                Some(lib) => lib.name.to_string(),
                None => sig.pkg.clone().unwrap_or_default(),
            };
            let shown = self.shown_pkg(&pkg).to_string();
            self.c_externs.push(HirExtern {
                fn_id: fid,
                pkg,
                shown,
                c_name: c_name.clone(),
                caps,
                span: decl.span,
            });
        }
        HirFn {
            id: fid,
            vis: sig.vis,
            pkg: sig.pkg,
            owner: None,
            name: sig.name,
            is_unsafe: true,
            type_params: Vec::new(),
            is_generic_template: false,
            c_name: None,
            instantiated_from: None,
            receiver: None,
            params: hir_params,
            return_type: sig.return_type,
            return_rule: None,
            top_stmt_count: 0,
            has_loop: false,
            locals: locals.locals,
            body: HirBlock {
                stmts: Vec::new(),
                span: decl.span,
            },
            int_width: self.active_int_width,
            span: decl.span,
        }
    }

    /// std's facts files follow its `.den` files, in the order of `StdPkg::c_libs`.
    fn std_c_lib_of_active_file(&self) -> Option<&'static crate::std_lib::StdCLib> {
        let idx = self.active_file_idx.checked_sub(self.std_den_files)?;
        self.checking_std_pkg?.c_libs().nth(idx)
    }

    fn shown_pkg<'p>(&'p self, pkg: &'p str) -> &'p str {
        self.shown_pkgs.get(pkg).map_or(pkg, String::as_str)
    }

    fn check_c_caps(&mut self, list: &[Ident]) -> Vec<String> {
        let mut caps = Vec::new();
        for cap in list {
            if C_CAPS.contains(&cap.name.as_str()) {
                caps.push(cap.name.clone());
                continue;
            }
            let message = if cap.name == "user" {
                "the `user` capability is not built yet".to_string()
            } else {
                format!("unknown capability `{}`", cap.name)
            };
            self.errors.push(
                SemaError::new(message, cap.span)
                    .with_fix("use `fs`, `net`, `proc`, `vars` or `random`"),
            );
        }
        caps.sort();
        caps.dedup();
        caps
    }

    fn report_not_a_c_type(&mut self, ty: &Type, span: Span) {
        if ty.is_error() {
            return;
        }
        let found = self.type_name(ty);
        let fix = if *ty == Type::Int(crate::types::IntKind::Int) {
            "write the C type: `c_int`, `c_long`, `c_size`, or a fixed size such as `i64`"
        } else {
            "use an integer, float, `bool`, `RawPtr[T]`, `RawMutPtr[T]` or `Option` of a pointer"
        };
        self.errors.push(
            SemaError::new(format!("`{found}` cannot be passed to or from C"), span).with_fix(fix),
        );
    }

    /// Calls to `unsafe fn`s need `unsafe`; a C function says so in its own words.
    pub(super) fn require_unsafe_call(
        &mut self,
        fid: FnId,
        span: Span,
        ctx: &super::context::FnContext,
    ) {
        let sig = &self.fn_sigs[fid.0];
        let desc = if self.c_wrappers.contains(&fid) {
            let pkg = self.shown_pkg(sig.pkg.as_deref().unwrap_or_default());
            format!("calling the C function `{pkg}.{}`", sig.name)
        } else {
            format!("calling `unsafe fn {}`", sig.name)
        };
        self.require_unsafe(&desc, span, ctx);
    }

    /// The C integer types of differing size only carry values: arithmetic would have to
    /// trap at a different width on each target, so it is done in a Denim type.
    pub(super) fn check_c_type_uses(&mut self, functions: &[HirFn]) {
        let mut bad: Vec<(Span, Type, &'static str)> = Vec::new();
        for f in functions {
            if f.instantiated_from.is_some() {
                continue;
            }
            walk_block_nodes(&f.body, &mut |node| match node {
                HirNode::Stmt(stmt) => self.c_type_use_in_stmt(stmt, &mut bad),
                HirNode::Expr(expr) => self.c_type_use_in_expr(expr, &mut bad),
            });
        }
        for (span, ty, what) in bad {
            let name = self.type_name(&ty);
            self.errors.push(
                SemaError::new(format!("{what} is not allowed on `{name}`"), span)
                    .with_fix("convert it first, for example with `int(x)` or `u64(x)`"),
            );
        }
    }

    fn is_sized_c_type(&self, ty: &Type) -> bool {
        self.underlying_int_kind(ty).is_some_and(|k| k.is_c_type())
    }

    fn c_type_use_in_stmt(&self, stmt: &HirStmt, bad: &mut Vec<(Span, Type, &'static str)>) {
        match &stmt.kind {
            HirStmtKind::Assign { target, op, .. }
                if *op != denim_syntax::ast::AssignOp::Assign
                    && self.is_sized_c_type(&target.ty) =>
            {
                bad.push((stmt.span, target.ty.clone(), "arithmetic"));
            }
            HirStmtKind::For {
                kind: HirForKind::ForRange { start, .. },
                ..
            } if self.is_sized_c_type(&start.ty) => {
                bad.push((start.span, start.ty.clone(), "a range loop"));
            }
            HirStmtKind::Switch(sw) if self.is_sized_c_type(&sw.scrutinee.ty) => {
                bad.push((sw.scrutinee.span, sw.scrutinee.ty.clone(), "`switch`"));
            }
            _ => {}
        }
    }

    fn c_type_use_in_expr(&self, expr: &HirExpr, bad: &mut Vec<(Span, Type, &'static str)>) {
        match &expr.kind {
            HirExprKind::Binary { op, lhs, .. }
                if is_arithmetic(*op) && self.is_sized_c_type(&lhs.ty) =>
            {
                bad.push((expr.span, lhs.ty.clone(), "arithmetic"));
            }
            HirExprKind::Unary {
                op: UnaryOp::Neg | UnaryOp::BitNot,
                expr: inner,
            } if self.is_sized_c_type(&inner.ty) => {
                bad.push((expr.span, inner.ty.clone(), "arithmetic"));
            }
            HirExprKind::Switch(sw) if self.is_sized_c_type(&sw.scrutinee.ty) => {
                bad.push((sw.scrutinee.span, sw.scrutinee.ty.clone(), "`switch`"));
            }
            _ => {}
        }
    }

    /// Every call of a C function written in the program, for `denim report`.
    pub(super) fn collect_c_calls(&self, functions: &[HirFn]) -> Vec<HirCCall> {
        let mut calls = Vec::new();
        let wrappers: &HashSet<FnId> = &self.c_wrappers;
        for f in functions {
            // std's own calls into C are not the program's.
            let is_std = f.pkg.as_deref().is_some_and(|p| p.starts_with("std_"));
            if is_std || f.instantiated_from.is_some() || wrappers.contains(&f.id) {
                continue;
            }
            walk_block_nodes(&f.body, &mut |node| {
                if let HirNode::Expr(e) = node
                    && let HirExprKind::Call { callee, .. } = &e.kind
                    && wrappers.contains(callee)
                {
                    let sig = &self.fn_sigs[callee.0];
                    let pkg = self.shown_pkg(sig.pkg.as_deref().unwrap_or_default());
                    calls.push(HirCCall {
                        name: format!("{pkg}.{}", sig.name),
                        span: e.span,
                    });
                }
            });
        }
        calls.sort_by_key(|c| c.span.start);
        calls
    }
}

fn is_arithmetic(op: BinaryOp) -> bool {
    !matches!(
        op,
        BinaryOp::Eq
            | BinaryOp::NotEq
            | BinaryOp::Lt
            | BinaryOp::LtEq
            | BinaryOp::Gt
            | BinaryOp::GtEq
            | BinaryOp::And
            | BinaryOp::Or
    )
}

/// What may be a parameter or the result of a C function.
fn is_c_param_type(ty: &Type) -> bool {
    match ty.peel_alias() {
        Type::Int(k) => *k != crate::types::IntKind::Int && !k.is_wrapping(),
        Type::Float(_) | Type::Bool => true,
        Type::RawPtr(inner) | Type::RawMutPtr(inner) => is_c_pointee(inner),
        Type::Option(inner) => {
            matches!(inner.peel_alias(), Type::RawPtr(_) | Type::RawMutPtr(_))
                && is_c_param_type(inner)
        }
        _ => false,
    }
}

fn is_c_pointee(ty: &Type) -> bool {
    matches!(ty.peel_alias(), Type::Void) || is_c_param_type(ty)
}
