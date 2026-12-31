//! Compile-time reachability check for branches on built-in `target.os`.
//!
//! Every branch is type-checked and proved for every target OS, and any branch
//! that can never be true for any OS is rejected as a compile error. A branch that only
//! systems missing from the package's `targets` reach is noted in `unlisted_code`: its
//! errors are dropped here, and lowering leaves it out.

use std::collections::HashMap;

use denim_syntax::Span;
use denim_syntax::ast::{BinaryOp, UnaryOp};

use crate::diagnostic::SemaError;
use crate::hir::{
    HirBlock, HirExpr, HirExprKind, HirFn, HirIfBranch, HirIfExpr, HirPattern, HirStmt,
    HirStmtKind, HirSwitch,
};
use crate::hir_walk::for_each_operand;
use crate::types::{EnumId, LocalId, StdIntrinsic};

use super::Checker;

const OS_WINDOWS: u8 = 1 << 0;
const OS_MACOS: u8 = 1 << 1;
const OS_LINUX: u8 = 1 << 2;
const OS_ALL: u8 = OS_WINDOWS | OS_MACOS | OS_LINUX;
const ALL_BITS: [u8; 3] = [OS_WINDOWS, OS_MACOS, OS_LINUX];

/// The systems a package's `targets` lists.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ListedOs {
    pub windows: bool,
    pub macos: bool,
    pub linux: bool,
}

impl ListedOs {
    pub const ALL: Self = Self {
        windows: true,
        macos: true,
        linux: true,
    };

    fn bits(self) -> u8 {
        (u8::from(self.windows) * OS_WINDOWS)
            | (u8::from(self.macos) * OS_MACOS)
            | (u8::from(self.linux) * OS_LINUX)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TriBool {
    True,
    False,
    Unknown,
}

impl TriBool {
    const fn not(self) -> Self {
        match self {
            Self::True => Self::False,
            Self::False => Self::True,
            Self::Unknown => Self::Unknown,
        }
    }

    const fn and(self, rhs: Self) -> Self {
        match (self, rhs) {
            (Self::False, _) | (_, Self::False) => Self::False,
            (Self::True, Self::True) => Self::True,
            _ => Self::Unknown,
        }
    }

    const fn or(self, rhs: Self) -> Self {
        match (self, rhs) {
            (Self::True, _) | (_, Self::True) => Self::True,
            (Self::False, Self::False) => Self::False,
            _ => Self::Unknown,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum OsExprVal {
    TargetOs,
    Const(u8),
}

#[derive(Default, Clone)]
struct LocalVals {
    /// The systems of the package whose function is being walked, one bit each.
    listed: u8,
    os_locals: HashMap<LocalId, OsExprVal>,
    bool_locals: HashMap<LocalId, [TriBool; 3]>,
}

impl<'a> Checker<'a> {
    pub(super) fn check_target_os_branches(&mut self, functions: &[HirFn]) {
        for f in functions {
            let listed = self.listed_os.get(&f.pkg).unwrap_or(&ListedOs::ALL);
            let mut locals = LocalVals {
                listed: listed.bits(),
                ..LocalVals::default()
            };
            let errors_before = self.errors.len();
            self.check_target_os_block(&f.body, OS_ALL, &mut locals);
            if f.is_generic_template {
                // Walked for what it leaves out; its instances report impossible branches.
                self.errors.truncate(errors_before);
            }
        }
        self.drop_unlisted_diagnostics();
    }

    /// Notes `span`, reached by the systems in `reached`, when the package lists none of them.
    fn note_unlisted(&mut self, span: Span, reached: u8, locals: &LocalVals) {
        if reached != 0 && reached & locals.listed == 0 {
            self.unlisted_code.insert(span);
        }
    }

    fn drop_unlisted_diagnostics(&mut self) {
        let unlisted = &self.unlisted_code;
        let listed = |span: Span| {
            !unlisted
                .iter()
                .any(|out| out.start <= span.start && span.end <= out.end)
        };
        self.errors.retain(|e| listed(e.span));
        self.hints.retain(|h| listed(h.span));
    }

    fn os_variant_bit(&self, enum_id: EnumId, variant_idx: usize) -> Option<u8> {
        let edef = self.enum_defs.get(enum_id.0)?;
        if edef.pkg.as_deref() != Some("std_os") || edef.name != "Kind" {
            return None;
        }
        let name = edef.variants.get(variant_idx)?.name.as_str();
        match name {
            "Windows" => Some(OS_WINDOWS),
            "MacOs" => Some(OS_MACOS),
            "Linux" => Some(OS_LINUX),
            _ => None,
        }
    }

    fn check_target_os_block(&mut self, block: &HirBlock, allowed: u8, locals: &mut LocalVals) {
        for stmt in &block.stmts {
            self.check_target_os_stmt(stmt, allowed, locals);
        }
    }

    fn check_target_os_stmt(&mut self, stmt: &HirStmt, allowed: u8, locals: &mut LocalVals) {
        match &stmt.kind {
            HirStmtKind::LocalDecl {
                local,
                mutable,
                value,
            } => {
                self.check_target_os_expr(value, allowed, locals);
                if !mutable {
                    if let Some(v) = self.eval_os_expr(value, locals) {
                        locals.os_locals.insert(*local, v);
                    } else if expr_mentions_target_os(value, locals) {
                        let vals = [
                            self.eval_bool_for_os(value, OS_WINDOWS, locals),
                            self.eval_bool_for_os(value, OS_MACOS, locals),
                            self.eval_bool_for_os(value, OS_LINUX, locals),
                        ];
                        locals.bool_locals.insert(*local, vals);
                    }
                }
            }
            HirStmtKind::Assign { target, value, .. } => {
                self.check_target_os_expr(target, allowed, locals);
                self.check_target_os_expr(value, allowed, locals);
            }
            HirStmtKind::If {
                branches,
                else_block,
            } => self.check_target_os_if_stmt(branches, else_block.as_ref(), allowed, locals),
            HirStmtKind::Switch(sw) => self.check_target_os_switch(sw, allowed, locals),
            HirStmtKind::For { kind, body } => {
                match kind {
                    crate::hir::HirForKind::While(e)
                    | crate::hir::HirForKind::ForOpt { expr: e, .. } => {
                        self.check_target_os_expr(e, allowed, locals);
                    }
                    crate::hir::HirForKind::ForRange { start, end, .. } => {
                        self.check_target_os_expr(start, allowed, locals);
                        self.check_target_os_expr(end, allowed, locals);
                    }
                    crate::hir::HirForKind::ForEach { iter, .. }
                    | crate::hir::HirForKind::ForCursor { iter, .. } => {
                        self.check_target_os_expr(iter, allowed, locals);
                    }
                    crate::hir::HirForKind::Infinite => {}
                }
                let mut inner = locals.clone();
                self.check_target_os_block(body, allowed, &mut inner);
            }
            HirStmtKind::Defer(b) => {
                let mut inner = locals.clone();
                self.check_target_os_block(b, allowed, &mut inner);
            }
            HirStmtKind::With { value, body, .. }
            | HirStmtKind::WithContext { value, body, .. } => {
                self.check_target_os_expr(value, allowed, locals);
                let mut inner = locals.clone();
                self.check_target_os_block(body, allowed, &mut inner);
            }
            HirStmtKind::Assert { cond, .. } => self.check_target_os_expr(cond, allowed, locals),
            HirStmtKind::Return(Some(e)) | HirStmtKind::Expr(e) => {
                self.check_target_os_expr(e, allowed, locals);
            }
            HirStmtKind::Return(None)
            | HirStmtKind::DeclareLater { .. }
            | HirStmtKind::Break
            | HirStmtKind::Continue => {}
        }
    }

    fn check_target_os_if_stmt(
        &mut self,
        branches: &[HirIfBranch],
        else_block: Option<&HirBlock>,
        allowed: u8,
        locals: &LocalVals,
    ) {
        let mut remaining = allowed;
        let mut chain_used_target = false;
        for br in branches {
            self.check_target_os_expr(&br.cond, remaining, locals);
            let uses_target = br.binding.is_none() && expr_mentions_target_os(&br.cond, locals);
            let (true_set, false_set) = if br.binding.is_none() {
                self.split_cond_os(&br.cond, remaining, locals)
            } else {
                (remaining, remaining)
            };
            if uses_target {
                chain_used_target = true;
                if remaining != 0 && true_set == 0 {
                    self.report_impossible_target_branch(br.cond.span);
                }
            }
            let mut inner = locals.clone();
            self.note_unlisted(br.body.span, true_set, locals);
            self.check_target_os_block(&br.body, true_set, &mut inner);
            remaining = false_set;
        }
        if let Some(eb) = else_block {
            if chain_used_target && allowed != 0 && remaining == 0 {
                self.report_impossible_target_branch(eb.span);
            }
            let mut inner = locals.clone();
            self.note_unlisted(eb.span, remaining, locals);
            self.check_target_os_block(eb, remaining, &mut inner);
        }
    }

    fn check_target_os_if_expr(&mut self, if_expr: &HirIfExpr, allowed: u8, locals: &LocalVals) {
        let mut remaining = allowed;
        let mut chain_used_target = false;
        for br in &if_expr.branches {
            self.check_target_os_expr(&br.cond, remaining, locals);
            let uses_target = br.binding.is_none() && expr_mentions_target_os(&br.cond, locals);
            let (true_set, false_set) = if br.binding.is_none() {
                self.split_cond_os(&br.cond, remaining, locals)
            } else {
                (remaining, remaining)
            };
            if uses_target {
                chain_used_target = true;
                if remaining != 0 && true_set == 0 {
                    self.report_impossible_target_branch(br.cond.span);
                }
            }
            self.note_unlisted(br.value.span, true_set, locals);
            self.check_target_os_expr(&br.value, true_set, locals);
            remaining = false_set;
        }
        if chain_used_target && allowed != 0 && remaining == 0 {
            self.report_impossible_target_branch(if_expr.else_expr.span);
        }
        self.note_unlisted(if_expr.else_expr.span, remaining, locals);
        self.check_target_os_expr(&if_expr.else_expr, remaining, locals);
    }

    fn check_target_os_switch(&mut self, sw: &HirSwitch, allowed: u8, locals: &LocalVals) {
        self.check_target_os_expr(&sw.scrutinee, allowed, locals);
        let scrut_os = self.eval_os_expr(&sw.scrutinee, locals);
        let mut remaining = match scrut_os {
            Some(OsExprVal::TargetOs) => allowed,
            Some(OsExprVal::Const(bit)) => allowed & bit,
            None => {
                for case in &sw.cases {
                    let mut inner = locals.clone();
                    self.check_target_os_block(&case.body, allowed, &mut inner);
                    if let Some(val) = &case.value {
                        self.check_target_os_expr(val, allowed, &inner);
                    }
                }
                return;
            }
        };
        for case in &sw.cases {
            let mut matched = 0u8;
            for pat in &case.patterns {
                matched |= self.pattern_os_bits(pat);
            }
            let branch_os = remaining & matched;
            if allowed != 0 && branch_os == 0 {
                self.report_impossible_target_branch(case.span);
            }
            let mut inner = locals.clone();
            self.note_unlisted(case.span, branch_os, locals);
            self.note_unlisted(case.body.span, branch_os, locals);
            if let Some(val) = &case.value {
                self.note_unlisted(val.span, branch_os, locals);
            }
            self.check_target_os_block(&case.body, branch_os, &mut inner);
            if let Some(val) = &case.value {
                self.check_target_os_expr(val, branch_os, &inner);
            }
            remaining &= !matched;
        }
    }

    fn pattern_os_bits(&self, pat: &HirPattern) -> u8 {
        match pat {
            HirPattern::Wildcard | HirPattern::Binding(_) => OS_ALL,
            HirPattern::EnumVariant {
                enum_id,
                variant_idx,
                ..
            } => self.os_variant_bit(*enum_id, *variant_idx).unwrap_or(0),
            _ => 0,
        }
    }

    fn check_target_os_expr(&mut self, expr: &HirExpr, allowed: u8, locals: &LocalVals) {
        match &expr.kind {
            HirExprKind::If(ie) => self.check_target_os_if_expr(ie, allowed, locals),
            HirExprKind::Switch(sw) => self.check_target_os_switch(sw, allowed, locals),
            HirExprKind::Or {
                expr: inner,
                fallback,
            }
            | HirExprKind::BindElse {
                expr: inner,
                fallback,
            } => {
                self.check_target_os_expr(inner, allowed, locals);
                match fallback.as_ref() {
                    crate::hir::HirOrFallback::Default(e) => {
                        self.check_target_os_expr(e, allowed, locals);
                    }
                    crate::hir::HirOrFallback::Block { body, .. } => {
                        let mut b_locals = locals.clone();
                        self.check_target_os_block(body, allowed, &mut b_locals);
                    }
                }
            }
            HirExprKind::Closure(cl) => {
                let mut inner = locals.clone();
                self.check_target_os_block(&cl.body, allowed, &mut inner);
            }
            HirExprKind::Unsafe { body, value } => {
                let mut inner = locals.clone();
                self.check_target_os_block(body, allowed, &mut inner);
                if let Some(value) = value {
                    self.check_target_os_expr(value, allowed, &inner);
                }
            }
            _ => for_each_operand(expr, &mut |e| {
                self.check_target_os_expr(e, allowed, locals);
            }),
        }
    }

    fn eval_os_expr(&self, expr: &HirExpr, locals: &LocalVals) -> Option<OsExprVal> {
        match &expr.kind {
            HirExprKind::StdIntrinsic {
                kind: StdIntrinsic::TargetOs,
                ..
            } => Some(OsExprVal::TargetOs),
            HirExprKind::EnumVariant {
                enum_id,
                variant_idx,
                args,
            } if args.is_empty() => self
                .os_variant_bit(*enum_id, *variant_idx)
                .map(OsExprVal::Const),
            HirExprKind::Local(lid) => locals.os_locals.get(lid).copied(),
            _ => None,
        }
    }

    fn split_cond_os(&self, cond: &HirExpr, remaining: u8, locals: &LocalVals) -> (u8, u8) {
        let mut true_set = 0u8;
        let mut false_set = 0u8;
        for bit in ALL_BITS {
            if (remaining & bit) == 0 {
                continue;
            }
            match self.eval_bool_for_os(cond, bit, locals) {
                TriBool::True => true_set |= bit,
                TriBool::False => false_set |= bit,
                TriBool::Unknown => {
                    true_set |= bit;
                    false_set |= bit;
                }
            }
        }
        (true_set, false_set)
    }

    fn eval_bool_for_os(&self, expr: &HirExpr, os_bit: u8, locals: &LocalVals) -> TriBool {
        match &expr.kind {
            HirExprKind::BoolLit(b) => {
                if *b {
                    TriBool::True
                } else {
                    TriBool::False
                }
            }
            HirExprKind::Local(lid) => {
                locals.bool_locals.get(lid).map_or(TriBool::Unknown, |arr| {
                    let idx = match os_bit {
                        OS_WINDOWS => 0,
                        OS_MACOS => 1,
                        _ => 2,
                    };
                    arr[idx]
                })
            }
            HirExprKind::Unary {
                op: UnaryOp::Not,
                expr: inner,
            } => self.eval_bool_for_os(inner, os_bit, locals).not(),
            HirExprKind::Binary {
                op: BinaryOp::And,
                lhs,
                rhs,
            } => self
                .eval_bool_for_os(lhs, os_bit, locals)
                .and(self.eval_bool_for_os(rhs, os_bit, locals)),
            HirExprKind::Binary {
                op: BinaryOp::Or,
                lhs,
                rhs,
            } => self
                .eval_bool_for_os(lhs, os_bit, locals)
                .or(self.eval_bool_for_os(rhs, os_bit, locals)),
            HirExprKind::Binary {
                op: BinaryOp::Eq | BinaryOp::NotEq,
                lhs,
                rhs,
            } => {
                let is_eq = matches!(
                    &expr.kind,
                    HirExprKind::Binary {
                        op: BinaryOp::Eq,
                        ..
                    }
                );
                if let (Some(lv), Some(rv)) = (
                    self.eval_os_expr(lhs, locals),
                    self.eval_os_expr(rhs, locals),
                ) {
                    let lb = match lv {
                        OsExprVal::TargetOs => os_bit,
                        OsExprVal::Const(b) => b,
                    };
                    let rb = match rv {
                        OsExprVal::TargetOs => os_bit,
                        OsExprVal::Const(b) => b,
                    };
                    let eq = lb == rb;
                    return if eq == is_eq {
                        TriBool::True
                    } else {
                        TriBool::False
                    };
                }
                TriBool::Unknown
            }
            _ => TriBool::Unknown,
        }
    }

    fn report_impossible_target_branch(&mut self, span: Span) {
        self.errors.push(
            SemaError::new("this branch can never be true for any target OS", span)
                .with_fix("remove the unreachable branch or widen the earlier condition"),
        );
    }
}

fn expr_mentions_target_os(expr: &HirExpr, locals: &LocalVals) -> bool {
    match &expr.kind {
        HirExprKind::StdIntrinsic {
            kind: StdIntrinsic::TargetOs,
            ..
        } => true,
        HirExprKind::Local(lid) => {
            locals.os_locals.get(lid) == Some(&OsExprVal::TargetOs)
                || locals.bool_locals.contains_key(lid)
        }
        HirExprKind::Unary { expr: inner, .. } => expr_mentions_target_os(inner, locals),
        HirExprKind::Binary { lhs, rhs, .. } => {
            expr_mentions_target_os(lhs, locals) || expr_mentions_target_os(rhs, locals)
        }
        _ => false,
    }
}
