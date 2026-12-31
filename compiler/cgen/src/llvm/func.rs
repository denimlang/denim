//! One function: its frame, its blocks and its statements.

use std::collections::HashMap;
use std::fmt::Write as _;

use crate::c_ast::{CExpr, CExprKind, CFn, CStmt, CType};

use super::Module;
use super::debug::Scope;
use super::ty::{IrTy, extension, scalar};

/// A value in a register, or a constant.
#[derive(Debug, Clone)]
pub(super) struct Val {
    pub(super) ty: IrTy,
    pub(super) name: String,
}

impl Val {
    pub(super) fn new(ty: IrTy, name: impl Into<String>) -> Self {
        Self {
            ty,
            name: name.into(),
        }
    }

    /// `<type> <name>`, as an operand is written.
    pub(super) fn typed(&self) -> String {
        format!("{} {}", self.ty.text(), self.name)
    }
}

pub(super) struct Func<'m, 'f> {
    pub(super) module: &'m mut Module<'f>,
    /// The frame, written at the top of the entry block so that a loop never grows it.
    allocas: String,
    body: String,
    next: u32,
    /// The variables of each open block, the innermost last.
    scopes: Vec<HashMap<String, String>>,
    /// Whether the current block has ended with a branch or return.
    terminated: bool,
    pub(super) ret: CType,
    is_main: bool,
    pub(super) scope: Option<Scope>,
}

pub(super) fn lower_function(module: &mut Module<'_>, function: &CFn) -> Result<String, String> {
    let mut f = Func {
        module,
        allocas: String::new(),
        body: String::new(),
        next: 0,
        scopes: vec![HashMap::new()],
        terminated: false,
        ret: function.ret.clone(),
        is_main: function.name == "main",
        scope: None,
    };
    f.open_scope(&function.name);
    let header = f.open(function)?;
    for (name, ty) in &function.locals {
        let address = f.alloca(ty)?;
        f.zero(&address, ty)?;
        f.describe(name, &address, ty);
        f.define(name, address);
    }
    f.statements(&function.body)?;
    f.close();
    let subprogram = f.subprogram();
    Ok(format!(
        "\n{header} #0{subprogram} {{\nentry:\n{}{}}}\n",
        f.allocas, f.body
    ))
}

impl Func<'_, '_> {
    /// The `define` line, and a slot for each parameter. A struct comes as a pointer to the
    /// caller's copy, which the function then owns, and is returned through `%ret`.
    fn open(&mut self, function: &CFn) -> Result<String, String> {
        let mut params = Vec::with_capacity(function.params.len() + 1);
        let ret = match scalar(&function.ret) {
            Some(ir) => format!("{}{}", extension(&function.ret), ir.text()),
            None => "void".to_string(),
        };
        if scalar(&function.ret).is_none() && function.ret != CType::Void {
            params.push("ptr %ret".to_string());
        }
        for (index, (name, ty)) in function.params.iter().enumerate() {
            let incoming = format!("%a{index}");
            if let Some(ir) = scalar(ty) {
                params.push(format!("{} {}{incoming}", ir.text(), extension(ty)));
                let address = self.alloca(ty)?;
                self.store(&Val::new(ir, incoming), &address);
                self.describe(name, &address, ty);
                self.define(name, address);
            } else {
                params.push(format!("ptr {incoming}"));
                self.describe(name, &incoming, ty);
                self.define(name, incoming);
            }
        }
        Ok(format!(
            "define {ret} @{}({})",
            function.name,
            params.join(", ")
        ))
    }

    /// Ends the last block when the function runs off its end, which only `main` may do.
    fn close(&mut self) {
        if self.terminated {
        } else if self.is_main {
            self.terminator("ret i32 0");
        } else if scalar(&self.ret).is_none() {
            self.terminator("ret void");
        } else {
            self.terminator("unreachable");
        }
    }

    pub(super) fn fresh(&mut self, prefix: &str) -> String {
        self.next += 1;
        format!("{prefix}{}", self.next)
    }

    pub(super) fn line(&mut self, text: &str) {
        // Code after a branch or return is never reached but must be in a block.
        if self.terminated {
            let label = self.fresh("dead");
            self.label(&label);
        }
        match &self.scope {
            Some(scope) => {
                let _ = writeln!(self.body, "  {text}, !dbg !{}", scope.location);
            }
            None => {
                let _ = writeln!(self.body, "  {text}");
            }
        }
    }

    /// An instruction with a result of type `ty`.
    pub(super) fn instruction(&mut self, ty: IrTy, text: &str) -> Val {
        let name = self.fresh("%t");
        self.line(&format!("{name} = {text}"));
        Val::new(ty, name)
    }

    pub(super) fn terminator(&mut self, text: &str) {
        self.line(text);
        self.terminated = true;
    }

    pub(super) fn label(&mut self, label: &str) {
        if !self.terminated {
            let _ = writeln!(self.body, "  br label %{label}");
        }
        let _ = writeln!(self.body, "{label}:");
        self.terminated = false;
    }

    pub(super) fn jump(&mut self, label: &str) {
        self.terminator(&format!("br label %{label}"));
    }

    pub(super) fn branch(&mut self, cond: &Val, then_label: &str, else_label: &str) {
        self.terminator(&format!(
            "br i1 {}, label %{then_label}, label %{else_label}",
            cond.name
        ));
    }

    pub(super) fn alloca(&mut self, ty: &CType) -> Result<String, String> {
        let (size, align) = self.module.layouts.size_align(ty)?;
        let name = self.fresh("%s");
        let _ = writeln!(
            self.allocas,
            "  {name} = alloca [{size} x i8], align {align}"
        );
        Ok(name)
    }

    pub(super) fn load(&mut self, ty: IrTy, address: &str) -> Val {
        let loaded = self.instruction(ty, &format!("load {}, ptr {address}", ty.stored()));
        if ty == IrTy::I1 {
            return self.instruction(ty, &format!("trunc i8 {} to i1", loaded.name));
        }
        loaded
    }

    pub(super) fn store(&mut self, value: &Val, address: &str) {
        let mut value = value.clone();
        if value.ty == IrTy::I1 {
            value = self.instruction(IrTy::I8, &format!("zext i1 {} to i8", value.name));
        }
        self.line(&format!("store {}, ptr {address}", value.typed()));
    }

    pub(super) fn zero(&mut self, address: &str, ty: &CType) -> Result<(), String> {
        let (size, _) = self.module.layouts.size_align(ty)?;
        self.module
            .declare("declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)".to_string());
        self.line(&format!(
            "call void @llvm.memset.p0.i64(ptr {address}, i8 0, i64 {size}, i1 false)"
        ));
        Ok(())
    }

    /// Copies a struct. The two may be the same place, as in `x = x`.
    pub(super) fn copy(&mut self, to: &str, from: &str, ty: &CType) -> Result<(), String> {
        let (size, _) = self.module.layouts.size_align(ty)?;
        self.module
            .declare("declare void @llvm.memmove.p0.p0.i64(ptr, ptr, i64, i1)".to_string());
        self.line(&format!(
            "call void @llvm.memmove.p0.p0.i64(ptr {to}, ptr {from}, i64 {size}, i1 false)"
        ));
        Ok(())
    }

    pub(super) fn offset(&mut self, base: &str, bytes: &str) -> String {
        if bytes == "0" {
            return base.to_string();
        }
        self.instruction(
            IrTy::Ptr,
            &format!("getelementptr i8, ptr {base}, i64 {bytes}"),
        )
        .name
    }

    pub(super) fn define(&mut self, name: &str, address: String) {
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(name.to_string(), address);
        }
    }

    /// Where the variable `name` is.
    pub(super) fn variable(&self, name: &str) -> Option<String> {
        self.scopes.iter().rev().find_map(|s| s.get(name)).cloned()
    }

    fn block(&mut self, body: &[CStmt]) -> Result<(), String> {
        self.scopes.push(HashMap::new());
        let lowered = self.statements(body);
        self.scopes.pop();
        lowered
    }

    pub(super) fn statements(&mut self, body: &[CStmt]) -> Result<(), String> {
        for stmt in body {
            self.statement(stmt)?;
        }
        Ok(())
    }

    fn statement(&mut self, stmt: &CStmt) -> Result<(), String> {
        match stmt {
            CStmt::Label(label) => self.label(&format!("L.{label}")),
            CStmt::Goto(label) => self.jump(&format!("L.{label}")),
            CStmt::Assign { lhs, rhs } => self.assign(lhs, rhs)?,
            CStmt::Check(check, check_id) => self.check(check, *check_id)?,
            CStmt::Expr(expr) => self.effect(expr)?,
            CStmt::IfGoto {
                cond,
                then_label,
                else_label,
            } => {
                let cond = self.condition(cond)?;
                self.branch(
                    &cond,
                    &format!("L.{then_label}"),
                    &format!("L.{else_label}"),
                );
            }
            CStmt::If {
                cond,
                then_body,
                else_body,
            } => self.if_else(cond, then_body, else_body)?,
            CStmt::While { cond, body } => self.while_loop(cond, body)?,
            CStmt::Return(value) => self.return_value(value.as_ref())?,
            CStmt::Trap { .. } | CStmt::TrapFmt { .. } => self.trap(stmt)?,
            CStmt::FprintfStderr { fmt_parts, args } => self.print_stderr(fmt_parts, args)?,
            CStmt::VarDecl { name, ty, init } => {
                let address = self.alloca(ty)?;
                // The initializer is read before the name exists, as in C for these.
                self.initialize(&address, ty, init)?;
                self.define(name, address);
            }
            CStmt::LeakCheckExit => self.leak_check(),
            CStmt::LineDirective { file, line } => self.at_line(file, *line),
            // An assumption is a fact the IR does not state.
            CStmt::Assume(_) => {}
        }
        Ok(())
    }

    /// As clang orders it: a number's right side first, a struct's left side first.
    fn assign(&mut self, lhs: &CExpr, rhs: &CExpr) -> Result<(), String> {
        if scalar(&lhs.ty).is_some() {
            let value = self.value_as(rhs, &lhs.ty)?;
            let address = self.place(lhs)?;
            self.store(&value, &address);
            return Ok(());
        }
        let address = self.place(lhs)?;
        let builds_a_value = matches!(
            rhs.kind,
            CExprKind::Call { .. }
                | CExprKind::CallIndirect { .. }
                | CExprKind::CompoundLit { .. }
                | CExprKind::Ternary { .. }
                | CExprKind::SliceConstruct { .. }
        );
        if builds_a_value {
            // It may read what it is assigned to, so it is built apart.
            let built = self.alloca(&lhs.ty)?;
            self.store_into(rhs, &built, &lhs.ty)?;
            self.copy(&address, &built, &lhs.ty)
        } else {
            self.store_into(rhs, &address, &lhs.ty)
        }
    }

    fn if_else(
        &mut self,
        cond: &CExpr,
        then_body: &[CStmt],
        else_body: &[CStmt],
    ) -> Result<(), String> {
        let cond = self.condition(cond)?;
        let then_label = self.fresh("then");
        let else_label = self.fresh("else");
        let end = self.fresh("end");
        self.branch(&cond, &then_label, &else_label);
        self.label(&then_label);
        self.block(then_body)?;
        if !self.terminated {
            self.jump(&end);
        }
        self.label(&else_label);
        self.block(else_body)?;
        self.label(&end);
        Ok(())
    }

    fn while_loop(&mut self, cond: &CExpr, body: &[CStmt]) -> Result<(), String> {
        let top = self.fresh("while");
        let inside = self.fresh("body");
        let end = self.fresh("end");
        self.label(&top);
        let cond = self.condition(cond)?;
        self.branch(&cond, &inside, &end);
        self.label(&inside);
        self.block(body)?;
        if !self.terminated {
            self.jump(&top);
        }
        self.label(&end);
        Ok(())
    }

    fn return_value(&mut self, value: Option<&CExpr>) -> Result<(), String> {
        let ret = self.ret.clone();
        match value {
            None => self.terminator("ret void"),
            Some(value) if scalar(&ret).is_some() => {
                let value = self.value_as(value, &ret)?;
                self.terminator(&format!("ret {}", value.typed()));
            }
            Some(value) => {
                self.store_into(value, "%ret", &ret)?;
                self.terminator("ret void");
            }
        }
        Ok(())
    }
}
