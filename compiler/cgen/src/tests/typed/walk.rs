//! Walks a finished C file and notes every place where two types that must agree do not.

use std::collections::{BTreeMap, HashMap};

use denim_sema::{FloatKind, IntKind};

use super::runtime_sigs::Signatures;
use crate::c_ast::{
    CCheck, CExpr, CExprKind, CFile, CFn, CInit, CStmt, CTree, CType, CTypedefKind,
};
use crate::print::type_text;

struct Walk<'a> {
    tree: CTree,
    runtime: &'a Signatures,
    declared: Signatures,
    globals: HashMap<String, String>,
    locals: HashMap<String, String>,
    place: String,
    ret: String,
    found: &'a mut BTreeMap<String, (usize, String)>,
}

/// The same C type written two ways: qualifiers left out and the runtime's one function pointer
/// alias written out.
fn plain(ty: &str) -> String {
    let ty = ty.replace("const ", "").replace(" const", "");
    let ty = ty.replace("denim_rt_fmt_cb_fn", "bool (*)(void *, char *, size_t)");
    // `int` is 32 bits on every target of Denim.
    if ty == "int" {
        "int32_t".to_string()
    } else {
        ty
    }
}

fn is_pointer(ty: &str) -> bool {
    ty.ends_with('*') || ty.contains("(*)")
}

/// Whether C converts a value of type `from` to `to` without changing it: the same type, one
/// behind a qualifier, or `void *` to and from another pointer.
fn agrees(to: &str, from: &str) -> bool {
    let (to, from) = (plain(to), plain(from));
    to == from || (to == "void *" && is_pointer(&from)) || (from == "void *" && is_pointer(&to))
}

pub(super) fn check_file(
    file: &CFile,
    runtime: &Signatures,
    program: &str,
    found: &mut BTreeMap<String, (usize, String)>,
) {
    let mut tree = file.tree.clone();
    for td in file.typedefs.iter().chain(&file.rc_typedefs) {
        // Every struct of the file must already have its members declared.
        let before = tree.clone();
        tree.declare_typedef(td);
        let declared = !matches!(td.kind, CTypedefKind::Struct(_)) || before == tree;
        assert!(declared, "{program}: `{}` was never declared", td.name);
    }
    let mut walk = Walk {
        tree,
        runtime,
        declared: Signatures::new(),
        globals: HashMap::new(),
        locals: HashMap::new(),
        place: program.to_string(),
        ret: String::new(),
        found,
    };
    let protos = file.rt_prototypes.iter().chain(&file.prototypes);
    for p in protos {
        let params = p.params.iter().map(|(_, t)| walk.text(t)).collect();
        let ret = walk.text(&p.ret);
        walk.declared.insert(p.name.clone(), (ret, params));
    }
    let globals = file.globals.iter().map(|g| (&g.name, &g.ty));
    let others = file.mut_globals.iter().chain(&file.empty_sentinels);
    for (name, ty) in globals.chain(others.map(|(n, t)| (n, t))) {
        let ty = walk.text(ty);
        walk.globals.insert(name.clone(), ty);
    }
    for g in &file.globals {
        let ty = walk.text(&g.ty);
        walk.init(&ty, &g.ty, &g.init);
    }
    for f in file.eq_helpers.iter().chain(&file.functions) {
        walk.function(program, f);
    }
}

impl Walk<'_> {
    fn text(&self, ty: &CType) -> String {
        type_text(&self.tree, ty)
    }

    fn note(&mut self, what: String) {
        let entry = self
            .found
            .entry(what)
            .or_insert_with(|| (0, self.place.clone()));
        entry.0 += 1;
    }

    /// Notes a disagreement unless `from` converts to `to`.
    fn want(&mut self, what: &str, to: &str, from: &CType) {
        let from = self.text(from);
        if !agrees(to, &from) {
            self.note(format!("{what}: {to} from {from}"));
        }
    }

    fn function(&mut self, program: &str, f: &CFn) {
        self.place = format!("{program} {}", f.name);
        self.ret = self.text(&f.ret);
        self.locals.clear();
        for (name, ty) in f.params.iter().chain(&f.locals) {
            let ty = self.text(ty);
            self.locals.insert(name.clone(), ty);
        }
        self.stmts(&f.body);
    }

    fn stmts(&mut self, stmts: &[CStmt]) {
        for stmt in stmts {
            self.stmt(stmt);
        }
    }

    fn cond(&mut self, what: &str, cond: &CExpr) {
        self.expr(cond);
        self.want(what, "bool", &cond.ty);
    }

    fn stmt(&mut self, stmt: &CStmt) {
        match stmt {
            CStmt::Assign { lhs, rhs } => {
                self.expr(lhs);
                self.expr(rhs);
                let to = self.text(&lhs.ty);
                self.want("assignment", &to, &rhs.ty);
            }
            CStmt::Check(check, _) => self.check(check),
            CStmt::Expr(e) => self.expr(e),
            CStmt::Assume(c) => self.cond("assume", c),
            CStmt::IfGoto { cond, .. } => self.cond("if goto", cond),
            CStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                self.cond("if", cond);
                self.stmts(then_body);
                self.stmts(else_body);
            }
            CStmt::While { cond, body } => {
                self.cond("while", cond);
                self.stmts(body);
            }
            CStmt::Return(Some(e)) => {
                self.expr(e);
                let ret = self.ret.clone();
                self.want("return", &ret, &e.ty);
            }
            CStmt::VarDecl { name, ty, init } => {
                let text = self.text(ty);
                self.locals.insert(name.clone(), text.clone());
                self.init(&text, ty, init);
            }
            CStmt::FprintfStderr { args, .. } | CStmt::TrapFmt { args, .. } => {
                for a in args {
                    self.expr(a);
                }
            }
            CStmt::Return(None)
            | CStmt::Label(_)
            | CStmt::Goto(_)
            | CStmt::Trap { .. }
            | CStmt::LineDirective { .. }
            | CStmt::LeakCheckExit => {}
        }
    }

    fn init(&mut self, to: &str, ty: &CType, init: &CInit) {
        match init {
            CInit::Zero => {}
            CInit::Expr(e) => {
                self.expr(e);
                self.want("initializer", to, &e.ty);
            }
            CInit::ArrayElems(elems) => {
                // The elements of a fixed array sit one level down, in `data`.
                let elem = match ty {
                    CType::Array { elem, .. } => self.tree[*elem].clone(),
                    _ => return self.note(format!("array initializer for {to}")),
                };
                let text = self.text(&elem);
                for e in elems {
                    self.init(&text, &elem, e);
                }
            }
            CInit::StructFields(fields) => {
                for (name, value) in fields {
                    let base = CExpr::ident("", ty.clone());
                    let base = crate::c_ast::child(base, &mut self.tree);
                    let Some(member) = self.tree.member_of(base, name, false) else {
                        self.note(format!("initializer of unknown member {to}.{name}"));
                        continue;
                    };
                    let text = self.text(&member);
                    self.init(&text, &member, value);
                }
            }
        }
    }

    fn call(&mut self, callee: &str, args: &[CExpr], ret: &CType) {
        let sig = self
            .declared
            .get(callee)
            .or_else(|| self.runtime.get(callee))
            .cloned();
        // The C library and the checks that the printer writes have no prototype here.
        let Some((want_ret, params)) = sig else {
            return;
        };
        let ret = self.text(ret);
        if !agrees(&want_ret, &ret) {
            self.note(format!("result of {callee}: {want_ret} typed {ret}"));
        }
        let variadic = params.last().is_some_and(|p| p == "...");
        if !variadic && args.len() != params.len() {
            self.note(format!("{callee} takes {} arguments", params.len()));
        }
        for (i, (arg, param)) in args.iter().zip(&params).enumerate() {
            if param == "..." {
                break;
            }
            let ty = self.text(&arg.ty);
            if !agrees(param, &ty) {
                self.note(format!("argument {i} of {callee}: {param} from {ty}"));
            }
        }
    }

    fn operands(&mut self, what: &str, to: &CType, ids: &[crate::c_ast::ExprId]) {
        let to = self.text(to);
        for &id in ids {
            let ty = self.tree[id].ty.clone();
            self.want(what, &to, &ty);
        }
    }

    fn visit(&mut self, id: crate::c_ast::ExprId) {
        let e = self.tree[id].clone();
        self.expr(&e);
    }

    fn expr(&mut self, e: &CExpr) {
        self.children(e);
        self.own_type(e);
    }

    fn children(&mut self, e: &CExpr) {
        use CExprKind as K;
        match &e.kind {
            K::Ident(_)
            | K::IntLit(..)
            | K::FloatLit { .. }
            | K::BoolLit(_)
            | K::StringLit(_)
            | K::SizeOf(_)
            | K::AlignOf(_) => {}
            K::FloatNeg(a)
            | K::BoolNot(a)
            | K::BitNot { expr: a, .. }
            | K::WrapNeg { expr: a, .. }
            | K::IntCast { expr: a, .. }
            | K::Cast { expr: a, .. }
            | K::Implicit(a)
            | K::AddrOf(a)
            | K::Deref(a)
            | K::CastToCInt(a)
            | K::CastToSize(a)
            | K::Field { base: a, .. } => self.visit(*a),
            K::FloatArith { lhs, rhs, .. }
            | K::Cmp { lhs, rhs, .. }
            | K::LogicalAnd(lhs, rhs)
            | K::LogicalOr(lhs, rhs)
            | K::Bitwise { lhs, rhs, .. }
            | K::WrapArith { lhs, rhs, .. }
            | K::DivRem { lhs, rhs, .. }
            | K::Shift { lhs, rhs, .. }
            | K::SizeMul(lhs, rhs)
            | K::SizeDiv(lhs, rhs)
            | K::PtrArith {
                ptr: lhs,
                offset: rhs,
                ..
            }
            | K::Index {
                arr: lhs,
                index: rhs,
            } => {
                self.visit(*lhs);
                self.visit(*rhs);
            }
            K::Ternary {
                cond,
                then_expr,
                else_expr,
            } => {
                self.visit(*cond);
                self.visit(*then_expr);
                self.visit(*else_expr);
            }
            K::Call { args, .. } => {
                for a in args {
                    self.expr(a);
                }
            }
            K::CallIndirect { fn_expr, args } => {
                self.visit(*fn_expr);
                for a in args {
                    self.expr(a);
                }
            }
            K::CompoundLit { ty, init } => {
                let text = self.text(ty);
                let init = self.tree[*init].clone();
                self.init(&text, ty, &init);
            }
            K::SliceConstruct {
                data_ptr,
                start,
                end,
                ..
            } => {
                self.visit(*data_ptr);
                self.visit(*start);
                self.visit(*end);
            }
        }
    }

    /// The type of `e` against what its own kind and operands say.
    fn own_type(&mut self, e: &CExpr) {
        use CExprKind as K;
        let ty = e.ty.clone();
        let text = self.text(&ty);
        match &e.kind {
            K::Ident(name) => {
                let declared = self.locals.get(name).or_else(|| self.globals.get(name));
                if let Some(declared) = declared
                    && plain(declared) != plain(&text)
                {
                    let declared = declared.clone();
                    self.note(format!(
                        "identifier {name}: declared {declared} typed {text}"
                    ));
                }
            }
            K::Field {
                base,
                name,
                via_ptr,
            } => match self.tree.member_of(*base, name, *via_ptr) {
                Some(member) => self.want("member", &text, &member),
                None => self.note(format!("member {name} is not declared")),
            },
            K::Index { arr, .. } => {
                if let Some(elem) = self.tree.pointee(&self.tree[*arr].ty) {
                    self.want("element", &text, &elem);
                }
            }
            K::Deref(a) => {
                if let Some(target) = self.tree.pointee(&self.tree[*a].ty) {
                    self.want("dereference", &text, &target);
                }
            }
            K::AddrOf(a) => {
                if let Some(target) = self.tree.pointee(&ty) {
                    let of = self.tree[*a].ty.clone();
                    let target = self.text(&target);
                    self.want("address", &target, &of);
                }
            }
            K::Call { callee, args } => self.call(callee, args, &ty),
            K::CallIndirect { fn_expr, args } => self.call_indirect(*fn_expr, args),
            K::Cmp { lhs, rhs, .. } => {
                let left = self.tree[*lhs].ty.clone();
                self.operands("comparison", &left, &[*rhs]);
            }
            K::LogicalAnd(a, b) | K::LogicalOr(a, b) => {
                self.operands("logic", &CType::Bool, &[*a, *b]);
            }
            K::BoolNot(a) => self.operands("not", &CType::Bool, &[*a]),
            K::FloatArith { lhs, rhs, .. } => {
                self.operands("float arithmetic", &ty, &[*lhs, *rhs]);
                if !matches!(ty, CType::Float(FloatKind::F32 | FloatKind::F64)) {
                    self.note(format!("float arithmetic typed {text}"));
                }
            }
            K::Bitwise { lhs, rhs, kind, .. }
            | K::WrapArith { lhs, rhs, kind, .. }
            | K::DivRem { lhs, rhs, kind, .. } => {
                self.operands("integer operand", &CType::Int(*kind), &[*lhs, *rhs]);
            }
            K::BitNot { expr: a, kind } | K::WrapNeg { expr: a, kind } => {
                self.operands("integer operand", &CType::Int(*kind), &[*a]);
            }
            K::Shift { lhs, kind, .. } => {
                self.operands("shifted operand", &CType::Int(*kind), &[*lhs]);
            }
            K::SizeMul(a, b) | K::SizeDiv(a, b) => {
                self.operands("size operand", &CType::Size, &[*a, *b]);
            }
            K::Ternary {
                cond,
                then_expr,
                else_expr,
            } => {
                self.operands("choice condition", &CType::Bool, &[*cond]);
                self.operands("choice", &ty, &[*then_expr, *else_expr]);
            }
            _ => {}
        }
    }

    fn call_indirect(&mut self, fn_expr: crate::c_ast::ExprId, args: &[CExpr]) {
        let CType::FnPtr { params, .. } = self.tree[fn_expr].ty.clone() else {
            if !matches!(self.tree[fn_expr].ty, CType::DropFnPtr) {
                self.note("indirect call through something not a function".to_string());
            }
            return;
        };
        for (arg, param) in args.iter().zip(params) {
            let param = self.text(&self.tree[param].clone());
            self.want("indirect argument", &param, &arg.ty);
        }
    }

    fn check(&mut self, check: &CCheck) {
        match check {
            CCheck::ArithOverflow { kind, lhs, rhs, .. }
            | CCheck::DivOverflow { kind, lhs, rhs, .. } => {
                self.checked(*kind, &[lhs, rhs]);
            }
            CCheck::NegOverflow { kind, expr, .. } => self.checked(*kind, &[expr]),
            CCheck::DivZero { kind, divisor, .. } => self.checked(*kind, &[divisor]),
            CCheck::ShlOverflow { kind, lhs, rhs, .. } => {
                self.checked(*kind, &[lhs]);
                self.expr(rhs);
            }
            CCheck::ShiftRange { shift, .. } => self.expr(shift),
            CCheck::ConvRange { expr, from, .. } => self.checked(*from, &[expr]),
            CCheck::Bounds { index, len, .. } => {
                self.expr(index);
                self.expr(len);
            }
            CCheck::SliceBounds {
                start, end, len, ..
            } => {
                self.expr(start);
                self.expr(end);
                self.expr(len);
            }
            CCheck::Assert { cond, .. } => self.cond("assert", cond),
            CCheck::BorrowDistinct {
                a_lo,
                a_hi,
                b_lo,
                b_hi,
                ..
            } => {
                for e in [a_lo, a_hi, b_lo, b_hi] {
                    self.expr(e);
                }
            }
        }
    }

    fn checked(&mut self, kind: IntKind, exprs: &[&CExpr]) {
        let to = self.text(&CType::Int(kind));
        for e in exprs {
            self.expr(e);
            self.want("checked operand", &to, &e.ty);
        }
    }
}
