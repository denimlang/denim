//! Name resolution and bidirectional type checking for M1.

use std::collections::{HashMap, HashSet};

use proto_syntax::Span;
use proto_syntax::ast::{
    AssignOp, BinaryOp, Block, ConstDecl, Expr, ExprKind, FnDecl, ForKind, IfStmt, Item, Receiver,
    SourceFile, Stmt, StmtKind, StringPart, StructDecl, TypeExpr, TypeKind, UnaryOp, Visibility,
};

use crate::diagnostic::SemaError;
use crate::hir::{
    ConstValue, HirBlock, HirCallArg, HirConst, HirExpr, HirExprKind, HirField, HirFieldDef, HirFn,
    HirForKind, HirIfBranch, HirLocal, HirMethod, HirModule, HirParam, HirStmt, HirStmtKind,
    HirStringPart, HirStruct,
};
use crate::types::{ConstId, FnId, IntKind, LocalId, StructId, Type};

/// Output of semantic analysis on a source file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckResult {
    pub module: HirModule,
    pub errors: Vec<SemaError>,
}

/// Parses and type-checks `source`, returning a typed HIR module and all errors in line order.
#[must_use]
pub fn check(source: &str) -> CheckResult {
    let parsed = proto_syntax::parse(source);
    let mut errors: Vec<SemaError> = parsed.errors.into_iter().map(SemaError::from).collect();
    if !errors.is_empty() {
        errors.sort_by_key(|e| (e.span.start, e.span.end));
        return CheckResult {
            module: HirModule {
                structs: Vec::new(),
                consts: Vec::new(),
                functions: Vec::new(),
            },
            errors,
        };
    }
    check_ast(source, &parsed.file)
}

/// Type-checks an already-parsed AST `file` against `source`.
#[must_use]
pub fn check_ast(source: &str, file: &SourceFile) -> CheckResult {
    let mut checker = Checker::new(source);
    let module = checker.check_file(file);
    checker.errors.sort_by_key(|e| (e.span.start, e.span.end));
    CheckResult {
        module,
        errors: checker.errors,
    }
}

#[derive(Debug, Clone)]
struct FnSigInfo {
    vis: Visibility,
    owner: Option<StructId>,
    name: String,
    receiver: Option<Receiver>,
    params: Vec<ParamSig>,
    return_type: Type,
    span: Span,
}

#[derive(Debug, Clone)]
struct ParamSig {
    mutable: bool,
    name: String,
    ty: Type,
    span: Span,
}

#[derive(Debug, Clone)]
struct ConstInfo {
    name: String,
    ty: Type,
    const_val: Option<ConstValue>,
    span: Span,
}

type PendingConsts<'a, 'b> = (&'b [(ConstId, &'a ConstDecl)], &'b mut [EvalState]);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum EvalState {
    Unvisited,
    Visiting,
    Done,
}

struct FnContext {
    owner: Option<StructId>,
    receiver: Option<Receiver>,
    return_type: Type,
    locals: Vec<HirLocal>,
    scopes: Vec<HashMap<String, LocalId>>,
    loop_depth: usize,
}

impl FnContext {
    fn new(owner: Option<StructId>, receiver: Option<Receiver>, return_type: Type) -> Self {
        Self {
            owner,
            receiver,
            return_type,
            locals: Vec::new(),
            scopes: vec![HashMap::new()],
            loop_depth: 0,
        }
    }

    fn push_scope(&mut self) {
        self.scopes.push(HashMap::new());
    }

    fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    fn lookup(&self, name: &str) -> Option<LocalId> {
        for scope in self.scopes.iter().rev() {
            if let Some(&id) = scope.get(name) {
                return Some(id);
            }
        }
        None
    }

    fn lookup_current_scope(&self, name: &str) -> Option<LocalId> {
        self.scopes.last().and_then(|s| s.get(name).copied())
    }

    fn declare(&mut self, name: String, mutable: bool, ty: Type, span: Span) -> LocalId {
        let id = LocalId(self.locals.len());
        let is_discard = name == "_";
        self.locals.push(HirLocal {
            id,
            name: name.clone(),
            mutable,
            ty,
            span,
        });
        if !is_discard && let Some(scope) = self.scopes.last_mut() {
            scope.insert(name, id);
        }
        id
    }
}

struct Checker<'a> {
    source: &'a str,
    errors: Vec<SemaError>,

    // Collected declarations
    struct_map: HashMap<String, StructId>,
    struct_names: Vec<String>,
    struct_defs: Vec<HirStruct>,

    const_map: HashMap<String, ConstId>,
    const_infos: Vec<ConstInfo>,

    fn_map: HashMap<String, FnId>,
    method_map: HashMap<(StructId, String), FnId>,
    fn_sigs: Vec<FnSigInfo>,
}

impl<'a> Checker<'a> {
    fn new(source: &'a str) -> Self {
        Self {
            source,
            errors: Vec::new(),
            struct_map: HashMap::new(),
            struct_names: Vec::new(),
            struct_defs: Vec::new(),
            const_map: HashMap::new(),
            const_infos: Vec::new(),
            fn_map: HashMap::new(),
            method_map: HashMap::new(),
            fn_sigs: Vec::new(),
        }
    }

    fn slice(&self, span: Span) -> &'a str {
        self.source.get(span.start..span.end).unwrap_or("")
    }

    fn type_name(&self, ty: &Type) -> String {
        ty.display(&self.struct_names)
    }

    fn check_file(&mut self, file: &SourceFile) -> HirModule {
        // Pass 1: Collect top-level struct, const, and free-fn names.
        let mut struct_ast: Vec<(StructId, &StructDecl)> = Vec::new();
        let mut const_ast: Vec<(ConstId, &ConstDecl)> = Vec::new();
        let mut free_fn_ast: Vec<(FnId, &FnDecl)> = Vec::new();

        for item in &file.items {
            match item {
                Item::Struct(s) => {
                    if let Some(&prev_id) = self.struct_map.get(&s.name.name) {
                        let prev_span = self.struct_defs[prev_id.0].span;
                        self.errors.push(
                            SemaError::new(
                                format!("duplicate struct `{}`", s.name.name),
                                s.name.span,
                            )
                            .with_secondary(prev_span, "first defined here")
                            .with_fix("rename or remove the duplicate struct"),
                        );
                    } else if is_builtin_type_name(&s.name.name) {
                        self.errors.push(
                            SemaError::new(
                                format!("cannot redefine built-in type `{}`", s.name.name),
                                s.name.span,
                            )
                            .with_fix("choose a different struct name"),
                        );
                    } else {
                        let id = StructId(self.struct_defs.len());
                        self.struct_map.insert(s.name.name.clone(), id);
                        self.struct_names.push(s.name.name.clone());
                        self.struct_defs.push(HirStruct {
                            id,
                            vis: s.vis,
                            name: s.name.name.clone(),
                            fields: Vec::new(),
                            span: s.name.span,
                        });
                        struct_ast.push((id, s));
                    }
                }
                Item::Const(c) => {
                    if let Some(&prev_id) = self.const_map.get(&c.name.name) {
                        let prev_span = self.const_infos[prev_id.0].span;
                        self.errors.push(
                            SemaError::new(
                                format!("duplicate constant `{}`", c.name.name),
                                c.name.span,
                            )
                            .with_secondary(prev_span, "first defined here")
                            .with_fix("rename or remove the duplicate constant"),
                        );
                    } else if let Some(&prev_fn) = self.fn_map.get(&c.name.name) {
                        let prev_span = self.fn_sigs[prev_fn.0].span;
                        self.errors.push(
                            SemaError::new(
                                format!("constant `{}` conflicts with function `{}`", c.name.name, c.name.name),
                                c.name.span,
                            )
                            .with_secondary(prev_span, "function defined here")
                            .with_fix("choose a different name"),
                        );
                    } else {
                        let id = ConstId(self.const_infos.len());
                        self.const_map.insert(c.name.name.clone(), id);
                        self.const_infos.push(ConstInfo {
                            name: c.name.name.clone(),
                            ty: Type::Error,
                            const_val: None,
                            span: c.name.span,
                        });
                        const_ast.push((id, c));
                    }
                }
                Item::Fn(f) => {
                    if let Some(&prev_id) = self.fn_map.get(&f.name.name) {
                        let prev_span = self.fn_sigs[prev_id.0].span;
                        self.errors.push(
                            SemaError::new(
                                format!("duplicate function `{}`", f.name.name),
                                f.name.span,
                            )
                            .with_secondary(prev_span, "first defined here")
                            .with_fix("rename or remove the duplicate function"),
                        );
                    } else if let Some(&prev_c) = self.const_map.get(&f.name.name) {
                        let prev_span = self.const_infos[prev_c.0].span;
                        self.errors.push(
                            SemaError::new(
                                format!("function `{}` conflicts with constant `{}`", f.name.name, f.name.name),
                                f.name.span,
                            )
                            .with_secondary(prev_span, "constant defined here")
                            .with_fix("choose a different name"),
                        );
                    } else {
                        let id = FnId(self.fn_sigs.len());
                        self.fn_map.insert(f.name.name.clone(), id);
                        self.fn_sigs.push(FnSigInfo {
                            vis: f.vis,
                            owner: None,
                            name: f.name.name.clone(),
                            receiver: f.receiver,
                            params: Vec::new(),
                            return_type: Type::Void,
                            span: f.name.span,
                        });
                        free_fn_ast.push((id, f));
                    }
                }
                Item::Impl(_) => {}
            }
        }

        // Pass 2a: Pre-evaluate integer constants (with cycle detection) so array sizes
        // like `[MAX_BITS + 1]u16` work in struct fields, signatures, and const types.
        let mut const_eval_state = vec![EvalState::Unvisited; const_ast.len()];
        for idx in 0..const_ast.len() {
            self.eval_const_decl_int(idx, &const_ast, &mut const_eval_state);
        }

        // Pass 2b: Resolve struct fields and check for infinite-size recursive structs.
        for &(sid, decl) in &struct_ast {
            self.resolve_struct_fields(sid, decl);
        }
        self.check_recursive_structs();

        // Pass 2c: Pre-populate declared / integer const types so forward references
        // between constants resolve in any order, then check every const initializer.
        let mut declared_const_tys: Vec<Option<Type>> = Vec::with_capacity(const_ast.len());
        for &(cid, decl) in &const_ast {
            let dt = decl.ty.as_ref().map(|t| self.resolve_type(t));
            if let Some(ref ty) = dt {
                self.const_infos[cid.0].ty = ty.clone();
            } else if matches!(self.const_infos[cid.0].const_val, Some(ConstValue::Int(_))) {
                self.const_infos[cid.0].ty = Type::Int(IntKind::Int);
            }
            declared_const_tys.push(dt);
        }

        let mut hir_consts = Vec::with_capacity(const_ast.len());
        for (idx, &(cid, decl)) in const_ast.iter().enumerate() {
            let hc = self.check_const_decl(cid, decl, declared_const_tys[idx].clone());
            hir_consts.push(hc);
        }

        // Pass 2d: Resolve free function signatures and collect + resolve `impl` methods.
        for &(fid, decl) in &free_fn_ast {
            self.resolve_fn_signature(fid, decl);
            if decl.name.name == "main" {
                self.check_main_signature(fid, decl);
            }
        }

        let mut method_ast: Vec<(FnId, &FnDecl)> = Vec::new();
        for item in &file.items {
            if let Item::Impl(imp) = item {
                let Some(&owner_id) = self.struct_map.get(&imp.target.name) else {
                    self.errors.push(
                        SemaError::new(
                            format!("cannot implement methods on unknown type `{}`", imp.target.name),
                            imp.target.span,
                        )
                        .with_fix(format!("define `struct {} {{ ... }}` first", imp.target.name)),
                    );
                    continue;
                };

                for method in &imp.methods {
                    // Reject method colliding with a field on the same struct.
                    if let Some(field) = self.struct_defs[owner_id.0]
                        .fields
                        .iter()
                        .find(|f| f.name == method.name.name)
                    {
                        self.errors.push(
                            SemaError::new(
                                format!(
                                    "method `{}` conflicts with field `{}` on `{}`",
                                    method.name.name, field.name, imp.target.name
                                ),
                                method.name.span,
                            )
                            .with_secondary(field.span, "field defined here")
                            .with_fix("choose a different name for the method or field"),
                        );
                        continue;
                    }

                    if let Some(&prev_fid) =
                        self.method_map.get(&(owner_id, method.name.name.clone()))
                    {
                        let prev_span = self.fn_sigs[prev_fid.0].span;
                        self.errors.push(
                            SemaError::new(
                                format!(
                                    "duplicate method `{}` on `{}`",
                                    method.name.name, imp.target.name
                                ),
                                method.name.span,
                            )
                            .with_secondary(prev_span, "first defined here")
                            .with_fix("rename or remove the duplicate method"),
                        );
                        continue;
                    }

                    let fid = FnId(self.fn_sigs.len());
                    self.method_map
                        .insert((owner_id, method.name.name.clone()), fid);
                    self.fn_sigs.push(FnSigInfo {
                        vis: method.vis,
                        owner: Some(owner_id),
                        name: method.name.name.clone(),
                        receiver: method.receiver,
                        params: Vec::new(),
                        return_type: Type::Void,
                        span: method.name.span,
                    });
                    self.resolve_fn_signature(fid, method);
                    method_ast.push((fid, method));
                }
            }
        }

        // Pass 3: Type-check all function and method bodies into typed HIR.
        let mut hir_functions = Vec::with_capacity(free_fn_ast.len() + method_ast.len());
        for (fid, decl) in free_fn_ast.into_iter().chain(method_ast) {
            let hfn = self.check_fn_body(fid, decl);
            hir_functions.push(hfn);
        }

        HirModule {
            structs: self.struct_defs.clone(),
            consts: hir_consts,
            functions: hir_functions,
        }
    }

    // ---- Pass 2 helpers: constants, types, structs, signatures ------------

    fn eval_const_decl_int(
        &mut self,
        idx: usize,
        const_ast: &[(ConstId, &ConstDecl)],
        state: &mut [EvalState],
    ) -> Option<i128> {
        let (cid, decl) = const_ast[idx];
        match state[idx] {
            EvalState::Done => match &self.const_infos[cid.0].const_val {
                Some(ConstValue::Int(v)) => Some(*v),
                _ => None,
            },
            EvalState::Visiting => {
                self.errors.push(
                    SemaError::new(
                        format!("cyclic constant definition involving `{}`", decl.name.name),
                        decl.name.span,
                    )
                    .with_fix("break the cycle between constants"),
                );
                None
            }
            EvalState::Unvisited => {
                state[idx] = EvalState::Visiting;
                let val = self.try_eval_const_int(&decl.value, Some((const_ast, state)));
                if let Some(v) = val {
                    self.const_infos[cid.0].const_val = Some(ConstValue::Int(v));
                }
                state[idx] = EvalState::Done;
                val
            }
        }
    }

    fn try_eval_const_int(
        &mut self,
        expr: &Expr,
        pending_consts: Option<PendingConsts<'_, '_>>,
    ) -> Option<i128> {
        match &expr.kind {
            ExprKind::IntLit(v) => i128::try_from(*v).ok(),
            ExprKind::Group(inner) => self.try_eval_const_int(inner, pending_consts),
            ExprKind::Ident(id) => {
                let cid = *self.const_map.get(&id.name)?;
                if let Some((const_ast, state)) = pending_consts {
                    self.eval_const_decl_int(cid.0, const_ast, state)
                } else {
                    match &self.const_infos[cid.0].const_val {
                        Some(ConstValue::Int(v)) => Some(*v),
                        _ => None,
                    }
                }
            }
            ExprKind::Unary { op, expr: inner } => {
                let v = self.try_eval_const_int(inner, pending_consts)?;
                match op {
                    UnaryOp::Neg => v.checked_neg(),
                    UnaryOp::BitNot => Some(!v),
                    UnaryOp::Not => None,
                }
            }
            ExprKind::Binary { op, lhs, rhs } => {
                let (a, b) = if let Some((const_ast, state)) = pending_consts {
                    let a = self.try_eval_const_int(lhs, Some((const_ast, state)))?;
                    let b = self.try_eval_const_int(rhs, Some((const_ast, state)))?;
                    (a, b)
                } else {
                    let a = self.try_eval_const_int(lhs, None)?;
                    let b = self.try_eval_const_int(rhs, None)?;
                    (a, b)
                };
                match op {
                    BinaryOp::Add => a.checked_add(b),
                    BinaryOp::Sub => a.checked_sub(b),
                    BinaryOp::Mul => a.checked_mul(b),
                    BinaryOp::Div => {
                        if b == 0 {
                            None
                        } else {
                            a.checked_div(b)
                        }
                    }
                    BinaryOp::Rem => {
                        if b == 0 {
                            None
                        } else {
                            a.checked_rem(b)
                        }
                    }
                    BinaryOp::BitAnd => Some(a & b),
                    BinaryOp::BitOr => Some(a | b),
                    BinaryOp::BitXor => Some(a ^ b),
                    BinaryOp::Shl => u32::try_from(b).ok().and_then(|s| a.checked_shl(s)),
                    BinaryOp::Shr => u32::try_from(b).ok().and_then(|s| a.checked_shr(s)),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn resolve_type(&mut self, ty_expr: &TypeExpr) -> Type {
        match &ty_expr.kind {
            TypeKind::Named(ident) => {
                if let Some(int_k) = IntKind::from_name(&ident.name) {
                    Type::Int(int_k)
                } else {
                    match ident.name.as_str() {
                        "bool" => Type::Bool,
                        "string" => Type::String,
                        "Env" => Type::Env,
                        "Out" => Type::Out,
                        other => {
                            if let Some(&sid) = self.struct_map.get(other) {
                                Type::Struct(sid)
                            } else {
                                self.errors.push(
                                    SemaError::new(
                                        format!("unknown type `{other}`"),
                                        ident.span,
                                    )
                                    .with_fix(format!(
                                        "define `struct {other} {{ ... }}` or check the spelling"
                                    )),
                                );
                                Type::Error
                            }
                        }
                    }
                }
            }
            TypeKind::View { elem } => {
                let inner = self.resolve_type(elem);
                if inner.is_error() {
                    Type::Error
                } else {
                    Type::View(Box::new(inner))
                }
            }
            TypeKind::Array { len, elem } => {
                let elem_ty = self.resolve_type(elem);
                let Some(n) = self.try_eval_const_int(len, None) else {
                    self.errors.push(
                        SemaError::new(
                            "array length must be a compile-time integer constant",
                            len.span,
                        )
                        .with_fix("use an integer literal or `const` expression"),
                    );
                    return Type::Error;
                };
                if n < 0 {
                    self.errors.push(
                        SemaError::new(
                            format!("array length cannot be negative (`{n}`)"),
                            len.span,
                        )
                        .with_fix("use a non-negative integer length"),
                    );
                    return Type::Error;
                }
                let Ok(len_usize) = usize::try_from(n) else {
                    self.errors.push(SemaError::new(
                        format!("array length `{n}` is too large"),
                        len.span,
                    ));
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
        }
    }

    fn resolve_struct_fields(&mut self, sid: StructId, decl: &StructDecl) {
        let mut seen: HashMap<String, Span> = HashMap::new();
        let mut fields = Vec::with_capacity(decl.fields.len());

        for field in &decl.fields {
            if let Some(&prev_span) = seen.get(&field.name.name) {
                self.errors.push(
                    SemaError::new(
                        format!(
                            "duplicate field `{}` in struct `{}`",
                            field.name.name, decl.name.name
                        ),
                        field.name.span,
                    )
                    .with_secondary(prev_span, "first defined here")
                    .with_fix("rename or remove the duplicate field"),
                );
                continue;
            }
            seen.insert(field.name.name.clone(), field.name.span);
            let ty = self.resolve_type(&field.ty);
            fields.push(HirFieldDef {
                vis: field.vis,
                name: field.name.name.clone(),
                ty,
                span: field.name.span,
            });
        }

        self.struct_defs[sid.0].fields = fields;
    }

    fn check_recursive_structs(&mut self) {
        let count = self.struct_defs.len();
        let mut state = vec![EvalState::Unvisited; count];
        let mut reported = HashSet::new();

        for i in 0..count {
            if state[i] == EvalState::Unvisited {
                self.visit_struct_for_cycles(StructId(i), &mut state, &mut reported);
            }
        }
    }

    fn visit_struct_for_cycles(
        &mut self,
        sid: StructId,
        state: &mut [EvalState],
        reported: &mut HashSet<StructId>,
    ) {
        state[sid.0] = EvalState::Visiting;
        let field_types: Vec<(Span, Type)> = self.struct_defs[sid.0]
            .fields
            .iter()
            .map(|f| (f.span, f.ty.clone()))
            .collect();

        for (span, ty) in field_types {
            let mut cur = &ty;
            while let Type::Array { elem, .. } = cur {
                cur = elem;
            }
            if let Type::Struct(dep) = *cur {
                match state[dep.0] {
                    EvalState::Visiting => {
                        if reported.insert(sid) {
                            let name = self.struct_names[sid.0].clone();
                            self.errors.push(
                                SemaError::new(
                                    format!("recursive struct `{name}` has infinite size"),
                                    span,
                                )
                                .with_fix("break the value cycle (e.g. use a `[]T` view instead of embedding by value)"),
                            );
                        }
                    }
                    EvalState::Unvisited => {
                        self.visit_struct_for_cycles(dep, state, reported);
                    }
                    EvalState::Done => {}
                }
            }
        }

        state[sid.0] = EvalState::Done;
    }

    fn check_const_decl(
        &mut self,
        cid: ConstId,
        decl: &ConstDecl,
        declared_ty: Option<Type>,
    ) -> HirConst {
        if let Some(ref ty) = declared_ty
            && ty.is_capability()
        {
            self.errors.push(
                SemaError::new(
                    format!(
                        "capability type `{}` cannot be stored in a `const`",
                        self.type_name(ty)
                    ),
                    decl.name.span,
                )
                .with_fix("pass capabilities as function parameters from `main(env: Env)`"),
            );
        }

        let mut ctx = FnContext::new(None, None, Type::Void);
        let value = self.check_expr(&decl.value, declared_ty.as_ref(), &mut ctx);
        let final_ty = match declared_ty {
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
        if ty.is_capability() && decl.ty.is_none() {
            self.errors.push(
                SemaError::new(
                    format!(
                        "capability type `{}` cannot be stored in a `const`",
                        self.type_name(&ty)
                    ),
                    decl.name.span,
                )
                .with_fix("pass capabilities as function parameters from `main(env: Env)`"),
            );
        }

        let const_val = match &final_ty.kind {
            HirExprKind::IntLit(v) => Some(ConstValue::Int(*v)),
            HirExprKind::BoolLit(b) => Some(ConstValue::Bool(*b)),
            HirExprKind::StringLit(s) => Some(ConstValue::String(s.clone())),
            HirExprKind::Error => None,
            _ => self
                .eval_hir_const_int(&final_ty)
                .map(ConstValue::Int)
                .or_else(|| self.const_infos[cid.0].const_val.clone()),
        };

        self.const_infos[cid.0].ty = ty.clone();
        self.const_infos[cid.0].const_val = const_val.clone();

        HirConst {
            id: cid,
            vis: decl.vis,
            name: decl.name.name.clone(),
            ty,
            value: final_ty,
            const_val,
            span: decl.span,
        }
    }

    fn resolve_fn_signature(&mut self, fid: FnId, decl: &FnDecl) {
        let mut seen: HashMap<String, Span> = HashMap::new();
        let mut params = Vec::with_capacity(decl.params.len());

        for p in &decl.params {
            if p.name.name != "_" {
                if let Some(&prev_span) = seen.get(&p.name.name) {
                    self.errors.push(
                        SemaError::new(
                            format!("duplicate parameter `{}`", p.name.name),
                            p.name.span,
                        )
                        .with_secondary(prev_span, "first declared here")
                        .with_fix("rename one of the parameters"),
                    );
                } else {
                    seen.insert(p.name.name.clone(), p.name.span);
                }
            }
            let ty = self.resolve_type(&p.ty);
            params.push(ParamSig {
                mutable: p.mutable,
                name: p.name.name.clone(),
                ty,
                span: p.span,
            });
        }

        let return_type = match &decl.return_type {
            Some(rt) => self.resolve_type(rt),
            None => Type::Void,
        };

        self.fn_sigs[fid.0].params = params;
        self.fn_sigs[fid.0].return_type = return_type;
    }

    fn check_main_signature(&mut self, fid: FnId, decl: &FnDecl) {
        let sig = self.fn_sigs[fid.0].clone();
        let valid_params = sig.params.is_empty()
            || (sig.params.len() == 1
                && !sig.params[0].mutable
                && (sig.params[0].ty == Type::Env || sig.params[0].ty.is_error()));

        if !valid_params {
            self.errors.push(
                SemaError::new("invalid parameters for `main`", decl.name.span)
                    .with_fix("write `fn main(env: Env)` or `fn main()`"),
            );
        }

        if !matches!(
            sig.return_type,
            Type::Void | Type::Int(IntKind::Int) | Type::Error
        ) {
            self.errors.push(
                SemaError::new(
                    format!(
                        "`main` cannot return `{}`",
                        self.type_name(&sig.return_type)
                    ),
                    decl.return_type
                        .as_ref()
                        .map_or(decl.name.span, |t| t.span),
                )
                .with_fix("remove the return type or return `int`"),
            );
        }
    }

    // ---- Pass 3: Function bodies, statements, expressions -----------------

    fn check_fn_body(&mut self, fid: FnId, decl: &FnDecl) -> HirFn {
        let sig = self.fn_sigs[fid.0].clone();
        let mut ctx = FnContext::new(sig.owner, sig.receiver, sig.return_type.clone());

        let mut hir_params = Vec::with_capacity(sig.params.len());
        for p in &sig.params {
            let local_id = ctx.declare(p.name.clone(), p.mutable, p.ty.clone(), p.span);
            hir_params.push(HirParam {
                local_id,
                mutable: p.mutable,
                name: p.name.clone(),
                ty: p.ty.clone(),
                span: p.span,
            });
        }

        let body = self.check_block(&decl.body, &mut ctx, false);

        if !matches!(sig.return_type, Type::Void | Type::Error) && !block_always_returns(&body) {
            let ret_name = self.type_name(&sig.return_type);
            self.errors.push(
                SemaError::new(
                    format!(
                        "not all paths in `{}` return a value of type `{ret_name}`",
                        sig.name
                    ),
                    decl.name.span,
                )
                .with_fix(format!("add a `return` statement returning `{ret_name}`")),
            );
        }

        HirFn {
            id: fid,
            vis: sig.vis,
            owner: sig.owner,
            name: sig.name,
            receiver: sig.receiver,
            params: hir_params,
            return_type: sig.return_type,
            locals: ctx.locals,
            body,
            span: decl.span,
        }
    }

    fn check_block(&mut self, block: &Block, ctx: &mut FnContext, new_scope: bool) -> HirBlock {
        if new_scope {
            ctx.push_scope();
        }
        let mut stmts = Vec::with_capacity(block.stmts.len());
        for stmt in &block.stmts {
            stmts.push(self.check_stmt(stmt, ctx));
        }
        if new_scope {
            ctx.pop_scope();
        }
        HirBlock {
            stmts,
            span: block.span,
        }
    }

    fn check_stmt(&mut self, stmt: &Stmt, ctx: &mut FnContext) -> HirStmt {
        let kind = match &stmt.kind {
            StmtKind::LocalDecl {
                mutable,
                name,
                value,
            } => {
                if name.name != "_"
                    && let Some(prev_id) = ctx.lookup_current_scope(&name.name)
                {
                    let prev_span = ctx.locals[prev_id.0].span;
                    self.errors.push(
                        SemaError::new(
                            format!("variable `{}` is already declared in this scope", name.name),
                            name.span,
                        )
                        .with_secondary(prev_span, "first declared here")
                        .with_fix(format!(
                            "reassign with `{} = ...` or choose a different name",
                            name.name
                        )),
                    );
                }

                let hir_val = self.check_expr(value, None, ctx);
                let ty = if hir_val.ty == Type::Void {
                    if name.name != "_" {
                        self.errors.push(
                            SemaError::new(
                                format!("cannot assign void expression to `{}`", name.name),
                                value.span,
                            )
                            .with_fix("call the function as a statement without `:=`"),
                        );
                    }
                    Type::Error
                } else {
                    hir_val.ty.clone()
                };

                let local = ctx.declare(name.name.clone(), *mutable, ty, name.span);
                HirStmtKind::LocalDecl {
                    local,
                    mutable: *mutable,
                    value: hir_val,
                }
            }
            StmtKind::Assign { target, op, value } => {
                let hir_target = self.check_expr(target, None, ctx);
                if !hir_target.ty.is_error()
                    && let Err(err) = self.check_place_mutability(&hir_target, ctx)
                {
                    self.errors.push(*err);
                }

                let target_ty = hir_target.ty.clone();
                let hir_val = match op {
                    AssignOp::Assign => {
                        let v = self.check_expr(value, Some(&target_ty), ctx);
                        self.coerce_or_error(v, &target_ty)
                    }
                    AssignOp::ShlAssign | AssignOp::ShrAssign => {
                        if !target_ty.is_error() && target_ty.as_int().is_none() {
                            self.errors.push(SemaError::new(
                                format!(
                                    "compound shift assignment requires an integer target, found `{}`",
                                    self.type_name(&target_ty)
                                ),
                                target.span,
                            ));
                        }
                        let rhs = self.check_expr(value, None, ctx);
                        if !rhs.ty.is_error() {
                            if rhs.ty.as_int().is_none() {
                                self.errors.push(SemaError::new(
                                    format!(
                                        "shift amount must be an integer, found `{}`",
                                        self.type_name(&rhs.ty)
                                    ),
                                    value.span,
                                ));
                            } else if let Some(target_k) = target_ty.as_int() {
                                self.check_const_shift_count(target_k, &rhs);
                            }
                        }
                        rhs
                    }
                    AssignOp::AddAssign
                    | AssignOp::SubAssign
                    | AssignOp::MulAssign
                    | AssignOp::DivAssign
                    | AssignOp::RemAssign
                    | AssignOp::BitAndAssign
                    | AssignOp::BitOrAssign
                    | AssignOp::BitXorAssign => {
                        if !target_ty.is_error() && target_ty.as_int().is_none() {
                            self.errors.push(SemaError::new(
                                format!(
                                    "compound assignment requires an integer target, found `{}`",
                                    self.type_name(&target_ty)
                                ),
                                target.span,
                            ));
                            self.check_expr(value, None, ctx)
                        } else {
                            let v = self.check_expr(value, Some(&target_ty), ctx);
                            let coerced = self.coerce_or_error(v, &target_ty);
                            if matches!(op, AssignOp::DivAssign | AssignOp::RemAssign)
                                && self.eval_hir_const_int(&coerced) == Some(0)
                            {
                                let msg = if matches!(op, AssignOp::DivAssign) {
                                    "division by zero"
                                } else {
                                    "remainder by zero"
                                };
                                self.errors.push(
                                    SemaError::new(msg, value.span)
                                        .with_fix("ensure the divisor is non-zero"),
                                );
                            }
                            coerced
                        }
                    }
                };

                HirStmtKind::Assign {
                    target: hir_target,
                    op: *op,
                    value: hir_val,
                }
            }
            StmtKind::If(if_stmt) => self.check_if_stmt(if_stmt, ctx),
            StmtKind::For(for_stmt) => self.check_for_stmt(for_stmt, ctx),
            StmtKind::Return(opt_expr) => {
                let expected_ret = ctx.return_type.clone();
                match (opt_expr, &expected_ret) {
                    (None, Type::Void | Type::Error) => HirStmtKind::Return(None),
                    (None, _) => {
                        let ty_name = self.type_name(&expected_ret);
                        self.errors.push(
                            SemaError::new(
                                format!("missing return value of type `{ty_name}`"),
                                stmt.span,
                            )
                            .with_fix(format!("write `return <expr>` of type `{ty_name}`")),
                        );
                        HirStmtKind::Return(None)
                    }
                    (Some(expr), Type::Void) => {
                        let hir_e = self.check_expr(expr, None, ctx);
                        let found_name = self.type_name(&hir_e.ty);
                        self.errors.push(
                            SemaError::new(
                                "cannot return a value from a function with no return type",
                                expr.span,
                            )
                            .with_fix(format!(
                                "remove the return value or add `-> {found_name}` to the function signature"
                            )),
                        );
                        HirStmtKind::Return(Some(hir_e))
                    }
                    (Some(expr), _) => {
                        let hir_e = self.check_expr(expr, Some(&expected_ret), ctx);
                        let coerced = self.coerce_or_error(hir_e, &expected_ret);
                        HirStmtKind::Return(Some(coerced))
                    }
                }
            }
            StmtKind::Break => {
                if ctx.loop_depth == 0 {
                    self.errors.push(
                        SemaError::new("`break` can only be used inside a `for` loop", stmt.span)
                            .with_fix("remove `break` or move it inside a `for` loop"),
                    );
                }
                HirStmtKind::Break
            }
            StmtKind::Continue => {
                if ctx.loop_depth == 0 {
                    self.errors.push(
                        SemaError::new(
                            "`continue` can only be used inside a `for` loop",
                            stmt.span,
                        )
                        .with_fix("remove `continue` or move it inside a `for` loop"),
                    );
                }
                HirStmtKind::Continue
            }
            StmtKind::Expr(expr) => {
                let hir_e = self.check_expr(expr, None, ctx);
                if !matches!(
                    hir_e.kind,
                    HirExprKind::Call { .. }
                        | HirExprKind::MethodCall { .. }
                        | HirExprKind::Error
                ) {
                    let expr_text = self.slice(expr.span).to_string();
                    self.errors.push(
                        SemaError::new(
                            "unused expression value; only calls and assignments may stand alone",
                            expr.span,
                        )
                        .with_fix(format!("bind it with `_ := {expr_text}` or remove it")),
                    );
                }
                HirStmtKind::Expr(hir_e)
            }
        };

        HirStmt {
            kind,
            span: stmt.span,
        }
    }

    fn check_if_stmt(&mut self, if_stmt: &IfStmt, ctx: &mut FnContext) -> HirStmtKind {
        let mut branches = Vec::with_capacity(if_stmt.branches.len());
        for br in &if_stmt.branches {
            let cond = self.check_bool_condition(&br.cond, "if", ctx);
            let body = self.check_block(&br.body, ctx, true);
            branches.push(HirIfBranch {
                cond,
                body,
                span: br.span,
            });
        }
        let else_block = if_stmt
            .else_block
            .as_ref()
            .map(|b| self.check_block(b, ctx, true));
        HirStmtKind::If {
            branches,
            else_block,
        }
    }

    fn check_bool_condition(&mut self, cond: &Expr, kw: &str, ctx: &mut FnContext) -> HirExpr {
        let hir_cond = self.check_expr(cond, Some(&Type::Bool), ctx);
        if !hir_cond.ty.is_error() && hir_cond.ty != Type::Bool {
            let cond_text = self.slice(cond.span).to_string();
            let found = self.type_name(&hir_cond.ty);
            let fix = if hir_cond.ty.as_int().is_some() {
                format!("write `{kw} {cond_text} != 0`")
            } else {
                format!("use a `bool` expression as the `{kw}` condition")
            };
            self.errors.push(
                SemaError::new(
                    format!("`{kw}` condition must be `bool`, found `{found}`"),
                    cond.span,
                )
                .with_fix(fix),
            );
        }
        hir_cond
    }

    fn check_for_stmt(
        &mut self,
        for_stmt: &proto_syntax::ast::ForStmt,
        ctx: &mut FnContext,
    ) -> HirStmtKind {
        match &for_stmt.kind {
            ForKind::Infinite => {
                ctx.loop_depth += 1;
                let body = self.check_block(&for_stmt.body, ctx, true);
                ctx.loop_depth -= 1;
                HirStmtKind::For {
                    kind: HirForKind::Infinite,
                    body,
                }
            }
            ForKind::While(cond) => {
                let hir_cond = self.check_bool_condition(cond, "for", ctx);
                ctx.loop_depth += 1;
                let body = self.check_block(&for_stmt.body, ctx, true);
                ctx.loop_depth -= 1;
                HirStmtKind::For {
                    kind: HirForKind::While(hir_cond),
                    body,
                }
            }
            ForKind::ForIn {
                mutable,
                binding,
                iter,
            } => {
                if let ExprKind::Range {
                    start,
                    end,
                    inclusive,
                } = &iter.kind
                {
                    if *mutable {
                        self.errors.push(
                            SemaError::new(
                                "cannot use `mut` on a range loop variable",
                                binding.span,
                            )
                            .with_fix(format!("write `for {} in ...`", binding.name)),
                        );
                    }
                    let (Some(start_e), Some(end_e)) = (start.as_deref(), end.as_deref()) else {
                        self.errors.push(
                            SemaError::new(
                                "range in `for` loop must have both a start and an end",
                                iter.span,
                            )
                            .with_fix("write `start..end` or `start..=end`"),
                        );
                        ctx.push_scope();
                        let local = ctx.declare(binding.name.clone(), false, Type::Error, binding.span);
                        ctx.loop_depth += 1;
                        let body = self.check_block(&for_stmt.body, ctx, false);
                        ctx.loop_depth -= 1;
                        ctx.pop_scope();
                        return HirStmtKind::For {
                            kind: HirForKind::ForRange {
                                binding: local,
                                start: hir_error(iter.span),
                                end: hir_error(iter.span),
                                inclusive: *inclusive,
                            },
                            body,
                        };
                    };

                    let (hir_start, hir_end, elem_ty) =
                        self.check_int_pair(start_e, end_e, None, "range", ctx);
                    ctx.push_scope();
                    let local = ctx.declare(binding.name.clone(), false, elem_ty, binding.span);
                    ctx.loop_depth += 1;
                    let body = self.check_block(&for_stmt.body, ctx, false);
                    ctx.loop_depth -= 1;
                    ctx.pop_scope();
                    HirStmtKind::For {
                        kind: HirForKind::ForRange {
                            binding: local,
                            start: hir_start,
                            end: hir_end,
                            inclusive: *inclusive,
                        },
                        body,
                    }
                } else {
                    let hir_iter = self.check_expr(iter, None, ctx);
                    let elem_ty = match &hir_iter.ty {
                        Type::Array { elem, .. } | Type::View(elem) => (**elem).clone(),
                        Type::Error => Type::Error,
                        other => {
                            let ty_name = self.type_name(other);
                            self.errors.push(
                                SemaError::new(
                                    format!("cannot iterate over value of type `{ty_name}`"),
                                    iter.span,
                                )
                                .with_fix("iterate over a range `a..b`, array `[N]T`, or view `[]T`"),
                            );
                            Type::Error
                        }
                    };

                    if *mutable
                        && !hir_iter.ty.is_error()
                        && let Err(err) = self.check_place_mutability(&hir_iter, ctx)
                    {
                        self.errors.push(*err);
                    }

                    ctx.push_scope();
                    let local =
                        ctx.declare(binding.name.clone(), *mutable, elem_ty, binding.span);
                    ctx.loop_depth += 1;
                    let body = self.check_block(&for_stmt.body, ctx, false);
                    ctx.loop_depth -= 1;
                    ctx.pop_scope();
                    HirStmtKind::For {
                        kind: HirForKind::ForEach {
                            binding: local,
                            mutable: *mutable,
                            iter: hir_iter,
                        },
                        body,
                    }
                }
            }
        }
    }

    // ---- Expression checking (bidirectional) ------------------------------

    fn check_expr(
        &mut self,
        expr: &Expr,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        match &expr.kind {
            ExprKind::IntLit(v) => self.check_int_lit(*v, false, expr.span, expected),
            ExprKind::BoolLit(b) => HirExpr {
                kind: HirExprKind::BoolLit(*b),
                ty: Type::Bool,
                span: expr.span,
            },
            ExprKind::StringLit(s) => HirExpr {
                kind: HirExprKind::StringLit(s.clone()),
                ty: Type::String,
                span: expr.span,
            },
            ExprKind::StringInterp(parts) => {
                let mut hir_parts = Vec::with_capacity(parts.len());
                for part in parts {
                    match part {
                        StringPart::Literal(s) => hir_parts.push(HirStringPart::Literal(s.clone())),
                        StringPart::Expr(inner) => {
                            let hir_e = self.check_expr(inner, None, ctx);
                            if !hir_e.ty.is_error() && !hir_e.ty.is_printable() {
                                let ty_name = self.type_name(&hir_e.ty);
                                self.errors.push(
                                    SemaError::new(
                                        format!("cannot interpolate value of type `{ty_name}` in string"),
                                        inner.span,
                                    )
                                    .with_fix("interpolate an integer, `bool`, or `string` value"),
                                );
                            }
                            hir_parts.push(HirStringPart::Expr(hir_e));
                        }
                    }
                }
                HirExpr {
                    kind: HirExprKind::StringInterp(hir_parts),
                    ty: Type::String,
                    span: expr.span,
                }
            }
            ExprKind::Ident(ident) => self.check_ident_expr(ident, ctx),
            ExprKind::SelfExpr => {
                if let (Some(owner), Some(_)) = (ctx.owner, ctx.receiver) {
                    HirExpr {
                        kind: HirExprKind::SelfRef,
                        ty: Type::Struct(owner),
                        span: expr.span,
                    }
                } else {
                    self.errors.push(
                        SemaError::new(
                            "`self` is only available inside methods with a `self` receiver",
                            expr.span,
                        )
                        .with_fix("add `self` or `mut self` as the first parameter of this method"),
                    );
                    hir_error(expr.span)
                }
            }
            ExprKind::Group(inner) => self.check_expr(inner, expected, ctx),
            ExprKind::Unary { op, expr: inner } => {
                // Handle negated integer literals directly so `-128` fits in `i8`
                // and `-9223372036854775808` fits in `i64`/`int`.
                if *op == UnaryOp::Neg
                    && let ExprKind::IntLit(mag) = inner.kind
                {
                    return self.check_int_lit(mag, true, expr.span, expected);
                }

                let hir_inner = match op {
                    UnaryOp::Neg => self.check_expr(inner, expected, ctx),
                    UnaryOp::Not => self.check_expr(inner, Some(&Type::Bool), ctx),
                    UnaryOp::BitNot => self.check_expr(inner, expected, ctx),
                };

                if hir_inner.ty.is_error() {
                    return hir_error(expr.span);
                }

                match op {
                    UnaryOp::Neg => match hir_inner.ty.as_int() {
                        Some(k) if k.is_signed() => {
                            if let Some(v) = self.eval_hir_const_int(&hir_inner)
                                && !v.checked_neg().is_some_and(|n| k.fits_i128(n))
                            {
                                self.report_const_overflow(k, expr.span);
                                return hir_error(expr.span);
                            }
                            HirExpr {
                                ty: Type::Int(k),
                                kind: HirExprKind::Unary {
                                    op: UnaryOp::Neg,
                                    expr: Box::new(hir_inner),
                                },
                                span: expr.span,
                            }
                        }
                        Some(k) => {
                            self.errors.push(
                                SemaError::new(
                                    format!("cannot negate unsigned integer type `{}`", k.name()),
                                    expr.span,
                                )
                                .with_fix("convert to a signed integer type first, e.g. `int(...)`"),
                            );
                            hir_error(expr.span)
                        }
                        None => {
                            let found = self.type_name(&hir_inner.ty);
                            self.errors.push(SemaError::new(
                                format!("cannot apply unary `-` to `{found}`"),
                                expr.span,
                            ));
                            hir_error(expr.span)
                        }
                    },
                    UnaryOp::Not => {
                        if hir_inner.ty == Type::Bool {
                            HirExpr {
                                kind: HirExprKind::Unary {
                                    op: UnaryOp::Not,
                                    expr: Box::new(hir_inner),
                                },
                                ty: Type::Bool,
                                span: expr.span,
                            }
                        } else {
                            let inner_text = self.slice(inner.span).to_string();
                            let found = self.type_name(&hir_inner.ty);
                            let fix = if hir_inner.ty.as_int().is_some() {
                                format!(
                                    "write `{inner_text} == 0` for boolean check, or `~{inner_text}` for bitwise NOT"
                                )
                            } else {
                                "unary `!` requires a `bool` operand".to_string()
                            };
                            self.errors.push(
                                SemaError::new(
                                    format!("unary `!` requires `bool`, found `{found}`"),
                                    expr.span,
                                )
                                .with_fix(fix),
                            );
                            hir_error(expr.span)
                        }
                    }
                    UnaryOp::BitNot => {
                        if let Some(k) = hir_inner.ty.as_int() {
                            HirExpr {
                                kind: HirExprKind::Unary {
                                    op: UnaryOp::BitNot,
                                    expr: Box::new(hir_inner),
                                },
                                ty: Type::Int(k),
                                span: expr.span,
                            }
                        } else {
                            let inner_text = self.slice(inner.span).to_string();
                            let found = self.type_name(&hir_inner.ty);
                            let fix = if hir_inner.ty == Type::Bool {
                                format!("write `!{inner_text}` for boolean NOT")
                            } else {
                                "bitwise `~` requires an integer operand".to_string()
                            };
                            self.errors.push(
                                SemaError::new(
                                    format!("bitwise `~` requires an integer, found `{found}`"),
                                    expr.span,
                                )
                                .with_fix(fix),
                            );
                            hir_error(expr.span)
                        }
                    }
                }
            }
            ExprKind::Binary { op, lhs, rhs } => {
                self.check_binary_expr(*op, lhs, rhs, expr.span, expected, ctx)
            }
            ExprKind::Range { .. } => {
                self.errors.push(
                    SemaError::new(
                        "ranges can only be used in `for ... in` loops or slice indexing `a[lo..hi]`",
                        expr.span,
                    )
                    .with_fix("use this range inside `for i in ...` or `arr[...]`"),
                );
                hir_error(expr.span)
            }
            ExprKind::Call { callee, args } => self.check_call_expr(callee, args, expr.span, ctx),
            ExprKind::MethodCall {
                receiver,
                method,
                args,
            } => self.check_method_call(receiver, method, args, expr.span, ctx),
            ExprKind::Field { object, field } => {
                self.check_field_expr(object, field, expr.span, ctx)
            }
            ExprKind::Index { object, index } => {
                self.check_index_or_slice_expr(object, index, expr.span, ctx)
            }
            ExprKind::ArrayLit(elems) => self.check_array_lit(elems, expr.span, expected, ctx),
            ExprKind::StructLit { ty, fields } => {
                self.check_struct_or_array_zero_lit(ty, fields, expr.span, ctx)
            }
        }
    }

    fn check_int_lit(
        &mut self,
        mag: u128,
        negative: bool,
        span: Span,
        expected: Option<&Type>,
    ) -> HirExpr {
        let target = expected.and_then(Type::as_int).unwrap_or(IntKind::Int);

        if negative {
            if !target.is_signed() {
                self.errors.push(
                    SemaError::new(
                        format!(
                            "cannot use negative literal `-{mag}` with unsigned type `{}`",
                            target.name()
                        ),
                        span,
                    )
                    .with_fix("use a signed integer type or a non-negative value"),
                );
                return hir_error(span);
            }
            if !target.fits_negative(mag) {
                let mut err = SemaError::new(
                    format!(
                        "integer literal `-{mag}` does not fit in `{}` ({})",
                        target.name(),
                        target.range_desc()
                    ),
                    span,
                );
                if target == IntKind::Int {
                    err = err
                        .with_note("`int` is only guaranteed to be 32 bits")
                        .with_fix(format!("use `i64`, e.g. `i64(-{mag})`"));
                } else {
                    err = err.with_fix("use a wider signed integer type");
                }
                self.errors.push(err);
                return hir_error(span);
            }
            let signed_val = -(i128::try_from(mag).unwrap_or(0));
            HirExpr {
                kind: HirExprKind::IntLit(signed_val),
                ty: Type::Int(target),
                span,
            }
        } else {
            if !target.fits_non_negative(mag) {
                let mut err = SemaError::new(
                    format!(
                        "integer literal `{mag}` does not fit in `{}` ({})",
                        target.name(),
                        target.range_desc()
                    ),
                    span,
                );
                if target == IntKind::Int {
                    err = err
                        .with_note("`int` is only guaranteed to be 32 bits")
                        .with_fix(format!("use `i64`, e.g. `i64({mag})`"));
                } else {
                    err = err.with_fix("use a wider integer type");
                }
                self.errors.push(err);
                return hir_error(span);
            }
            let val = i128::try_from(mag).unwrap_or(0);
            HirExpr {
                kind: HirExprKind::IntLit(val),
                ty: Type::Int(target),
                span,
            }
        }
    }

    fn check_ident_expr(
        &mut self,
        ident: &proto_syntax::ast::Ident,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if ident.name == "_" {
            self.errors.push(
                SemaError::new("`_` is a discard binding and cannot be read", ident.span)
                    .with_fix("give the variable a name instead of `_`"),
            );
            return hir_error(ident.span);
        }
        if let Some(lid) = ctx.lookup(&ident.name) {
            let ty = ctx.locals[lid.0].ty.clone();
            return HirExpr {
                kind: HirExprKind::Local(lid),
                ty,
                span: ident.span,
            };
        }
        if let Some(&cid) = self.const_map.get(&ident.name) {
            let ty = self.const_infos[cid.0].ty.clone();
            return HirExpr {
                kind: HirExprKind::Const(cid),
                ty,
                span: ident.span,
            };
        }
        if self.fn_map.contains_key(&ident.name) {
            self.errors.push(
                SemaError::new(
                    format!("`{}` is a function, not a value", ident.name),
                    ident.span,
                )
                .with_fix(format!("call it with `{}(...)`", ident.name)),
            );
            return hir_error(ident.span);
        }
        if self.struct_map.contains_key(&ident.name) || is_builtin_type_name(&ident.name) {
            self.errors.push(
                SemaError::new(
                    format!("`{}` is a type, not a value", ident.name),
                    ident.span,
                )
                .with_fix(format!("construct a value with `{}{{...}}`", ident.name)),
            );
            return hir_error(ident.span);
        }

        self.errors.push(
            SemaError::new(format!("undefined variable `{}`", ident.name), ident.span)
                .with_fix(format!("declare `{}` with `{} := ...`", ident.name, ident.name)),
        );
        hir_error(ident.span)
    }

    fn check_binary_expr(
        &mut self,
        op: BinaryOp,
        lhs: &Expr,
        rhs: &Expr,
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        match op {
            BinaryOp::And | BinaryOp::Or => {
                let h_lhs = self.check_expr(lhs, Some(&Type::Bool), ctx);
                let h_rhs = self.check_expr(rhs, Some(&Type::Bool), ctx);
                if !h_lhs.ty.is_error() && h_lhs.ty != Type::Bool {
                    let found = self.type_name(&h_lhs.ty);
                    self.errors.push(
                        SemaError::new(
                            format!("operator `{}` requires `bool`, found `{found}`", op.as_str()),
                            lhs.span,
                        )
                        .with_fix("use a `bool` expression"),
                    );
                }
                if !h_rhs.ty.is_error() && h_rhs.ty != Type::Bool {
                    let found = self.type_name(&h_rhs.ty);
                    self.errors.push(
                        SemaError::new(
                            format!("operator `{}` requires `bool`, found `{found}`", op.as_str()),
                            rhs.span,
                        )
                        .with_fix("use a `bool` expression"),
                    );
                }
                HirExpr {
                    kind: HirExprKind::Binary {
                        op,
                        lhs: Box::new(h_lhs),
                        rhs: Box::new(h_rhs),
                    },
                    ty: Type::Bool,
                    span,
                }
            }
            BinaryOp::Shl | BinaryOp::Shr => {
                let hint = expected.and_then(Type::as_int);
                let mut h_lhs = self.check_expr(lhs, hint.map(Type::Int).as_ref(), ctx);
                let h_rhs = self.check_expr(rhs, None, ctx);

                if h_lhs.ty.is_error() || h_rhs.ty.is_error() {
                    return hir_error(span);
                }
                let Some(lhs_k) = h_lhs.ty.as_int() else {
                    let found = self.type_name(&h_lhs.ty);
                    self.errors.push(SemaError::new(
                        format!(
                            "shift operator `{}` requires an integer left operand, found `{found}`",
                            op.as_str()
                        ),
                        lhs.span,
                    ));
                    return hir_error(span);
                };
                if h_rhs.ty.as_int().is_none() {
                    let found = self.type_name(&h_rhs.ty);
                    self.errors.push(SemaError::new(
                        format!(
                            "shift amount must be an integer, found `{found}`"
                        ),
                        rhs.span,
                    ));
                    return hir_error(span);
                }

                // Destination-directed widening before shifting:
                // e.g. `self.hold |= input[pos] << count` widens `u8` to `u32` before `<<`.
                let result_k = if let Some(dst) = hint
                    && lhs_k != dst
                    && lhs_k.can_widen_to(dst)
                {
                    h_lhs = wrap_widen(h_lhs, lhs_k, dst);
                    dst
                } else {
                    lhs_k
                };

                if !self.check_const_shift_count(result_k, &h_rhs) {
                    return hir_error(span);
                }
                if op == BinaryOp::Shl
                    && !result_k.is_wrapping()
                    && let (Some(a), Some(shift)) = (
                        self.eval_hir_const_int(&h_lhs),
                        self.eval_hir_const_int(&h_rhs),
                    )
                    && let Ok(sh) = u32::try_from(shift)
                    && !a.checked_shl(sh).is_some_and(|v| result_k.fits_i128(v))
                {
                    self.report_const_overflow(result_k, span);
                    return hir_error(span);
                }

                HirExpr {
                    kind: HirExprKind::Binary {
                        op,
                        lhs: Box::new(h_lhs),
                        rhs: Box::new(h_rhs),
                    },
                    ty: Type::Int(result_k),
                    span,
                }
            }
            BinaryOp::Add
            | BinaryOp::Sub
            | BinaryOp::Mul
            | BinaryOp::Div
            | BinaryOp::Rem
            | BinaryOp::BitAnd
            | BinaryOp::BitOr
            | BinaryOp::BitXor => {
                let hint = expected.and_then(Type::as_int);
                let (h_lhs, h_rhs, res_ty) =
                    self.check_int_pair(lhs, rhs, hint, op.as_str(), ctx);
                if res_ty.is_error() {
                    return hir_error(span);
                }

                if matches!(op, BinaryOp::Div | BinaryOp::Rem)
                    && self.eval_hir_const_int(&h_rhs) == Some(0)
                {
                    let msg = if op == BinaryOp::Div {
                        "division by zero"
                    } else {
                        "remainder by zero"
                    };
                    self.errors.push(
                        SemaError::new(msg, rhs.span)
                            .with_fix("ensure the divisor is non-zero"),
                    );
                    return hir_error(span);
                }

                if let Some(res_k) = res_ty.as_int()
                    && !res_k.is_wrapping()
                    && matches!(
                        op,
                        BinaryOp::Add
                            | BinaryOp::Sub
                            | BinaryOp::Mul
                            | BinaryOp::Div
                            | BinaryOp::Rem
                    )
                    && let (Some(a), Some(b)) = (
                        self.eval_hir_const_int(&h_lhs),
                        self.eval_hir_const_int(&h_rhs),
                    )
                {
                    let folded = match op {
                        BinaryOp::Add => a.checked_add(b),
                        BinaryOp::Sub => a.checked_sub(b),
                        BinaryOp::Mul => a.checked_mul(b),
                        BinaryOp::Div => a.checked_div(b),
                        BinaryOp::Rem => a.checked_rem(b),
                        _ => None,
                    };
                    if !folded.is_some_and(|v| res_k.fits_i128(v)) {
                        self.report_const_overflow(res_k, span);
                        return hir_error(span);
                    }
                }

                HirExpr {
                    kind: HirExprKind::Binary {
                        op,
                        lhs: Box::new(h_lhs),
                        rhs: Box::new(h_rhs),
                    },
                    ty: res_ty,
                    span,
                }
            }
            BinaryOp::Lt | BinaryOp::LtEq | BinaryOp::Gt | BinaryOp::GtEq => {
                let (h_lhs, h_rhs, res_ty) =
                    self.check_int_pair(lhs, rhs, None, op.as_str(), ctx);
                if res_ty.is_error() {
                    return hir_error(span);
                }
                HirExpr {
                    kind: HirExprKind::Binary {
                        op,
                        lhs: Box::new(h_lhs),
                        rhs: Box::new(h_rhs),
                    },
                    ty: Type::Bool,
                    span,
                }
            }
            BinaryOp::Eq | BinaryOp::NotEq => {
                let lhs_untyped = is_untyped_int_expr(lhs);
                let rhs_untyped = is_untyped_int_expr(rhs);

                let (mut h_lhs, mut h_rhs) = if lhs_untyped && !rhs_untyped {
                    let r = self.check_expr(rhs, None, ctx);
                    let l = if let Some(k) = r.ty.as_int()
                        && literal_fits_kind(lhs, k)
                    {
                        self.check_expr(lhs, Some(&Type::Int(k)), ctx)
                    } else {
                        self.check_expr(lhs, None, ctx)
                    };
                    (l, r)
                } else if rhs_untyped && !lhs_untyped {
                    let l = self.check_expr(lhs, None, ctx);
                    let r = if let Some(k) = l.ty.as_int()
                        && literal_fits_kind(rhs, k)
                    {
                        self.check_expr(rhs, Some(&Type::Int(k)), ctx)
                    } else {
                        self.check_expr(rhs, None, ctx)
                    };
                    (l, r)
                } else {
                    (
                        self.check_expr(lhs, None, ctx),
                        self.check_expr(rhs, None, ctx),
                    )
                };

                if h_lhs.ty.is_error() || h_rhs.ty.is_error() {
                    return hir_error(span);
                }

                if let (Some(lk), Some(rk)) = (h_lhs.ty.as_int(), h_rhs.ty.as_int()) {
                    if let Some(common) = IntKind::common_widened(lk, rk) {
                        if lk != common {
                            h_lhs = wrap_widen(h_lhs, lk, common);
                        }
                        if rk != common {
                            h_rhs = wrap_widen(h_rhs, rk, common);
                        }
                    } else {
                        self.errors.push(
                            SemaError::new(
                                format!(
                                    "cannot compare `{}` and `{}` with `{}`",
                                    lk.name(),
                                    rk.name(),
                                    op.as_str()
                                ),
                                span,
                            )
                            .with_fix(format!(
                                "convert one side explicitly, e.g. `{}(...)`",
                                lk.name()
                            )),
                        );
                        return hir_error(span);
                    }
                } else if h_lhs.ty != h_rhs.ty {
                    let lt = self.type_name(&h_lhs.ty);
                    let rt = self.type_name(&h_rhs.ty);
                    self.errors.push(SemaError::new(
                        format!("cannot compare `{lt}` and `{rt}` with `{}`", op.as_str()),
                        span,
                    ));
                    return hir_error(span);
                } else if h_lhs.ty.is_capability() || h_lhs.ty == Type::Void {
                    let lt = self.type_name(&h_lhs.ty);
                    self.errors.push(SemaError::new(
                        format!("cannot compare values of type `{lt}`"),
                        span,
                    ));
                    return hir_error(span);
                }

                HirExpr {
                    kind: HirExprKind::Binary {
                        op,
                        lhs: Box::new(h_lhs),
                        rhs: Box::new(h_rhs),
                    },
                    ty: Type::Bool,
                    span,
                }
            }
        }
    }

    /// Type-checks two integer operands, applying untyped literal adoption and
    /// destination-directed widening when `hint` is provided.
    fn check_int_pair(
        &mut self,
        lhs: &Expr,
        rhs: &Expr,
        hint: Option<IntKind>,
        op_desc: &str,
        ctx: &mut FnContext,
    ) -> (HirExpr, HirExpr, Type) {
        let lhs_untyped = is_untyped_int_expr(lhs);
        let rhs_untyped = is_untyped_int_expr(rhs);
        let hint_ty = hint.map(Type::Int);

        let (mut h_lhs, mut h_rhs) = if lhs_untyped && rhs_untyped {
            let l = self.check_expr(lhs, hint_ty.as_ref(), ctx);
            let r = self.check_expr(rhs, hint_ty.as_ref(), ctx);
            (l, r)
        } else if lhs_untyped {
            let r = self.check_expr(rhs, hint_ty.as_ref(), ctx);
            let target_k = choose_literal_target(lhs, r.ty.as_int(), hint);
            let l = self.check_expr(lhs, target_k.map(Type::Int).as_ref(), ctx);
            (l, r)
        } else if rhs_untyped {
            let l = self.check_expr(lhs, hint_ty.as_ref(), ctx);
            let target_k = choose_literal_target(rhs, l.ty.as_int(), hint);
            let r = self.check_expr(rhs, target_k.map(Type::Int).as_ref(), ctx);
            (l, r)
        } else {
            let l = self.check_expr(lhs, hint_ty.as_ref(), ctx);
            let r = self.check_expr(rhs, hint_ty.as_ref(), ctx);
            (l, r)
        };

        if h_lhs.ty.is_error() || h_rhs.ty.is_error() {
            return (h_lhs, h_rhs, Type::Error);
        }

        let Some(lk) = h_lhs.ty.as_int() else {
            let found = self.type_name(&h_lhs.ty);
            self.errors.push(SemaError::new(
                format!("`{op_desc}` requires integer operands, found `{found}`"),
                lhs.span,
            ));
            return (h_lhs, h_rhs, Type::Error);
        };
        let Some(rk) = h_rhs.ty.as_int() else {
            let found = self.type_name(&h_rhs.ty);
            self.errors.push(SemaError::new(
                format!("`{op_desc}` requires integer operands, found `{found}`"),
                rhs.span,
            ));
            return (h_lhs, h_rhs, Type::Error);
        };

        // Destination-directed widening: if both sides widen losslessly into `hint`, widen both.
        let target = if let Some(dst) = hint
            && lk.can_widen_to(dst)
            && rk.can_widen_to(dst)
        {
            dst
        } else if let Some(common) = IntKind::common_widened(lk, rk) {
            common
        } else {
            self.errors.push(
                SemaError::new(
                    format!(
                        "cannot combine `{}` and `{}` with `{op_desc}`",
                        lk.name(),
                        rk.name()
                    ),
                    lhs.span.merge(rhs.span),
                )
                .with_fix(format!(
                    "convert one operand explicitly, e.g. `{}(...)`",
                    lk.name()
                )),
            );
            return (h_lhs, h_rhs, Type::Error);
        };

        if lk != target {
            h_lhs = wrap_widen(h_lhs, lk, target);
        }
        if rk != target {
            h_rhs = wrap_widen(h_rhs, rk, target);
        }

        (h_lhs, h_rhs, Type::Int(target))
    }

    fn check_call_expr(
        &mut self,
        callee: &Expr,
        args: &[proto_syntax::ast::CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let ExprKind::Ident(ident) = &callee.kind else {
            self.errors.push(SemaError::new(
                "call target must be a function or integer type name",
                callee.span,
            ));
            return hir_error(span);
        };

        // Explicit checked/wrapping integer conversion: `u16(x)`, `w32(x)`, `int(x)`, ...
        if let Some(target_k) = IntKind::from_name(&ident.name) {
            return self.check_int_conversion(target_k, args, span, ctx);
        }

        let Some(&fid) = self.fn_map.get(&ident.name) else {
            self.errors.push(
                SemaError::new(format!("undefined function `{}`", ident.name), ident.span)
                    .with_fix(format!("define `fn {}(...) {{ ... }}`", ident.name)),
            );
            return hir_error(span);
        };

        let sig = self.fn_sigs[fid.0].clone();
        let hir_args = self.check_call_args(&sig.name, &sig.params, args, span, ctx);
        HirExpr {
            kind: HirExprKind::Call {
                callee: fid,
                args: hir_args,
            },
            ty: sig.return_type,
            span,
        }
    }

    fn check_int_conversion(
        &mut self,
        target: IntKind,
        args: &[proto_syntax::ast::CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if args.len() != 1 {
            self.errors.push(
                SemaError::new(
                    format!(
                        "conversion `{}(...)` expects 1 argument, found {}",
                        target.name(),
                        args.len()
                    ),
                    span,
                )
                .with_fix(format!("write `{}(value)`", target.name())),
            );
            return hir_error(span);
        }
        let arg = &args[0];
        if arg.mutable {
            self.errors.push(
                SemaError::new(
                    format!("conversion `{}` does not take a `mut` argument", target.name()),
                    arg.span,
                )
                .with_fix(format!("write `{}({})`", target.name(), self.slice(arg.value.span))),
            );
        }

        if is_untyped_int_expr(&arg.value) {
            return self.check_expr(&arg.value, Some(&Type::Int(target)), ctx);
        }

        let hir_arg = self.check_expr(&arg.value, None, ctx);
        if hir_arg.ty.is_error() {
            return hir_error(span);
        }
        let Some(from) = hir_arg.ty.as_int() else {
            let found = self.type_name(&hir_arg.ty);
            self.errors.push(SemaError::new(
                format!("cannot convert `{found}` to `{}`", target.name()),
                arg.span,
            ));
            return hir_error(span);
        };

        if from == target {
            return hir_arg;
        }
        if !target.is_wrapping()
            && let Some(v) = self.eval_hir_const_int(&hir_arg)
            && !target.fits_i128(v)
        {
            let mut err = SemaError::new(
                format!(
                    "constant `{v}` does not fit in `{}` ({})",
                    target.name(),
                    target.range_desc()
                ),
                span,
            );
            if target == IntKind::Int {
                err = err
                    .with_note("`int` is only guaranteed to be 32 bits")
                    .with_fix("use `i64`");
            } else {
                err = err.with_fix("use a wider integer type");
            }
            self.errors.push(err);
            return hir_error(span);
        }
        HirExpr {
            kind: HirExprKind::Convert {
                expr: Box::new(hir_arg),
                from,
                to: target,
            },
            ty: Type::Int(target),
            span,
        }
    }

    fn check_call_args(
        &mut self,
        callee_name: &str,
        params: &[ParamSig],
        args: &[proto_syntax::ast::CallArg],
        call_span: Span,
        ctx: &mut FnContext,
    ) -> Vec<HirCallArg> {
        if args.len() != params.len() {
            let expected_s = if params.len() == 1 {
                "1 argument".to_string()
            } else {
                format!("{} arguments", params.len())
            };
            self.errors.push(
                SemaError::new(
                    format!(
                        "`{callee_name}` expects {expected_s}, found {}",
                        args.len()
                    ),
                    call_span,
                )
                .with_fix(format!("pass {expected_s} to `{callee_name}`")),
            );
            // Still check each argument expression without cascading arity errors.
            return args
                .iter()
                .map(|a| HirCallArg {
                    mutable: a.mutable,
                    value: self.check_expr(&a.value, None, ctx),
                    span: a.span,
                })
                .collect();
        }

        let mut hir_args = Vec::with_capacity(args.len());
        for (arg, param) in args.iter().zip(params.iter()) {
            let arg_text = self.slice(arg.value.span).to_string();
            if param.mutable && !arg.mutable {
                self.errors.push(
                    SemaError::new(
                        format!(
                            "parameter `{}` of `{callee_name}` is `mut`; mark it at the call site",
                            param.name
                        ),
                        arg.span,
                    )
                    .with_secondary(param.span, "parameter declared `mut` here")
                    .with_fix(format!("write `mut {arg_text}`")),
                );
            } else if !param.mutable && arg.mutable {
                self.errors.push(
                    SemaError::new(
                        format!(
                            "parameter `{}` of `{callee_name}` is not `mut`",
                            param.name
                        ),
                        arg.span,
                    )
                    .with_secondary(param.span, "parameter declared immutable here")
                    .with_fix(format!("write `{arg_text}` without `mut`")),
                );
            }

            let checked = if param.mutable {
                let raw = self.check_expr(&arg.value, None, ctx);
                if !raw.ty.is_error()
                    && arg.mutable
                    && let Err(err) = self.check_place_mutability(&raw, ctx)
                {
                    self.errors.push(*err);
                }
                self.coerce_mut_arg_or_error(raw, &param.ty)
            } else {
                let raw = self.check_expr(&arg.value, Some(&param.ty), ctx);
                self.coerce_or_error(raw, &param.ty)
            };

            hir_args.push(HirCallArg {
                mutable: arg.mutable,
                value: checked,
                span: arg.span,
            });
        }
        hir_args
    }

    fn check_method_call(
        &mut self,
        receiver: &Expr,
        method: &proto_syntax::ast::Ident,
        args: &[proto_syntax::ast::CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        // Static / associated method call on a struct type name: `Counter.zero()`
        if let ExprKind::Ident(type_ident) = &receiver.kind
            && ctx.lookup(&type_ident.name).is_none()
            && !self.const_map.contains_key(&type_ident.name)
            && let Some(&sid) = self.struct_map.get(&type_ident.name)
        {
            let Some(&fid) = self.method_map.get(&(sid, method.name.clone())) else {
                self.errors.push(SemaError::new(
                    format!(
                        "no associated function `{}` on `{}`",
                        method.name, type_ident.name
                    ),
                    method.span,
                ));
                return hir_error(span);
            };
            let sig = self.fn_sigs[fid.0].clone();
            if sig.receiver.is_some() {
                self.errors.push(
                    SemaError::new(
                        format!(
                            "`{}.{}` takes `self` and must be called on a value",
                            type_ident.name, method.name
                        ),
                        method.span,
                    )
                    .with_fix(format!("call `{}(...)` on an instance of `{}`", method.name, type_ident.name)),
                );
                return hir_error(span);
            }
            let hir_args = self.check_call_args(&sig.name, &sig.params, args, span, ctx);
            return HirExpr {
                kind: HirExprKind::Call {
                    callee: fid,
                    args: hir_args,
                },
                ty: sig.return_type,
                span,
            };
        }

        let hir_recv = self.check_expr(receiver, None, ctx);
        if hir_recv.ty.is_error() {
            return hir_error(span);
        }

        match &hir_recv.ty {
            Type::Out => {
                if method.name == "print" {
                    let print_params = [ParamSig {
                        mutable: false,
                        name: "msg".to_string(),
                        ty: Type::String,
                        span: method.span,
                    }];
                    let hir_args = self.check_call_args("print", &print_params, args, span, ctx);
                    HirExpr {
                        kind: HirExprKind::MethodCall {
                            receiver: Box::new(hir_recv),
                            method: HirMethod::OutPrint,
                            args: hir_args,
                        },
                        ty: Type::Void,
                        span,
                    }
                } else {
                    self.errors.push(
                        SemaError::new(
                            format!("no method `{}` on `Out`", method.name),
                            method.span,
                        )
                        .with_fix("write `env.out.print(...)`"),
                    );
                    hir_error(span)
                }
            }
            Type::Struct(sid) => {
                let sid = *sid;
                if let Some(&fid) = self.method_map.get(&(sid, method.name.clone())) {
                    let sig = self.fn_sigs[fid.0].clone();
                    let Some(recv) = sig.receiver else {
                        let sname = self.struct_names[sid.0].clone();
                        self.errors.push(
                            SemaError::new(
                                format!(
                                    "`{sname}.{}` has no `self` parameter and cannot be called on a value",
                                    method.name
                                ),
                                method.span,
                            )
                            .with_fix(format!("write `{sname}.{}(...)`", method.name)),
                        );
                        return hir_error(span);
                    };

                    if recv.mutable
                        && let Err(err) = self.check_place_mutability(&hir_recv, ctx)
                    {
                        self.errors.push(
                            (*err).with_note(format!(
                                "method `{}` requires `mut self`",
                                method.name
                            )),
                        );
                    }

                    let hir_args = self.check_call_args(&sig.name, &sig.params, args, span, ctx);
                    HirExpr {
                        kind: HirExprKind::MethodCall {
                            receiver: Box::new(hir_recv),
                            method: HirMethod::User(fid),
                            args: hir_args,
                        },
                        ty: sig.return_type,
                        span,
                    }
                } else {
                    self.report_missing_method(&hir_recv, receiver.span, method, args);
                    hir_error(span)
                }
            }
            _ => {
                self.report_missing_method(&hir_recv, receiver.span, method, args);
                hir_error(span)
            }
        }
    }

    fn report_missing_method(
        &mut self,
        hir_recv: &HirExpr,
        recv_span: Span,
        method: &proto_syntax::ast::Ident,
        args: &[proto_syntax::ast::CallArg],
    ) {
        let ty_name = self.type_name(&hir_recv.ty);
        if self.fn_map.contains_key(&method.name) {
            let recv_text = self.slice(recv_span);
            let call_fix = if args.is_empty() {
                format!("write `{}({recv_text})`", method.name)
            } else {
                format!("write `{}({recv_text}, ...)`", method.name)
            };
            self.errors.push(
                SemaError::new(
                    format!(
                        "no method `{}` on `{ty_name}` (UFCS is not supported)",
                        method.name
                    ),
                    method.span,
                )
                .with_fix(call_fix),
            );
        } else {
            self.errors.push(SemaError::new(
                format!("no method `{}` on type `{ty_name}`", method.name),
                method.span,
            ));
        }
    }

    fn check_field_expr(
        &mut self,
        object: &Expr,
        field: &proto_syntax::ast::Ident,
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let hir_obj = self.check_expr(object, None, ctx);
        if hir_obj.ty.is_error() {
            return hir_error(span);
        }

        match &hir_obj.ty {
            Type::Env => {
                if field.name == "out" {
                    HirExpr {
                        kind: HirExprKind::Field {
                            object: Box::new(hir_obj),
                            field: HirField::EnvOut,
                        },
                        ty: Type::Out,
                        span,
                    }
                } else {
                    self.errors.push(
                        SemaError::new(
                            format!("unknown field `{}` on `Env`", field.name),
                            field.span,
                        )
                        .with_fix("in M1, `Env` provides `env.out`"),
                    );
                    hir_error(span)
                }
            }
            Type::Array { .. } | Type::View(_) | Type::String => {
                if field.name == "len" {
                    HirExpr {
                        kind: HirExprKind::Field {
                            object: Box::new(hir_obj),
                            field: HirField::Len,
                        },
                        ty: Type::Int(IntKind::Int),
                        span,
                    }
                } else {
                    let ty_name = self.type_name(&hir_obj.ty);
                    self.errors.push(
                        SemaError::new(
                            format!("no field `{}` on `{ty_name}`", field.name),
                            field.span,
                        )
                        .with_fix("only `.len` is available on arrays, views, and strings"),
                    );
                    hir_error(span)
                }
            }
            Type::Struct(sid) => {
                let sdef = &self.struct_defs[sid.0];
                if let Some((idx, fdef)) = sdef
                    .fields
                    .iter()
                    .enumerate()
                    .find(|(_, f)| f.name == field.name)
                {
                    let ty = fdef.ty.clone();
                    HirExpr {
                        kind: HirExprKind::Field {
                            object: Box::new(hir_obj),
                            field: HirField::StructField(idx),
                        },
                        ty,
                        span,
                    }
                } else {
                    let sname = sdef.name.clone();
                    self.errors.push(SemaError::new(
                        format!("no field `{}` on struct `{sname}`", field.name),
                        field.span,
                    ));
                    hir_error(span)
                }
            }
            other => {
                let ty_name = self.type_name(other);
                self.errors.push(SemaError::new(
                    format!("type `{ty_name}` has no field `{}`", field.name),
                    field.span,
                ));
                hir_error(span)
            }
        }
    }

    fn check_index_or_slice_expr(
        &mut self,
        object: &Expr,
        index: &Expr,
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let hir_obj = self.check_expr(object, None, ctx);
        if hir_obj.ty.is_error() {
            return hir_error(span);
        }

        let (fixed_len, elem_ty) = match &hir_obj.ty {
            Type::Array { len, elem } => (Some(*len), (**elem).clone()),
            Type::View(elem) => (None, (**elem).clone()),
            other => {
                let ty_name = self.type_name(other);
                self.errors.push(SemaError::new(
                    format!("cannot index into value of type `{ty_name}`"),
                    object.span,
                ));
                return hir_error(span);
            }
        };

        if let ExprKind::Range {
            start,
            end,
            inclusive,
        } = &index.kind
        {
            let int_ty = Type::Int(IntKind::Int);
            let h_start = start.as_deref().map(|s| {
                let e = self.check_expr(s, Some(&int_ty), ctx);
                Box::new(self.coerce_or_error(e, &int_ty))
            });
            let h_end = end.as_deref().map(|e_ast| {
                let e = self.check_expr(e_ast, Some(&int_ty), ctx);
                Box::new(self.coerce_or_error(e, &int_ty))
            });

            if let Some(arr_len) = fixed_len {
                self.check_const_slice_bounds(
                    arr_len,
                    h_start.as_deref(),
                    h_end.as_deref(),
                    *inclusive,
                    index.span,
                );
            }

            return HirExpr {
                kind: HirExprKind::Slice {
                    object: Box::new(hir_obj),
                    start: h_start,
                    end: h_end,
                    inclusive: *inclusive,
                },
                ty: Type::View(Box::new(elem_ty)),
                span,
            };
        }

        let int_ty = Type::Int(IntKind::Int);
        let h_idx = self.check_expr(index, Some(&int_ty), ctx);
        let coerced_idx = self.coerce_or_error(h_idx, &int_ty);

        if let Some(arr_len) = fixed_len
            && let Some(idx_val) = self.eval_hir_const_int(&coerced_idx)
        {
            let len_i128 = i128::try_from(arr_len).unwrap_or(i128::MAX);
            if idx_val < 0 || idx_val >= len_i128 {
                let fix = if arr_len == 0 {
                    "cannot index into an empty array".to_string()
                } else {
                    format!("use an index in `0..{arr_len}`")
                };
                self.errors.push(
                    SemaError::new(
                        format!(
                            "index `{idx_val}` is out of bounds for array of length {arr_len}"
                        ),
                        index.span,
                    )
                    .with_fix(fix),
                );
            }
        }

        HirExpr {
            kind: HirExprKind::Index {
                object: Box::new(hir_obj),
                index: Box::new(coerced_idx),
            },
            ty: elem_ty,
            span,
        }
    }

    fn check_array_lit(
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
                            format!("expected array of length {exp_len}, found empty array `[]`"),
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
                SemaError::new("cannot infer element type of empty array literal `[]`", span)
                    .with_fix("provide a type, e.g. `[0]int{}`"),
            );
            return hir_error(span);
        }

        if let Some(exp_len) = expected_len
            && elems.len() != exp_len
        {
            self.errors.push(
                SemaError::new(
                    format!(
                        "array literal has {} elements, expected {exp_len}",
                        elems.len()
                    ),
                    span,
                )
                .with_fix(format!("provide {exp_len} elements or change the array length")),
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
        HirExpr {
            kind: HirExprKind::ArrayLit(hir_elems),
            ty: Type::Array {
                len: elems.len(),
                elem: Box::new(final_elem),
            },
            span,
        }
    }

    fn check_struct_or_array_zero_lit(
        &mut self,
        ty_expr: &TypeExpr,
        fields: &[proto_syntax::ast::FieldInit],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let resolved_ty = self.resolve_type(ty_expr);
        if resolved_ty.is_error() {
            return hir_error(span);
        }

        match resolved_ty {
            Type::Env | Type::Out => {
                let name = self.type_name(&resolved_ty);
                self.errors.push(
                    SemaError::new(
                        format!("cannot construct capability type `{name}` directly"),
                        span,
                    )
                    .with_note("code can only affect capabilities it was handed")
                    .with_fix("pass capabilities down from `main(env: Env)`"),
                );
                hir_error(span)
            }
            Type::Array { len, elem } => {
                if !fields.is_empty() {
                    self.errors.push(
                        SemaError::new(
                            "array zero-value literal cannot have named fields",
                            fields[0].span,
                        )
                        .with_fix(format!("write `[{len}]{}{{}}`", self.type_name(&elem))),
                    );
                    return hir_error(span);
                }
                if contains_capability(&elem, &self.struct_defs) {
                    self.errors.push(
                        SemaError::new(
                            "cannot zero-initialize an array containing a capability type",
                            span,
                        )
                        .with_fix("pass capabilities explicitly instead of zero-initializing them"),
                    );
                    return hir_error(span);
                }
                HirExpr {
                    kind: HirExprKind::ArrayZero {
                        len,
                        elem: (*elem).clone(),
                    },
                    ty: Type::Array { len, elem },
                    span,
                }
            }
            Type::Struct(sid) => {
                let sdef = self.struct_defs[sid.0].clone();
                let mut seen: HashMap<String, Span> = HashMap::new();
                let mut init_fields = Vec::with_capacity(fields.len());

                for f_init in fields {
                    if let Some(&prev_span) = seen.get(&f_init.name.name) {
                        self.errors.push(
                            SemaError::new(
                                format!(
                                    "field `{}` specified more than once in `{}` literal",
                                    f_init.name.name, sdef.name
                                ),
                                f_init.name.span,
                            )
                            .with_secondary(prev_span, "first initialized here")
                            .with_fix("remove the duplicate field initializer"),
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
                            format!("no field `{}` on struct `{}`", f_init.name.name, sdef.name),
                            f_init.name.span,
                        ));
                        continue;
                    };

                    let val = self.check_expr(&f_init.value, Some(&fdef.ty), ctx);
                    let coerced = self.coerce_or_error(val, &fdef.ty);
                    init_fields.push((idx, coerced));
                }

                // Any omitted field that holds a capability cannot be zero-initialized.
                for fdef in &sdef.fields {
                    if !seen.contains_key(&fdef.name)
                        && contains_capability(&fdef.ty, &self.struct_defs)
                    {
                        self.errors.push(
                            SemaError::new(
                                format!(
                                    "field `{}` of `{}` holds a capability and cannot be zero-initialized",
                                    fdef.name, sdef.name
                                ),
                                span,
                            )
                            .with_fix(format!("initialize `{}` explicitly", fdef.name)),
                        );
                    }
                }

                HirExpr {
                    kind: HirExprKind::StructLit {
                        struct_id: sid,
                        fields: init_fields,
                    },
                    ty: Type::Struct(sid),
                    span,
                }
            }
            other => {
                let name = self.type_name(&other);
                self.errors.push(
                    SemaError::new(
                        format!("cannot use `{{...}}` literal with type `{name}`"),
                        span,
                    )
                    .with_fix("use `T{...}` with a struct or fixed-array type `[N]T{}`"),
                );
                hir_error(span)
            }
        }
    }

    // ---- Compile-time constant folding & checks ---------------------------

    fn eval_hir_const_int(&self, expr: &HirExpr) -> Option<i128> {
        match &expr.kind {
            HirExprKind::IntLit(v) => Some(*v),
            HirExprKind::Const(cid) => match &self.const_infos[cid.0].const_val {
                Some(ConstValue::Int(v)) => Some(*v),
                _ => None,
            },
            HirExprKind::Widen { expr: inner, .. } => self.eval_hir_const_int(inner),
            HirExprKind::Convert {
                expr: inner, to, ..
            } => {
                let v = self.eval_hir_const_int(inner)?;
                if to.is_wrapping() {
                    Some(to.wrap_value(v))
                } else if to.fits_i128(v) {
                    Some(v)
                } else {
                    None
                }
            }
            HirExprKind::Unary { op, expr: inner } => {
                let v = self.eval_hir_const_int(inner)?;
                let k = expr.ty.as_int()?;
                match op {
                    UnaryOp::Neg => v.checked_neg(),
                    UnaryOp::BitNot => {
                        if k.is_signed() {
                            Some(!v)
                        } else {
                            Some(k.wrap_value(!v))
                        }
                    }
                    UnaryOp::Not => None,
                }
            }
            HirExprKind::Binary { op, lhs, rhs } => {
                let a = self.eval_hir_const_int(lhs)?;
                let b = self.eval_hir_const_int(rhs)?;
                let k = expr.ty.as_int()?;
                let raw = match op {
                    BinaryOp::Add => a.checked_add(b)?,
                    BinaryOp::Sub => a.checked_sub(b)?,
                    BinaryOp::Mul => a.checked_mul(b)?,
                    BinaryOp::Div => {
                        if b == 0 {
                            return None;
                        }
                        a.checked_div(b)?
                    }
                    BinaryOp::Rem => {
                        if b == 0 {
                            return None;
                        }
                        a.checked_rem(b)?
                    }
                    BinaryOp::BitAnd => a & b,
                    BinaryOp::BitOr => a | b,
                    BinaryOp::BitXor => a ^ b,
                    BinaryOp::Shl => {
                        let sh = u32::try_from(b).ok()?;
                        if sh >= k.bit_width() {
                            return None;
                        }
                        if k.is_wrapping() {
                            return Some(k.wrap_value(a.wrapping_shl(sh)));
                        }
                        a.checked_shl(sh)?
                    }
                    BinaryOp::Shr => {
                        let sh = u32::try_from(b).ok()?;
                        if sh >= k.bit_width() {
                            return None;
                        }
                        a >> sh
                    }
                    _ => return None,
                };
                if k.is_wrapping() {
                    Some(k.wrap_value(raw))
                } else {
                    Some(raw)
                }
            }
            _ => None,
        }
    }

    fn report_const_overflow(&mut self, kind: IntKind, span: Span) {
        let mut err = SemaError::new(
            format!(
                "constant expression overflows `{}` ({})",
                kind.name(),
                kind.range_desc()
            ),
            span,
        );
        if kind == IntKind::Int {
            err = err
                .with_note("`int` is only guaranteed to be 32 bits")
                .with_fix("use `i64`");
        } else if matches!(kind, IntKind::I64 | IntKind::U64) {
            err = err.with_fix("reduce the value or use a wrapping type (`w64`)");
        } else {
            err = err.with_fix("use a wider integer type");
        }
        self.errors.push(err);
    }

    /// Returns `true` if the shift count is valid (or non-constant), `false` if an error was emitted.
    fn check_const_shift_count(&mut self, lhs_kind: IntKind, rhs: &HirExpr) -> bool {
        let Some(shift) = self.eval_hir_const_int(rhs) else {
            return true;
        };
        let width = lhs_kind.bit_width();
        if shift < 0 {
            self.errors.push(
                SemaError::new(format!("negative shift count `{shift}`"), rhs.span)
                    .with_fix(format!("use a shift count in `0..{width}`")),
            );
            return false;
        }
        if shift >= i128::from(width) {
            let fix = if lhs_kind == IntKind::Int {
                "use a shift count in `0..32`, or use `i64`".to_string()
            } else if width < 64 {
                format!("use a shift count in `0..{width}` or widen the left operand")
            } else {
                "use a shift count in `0..64`".to_string()
            };
            let mut err = SemaError::new(
                format!(
                    "shift count `{shift}` is out of range for `{}` (width is {width} bits)",
                    lhs_kind.name()
                ),
                rhs.span,
            );
            if lhs_kind == IntKind::Int {
                err = err.with_note("`int` is only guaranteed to be 32 bits");
            }
            self.errors.push(err.with_fix(fix));
            return false;
        }
        true
    }

    fn check_const_slice_bounds(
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
            self.errors.push(
                SemaError::new(
                    format!("slice start `{v}` is out of bounds for array of length {arr_len}"),
                    s_expr.span,
                )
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
                let fix = if inclusive {
                    if arr_len == 0 {
                        "cannot slice an empty array with `..=`".to_string()
                    } else {
                        format!("use an end index in `0..{arr_len}`")
                    }
                } else {
                    format!("use an end index in `0..={arr_len}`")
                };
                self.errors.push(
                    SemaError::new(
                        format!("slice end `{v}` is out of bounds for array of length {arr_len}"),
                        e_expr.span,
                    )
                    .with_fix(fix),
                );
                return;
            }
        }

        if let (Some(l), Some(h)) = (lo, hi)
            && l > h
        {
            self.errors.push(
                SemaError::new(
                    format!("slice start `{l}` is greater than slice end `{h}`"),
                    range_span,
                )
                .with_fix("ensure the start index is less than or equal to the end index"),
            );
        }
    }

    // ---- Coercion & place mutability helpers ------------------------------

    fn coerce_or_error(&mut self, expr: HirExpr, expected: &Type) -> HirExpr {
        if expr.ty.is_error() || expected.is_error() || expr.ty == *expected {
            return expr;
        }

        // Lossless automatic integer widening.
        if let (Some(from), Some(to)) = (expr.ty.as_int(), expected.as_int())
            && from.can_widen_to(to)
        {
            return wrap_widen(expr, from, to);
        }

        // Zero-copy fixed-array `[N]T` -> view `[]T` coercion.
        if let (Type::Array { elem: from_el, .. }, Type::View(to_el)) = (&expr.ty, expected)
            && from_el == to_el
        {
            let span = expr.span;
            return HirExpr {
                kind: HirExprKind::ArrayToView(Box::new(expr)),
                ty: expected.clone(),
                span,
            };
        }

        let found_name = self.type_name(&expr.ty);
        let exp_name = self.type_name(expected);
        let expr_text = self.slice(expr.span).to_string();
        let fix = if let (Type::Int(_), Type::Int(to)) = (&expr.ty, expected) {
            format!("write `{}({expr_text})` for a checked conversion", to.name())
        } else {
            format!("provide a value of type `{exp_name}`")
        };

        self.errors.push(
            SemaError::new(
                format!("mismatched types: expected `{exp_name}`, found `{found_name}`"),
                expr.span,
            )
            .with_fix(fix),
        );
        hir_error(expr.span)
    }

    /// Coercion rules for `mut` call-site arguments: exact type match or `[N]T` -> `[]T`
    /// (never widens an integer in place because mutations write back to the caller's slot).
    fn coerce_mut_arg_or_error(&mut self, expr: HirExpr, expected: &Type) -> HirExpr {
        if expr.ty.is_error() || expected.is_error() || expr.ty == *expected {
            return expr;
        }

        if let (Type::Array { elem: from_el, .. }, Type::View(to_el)) = (&expr.ty, expected)
            && from_el == to_el
        {
            let span = expr.span;
            return HirExpr {
                kind: HirExprKind::ArrayToView(Box::new(expr)),
                ty: expected.clone(),
                span,
            };
        }

        let found_name = self.type_name(&expr.ty);
        let exp_name = self.type_name(expected);
        self.errors.push(
            SemaError::new(
                format!(
                    "mismatched types for `mut` argument: expected `{exp_name}`, found `{found_name}`"
                ),
                expr.span,
            )
            .with_fix(format!("pass a `mut` place of exact type `{exp_name}`")),
        );
        hir_error(expr.span)
    }

    fn check_place_mutability(
        &self,
        expr: &HirExpr,
        ctx: &FnContext,
    ) -> Result<(), Box<SemaError>> {
        match &expr.kind {
            HirExprKind::Error => Ok(()),
            HirExprKind::Local(lid) => {
                let local = &ctx.locals[lid.0];
                if local.mutable {
                    Ok(())
                } else {
                    Err(Box::new(
                        SemaError::new(
                            format!("cannot mutate immutable variable `{}`", local.name),
                            expr.span,
                        )
                        .with_secondary(local.span, "declared immutable here")
                        .with_fix(format!("declare `{}` with `mut`", local.name)),
                    ))
                }
            }
            HirExprKind::SelfRef => {
                if ctx.receiver.is_some_and(|r| r.mutable) {
                    Ok(())
                } else {
                    let recv_span = ctx.receiver.map_or(expr.span, |r| r.span);
                    Err(Box::new(
                        SemaError::new("cannot mutate through immutable `self`", expr.span)
                            .with_secondary(recv_span, "receiver is immutable here")
                            .with_fix("change the receiver to `mut self`"),
                    ))
                }
            }
            HirExprKind::Const(cid) => {
                let info = &self.const_infos[cid.0];
                Err(Box::new(
                    SemaError::new(
                        format!("cannot mutate constant `{}`", info.name),
                        expr.span,
                    )
                    .with_secondary(info.span, "constant defined here")
                    .with_fix("copy it into a `mut` local variable first"),
                ))
            }
            HirExprKind::Field { object, field } => match field {
                HirField::Len => Err(Box::new(
                    SemaError::new("cannot assign to `.len`", expr.span)
                        .with_fix("`.len` is read-only"),
                )),
                HirField::EnvOut => Err(Box::new(SemaError::new(
                    "cannot reassign `env.out`",
                    expr.span,
                ))),
                HirField::StructField(_) => self.check_place_mutability(object, ctx),
            },
            HirExprKind::Index { object, .. } => self.check_place_mutability(object, ctx),
            _ => Err(Box::new(
                SemaError::new("cannot mutate a temporary expression", expr.span)
                    .with_fix("mutate a `mut` variable, field, or array element"),
            )),
        }
    }
}

// ---- Free helpers ---------------------------------------------------------

fn is_builtin_type_name(name: &str) -> bool {
    matches!(
        name,
        "int"
            | "i8"
            | "i16"
            | "i32"
            | "i64"
            | "u8"
            | "u16"
            | "u32"
            | "u64"
            | "w8"
            | "w16"
            | "w32"
            | "w64"
            | "bool"
            | "string"
            | "Env"
            | "Out"
    )
}

fn hir_error(span: Span) -> HirExpr {
    HirExpr {
        kind: HirExprKind::Error,
        ty: Type::Error,
        span,
    }
}

fn wrap_widen(expr: HirExpr, from: IntKind, to: IntKind) -> HirExpr {
    let span = expr.span;
    HirExpr {
        kind: HirExprKind::Widen {
            expr: Box::new(expr),
            from,
            to,
        },
        ty: Type::Int(to),
        span,
    }
}

fn is_untyped_int_expr(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::IntLit(_) => true,
        ExprKind::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => matches!(inner.kind, ExprKind::IntLit(_)),
        ExprKind::Group(inner) => is_untyped_int_expr(inner),
        _ => false,
    }
}

fn literal_fits_kind(expr: &Expr, kind: IntKind) -> bool {
    match &expr.kind {
        ExprKind::IntLit(v) => kind.fits_non_negative(*v),
        ExprKind::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => {
            if let ExprKind::IntLit(mag) = inner.kind {
                kind.fits_negative(mag)
            } else {
                false
            }
        }
        ExprKind::Group(inner) => literal_fits_kind(inner, kind),
        _ => false,
    }
}

fn choose_literal_target(
    lit_expr: &Expr,
    other_kind: Option<IntKind>,
    hint: Option<IntKind>,
) -> Option<IntKind> {
    if let Some(dst) = hint
        && other_kind.is_none_or(|ok| ok.can_widen_to(dst))
        && literal_fits_kind(lit_expr, dst)
    {
        return Some(dst);
    }
    if let Some(ok) = other_kind
        && literal_fits_kind(lit_expr, ok)
    {
        return Some(ok);
    }
    hint
}

fn contains_capability(ty: &Type, structs: &[HirStruct]) -> bool {
    let mut visited = HashSet::new();
    contains_capability_inner(ty, structs, &mut visited)
}

fn contains_capability_inner(
    ty: &Type,
    structs: &[HirStruct],
    visited: &mut HashSet<StructId>,
) -> bool {
    match ty {
        Type::Env | Type::Out => true,
        Type::Array { elem, .. } | Type::View(elem) => {
            contains_capability_inner(elem, structs, visited)
        }
        Type::Struct(sid) => {
            if !visited.insert(*sid) {
                return false;
            }
            structs.get(sid.0).is_some_and(|s| {
                s.fields
                    .iter()
                    .any(|f| contains_capability_inner(&f.ty, structs, visited))
            })
        }
        _ => false,
    }
}

fn block_always_returns(block: &HirBlock) -> bool {
    for stmt in &block.stmts {
        if stmt_always_returns(stmt) {
            return true;
        }
    }
    false
}

fn stmt_always_returns(stmt: &HirStmt) -> bool {
    match &stmt.kind {
        HirStmtKind::Return(_) => true,
        HirStmtKind::If {
            branches,
            else_block: Some(eb),
        } => {
            branches.iter().all(|b| block_always_returns(&b.body)) && block_always_returns(eb)
        }
        HirStmtKind::For {
            kind: HirForKind::Infinite,
            body,
        } => !block_has_break(body),
        _ => false,
    }
}

fn block_has_break(block: &HirBlock) -> bool {
    for stmt in &block.stmts {
        match &stmt.kind {
            HirStmtKind::Break => return true,
            HirStmtKind::If {
                branches,
                else_block,
            } if branches.iter().any(|b| block_has_break(&b.body))
                || else_block.as_ref().is_some_and(block_has_break) =>
            {
                return true;
            }
            // Do not descend into nested loops; their `break` targets the inner loop.
            _ => {}
        }
    }
    false
}
