//! Name resolution and bidirectional type checking for M1.

use std::collections::{HashMap, HashSet};

use proto_syntax::Span;
use proto_syntax::ast::{
    AssignOp, BinaryOp, Block, ClosureBody, ClosureExpr, ConstDecl, EnumDecl, Expr, ExprKind,
    FnDecl, ForKind, GlobalDecl, IfExpr, IfStmt, Item, OrFallback, ParamMode, Pattern, PatternKind,
    Receiver, SourceFile, Stmt, StmtKind, StringPart, StructDecl, SwitchCaseBody, SwitchCaseHeader,
    SwitchExpr, TypeExpr, TypeKind, UnaryOp, Visibility,
};

use crate::diagnostic::SemaError;
use crate::hir::{
    ConstValue, HirBlock, HirCallArg, HirCapture, HirClosure, HirConst, HirEnum, HirEnumField,
    HirEnumVariant, HirExpr, HirExprKind, HirField, HirFieldDef, HirFn, HirForKind, HirGlobal,
    HirIfBranch, HirIfExpr, HirIfExprBranch, HirLocal, HirMethod, HirModule, HirOrFallback,
    HirParam, HirPattern, HirStmt, HirStmtKind, HirStringPart, HirStruct, HirSwitch,
    HirSwitchCase, HirTryKind, contains_fn_or_sync_type, is_copy_type, is_view_type,
};
use crate::types::{
    ConstId, EnumId, FnId, FnParamType, GlobalId, IntKind, LocalId, StructId, Type, TypeOwner,
};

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
                enums: Vec::new(),
                consts: Vec::new(),
                globals: Vec::new(),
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
    owner: Option<TypeOwner>,
    name: String,
    receiver: Option<Receiver>,
    params: Vec<ParamSig>,
    return_type: Type,
    span: Span,
}

#[derive(Debug, Clone)]
struct ParamSig {
    mutable: bool,
    mode: ParamMode,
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

#[derive(Debug, Clone)]
struct GlobalInfo {
    name: String,
    ty: Type,
    span: Span,
}

#[derive(Debug, Clone)]
struct OuterLocalInfo {
    outer_local: LocalId,
    ty: Type,
    mutable: bool,
    span: Span,
}

type PendingConsts<'a, 'b> = (&'b [(ConstId, &'a ConstDecl)], &'b mut [EvalState]);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum EvalState {
    Unvisited,
    Visiting,
    Done,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum LocalOrigin {
    Param,
    ForMut,
    Other,
}

struct FnContext {
    owner: Option<TypeOwner>,
    receiver: Option<Receiver>,
    return_type: Type,
    locals: Vec<HirLocal>,
    local_origins: Vec<LocalOrigin>,
    local_used: Vec<bool>,
    local_written: Vec<bool>,
    local_decl_spans: Vec<Span>,
    scopes: Vec<HashMap<String, LocalId>>,
    loop_depth: usize,
    defer_depth: usize,
    /// When checking a closure body: outer locals visible for capture.
    outer_locals: HashMap<String, OuterLocalInfo>,
    is_own_closure: bool,
    captures: Vec<HirCapture>,
    capture_by_outer: HashMap<LocalId, usize>,
    mutated_captures: HashSet<LocalId>,
    reported_implicit_return: bool,
}

impl FnContext {
    fn new(owner: Option<TypeOwner>, receiver: Option<Receiver>, return_type: Type) -> Self {
        Self {
            owner,
            receiver,
            return_type,
            locals: Vec::new(),
            local_origins: Vec::new(),
            local_used: Vec::new(),
            local_written: Vec::new(),
            local_decl_spans: Vec::new(),
            scopes: vec![HashMap::new()],
            loop_depth: 0,
            defer_depth: 0,
            outer_locals: HashMap::new(),
            is_own_closure: false,
            captures: Vec::new(),
            capture_by_outer: HashMap::new(),
            mutated_captures: HashSet::new(),
            reported_implicit_return: false,
        }
    }

    fn snapshot_outer_locals(&self) -> HashMap<String, OuterLocalInfo> {
        let mut out = self.outer_locals.clone();
        for scope in &self.scopes {
            for (name, &lid) in scope {
                let loc = &self.locals[lid.0];
                out.insert(
                    name.clone(),
                    OuterLocalInfo {
                        outer_local: lid,
                        ty: loc.ty.clone(),
                        mutable: loc.mutable,
                        span: loc.span,
                    },
                );
            }
        }
        out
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
        self.declare_with_mode(
            name,
            mutable,
            if mutable { ParamMode::Mut } else { ParamMode::Read },
            ty,
            span,
            LocalOrigin::Other,
        )
    }

    fn declare_with_origin(
        &mut self,
        name: String,
        mutable: bool,
        ty: Type,
        span: Span,
        origin: LocalOrigin,
    ) -> LocalId {
        self.declare_with_mode(
            name,
            mutable,
            if mutable { ParamMode::Mut } else { ParamMode::Read },
            ty,
            span,
            origin,
        )
    }

    fn declare_with_mode(
        &mut self,
        name: String,
        mutable: bool,
        mode: ParamMode,
        ty: Type,
        span: Span,
        origin: LocalOrigin,
    ) -> LocalId {
        let id = LocalId(self.locals.len());
        let is_discard = name == "_";
        self.locals.push(HirLocal {
            id,
            name: name.clone(),
            mutable,
            mode,
            ty,
            span,
        });
        self.local_origins.push(origin);
        self.local_used.push(is_discard);
        self.local_written.push(false);
        self.local_decl_spans.push(span);
        if !is_discard && let Some(scope) = self.scopes.last_mut() {
            scope.insert(name, id);
        }
        id
    }

    fn capture_outer(&mut self, name: &str, use_span: Span) -> Option<LocalId> {
        let info = self.outer_locals.get(name)?.clone();
        if let Some(&cap_idx) = self.capture_by_outer.get(&info.outer_local) {
            return Some(self.captures[cap_idx].inner_local);
        }
        let inner_id = LocalId(self.locals.len());
        self.locals.push(HirLocal {
            id: inner_id,
            name: name.to_string(),
            mutable: info.mutable,
            mode: if info.mutable {
                ParamMode::Mut
            } else {
                ParamMode::Read
            },
            ty: info.ty.clone(),
            span: info.span,
        });
        self.local_origins.push(LocalOrigin::Param);
        self.local_used.push(true);
        self.local_written.push(false);
        self.local_decl_spans.push(info.span);
        let cap_idx = self.captures.len();
        self.captures.push(HirCapture {
            outer_local: info.outer_local,
            inner_local: inner_id,
            name: name.to_string(),
            ty: info.ty,
            mutable: info.mutable,
            mutated: false,
            by_move: self.is_own_closure,
            span: use_span,
        });
        self.capture_by_outer.insert(info.outer_local, cap_idx);
        Some(inner_id)
    }

    fn is_captured_local(&self, lid: LocalId) -> bool {
        self.captures.iter().any(|c| c.inner_local == lid)
    }

    fn set_decl_span(&mut self, id: LocalId, span: Span) {
        if let Some(slot) = self.local_decl_spans.get_mut(id.0) {
            *slot = span;
        }
    }

    fn mark_written(&mut self, id: LocalId) {
        if let Some(slot) = self.local_written.get_mut(id.0) {
            *slot = true;
        }
    }

    fn mark_used(&mut self, id: LocalId) {
        if let Some(slot) = self.local_used.get_mut(id.0) {
            *slot = true;
        }
    }
}

struct Checker<'a> {
    source: &'a str,
    errors: Vec<SemaError>,

    // Collected declarations
    struct_map: HashMap<String, StructId>,
    struct_names: Vec<String>,
    struct_defs: Vec<HirStruct>,

    enum_map: HashMap<String, EnumId>,
    enum_names: Vec<String>,
    enum_defs: Vec<HirEnum>,

    const_map: HashMap<String, ConstId>,
    const_infos: Vec<ConstInfo>,

    global_map: HashMap<String, GlobalId>,
    global_infos: Vec<GlobalInfo>,

    fn_map: HashMap<String, FnId>,
    method_map: HashMap<(TypeOwner, String), FnId>,
    fn_sigs: Vec<FnSigInfo>,
    allow_string_interp: bool,
    alloc_error_enum: Option<EnumId>,
}

impl<'a> Checker<'a> {
    fn new(source: &'a str) -> Self {
        Self {
            source,
            errors: Vec::new(),
            struct_map: HashMap::new(),
            struct_names: Vec::new(),
            struct_defs: Vec::new(),
            enum_map: HashMap::new(),
            enum_names: Vec::new(),
            enum_defs: Vec::new(),
            const_map: HashMap::new(),
            const_infos: Vec::new(),
            global_map: HashMap::new(),
            global_infos: Vec::new(),
            fn_map: HashMap::new(),
            method_map: HashMap::new(),
            fn_sigs: Vec::new(),
            allow_string_interp: false,
            alloc_error_enum: None,
        }
    }

    fn ensure_alloc_error_enum(&mut self) -> EnumId {
        if let Some(eid) = self.alloc_error_enum {
            return eid;
        }
        let id = EnumId(self.enum_defs.len());
        self.enum_map.insert("AllocError".to_string(), id);
        self.enum_names.push("AllocError".to_string());
        self.enum_defs.push(HirEnum {
            id,
            vis: Visibility::Pub,
            name: "AllocError".to_string(),
            variants: vec![HirEnumVariant {
                name: "OutOfMemory".to_string(),
                fields: Vec::new(),
                span: Span::new(0, 0),
            }],
            span: Span::new(0, 0),
        });
        self.alloc_error_enum = Some(id);
        id
    }

    fn slice(&self, span: Span) -> &'a str {
        self.source.get(span.start..span.end).unwrap_or("")
    }

    fn type_name(&self, ty: &Type) -> String {
        ty.display(&self.struct_names, &self.enum_names)
    }

    fn owner_type(owner: TypeOwner) -> Type {
        match owner {
            TypeOwner::Struct(sid) => Type::Struct(sid),
            TypeOwner::Enum(eid) => Type::Enum(eid),
        }
    }

    fn check_file(&mut self, file: &SourceFile) -> HirModule {
        // Pass 1: Collect top-level struct, enum, const, and free-fn names.
        let mut struct_ast: Vec<(StructId, &StructDecl)> = Vec::new();
        let mut enum_ast: Vec<(EnumId, &EnumDecl)> = Vec::new();
        let mut const_ast: Vec<(ConstId, &ConstDecl)> = Vec::new();
        let mut global_ast: Vec<(GlobalId, &GlobalDecl)> = Vec::new();
        let mut free_fn_ast: Vec<(FnId, &FnDecl)> = Vec::new();

        for item in &file.items {
            match item {
                Item::Struct(s) => {
                    if let Some(&prev_id) = self.struct_map.get(&s.name.name) {
                        let prev_span = self.struct_defs[prev_id.0].span;
                        self.errors.push(
                            SemaError::new(
                                format!("`{}` is already defined as a struct", s.name.name),
                                s.name.span,
                            )
                            .with_secondary(prev_span, "first defined here")
                            .with_fix("rename or remove one of the definitions"),
                        );
                    } else if let Some(&prev_eid) = self.enum_map.get(&s.name.name) {
                        let prev_span = self.enum_defs[prev_eid.0].span;
                        self.errors.push(
                            SemaError::new(
                                format!("`{}` is already defined as an enum", s.name.name),
                                s.name.span,
                            )
                            .with_secondary(prev_span, "enum defined here")
                            .with_fix("choose a different name"),
                        );
                    } else if is_builtin_type_name(&s.name.name) {
                        self.errors.push(
                            SemaError::new(
                                format!("`{}` is a built-in type and cannot be redefined", s.name.name),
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
                Item::Enum(e) => {
                    if let Some(&prev_id) = self.enum_map.get(&e.name.name) {
                        let prev_span = self.enum_defs[prev_id.0].span;
                        self.errors.push(
                            SemaError::new(
                                format!("`{}` is already defined as an enum", e.name.name),
                                e.name.span,
                            )
                            .with_secondary(prev_span, "first defined here")
                            .with_fix("rename or remove one of the definitions"),
                        );
                    } else if let Some(&prev_sid) = self.struct_map.get(&e.name.name) {
                        let prev_span = self.struct_defs[prev_sid.0].span;
                        self.errors.push(
                            SemaError::new(
                                format!("`{}` is already defined as a struct", e.name.name),
                                e.name.span,
                            )
                            .with_secondary(prev_span, "struct defined here")
                            .with_fix("choose a different name"),
                        );
                    } else if is_builtin_type_name(&e.name.name) {
                        self.errors.push(
                            SemaError::new(
                                format!("`{}` is a built-in type and cannot be redefined", e.name.name),
                                e.name.span,
                            )
                            .with_fix("choose a different enum name"),
                        );
                    } else {
                        let id = EnumId(self.enum_defs.len());
                        self.enum_map.insert(e.name.name.clone(), id);
                        self.enum_names.push(e.name.name.clone());
                        self.enum_defs.push(HirEnum {
                            id,
                            vis: e.vis,
                            name: e.name.name.clone(),
                            variants: Vec::new(),
                            span: e.name.span,
                        });
                        enum_ast.push((id, e));
                    }
                }
                Item::Const(c) => {
                    if let Some(&prev_id) = self.const_map.get(&c.name.name) {
                        let prev_span = self.const_infos[prev_id.0].span;
                        self.errors.push(
                            SemaError::new(
                                format!("`{}` is already defined as a constant", c.name.name),
                                c.name.span,
                            )
                            .with_secondary(prev_span, "first defined here")
                            .with_fix("rename or remove one of the definitions"),
                        );
                    } else if let Some(&prev_fn) = self.fn_map.get(&c.name.name) {
                        let prev_span = self.fn_sigs[prev_fn.0].span;
                        self.errors.push(
                            SemaError::new(
                                format!("`{}` is already defined as a function", c.name.name),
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
                                format!("`{}` is already defined as a function", f.name.name),
                                f.name.span,
                            )
                            .with_secondary(prev_span, "first defined here")
                            .with_fix("rename or remove one of the definitions"),
                        );
                    } else if let Some(&prev_c) = self.const_map.get(&f.name.name) {
                        let prev_span = self.const_infos[prev_c.0].span;
                        self.errors.push(
                            SemaError::new(
                                format!("`{}` is already defined as a constant", f.name.name),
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
                Item::Global(g) => {
                    if let Some(&prev_id) = self.global_map.get(&g.name.name) {
                        let prev_span = self.global_infos[prev_id.0].span;
                        self.errors.push(
                            SemaError::new(
                                format!("`{}` is already defined as a global", g.name.name),
                                g.name.span,
                            )
                            .with_secondary(prev_span, "first defined here")
                            .with_fix("rename or remove one of the definitions"),
                        );
                    } else if let Some(&prev_c) = self.const_map.get(&g.name.name) {
                        let prev_span = self.const_infos[prev_c.0].span;
                        self.errors.push(
                            SemaError::new(
                                format!("`{}` is already defined as a constant", g.name.name),
                                g.name.span,
                            )
                            .with_secondary(prev_span, "constant defined here")
                            .with_fix("choose a different name"),
                        );
                    } else if let Some(&prev_fn) = self.fn_map.get(&g.name.name) {
                        let prev_span = self.fn_sigs[prev_fn.0].span;
                        self.errors.push(
                            SemaError::new(
                                format!("`{}` is already defined as a function", g.name.name),
                                g.name.span,
                            )
                            .with_secondary(prev_span, "function defined here")
                            .with_fix("choose a different name"),
                        );
                    } else {
                        let id = GlobalId(self.global_infos.len());
                        self.global_map.insert(g.name.name.clone(), id);
                        self.global_infos.push(GlobalInfo {
                            name: g.name.name.clone(),
                            ty: Type::Error,
                            span: g.name.span,
                        });
                        global_ast.push((id, g));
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

        // Pass 2b: Resolve struct fields and enum variants, and check for infinite-size recursive types.
        for &(sid, decl) in &struct_ast {
            self.resolve_struct_fields(sid, decl);
        }
        for &(eid, decl) in &enum_ast {
            self.resolve_enum_variants(eid, decl);
        }
        self.check_recursive_types();
        self.check_ref_leak_cycles();
        self.check_storable_container_fields();

        // Pass 2c: Pre-populate declared / integer const types so forward references
        // between constants resolve in any order.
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

        // Pass 2d: Resolve free function signatures and collect + resolve `impl` methods
        // BEFORE checking `const` initializers so a non-const function call inside a `const`
        // sees the real function signature instead of a placeholder `void`.
        for &(fid, decl) in &free_fn_ast {
            self.resolve_fn_signature(fid, decl);
            if decl.name.name == "main" {
                self.check_main_signature(fid, decl);
            }
        }

        let mut method_ast: Vec<(FnId, &FnDecl)> = Vec::new();
        for item in &file.items {
            if let Item::Impl(imp) = item {
                let owner = if let Some(&sid) = self.struct_map.get(&imp.target.name) {
                    TypeOwner::Struct(sid)
                } else if let Some(&eid) = self.enum_map.get(&imp.target.name) {
                    TypeOwner::Enum(eid)
                } else {
                    self.errors.push(
                        SemaError::new(
                            format!("cannot add methods to unknown type `{}`", imp.target.name),
                            imp.target.span,
                        )
                        .with_fix(format!(
                            "define `struct {} {{ ... }}` or `enum {} {{ ... }}` first",
                            imp.target.name, imp.target.name
                        )),
                    );
                    continue;
                };

                for method in &imp.methods {
                    // Reject method colliding with a field on the same struct or variant on the same enum.
                    match owner {
                        TypeOwner::Struct(owner_id) => {
                            if let Some(field) = self.struct_defs[owner_id.0]
                                .fields
                                .iter()
                                .find(|f| f.name == method.name.name)
                            {
                                self.errors.push(
                                    SemaError::new(
                                        format!(
                                            "method `{}` has the same name as field `{}` on `{}`",
                                            method.name.name, field.name, imp.target.name
                                        ),
                                        method.name.span,
                                    )
                                    .with_secondary(field.span, "field defined here")
                                    .with_fix("rename the method or the field"),
                                );
                                continue;
                            }
                        }
                        TypeOwner::Enum(owner_id) => {
                            if let Some(variant) = self.enum_defs[owner_id.0]
                                .variants
                                .iter()
                                .find(|v| v.name == method.name.name)
                            {
                                self.errors.push(
                                    SemaError::new(
                                        format!(
                                            "method `{}` has the same name as variant `{}` on `{}`",
                                            method.name.name, variant.name, imp.target.name
                                        ),
                                        method.name.span,
                                    )
                                    .with_secondary(variant.span, "variant defined here")
                                    .with_fix("rename the method or the variant"),
                                );
                                continue;
                            }
                        }
                    }

                    if let Some(&prev_fid) = self.method_map.get(&(owner, method.name.name.clone()))
                    {
                        let prev_span = self.fn_sigs[prev_fid.0].span;
                        self.errors.push(
                            SemaError::new(
                                format!(
                                    "method `{}` is already defined on `{}`",
                                    method.name.name, imp.target.name
                                ),
                                method.name.span,
                            )
                            .with_secondary(prev_span, "first defined here")
                            .with_fix("rename or remove one of the methods"),
                        );
                        continue;
                    }

                    let fid = FnId(self.fn_sigs.len());
                    self.method_map
                        .insert((owner, method.name.name.clone()), fid);
                    self.fn_sigs.push(FnSigInfo {
                        vis: method.vis,
                        owner: Some(owner),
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

        // Pass 2e: Check every `const` initializer in dependency order (with cycle detection)
        // so forward references between bool/string/struct/enum constants evaluate accurately.
        let mut const_hir_slots: Vec<Option<HirConst>> = vec![None; const_ast.len()];
        let mut const_check_state = vec![EvalState::Unvisited; const_ast.len()];
        let mut const_deps: Vec<Vec<usize>> = Vec::with_capacity(const_ast.len());
        for &(_, decl) in &const_ast {
            let mut deps = Vec::new();
            self.collect_const_deps(&decl.value, &mut deps);
            const_deps.push(deps);
        }
        for idx in 0..const_ast.len() {
            self.check_const_in_order(
                idx,
                &const_ast,
                &declared_const_tys,
                &const_deps,
                &mut const_check_state,
                &mut const_hir_slots,
            );
        }
        let hir_consts: Vec<HirConst> = const_hir_slots
            .into_iter()
            .map(|c| c.expect("every const declaration was checked"))
            .collect();

        // Pass 2f: Check top-level `mut` globals (`STM-13`: only `Atomic[T]` and `Lock[T]`).
        let mut hir_globals = Vec::with_capacity(global_ast.len());
        for &(gid, decl) in &global_ast {
            hir_globals.push(self.check_global_decl(gid, decl));
        }

        // Pass 3: Type-check all function and method bodies into typed HIR.
        let mut hir_functions = Vec::with_capacity(free_fn_ast.len() + method_ast.len());
        for (fid, decl) in free_fn_ast.into_iter().chain(method_ast) {
            let hfn = self.check_fn_body(fid, decl);
            hir_functions.push(hfn);
        }

        // Pass 3b: Transitive purity check for `assert` / `test assert` conditions (`CNT-05`, `STM-13`).
        self.check_impure_asserts(&hir_functions);

        HirModule {
            structs: self.struct_defs.clone(),
            enums: self.enum_defs.clone(),
            consts: hir_consts,
            globals: hir_globals,
            functions: hir_functions,
        }
    }

    // ---- Pass 2 helpers: constants, types, structs, signatures ------------

    fn declared_int_kind(ty: Option<&TypeExpr>) -> Option<IntKind> {
        match ty.map(|t| &t.kind) {
            Some(TypeKind::Named(id)) => IntKind::from_name(&id.name),
            _ => None,
        }
    }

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
                        format!("constant `{}` refers to itself in a cycle", decl.name.name),
                        decl.name.span,
                    )
                    .with_fix(format!(
                        "define `{}` without depending on itself",
                        decl.name.name
                    )),
                );
                None
            }
            EvalState::Unvisited => {
                state[idx] = EvalState::Visiting;
                let expected_kind = Self::declared_int_kind(decl.ty.as_ref());
                let val = self
                    .try_eval_const_int_typed(&decl.value, expected_kind, Some((const_ast, state)))
                    .map(|(v, _)| v);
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
        self.try_eval_const_int_typed(expr, None, pending_consts)
            .map(|(v, _)| v)
    }

    fn try_eval_const_int_typed(
        &mut self,
        expr: &Expr,
        expected_kind: Option<IntKind>,
        pending_consts: Option<PendingConsts<'_, '_>>,
    ) -> Option<(i128, Option<IntKind>)> {
        match &expr.kind {
            ExprKind::IntLit(v) => Some((i128::try_from(*v).ok()?, expected_kind)),
            ExprKind::Group(inner) => {
                self.try_eval_const_int_typed(inner, expected_kind, pending_consts)
            }
            ExprKind::Ident(id) => {
                let cid = *self.const_map.get(&id.name)?;
                let c_kind = if let Some((const_ast, _)) = pending_consts {
                    Self::declared_int_kind(const_ast[cid.0].1.ty.as_ref())
                } else {
                    self.const_infos[cid.0].ty.as_int()
                };
                let v = if let Some((const_ast, state)) = pending_consts {
                    self.eval_const_decl_int(cid.0, const_ast, state)?
                } else {
                    match &self.const_infos[cid.0].const_val {
                        Some(ConstValue::Int(v)) => *v,
                        _ => return None,
                    }
                };
                Some((v, c_kind.or(expected_kind)))
            }
            ExprKind::Call { callee, args } if args.len() == 1 => {
                let ExprKind::Ident(id) = &callee.kind else {
                    return None;
                };
                let target_k = IntKind::from_name(&id.name)?;
                let (v, _) = self.try_eval_const_int_typed(
                    &args[0].value,
                    Some(target_k),
                    pending_consts,
                )?;
                let conv = if target_k.is_wrapping() {
                    target_k.wrap_value(v)
                } else if target_k.fits_i128(v) {
                    v
                } else {
                    return None;
                };
                Some((conv, Some(target_k)))
            }
            ExprKind::Unary { op, expr: inner } => {
                let (v, inner_k) =
                    self.try_eval_const_int_typed(inner, expected_kind, pending_consts)?;
                let k = inner_k.or(expected_kind);
                let out = match op {
                    UnaryOp::Neg => v.checked_neg()?,
                    UnaryOp::BitNot => match k {
                        Some(ik) if !ik.is_signed() => ik.wrap_value(!v),
                        _ => !v,
                    },
                    UnaryOp::Not => return None,
                };
                Some((out, k))
            }
            ExprKind::Binary { op, lhs, rhs } => {
                let ((a, lk), (b, rk)) = if let Some((const_ast, state)) = pending_consts {
                    let l = self.try_eval_const_int_typed(
                        lhs,
                        expected_kind,
                        Some((const_ast, state)),
                    )?;
                    let r = self.try_eval_const_int_typed(
                        rhs,
                        expected_kind,
                        Some((const_ast, state)),
                    )?;
                    (l, r)
                } else {
                    let l = self.try_eval_const_int_typed(lhs, expected_kind, None)?;
                    let r = self.try_eval_const_int_typed(rhs, expected_kind, None)?;
                    (l, r)
                };
                let k = match (lk, rk, expected_kind) {
                    (Some(a_k), Some(b_k), _) => IntKind::common_widened(a_k, b_k).or(expected_kind),
                    (Some(k), None, _) | (None, Some(k), _) => Some(k),
                    (None, None, ek) => ek,
                };
                if let Some(wk) = k
                    && wk.is_wrapping()
                {
                    let res = eval_wrapping_binary_int(*op, wk, a, b)?;
                    return Some((res, Some(wk)));
                }
                let out = match op {
                    BinaryOp::Add => a.checked_add(b)?,
                    BinaryOp::Sub => a.checked_sub(b)?,
                    BinaryOp::Mul => a.checked_mul(b)?,
                    BinaryOp::Div => {
                        if b == 0 {
                            return None;
                        }
                        if let Some(ik) = k
                            && ik.is_signed()
                            && a == ik.min_value()
                            && b == -1
                        {
                            return None;
                        }
                        a.checked_div(b)?
                    }
                    BinaryOp::Rem => {
                        if b == 0 {
                            return None;
                        }
                        if let Some(ik) = k
                            && ik.is_signed()
                            && a == ik.min_value()
                            && b == -1
                        {
                            return None;
                        }
                        a.checked_rem(b)?
                    }
                    BinaryOp::BitAnd => a & b,
                    BinaryOp::BitOr => a | b,
                    BinaryOp::BitXor => a ^ b,
                    BinaryOp::Shl => {
                        let sh = u32::try_from(b).ok()?;
                        if let Some(ik) = k
                            && sh >= ik.bit_width()
                        {
                            return None;
                        }
                        a.checked_shl(sh)?
                    }
                    BinaryOp::Shr => {
                        let sh = u32::try_from(b).ok()?;
                        if let Some(ik) = k
                            && sh >= ik.bit_width()
                        {
                            return None;
                        }
                        a.checked_shr(sh)?
                    }
                    _ => return None,
                };
                Some((out, k))
            }
            _ => None,
        }
    }

    fn resolve_type(&mut self, ty_expr: &TypeExpr) -> Type {
        self.resolve_type_inner(ty_expr, false)
    }

    fn resolve_type_inner(&mut self, ty_expr: &TypeExpr, allow_void: bool) -> Type {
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
                        "Option" => {
                            self.errors.push(
                                SemaError::new("`Option` needs a type argument", ident.span)
                                    .with_fix("write `Option[T]`"),
                            );
                            Type::Error
                        }
                        "Result" => {
                            self.errors.push(
                                SemaError::new("`Result` needs two type arguments", ident.span)
                                    .with_fix("write `Result[T, E]`"),
                            );
                            Type::Error
                        }
                        "Atomic" => {
                            self.errors.push(
                                SemaError::new("`Atomic` needs a type argument", ident.span)
                                    .with_fix("write `Atomic[int]`"),
                            );
                            Type::Error
                        }
                        "Lock" => {
                            self.errors.push(
                                SemaError::new("`Lock` needs a type argument", ident.span)
                                    .with_fix("write `Lock[T]`"),
                            );
                            Type::Error
                        }
                        "AllocError" => Type::Enum(self.ensure_alloc_error_enum()),
                        other => {
                            if let Some(&sid) = self.struct_map.get(other) {
                                Type::Struct(sid)
                            } else if let Some(&eid) = self.enum_map.get(other) {
                                Type::Enum(eid)
                            } else {
                                self.errors.push(
                                    SemaError::new(
                                        format!("unknown type `{other}`"),
                                        ident.span,
                                    )
                                    .with_fix(format!(
                                        "define `struct {other} {{ ... }}` or `enum {other} {{ ... }}`, or check the spelling"
                                    )),
                                );
                                Type::Error
                            }
                        }
                    }
                }
            }
            TypeKind::Generic(gty) => match gty.name.name.as_str() {
                "Option" => {
                    if gty.args.len() != 1 {
                        self.errors.push(
                            SemaError::new(
                                format!(
                                    "`Option` takes 1 type argument, but got {}",
                                    gty.args.len()
                                ),
                                ty_expr.span,
                            )
                            .with_fix("write `Option[T]`"),
                        );
                        return Type::Error;
                    }
                    let inner = self.resolve_type_inner(&gty.args[0], false);
                    if inner.is_error() {
                        Type::Error
                    } else {
                        Type::Option(Box::new(inner))
                    }
                }
                "Result" => {
                    if gty.args.len() != 2 {
                        self.errors.push(
                            SemaError::new(
                                format!(
                                    "`Result` takes 2 type arguments, but got {}",
                                    gty.args.len()
                                ),
                                ty_expr.span,
                            )
                            .with_fix("write `Result[T, E]`"),
                        );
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
                    if gty.args.len() != 1 {
                        self.errors.push(
                            SemaError::new(
                                format!(
                                    "`Atomic` takes 1 type argument, but got {}",
                                    gty.args.len()
                                ),
                                ty_expr.span,
                            )
                            .with_fix("write `Atomic[int]`"),
                        );
                        return Type::Error;
                    }
                    let inner = self.resolve_type_inner(&gty.args[0], false);
                    if inner.is_error() {
                        Type::Error
                    } else if matches!(inner, Type::Int(_) | Type::Bool) {
                        Type::Atomic(Box::new(inner))
                    } else {
                        let name = self.type_name(&inner);
                        self.errors.push(
                            SemaError::new(
                                format!("`Atomic` only supports integer types and `bool`, got `{name}`"),
                                gty.args[0].span,
                            )
                            .with_fix(format!("use `Lock[{name}]` for non-scalar shared state")),
                        );
                        Type::Error
                    }
                }
                "Lock" => {
                    if gty.args.len() != 1 {
                        self.errors.push(
                            SemaError::new(
                                format!(
                                    "`Lock` takes 1 type argument, but got {}",
                                    gty.args.len()
                                ),
                                ty_expr.span,
                            )
                            .with_fix("write `Lock[T]`"),
                        );
                        return Type::Error;
                    }
                    let inner = self.resolve_type_inner(&gty.args[0], false);
                    if inner.is_error() {
                        Type::Error
                    } else {
                        Type::Lock(Box::new(inner))
                    }
                }
                other => {
                    self.errors.push(
                        SemaError::new(
                            format!("`{other}` does not take type arguments"),
                            ty_expr.span,
                        )
                        .with_fix(format!(
                            "write `{other}` without `[...]`; only `Option[T]`, `Result[T, E]`, `Atomic[T]`, and `Lock[T]` take type arguments"
                        )),
                    );
                    Type::Error
                }
            },
            TypeKind::View { elem } => {
                let inner = self.resolve_type_inner(elem, false);
                if inner.is_error() {
                    Type::Error
                } else {
                    Type::View(Box::new(inner))
                }
            }
            TypeKind::List { elem } => {
                let inner = self.resolve_type_inner(elem, false);
                if inner.is_error() {
                    Type::Error
                } else {
                    Type::List(Box::new(inner))
                }
            }
            TypeKind::Ref { inner } => {
                let resolved = self.resolve_type_inner(inner, false);
                if resolved.is_error() {
                    Type::Error
                } else {
                    Type::Ref(Box::new(resolved))
                }
            }
            TypeKind::Weak { inner } => {
                let resolved = self.resolve_type_inner(inner, false);
                if resolved.is_error() {
                    Type::Error
                } else {
                    Type::Weak(Box::new(resolved))
                }
            }
            TypeKind::Fn(ft) => {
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
                    Some(rt) => self.resolve_type_inner(rt, true),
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
            TypeKind::Array { len, elem } => {
                let elem_ty = self.resolve_type_inner(elem, false);
                let Some(n) = self.try_eval_const_int(len, None) else {
                    self.errors.push(
                        SemaError::new(
                            "array length must be known at compile time",
                            len.span,
                        )
                        .with_fix("use a number or `const` expression"),
                    );
                    return Type::Error;
                };
                if n < 0 {
                    self.errors.push(
                        SemaError::new(
                            format!("array length cannot be negative (`{n}`)"),
                            len.span,
                        )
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
                            "field `{}` is already defined on struct `{}`",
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

    fn resolve_enum_variants(&mut self, eid: EnumId, decl: &EnumDecl) {
        if decl.variants.is_empty() {
            self.errors.push(
                SemaError::new(
                    format!("enum `{}` must have at least one case", decl.name.name),
                    decl.name.span,
                )
                .with_fix(format!(
                    "add at least one case inside `enum {} {{ ... }}`",
                    decl.name.name
                )),
            );
            return;
        }
        let mut seen_variants: HashMap<String, Span> = HashMap::new();
        let mut variants = Vec::with_capacity(decl.variants.len());

        for variant in &decl.variants {
            if let Some(&prev_span) = seen_variants.get(&variant.name.name) {
                self.errors.push(
                    SemaError::new(
                        format!(
                            "variant `{}` is already defined on enum `{}`",
                            variant.name.name, decl.name.name
                        ),
                        variant.name.span,
                    )
                    .with_secondary(prev_span, "first defined here")
                    .with_fix("rename or remove the duplicate variant"),
                );
                continue;
            }
            seen_variants.insert(variant.name.name.clone(), variant.name.span);

            let mut seen_fields: HashMap<String, Span> = HashMap::new();
            let mut fields = Vec::with_capacity(variant.fields.len());
            for field in &variant.fields {
                if let Some(&prev_span) = seen_fields.get(&field.name.name) {
                    self.errors.push(
                        SemaError::new(
                            format!(
                                "field `{}` is already defined on `{}.{}`",
                                field.name.name, decl.name.name, variant.name.name
                            ),
                            field.name.span,
                        )
                        .with_secondary(prev_span, "first defined here")
                        .with_fix("rename one of the fields"),
                    );
                    continue;
                }
                seen_fields.insert(field.name.name.clone(), field.name.span);
                let ty = self.resolve_type(&field.ty);
                fields.push(HirEnumField {
                    name: field.name.name.clone(),
                    ty,
                    span: field.span,
                });
            }

            variants.push(HirEnumVariant {
                name: variant.name.name.clone(),
                fields,
                span: variant.span,
            });
        }

        self.enum_defs[eid.0].variants = variants;
    }

    fn check_recursive_types(&mut self) {
        let s_count = self.struct_defs.len();
        let e_count = self.enum_defs.len();
        let mut s_state = vec![EvalState::Unvisited; s_count];
        let mut e_state = vec![EvalState::Unvisited; e_count];
        let mut reported = HashSet::new();

        for i in 0..s_count {
            if s_state[i] == EvalState::Unvisited {
                self.visit_type_owner_for_cycles(
                    TypeOwner::Struct(StructId(i)),
                    &mut s_state,
                    &mut e_state,
                    &mut reported,
                );
            }
        }
        for i in 0..e_count {
            if e_state[i] == EvalState::Unvisited {
                self.visit_type_owner_for_cycles(
                    TypeOwner::Enum(EnumId(i)),
                    &mut s_state,
                    &mut e_state,
                    &mut reported,
                );
            }
        }
    }

    fn collect_value_deps(ty: &Type, out: &mut Vec<TypeOwner>) {
        match ty {
            Type::Struct(sid) => out.push(TypeOwner::Struct(*sid)),
            Type::Enum(eid) => out.push(TypeOwner::Enum(*eid)),
            Type::Array { elem, .. } | Type::Option(elem) | Type::Lock(elem) => {
                Self::collect_value_deps(elem, out)
            }
            Type::Result { ok, err } => {
                Self::collect_value_deps(ok, out);
                Self::collect_value_deps(err, out);
            }
            _ => {}
        }
    }

    /// `TYP-19`: Conservative type-level leak check.
    ///
    /// Read-only `ref` values cannot form a reference cycle on their own.
    /// A compile error is emitted when any cycle in the type graph passes
    /// through both a `ref` and a changeable interior (`Lock` / `Atomic`)
    /// with no `weak` breaking the cycle.
    fn check_ref_leak_cycles(&mut self) {
        // Build directed edges: owner -> (target, passed_ref, passed_mut_cell, span)
        let mut edges: HashMap<TypeOwner, Vec<(TypeOwner, bool, bool, Span)>> = HashMap::new();
        for sid in 0..self.struct_defs.len() {
            let owner = TypeOwner::Struct(StructId(sid));
            let mut out = Vec::new();
            for field in &self.struct_defs[sid].fields {
                Self::collect_ref_cycle_edges(&field.ty, false, false, field.span, &mut out);
            }
            edges.insert(owner, out);
        }
        for eid in 0..self.enum_defs.len() {
            let owner = TypeOwner::Enum(EnumId(eid));
            let mut out = Vec::new();
            for v in &self.enum_defs[eid].variants {
                for field in &v.fields {
                    Self::collect_ref_cycle_edges(&field.ty, false, false, field.span, &mut out);
                }
            }
            edges.insert(owner, out);
        }

        let mut all_owners = Vec::new();
        for sid in 0..self.struct_defs.len() {
            all_owners.push(TypeOwner::Struct(StructId(sid)));
        }
        for eid in 0..self.enum_defs.len() {
            all_owners.push(TypeOwner::Enum(EnumId(eid)));
        }

        let mut reported: HashSet<TypeOwner> = HashSet::new();
        for start in all_owners {
            if reported.contains(&start) {
                continue;
            }
            // BFS over (node, seen_ref, seen_mut_cell) keeping the first offending span on `start`.
            let mut visited: HashSet<(TypeOwner, bool, bool)> = HashSet::new();
            let mut queue: Vec<(TypeOwner, bool, bool, Span)> = Vec::new();
            if let Some(out_edges) = edges.get(&start) {
                for &(dst, r, m, span) in out_edges {
                    if visited.insert((dst, r, m)) {
                        queue.push((dst, r, m, span));
                    }
                }
            }
            let mut head = 0usize;
            while head < queue.len() {
                let (cur, seen_ref, seen_mut, first_span) = queue[head];
                head += 1;
                if cur == start && seen_ref && seen_mut {
                    reported.insert(start);
                    let name = match start {
                        TypeOwner::Struct(sid) => self.struct_names[sid.0].clone(),
                        TypeOwner::Enum(eid) => self.enum_names[eid.0].clone(),
                    };
                    self.errors.push(
                        SemaError::new(
                            format!(
                                "`{name}` can form a reference cycle through `ref` and `Lock` that would leak memory"
                            ),
                            first_span,
                        )
                        .with_note(
                            "read-only `ref` cannot form a cycle, but a mutable cell (`Lock`/`Atomic`) inside a `ref` cycle can keep objects alive forever",
                        )
                        .with_fix(format!(
                            "use `weak {name}` on the back-pointer to break the cycle, or store nodes in a `Pool`"
                        )),
                    );
                    break;
                }
                if let Some(next_edges) = edges.get(&cur) {
                    for &(dst, r, m, _) in next_edges {
                        let nr = seen_ref || r;
                        let nm = seen_mut || m;
                        if visited.insert((dst, nr, nm)) {
                            queue.push((dst, nr, nm, first_span));
                        }
                    }
                }
            }
        }
    }

    fn collect_ref_cycle_edges(
        ty: &Type,
        seen_ref: bool,
        seen_mut: bool,
        span: Span,
        out: &mut Vec<(TypeOwner, bool, bool, Span)>,
    ) {
        match ty {
            // `weak` breaks strong reference cycles.
            Type::Weak(_) => {}
            Type::Ref(inner) => {
                Self::collect_ref_cycle_edges(inner, true, seen_mut, span, out);
            }
            Type::Lock(inner) | Type::Atomic(inner) => {
                Self::collect_ref_cycle_edges(inner, seen_ref, true, span, out);
            }
            Type::List(inner) | Type::Array { elem: inner, .. } | Type::Option(inner) | Type::View(inner) => {
                Self::collect_ref_cycle_edges(inner, seen_ref, seen_mut, span, out);
            }
            Type::Result { ok, err } => {
                Self::collect_ref_cycle_edges(ok, seen_ref, seen_mut, span, out);
                Self::collect_ref_cycle_edges(err, seen_ref, seen_mut, span, out);
            }
            Type::Struct(sid) => {
                out.push((TypeOwner::Struct(*sid), seen_ref, seen_mut, span));
            }
            Type::Enum(eid) => {
                out.push((TypeOwner::Enum(*eid), seen_ref, seen_mut, span));
            }
            _ => {}
        }
    }

    fn check_global_decl(&mut self, gid: GlobalId, decl: &GlobalDecl) -> HirGlobal {
        let declared_ty = decl.ty.as_ref().map(|t| self.resolve_type(t));
        let mut ctx = FnContext::new(None, None, Type::Void);
        let raw_val = self.check_expr(&decl.value, declared_ty.as_ref(), &mut ctx);
        let val = if let Some(ref dt) = declared_ty {
            self.coerce_or_error(raw_val, dt)
        } else {
            raw_val
        };
        let final_ty = declared_ty.unwrap_or_else(|| val.ty.clone());

        if !final_ty.is_error() {
            if contains_capability(&final_ty, &self.struct_defs, &self.enum_defs) {
                self.errors.push(
                    SemaError::new(
                        format!(
                            "top-level `mut` global `{}` cannot hold a capability",
                            decl.name.name
                        ),
                        decl.span,
                    )
                    .with_note("capabilities must be passed explicitly from `main(env: Env)`")
                    .with_fix("remove the global and pass the capability as a parameter"),
                );
            } else if !matches!(final_ty, Type::Atomic(_) | Type::Lock(_)) {
                let ty_name = self.type_name(&final_ty);
                self.errors.push(
                    SemaError::new(
                        format!(
                            "top-level `mut` global `{}` must be `Atomic[T]` or `Lock[T]`, got `{ty_name}`",
                            decl.name.name
                        ),
                        decl.span,
                    )
                    .with_note("unsynchronized mutable globals are not allowed")
                    .with_fix(format!(
                        "wrap it in `Atomic[{ty_name}]` or `Lock[{ty_name}]`, or use `const` if it does not change"
                    )),
                );
            }
        }

        self.global_infos[gid.0].ty = final_ty.clone();
        HirGlobal {
            id: gid,
            vis: decl.vis,
            name: decl.name.name.clone(),
            ty: final_ty,
            value: val,
            span: decl.span,
        }
    }

    /// Ensures `[..]T`, `ref T`, `weak T`, `Lock[T]`, `enum`, and `[N]T` in struct/enum definitions
    /// never hold views (including view structs) or capabilities (`TYP-09`, `TYP-10`, `TYP-19`).
    fn check_storable_container_fields(&mut self) {
        let mut checks: Vec<(Span, Type)> = Vec::new();
        let mut enum_view_checks: Vec<(Span, Type)> = Vec::new();
        for s in &self.struct_defs {
            for f in &s.fields {
                checks.push((f.span, f.ty.clone()));
            }
        }
        for e in &self.enum_defs {
            for v in &e.variants {
                for f in &v.fields {
                    checks.push((f.span, f.ty.clone()));
                    enum_view_checks.push((f.span, f.ty.clone()));
                }
            }
        }
        for (span, ty) in checks {
            self.check_type_container_rules(&ty, span);
        }
        for (span, ty) in enum_view_checks {
            if is_view_type(&ty, &self.struct_defs, &self.enum_defs) {
                let name = self.type_name(&ty);
                self.errors.push(
                    SemaError::new(
                        format!("enum variant cannot store view type `{name}`"),
                        span,
                    )
                    .with_note("views are temporary borrows and cannot be stored in enums")
                    .with_fix("use an owned type instead of a view, or use `Option[[]T]`"),
                );
            }
        }
    }

    fn type_can_reach_mut_fn(
        &self,
        ty: &Type,
        seen_mut: bool,
        visiting: &mut HashSet<(TypeOwner, bool)>,
    ) -> bool {
        match ty {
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
            _ => false,
        }
    }

    /// Returns true if cloning `ty` by value would shallow-copy a `fn(...)` closure environment
    /// (closures behind `ref` are safe because cloning `ref` only bumps the refcount).
    fn type_contains_unboxed_fn(&self, ty: &Type) -> bool {
        let mut visiting = HashSet::new();
        self.type_contains_unboxed_fn_inner(ty, &mut visiting)
    }

    fn type_contains_unboxed_fn_inner(
        &self,
        ty: &Type,
        visiting: &mut HashSet<TypeOwner>,
    ) -> bool {
        match ty {
            Type::Fn { .. } => true,
            Type::Ref(_) | Type::Weak(_) => false,
            Type::List(inner)
            | Type::Array { elem: inner, .. }
            | Type::Option(inner)
            | Type::View(inner)
            | Type::Lock(inner)
            | Type::Atomic(inner) => self.type_contains_unboxed_fn_inner(inner, visiting),
            Type::Result { ok, err } => {
                self.type_contains_unboxed_fn_inner(ok, visiting)
                    || self.type_contains_unboxed_fn_inner(err, visiting)
            }
            Type::Struct(sid) => {
                if !visiting.insert(TypeOwner::Struct(*sid)) {
                    return false;
                }
                self.struct_defs[sid.0]
                    .fields
                    .iter()
                    .any(|f| self.type_contains_unboxed_fn_inner(&f.ty, visiting))
            }
            Type::Enum(eid) => {
                if !visiting.insert(TypeOwner::Enum(*eid)) {
                    return false;
                }
                self.enum_defs[eid.0].variants.iter().any(|v| {
                    v.fields
                        .iter()
                        .any(|f| self.type_contains_unboxed_fn_inner(&f.ty, visiting))
                })
            }
            _ => false,
        }
    }

    fn check_type_container_rules(&mut self, ty: &Type, span: Span) {
        match ty {
            Type::List(inner) => {
                if is_view_type(inner, &self.struct_defs, &self.enum_defs) {
                    let name = self.type_name(inner);
                    self.errors.push(
                        SemaError::new(
                            format!("list `[..]{name}` cannot store view type `{name}`"),
                            span,
                        )
                        .with_note("views are temporary borrows and cannot be stored in owned containers")
                        .with_fix("use an owned type instead of a view"),
                    );
                } else if contains_capability(inner, &self.struct_defs, &self.enum_defs) {
                    self.errors.push(
                        SemaError::new("list `[..]T` cannot store a capability", span)
                            .with_fix("pass capabilities explicitly as parameters"),
                    );
                } else {
                    self.check_type_container_rules(inner, span);
                }
            }
            Type::Ref(inner) | Type::Weak(inner) => {
                let kw = if matches!(ty, Type::Ref(_)) { "ref" } else { "weak" };
                if is_view_type(inner, &self.struct_defs, &self.enum_defs) {
                    let name = self.type_name(inner);
                    self.errors.push(
                        SemaError::new(
                            format!("`{kw} {name}` cannot store view type `{name}`"),
                            span,
                        )
                        .with_note("views are temporary borrows and cannot be stored in `ref` or `weak`")
                        .with_fix("use an owned type instead of a view"),
                    );
                } else if contains_capability(inner, &self.struct_defs, &self.enum_defs) {
                    self.errors.push(
                        SemaError::new(format!("`{kw}` cannot store a capability"), span)
                            .with_fix("pass capabilities explicitly as parameters"),
                    );
                } else if matches!(ty, Type::Ref(_))
                    && self.type_can_reach_mut_fn(inner, false, &mut HashSet::new())
                {
                    let name = self.type_name(inner);
                    self.errors.push(
                        SemaError::new(
                            format!(
                                "`ref {name}` can form a reference cycle through `Lock` and a closure (`fn(...)`) that would leak memory"
                            ),
                            span,
                        )
                        .with_note("an `own` closure inside a `Lock` can capture this `ref` and keep it alive forever")
                        .with_fix("break the cycle with `weak` or store nodes in a `Pool`"),
                    );
                } else {
                    self.check_type_container_rules(inner, span);
                }
            }
            Type::Lock(inner) => {
                if is_view_type(inner, &self.struct_defs, &self.enum_defs) {
                    let name = self.type_name(inner);
                    self.errors.push(
                        SemaError::new(
                            format!("`Lock[{name}]` cannot store view type `{name}`"),
                            span,
                        )
                        .with_fix("use an owned type inside `Lock`"),
                    );
                } else if contains_capability(inner, &self.struct_defs, &self.enum_defs) {
                    self.errors.push(
                        SemaError::new("`Lock` cannot store a capability", span)
                            .with_fix("pass capabilities explicitly as parameters"),
                    );
                } else {
                    self.check_type_container_rules(inner, span);
                }
            }
            Type::Array { elem, .. } => {
                if is_view_type(elem, &self.struct_defs, &self.enum_defs) {
                    let name = self.type_name(elem);
                    self.errors.push(
                        SemaError::new(
                            format!("array cannot store view type `{name}`"),
                            span,
                        )
                        .with_note("views are temporary borrows and cannot be stored in arrays")
                        .with_fix("use an owned type instead of a view"),
                    );
                } else {
                    self.check_type_container_rules(elem, span);
                }
            }
            Type::View(elem) | Type::Option(elem) => {
                self.check_type_container_rules(elem, span);
            }
            Type::Result { ok, err } => {
                self.check_type_container_rules(ok, span);
                self.check_type_container_rules(err, span);
            }
            _ => {}
        }
    }

    fn visit_type_owner_for_cycles(
        &mut self,
        owner: TypeOwner,
        s_state: &mut [EvalState],
        e_state: &mut [EvalState],
        reported: &mut HashSet<TypeOwner>,
    ) {
        match owner {
            TypeOwner::Struct(sid) => s_state[sid.0] = EvalState::Visiting,
            TypeOwner::Enum(eid) => e_state[eid.0] = EvalState::Visiting,
        }

        let member_types: Vec<(Span, Type)> = match owner {
            TypeOwner::Struct(sid) => self.struct_defs[sid.0]
                .fields
                .iter()
                .map(|f| (f.span, f.ty.clone()))
                .collect(),
            TypeOwner::Enum(eid) => self.enum_defs[eid.0]
                .variants
                .iter()
                .flat_map(|v| v.fields.iter().map(|f| (f.span, f.ty.clone())))
                .collect(),
        };

        for (span, ty) in member_types {
            let mut deps = Vec::new();
            Self::collect_value_deps(&ty, &mut deps);
            for dep in deps {
                let dep_state = match dep {
                    TypeOwner::Struct(sid) => s_state[sid.0],
                    TypeOwner::Enum(eid) => e_state[eid.0],
                };
                match dep_state {
                    EvalState::Visiting => {
                        if reported.insert(owner) {
                            let (kind_str, name) = match owner {
                                TypeOwner::Struct(sid) => ("struct", self.struct_names[sid.0].clone()),
                                TypeOwner::Enum(eid) => ("enum", self.enum_names[eid.0].clone()),
                            };
                            self.errors.push(
                                SemaError::new(
                                    format!(
                                        "{kind_str} `{name}` contains itself directly and would have infinite size"
                                    ),
                                    span,
                                )
                                .with_fix(format!(
                                    "use a view `[]{name}` instead of embedding `{name}` directly"
                                )),
                            );
                        }
                    }
                    EvalState::Unvisited => {
                        self.visit_type_owner_for_cycles(dep, s_state, e_state, reported);
                    }
                    EvalState::Done => {}
                }
            }
        }

        match owner {
            TypeOwner::Struct(sid) => s_state[sid.0] = EvalState::Done,
            TypeOwner::Enum(eid) => e_state[eid.0] = EvalState::Done,
        }
    }

    fn collect_const_deps(&self, expr: &Expr, deps: &mut Vec<usize>) {
        let mut stack = vec![expr];
        while let Some(e) = stack.pop() {
            match &e.kind {
                ExprKind::Ident(id) => {
                    if let Some(&cid) = self.const_map.get(&id.name)
                        && !deps.contains(&cid.0)
                    {
                        deps.push(cid.0);
                    }
                }
                ExprKind::Group(inner)
                | ExprKind::Unary { expr: inner, .. }
                | ExprKind::Try(inner)
                | ExprKind::Ref(inner)
                | ExprKind::Weak(inner) => stack.push(inner),
                ExprKind::Closure(_) => {}
                ExprKind::Binary { lhs, rhs, .. } => {
                    stack.push(rhs);
                    stack.push(lhs);
                }
                ExprKind::Call { callee, args } => {
                    for arg in args.iter().rev() {
                        stack.push(&arg.value);
                    }
                    stack.push(callee);
                }
                ExprKind::MethodCall { receiver, args, .. } => {
                    for arg in args.iter().rev() {
                        stack.push(&arg.value);
                    }
                    stack.push(receiver);
                }
                ExprKind::Field { object, .. } => stack.push(object),
                ExprKind::Index { object, index } => {
                    stack.push(index);
                    stack.push(object);
                }
                ExprKind::ArrayLit(elems) => {
                    for elem in elems.iter().rev() {
                        stack.push(elem);
                    }
                }
                ExprKind::StructLit { fields, .. } => {
                    for f in fields.iter().rev() {
                        stack.push(&f.value);
                    }
                }
                ExprKind::StringInterp(parts) => {
                    for p in parts.iter().rev() {
                        if let StringPart::Expr(inner) = p {
                            stack.push(inner);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    fn check_const_in_order(
        &mut self,
        idx: usize,
        const_ast: &[(ConstId, &ConstDecl)],
        declared_const_tys: &[Option<Type>],
        const_deps: &[Vec<usize>],
        state: &mut [EvalState],
        slots: &mut [Option<HirConst>],
    ) {
        match state[idx] {
            EvalState::Done => return,
            EvalState::Visiting => {
                let (cid, decl) = const_ast[idx];
                // Avoid duplicate cycle error if Pass 2a already emitted one for this const.
                let already_reported = self
                    .errors
                    .iter()
                    .any(|e| e.span == decl.name.span && e.message.contains("cycle"));
                if !already_reported {
                    self.errors.push(
                        SemaError::new(
                            format!("constant `{}` refers to itself in a cycle", decl.name.name),
                            decl.name.span,
                        )
                        .with_fix(format!(
                            "define `{}` without depending on itself",
                            decl.name.name
                        )),
                    );
                }
                self.const_infos[cid.0].ty = Type::Error;
                return;
            }
            EvalState::Unvisited => {}
        }

        state[idx] = EvalState::Visiting;
        for &dep in &const_deps[idx] {
            self.check_const_in_order(
                dep,
                const_ast,
                declared_const_tys,
                const_deps,
                state,
                slots,
            );
        }
        let (cid, decl) = const_ast[idx];
        let hc = self.check_const_decl(cid, decl, declared_const_tys[idx].clone());
        slots[idx] = Some(hc);
        state[idx] = EvalState::Done;
    }

    fn check_const_decl(
        &mut self,
        cid: ConstId,
        decl: &ConstDecl,
        declared_ty: Option<Type>,
    ) -> HirConst {
        if let Some(ref ty) = declared_ty
            && contains_capability(ty, &self.struct_defs, &self.enum_defs)
        {
            self.errors.push(
                SemaError::new(
                    format!("`{}` cannot be stored in a `const`", self.type_name(ty)),
                    decl.name.span,
                )
                .with_note("capabilities like `Env` and `Out` are passed at runtime")
                .with_fix("pass it as a parameter from `main(env: Env)`"),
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
        if contains_capability(&ty, &self.struct_defs, &self.enum_defs) && decl.ty.is_none() {
            self.errors.push(
                SemaError::new(
                    format!("`{}` cannot be stored in a `const`", self.type_name(&ty)),
                    decl.name.span,
                )
                .with_note("capabilities like `Env` and `Out` are passed at runtime")
                .with_fix("pass it as a parameter from `main(env: Env)`"),
            );
        }

        let is_valid_const = self.validate_const_expr(&final_ty, &decl.name.name);
        let const_val = if is_valid_const {
            self.eval_hir_const_value(&final_ty)
        } else {
            None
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

    fn validate_const_expr(&mut self, expr: &HirExpr, const_name: &str) -> bool {
        if expr.ty.is_error() {
            return false;
        }
        match &expr.kind {
            HirExprKind::IntLit(_)
            | HirExprKind::BoolLit(_)
            | HirExprKind::StringLit(_)
            | HirExprKind::Const(_)
            | HirExprKind::ArrayZero { .. }
            | HirExprKind::OptionNone => true,
            HirExprKind::Error => false,
            HirExprKind::Widen { expr: inner, .. }
            | HirExprKind::Convert { expr: inner, .. }
            | HirExprKind::Unary { expr: inner, .. }
            | HirExprKind::OptionSome(inner)
            | HirExprKind::ResultErr(inner) => self.validate_const_expr(inner, const_name),
            HirExprKind::ResultOk(inner) => inner
                .as_deref()
                .is_none_or(|e| self.validate_const_expr(e, const_name)),
            HirExprKind::Binary { lhs, rhs, .. } => {
                let l = self.validate_const_expr(lhs, const_name);
                let r = self.validate_const_expr(rhs, const_name);
                if l && r && expr.ty == Type::Bool && self.eval_hir_const_value(expr).is_none() {
                    self.errors.push(
                        SemaError::new(
                            format!("constant `{const_name}` cannot be evaluated at compile time"),
                            expr.span,
                        )
                        .with_fix("use only scalar literals, constants, and constant operations"),
                    );
                    return false;
                }
                l && r
            }
            HirExprKind::ArrayLit(elems) => {
                let mut ok = true;
                for e in elems {
                    if !self.validate_const_expr(e, const_name) {
                        ok = false;
                    }
                }
                ok
            }
            HirExprKind::StructLit { fields, .. } => {
                let mut ok = true;
                for (_, e) in fields {
                    if !self.validate_const_expr(e, const_name) {
                        ok = false;
                    }
                }
                ok
            }
            HirExprKind::EnumVariant { args, .. } => {
                let mut ok = true;
                for a in args {
                    if !self.validate_const_expr(a, const_name) {
                        ok = false;
                    }
                }
                ok
            }
            _ => {
                self.errors.push(
                    SemaError::new(
                        format!("constant `{const_name}` must be known at compile time"),
                        expr.span,
                    )
                    .with_fix("use literals, other constants, or constant expressions"),
                );
                false
            }
        }
    }

    fn eval_hir_const_value(&self, expr: &HirExpr) -> Option<ConstValue> {
        match &expr.kind {
            HirExprKind::IntLit(v) => Some(ConstValue::Int(*v)),
            HirExprKind::BoolLit(b) => Some(ConstValue::Bool(*b)),
            HirExprKind::StringLit(s) => Some(ConstValue::String(s.clone())),
            HirExprKind::Const(cid) => self.const_infos[cid.0].const_val.clone(),
            HirExprKind::Unary {
                op: UnaryOp::Not,
                expr: inner,
            } => match self.eval_hir_const_value(inner)? {
                ConstValue::Bool(b) => Some(ConstValue::Bool(!b)),
                _ => None,
            },
            HirExprKind::Binary { op, lhs, rhs } => match op {
                BinaryOp::And => match (
                    self.eval_hir_const_value(lhs)?,
                    self.eval_hir_const_value(rhs)?,
                ) {
                    (ConstValue::Bool(a), ConstValue::Bool(b)) => Some(ConstValue::Bool(a && b)),
                    _ => None,
                },
                BinaryOp::Or => match (
                    self.eval_hir_const_value(lhs)?,
                    self.eval_hir_const_value(rhs)?,
                ) {
                    (ConstValue::Bool(a), ConstValue::Bool(b)) => Some(ConstValue::Bool(a || b)),
                    _ => None,
                },
                BinaryOp::Lt | BinaryOp::LtEq | BinaryOp::Gt | BinaryOp::GtEq => {
                    let a = self.eval_hir_const_int(lhs)?;
                    let b = self.eval_hir_const_int(rhs)?;
                    let res = match op {
                        BinaryOp::Lt => a < b,
                        BinaryOp::LtEq => a <= b,
                        BinaryOp::Gt => a > b,
                        BinaryOp::GtEq => a >= b,
                        _ => unreachable!(),
                    };
                    Some(ConstValue::Bool(res))
                }
                BinaryOp::Eq | BinaryOp::NotEq => {
                    let a = self.eval_hir_const_value(lhs)?;
                    let b = self.eval_hir_const_value(rhs)?;
                    let eq = a == b;
                    Some(ConstValue::Bool(if *op == BinaryOp::Eq { eq } else { !eq }))
                }
                _ => self.eval_hir_const_int(expr).map(ConstValue::Int),
            },
            _ => self.eval_hir_const_int(expr).map(ConstValue::Int),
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
                            format!("parameter `{}` is already declared", p.name.name),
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
                mode: p.mode,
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
                SemaError::new(
                    "`main` can only take no parameters or `env: Env`",
                    decl.name.span,
                )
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
                .with_fix("remove the return type, or return `int`"),
            );
        }
    }

    // ---- Pass 3: Function bodies, statements, expressions -----------------

    fn check_fn_body(&mut self, fid: FnId, decl: &FnDecl) -> HirFn {
        let sig = self.fn_sigs[fid.0].clone();
        let mut ctx = FnContext::new(sig.owner, sig.receiver, sig.return_type.clone());

        let mut hir_params = Vec::with_capacity(sig.params.len());
        for p in &sig.params {
            let local_id = ctx.declare_with_mode(
                p.name.clone(),
                p.mutable,
                p.mode,
                p.ty.clone(),
                p.span,
                LocalOrigin::Param,
            );
            hir_params.push(HirParam {
                local_id,
                mutable: p.mutable,
                mode: p.mode,
                name: p.name.clone(),
                ty: p.ty.clone(),
                span: p.span,
            });
        }

        let body = self.check_block(&decl.body, &mut ctx, false);

        if !ctx.reported_implicit_return {
            for (idx, local) in ctx.locals.iter().enumerate() {
                if !ctx.local_used[idx]
                    && ctx.local_origins[idx] != LocalOrigin::Param
                    && local.name != "_"
                    && !local.ty.is_error()
                {
                    let mut err = SemaError::new(
                        format!("unused local variable `{}`", local.name),
                        local.span,
                    )
                    .with_fix("name it `_`");
                    if local.name.starts_with('_') {
                        err = err
                            .with_note("only `_` discards; a leading `_` is part of the name");
                    }
                    if !ctx.local_written[idx] && ctx.local_origins[idx] != LocalOrigin::ForMut {
                        err = err.with_safe_fix(
                            ctx.local_decl_spans[idx],
                            "_",
                            format!("renamed `{}` to `_`", local.name),
                        );
                    }
                    self.errors.push(err);
                }
            }

            if !matches!(sig.return_type, Type::Void | Type::Error) && !block_always_returns(&body)
            {
                let ret_name = self.type_name(&sig.return_type);
                self.errors.push(
                    SemaError::new(
                        format!(
                            "`{}` can reach the end without returning a `{ret_name}`",
                            sig.name
                        ),
                        decl.name.span,
                    )
                    .with_fix(format!(
                        "add `return ...` returning `{ret_name}` on every path"
                    )),
                );
            }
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
                let mut dup_decl = false;
                if name.name == "_" && *mutable {
                    self.errors.push(
                        SemaError::new("cannot mark `_` as `mut`", name.span)
                            .with_fix("write `_ := ...` without `mut`"),
                    );
                } else if name.name != "_"
                    && let Some(prev_id) = ctx.lookup_current_scope(&name.name)
                {
                    dup_decl = true;
                    ctx.mark_used(prev_id);
                    let prev_span = ctx.locals[prev_id.0].span;
                    self.errors.push(
                        SemaError::new(
                            format!("`{}` is already declared in this scope", name.name),
                            name.span,
                        )
                        .with_secondary(prev_span, "first declared here")
                        .with_fix(format!(
                            "reassign it with `{} = ...` or choose a different name",
                            name.name
                        )),
                    );
                }

                let hir_val = self.check_expr(value, None, ctx);
                let ty = if hir_val.ty == Type::Void {
                    if name.name != "_" {
                        let val_text = self.slice(value.span).to_string();
                        self.errors.push(
                            SemaError::new(
                                format!(
                                    "cannot store the result of a function that returns nothing in `{}`",
                                    name.name
                                ),
                                value.span,
                            )
                            .with_fix(format!("call `{val_text}` on its own line without `:=`")),
                        );
                    }
                    Type::Error
                } else {
                    hir_val.ty.clone()
                };

                if *mutable
                    && Self::type_is_or_opt_view(&ty)
                    && !self.expr_is_writable_view_source(&hir_val, ctx)
                {
                    self.errors.push(
                        SemaError::new(
                            format!(
                                "cannot bind read-only view to `mut {}`",
                                name.name
                            ),
                            stmt.span,
                        )
                        .with_note("writable `mut` views require a `mut` source buffer; returned views are always read-only")
                        .with_fix(format!(
                            "declare `{}` without `mut`, or slice a `mut` variable",
                            name.name
                        )),
                    );
                }

                let local = ctx.declare(name.name.clone(), *mutable, ty, name.span);
                if *mutable {
                    ctx.set_decl_span(local, Span::new(stmt.span.start, name.span.end));
                }
                if dup_decl {
                    ctx.mark_used(local);
                }
                HirStmtKind::LocalDecl {
                    local,
                    mutable: *mutable,
                    value: hir_val,
                }
            }
            StmtKind::Assign { target, op, value } => {
                // Plain assignment `x = v` does not count as reading `x` (unless `x` is a `for mut` binding).
                let saved_used = if *op == AssignOp::Assign
                    && let ExprKind::Ident(id) = &target.kind
                    && let Some(lid) = ctx.lookup(&id.name)
                    && ctx.local_origins[lid.0] != LocalOrigin::ForMut
                {
                    Some((lid, ctx.local_used[lid.0]))
                } else {
                    None
                };
                let hir_target = self.check_expr(target, None, ctx);
                if let Some((lid, was_used)) = saved_used {
                    ctx.local_used[lid.0] = was_used;
                    ctx.mark_written(lid);
                }
                if !hir_target.ty.is_error()
                    && let Err(err) = self.check_place_mutability(&hir_target, ctx)
                {
                    if let HirExprKind::Local(lid) = hir_target.kind {
                        ctx.mark_used(lid);
                    }
                    self.errors.push(*err);
                }
                self.mark_capture_mutated(&hir_target, ctx);

                let target_ty = hir_target.ty.clone();
                let hir_val = match op {
                    AssignOp::Assign => {
                        let v = self.check_expr(value, Some(&target_ty), ctx);
                        let coerced = self.coerce_or_error(v, &target_ty);
                        if Self::type_is_or_opt_view(&target_ty)
                            && !self.expr_is_writable_view_source(&coerced, ctx)
                        {
                            self.errors.push(
                                SemaError::new(
                                    "cannot assign a read-only view to a `mut` view variable",
                                    value.span,
                                )
                                .with_note("writable `mut` views require a `mut` source buffer; returned views are always read-only")
                                .with_fix("assign a slice of a `mut` buffer, or use a read-only binding"),
                            );
                        }
                        coerced
                    }
                    AssignOp::ShlAssign | AssignOp::ShrAssign => {
                        if !target_ty.is_error() && target_ty.as_int().is_none() {
                            self.errors.push(SemaError::new(
                                format!(
                                    "`{}` only works on integers, got `{}`",
                                    op.as_str(),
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
                                        "shift count must be an integer, got `{}`",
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
                                    "`{}` only works on integers, got `{}`",
                                    op.as_str(),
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
                                        .with_fix("use a non-zero divisor"),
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
            StmtKind::Switch(sw) => {
                HirStmtKind::Switch(Box::new(self.check_switch(sw, None, false, ctx)))
            }
            StmtKind::Defer(blk) => {
                let saved_loop = ctx.loop_depth;
                ctx.loop_depth = 0;
                ctx.defer_depth += 1;
                let hir_blk = self.check_block(blk, ctx, true);
                ctx.defer_depth -= 1;
                ctx.loop_depth = saved_loop;
                HirStmtKind::Defer(hir_blk)
            }
            StmtKind::With(w) => {
                let hir_val = self.check_expr(&w.value, None, ctx);
                if w.mutable
                    && !hir_val.ty.is_error()
                    && !matches!(hir_val.kind, HirExprKind::StructLit { .. })
                    && let Err(err) = self.check_place_mutability(&hir_val, ctx)
                {
                    self.errors.push(*err);
                }
                if w.mutable {
                    self.mark_capture_mutated(&hir_val, ctx);
                }
                ctx.push_scope();
                let origin = if w.mutable {
                    LocalOrigin::ForMut
                } else {
                    LocalOrigin::Other
                };
                let local = ctx.declare_with_origin(
                    w.name.name.clone(),
                    w.mutable,
                    hir_val.ty.clone(),
                    w.name.span,
                    origin,
                );
                let body = self.check_block(&w.body, ctx, false);
                ctx.pop_scope();
                HirStmtKind::With {
                    local,
                    mutable: w.mutable,
                    value: hir_val,
                    body,
                }
            }
            StmtKind::Assert { is_test, cond } => {
                let hir_cond = self.check_bool_condition(cond, "assert", ctx);
                self.check_assert_purity(&hir_cond);
                HirStmtKind::Assert {
                    is_test: *is_test,
                    cond: hir_cond,
                }
            }
            StmtKind::Return(opt_expr) => {
                if ctx.defer_depth > 0 {
                    self.errors.push(
                        SemaError::new("`return` is not allowed inside `defer`", stmt.span)
                            .with_fix("remove `return` from the deferred block"),
                    );
                    if let Some(expr) = opt_expr {
                        let _ = self.check_expr(expr, None, ctx);
                    }
                    HirStmtKind::Return(None)
                } else {
                    let expected_ret = ctx.return_type.clone();
                    match (opt_expr, &expected_ret) {
                        (None, Type::Void | Type::Error) => HirStmtKind::Return(None),
                        (None, _) => {
                            let ty_name = self.type_name(&expected_ret);
                            self.errors.push(
                                SemaError::new(
                                    format!("`return` needs a `{ty_name}` value"),
                                    stmt.span,
                                )
                                .with_fix(format!("write `return <value>` of type `{ty_name}`")),
                            );
                            HirStmtKind::Return(None)
                        }
                        (Some(expr), Type::Void) => {
                            let hir_e = self.check_expr(expr, None, ctx);
                            if !hir_e.ty.is_error() {
                                let found_name = self.type_name(&hir_e.ty);
                                self.errors.push(
                                    SemaError::new(
                                        "this function does not return a value",
                                        expr.span,
                                    )
                                    .with_fix(format!(
                                        "write `return` alone, or add `-> {found_name}` to the function signature"
                                    )),
                                );
                            }
                            HirStmtKind::Return(Some(hir_e))
                        }
                        (Some(expr), _) => {
                            let hir_e = self.check_expr(expr, Some(&expected_ret), ctx);
                            let coerced = self.coerce_or_error(hir_e, &expected_ret);
                            HirStmtKind::Return(Some(coerced))
                        }
                    }
                }
            }
            StmtKind::Break => {
                if ctx.loop_depth == 0 {
                    if ctx.defer_depth > 0 {
                        self.errors.push(
                            SemaError::new("`break` is not allowed inside `defer`", stmt.span)
                                .with_fix("remove `break` from the deferred block"),
                        );
                    } else {
                        self.errors.push(
                            SemaError::new("`break` can only be used inside a `for` loop", stmt.span)
                                .with_fix("remove `break` or move it inside a `for` loop"),
                        );
                    }
                }
                HirStmtKind::Break
            }
            StmtKind::Continue => {
                if ctx.loop_depth == 0 {
                    if ctx.defer_depth > 0 {
                        self.errors.push(
                            SemaError::new("`continue` is not allowed inside `defer`", stmt.span)
                                .with_fix("remove `continue` from the deferred block"),
                        );
                    } else {
                        self.errors.push(
                            SemaError::new(
                                "`continue` can only be used inside a `for` loop",
                                stmt.span,
                            )
                            .with_fix("remove `continue` or move it inside a `for` loop"),
                        );
                    }
                }
                HirStmtKind::Continue
            }
            StmtKind::Expr(expr) => {
                let errs_before = self.errors.len();
                let hir_e = self.check_expr(expr, None, ctx);
                if self.errors.len() == errs_before && !hir_e.ty.is_error() {
                    let expr_text = self.slice(expr.span).to_string();
                    if matches!(hir_e.ty, Type::Result { .. }) {
                        self.errors.push(
                            SemaError::new(
                                "this `Result` is ignored and its error would be lost",
                                expr.span,
                            )
                            .with_fix(format!(
                                "handle it with `?`, `or`, or `switch`, or discard it with `_ := {expr_text}`"
                            )),
                        );
                    } else {
                        let allowed_stmt = matches!(
                            hir_e.kind,
                            HirExprKind::Call { .. }
                                | HirExprKind::CallIndirect { .. }
                                | HirExprKind::MethodCall { .. }
                                | HirExprKind::Panic { .. }
                                | HirExprKind::Switch(_)
                                | HirExprKind::Error
                        ) || (matches!(hir_e.kind, HirExprKind::Try { .. } | HirExprKind::Or { .. })
                            && matches!(hir_e.ty, Type::Void | Type::Never | Type::Error));
                        if !allowed_stmt {
                            let looks_like_return = !matches!(
                                ctx.return_type,
                                Type::Void | Type::Error
                            ) && !hir_e.ty.is_error()
                                && !hir_e.ty.is_never()
                                && self.can_assign_or_widen(&hir_e.ty, &ctx.return_type);
                            if looks_like_return {
                                if !ctx.reported_implicit_return {
                                    ctx.reported_implicit_return = true;
                                    self.errors.push(
                                        SemaError::new(
                                            format!("`{expr_text}` is computed but not returned"),
                                            expr.span,
                                        )
                                        .with_fix(format!("write `return {expr_text}`")),
                                    );
                                }
                            } else if !ctx.reported_implicit_return {
                                self.errors.push(
                                    SemaError::new(
                                        "this value is computed and never used",
                                        expr.span,
                                    )
                                    .with_fix(format!(
                                        "bind it with `_ := {expr_text}` or remove it"
                                    )),
                                );
                            }
                        }
                    }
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
        if !hir_cond.ty.is_error() && !hir_cond.ty.is_never() && hir_cond.ty != Type::Bool {
            let cond_text = self.slice(cond.span).to_string();
            let found = self.type_name(&hir_cond.ty);
            let fix = if hir_cond.ty.as_int().is_some() {
                format!("write `{kw} {cond_text} != 0`")
            } else {
                format!("use a `bool` expression as the `{kw}` condition")
            };
            self.errors.push(
                SemaError::new(
                    format!("`{kw}` condition must be `bool`, got `{found}`"),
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
                                format!("cannot mark range loop variable `{}` as `mut`", binding.name),
                                binding.span,
                            )
                            .with_fix(format!("write `for {} in ...`", binding.name)),
                        );
                    }
                    let (Some(start_e), Some(end_e)) = (start.as_deref(), end.as_deref()) else {
                        self.errors.push(
                            SemaError::new(
                                "`for` range needs both a start and an end",
                                iter.span,
                            )
                            .with_fix("write `for i in start..end` or `for i in start..=end`"),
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
                    if *mutable {
                        ctx.mark_used(local);
                    }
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
                        Type::Array { elem, .. } | Type::View(elem) | Type::List(elem) => {
                            (**elem).clone()
                        }
                        Type::Error => Type::Error,
                        other => {
                            let ty_name = self.type_name(other);
                            self.errors.push(
                                SemaError::new(
                                    format!("cannot loop over `{ty_name}`"),
                                    iter.span,
                                )
                                .with_fix("loop over a range `a..b`, an array `[N]T`, a list `[..]T`, or a view `[]T`"),
                            );
                            Type::Error
                        }
                    };

                    let mut mut_err = false;
                    if *mutable
                        && !elem_ty.is_error()
                        && let Err(err) = self.check_place_mutability(&hir_iter, ctx)
                    {
                        mut_err = true;
                        self.errors.push(*err);
                    }

                    ctx.push_scope();
                    let origin = if *mutable {
                        LocalOrigin::ForMut
                    } else {
                        LocalOrigin::Other
                    };
                    let local = ctx.declare_with_origin(
                        binding.name.clone(),
                        *mutable,
                        elem_ty,
                        binding.span,
                        origin,
                    );
                    if mut_err {
                        ctx.mark_used(local);
                    }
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
                let allowed = self.allow_string_interp;
                self.allow_string_interp = false;
                let mut hir_parts = Vec::with_capacity(parts.len());
                for part in parts {
                    match part {
                        StringPart::Literal(s) => hir_parts.push(HirStringPart::Literal(s.clone())),
                        StringPart::Expr(inner) => {
                            let hir_e = self.check_expr(inner, None, ctx);
                            if !hir_e.ty.is_error()
                                && !hir_e.ty.is_never()
                                && !hir_e.ty.is_printable()
                            {
                                let ty_name = self.type_name(&hir_e.ty);
                                self.errors.push(
                                    SemaError::new(
                                        format!("cannot format `{ty_name}` inside a string"),
                                        inner.span,
                                    )
                                    .with_fix("interpolate an integer, `bool`, or `string` value"),
                                );
                            }
                            hir_parts.push(HirStringPart::Expr(hir_e));
                        }
                    }
                }
                if !allowed {
                    let text = self.slice(expr.span);
                    self.errors.push(
                        SemaError::new(
                            "`{...}` inside text only works in `env.out.print` and `panic` for now",
                            expr.span,
                        )
                        .with_label("cannot build formatted text into a value yet")
                        .with_fix(format!(
                            "pass it directly to `env.out.print({text})` or `panic({text})`"
                        )),
                    );
                    return hir_error(expr.span);
                }
                HirExpr {
                    kind: HirExprKind::StringInterp(hir_parts),
                    ty: Type::String,
                    span: expr.span,
                }
            }
            ExprKind::Ident(ident) => self.check_ident_expr(ident, expected, ctx),
            ExprKind::SelfExpr => {
                if let (Some(owner), Some(_)) = (ctx.owner, ctx.receiver) {
                    HirExpr {
                        kind: HirExprKind::SelfRef,
                        ty: Self::owner_type(owner),
                        span: expr.span,
                    }
                } else {
                    self.errors.push(
                        SemaError::new(
                            "`self` is only available in methods with a `self` parameter",
                            expr.span,
                        )
                        .with_fix("add `self` or `mut self` as the first parameter"),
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
                if hir_inner.ty.is_never() {
                    return hir_inner;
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
                            let inner_text = self.slice(inner.span);
                            self.errors.push(
                                SemaError::new(
                                    format!("cannot negate unsigned `{}`", k.name()),
                                    expr.span,
                                )
                                .with_fix(format!(
                                    "convert to a signed integer first, e.g. `int({inner_text})`"
                                )),
                            );
                            hir_error(expr.span)
                        }
                        None => {
                            let found = self.type_name(&hir_inner.ty);
                            self.errors.push(
                                SemaError::new(format!("cannot negate `{found}`"), expr.span)
                                    .with_fix("unary `-` only works on signed integers"),
                            );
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
                                    "write `{inner_text} == 0` for a boolean check, or `~{inner_text}` to flip bits"
                                )
                            } else {
                                "use a `bool` value with `!`".to_string()
                            };
                            self.errors.push(
                                SemaError::new(
                                    format!("`!` expects `bool`, got `{found}`"),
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
                                "use an integer value with `~`".to_string()
                            };
                            self.errors.push(
                                SemaError::new(
                                    format!("`~` expects an integer, got `{found}`"),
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
                        "ranges can only be used in `for` loops or slices",
                        expr.span,
                    )
                    .with_fix("use this range in `for i in ...` or `arr[...]`"),
                );
                hir_error(expr.span)
            }
            ExprKind::Call { callee, args } => {
                self.check_call_expr(callee, args, expr.span, expected, ctx)
            }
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
            ExprKind::If(ie) => self.check_if_expr(ie, expected, ctx),
            ExprKind::Switch(sw) => {
                let hir_sw = self.check_switch(sw, expected, true, ctx);
                let ty = hir_sw.result_ty.clone();
                HirExpr {
                    kind: HirExprKind::Switch(Box::new(hir_sw)),
                    ty,
                    span: expr.span,
                }
            }
            ExprKind::Try(inner) => self.check_try_expr(inner, expr.span, ctx),
            ExprKind::Or { expr: inner, fallback } => {
                self.check_or_expr(inner, fallback, expr.span, expected, ctx)
            }
            ExprKind::Ref(inner) => {
                let exp_inner = match expected {
                    Some(Type::Ref(t)) => Some(t.as_ref()),
                    _ => None,
                };
                let h_inner = self.check_expr(inner, exp_inner, ctx);
                if h_inner.ty.is_error() {
                    return hir_error(expr.span);
                }
                if is_view_type(&h_inner.ty, &self.struct_defs, &self.enum_defs) {
                    let name = self.type_name(&h_inner.ty);
                    self.errors.push(
                        SemaError::new(format!("cannot store view `{name}` inside `ref`"), expr.span)
                            .with_fix("use an owned type such as `[..]T` instead of a view"),
                    );
                    return hir_error(expr.span);
                }
                if contains_capability(&h_inner.ty, &self.struct_defs, &self.enum_defs) {
                    self.errors.push(
                        SemaError::new("cannot store a capability inside `ref`", expr.span)
                            .with_fix("pass capabilities explicitly as parameters"),
                    );
                    return hir_error(expr.span);
                }
                if self.type_can_reach_mut_fn(&h_inner.ty, false, &mut HashSet::new()) {
                    let name = self.type_name(&h_inner.ty);
                    self.errors.push(
                        SemaError::new(
                            format!(
                                "`ref {name}` can form a reference cycle through `Lock` and a closure (`fn(...)`) that would leak memory"
                            ),
                            expr.span,
                        )
                        .with_note("an `own` closure inside a `Lock` can capture this `ref` and keep it alive forever")
                        .with_fix("break the cycle with `weak` or store nodes in a `Pool`"),
                    );
                    return hir_error(expr.span);
                }
                let inner_ty = h_inner.ty.clone();
                HirExpr {
                    kind: HirExprKind::Ref(Box::new(h_inner)),
                    ty: Type::Ref(Box::new(inner_ty)),
                    span: expr.span,
                }
            }
            ExprKind::Weak(inner) => {
                let exp_ref = match expected {
                    Some(Type::Weak(t)) => Some(Type::Ref(t.clone())),
                    _ => None,
                };
                let h_inner = self.check_expr(inner, exp_ref.as_ref(), ctx);
                if h_inner.ty.is_error() {
                    return hir_error(expr.span);
                }
                if let Type::Ref(inner_ty) = h_inner.ty.clone() {
                    HirExpr {
                        kind: HirExprKind::Weak(Box::new(h_inner)),
                        ty: Type::Weak(inner_ty),
                        span: expr.span,
                    }
                } else {
                    let found = self.type_name(&h_inner.ty);
                    self.errors.push(
                        SemaError::new(
                            format!("`weak` expects a `ref T` value, got `{found}`"),
                            expr.span,
                        )
                        .with_fix("create a `ref` first with `ref value`"),
                    );
                    hir_error(expr.span)
                }
            }
            ExprKind::Closure(closure) => self.check_closure_expr(closure, expected, ctx),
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
                            "negative number `-{mag}` cannot be `{}`",
                            target.name()
                        ),
                        span,
                    )
                    .with_fix("use a signed integer type or a non-negative number"),
                );
                return hir_error(span);
            }
            if !target.fits_negative(mag) {
                let mut err = SemaError::new(
                    format!(
                        "`-{mag}` does not fit in `{}` ({})",
                        target.name(),
                        target.range_desc()
                    ),
                    span,
                );
                if target == IntKind::Int {
                    err = err
                        .with_note("`int` is only guaranteed to be 32 bits")
                        .with_fix(format!("write `i64(-{mag})`"));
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
                        "`{mag}` does not fit in `{}` ({})",
                        target.name(),
                        target.range_desc()
                    ),
                    span,
                );
                if target == IntKind::Int {
                    err = err
                        .with_note("`int` is only guaranteed to be 32 bits")
                        .with_fix(format!("write `i64({mag})`"));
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
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if ident.name == "_" {
            self.errors.push(
                SemaError::new("`_` discards a value and cannot be read", ident.span)
                    .with_fix("give the variable a name instead of `_`"),
            );
            return hir_error(ident.span);
        }
        if let Some(lid) = ctx.lookup(&ident.name) {
            ctx.mark_used(lid);
            let ty = ctx.locals[lid.0].ty.clone();
            return HirExpr {
                kind: HirExprKind::Local(lid),
                ty,
                span: ident.span,
            };
        }
        if let Some(inner_lid) = ctx.capture_outer(&ident.name, ident.span) {
            let ty = ctx.locals[inner_lid.0].ty.clone();
            return HirExpr {
                kind: HirExprKind::Local(inner_lid),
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
        if let Some(&gid) = self.global_map.get(&ident.name) {
            let ty = self.global_infos[gid.0].ty.clone();
            return HirExpr {
                kind: HirExprKind::Global(gid),
                ty,
                span: ident.span,
            };
        }
        if ident.name == "None" {
            if let Some(Type::Option(inner)) = expected {
                return HirExpr {
                    kind: HirExprKind::OptionNone,
                    ty: Type::Option(inner.clone()),
                    span: ident.span,
                };
            }
            self.errors.push(
                SemaError::new("cannot tell what `Option` type `None` has here", ident.span)
                    .with_fix("use `None` where an `Option[T]` is expected, such as a function returning `-> Option[T]`"),
            );
            return hir_error(ident.span);
        }
        if matches!(ident.name.as_str(), "Some" | "Ok" | "Err") {
            let fix = if ident.name == "Ok" {
                "write `Ok(value)` or `Ok()`".to_string()
            } else {
                format!("write `{}(value)`", ident.name)
            };
            self.errors.push(
                SemaError::new(
                    format!("`{}` must be called with parentheses", ident.name),
                    ident.span,
                )
                .with_fix(fix),
            );
            return hir_error(ident.span);
        }
        if let Some(&fid) = self.fn_map.get(&ident.name) {
            let sig = &self.fn_sigs[fid.0];
            let fn_ty = Type::Fn {
                is_mut: false,
                params: sig
                    .params
                    .iter()
                    .map(|p| FnParamType {
                        mode: p.mode,
                        ty: p.ty.clone(),
                    })
                    .collect(),
                ret: Box::new(sig.return_type.clone()),
            };
            return HirExpr {
                kind: HirExprKind::FnRef(fid),
                ty: fn_ty,
                span: ident.span,
            };
        }
        if ident.name == "panic" {
            self.errors.push(
                SemaError::new(
                    format!("`{}` is a function, not a value", ident.name),
                    ident.span,
                )
                .with_fix(format!("call it with `{}(...)`", ident.name)),
            );
            return hir_error(ident.span);
        }
        if self.enum_map.contains_key(&ident.name) {
            self.errors.push(
                SemaError::new(
                    format!("`{}` is an enum type, not a value", ident.name),
                    ident.span,
                )
                .with_fix(format!("pick a variant like `{}.Variant`", ident.name)),
            );
            return hir_error(ident.span);
        }
        if self.struct_map.contains_key(&ident.name) || is_builtin_type_name(&ident.name) {
            let fix = if IntKind::from_name(&ident.name).is_some() {
                format!("convert a value with `{}(...)`", ident.name)
            } else {
                format!("create a value with `{}{{...}}`", ident.name)
            };
            self.errors.push(
                SemaError::new(
                    format!("`{}` is a type, not a value", ident.name),
                    ident.span,
                )
                .with_fix(fix),
            );
            return hir_error(ident.span);
        }

        self.errors.push(
            SemaError::new(format!("unknown variable `{}`", ident.name), ident.span)
                .with_fix(format!(
                    "declare it with `{} := ...` or check the spelling",
                    ident.name
                )),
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
                let mut had_err = h_lhs.ty.is_error() || h_rhs.ty.is_error();
                if !h_lhs.ty.is_error() && !h_lhs.ty.is_never() && h_lhs.ty != Type::Bool {
                    had_err = true;
                    let found = self.type_name(&h_lhs.ty);
                    self.errors.push(
                        SemaError::new(
                            format!("`{}` expects `bool`, got `{found}`", op.as_str()),
                            lhs.span,
                        )
                        .with_fix("use a `bool` expression"),
                    );
                }
                if !h_rhs.ty.is_error() && !h_rhs.ty.is_never() && h_rhs.ty != Type::Bool {
                    had_err = true;
                    let found = self.type_name(&h_rhs.ty);
                    self.errors.push(
                        SemaError::new(
                            format!("`{}` expects `bool`, got `{found}`", op.as_str()),
                            rhs.span,
                        )
                        .with_fix("use a `bool` expression"),
                    );
                }
                if had_err {
                    return hir_error(span);
                }
                let res_ty = if h_lhs.ty.is_never() {
                    Type::Never
                } else {
                    Type::Bool
                };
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
            BinaryOp::Shl | BinaryOp::Shr => {
                let hint = expected.and_then(Type::as_int);
                let mut h_lhs = self.check_expr(lhs, hint.map(Type::Int).as_ref(), ctx);
                let h_rhs = self.check_expr(rhs, None, ctx);

                if h_lhs.ty.is_error() || h_rhs.ty.is_error() {
                    return hir_error(span);
                }
                if h_lhs.ty.is_never() || h_rhs.ty.is_never() {
                    return HirExpr {
                        kind: HirExprKind::Binary {
                            op,
                            lhs: Box::new(h_lhs),
                            rhs: Box::new(h_rhs),
                        },
                        ty: Type::Never,
                        span,
                    };
                }
                let Some(lhs_k) = h_lhs.ty.as_int() else {
                    let found = self.type_name(&h_lhs.ty);
                    self.errors.push(SemaError::new(
                        format!(
                            "`{}` expects an integer on the left, got `{found}`",
                            op.as_str()
                        ),
                        lhs.span,
                    ));
                    return hir_error(span);
                };
                if h_rhs.ty.as_int().is_none() {
                    let found = self.type_name(&h_rhs.ty);
                    self.errors.push(SemaError::new(
                        format!("shift count must be an integer, got `{found}`"),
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
                        SemaError::new(msg, rhs.span).with_fix("use a non-zero divisor"),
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
                        BinaryOp::Div => {
                            if res_k.is_signed() && a == res_k.min_value() && b == -1 {
                                None
                            } else {
                                a.checked_div(b)
                            }
                        }
                        BinaryOp::Rem => {
                            if res_k.is_signed() && a == res_k.min_value() && b == -1 {
                                None
                            } else {
                                a.checked_rem(b)
                            }
                        }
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
                let lhs_needs_hint = is_untyped_int_expr(lhs) || needs_expected_type_hint(lhs);
                let rhs_needs_hint = is_untyped_int_expr(rhs) || needs_expected_type_hint(rhs);

                let (mut h_lhs, mut h_rhs) = if lhs_needs_hint && !rhs_needs_hint {
                    let r = self.check_expr(rhs, None, ctx);
                    let l = if let Some(k) = r.ty.as_int() {
                        if literal_fits_kind(lhs, k) {
                            self.check_expr(lhs, Some(&Type::Int(k)), ctx)
                        } else {
                            self.check_expr(lhs, None, ctx)
                        }
                    } else if needs_expected_type_hint(lhs) {
                        self.check_expr(lhs, Some(&r.ty), ctx)
                    } else {
                        self.check_expr(lhs, None, ctx)
                    };
                    (l, r)
                } else if rhs_needs_hint && !lhs_needs_hint {
                    let l = self.check_expr(lhs, None, ctx);
                    let r = if let Some(k) = l.ty.as_int() {
                        if literal_fits_kind(rhs, k) {
                            self.check_expr(rhs, Some(&Type::Int(k)), ctx)
                        } else {
                            self.check_expr(rhs, None, ctx)
                        }
                    } else if needs_expected_type_hint(rhs) {
                        self.check_expr(rhs, Some(&l.ty), ctx)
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
                if h_lhs.ty.is_never() || h_rhs.ty.is_never() {
                    return HirExpr {
                        kind: HirExprKind::Binary {
                            op,
                            lhs: Box::new(h_lhs),
                            rhs: Box::new(h_rhs),
                        },
                        ty: Type::Never,
                        span,
                    };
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
                        let rhs_text = self.slice(rhs.span);
                        self.errors.push(
                            SemaError::new(
                                format!(
                                    "cannot compare `{}` and `{}` directly",
                                    lk.name(),
                                    rk.name()
                                ),
                                span,
                            )
                            .with_fix(format!(
                                "convert one side first, e.g. `{}({rhs_text})`",
                                lk.name()
                            )),
                        );
                        return hir_error(span);
                    }
                } else if h_lhs.ty != h_rhs.ty {
                    let lt = self.type_name(&h_lhs.ty);
                    let rt = self.type_name(&h_rhs.ty);
                    self.errors.push(SemaError::new(
                        format!("cannot compare `{lt}` and `{rt}`"),
                        span,
                    ));
                    return hir_error(span);
                } else if h_lhs.ty.is_capability() || h_lhs.ty == Type::Void {
                    let lt = self.type_name(&h_lhs.ty);
                    self.errors.push(SemaError::new(
                        format!("values of type `{lt}` cannot be compared"),
                        span,
                    ));
                    return hir_error(span);
                } else if let Some(kind_desc) =
                    contains_fn_or_sync_type(&h_lhs.ty, &self.struct_defs, &self.enum_defs)
                {
                    let fix = if kind_desc == "function or closure" {
                        "remove the equality comparison on functions or closures"
                    } else {
                        "compare the inner values using `.get()` or `.load()`"
                    };
                    self.errors.push(
                        SemaError::new(
                            format!("values of {kind_desc} type cannot be compared with `==` or `!=`"),
                            span,
                        )
                        .with_fix(fix),
                    );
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
        if h_lhs.ty.is_never() || h_rhs.ty.is_never() {
            return (h_lhs, h_rhs, Type::Never);
        }

        let Some(lk) = h_lhs.ty.as_int() else {
            let found = self.type_name(&h_lhs.ty);
            self.errors.push(SemaError::new(
                format!("`{op_desc}` expects integers, got `{found}`"),
                lhs.span,
            ));
            return (h_lhs, h_rhs, Type::Error);
        };
        let Some(rk) = h_rhs.ty.as_int() else {
            let found = self.type_name(&h_rhs.ty);
            self.errors.push(SemaError::new(
                format!("`{op_desc}` expects integers, got `{found}`"),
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
            let rhs_text = self.slice(rhs.span);
            self.errors.push(
                SemaError::new(
                    format!(
                        "cannot mix `{}` and `{}` with `{op_desc}`",
                        lk.name(),
                        rk.name()
                    ),
                    lhs.span.merge(rhs.span),
                )
                .with_fix(format!(
                    "convert one side first, e.g. `{}({rhs_text})`",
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
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if let ExprKind::Ident(ident) = &callee.kind {
            // Explicit checked/wrapping integer conversion: `u16(x)`, `w32(x)`, `int(x)`, ...
            if let Some(target_k) = IntKind::from_name(&ident.name) {
                return self.check_int_conversion(target_k, args, span, ctx);
            }

            // Prelude constructors and built-in `panic`
            match ident.name.as_str() {
                "Some" => return self.check_prelude_some(args, span, expected, ctx),
                "Ok" => return self.check_prelude_ok(args, span, expected, ctx),
                "Err" => return self.check_prelude_err(args, span, expected, ctx),
                "panic" => return self.check_panic_call(args, span, ctx),
                _ => {}
            }

            // Direct call to a free function (if not shadowed by a local closure variable).
            if ctx.lookup(&ident.name).is_none()
                && !ctx.outer_locals.contains_key(&ident.name)
                && let Some(&fid) = self.fn_map.get(&ident.name)
            {
                let sig = self.fn_sigs[fid.0].clone();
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
            if ctx.lookup(&ident.name).is_none() && !ctx.outer_locals.contains_key(&ident.name) {
                self.errors.push(
                    SemaError::new(format!("unknown function `{}`", ident.name), ident.span)
                        .with_fix(format!(
                            "define `fn {}(...) {{ ... }}` or check the spelling",
                            ident.name
                        )),
                );
                return hir_error(span);
            }
        }

        // Indirect call through a `fn(...) -> R` value / closure.
        let h_callee = self.check_expr(callee, None, ctx);
        if h_callee.ty.is_error() {
            return hir_error(span);
        }
        if let Type::Fn {
            is_mut,
            params,
            ret,
        } = h_callee.ty.clone()
        {
            if is_mut {
                self.check_mut_fn_binding(&h_callee, callee.span, true, ctx);
            }
            let param_sigs: Vec<ParamSig> = params
                .iter()
                .enumerate()
                .map(|(i, p)| ParamSig {
                    mutable: p.mode.is_mut(),
                    mode: p.mode,
                    name: format!("arg{i}"),
                    ty: p.ty.clone(),
                    span: callee.span,
                })
                .collect();
            let callee_desc = self.slice(callee.span).to_string();
            let hir_args = self.check_call_args(&callee_desc, &param_sigs, args, span, ctx);
            HirExpr {
                kind: HirExprKind::CallIndirect {
                    callee: Box::new(h_callee),
                    args: hir_args,
                },
                ty: *ret,
                span,
            }
        } else {
            let found = self.type_name(&h_callee.ty);
            self.errors.push(
                SemaError::new(
                    format!("cannot call value of type `{found}`"),
                    callee.span,
                )
                .with_fix("only functions, closures, and integer conversions can be called"),
            );
            hir_error(span)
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
                        "`{}` takes 1 argument, but got {}",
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
                    format!(
                        "`{}` does not change its argument, so do not write `mut`",
                        target.name()
                    ),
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
            self.errors.push(
                SemaError::new(
                    format!("cannot convert `{found}` to `{}`", target.name()),
                    arg.span,
                )
                .with_fix("only integer types can be converted this way"),
            );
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
                    "`{v}` does not fit in `{}` ({})",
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
                        "`{callee_name}` takes {expected_s}, but got {}",
                        args.len()
                    ),
                    call_span,
                )
                .with_fix(format!("pass {expected_s} to `{callee_name}`")),
            );
            // Still check each argument expression without cascading argument-count errors.
            return args
                .iter()
                .map(|a| HirCallArg {
                    mutable: a.mutable,
                    mode: a.mode,
                    value: self.check_expr(&a.value, None, ctx),
                    span: a.span,
                })
                .collect();
        }

        let mut hir_args = Vec::with_capacity(args.len());
        for (arg, param) in args.iter().zip(params.iter()) {
            let arg_text = self.slice(arg.value.span).to_string();

            // `TYP-09` / `STM-14`: `mut x: Option[[]T]` — `None` cannot change, so no `mut` at call site;
            // `mut Some(xs)` checks that `xs` is a mutable place coercing to `[]T`.
            let is_mut_opt_view = param.mode == ParamMode::Mut
                && matches!(&param.ty, Type::Option(inner) if matches!(inner.as_ref(), Type::View(_)));
            if is_mut_opt_view {
                if matches!(&arg.value.kind, ExprKind::Ident(id) if id.name == "None") {
                    if arg.mutable || arg.mode == ParamMode::Own {
                        self.errors.push(
                            SemaError::new(
                                "nothing can change when passing `None`, so remove `mut`",
                                arg.span,
                            )
                            .with_fix("write `None`"),
                        );
                    }
                    let checked = self.check_expr(&arg.value, Some(&param.ty), ctx);
                    hir_args.push(HirCallArg {
                        mutable: false,
                        mode: ParamMode::Read,
                        value: checked,
                        span: arg.span,
                    });
                    continue;
                }
                if let ExprKind::Call {
                    callee: c,
                    args: some_args,
                } = &arg.value.kind
                    && matches!(&c.kind, ExprKind::Ident(id) if id.name == "Some")
                    && some_args.len() == 1
                {
                    if !arg.mutable {
                        self.errors.push(
                            SemaError::new(
                                format!(
                                    "`{callee_name}` changes its argument `{}`, so mark it `mut` here",
                                    param.name
                                ),
                                arg.span,
                            )
                            .with_secondary(param.span, "parameter declared `mut` here")
                            .with_fix(format!("write `mut {arg_text}`")),
                        );
                    }
                    let Type::Option(inner_view_ty) = &param.ty else {
                        unreachable!()
                    };
                    let inner_raw = self.check_expr(&some_args[0].value, None, ctx);
                    if !inner_raw.ty.is_error()
                        && let Err(err) = self.check_place_mutability(&inner_raw, ctx)
                    {
                        self.errors.push(*err);
                    }
                    let coerced_inner = self.coerce_mut_arg_or_error(inner_raw, inner_view_ty);
                    let wrapped = HirExpr {
                        kind: HirExprKind::OptionSome(Box::new(coerced_inner)),
                        ty: param.ty.clone(),
                        span: arg.value.span,
                    };
                    hir_args.push(HirCallArg {
                        mutable: true,
                        mode: ParamMode::Mut,
                        value: wrapped,
                        span: arg.span,
                    });
                    continue;
                }
            }

            // Standard `Read` / `Mut` / `Own` mode checking.
            match param.mode {
                ParamMode::Mut => {
                    if !arg.mutable {
                        self.errors.push(
                            SemaError::new(
                                format!(
                                    "`{callee_name}` changes its argument `{}`, so mark it `mut` here",
                                    param.name
                                ),
                                arg.span,
                            )
                            .with_secondary(param.span, "parameter declared `mut` here")
                            .with_fix(format!("write `mut {arg_text}`")),
                        );
                    }
                }
                ParamMode::Read => {
                    if arg.mutable {
                        self.errors.push(
                            SemaError::new(
                                format!(
                                    "`{callee_name}` does not change `{}`, so remove `mut` here",
                                    param.name
                                ),
                                arg.span,
                            )
                            .with_secondary(param.span, "parameter is not `mut` here")
                            .with_fix(format!("write `{arg_text}`")),
                        );
                    } else if arg.mode == ParamMode::Own {
                        self.errors.push(
                            SemaError::new(
                                format!(
                                    "`{callee_name}` does not take ownership of `{}`, so remove `own` here",
                                    param.name
                                ),
                                arg.span,
                            )
                            .with_secondary(param.span, "parameter is not `own` here")
                            .with_fix(format!("write `{arg_text}`")),
                        );
                    }
                }
                ParamMode::Own => {
                    if arg.mutable {
                        self.errors.push(
                            SemaError::new(
                                format!(
                                    "`{callee_name}` takes ownership of `{}` (`own`), not `mut`",
                                    param.name
                                ),
                                arg.span,
                            )
                            .with_secondary(param.span, "parameter declared `own` here")
                            .with_fix(format!("write `own {arg_text}`")),
                        );
                    }
                }
            }

            let checked = if param.mode == ParamMode::Mut {
                let raw = self.check_expr(&arg.value, None, ctx);
                if !raw.ty.is_error()
                    && arg.mutable
                    && let Err(err) = self.check_place_mutability(&raw, ctx)
                {
                    self.errors.push(*err);
                }
                if arg.mutable {
                    self.mark_capture_mutated(&raw, ctx);
                }
                self.coerce_mut_arg_or_error(raw, &param.ty)
            } else {
                let raw = self.check_expr(&arg.value, Some(&param.ty), ctx);
                // `EXP-14` / `TYP-18`: named non-copy variables passed to `own` params require call-site `own`.
                if param.mode == ParamMode::Own
                    && !raw.ty.is_error()
                    && !is_copy_type(&raw.ty, &self.struct_defs, &self.enum_defs)
                    && matches!(raw.kind, HirExprKind::Local(_) | HirExprKind::SelfRef)
                    && arg.mode != ParamMode::Own
                {
                    self.errors.push(
                        SemaError::new(
                            format!(
                                "`{callee_name}` takes ownership of `{}`, so mark it `own` here",
                                param.name
                            ),
                            arg.span,
                        )
                        .with_secondary(param.span, "parameter declared `own` here")
                        .with_fix(format!("write `own {arg_text}`")),
                    );
                }
                if let Type::Fn {
                    is_mut: true,
                    params: raw_p,
                    ret: raw_r,
                } = &raw.ty
                    && let Type::Fn {
                        is_mut: false,
                        params: exp_p,
                        ret: exp_r,
                    } = &param.ty
                    && raw_p == exp_p
                    && raw_r == exp_r
                {
                    let exp_name = self.type_name(&param.ty);
                    self.errors.push(
                        SemaError::new(
                            format!(
                                "cannot pass a `mut fn` closure to plain `{exp_name}` parameter `{}`",
                                param.name
                            ),
                            arg.span,
                        )
                        .with_secondary(param.span, "parameter declared as plain `fn` here")
                        .with_fix(format!(
                            "change the parameter to `{}: mut {exp_name}`",
                            param.name
                        )),
                    );
                    raw
                } else {
                    if matches!(raw.ty, Type::Fn { is_mut: true, .. })
                        && matches!(param.ty, Type::Fn { is_mut: true, .. })
                    {
                        self.check_mut_fn_binding(&raw, arg.span, false, ctx);
                    }
                    self.coerce_or_error(raw, &param.ty)
                }
            };

            hir_args.push(HirCallArg {
                mutable: arg.mutable,
                mode: if param.mode == ParamMode::Own {
                    ParamMode::Own
                } else {
                    arg.mode
                },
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
        // Static / associated method call on a struct or enum type name, built-in `ref.same`/`Atomic.new`/`Lock.new`,
        // or enum data variant constructor:
        if let ExprKind::Ident(type_ident) = &receiver.kind
            && ctx.lookup(&type_ident.name).is_none()
            && !ctx.outer_locals.contains_key(&type_ident.name)
            && !self.const_map.contains_key(&type_ident.name)
            && !self.global_map.contains_key(&type_ident.name)
        {
            if type_ident.name == "ref" && method.name == "same" {
                return self.check_ref_same_call(args, span, ctx);
            }
            if type_ident.name == "Atomic" && method.name == "new" {
                return self.check_atomic_new_call(args, span, ctx);
            }
            if type_ident.name == "Lock" && method.name == "new" {
                return self.check_lock_new_call(args, span, ctx);
            }
            if let Some(&eid) = self.enum_map.get(&type_ident.name) {
                if let Some(v_idx) = self.enum_defs[eid.0]
                    .variants
                    .iter()
                    .position(|v| v.name == method.name)
                {
                    return self.check_enum_variant_ctor(eid, v_idx, args, span, ctx);
                }
                if let Some(&fid) = self
                    .method_map
                    .get(&(TypeOwner::Enum(eid), method.name.clone()))
                {
                    let sig = self.fn_sigs[fid.0].clone();
                    if sig.receiver.is_some() {
                        self.errors.push(
                            SemaError::new(
                                format!(
                                    "`{}.{}` needs a `{}` value to run on",
                                    type_ident.name, method.name, type_ident.name
                                ),
                                method.span,
                            )
                            .with_fix(format!(
                                "call `value.{}(...)` on a `{}` value",
                                method.name, type_ident.name
                            )),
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
                self.errors.push(
                    SemaError::new(
                        format!(
                            "enum `{}` has no variant or function named `{}`",
                            type_ident.name, method.name
                        ),
                        method.span,
                    )
                    .with_fix(format!(
                        "check the variants and `impl {}` methods",
                        type_ident.name
                    )),
                );
                return hir_error(span);
            }
            if let Some(&sid) = self.struct_map.get(&type_ident.name) {
                let Some(&fid) = self
                    .method_map
                    .get(&(TypeOwner::Struct(sid), method.name.clone()))
                else {
                    self.errors.push(
                        SemaError::new(
                            format!("`{}` has no function named `{}`", type_ident.name, method.name),
                            method.span,
                        )
                        .with_fix(format!(
                            "define `fn {}(...)` inside `impl {}`",
                            method.name, type_ident.name
                        )),
                    );
                    return hir_error(span);
                };
                let sig = self.fn_sigs[fid.0].clone();
                if sig.receiver.is_some() {
                    self.errors.push(
                        SemaError::new(
                            format!(
                                "`{}.{}` needs a `{}` value to run on",
                                type_ident.name, method.name, type_ident.name
                            ),
                            method.span,
                        )
                        .with_fix(format!(
                            "call `value.{}(...)` on a `{}` value",
                            method.name, type_ident.name
                        )),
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
        }

        let hir_recv = self.check_expr(receiver, None, ctx);
        if hir_recv.ty.is_error() {
            return hir_error(span);
        }

        match &hir_recv.ty {
            Type::Out => {
                if method.name == "print" {
                    let hir_args = if args.len() == 1 {
                        let arg = &args[0];
                        if arg.mutable {
                            self.errors.push(
                                SemaError::new(
                                    "`print` does not change its argument `msg`, so remove `mut` here",
                                    arg.span,
                                )
                                .with_fix(format!("write `{}`", self.slice(arg.value.span))),
                            );
                        }
                        self.allow_string_interp = true;
                        let checked = self.check_expr(&arg.value, Some(&Type::String), ctx);
                        self.allow_string_interp = false;
                        let coerced = self.coerce_or_error(checked, &Type::String);
                        vec![HirCallArg {
                            mutable: false,
                            mode: ParamMode::Read,
                            value: coerced,
                            span: arg.span,
                        }]
                    } else {
                        let print_params = [ParamSig {
                            mutable: false,
                            mode: ParamMode::Read,
                            name: "msg".to_string(),
                            ty: Type::String,
                            span: method.span,
                        }];
                        self.check_call_args("print", &print_params, args, span, ctx)
                    };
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
                            format!("`Out` has no method `{}`", method.name),
                            method.span,
                        )
                        .with_fix("write `env.out.print(...)`"),
                    );
                    hir_error(span)
                }
            }
            Type::List(elem) => {
                let elem_ty = (**elem).clone();
                self.check_list_method_call(hir_recv, elem_ty, method, args, span, ctx)
            }
            Type::Ref(inner) => {
                let inner_ty = (**inner).clone();
                self.check_ref_method_call(hir_recv, inner_ty, receiver.span, method, args, span, ctx)
            }
            Type::Weak(inner) => {
                let inner_ty = (**inner).clone();
                self.check_weak_method_call(hir_recv, inner_ty, method, args, span, ctx)
            }
            Type::Atomic(inner) => {
                let inner_ty = (**inner).clone();
                self.check_atomic_method_call(hir_recv, inner_ty, method, args, span, ctx)
            }
            Type::Lock(inner) => {
                let inner_ty = (**inner).clone();
                self.check_lock_method_call(hir_recv, inner_ty, method, args, span, ctx)
            }
            Type::Struct(sid) => {
                let owner = TypeOwner::Struct(*sid);
                let sname = self.struct_names[sid.0].clone();
                self.check_owner_method_call(
                    owner,
                    &sname,
                    hir_recv,
                    receiver.span,
                    method,
                    args,
                    span,
                    ctx,
                )
            }
            Type::Enum(eid) => {
                let owner = TypeOwner::Enum(*eid);
                let ename = self.enum_names[eid.0].clone();
                self.check_owner_method_call(
                    owner,
                    &ename,
                    hir_recv,
                    receiver.span,
                    method,
                    args,
                    span,
                    ctx,
                )
            }
            _ => {
                self.report_missing_method(&hir_recv, receiver.span, method, args);
                hir_error(span)
            }
        }
    }

    fn check_assert_purity(&mut self, expr: &HirExpr) {
        if contains_capability(&expr.ty, &self.struct_defs, &self.enum_defs) {
            self.errors.push(
                SemaError::new("`assert` cannot use capabilities", expr.span)
                    .with_fix("remove capability access from the `assert` condition"),
            );
            return;
        }
        match &expr.kind {
            HirExprKind::Unary { expr: inner, .. }
            | HirExprKind::Widen { expr: inner, .. }
            | HirExprKind::Convert { expr: inner, .. }
            | HirExprKind::ArrayToView(inner)
            | HirExprKind::ListToView(inner)
            | HirExprKind::Ref(inner)
            | HirExprKind::Weak(inner)
            | HirExprKind::RefDeref(inner)
            | HirExprKind::OptionSome(inner)
            | HirExprKind::ResultErr(inner)
            | HirExprKind::Try { expr: inner, .. } => self.check_assert_purity(inner),
            HirExprKind::Binary { lhs, rhs, .. }
            | HirExprKind::Index { object: lhs, index: rhs }
            | HirExprKind::RefSame { lhs, rhs } => {
                self.check_assert_purity(lhs);
                self.check_assert_purity(rhs);
            }
            HirExprKind::Field { object, .. } => self.check_assert_purity(object),
            HirExprKind::Slice { object, start, end, .. } => {
                self.check_assert_purity(object);
                if let Some(s) = start {
                    self.check_assert_purity(s);
                }
                if let Some(e) = end {
                    self.check_assert_purity(e);
                }
            }
            HirExprKind::Global(_) => {
                self.errors.push(
                    SemaError::new(
                        "`assert` cannot access mutable global state",
                        expr.span,
                    )
                    .with_note("touching an `Atomic` or `Lock` global makes an expression impure")
                    .with_fix("read the global into a local variable before the `assert`"),
                );
            }
            HirExprKind::CallIndirect { callee, args } => {
                self.errors.push(
                    SemaError::new(
                        "`assert` cannot call a `fn(...)` value or closure",
                        expr.span,
                    )
                    .with_note("function values and closures may mutate captured state")
                    .with_fix("compute the value before the `assert` or call a pure named function"),
                );
                self.check_assert_purity(callee);
                for a in args {
                    self.check_assert_purity(&a.value);
                }
            }
            HirExprKind::Call { args, .. } => {
                for a in args {
                    if a.mutable {
                        self.errors.push(
                            SemaError::new("`assert` cannot mutate values", a.span)
                                .with_fix("remove `mut` call from `assert`"),
                        );
                    }
                    self.check_assert_purity(&a.value);
                }
            }
            HirExprKind::MethodCall { receiver, method, args } => {
                if matches!(
                    method,
                    HirMethod::OutPrint
                        | HirMethod::ListPush
                        | HirMethod::ListTryPush
                        | HirMethod::ListPop
                        | HirMethod::ListClear
                        | HirMethod::ListTruncate
                        | HirMethod::ListReserve
                        | HirMethod::ListTryReserve
                        | HirMethod::AtomicStore
                        | HirMethod::AtomicAdd
                        | HirMethod::LockSet
                        | HirMethod::LockReplace
                ) {
                    self.errors.push(
                        SemaError::new("`assert` cannot call mutating or I/O methods", expr.span)
                            .with_fix("keep `assert` conditions pure and side-effect-free"),
                    );
                }
                if let HirMethod::User(fid) = method
                    && self.fn_sigs[fid.0].receiver.is_some_and(|r| r.mutable)
                {
                    self.errors.push(
                        SemaError::new("`assert` cannot call a `mut self` method", expr.span)
                            .with_fix("use a read-only method in `assert`"),
                    );
                }
                self.check_assert_purity(receiver);
                for a in args {
                    if a.mutable {
                        self.errors.push(
                            SemaError::new("`assert` cannot mutate values", a.span)
                                .with_fix("remove `mut` call from `assert`"),
                        );
                    }
                    self.check_assert_purity(&a.value);
                }
            }
            HirExprKind::If(ie) => {
                for b in &ie.branches {
                    self.check_assert_purity(&b.cond);
                    self.check_assert_purity(&b.value);
                }
                self.check_assert_purity(&ie.else_expr);
            }
            HirExprKind::ArrayLit(es) | HirExprKind::EnumVariant { args: es, .. } => {
                for e in es {
                    self.check_assert_purity(e);
                }
            }
            HirExprKind::StructLit { fields, .. } => {
                for (_, e) in fields {
                    self.check_assert_purity(e);
                }
            }
            HirExprKind::ResultOk(Some(e)) => self.check_assert_purity(e),
            HirExprKind::Or { expr, fallback, .. } => {
                self.check_assert_purity(expr);
                match &**fallback {
                    HirOrFallback::Default(e) => self.check_assert_purity(e),
                    HirOrFallback::Block { body, .. } => {
                        for s in &body.stmts {
                            if let HirStmtKind::Expr(e) = &s.kind {
                                self.check_assert_purity(e);
                            }
                        }
                    }
                }
            }
            HirExprKind::Switch(sw) => {
                self.check_assert_purity(&sw.scrutinee);
                for arm in &sw.cases {
                    if let Some(v) = &arm.value {
                        self.check_assert_purity(v);
                    }
                    for s in &arm.body.stmts {
                        if let HirStmtKind::Expr(e) = &s.kind {
                            self.check_assert_purity(e);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    fn type_is_or_opt_view(ty: &Type) -> bool {
        match ty {
            Type::View(_) => true,
            Type::Option(inner) => matches!(inner.as_ref(), Type::View(_)),
            _ => false,
        }
    }

    /// Returns true if `expr` yields a writable view source (`mut` local/param/field/slice,
    /// `None`, or `Some` of a writable source). Returned views from calls are always read-only (`TYP-09`).
    fn expr_is_writable_view_source(&self, expr: &HirExpr, ctx: &FnContext) -> bool {
        match &expr.kind {
            HirExprKind::Error | HirExprKind::OptionNone => true,
            HirExprKind::Local(lid) => ctx.locals[lid.0].mutable,
            HirExprKind::SelfRef => ctx.receiver.is_some_and(|r| r.mutable),
            HirExprKind::Field { object, .. }
            | HirExprKind::Index { object, .. }
            | HirExprKind::Slice { object, .. }
            | HirExprKind::ArrayToView(object)
            | HirExprKind::ListToView(object)
            | HirExprKind::RefDeref(object)
            | HirExprKind::OptionSome(object) => self.expr_is_writable_view_source(object, ctx),
            HirExprKind::If(ie) => {
                ie.branches
                    .iter()
                    .all(|b| self.expr_is_writable_view_source(&b.value, ctx))
                    && self.expr_is_writable_view_source(&ie.else_expr, ctx)
            }
            HirExprKind::Switch(sw) => sw.cases.iter().all(|arm| match &arm.value {
                Some(v) => self.expr_is_writable_view_source(v, ctx),
                None => true,
            }),
            // Returned views (`Call`, `MethodCall`, `CallIndirect`), constants, literals: read-only!
            _ => false,
        }
    }

    /// Computes transitive function impurity (`STM-13`, `CNT-05`) and rejects calling impure
    /// functions inside any `assert` / `test assert` condition.
    fn check_impure_asserts(&mut self, functions: &[HirFn]) {
        let mut impure: HashSet<FnId> = HashSet::new();
        let mut callees: HashMap<FnId, Vec<FnId>> = HashMap::new();

        for f in functions {
            let mut is_dir_impure = f.receiver.is_some_and(|r| r.mutable)
                || f.params.iter().any(|p| {
                    p.mutable
                        || contains_capability(&p.ty, &self.struct_defs, &self.enum_defs)
                });
            let mut called = Vec::new();
            Self::scan_block_impurity(&f.body, &mut is_dir_impure, &mut called);
            if is_dir_impure {
                impure.insert(f.id);
            }
            callees.insert(f.id, called);
        }

        // Fixed point: any function calling an impure function is itself impure.
        loop {
            let mut changed = false;
            for (&fid, cs) in &callees {
                if !impure.contains(&fid) && cs.iter().any(|c| impure.contains(c)) {
                    impure.insert(fid);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }

        // Check every `assert` / `test assert` across all functions (and nested closures).
        for f in functions {
            self.check_block_assert_callees(&f.body, &impure);
        }
    }

    fn scan_block_impurity(blk: &HirBlock, is_impure: &mut bool, called: &mut Vec<FnId>) {
        for s in &blk.stmts {
            Self::scan_stmt_impurity(s, is_impure, called);
        }
    }

    fn scan_stmt_impurity(stmt: &HirStmt, is_impure: &mut bool, called: &mut Vec<FnId>) {
        match &stmt.kind {
            HirStmtKind::LocalDecl { value, .. }
            | HirStmtKind::Expr(value)
            | HirStmtKind::Assert { cond: value, .. } => {
                Self::scan_expr_impurity(value, is_impure, called);
            }
            HirStmtKind::Assign { target, value, .. } => {
                Self::scan_expr_impurity(target, is_impure, called);
                Self::scan_expr_impurity(value, is_impure, called);
            }
            HirStmtKind::Return(Some(e)) => Self::scan_expr_impurity(e, is_impure, called),
            HirStmtKind::Return(None) | HirStmtKind::Break | HirStmtKind::Continue => {}
            HirStmtKind::If {
                branches,
                else_block,
            } => {
                for b in branches {
                    Self::scan_expr_impurity(&b.cond, is_impure, called);
                    Self::scan_block_impurity(&b.body, is_impure, called);
                }
                if let Some(eb) = else_block {
                    Self::scan_block_impurity(eb, is_impure, called);
                }
            }
            HirStmtKind::For { kind, body } => {
                match kind {
                    HirForKind::Infinite => {}
                    HirForKind::While(c) => Self::scan_expr_impurity(c, is_impure, called),
                    HirForKind::ForRange { start, end, .. } => {
                        Self::scan_expr_impurity(start, is_impure, called);
                        Self::scan_expr_impurity(end, is_impure, called);
                    }
                    HirForKind::ForEach { iter, .. } => {
                        Self::scan_expr_impurity(iter, is_impure, called);
                    }
                }
                Self::scan_block_impurity(body, is_impure, called);
            }
            HirStmtKind::Switch(sw) => {
                Self::scan_expr_impurity(&sw.scrutinee, is_impure, called);
                for arm in &sw.cases {
                    Self::scan_block_impurity(&arm.body, is_impure, called);
                    if let Some(v) = &arm.value {
                        Self::scan_expr_impurity(v, is_impure, called);
                    }
                }
            }
            HirStmtKind::Defer(b) => Self::scan_block_impurity(b, is_impure, called),
            HirStmtKind::With { value, body, .. } => {
                Self::scan_expr_impurity(value, is_impure, called);
                Self::scan_block_impurity(body, is_impure, called);
            }
        }
    }

    fn scan_expr_impurity(expr: &HirExpr, is_impure: &mut bool, called: &mut Vec<FnId>) {
        match &expr.kind {
            HirExprKind::Global(_) | HirExprKind::CallIndirect { .. } => {
                *is_impure = true;
            }
            HirExprKind::Call { callee, args } => {
                called.push(*callee);
                for a in args {
                    Self::scan_expr_impurity(&a.value, is_impure, called);
                }
            }
            HirExprKind::MethodCall {
                receiver,
                method,
                args,
            } => {
                if let HirMethod::User(fid) = method {
                    called.push(*fid);
                } else if matches!(
                    method,
                    HirMethod::OutPrint
                        | HirMethod::AtomicStore
                        | HirMethod::AtomicAdd
                        | HirMethod::LockSet
                        | HirMethod::LockReplace
                ) {
                    *is_impure = true;
                }
                Self::scan_expr_impurity(receiver, is_impure, called);
                for a in args {
                    Self::scan_expr_impurity(&a.value, is_impure, called);
                }
            }
            HirExprKind::Unary { expr: operand, .. }
            | HirExprKind::Widen { expr: operand, .. }
            | HirExprKind::Convert { expr: operand, .. }
            | HirExprKind::ArrayToView(operand)
            | HirExprKind::ListToView(operand)
            | HirExprKind::Field { object: operand, .. }
            | HirExprKind::Ref(operand)
            | HirExprKind::Weak(operand)
            | HirExprKind::RefDeref(operand)
            | HirExprKind::AtomicNew(operand)
            | HirExprKind::LockNew(operand)
            | HirExprKind::OptionSome(operand)
            | HirExprKind::ResultErr(operand)
            | HirExprKind::Try { expr: operand, .. } => {
                Self::scan_expr_impurity(operand, is_impure, called);
            }
            HirExprKind::ResultOk(Some(e)) => Self::scan_expr_impurity(e, is_impure, called),
            HirExprKind::Binary { lhs, rhs, .. }
            | HirExprKind::Index {
                object: lhs,
                index: rhs,
            }
            | HirExprKind::RefSame { lhs, rhs } => {
                Self::scan_expr_impurity(lhs, is_impure, called);
                Self::scan_expr_impurity(rhs, is_impure, called);
            }
            HirExprKind::Slice {
                object, start, end, ..
            } => {
                Self::scan_expr_impurity(object, is_impure, called);
                if let Some(s) = start {
                    Self::scan_expr_impurity(s, is_impure, called);
                }
                if let Some(e) = end {
                    Self::scan_expr_impurity(e, is_impure, called);
                }
            }
            HirExprKind::ArrayLit(es) | HirExprKind::EnumVariant { args: es, .. } => {
                for e in es {
                    Self::scan_expr_impurity(e, is_impure, called);
                }
            }
            HirExprKind::StructLit { fields, .. } => {
                for (_, e) in fields {
                    Self::scan_expr_impurity(e, is_impure, called);
                }
            }
            HirExprKind::If(ie) => {
                for b in &ie.branches {
                    Self::scan_expr_impurity(&b.cond, is_impure, called);
                    Self::scan_expr_impurity(&b.value, is_impure, called);
                }
                Self::scan_expr_impurity(&ie.else_expr, is_impure, called);
            }
            HirExprKind::Switch(sw) => {
                Self::scan_expr_impurity(&sw.scrutinee, is_impure, called);
                for arm in &sw.cases {
                    Self::scan_block_impurity(&arm.body, is_impure, called);
                    if let Some(v) = &arm.value {
                        Self::scan_expr_impurity(v, is_impure, called);
                    }
                }
            }
            HirExprKind::Or { expr, fallback, .. } => {
                Self::scan_expr_impurity(expr, is_impure, called);
                match &**fallback {
                    HirOrFallback::Default(e) => Self::scan_expr_impurity(e, is_impure, called),
                    HirOrFallback::Block { body, .. } => {
                        Self::scan_block_impurity(body, is_impure, called);
                    }
                }
            }
            HirExprKind::Closure(c) => {
                Self::scan_block_impurity(&c.body, is_impure, called);
            }
            _ => {}
        }
    }

    fn check_block_assert_callees(&mut self, blk: &HirBlock, impure: &HashSet<FnId>) {
        for s in &blk.stmts {
            match &s.kind {
                HirStmtKind::Assert { cond, .. } => {
                    self.check_expr_assert_callees(cond, impure);
                }
                HirStmtKind::If {
                    branches,
                    else_block,
                } => {
                    for b in branches {
                        self.check_block_assert_callees(&b.body, impure);
                    }
                    if let Some(eb) = else_block {
                        self.check_block_assert_callees(eb, impure);
                    }
                }
                HirStmtKind::For { body, .. } => self.check_block_assert_callees(body, impure),
                HirStmtKind::Switch(sw) => {
                    for arm in &sw.cases {
                        self.check_block_assert_callees(&arm.body, impure);
                    }
                }
                HirStmtKind::Defer(b) | HirStmtKind::With { body: b, .. } => {
                    self.check_block_assert_callees(b, impure);
                }
                _ => {}
            }
        }
    }

    fn check_expr_assert_callees(&mut self, expr: &HirExpr, impure: &HashSet<FnId>) {
        match &expr.kind {
            HirExprKind::Call { callee, args } => {
                if impure.contains(callee) {
                    let name = self.fn_sigs[callee.0].name.clone();
                    self.errors.push(
                        SemaError::new(
                            format!("`assert` cannot call impure function `{name}`"),
                            expr.span,
                        )
                        .with_note("functions that touch mutable globals, `mut` parameters, closures, or capabilities are impure")
                        .with_fix(format!("call `{name}` into a local variable before the `assert`, or use a pure function")),
                    );
                }
                for a in args {
                    self.check_expr_assert_callees(&a.value, impure);
                }
            }
            HirExprKind::MethodCall {
                receiver,
                method,
                args,
            } => {
                if let HirMethod::User(fid) = method
                    && impure.contains(fid)
                {
                    let name = self.fn_sigs[fid.0].name.clone();
                    self.errors.push(
                        SemaError::new(
                            format!("`assert` cannot call impure method `{name}`"),
                            expr.span,
                        )
                        .with_fix("use a pure method in `assert`"),
                    );
                }
                self.check_expr_assert_callees(receiver, impure);
                for a in args {
                    self.check_expr_assert_callees(&a.value, impure);
                }
            }
            HirExprKind::Unary { expr: operand, .. }
            | HirExprKind::Widen { expr: operand, .. }
            | HirExprKind::Convert { expr: operand, .. }
            | HirExprKind::ArrayToView(operand)
            | HirExprKind::ListToView(operand)
            | HirExprKind::Field { object: operand, .. }
            | HirExprKind::Ref(operand)
            | HirExprKind::Weak(operand)
            | HirExprKind::RefDeref(operand)
            | HirExprKind::OptionSome(operand)
            | HirExprKind::ResultErr(operand)
            | HirExprKind::Try { expr: operand, .. } => {
                self.check_expr_assert_callees(operand, impure);
            }
            HirExprKind::ResultOk(Some(e)) => self.check_expr_assert_callees(e, impure),
            HirExprKind::Binary { lhs, rhs, .. }
            | HirExprKind::Index {
                object: lhs,
                index: rhs,
            }
            | HirExprKind::RefSame { lhs, rhs } => {
                self.check_expr_assert_callees(lhs, impure);
                self.check_expr_assert_callees(rhs, impure);
            }
            HirExprKind::Slice {
                object, start, end, ..
            } => {
                self.check_expr_assert_callees(object, impure);
                if let Some(s) = start {
                    self.check_expr_assert_callees(s, impure);
                }
                if let Some(e) = end {
                    self.check_expr_assert_callees(e, impure);
                }
            }
            HirExprKind::ArrayLit(es) | HirExprKind::EnumVariant { args: es, .. } => {
                for e in es {
                    self.check_expr_assert_callees(e, impure);
                }
            }
            HirExprKind::StructLit { fields, .. } => {
                for (_, e) in fields {
                    self.check_expr_assert_callees(e, impure);
                }
            }
            HirExprKind::If(ie) => {
                for b in &ie.branches {
                    self.check_expr_assert_callees(&b.cond, impure);
                    self.check_expr_assert_callees(&b.value, impure);
                }
                self.check_expr_assert_callees(&ie.else_expr, impure);
            }
            HirExprKind::Switch(sw) => {
                self.check_expr_assert_callees(&sw.scrutinee, impure);
                for arm in &sw.cases {
                    if let Some(v) = &arm.value {
                        self.check_expr_assert_callees(v, impure);
                    }
                    for s in &arm.body.stmts {
                        if let HirStmtKind::Expr(e) = &s.kind {
                            self.check_expr_assert_callees(e, impure);
                        }
                    }
                }
            }
            HirExprKind::Or { expr, fallback, .. } => {
                self.check_expr_assert_callees(expr, impure);
                if let HirOrFallback::Default(e) = &**fallback {
                    self.check_expr_assert_callees(e, impure);
                }
            }
            _ => {}
        }
    }

    fn check_ref_same_call(
        &mut self,
        args: &[proto_syntax::ast::CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if args.len() != 2 {
            self.errors.push(
                SemaError::new(
                    format!("`ref.same` takes 2 arguments, but got {}", args.len()),
                    span,
                )
                .with_fix("write `ref.same(a, b)`"),
            );
            return hir_error(span);
        }
        for a in args {
            if a.mutable || a.mode == ParamMode::Own {
                self.errors.push(
                    SemaError::new("`ref.same` only reads its arguments", a.span)
                        .with_fix(format!("write `{}`", self.slice(a.value.span))),
                );
            }
        }
        let lhs = self.check_expr(&args[0].value, None, ctx);
        let rhs = self.check_expr(&args[1].value, Some(&lhs.ty), ctx);
        if lhs.ty.is_error() || rhs.ty.is_error() {
            return hir_error(span);
        }
        match (&lhs.ty, &rhs.ty) {
            (Type::Ref(t1), Type::Ref(t2)) if t1 == t2 => HirExpr {
                kind: HirExprKind::RefSame {
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                ty: Type::Bool,
                span,
            },
            (Type::Ref(_), Type::Ref(_)) => {
                let lt = self.type_name(&lhs.ty);
                let rt = self.type_name(&rhs.ty);
                self.errors.push(
                    SemaError::new(
                        format!("`ref.same` expects two refs of the same type, got `{lt}` and `{rt}`"),
                        span,
                    )
                    .with_fix("compare two `ref` values of the same type"),
                );
                hir_error(span)
            }
            _ => {
                self.errors.push(
                    SemaError::new("`ref.same` expects two `ref T` values", span)
                        .with_fix("use `==` for value equality or pass two `ref` handles"),
                );
                hir_error(span)
            }
        }
    }

    fn check_atomic_new_call(
        &mut self,
        args: &[proto_syntax::ast::CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if args.len() != 1 {
            self.errors.push(
                SemaError::new(
                    format!("`Atomic.new` takes 1 argument, but got {}", args.len()),
                    span,
                )
                .with_fix("write `Atomic.new(0)`"),
            );
            return hir_error(span);
        }
        let val = self.check_expr(&args[0].value, None, ctx);
        if val.ty.is_error() {
            return hir_error(span);
        }
        if !matches!(val.ty, Type::Int(_) | Type::Bool) {
            let name = self.type_name(&val.ty);
            self.errors.push(
                SemaError::new(
                    format!("`Atomic.new` only supports integer types and `bool`, got `{name}`"),
                    args[0].span,
                )
                .with_fix("use `Lock.new(...)` for non-scalar shared state"),
            );
            return hir_error(span);
        }
        let inner = val.ty.clone();
        HirExpr {
            kind: HirExprKind::AtomicNew(Box::new(val)),
            ty: Type::Atomic(Box::new(inner)),
            span,
        }
    }

    fn check_lock_new_call(
        &mut self,
        args: &[proto_syntax::ast::CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if args.len() != 1 {
            self.errors.push(
                SemaError::new(
                    format!("`Lock.new` takes 1 argument, but got {}", args.len()),
                    span,
                )
                .with_fix("write `Lock.new(initial_value)`"),
            );
            return hir_error(span);
        }
        let val = self.check_expr(&args[0].value, None, ctx);
        if val.ty.is_error() {
            return hir_error(span);
        }
        if is_view_type(&val.ty, &self.struct_defs, &self.enum_defs) {
            let name = self.type_name(&val.ty);
            self.errors.push(
                SemaError::new(format!("cannot store view `{name}` inside `Lock`"), args[0].span)
                    .with_fix("use an owned type inside `Lock`"),
            );
            return hir_error(span);
        }
        if contains_capability(&val.ty, &self.struct_defs, &self.enum_defs) {
            self.errors.push(
                SemaError::new("cannot store a capability inside `Lock`", args[0].span)
                    .with_fix("pass capabilities explicitly as parameters"),
            );
            return hir_error(span);
        }
        let inner = val.ty.clone();
        HirExpr {
            kind: HirExprKind::LockNew(Box::new(val)),
            ty: Type::Lock(Box::new(inner)),
            span,
        }
    }

    fn check_list_method_call(
        &mut self,
        hir_recv: HirExpr,
        elem_ty: Type,
        method: &proto_syntax::ast::Ident,
        args: &[proto_syntax::ast::CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let mut require_mut_recv = |this: &mut Self, recv: &HirExpr| {
            if let Err(err) = this.check_place_mutability(recv, ctx) {
                this.errors.push(*err);
            }
            this.mark_capture_mutated(recv, ctx);
        };
        let int_ty = Type::Int(IntKind::Int);
        match method.name.as_str() {
            "push" => {
                require_mut_recv(self, &hir_recv);
                let params = [ParamSig {
                    mutable: false,
                    mode: ParamMode::Own,
                    name: "value".to_string(),
                    ty: elem_ty,
                    span: method.span,
                }];
                let hir_args = self.check_call_args("push", &params, args, span, ctx);
                HirExpr {
                    kind: HirExprKind::MethodCall {
                        receiver: Box::new(hir_recv),
                        method: HirMethod::ListPush,
                        args: hir_args,
                    },
                    ty: Type::Void,
                    span,
                }
            }
            "try_push" => {
                require_mut_recv(self, &hir_recv);
                let alloc_err = Type::Enum(self.ensure_alloc_error_enum());
                let params = [ParamSig {
                    mutable: false,
                    mode: ParamMode::Own,
                    name: "value".to_string(),
                    ty: elem_ty,
                    span: method.span,
                }];
                let hir_args = self.check_call_args("try_push", &params, args, span, ctx);
                HirExpr {
                    kind: HirExprKind::MethodCall {
                        receiver: Box::new(hir_recv),
                        method: HirMethod::ListTryPush,
                        args: hir_args,
                    },
                    ty: Type::Result {
                        ok: Box::new(Type::Void),
                        err: Box::new(alloc_err),
                    },
                    span,
                }
            }
            "pop" => {
                require_mut_recv(self, &hir_recv);
                let hir_args = self.check_call_args("pop", &[], args, span, ctx);
                HirExpr {
                    kind: HirExprKind::MethodCall {
                        receiver: Box::new(hir_recv),
                        method: HirMethod::ListPop,
                        args: hir_args,
                    },
                    ty: Type::Option(Box::new(elem_ty)),
                    span,
                }
            }
            "clear" => {
                require_mut_recv(self, &hir_recv);
                let hir_args = self.check_call_args("clear", &[], args, span, ctx);
                HirExpr {
                    kind: HirExprKind::MethodCall {
                        receiver: Box::new(hir_recv),
                        method: HirMethod::ListClear,
                        args: hir_args,
                    },
                    ty: Type::Void,
                    span,
                }
            }
            "truncate" => {
                require_mut_recv(self, &hir_recv);
                let params = [ParamSig {
                    mutable: false,
                    mode: ParamMode::Read,
                    name: "new_len".to_string(),
                    ty: int_ty,
                    span: method.span,
                }];
                let hir_args = self.check_call_args("truncate", &params, args, span, ctx);
                HirExpr {
                    kind: HirExprKind::MethodCall {
                        receiver: Box::new(hir_recv),
                        method: HirMethod::ListTruncate,
                        args: hir_args,
                    },
                    ty: Type::Void,
                    span,
                }
            }
            "reserve" => {
                require_mut_recv(self, &hir_recv);
                let params = [ParamSig {
                    mutable: false,
                    mode: ParamMode::Read,
                    name: "cap".to_string(),
                    ty: int_ty,
                    span: method.span,
                }];
                let hir_args = self.check_call_args("reserve", &params, args, span, ctx);
                HirExpr {
                    kind: HirExprKind::MethodCall {
                        receiver: Box::new(hir_recv),
                        method: HirMethod::ListReserve,
                        args: hir_args,
                    },
                    ty: Type::Void,
                    span,
                }
            }
            "try_reserve" => {
                require_mut_recv(self, &hir_recv);
                let alloc_err = Type::Enum(self.ensure_alloc_error_enum());
                let params = [ParamSig {
                    mutable: false,
                    mode: ParamMode::Read,
                    name: "cap".to_string(),
                    ty: int_ty,
                    span: method.span,
                }];
                let hir_args = self.check_call_args("try_reserve", &params, args, span, ctx);
                HirExpr {
                    kind: HirExprKind::MethodCall {
                        receiver: Box::new(hir_recv),
                        method: HirMethod::ListTryReserve,
                        args: hir_args,
                    },
                    ty: Type::Result {
                        ok: Box::new(Type::Void),
                        err: Box::new(alloc_err),
                    },
                    span,
                }
            }
            "clone" => {
                let hir_args = self.check_call_args("clone", &[], args, span, ctx);
                if self.type_contains_unboxed_fn(&elem_ty) {
                    self.errors.push(
                        SemaError::new(
                            format!(
                                "cannot clone `[..]{}` because `fn(...)` values cannot be cloned",
                                self.type_name(&elem_ty)
                            ),
                            span,
                        )
                        .with_note("an `own` closure uniquely owns its captured environment")
                        .with_fix("wrap the closure in `ref` or avoid cloning the list"),
                    );
                }
                HirExpr {
                    kind: HirExprKind::MethodCall {
                        receiver: Box::new(hir_recv),
                        method: HirMethod::ListClone,
                        args: hir_args,
                    },
                    ty: Type::List(Box::new(elem_ty)),
                    span,
                }
            }
            "try_clone" => {
                let alloc_err = Type::Enum(self.ensure_alloc_error_enum());
                let hir_args = self.check_call_args("try_clone", &[], args, span, ctx);
                if self.type_contains_unboxed_fn(&elem_ty) {
                    self.errors.push(
                        SemaError::new(
                            format!(
                                "cannot clone `[..]{}` because `fn(...)` values cannot be cloned",
                                self.type_name(&elem_ty)
                            ),
                            span,
                        )
                        .with_note("an `own` closure uniquely owns its captured environment")
                        .with_fix("wrap the closure in `ref` or avoid cloning the list"),
                    );
                }
                HirExpr {
                    kind: HirExprKind::MethodCall {
                        receiver: Box::new(hir_recv),
                        method: HirMethod::ListTryClone,
                        args: hir_args,
                    },
                    ty: Type::Result {
                        ok: Box::new(Type::List(Box::new(elem_ty))),
                        err: Box::new(alloc_err),
                    },
                    span,
                }
            }
            _ => {
                self.report_missing_method(&hir_recv, hir_recv.span, method, args);
                hir_error(span)
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_ref_method_call(
        &mut self,
        hir_recv: HirExpr,
        inner_ty: Type,
        recv_span: Span,
        method: &proto_syntax::ast::Ident,
        args: &[proto_syntax::ast::CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if method.name == "clone" {
            let hir_args = self.check_call_args("clone", &[], args, span, ctx);
            return HirExpr {
                kind: HirExprKind::MethodCall {
                    receiver: Box::new(hir_recv),
                    method: HirMethod::RefClone,
                    args: hir_args,
                },
                ty: Type::Ref(Box::new(inner_ty)),
                span,
            };
        }
        if let Type::Struct(sid) = inner_ty
            && self
                .method_map
                .contains_key(&(TypeOwner::Struct(sid), method.name.clone()))
        {
            let sname = self.struct_names[sid.0].clone();
            let deref = HirExpr {
                kind: HirExprKind::RefDeref(Box::new(hir_recv)),
                ty: Type::Struct(sid),
                span: recv_span,
            };
            return self.check_owner_method_call(
                TypeOwner::Struct(sid),
                &sname,
                deref,
                recv_span,
                method,
                args,
                span,
                ctx,
            );
        }
        if let Type::Enum(eid) = inner_ty
            && self
                .method_map
                .contains_key(&(TypeOwner::Enum(eid), method.name.clone()))
        {
            let ename = self.enum_names[eid.0].clone();
            let deref = HirExpr {
                kind: HirExprKind::RefDeref(Box::new(hir_recv)),
                ty: Type::Enum(eid),
                span: recv_span,
            };
            return self.check_owner_method_call(
                TypeOwner::Enum(eid),
                &ename,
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
            if !is_copy_type(&inner_ty, &self.struct_defs, &self.enum_defs) {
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

    fn check_weak_method_call(
        &mut self,
        hir_recv: HirExpr,
        inner_ty: Type,
        method: &proto_syntax::ast::Ident,
        args: &[proto_syntax::ast::CallArg],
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
                self.report_missing_method(&hir_recv, hir_recv.span, method, args);
                hir_error(span)
            }
        }
    }

    fn check_atomic_method_call(
        &mut self,
        hir_recv: HirExpr,
        inner_ty: Type,
        method: &proto_syntax::ast::Ident,
        args: &[proto_syntax::ast::CallArg],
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
                    span: method.span,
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
                    span: method.span,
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
            _ => {
                self.report_missing_method(&hir_recv, hir_recv.span, method, args);
                hir_error(span)
            }
        }
    }

    fn check_lock_method_call(
        &mut self,
        hir_recv: HirExpr,
        inner_ty: Type,
        method: &proto_syntax::ast::Ident,
        args: &[proto_syntax::ast::CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        match method.name.as_str() {
            "get" => {
                let hir_args = self.check_call_args("get", &[], args, span, ctx);
                if !is_copy_type(&inner_ty, &self.struct_defs, &self.enum_defs) {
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
                    span: method.span,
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
                    span: method.span,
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
                self.report_missing_method(&hir_recv, hir_recv.span, method, args);
                hir_error(span)
            }
        }
    }

    fn check_closure_expr(
        &mut self,
        closure: &ClosureExpr,
        expected: Option<&Type>,
        outer_ctx: &mut FnContext,
    ) -> HirExpr {
        let (exp_params, exp_ret) = match expected {
            Some(Type::Fn { params, ret, .. }) => (Some(params.as_slice()), Some(ret.as_ref())),
            _ => (None, None),
        };

        if let Some(ep) = exp_params
            && ep.len() != closure.params.len()
        {
            self.errors.push(
                SemaError::new(
                    format!(
                        "closure takes {} parameter(s), but expected {}",
                        closure.params.len(),
                        ep.len()
                    ),
                    closure.span,
                )
                .with_fix(format!("change the closure to take {} parameter(s)", ep.len())),
            );
            return hir_error(closure.span);
        }

        let explicit_ret = closure
            .return_type
            .as_ref()
            .map(|rt| self.resolve_type_inner(rt, true));
        let target_ret = explicit_ret
            .clone()
            .or_else(|| exp_ret.cloned())
            .unwrap_or(Type::Void);

        let mut inner_ctx = FnContext::new(None, None, target_ret.clone());
        inner_ctx.outer_locals = outer_ctx.snapshot_outer_locals();
        inner_ctx.is_own_closure = closure.is_own;

        let mut hir_params = Vec::with_capacity(closure.params.len());
        let mut fn_param_tys = Vec::with_capacity(closure.params.len());
        let mut param_err = false;
        for (idx, p) in closure.params.iter().enumerate() {
            let pty = if let Some(ref ty_ast) = p.ty {
                self.resolve_type(ty_ast)
            } else if let Some(ep) = exp_params.and_then(|ps| ps.get(idx)) {
                ep.ty.clone()
            } else {
                self.errors.push(
                    SemaError::new(
                        format!("cannot tell the type of closure parameter `{}`", p.name.name),
                        p.span,
                    )
                    .with_fix(format!(
                        "write `({}: int) => ...` or pass the closure where a `fn(...)` type is expected",
                        p.name.name
                    )),
                );
                param_err = true;
                Type::Error
            };
            let mode = if p.mode == ParamMode::Read
                && let Some(ep) = exp_params.and_then(|ps| ps.get(idx))
                && ep.mode != ParamMode::Read
            {
                ep.mode
            } else {
                p.mode
            };
            let lid = inner_ctx.declare_with_mode(
                p.name.name.clone(),
                mode.is_mut(),
                mode,
                pty.clone(),
                p.span,
                LocalOrigin::Param,
            );
            hir_params.push(HirParam {
                local_id: lid,
                mutable: mode.is_mut(),
                mode,
                name: p.name.name.clone(),
                ty: pty.clone(),
                span: p.span,
            });
            fn_param_tys.push(FnParamType { mode, ty: pty });
        }

        let (body, inferred_ret) = match &closure.body {
            ClosureBody::Expr(expr) => {
                let hint = explicit_ret.as_ref().or(exp_ret);
                let raw = self.check_expr(expr, hint, &mut inner_ctx);
                let (val, ret_ty) = if let Some(target) = hint {
                    let c = self.coerce_or_error(raw, target);
                    let t = if c.ty.is_never() {
                        target.clone()
                    } else {
                        c.ty.clone()
                    };
                    (c, t)
                } else {
                    let t = raw.ty.clone();
                    (raw, t)
                };
                let stmts = if matches!(ret_ty, Type::Void) {
                    vec![HirStmt {
                        kind: HirStmtKind::Expr(val),
                        span: expr.span,
                    }]
                } else {
                    vec![HirStmt {
                        kind: HirStmtKind::Return(Some(val)),
                        span: expr.span,
                    }]
                };
                (
                    HirBlock {
                        stmts,
                        span: expr.span,
                    },
                    ret_ty,
                )
            }
            ClosureBody::Block(blk) => {
                let hblk = self.check_block(blk, &mut inner_ctx, false);
                if !matches!(target_ret, Type::Void | Type::Error) && !block_always_returns(&hblk) {
                    let rname = self.type_name(&target_ret);
                    self.errors.push(
                        SemaError::new(
                            format!("closure can reach the end without returning `{rname}`"),
                            closure.span,
                        )
                        .with_fix(format!("add `return ...` returning `{rname}` on every path")),
                    );
                }
                (hblk, target_ret)
            }
        };

        for (idx, local) in inner_ctx.locals.iter().enumerate() {
            if !inner_ctx.local_used[idx]
                && inner_ctx.local_origins[idx] != LocalOrigin::Param
                && local.name != "_"
                && !local.ty.is_error()
            {
                let mut err = SemaError::new(
                    format!("unused local variable `{}`", local.name),
                    local.span,
                )
                .with_fix("name it `_`");
                if local.name.starts_with('_') {
                    err = err.with_note("only `_` discards; a leading `_` is part of the name");
                }
                if !inner_ctx.local_written[idx]
                    && inner_ctx.local_origins[idx] != LocalOrigin::ForMut
                {
                    err = err.with_safe_fix(
                        inner_ctx.local_decl_spans[idx],
                        "_",
                        format!("renamed `{}` to `_`", local.name),
                    );
                }
                self.errors.push(err);
            }
        }

        let mutates_capture = !inner_ctx.mutated_captures.is_empty();
        let mut first_mut_cap: Option<String> = None;
        for cap in &mut inner_ctx.captures {
            // If this capture came from an enclosing grandparent function (nested closures),
            // materialize it in `outer_ctx` so `cap.outer_local` always refers to `outer_ctx`.
            let resolved_outer = if let Some(lid) = outer_ctx.lookup(&cap.name) {
                lid
            } else if let Some(outer_cap_lid) = outer_ctx.capture_outer(&cap.name, cap.span) {
                outer_cap_lid
            } else {
                cap.outer_local
            };
            cap.outer_local = resolved_outer;
            outer_ctx.mark_used(cap.outer_local);
            if inner_ctx.mutated_captures.contains(&cap.inner_local) {
                cap.mutated = true;
                if first_mut_cap.is_none() {
                    first_mut_cap = Some(cap.name.clone());
                }
                if !closure.is_own {
                    outer_ctx.mark_written(cap.outer_local);
                    if outer_ctx.is_captured_local(cap.outer_local) {
                        outer_ctx.mutated_captures.insert(cap.outer_local);
                    }
                }
            }
        }

        if mutates_capture && !closure.is_mut {
            let cap_name = first_mut_cap.as_deref().unwrap_or("its capture");
            let fix_preview = if closure.is_own {
                "write `mut own (...) => ...`"
            } else {
                "write `mut (...) => ...`"
            };
            self.errors.push(
                SemaError::new(
                    format!(
                        "closure changes captured variable `{cap_name}` and must be marked `mut`"
                    ),
                    closure.span,
                )
                .with_fix(fix_preview)
                .with_safe_fix(
                    Span::new(closure.span.start, closure.span.start),
                    "mut ",
                    "added `mut` to closure",
                ),
            );
        }

        if param_err {
            return hir_error(closure.span);
        }

        let is_mut = closure.is_mut || mutates_capture;
        let fn_ty = Type::Fn {
            is_mut,
            params: fn_param_tys,
            ret: Box::new(inferred_ret.clone()),
        };
        HirExpr {
            kind: HirExprKind::Closure(Box::new(HirClosure {
                is_mut,
                is_own: closure.is_own,
                params: hir_params,
                return_type: inferred_ret,
                locals: inner_ctx.locals,
                captures: inner_ctx.captures,
                mutates_capture,
                body,
                span: closure.span,
            })),
            ty: fn_ty,
            span: closure.span,
        }
    }

    fn mark_capture_mutated(&self, expr: &HirExpr, ctx: &mut FnContext) {
        match &expr.kind {
            HirExprKind::Local(lid) => {
                if ctx.is_captured_local(*lid) {
                    ctx.mutated_captures.insert(*lid);
                }
            }
            HirExprKind::Field { object, .. }
            | HirExprKind::Index { object, .. }
            | HirExprKind::RefDeref(object)
            | HirExprKind::ArrayToView(object)
            | HirExprKind::ListToView(object) => self.mark_capture_mutated(object, ctx),
            _ => {}
        }
    }

    fn check_mut_fn_binding(
        &mut self,
        expr: &HirExpr,
        span: Span,
        is_call: bool,
        ctx: &mut FnContext,
    ) {
        let action = if is_call { "call" } else { "pass" };
        match &expr.kind {
            HirExprKind::Local(lid) => {
                let is_fn_param = ctx.local_origins[lid.0] == LocalOrigin::Param
                    && !ctx.is_captured_local(*lid);
                if !is_fn_param && !ctx.locals[lid.0].mutable {
                    let name = ctx.locals[lid.0].name.clone();
                    self.errors.push(
                        SemaError::new(
                            format!("cannot {action} `mut fn` value `{name}` without a `mut` binding"),
                            span,
                        )
                        .with_fix(format!("declare it with `mut {name} := ...`")),
                    );
                }
                self.mark_capture_mutated(expr, ctx);
            }
            HirExprKind::Field { .. } | HirExprKind::Index { .. } | HirExprKind::RefDeref(_) => {
                if let Err(err) = self.check_place_mutability(expr, ctx) {
                    let fix = err
                        .fix
                        .clone()
                        .unwrap_or_else(|| "declare the owner with `mut`".to_string());
                    self.errors.push(
                        SemaError::new(
                            format!("cannot {action} `mut fn` value through a read-only binding"),
                            span,
                        )
                        .with_fix(fix),
                    );
                }
                self.mark_capture_mutated(expr, ctx);
            }
            _ => {}
        }
    }

    fn can_assign_or_widen(&self, from: &Type, to: &Type) -> bool {
        if from == to {
            return true;
        }
        if let (Some(a), Some(b)) = (from.as_int(), to.as_int()) {
            return a.can_widen_to(b);
        }
        if let (Type::Array { elem: a, .. } | Type::List(a), Type::View(b)) = (from, to) {
            return a == b;
        }
        matches!(
            (from, to),
            (
                Type::Fn {
                    is_mut: false,
                    params: a,
                    ret: ra,
                },
                Type::Fn {
                    is_mut: true,
                    params: b,
                    ret: rb,
                },
            ) if a == b && ra == rb
        )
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
                        "`{ty_name}` has no method `{}`, but a function `{}(...)` exists",
                        method.name, method.name
                    ),
                    method.span,
                )
                .with_fix(call_fix),
            );
        } else {
            self.errors.push(SemaError::new(
                format!("`{ty_name}` has no method `{}`", method.name),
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
        // Plain enum variant construction: `Color.Red`, `Shape.Point`.
        if let ExprKind::Ident(type_ident) = &object.kind
            && ctx.lookup(&type_ident.name).is_none()
            && !self.const_map.contains_key(&type_ident.name)
            && let Some(&eid) = self.enum_map.get(&type_ident.name)
        {
            if let Some(v_idx) = self.enum_defs[eid.0]
                .variants
                .iter()
                .position(|v| v.name == field.name)
            {
                let vdef = &self.enum_defs[eid.0].variants[v_idx];
                if !vdef.fields.is_empty() {
                    let count = vdef.fields.len();
                    let arg_s = if count == 1 {
                        "1 argument".to_string()
                    } else {
                        format!("{count} arguments")
                    };
                    self.errors.push(
                        SemaError::new(
                            format!(
                                "`{}.{}` needs {arg_s}",
                                type_ident.name, field.name
                            ),
                            span,
                        )
                        .with_fix(format!("write `{}.{}(...)`", type_ident.name, field.name)),
                    );
                    return hir_error(span);
                }
                return HirExpr {
                    kind: HirExprKind::EnumVariant {
                        enum_id: eid,
                        variant_idx: v_idx,
                        args: Vec::new(),
                    },
                    ty: Type::Enum(eid),
                    span,
                };
            }
            self.errors.push(
                SemaError::new(
                    format!("enum `{}` has no variant `{}`", type_ident.name, field.name),
                    field.span,
                )
                .with_fix(format!(
                    "check the variants defined in `enum {}`",
                    type_ident.name
                )),
            );
            return hir_error(span);
        }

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
                            format!("`Env` has no field `{}`", field.name),
                            field.span,
                        )
                        .with_fix("use `env.out`"),
                    );
                    hir_error(span)
                }
            }
            Type::Array { .. } | Type::View(_) | Type::List(_) | Type::String => {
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
                            format!("`{ty_name}` has no field `{}`", field.name),
                            field.span,
                        )
                        .with_fix("only `.len` is available on arrays, lists, views, and strings"),
                    );
                    hir_error(span)
                }
            }
            Type::Ref(inner) => {
                let inner_ty = (**inner).clone();
                match inner_ty {
                    Type::Struct(sid) => {
                        let sdef = &self.struct_defs[sid.0];
                        if let Some((idx, fdef)) = sdef
                            .fields
                            .iter()
                            .enumerate()
                            .find(|(_, f)| f.name == field.name)
                        {
                            let ty = fdef.ty.clone();
                            let deref_span = hir_obj.span;
                            let deref = HirExpr {
                                kind: HirExprKind::RefDeref(Box::new(hir_obj)),
                                ty: Type::Struct(sid),
                                span: deref_span,
                            };
                            HirExpr {
                                kind: HirExprKind::Field {
                                    object: Box::new(deref),
                                    field: HirField::StructField(idx),
                                },
                                ty,
                                span,
                            }
                        } else {
                            let sname = sdef.name.clone();
                            self.errors.push(SemaError::new(
                                format!("struct `{sname}` has no field `{}`", field.name),
                                field.span,
                            ));
                            hir_error(span)
                        }
                    }
                    other => {
                        let ty_name = self.type_name(&Type::Ref(Box::new(other)));
                        self.errors.push(SemaError::new(
                            format!("`{ty_name}` has no field `{}`", field.name),
                            field.span,
                        ));
                        hir_error(span)
                    }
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
                        format!("struct `{sname}` has no field `{}`", field.name),
                        field.span,
                    ));
                    hir_error(span)
                }
            }
            other => {
                let ty_name = self.type_name(other);
                self.errors.push(SemaError::new(
                    format!("`{ty_name}` has no field `{}`", field.name),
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
            Type::View(elem) | Type::List(elem) => (None, (**elem).clone()),
            other => {
                let ty_name = self.type_name(other);
                self.errors.push(
                    SemaError::new(format!("cannot index into `{ty_name}`"), object.span)
                        .with_fix("only arrays `[N]T`, lists `[..]T`, and views `[]T` can be indexed"),
                );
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
                let msg = if idx_val < 0 {
                    format!("index `{idx_val}` cannot be negative")
                } else {
                    format!("index `{idx_val}` is past the end of this array (length {arr_len})")
                };
                let fix = if arr_len == 0 {
                    "this array is empty and has no elements".to_string()
                } else {
                    format!("use an index in `0..{arr_len}`")
                };
                self.errors.push(
                    SemaError::new(msg, index.span).with_fix(fix),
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
        if !final_elem.is_error() && is_view_type(&final_elem, &self.struct_defs, &self.enum_defs) {
            let name = self.type_name(&final_elem);
            self.errors.push(
                SemaError::new(
                    format!("array cannot store view type `{name}`"),
                    span,
                )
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
                    SemaError::new(format!("cannot create `{name}` directly"), span)
                        .with_note("code can only use capabilities it was handed")
                        .with_fix("pass capabilities down from `main(env: Env)`"),
                );
                hir_error(span)
            }
            Type::Array { len, elem } => {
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
                        format!("give explicit elements, e.g.:\n       {}", lines.join("\n       "))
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

                // Any omitted field that holds a capability or an enum (directly, nested, or
                // inside an Option/Result payload) cannot be zero-initialized.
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
                        let (label, cases) =
                            self.describe_no_zero_field(&fdef.name, &fdef.ty, &reason);
                        let mut err = SemaError::new(
                            format!("`{}` has no value", fdef.name),
                            span,
                        )
                        .with_label(label);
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
                                "give it one of:\n       {}",
                                fix_lines.join("\n       ")
                            ));
                        }
                        self.errors.push(err);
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
            Type::List(elem) => {
                if !fields.is_empty() {
                    self.errors.push(
                        SemaError::new(
                            "list literal `[..]T{}` cannot have fields",
                            fields[0].span,
                        )
                        .with_fix(format!("write `[..]{}{{}}` and add elements with `.push(...)`", self.type_name(&elem))),
                    );
                    return hir_error(span);
                }
                if is_view_type(&elem, &self.struct_defs, &self.enum_defs) {
                    let name = self.type_name(&elem);
                    self.errors.push(
                        SemaError::new(
                            format!("list `[..]{name}` cannot store a view type"),
                            span,
                        )
                        .with_fix("use an owned element type instead of a view"),
                    );
                    return hir_error(span);
                }
                if contains_capability(&elem, &self.struct_defs, &self.enum_defs) {
                    self.errors.push(
                        SemaError::new(
                            "list cannot store a capability",
                            span,
                        )
                        .with_fix("pass capabilities explicitly instead of storing them in a list"),
                    );
                    return hir_error(span);
                }
                HirExpr {
                    kind: HirExprKind::ListZero {
                        elem: (*elem).clone(),
                    },
                    ty: Type::List(elem),
                    span,
                }
            }
            Type::Option(inner) => {
                if !fields.is_empty() {
                    let ty_name = self.type_name(&Type::Option(inner));
                    self.errors.push(
                        SemaError::new(
                            format!("`{ty_name}{{}}` cannot have fields"),
                            fields[0].span,
                        )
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
                    SemaError::new(
                        format!("cannot create `{name}` with `{{...}}`"),
                        span,
                    )
                    .with_fix("use `T{...}` with a struct or `[N]T{}` for a zero-filled array"),
                );
                hir_error(span)
            }
        }
    }

    // ---- M2: enums, prelude constructors, match, ?, or, panic -------------

    #[allow(clippy::too_many_arguments)]
    fn check_owner_method_call(
        &mut self,
        owner: TypeOwner,
        owner_name: &str,
        hir_recv: HirExpr,
        recv_span: Span,
        method: &proto_syntax::ast::Ident,
        args: &[proto_syntax::ast::CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if let Some(&fid) = self.method_map.get(&(owner, method.name.clone())) {
            let sig = self.fn_sigs[fid.0].clone();
            let Some(recv) = sig.receiver else {
                self.errors.push(
                    SemaError::new(
                        format!(
                            "`{owner_name}.{}` does not take `self`, so call it on the type",
                            method.name
                        ),
                        method.span,
                    )
                    .with_fix(format!("write `{owner_name}.{}(...)`", method.name)),
                );
                return hir_error(span);
            };

            if recv.mutable
                && let Err(err) = self.check_place_mutability(&hir_recv, ctx)
            {
                self.errors.push(
                    (*err).with_note(format!(
                        "method `{}` changes `self` and needs `mut self`",
                        method.name
                    )),
                );
            }
            if recv.mutable {
                self.mark_capture_mutated(&hir_recv, ctx);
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
        } else if let TypeOwner::Struct(sid) = owner
            && let Some((field_idx, field_ty)) = self.struct_defs[sid.0]
                .fields
                .iter()
                .enumerate()
                .find(|(_, f)| f.name == method.name)
                .map(|(i, f)| (i, f.ty.clone()))
            && let Type::Fn {
                is_mut,
                params,
                ret,
            } = field_ty.clone()
        {
            let field_span = recv_span.merge(method.span);
            let h_callee = HirExpr {
                kind: HirExprKind::Field {
                    object: Box::new(hir_recv),
                    field: HirField::StructField(field_idx),
                },
                ty: field_ty,
                span: field_span,
            };
            if is_mut {
                self.check_mut_fn_binding(&h_callee, field_span, true, ctx);
            }
            let param_sigs: Vec<ParamSig> = params
                .iter()
                .enumerate()
                .map(|(i, p)| ParamSig {
                    mutable: p.mode.is_mut(),
                    mode: p.mode,
                    name: format!("arg{i}"),
                    ty: p.ty.clone(),
                    span: field_span,
                })
                .collect();
            let callee_desc = self.slice(field_span).to_string();
            let hir_args = self.check_call_args(&callee_desc, &param_sigs, args, span, ctx);
            HirExpr {
                kind: HirExprKind::CallIndirect {
                    callee: Box::new(h_callee),
                    args: hir_args,
                },
                ty: *ret,
                span,
            }
        } else {
            self.report_missing_method(&hir_recv, recv_span, method, args);
            hir_error(span)
        }
    }

    fn check_enum_variant_ctor(
        &mut self,
        eid: EnumId,
        v_idx: usize,
        args: &[proto_syntax::ast::CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let ename = self.enum_names[eid.0].clone();
        let vdef = self.enum_defs[eid.0].variants[v_idx].clone();
        if vdef.fields.is_empty() {
            if !args.is_empty() {
                self.errors.push(
                    SemaError::new(
                        format!(
                            "`{ename}.{}` takes no arguments, but got {}",
                            vdef.name,
                            args.len()
                        ),
                        span,
                    )
                    .with_fix(format!("write `{ename}.{}`", vdef.name)),
                );
                return hir_error(span);
            }
            return HirExpr {
                kind: HirExprKind::EnumVariant {
                    enum_id: eid,
                    variant_idx: v_idx,
                    args: Vec::new(),
                },
                ty: Type::Enum(eid),
                span,
            };
        }

        if args.len() != vdef.fields.len() {
            let expected_s = if vdef.fields.len() == 1 {
                "1 argument".to_string()
            } else {
                format!("{} arguments", vdef.fields.len())
            };
            self.errors.push(
                SemaError::new(
                    format!(
                        "`{ename}.{}` takes {expected_s}, but got {}",
                        vdef.name,
                        args.len()
                    ),
                    span,
                )
                .with_fix(format!("pass {expected_s} to `{ename}.{}`", vdef.name)),
            );
            return hir_error(span);
        }

        let mut hir_args = Vec::with_capacity(args.len());
        for (arg, field) in args.iter().zip(vdef.fields.iter()) {
            if arg.mutable {
                self.errors.push(
                    SemaError::new(
                        format!(
                            "`{ename}.{}` does not take a `mut` argument",
                            vdef.name
                        ),
                        arg.span,
                    )
                    .with_fix(format!("write `{}`", self.slice(arg.value.span))),
                );
            }
            let raw = self.check_expr(&arg.value, Some(&field.ty), ctx);
            let coerced = self.coerce_or_error(raw, &field.ty);
            hir_args.push(coerced);
        }

        HirExpr {
            kind: HirExprKind::EnumVariant {
                enum_id: eid,
                variant_idx: v_idx,
                args: hir_args,
            },
            ty: Type::Enum(eid),
            span,
        }
    }

    fn check_prelude_some(
        &mut self,
        args: &[proto_syntax::ast::CallArg],
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if args.len() != 1 {
            self.errors.push(
                SemaError::new(
                    format!("`Some` takes 1 argument, but got {}", args.len()),
                    span,
                )
                .with_fix("write `Some(value)`"),
            );
            return hir_error(span);
        }
        let arg = &args[0];
        if arg.mutable {
            self.errors.push(
                SemaError::new("`Some` does not take a `mut` argument", arg.span)
                    .with_fix(format!("write `Some({})`", self.slice(arg.value.span))),
            );
        }
        let exp_inner = match expected {
            Some(Type::Option(inner)) => Some(inner.as_ref()),
            _ => None,
        };
        let raw = self.check_expr(&arg.value, exp_inner, ctx);
        if raw.ty.is_error() {
            return hir_error(span);
        }
        let val = if let Some(target) = exp_inner {
            self.coerce_or_error(raw, target)
        } else {
            if raw.ty == Type::Void {
                self.errors.push(
                    SemaError::new(
                        "cannot put a function that returns nothing inside `Some(...)`",
                        arg.span,
                    )
                    .with_fix("pass a value to `Some(...)`"),
                );
                return hir_error(span);
            }
            raw
        };
        let inner_ty = val.ty.clone();
        HirExpr {
            kind: HirExprKind::OptionSome(Box::new(val)),
            ty: Type::Option(Box::new(inner_ty)),
            span,
        }
    }

    fn check_prelude_ok(
        &mut self,
        args: &[proto_syntax::ast::CallArg],
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let Some(Type::Result { ok, err }) = expected else {
            self.errors.push(
                SemaError::new("cannot tell the error type for `Ok` here", span).with_fix(
                    "use `Ok(...)` where a `Result[T, E]` is expected, such as a function returning `-> Result[T, E]`",
                ),
            );
            return hir_error(span);
        };

        if **ok == Type::Void {
            if !args.is_empty() {
                self.errors.push(
                    SemaError::new(
                        format!(
                            "`Ok()` takes no arguments for `Result[void, {}]`, but got {}",
                            self.type_name(err),
                            args.len()
                        ),
                        span,
                    )
                    .with_fix("write `Ok()`"),
                );
                return hir_error(span);
            }
            return HirExpr {
                kind: HirExprKind::ResultOk(None),
                ty: Type::Result {
                    ok: ok.clone(),
                    err: err.clone(),
                },
                span,
            };
        }

        if args.len() != 1 {
            self.errors.push(
                SemaError::new(
                    format!("`Ok` takes 1 argument, but got {}", args.len()),
                    span,
                )
                .with_fix(format!("write `Ok(<{}>)`", self.type_name(ok))),
            );
            return hir_error(span);
        }
        let arg = &args[0];
        if arg.mutable {
            self.errors.push(
                SemaError::new("`Ok` does not take a `mut` argument", arg.span)
                    .with_fix(format!("write `Ok({})`", self.slice(arg.value.span))),
            );
        }
        let raw = self.check_expr(&arg.value, Some(ok), ctx);
        let val = self.coerce_or_error(raw, ok);
        HirExpr {
            kind: HirExprKind::ResultOk(Some(Box::new(val))),
            ty: Type::Result {
                ok: ok.clone(),
                err: err.clone(),
            },
            span,
        }
    }

    fn check_prelude_err(
        &mut self,
        args: &[proto_syntax::ast::CallArg],
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let Some(Type::Result { ok, err }) = expected else {
            self.errors.push(
                SemaError::new("cannot tell the success type for `Err` here", span).with_fix(
                    "use `Err(...)` where a `Result[T, E]` is expected, such as a function returning `-> Result[T, E]`",
                ),
            );
            return hir_error(span);
        };

        if args.len() != 1 {
            self.errors.push(
                SemaError::new(
                    format!("`Err` takes 1 argument, but got {}", args.len()),
                    span,
                )
                .with_fix(format!("write `Err(<{}>)`", self.type_name(err))),
            );
            return hir_error(span);
        }
        let arg = &args[0];
        if arg.mutable {
            self.errors.push(
                SemaError::new("`Err` does not take a `mut` argument", arg.span)
                    .with_fix(format!("write `Err({})`", self.slice(arg.value.span))),
            );
        }
        let raw = self.check_expr(&arg.value, Some(err), ctx);
        let val = self.coerce_or_error(raw, err);
        HirExpr {
            kind: HirExprKind::ResultErr(Box::new(val)),
            ty: Type::Result {
                ok: ok.clone(),
                err: err.clone(),
            },
            span,
        }
    }

    fn check_panic_call(
        &mut self,
        args: &[proto_syntax::ast::CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if args.len() != 1 {
            self.errors.push(
                SemaError::new(
                    format!("`panic` takes 1 message string, but got {}", args.len()),
                    span,
                )
                .with_fix("write `panic(\"message\")`"),
            );
            return HirExpr {
                kind: HirExprKind::Panic { parts: Vec::new() },
                ty: Type::Never,
                span,
            };
        }
        let arg = &args[0];
        if arg.mutable {
            self.errors.push(
                SemaError::new("`panic` does not take a `mut` argument", arg.span)
                    .with_fix(format!("write `panic({})`", self.slice(arg.value.span))),
            );
        }
        self.allow_string_interp = true;
        let checked = self.check_expr(&arg.value, Some(&Type::String), ctx);
        self.allow_string_interp = false;
        let coerced = self.coerce_or_error(checked, &Type::String);
        let parts = match coerced.kind {
            HirExprKind::StringLit(s) => vec![HirStringPart::Literal(s)],
            HirExprKind::StringInterp(ps) => ps,
            HirExprKind::Error => Vec::new(),
            _ => vec![HirStringPart::Expr(coerced)],
        };
        HirExpr {
            kind: HirExprKind::Panic { parts },
            ty: Type::Never,
            span,
        }
    }

    fn check_try_expr(&mut self, inner: &Expr, span: Span, ctx: &mut FnContext) -> HirExpr {
        let hir_inner = self.check_expr(inner, None, ctx);
        if ctx.defer_depth > 0 {
            self.errors.push(
                SemaError::new("`?` is not allowed inside `defer`", span)
                    .with_fix("handle the error inside `defer` with `or` or `switch` instead of `?`"),
            );
            return hir_error(span);
        }
        if hir_inner.ty.is_error() {
            return hir_error(span);
        }

        let fn_ret = ctx.return_type.clone();
        let inner_text = self.slice(inner.span);
        match &hir_inner.ty {
            Type::Option(ok_ty) => {
                if !matches!(fn_ret, Type::Option(_) | Type::Error) {
                    let ret_name = self.type_name(&fn_ret);
                    self.errors.push(
                        SemaError::new(
                            format!(
                                "`?` on `Option` requires this function to return `Option[...]`, but it returns `{ret_name}`"
                            ),
                            span,
                        )
                        .with_fix(format!(
                            "handle `None` with `{inner_text} or {{ return ... }}` or change the return type to `Option[...]`"
                        )),
                    );
                    return hir_error(span);
                }
                let ty = (**ok_ty).clone();
                HirExpr {
                    kind: HirExprKind::Try {
                        expr: Box::new(hir_inner),
                        kind: HirTryKind::Option,
                    },
                    ty,
                    span,
                }
            }
            Type::Result { ok, err } => match &fn_ret {
                Type::Result { err: fn_err, .. } if fn_err == err => {
                    let ty = (**ok).clone();
                    let err_ty = (**err).clone();
                    HirExpr {
                        kind: HirExprKind::Try {
                            expr: Box::new(hir_inner),
                            kind: HirTryKind::Result { err_ty },
                        },
                        ty,
                        span,
                    }
                }
                Type::Result { err: fn_err, .. } => {
                    let from_name = self.type_name(err);
                    let to_name = self.type_name(fn_err);
                    self.errors.push(
                        SemaError::new(
                            format!(
                                "`?` cannot return error `{from_name}` from a function returning `{to_name}`"
                            ),
                            span,
                        )
                        .with_note("`?` passes errors up unchanged and does not convert them")
                        .with_fix(format!("write `{inner_text} or e {{ return Err(...) }}`")),
                    );
                    hir_error(span)
                }
                Type::Error => hir_error(span),
                _ => {
                    let err_name = self.type_name(err);
                    let ret_name = self.type_name(&fn_ret);
                    self.errors.push(
                        SemaError::new(
                            format!(
                                "`?` on `Result` requires this function to return `Result[..., {err_name}]`, but it returns `{ret_name}`"
                            ),
                            span,
                        )
                        .with_fix(format!(
                            "write `{inner_text} or e {{ return Err(...) }}` or change the return type"
                        )),
                    );
                    hir_error(span)
                }
            },
            other => {
                let found = self.type_name(other);
                self.errors.push(
                    SemaError::new(
                        format!("`?` only works on `Option` or `Result`, got `{found}`"),
                        span,
                    )
                    .with_fix("remove `?`"),
                );
                hir_error(span)
            }
        }
    }

    fn check_or_expr(
        &mut self,
        inner: &Expr,
        fallback: &OrFallback,
        span: Span,
        _expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let hir_inner = self.check_expr(inner, None, ctx);
        if hir_inner.ty.is_error() {
            return hir_error(span);
        }

        if hir_inner.ty == Type::Bool {
            let lhs_text = self.slice(inner.span);
            let fix = match fallback {
                OrFallback::Default(rhs) => format!("write `{lhs_text} || {}`", self.slice(rhs.span)),
                OrFallback::Block { .. } => "for booleans write `||` or `if`".to_string(),
            };
            self.errors.push(
                SemaError::new(
                    "`or` handles an `Option` or `Result`; for booleans write `||`",
                    span,
                )
                .with_fix(fix),
            );
            return hir_error(span);
        }

        let (ok_ty, opt_err_ty) = match &hir_inner.ty {
            Type::Option(t) => ((**t).clone(), None),
            Type::Result { ok, err } => ((**ok).clone(), Some((**err).clone())),
            other => {
                let found = self.type_name(other);
                self.errors.push(
                    SemaError::new(
                        format!("`or` only works on `Option` or `Result`, got `{found}`"),
                        inner.span,
                    )
                    .with_fix("use `or` only on an `Option` or `Result`"),
                );
                return hir_error(span);
            }
        };

        match fallback {
            OrFallback::Default(def_expr) => {
                if ok_ty == Type::Void {
                    self.errors.push(
                        SemaError::new(
                            "`Result[void, E]` has no success value for a default",
                            def_expr.span,
                        )
                        .with_fix("use `or { return ... }` or `or e { return ... }`"),
                    );
                    return hir_error(span);
                }
                let raw = self.check_expr(def_expr, Some(&ok_ty), ctx);
                let coerced = self.coerce_or_error(raw, &ok_ty);
                HirExpr {
                    kind: HirExprKind::Or {
                        expr: Box::new(hir_inner),
                        fallback: Box::new(HirOrFallback::Default(coerced)),
                    },
                    ty: ok_ty,
                    span,
                }
            }
            OrFallback::Block { binding, body } => {
                let mut err_local = None;
                ctx.push_scope();
                if let Some(bind_ident) = binding {
                    if let Some(err_ty) = opt_err_ty {
                        if bind_ident.name != "_" {
                            let lid = ctx.declare(
                                bind_ident.name.clone(),
                                false,
                                err_ty,
                                bind_ident.span,
                            );
                            err_local = Some(lid);
                        }
                    } else {
                        self.errors.push(
                            SemaError::new(
                                format!(
                                    "`Option` has no error value to bind to `{}`",
                                    bind_ident.name
                                ),
                                bind_ident.span,
                            )
                            .with_fix("write `or { ... }` without an error name"),
                        );
                        if bind_ident.name != "_" {
                            let lid = ctx.declare(
                                bind_ident.name.clone(),
                                false,
                                Type::Error,
                                bind_ident.span,
                            );
                            ctx.mark_used(lid);
                        }
                    }
                }
                let body_errs_before = self.errors.len();
                let hir_body = self.check_block(body, ctx, false);
                ctx.pop_scope();

                if self.errors.len() == body_errs_before && !block_always_leaves(&hir_body) {
                    self.errors.push(
                        SemaError::new(
                            "`or` block must leave with `return`, `break`, `continue`, or `panic`",
                            body.span,
                        )
                        .with_fix(
                            "end the block with `return`, `break`, `continue`, or `panic(...)`",
                        ),
                    );
                }

                HirExpr {
                    kind: HirExprKind::Or {
                        expr: Box::new(hir_inner),
                        fallback: Box::new(HirOrFallback::Block {
                            err_local,
                            body: hir_body,
                        }),
                    },
                    ty: ok_ty,
                    span,
                }
            }
        }
    }

    fn check_if_expr(
        &mut self,
        ie: &IfExpr,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let mut inferred_ty: Option<Type> = expected.cloned();
        let mut had_error = false;
        let mut hir_branches = Vec::with_capacity(ie.branches.len());

        for br in &ie.branches {
            let cond = self.check_bool_condition(&br.cond, "if", ctx);
            let raw_val = self.check_expr(&br.value, inferred_ty.as_ref(), ctx);
            let value = if raw_val.ty.is_error() {
                had_error = true;
                raw_val
            } else if raw_val.ty.is_never() {
                raw_val
            } else if let Some(target) = &inferred_ty {
                if target.is_error() {
                    raw_val
                } else {
                    self.coerce_or_error(raw_val, target)
                }
            } else {
                inferred_ty = Some(raw_val.ty.clone());
                raw_val
            };
            hir_branches.push(HirIfExprBranch {
                cond,
                value,
                span: br.span,
            });
        }

        let raw_else = self.check_expr(&ie.else_expr, inferred_ty.as_ref(), ctx);
        let else_expr = if raw_else.ty.is_error() {
            had_error = true;
            raw_else
        } else if raw_else.ty.is_never() {
            raw_else
        } else if let Some(target) = &inferred_ty {
            if target.is_error() {
                raw_else
            } else {
                self.coerce_or_error(raw_else, target)
            }
        } else {
            inferred_ty = Some(raw_else.ty.clone());
            raw_else
        };

        let result_ty = match inferred_ty {
            Some(t) => t,
            None if had_error => Type::Error,
            None => Type::Never,
        };

        HirExpr {
            kind: HirExprKind::If(Box::new(HirIfExpr {
                branches: hir_branches,
                else_expr,
            })),
            ty: result_ty,
            span: ie.span,
        }
    }

    fn check_switch(
        &mut self,
        sw: &SwitchExpr,
        expected: Option<&Type>,
        as_expr: bool,
        ctx: &mut FnContext,
    ) -> HirSwitch {
        let scrutinee = self.check_expr(&sw.scrutinee, None, ctx);
        let scrut_ty = scrutinee.ty.clone();
        let scrutinee_is_mut =
            !scrut_ty.is_error() && self.check_place_mutability(&scrutinee, ctx).is_ok();

        let switchable = matches!(
            scrut_ty,
            Type::Enum(_)
                | Type::Option(_)
                | Type::Result { .. }
                | Type::Bool
                | Type::Int(_)
                | Type::String
        );
        if !switchable && !scrut_ty.is_error() {
            let name = self.type_name(&scrut_ty);
            self.errors.push(
                SemaError::new(format!("cannot `switch` on `{name}`"), sw.scrutinee.span)
                    .with_fix(
                        "only enums, `Option`, `Result`, `bool`, integers, and `string` can be used in `switch`",
                    ),
            );
        }

        let mut inferred_res_ty: Option<Type> = if as_expr {
            expected.cloned()
        } else {
            Some(Type::Void)
        };
        let mut hir_cases = Vec::with_capacity(sw.cases.len());
        let mut matrix: Vec<Vec<CheckPat>> = Vec::new();
        let mut matrix_spans: Vec<Span> = Vec::new();
        let mut first_default_span: Option<Span> = None;
        let mut any_case_pat_error = false;

        for case in &sw.cases {
            ctx.push_scope();
            let hir_pats: Vec<HirPattern> = match &case.header {
                SwitchCaseHeader::Default(def_span) => {
                    if switchable {
                        let cpat = CheckPat::Wild;
                        if !self.pat_is_useful(
                            &matrix,
                            std::slice::from_ref(&cpat),
                            std::slice::from_ref(&scrut_ty),
                        ) {
                            if let Some(prev_span) = first_default_span {
                                self.errors.push(
                                    SemaError::new("unreachable switch case", *def_span)
                                        .with_secondary(
                                            prev_span,
                                            "`default:` here already covers all remaining cases",
                                        )
                                        .with_fix("remove this case"),
                                );
                            } else {
                                self.errors.push(
                                    SemaError::new("unreachable switch case", *def_span)
                                        .with_note("earlier cases already cover every case")
                                        .with_fix("remove this `default:`"),
                                );
                            }
                        }
                        if first_default_span.is_none() {
                            first_default_span = Some(*def_span);
                        }
                        matrix.push(vec![cpat]);
                        matrix_spans.push(*def_span);
                    }
                    vec![HirPattern::Wildcard]
                }
                SwitchCaseHeader::Patterns(pats) => {
                    let mut checked_pats = Vec::with_capacity(pats.len());
                    let mut first_bindings: Vec<(String, LocalId, Type)> = Vec::new();
                    for (pat_idx, pat) in pats.iter().enumerate() {
                        let err_before = self.errors.len();
                        let hir_pat = if switchable {
                            if pat_idx == 0 {
                                let locals_before = ctx.locals.len();
                                let hp = self.check_pattern(pat, &scrut_ty, false, ctx);
                                if scrutinee_is_mut {
                                    for lid in locals_before..ctx.locals.len() {
                                        ctx.locals[lid].mutable = true;
                                        ctx.locals[lid].mode = ParamMode::Mut;
                                        ctx.local_origins[lid] = LocalOrigin::ForMut;
                                    }
                                }
                                if pats.len() > 1 {
                                    for lid in locals_before..ctx.locals.len() {
                                        let loc = &ctx.locals[lid];
                                        first_bindings.push((
                                            loc.name.clone(),
                                            LocalId(lid),
                                            loc.ty.clone(),
                                        ));
                                    }
                                }
                                hp
                            } else {
                                ctx.push_scope();
                                let locals_before = ctx.locals.len();
                                let mut hp = self.check_pattern(pat, &scrut_ty, false, ctx);
                                let alt_bindings: Vec<(String, LocalId, Type, Span)> =
                                    (locals_before..ctx.locals.len())
                                        .map(|lid| {
                                            let entry = {
                                                let loc = &ctx.locals[lid];
                                                (
                                                    loc.name.clone(),
                                                    LocalId(lid),
                                                    loc.ty.clone(),
                                                    loc.span,
                                                )
                                            };
                                            ctx.mark_used(LocalId(lid));
                                            entry
                                        })
                                        .collect();
                                ctx.pop_scope();
                                if self.errors.len() == err_before {
                                    let mut remap: HashMap<LocalId, LocalId> = HashMap::new();
                                    let mut compatible = alt_bindings.len() == first_bindings.len();
                                    if compatible {
                                        for (aname, alid, aty, _) in &alt_bindings {
                                            if let Some((_, flid, fty)) = first_bindings
                                                .iter()
                                                .find(|(fname, _, _)| fname == aname)
                                                && fty == aty
                                            {
                                                remap.insert(*alid, *flid);
                                            } else {
                                                compatible = false;
                                                break;
                                            }
                                        }
                                    }
                                    if compatible {
                                        remap_pattern_bindings(&mut hp, &remap);
                                    } else {
                                        self.errors.push(
                                            SemaError::new(
                                                "every pattern in a `case` must bind the same variables with the same types",
                                                pat.span,
                                            )
                                            .with_fix("split into separate `case` clauses, or use `_`"),
                                        );
                                    }
                                }
                                hp
                            }
                        } else {
                            if pat_idx == 0 {
                                Self::bind_error_pattern_vars(pat, false, ctx);
                            }
                            HirPattern::Wildcard
                        };

                        let pat_had_error = self.errors.len() > err_before;
                        if pat_had_error {
                            any_case_pat_error = true;
                            if pat_idx == 0 {
                                Self::bind_error_pattern_vars(pat, false, ctx);
                            }
                        }

                        if switchable && !pat_had_error {
                            let cpat = hir_to_check_pat(&hir_pat);
                            if !self.pat_is_useful(
                                &matrix,
                                std::slice::from_ref(&cpat),
                                std::slice::from_ref(&scrut_ty),
                            ) {
                                if let Some(def_span) = first_default_span {
                                    self.errors.push(
                                        SemaError::new("unreachable switch case", pat.span)
                                            .with_secondary(
                                                def_span,
                                                "`default:` here already covers all remaining cases",
                                            )
                                            .with_fix("remove this case"),
                                    );
                                } else {
                                    let fix = if pats.len() > 1 {
                                        "remove this duplicate pattern"
                                    } else {
                                        "remove this case"
                                    };
                                    self.errors.push(
                                        SemaError::new("unreachable switch case", pat.span)
                                            .with_note("earlier cases already cover every case in this pattern")
                                            .with_fix(fix),
                                    );
                                }
                            } else if let Some(prev_idx) = matrix
                                .iter()
                                .position(|prev| row_has_literal_overlap(prev, std::slice::from_ref(&cpat)))
                            {
                                let prev_span = matrix_spans[prev_idx];
                                self.errors.push(
                                    SemaError::new("overlapping switch case", pat.span)
                                        .with_secondary(prev_span, "overlaps with this earlier case")
                                        .with_fix("adjust the range so cases do not overlap"),
                                );
                            }
                            matrix.push(vec![cpat]);
                            matrix_spans.push(pat.span);
                        }
                        checked_pats.push(hir_pat);
                    }
                    checked_pats
                }
            };

            let (hir_body, case_val) = match &case.body {
                SwitchCaseBody::Stmts(blk) => (self.check_block(blk, ctx, false), None),
                SwitchCaseBody::Expr(expr) => {
                    let checked = self.check_expr(expr, inferred_res_ty.as_ref(), ctx);
                    if checked.ty.is_never() {
                        (
                            HirBlock {
                                stmts: vec![HirStmt {
                                    kind: HirStmtKind::Expr(checked),
                                    span: expr.span,
                                }],
                                span: expr.span,
                            },
                            None,
                        )
                    } else {
                        let val = match &inferred_res_ty {
                            Some(target) if !target.is_error() => {
                                self.coerce_or_error(checked, target)
                            }
                            _ => {
                                if !checked.ty.is_error() {
                                    inferred_res_ty = Some(checked.ty.clone());
                                }
                                checked
                            }
                        };
                        (
                            HirBlock {
                                stmts: Vec::new(),
                                span: expr.span,
                            },
                            Some(val),
                        )
                    }
                }
            };
            ctx.pop_scope();

            hir_cases.push(HirSwitchCase {
                patterns: hir_pats,
                body: hir_body,
                value: case_val,
                span: case.span,
            });
        }

        // Exhaustiveness check using pattern-matrix missing witnesses.
        // Skip if any case pattern had an error so one mistake gives one error.
        if switchable && !any_case_pat_error && !ctx.reported_implicit_return {
            let missing_witnesses =
                self.find_missing_witnesses(&matrix, std::slice::from_ref(&scrut_ty), 8);
            if !missing_witnesses.is_empty() {
                if missing_witnesses.len() == 1
                    && missing_witnesses[0].len() == 1
                    && matches!(missing_witnesses[0][0], PatWitness::Wild)
                {
                    let ty_name = self.type_name(&scrut_ty);
                    self.errors.push(
                        SemaError::new(
                            format!("`switch` on `{ty_name}` does not cover all cases"),
                            sw.span,
                        )
                        .with_fix("add `default:`"),
                    );
                } else {
                    let missing: Vec<String> = missing_witnesses
                        .iter()
                        .filter_map(|row| row.first().map(|w| self.format_witness(w)))
                        .collect();
                    let list = missing
                        .iter()
                        .map(|c| format!("`{c}`"))
                        .collect::<Vec<_>>()
                        .join(", ");
                    let stubs = missing
                        .iter()
                        .map(|c| format!("`case {c}:`"))
                        .collect::<Vec<_>>()
                        .join(", ");
                    let msg = format!("`switch` does not cover all cases: missing {list}");
                    self.errors.push(
                        SemaError::new(msg, sw.span)
                            .with_fix(format!("add {stubs}, or `default:`")),
                    );
                }
            }
        }

        let result_ty = if !switchable || scrut_ty.is_error() {
            Type::Error
        } else if as_expr {
            inferred_res_ty.unwrap_or(Type::Never)
        } else {
            Type::Void
        };

        HirSwitch {
            scrutinee,
            scrutinee_is_mut,
            cases: hir_cases,
            result_ty,
            span: sw.span,
        }
    }

    fn declare_pattern_binding(
        &mut self,
        ident: &proto_syntax::ast::Ident,
        ty: Type,
        ctx: &mut FnContext,
    ) -> HirPattern {
        if ident.name == "_" {
            return HirPattern::Wildcard;
        }
        if let Some(prev_id) = ctx.lookup_current_scope(&ident.name) {
            let prev_span = ctx.locals[prev_id.0].span;
            self.errors.push(
                SemaError::new(
                    format!("`{}` is bound more than once in this pattern", ident.name),
                    ident.span,
                )
                .with_secondary(prev_span, "first bound here")
                .with_fix("choose a different name or use `_`"),
            );
            return HirPattern::Wildcard;
        }
        let lid = ctx.declare(ident.name.clone(), false, ty, ident.span);
        HirPattern::Binding(lid)
    }

    fn bind_error_pattern_vars(pat: &Pattern, nested: bool, ctx: &mut FnContext) {
        if let PatternKind::Variant {
            qualifier,
            name,
            args,
        } = &pat.kind
        {
            if let Some(sub_pats) = args {
                for sub_p in sub_pats {
                    Self::bind_error_pattern_vars(sub_p, true, ctx);
                }
            } else if nested
                && qualifier.is_none()
                && name.name != "None"
                && ctx.lookup_current_scope(&name.name).is_none()
            {
                let lid = ctx.declare(name.name.clone(), false, Type::Error, name.span);
                ctx.mark_used(lid);
            }
        }
    }

    fn check_pattern(
        &mut self,
        pat: &Pattern,
        ty: &Type,
        allow_bare_binding: bool,
        ctx: &mut FnContext,
    ) -> HirPattern {
        if ty.is_error() {
            return HirPattern::Wildcard;
        }
        match &pat.kind {
            PatternKind::Wildcard => HirPattern::Wildcard,
            PatternKind::BoolLit(b) => {
                if *ty == Type::Bool {
                    HirPattern::BoolLit(*b)
                } else {
                    self.errors.push(
                        SemaError::new(
                            format!(
                                "`{b}` is a boolean pattern and does not match `{}`",
                                self.type_name(ty)
                            ),
                            pat.span,
                        )
                        .with_fix(format!("use a pattern matching `{}` or `_`", self.type_name(ty))),
                    );
                    HirPattern::Wildcard
                }
            }
            PatternKind::IntLit { .. } | PatternKind::NegConst(_) => {
                if let Type::Int(k) = *ty {
                    if let Some(val) = self.resolve_pattern_int_const(pat, k) {
                        HirPattern::IntRange { lo: val, hi: val }
                    } else {
                        HirPattern::Wildcard
                    }
                } else {
                    let ty_name = self.type_name(ty);
                    self.errors.push(
                        SemaError::new(
                            format!("integer pattern does not match `{ty_name}`"),
                            pat.span,
                        )
                        .with_fix(format!("use a pattern matching `{ty_name}`")),
                    );
                    HirPattern::Wildcard
                }
            }
            PatternKind::StringLit(s) => {
                if *ty == Type::String {
                    HirPattern::StringLit(s.clone())
                } else {
                    let ty_name = self.type_name(ty);
                    self.errors.push(
                        SemaError::new(
                            format!("string pattern does not match `{ty_name}`"),
                            pat.span,
                        )
                        .with_fix(format!("use a pattern matching `{ty_name}`")),
                    );
                    HirPattern::Wildcard
                }
            }
            PatternKind::Range {
                start,
                end,
                inclusive,
            } => {
                if let Type::Int(k) = *ty {
                    let lo_opt = self.resolve_pattern_int_const(start, k);
                    let hi_opt = self.resolve_pattern_int_const(end, k);
                    let (Some(lo), Some(raw_hi)) = (lo_opt, hi_opt) else {
                        return HirPattern::Wildcard;
                    };
                    let hi = if *inclusive {
                        if raw_hi < lo {
                            self.errors.push(
                                SemaError::new(
                                    format!("range start `{lo}` is greater than end `{raw_hi}`"),
                                    pat.span,
                                )
                                .with_fix(format!("write `{raw_hi}..={lo}`")),
                            );
                            return HirPattern::Wildcard;
                        }
                        raw_hi
                    } else {
                        if raw_hi <= lo {
                            self.errors.push(
                                SemaError::new(
                                    format!("empty range pattern `{lo}..{raw_hi}`"),
                                    pat.span,
                                )
                                .with_fix(format!("write `{lo}..={raw_hi}` or make the end larger")),
                            );
                            return HirPattern::Wildcard;
                        }
                        raw_hi - 1
                    };
                    HirPattern::IntRange { lo, hi }
                } else {
                    let ty_name = self.type_name(ty);
                    self.errors.push(
                        SemaError::new(
                            format!("range pattern does not match `{ty_name}`"),
                            pat.span,
                        )
                        .with_fix("range patterns can only be used on integer types"),
                    );
                    HirPattern::Wildcard
                }
            }
            PatternKind::Variant {
                qualifier,
                name,
                args,
            } => {
                // Bare identifier in sub-pattern position (`Some(h)`, `Err(e)`, `Rect(w, h)`):
                // bind unless it names a unit variant of the matched type (`None`, `Ok`, `Empty`).
                if allow_bare_binding && qualifier.is_none() && args.is_none() {
                    match ty {
                        Type::Option(_) if name.name == "None" => return HirPattern::OptionNone,
                        Type::Result { ok, .. } if name.name == "Ok" && **ok == Type::Void => {
                            return HirPattern::ResultOk(None);
                        }
                        Type::Enum(eid) => {
                            if let Some(v_idx) = self.enum_defs[eid.0]
                                .variants
                                .iter()
                                .position(|v| v.name == name.name)
                            {
                                let fields = self.enum_defs[eid.0].variants[v_idx].fields.clone();
                                if fields.is_empty() {
                                    return HirPattern::EnumVariant {
                                        enum_id: *eid,
                                        variant_idx: v_idx,
                                        args: Vec::new(),
                                    };
                                }
                                let ename = self.enum_names[eid.0].clone();
                                let wilds = vec!["_"; fields.len()].join(", ");
                                self.errors.push(
                                    SemaError::new(
                                        format!(
                                            "`{ename}.{}` has {} field(s) and needs patterns inside `(...)`",
                                            name.name,
                                            fields.len()
                                        ),
                                        pat.span,
                                    )
                                    .with_fix(format!("write `{ename}.{}({wilds})`", name.name)),
                                );
                                return HirPattern::Wildcard;
                            }
                            return self.declare_pattern_binding(name, ty.clone(), ctx);
                        }
                        _ => return self.declare_pattern_binding(name, ty.clone(), ctx),
                    }
                }

                match ty {
                    Type::Option(inner) => {
                        if let Some(q) = qualifier
                            && q.name != "Option"
                        {
                            self.errors.push(
                                SemaError::new(
                                    format!("`{}` does not match `Option`", q.name),
                                    q.span,
                                )
                                .with_fix(format!("write `{}`", name.name)),
                            );
                        }
                        match name.name.as_str() {
                            "Some" => {
                                let sub = match args {
                                    Some(ps) if ps.len() == 1 => {
                                        self.check_pattern(&ps[0], inner, true, ctx)
                                    }
                                    Some(ps) => {
                                        self.errors.push(
                                            SemaError::new(
                                                format!(
                                                    "`Some` takes 1 pattern, but got {}",
                                                    ps.len()
                                                ),
                                                pat.span,
                                            )
                                            .with_fix("write `Some(x)` or `Some(_)`"),
                                        );
                                        HirPattern::Wildcard
                                    }
                                    None => {
                                        self.errors.push(
                                            SemaError::new(
                                                "`Some` needs a pattern inside `(...)`",
                                                pat.span,
                                            )
                                            .with_fix("write `Some(x)` or `Some(_)`"),
                                        );
                                        HirPattern::Wildcard
                                    }
                                };
                                HirPattern::OptionSome(Box::new(sub))
                            }
                            "None" => {
                                if let Some(ps) = args
                                    && !ps.is_empty()
                                {
                                    self.errors.push(
                                        SemaError::new("`None` takes no inner patterns", pat.span)
                                            .with_fix("write `None`"),
                                    );
                                }
                                HirPattern::OptionNone
                            }
                            other => {
                                self.errors.push(
                                    SemaError::new(
                                        format!("`{other}` is not a valid `Option` pattern"),
                                        name.span,
                                    )
                                    .with_fix("use `Some(x)`, `None`, or `_`"),
                                );
                                HirPattern::Wildcard
                            }
                        }
                    }
                    Type::Result { ok, err } => {
                        if let Some(q) = qualifier
                            && q.name != "Result"
                        {
                            self.errors.push(
                                SemaError::new(
                                    format!("`{}` does not match `Result`", q.name),
                                    q.span,
                                )
                                .with_fix(format!("write `{}`", name.name)),
                            );
                        }
                        match name.name.as_str() {
                            "Ok" => {
                                if **ok == Type::Void {
                                    if let Some(ps) = args
                                        && !ps.is_empty()
                                    {
                                        self.errors.push(
                                            SemaError::new(
                                                "`Ok` in `Result[void, E]` carries no value",
                                                pat.span,
                                            )
                                            .with_fix("write `Ok()` or `Ok`"),
                                        );
                                    }
                                    HirPattern::ResultOk(None)
                                } else {
                                    let sub = match args {
                                        Some(ps) if ps.len() == 1 => {
                                            self.check_pattern(&ps[0], ok, true, ctx)
                                        }
                                        Some(ps) => {
                                            self.errors.push(
                                                SemaError::new(
                                                    format!(
                                                        "`Ok` takes 1 pattern, but got {}",
                                                        ps.len()
                                                    ),
                                                    pat.span,
                                                )
                                                .with_fix("write `Ok(v)` or `Ok(_)`"),
                                            );
                                            HirPattern::Wildcard
                                        }
                                        None => {
                                            self.errors.push(
                                                SemaError::new(
                                                    "`Ok` needs a pattern inside `(...)`",
                                                    pat.span,
                                                )
                                                .with_fix("write `Ok(v)` or `Ok(_)`"),
                                            );
                                            HirPattern::Wildcard
                                        }
                                    };
                                    HirPattern::ResultOk(Some(Box::new(sub)))
                                }
                            }
                            "Err" => {
                                let sub = match args {
                                    Some(ps) if ps.len() == 1 => {
                                        self.check_pattern(&ps[0], err, true, ctx)
                                    }
                                    Some(ps) => {
                                        self.errors.push(
                                            SemaError::new(
                                                format!(
                                                    "`Err` takes 1 pattern, but got {}",
                                                    ps.len()
                                                ),
                                                pat.span,
                                            )
                                            .with_fix("write `Err(e)` or `Err(_)`"),
                                        );
                                        HirPattern::Wildcard
                                    }
                                    None => {
                                        self.errors.push(
                                            SemaError::new(
                                                "`Err` needs a pattern inside `(...)`",
                                                pat.span,
                                            )
                                            .with_fix("write `Err(e)` or `Err(_)`"),
                                        );
                                        HirPattern::Wildcard
                                    }
                                };
                                HirPattern::ResultErr(Box::new(sub))
                            }
                            other => {
                                self.errors.push(
                                    SemaError::new(
                                        format!("`{other}` is not a valid `Result` pattern"),
                                        name.span,
                                    )
                                    .with_fix("use `Ok(v)`, `Err(e)`, or `_`"),
                                );
                                HirPattern::Wildcard
                            }
                        }
                    }
                    Type::Enum(eid) => {
                        let eid = *eid;
                        let ename = self.enum_names[eid.0].clone();
                        if let Some(q) = qualifier
                            && q.name != ename
                        {
                            self.errors.push(
                                SemaError::new(
                                    format!("`{}` does not match enum `{ename}`", q.name),
                                    q.span,
                                )
                                .with_fix(format!("write `{ename}.{}`", name.name)),
                            );
                        }
                        if let Some(v_idx) = self.enum_defs[eid.0]
                            .variants
                            .iter()
                            .position(|v| v.name == name.name)
                        {
                            let fields = self.enum_defs[eid.0].variants[v_idx].fields.clone();
                            let mut sub_pats = Vec::with_capacity(fields.len());
                            if fields.is_empty() {
                                if let Some(ps) = args
                                    && !ps.is_empty()
                                {
                                    self.errors.push(
                                        SemaError::new(
                                            format!("`{ename}.{}` has no fields", name.name),
                                            pat.span,
                                        )
                                        .with_fix(format!("write `{ename}.{}`", name.name)),
                                    );
                                }
                            } else {
                                let ps = args.as_deref().unwrap_or(&[]);
                                if ps.len() != fields.len() {
                                    let wilds = vec!["_"; fields.len()].join(", ");
                                    self.errors.push(
                                        SemaError::new(
                                            format!(
                                                "`{ename}.{}` has {} field(s), but got {}",
                                                name.name,
                                                fields.len(),
                                                ps.len()
                                            ),
                                            pat.span,
                                        )
                                        .with_fix(format!("write `{ename}.{}({wilds})`", name.name)),
                                    );
                                    for _ in 0..fields.len() {
                                        sub_pats.push(HirPattern::Wildcard);
                                    }
                                } else {
                                    for (sub_p, fdef) in ps.iter().zip(fields.iter()) {
                                        sub_pats.push(self.check_pattern(sub_p, &fdef.ty, true, ctx));
                                    }
                                }
                            }
                            HirPattern::EnumVariant {
                                enum_id: eid,
                                variant_idx: v_idx,
                                args: sub_pats,
                            }
                        } else {
                            self.errors.push(
                                SemaError::new(
                                    format!("enum `{ename}` has no variant `{}`", name.name),
                                    name.span,
                                )
                                .with_fix(format!("use a variant of `{ename}` or `_`")),
                            );
                            HirPattern::Wildcard
                        }
                    }
                    Type::Int(k) => {
                        if qualifier.is_some() || args.is_some() {
                            let ty_name = k.name();
                            self.errors.push(
                                SemaError::new(
                                    format!("`{}` cannot match a value of type `{ty_name}`", name.name),
                                    pat.span,
                                )
                                .with_fix("use an integer literal, character literal, constant name, or range"),
                            );
                            return HirPattern::Wildcard;
                        }
                        if let Some(v) = self.resolve_pattern_int_const(pat, *k) {
                            HirPattern::IntRange { lo: v, hi: v }
                        } else {
                            HirPattern::Wildcard
                        }
                    }
                    Type::String => {
                        if qualifier.is_some() || args.is_some() {
                            self.errors.push(
                                SemaError::new(
                                    format!("`{}` cannot match a value of type `string`", name.name),
                                    pat.span,
                                )
                                .with_fix("use a string literal or a `string` constant name"),
                            );
                            return HirPattern::Wildcard;
                        }
                        if let Some(&cid) = self.const_map.get(&name.name) {
                            let cinfo = &self.const_infos[cid.0];
                            if let Some(ConstValue::String(s)) = &cinfo.const_val {
                                HirPattern::StringLit(s.clone())
                            } else {
                                let cty = self.type_name(&cinfo.ty);
                                self.errors.push(
                                    SemaError::new(
                                        format!("constant `{}` has type `{cty}`, expected `string`", name.name),
                                        pat.span,
                                    )
                                    .with_fix("use a `string` literal or `string` constant"),
                                );
                                HirPattern::Wildcard
                            }
                        } else {
                            self.errors.push(
                                SemaError::new(
                                    format!("unknown constant `{}` in `case`", name.name),
                                    pat.span,
                                )
                                .with_fix(format!(
                                    "use a string literal `\"{}\"` or define `const {} = \"...\"`",
                                    name.name, name.name
                                )),
                            );
                            HirPattern::Wildcard
                        }
                    }
                    other => {
                        let ty_name = self.type_name(other);
                        self.errors.push(
                            SemaError::new(
                                format!("`{}` cannot match a value of type `{ty_name}`", name.name),
                                pat.span,
                            )
                            .with_fix("use a variable name or `_`"),
                        );
                        HirPattern::Wildcard
                    }
                }
            }
        }
    }

    fn resolve_pattern_int_const(&mut self, pat: &Pattern, kind: IntKind) -> Option<i128> {
        let val = match &pat.kind {
            PatternKind::IntLit { negative, value } => {
                if *negative {
                    if !kind.is_signed() {
                        self.errors.push(
                            SemaError::new(
                                format!("negative value `-{value}` cannot match unsigned `{}`", kind.name()),
                                pat.span,
                            )
                            .with_fix(format!("use a non-negative `{}` value", kind.name())),
                        );
                        return None;
                    }
                    if *value == (i128::MAX as u128) + 1 {
                        i128::MIN
                    } else if let Ok(pos) = i128::try_from(*value) {
                        -pos
                    } else {
                        self.errors.push(
                            SemaError::new(
                                format!(
                                    "`-{value}` is out of range for `{}` ({})",
                                    kind.name(),
                                    kind.range_desc()
                                ),
                                pat.span,
                            )
                            .with_fix(format!("use a value in `{}`", kind.range_desc())),
                        );
                        return None;
                    }
                } else if let Ok(pos) = i128::try_from(*value) {
                    pos
                } else {
                    self.errors.push(
                        SemaError::new(
                            format!(
                                "`{value}` is out of range for `{}` ({})",
                                kind.name(),
                                kind.range_desc()
                            ),
                            pat.span,
                        )
                        .with_fix(format!("use a value in `{}`", kind.range_desc())),
                    );
                    return None;
                }
            }
            PatternKind::NegConst(ident) => {
                let Some(&cid) = self.const_map.get(&ident.name) else {
                    self.errors.push(
                        SemaError::new(
                            format!("unknown constant `{}` in `case`", ident.name),
                            ident.span,
                        )
                        .with_fix(format!("define `const {} = ...` or use a literal", ident.name)),
                    );
                    return None;
                };
                if !kind.is_signed() {
                    self.errors.push(
                        SemaError::new(
                            format!("cannot negate constant `{}` for unsigned `{}`", ident.name, kind.name()),
                            pat.span,
                        )
                        .with_fix(format!("use a non-negative `{}` value", kind.name())),
                    );
                    return None;
                }
                let cinfo = self.const_infos[cid.0].clone();
                let Some(ConstValue::Int(raw)) = cinfo.const_val else {
                    let cty = self.type_name(&cinfo.ty);
                    self.errors.push(
                        SemaError::new(
                            format!("constant `{}` has type `{cty}`, expected `{}`", ident.name, kind.name()),
                            pat.span,
                        )
                        .with_fix(format!("use an integer constant of type `{}`", kind.name())),
                    );
                    return None;
                };
                if let Type::Int(ck) = cinfo.ty
                    && ck != kind
                    && !ck.can_widen_to(kind)
                {
                    self.errors.push(
                        SemaError::new(
                            format!(
                                "constant `{}` has type `{}`, expected `{}`",
                                ident.name,
                                ck.name(),
                                kind.name()
                            ),
                            pat.span,
                        )
                        .with_fix(format!("give `{}` type `{}`", ident.name, kind.name())),
                    );
                    return None;
                }
                let Some(neg) = raw.checked_neg() else {
                    self.errors.push(
                        SemaError::new(
                            format!("negating `{}` overflows `{}`", ident.name, kind.name()),
                            pat.span,
                        )
                        .with_fix(format!("use a value in `{}`", kind.range_desc())),
                    );
                    return None;
                };
                neg
            }
            PatternKind::Variant {
                qualifier: None,
                name,
                args: None,
            } => {
                let Some(&cid) = self.const_map.get(&name.name) else {
                    self.errors.push(
                        SemaError::new(
                            format!("unknown constant `{}` in `case`", name.name),
                            name.span,
                        )
                        .with_fix(format!("define `const {} = ...` or use a literal", name.name)),
                    );
                    return None;
                };
                let cinfo = self.const_infos[cid.0].clone();
                let Some(ConstValue::Int(raw)) = cinfo.const_val else {
                    let cty = self.type_name(&cinfo.ty);
                    self.errors.push(
                        SemaError::new(
                            format!("constant `{}` has type `{cty}`, expected `{}`", name.name, kind.name()),
                            pat.span,
                        )
                        .with_fix(format!("use an integer constant of type `{}`", kind.name())),
                    );
                    return None;
                };
                if let Type::Int(ck) = cinfo.ty
                    && ck != kind
                    && !ck.can_widen_to(kind)
                {
                    self.errors.push(
                        SemaError::new(
                            format!(
                                "constant `{}` has type `{}`, expected `{}`",
                                name.name,
                                ck.name(),
                                kind.name()
                            ),
                            pat.span,
                        )
                        .with_fix(format!("give `{}` type `{}`", name.name, kind.name())),
                    );
                    return None;
                }
                raw
            }
            _ => {
                self.errors.push(
                    SemaError::new(
                        format!("expected a constant `{}` value in `case`", kind.name()),
                        pat.span,
                    )
                    .with_fix("use an integer literal, character literal, or constant name"),
                );
                return None;
            }
        };

        if !kind.fits_i128(val) {
            let mut err = SemaError::new(
                format!(
                    "`{val}` is out of range for `{}` ({})",
                    kind.name(),
                    kind.range_desc()
                ),
                pat.span,
            );
            if kind == IntKind::Int {
                err = err
                    .with_note("`int` is only guaranteed to be 32 bits")
                    .with_fix("use `i64` or a 32-bit value");
            } else {
                err = err.with_fix(format!("use a value in `{}`", kind.range_desc()));
            }
            self.errors.push(err);
            return None;
        }
        Some(val)
    }

    // ---- Pattern-matrix usefulness & exhaustiveness (Maranget) ------------

    fn all_ctors_for_type(&self, ty: &Type) -> Option<Vec<PatCtor>> {
        match ty {
            Type::Bool => Some(vec![PatCtor::Bool(true), PatCtor::Bool(false)]),
            Type::Option(_) => Some(vec![PatCtor::OptionSome, PatCtor::OptionNone]),
            Type::Result { .. } => Some(vec![PatCtor::ResultOk, PatCtor::ResultErr]),
            Type::Enum(eid) => Some(
                (0..self.enum_defs[eid.0].variants.len())
                    .map(|idx| PatCtor::EnumVariant(*eid, idx))
                    .collect(),
            ),
            _ => None,
        }
    }

    fn ctor_field_types(&self, ctor: PatCtor, ty: &Type) -> Vec<Type> {
        match (ctor, ty) {
            (PatCtor::Bool(_) | PatCtor::OptionNone, _) => Vec::new(),
            (PatCtor::OptionSome, Type::Option(inner)) => vec![(**inner).clone()],
            (PatCtor::ResultOk, Type::Result { ok, .. }) => {
                if **ok == Type::Void {
                    Vec::new()
                } else {
                    vec![(**ok).clone()]
                }
            }
            (PatCtor::ResultErr, Type::Result { err, .. }) => vec![(**err).clone()],
            (PatCtor::EnumVariant(eid, v_idx), _) => self.enum_defs[eid.0].variants[v_idx]
                .fields
                .iter()
                .map(|f| f.ty.clone())
                .collect(),
            _ => Vec::new(),
        }
    }

    fn pat_is_useful(&self, matrix: &[Vec<CheckPat>], row: &[CheckPat], tys: &[Type]) -> bool {
        if row.is_empty() {
            return matrix.is_empty();
        }
        match &row[0] {
            CheckPat::Ctor(ctor, sub) => {
                let field_tys = self.ctor_field_types(*ctor, &tys[0]);
                let arity = field_tys.len();
                let spec_matrix = specialize_matrix(matrix, *ctor, arity);
                let mut spec_row = sub.clone();
                spec_row.extend_from_slice(&row[1..]);
                let mut spec_tys = field_tys;
                spec_tys.extend_from_slice(&tys[1..]);
                self.pat_is_useful(&spec_matrix, &spec_row, &spec_tys)
            }
            CheckPat::IntRange(lo, hi) => {
                let segs = split_int_intervals(*lo, *hi, matrix);
                segs.into_iter().any(|(s, e)| {
                    let spec_matrix = specialize_matrix_int_range(matrix, s, e);
                    self.pat_is_useful(&spec_matrix, &row[1..], &tys[1..])
                })
            }
            CheckPat::StringLit(lit) => {
                let spec_matrix = specialize_matrix_string(matrix, lit);
                self.pat_is_useful(&spec_matrix, &row[1..], &tys[1..])
            }
            CheckPat::Wild => {
                if let Type::Int(k) = tys[0]
                    && k != IntKind::Int
                {
                    let segs = split_int_intervals(k.min_value(), k.max_value(), matrix);
                    return segs.into_iter().any(|(s, e)| {
                        let spec_matrix = specialize_matrix_int_range(matrix, s, e);
                        self.pat_is_useful(&spec_matrix, &row[1..], &tys[1..])
                    });
                }
                if let Some(all_ctors) = self.all_ctors_for_type(&tys[0]) {
                    let mentioned: HashSet<PatCtor> = matrix
                        .iter()
                        .filter_map(|r| match r.first() {
                            Some(CheckPat::Ctor(c, _)) => Some(*c),
                            _ => None,
                        })
                        .collect();
                    let is_complete = all_ctors.iter().all(|c| mentioned.contains(c));
                    if is_complete {
                        return all_ctors.iter().any(|&c| {
                            let field_tys = self.ctor_field_types(c, &tys[0]);
                            let arity = field_tys.len();
                            let spec_matrix = specialize_matrix(matrix, c, arity);
                            let mut spec_row = vec![CheckPat::Wild; arity];
                            spec_row.extend_from_slice(&row[1..]);
                            let mut spec_tys = field_tys;
                            spec_tys.extend_from_slice(&tys[1..]);
                            self.pat_is_useful(&spec_matrix, &spec_row, &spec_tys)
                        });
                    }
                }
                let def_matrix = default_matrix(matrix);
                self.pat_is_useful(&def_matrix, &row[1..], &tys[1..])
            }
        }
    }

    fn find_missing_witnesses(
        &self,
        matrix: &[Vec<CheckPat>],
        tys: &[Type],
        limit: usize,
    ) -> Vec<Vec<PatWitness>> {
        if tys.is_empty() {
            return if matrix.is_empty() {
                vec![Vec::new()]
            } else {
                Vec::new()
            };
        }
        if let Type::Int(k) = tys[0]
            && k != IntKind::Int
        {
            let segs = split_int_intervals(k.min_value(), k.max_value(), matrix);
            let mut out = Vec::new();
            for (s, e) in segs {
                if out.len() >= limit {
                    break;
                }
                let spec_matrix = specialize_matrix_int_range(matrix, s, e);
                let sub_missing =
                    self.find_missing_witnesses(&spec_matrix, &tys[1..], limit - out.len());
                for mut rest in sub_missing {
                    rest.insert(0, PatWitness::IntRange(s, e));
                    out.push(rest);
                }
            }
            return out;
        }
        let Some(all_ctors) = self.all_ctors_for_type(&tys[0]) else {
            let def_matrix = default_matrix(matrix);
            return self
                .find_missing_witnesses(&def_matrix, &tys[1..], limit)
                .into_iter()
                .map(|mut rest| {
                    rest.insert(0, PatWitness::Wild);
                    rest
                })
                .collect();
        };

        let mut out = Vec::new();
        for ctor in all_ctors {
            if out.len() >= limit {
                break;
            }
            let field_tys = self.ctor_field_types(ctor, &tys[0]);
            let arity = field_tys.len();
            let spec_matrix = specialize_matrix(matrix, ctor, arity);
            if spec_matrix.is_empty() {
                let mut row = vec![PatWitness::Ctor(ctor, vec![PatWitness::Wild; arity])];
                row.extend(std::iter::repeat_n(PatWitness::Wild, tys.len() - 1));
                out.push(row);
            } else {
                let mut spec_tys = field_tys;
                spec_tys.extend_from_slice(&tys[1..]);
                let sub_missing =
                    self.find_missing_witnesses(&spec_matrix, &spec_tys, limit - out.len());
                for mut sub_row in sub_missing {
                    let tail = sub_row.split_off(arity);
                    let mut full = vec![PatWitness::Ctor(ctor, sub_row)];
                    full.extend(tail);
                    out.push(full);
                }
            }
        }
        out
    }

    fn format_witness(&self, w: &PatWitness) -> String {
        match w {
            PatWitness::Wild => "_".to_string(),
            PatWitness::IntRange(lo, hi) => {
                if lo == hi {
                    lo.to_string()
                } else {
                    format!("{lo}..={hi}")
                }
            }
            PatWitness::Ctor(ctor, args) => {
                let head = match *ctor {
                    PatCtor::Bool(true) => "true".to_string(),
                    PatCtor::Bool(false) => "false".to_string(),
                    PatCtor::OptionSome => "Some".to_string(),
                    PatCtor::OptionNone => "None".to_string(),
                    PatCtor::ResultOk => "Ok".to_string(),
                    PatCtor::ResultErr => "Err".to_string(),
                    PatCtor::EnumVariant(eid, v_idx) => {
                        format!(
                            "{}.{}",
                            self.enum_names[eid.0], self.enum_defs[eid.0].variants[v_idx].name
                        )
                    }
                };
                if args.is_empty() {
                    if matches!(ctor, PatCtor::ResultOk) {
                        format!("{head}()")
                    } else {
                        head
                    }
                } else {
                    let inner = args
                        .iter()
                        .map(|a| self.format_witness(a))
                        .collect::<Vec<_>>()
                        .join(", ");
                    format!("{head}({inner})")
                }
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
                if k.is_wrapping() {
                    return eval_wrapping_binary_int(*op, k, a, b);
                }
                let raw = match op {
                    BinaryOp::Add => a.checked_add(b)?,
                    BinaryOp::Sub => a.checked_sub(b)?,
                    BinaryOp::Mul => a.checked_mul(b)?,
                    BinaryOp::Div => {
                        if b == 0 || (k.is_signed() && a == k.min_value() && b == -1) {
                            return None;
                        }
                        a.checked_div(b)?
                    }
                    BinaryOp::Rem => {
                        if b == 0 || (k.is_signed() && a == k.min_value() && b == -1) {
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
                Some(raw)
            }
            _ => None,
        }
    }

    fn report_const_overflow(&mut self, kind: IntKind, span: Span) {
        let mut err = SemaError::new(
            format!(
                "constant overflows `{}` ({})",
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
            err = err.with_fix("reduce the value or use `w64`");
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
                SemaError::new(format!("shift count `{shift}` cannot be negative"), rhs.span)
                    .with_fix(format!("use a shift count in `0..{width}`")),
            );
            return false;
        }
        if shift >= i128::from(width) {
            let fix = if lhs_kind == IntKind::Int {
                "use a shift count in `0..32`, or use `i64`".to_string()
            } else if width < 64 {
                format!("use a shift count in `0..{width}` or widen the left value")
            } else {
                "use a shift count in `0..64`".to_string()
            };
            let mut err = SemaError::new(
                format!(
                    "shift count `{shift}` is too large for `{}` ({width} bits)",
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
            let msg = if v < 0 {
                format!("slice start `{v}` cannot be negative")
            } else {
                format!("slice start `{v}` is past the end of this array (length {arr_len})")
            };
            self.errors.push(
                SemaError::new(msg, s_expr.span)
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
                let msg = if v < 0 {
                    format!("slice end `{v}` cannot be negative")
                } else {
                    format!("slice end `{v}` is past the end of this array (length {arr_len})")
                };
                let fix = if inclusive {
                    if arr_len == 0 {
                        "this array is empty and cannot be sliced with `..=`".to_string()
                    } else {
                        format!("use an end index in `0..{arr_len}`")
                    }
                } else {
                    format!("use an end index in `0..={arr_len}`")
                };
                self.errors.push(
                    SemaError::new(msg, e_expr.span).with_fix(fix),
                );
                return;
            }
        }

        if let (Some(l), Some(h)) = (lo, hi)
            && l > h
        {
            self.errors.push(
                SemaError::new(
                    format!("slice start `{l}` is after slice end `{h}`"),
                    range_span,
                )
                .with_fix("make sure the start index is less than or equal to the end index"),
            );
        }
    }

    // ---- Coercion & place mutability helpers ------------------------------

    fn coerce_or_error(&mut self, expr: HirExpr, expected: &Type) -> HirExpr {
        if expr.ty.is_error() || expected.is_error() || expr.ty.is_never() || expr.ty == *expected {
            return expr;
        }

        // Lossless automatic integer widening.
        if let (Some(from), Some(to)) = (expr.ty.as_int(), expected.as_int())
            && from.can_widen_to(to)
        {
            return wrap_widen(expr, from, to);
        }

        // Zero-copy fixed-array `[N]T` or list `[..]T` -> view `[]T` coercion.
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
        if let (Type::List(from_el), Type::View(to_el)) = (&expr.ty, expected)
            && from_el == to_el
        {
            let span = expr.span;
            return HirExpr {
                kind: HirExprKind::ListToView(Box::new(expr)),
                ty: expected.clone(),
                span,
            };
        }

        // Plain `fn(...)` widens safely to `mut fn(...)` (`EXP-14`).
        if let (
            Type::Fn {
                is_mut: false,
                params: from_p,
                ret: from_r,
            },
            Type::Fn {
                is_mut: true,
                params: to_p,
                ret: to_r,
            },
        ) = (&expr.ty, expected)
            && from_p == to_p
            && from_r == to_r
        {
            let mut widened = expr;
            widened.ty = expected.clone();
            return widened;
        }

        if let (
            Type::Fn {
                is_mut: true,
                params: from_p,
                ret: from_r,
            },
            Type::Fn {
                is_mut: false,
                params: to_p,
                ret: to_r,
            },
        ) = (&expr.ty, expected)
            && from_p == to_p
            && from_r == to_r
        {
            let exp_name = self.type_name(expected);
            self.errors.push(
                SemaError::new(
                    format!("cannot use a `mut fn` closure where plain `{exp_name}` is expected"),
                    expr.span,
                )
                .with_fix(format!("change the type to `mut {exp_name}`")),
            );
            return hir_error(expr.span);
        }

        let found_name = self.type_name(&expr.ty);
        let exp_name = self.type_name(expected);
        let expr_text = self.slice(expr.span).to_string();
        let fix = if let (Type::Int(_), Type::Int(to)) = (&expr.ty, expected) {
            if to.is_wrapping() {
                format!("write `{}({expr_text})` for a wrapping conversion", to.name())
            } else {
                format!("write `{}({expr_text})` for a checked conversion", to.name())
            }
        } else {
            format!("provide a `{exp_name}` value")
        };

        self.errors.push(
            SemaError::new(
                format!("expected `{exp_name}`, got `{found_name}`"),
                expr.span,
            )
            .with_label(format!("expected `{exp_name}` here"))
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
        if let (Type::List(from_el), Type::View(to_el)) = (&expr.ty, expected)
            && from_el == to_el
        {
            let span = expr.span;
            return HirExpr {
                kind: HirExprKind::ListToView(Box::new(expr)),
                ty: expected.clone(),
                span,
            };
        }

        // Plain `fn(...)` widens safely to `mut fn(...)` (`EXP-14`).
        if let (
            Type::Fn {
                is_mut: false,
                params: from_p,
                ret: from_r,
            },
            Type::Fn {
                is_mut: true,
                params: to_p,
                ret: to_r,
            },
        ) = (&expr.ty, expected)
            && from_p == to_p
            && from_r == to_r
        {
            let mut widened = expr;
            widened.ty = expected.clone();
            return widened;
        }

        if let (
            Type::Fn {
                is_mut: true,
                params: from_p,
                ret: from_r,
            },
            Type::Fn {
                is_mut: false,
                params: to_p,
                ret: to_r,
            },
        ) = (&expr.ty, expected)
            && from_p == to_p
            && from_r == to_r
        {
            let exp_name = self.type_name(expected);
            self.errors.push(
                SemaError::new(
                    format!("cannot use a `mut fn` closure where plain `{exp_name}` is expected"),
                    expr.span,
                )
                .with_fix(format!("change the type to `mut {exp_name}`")),
            );
            return hir_error(expr.span);
        }

        let found_name = self.type_name(&expr.ty);
        let exp_name = self.type_name(expected);
        self.errors.push(
            SemaError::new(
                format!("`mut` argument expects exact type `{exp_name}`, got `{found_name}`"),
                expr.span,
            )
            .with_note("a `mut` argument is changed in place, so its type must match exactly")
            .with_fix(format!("pass a `mut` variable of type `{exp_name}`")),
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
                    let fix = match ctx.local_origins[lid.0] {
                        LocalOrigin::Param => format!(
                            "mark the parameter `mut {}: {}`",
                            local.name,
                            self.type_name(&local.ty)
                        ),
                        LocalOrigin::ForMut | LocalOrigin::Other => {
                            format!("declare it with `mut {} := ...`", local.name)
                        }
                    };
                    Err(Box::new(
                        SemaError::new(
                            format!("`{}` is fixed and cannot be changed", local.name),
                            expr.span,
                        )
                        .with_secondary(local.span, "declared without `mut` here")
                        .with_fix(fix),
                    ))
                }
            }
            HirExprKind::SelfRef => {
                if ctx.receiver.is_some_and(|r| r.mutable) {
                    Ok(())
                } else {
                    let recv_span = ctx.receiver.map_or(expr.span, |r| r.span);
                    Err(Box::new(
                        SemaError::new("`self` is fixed and cannot be changed", expr.span)
                            .with_secondary(recv_span, "declared as `self` without `mut` here")
                            .with_fix("change the parameter to `mut self`"),
                    ))
                }
            }
            HirExprKind::Const(cid) => {
                let info = &self.const_infos[cid.0];
                Err(Box::new(
                    SemaError::new(
                        format!("constant `{}` cannot be changed", info.name),
                        expr.span,
                    )
                    .with_secondary(info.span, "defined as `const` here")
                    .with_fix(format!("copy it into a `mut` variable first: `mut x := {}`", info.name)),
                ))
            }
            HirExprKind::Field { object, field } => match field {
                HirField::Len => Err(Box::new(
                    SemaError::new("`.len` is read-only and cannot be changed", expr.span),
                )),
                HirField::EnvOut => Err(Box::new(SemaError::new(
                    "`env.out` cannot be reassigned",
                    expr.span,
                ))),
                HirField::StructField(_) => self.check_place_mutability(object, ctx),
            },
            HirExprKind::Index { object, .. } => self.check_place_mutability(object, ctx),
            HirExprKind::RefDeref(object) => {
                if self.type_contains_unboxed_fn(&expr.ty) {
                    return Err(Box::new(
                        SemaError::new(
                            format!(
                                "cannot mutate through `ref {}` because it contains a `fn(...)` value that cannot be cloned for copy-on-write",
                                self.type_name(&expr.ty)
                            ),
                            expr.span,
                        )
                        .with_note("an `own` closure uniquely owns its captured environment")
                        .with_fix("avoid mutating a `ref` containing a closure, or wrap the closure in its own `ref`"),
                    ));
                }
                self.check_place_mutability(object, ctx)
            }
            HirExprKind::Global(gid) => {
                let info = &self.global_infos[gid.0];
                Err(Box::new(
                    SemaError::new(
                        format!("global `{}` cannot be reassigned directly", info.name),
                        expr.span,
                    )
                    .with_fix(format!(
                        "use `{}.store(...)`, `{}.add(...)`, or `{}.set(...)` to update it safely",
                        info.name, info.name, info.name
                    )),
                ))
            }
            _ => Err(Box::new(
                SemaError::new(
                    "cannot assign to this expression; only a `mut` variable, field, or array element can be changed",
                    expr.span,
                )
                .with_fix("assign to a `mut` variable, struct field, or array element"),
            )),
        }
    }

    /// Checks whether `ty` lacks an empty/zero value (enum, `Option`, `Result`, or a
    /// struct/array containing one). Returns the offending leaf type and field path.
    fn find_no_zero_value(&self, ty: &Type) -> Option<NoZeroReason> {
        let mut visited = HashSet::new();
        self.find_no_zero_value_inner(ty, &mut visited)
    }

    fn find_no_zero_value_inner(
        &self,
        ty: &Type,
        visited: &mut HashSet<StructId>,
    ) -> Option<NoZeroReason> {
        match ty {
            Type::Enum(eid) => Some(NoZeroReason {
                leaf: NoZeroLeaf::Enum(*eid),
                steps: Vec::new(),
            }),
            // TYP-20: `Option[T]` has empty value `None` (even when `T` is an enum or `Result`).
            Type::Option(_) => None,
            Type::Result { ok, err } => {
                let mut ok_visited = visited.clone();
                let ok_reason = self
                    .find_no_zero_value_inner(ok, &mut ok_visited)
                    .map(Box::new);
                let mut err_visited = visited.clone();
                let err_reason = self
                    .find_no_zero_value_inner(err, &mut err_visited)
                    .map(Box::new);
                Some(NoZeroReason {
                    leaf: NoZeroLeaf::Result {
                        ok: (**ok).clone(),
                        ok_reason,
                        err: (**err).clone(),
                        err_reason,
                    },
                    steps: Vec::new(),
                })
            }
            Type::Array { len, elem } => {
                let mut sub = self.find_no_zero_value_inner(elem, visited)?;
                sub.steps.insert(0, NoZeroStep::Array(*len));
                Some(sub)
            }
            Type::Struct(sid) => {
                if !visited.insert(*sid) {
                    return None;
                }
                let sdef = self.struct_defs.get(sid.0)?;
                for f in &sdef.fields {
                    if let Some(mut sub) = self.find_no_zero_value_inner(&f.ty, visited) {
                        sub.steps
                            .insert(0, NoZeroStep::Field(sdef.name.clone(), f.name.clone()));
                        return Some(sub);
                    }
                }
                None
            }
            Type::Int(_)
            | Type::Bool
            | Type::String
            | Type::View(_)
            | Type::List(_)
            | Type::Void
            | Type::Never
            | Type::Error
            | Type::Env
            | Type::Out => None,
            Type::Ref(_) | Type::Weak(_) | Type::Fn { .. } => {
                Some(NoZeroReason {
                    leaf: NoZeroLeaf::NonZeroable(self.type_name(ty)),
                    steps: Vec::new(),
                })
            }
            Type::Atomic(inner) | Type::Lock(inner) => self.find_no_zero_value_inner(inner, visited),
        }
    }

    fn format_enum_cases(&self, eid: EnumId) -> Vec<String> {
        let Some(edef) = self.enum_defs.get(eid.0) else {
            return Vec::new();
        };
        edef.variants
            .iter()
            .map(|v| {
                if v.fields.is_empty() {
                    format!("{}.{}", edef.name, v.name)
                } else {
                    let placeholders = vec!["_"; v.fields.len()].join(", ");
                    format!("{}.{}({placeholders})", edef.name, v.name)
                }
            })
            .collect()
    }

    fn format_no_zero_cases(&self, reason: &NoZeroReason) -> Vec<String> {
        let leaf_cases: Vec<String> = match &reason.leaf {
            NoZeroLeaf::Enum(eid) => self.format_enum_cases(*eid),
            NoZeroLeaf::Result {
                ok,
                ok_reason,
                err_reason,
                ..
            } => {
                let mut cases = Vec::new();
                if *ok == Type::Void {
                    cases.push("Ok()".to_string());
                } else if let Some(sub) = ok_reason {
                    for c in self.format_no_zero_cases(sub) {
                        cases.push(format!("Ok({c})"));
                    }
                } else {
                    cases.push("Ok(_)".to_string());
                }
                if let Some(sub) = err_reason {
                    for c in self.format_no_zero_cases(sub) {
                        cases.push(format!("Err({c})"));
                    }
                } else {
                    cases.push("Err(_)".to_string());
                }
                cases
            }
            NoZeroLeaf::NonZeroable(_) => Vec::new(),
        };

        // Wrap nested struct literals and arrays from innermost to outermost.
        let mut wrapped = leaf_cases;
        for step in reason.steps.iter().rev() {
            wrapped = match step {
                NoZeroStep::Field(sname, fname) => wrapped
                    .into_iter()
                    .map(|v| format!("{sname}{{ {fname}: {v} }}"))
                    .collect(),
                NoZeroStep::Array(len) => wrapped
                    .into_iter()
                    .map(|v| {
                        if *len == 0 {
                            "[]".to_string()
                        } else if *len <= 3 {
                            format!("[{}]", vec![v; *len].join(", "))
                        } else {
                            format!("[{v}, ...]")
                        }
                    })
                    .collect(),
            };
        }
        wrapped
    }

    fn no_zero_leaf_name(&self, leaf: &NoZeroLeaf) -> String {
        match leaf {
            NoZeroLeaf::Enum(eid) => self.enum_names[eid.0].clone(),
            NoZeroLeaf::Result { ok, err, .. } => {
                format!("Result[{}, {}]", self.type_name(ok), self.type_name(err))
            }
            NoZeroLeaf::NonZeroable(name) => name.clone(),
        }
    }

    fn describe_no_zero_field(
        &self,
        field_name: &str,
        _field_ty: &Type,
        reason: &NoZeroReason,
    ) -> (String, Vec<String>) {
        let leaf_name = self.no_zero_leaf_name(&reason.leaf);
        let art = article_for(&leaf_name);
        let field_chain: Vec<&str> = reason
            .steps
            .iter()
            .filter_map(|s| match s {
                NoZeroStep::Field(_, f) => Some(f.as_str()),
                NoZeroStep::Array(_) => None,
            })
            .collect();
        let label = if reason.steps.is_empty() {
            format!(
                "`{field_name}` is {art} `{leaf_name}`, and {art} `{leaf_name}` has no empty value"
            )
        } else if !field_chain.is_empty() {
            let chain: Vec<&str> = std::iter::once(field_name)
                .chain(field_chain)
                .collect();
            format!(
                "`{field_name}` contains `{leaf_name}` (at `{}`), and {art} `{leaf_name}` has no empty value",
                chain.join(".")
            )
        } else {
            format!(
                "`{field_name}` contains `{leaf_name}`, and {art} `{leaf_name}` has no empty value"
            )
        };
        let cases = self.format_no_zero_cases(reason);
        (label, cases)
    }

    fn describe_no_zero_type(&self, elem_ty: &Type, reason: &NoZeroReason) -> (String, Vec<String>) {
        let elem_name = self.type_name(elem_ty);
        let leaf_name = self.no_zero_leaf_name(&reason.leaf);
        let art = article_for(&leaf_name);
        let field_chain: Vec<&str> = reason
            .steps
            .iter()
            .filter_map(|s| match s {
                NoZeroStep::Field(_, f) => Some(f.as_str()),
                NoZeroStep::Array(_) => None,
            })
            .collect();
        let label = if reason.steps.is_empty() {
            format!("`{leaf_name}` has no empty value")
        } else if !field_chain.is_empty() {
            format!(
                "`{elem_name}` contains `{leaf_name}` (at `{}`), and {art} `{leaf_name}` has no empty value",
                field_chain.join(".")
            )
        } else {
            format!(
                "`{elem_name}` contains `{leaf_name}`, and {art} `{leaf_name}` has no empty value"
            )
        };
        let cases = self.format_no_zero_cases(reason);
        (label, cases)
    }
}

fn article_for(word: &str) -> &'static str {
    match word.bytes().next() {
        Some(b'A' | b'E' | b'I' | b'O' | b'U' | b'a' | b'e' | b'i' | b'o' | b'u') => "an",
        _ => "a",
    }
}

enum NoZeroStep {
    Field(String, String),
    Array(usize),
}

struct NoZeroReason {
    leaf: NoZeroLeaf,
    /// Wrapping steps from outer type down to the leaf type.
    steps: Vec<NoZeroStep>,
}

enum NoZeroLeaf {
    Enum(EnumId),
    Result {
        ok: Type,
        ok_reason: Option<Box<NoZeroReason>>,
        err: Type,
        err_reason: Option<Box<NoZeroReason>>,
    },
    NonZeroable(String),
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
            | "void"
            | "Option"
            | "Result"
            | "Atomic"
            | "Lock"
            | "AllocError"
            | "Env"
            | "Out"
    )
}

fn needs_expected_type_hint(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Ident(id) => id.name == "None",
        ExprKind::Call { callee, .. } => matches!(
            &callee.kind,
            ExprKind::Ident(id) if matches!(id.name.as_str(), "Some" | "Ok" | "Err")
        ),
        ExprKind::Group(inner) => needs_expected_type_hint(inner),
        _ => false,
    }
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

fn eval_wrapping_binary_int(op: BinaryOp, k: IntKind, a: i128, b: i128) -> Option<i128> {
    let ua = u64::try_from(k.wrap_value(a)).ok()?;
    let ub = u64::try_from(k.wrap_value(b)).ok()?;
    let raw: u64 = match op {
        BinaryOp::Add => ua.wrapping_add(ub),
        BinaryOp::Sub => ua.wrapping_sub(ub),
        BinaryOp::Mul => ua.wrapping_mul(ub),
        BinaryOp::Div => {
            if ub == 0 {
                return None;
            }
            ua / ub
        }
        BinaryOp::Rem => {
            if ub == 0 {
                return None;
            }
            ua % ub
        }
        BinaryOp::BitAnd => ua & ub,
        BinaryOp::BitOr => ua | ub,
        BinaryOp::BitXor => ua ^ ub,
        BinaryOp::Shl => {
            let sh = u32::try_from(b).ok()?;
            if sh >= k.bit_width() {
                return None;
            }
            ua.wrapping_shl(sh)
        }
        BinaryOp::Shr => {
            let sh = u32::try_from(b).ok()?;
            if sh >= k.bit_width() {
                return None;
            }
            ua >> sh
        }
        _ => return None,
    };
    Some(k.wrap_value(i128::from(raw)))
}

fn contains_capability(ty: &Type, structs: &[HirStruct], enums: &[HirEnum]) -> bool {
    let mut visited_structs = HashSet::new();
    let mut visited_enums = HashSet::new();
    contains_capability_inner(ty, structs, enums, &mut visited_structs, &mut visited_enums)
}

fn contains_capability_inner(
    ty: &Type,
    structs: &[HirStruct],
    enums: &[HirEnum],
    visited_structs: &mut HashSet<StructId>,
    visited_enums: &mut HashSet<EnumId>,
) -> bool {
    match ty {
        Type::Env | Type::Out => true,
        Type::Array { elem, .. }
        | Type::View(elem)
        | Type::List(elem)
        | Type::Ref(elem)
        | Type::Weak(elem)
        | Type::Lock(elem)
        | Type::Atomic(elem)
        | Type::Option(elem) => {
            contains_capability_inner(elem, structs, enums, visited_structs, visited_enums)
        }
        Type::Result { ok, err } => {
            contains_capability_inner(ok, structs, enums, visited_structs, visited_enums)
                || contains_capability_inner(err, structs, enums, visited_structs, visited_enums)
        }
        Type::Struct(sid) => {
            if !visited_structs.insert(*sid) {
                return false;
            }
            structs.get(sid.0).is_some_and(|s| {
                s.fields.iter().any(|f| {
                    contains_capability_inner(
                        &f.ty,
                        structs,
                        enums,
                        visited_structs,
                        visited_enums,
                    )
                })
            })
        }
        Type::Enum(eid) => {
            if !visited_enums.insert(*eid) {
                return false;
            }
            enums.get(eid.0).is_some_and(|e| {
                e.variants.iter().any(|v| {
                    v.fields.iter().any(|f| {
                        contains_capability_inner(
                            &f.ty,
                            structs,
                            enums,
                            visited_structs,
                            visited_enums,
                        )
                    })
                })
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
        HirStmtKind::Expr(e) => e.ty.is_never(),
        HirStmtKind::If {
            branches,
            else_block: Some(eb),
        } => {
            branches.iter().all(|b| block_always_returns(&b.body)) && block_always_returns(eb)
        }
        HirStmtKind::Switch(sw) => {
            !sw.cases.is_empty()
                && sw.cases
                    .iter()
                    .all(|c| block_always_returns(&c.body) || c.value.as_ref().is_some_and(|v| v.ty.is_never()))
        }
        HirStmtKind::For {
            kind: HirForKind::Infinite,
            body,
        } => !block_has_break(body),
        HirStmtKind::With { body, .. } => block_always_returns(body),
        _ => false,
    }
}

fn block_always_leaves(block: &HirBlock) -> bool {
    for stmt in &block.stmts {
        if stmt_always_leaves(stmt) {
            return true;
        }
    }
    false
}

fn stmt_always_leaves(stmt: &HirStmt) -> bool {
    match &stmt.kind {
        HirStmtKind::Return(_) | HirStmtKind::Break | HirStmtKind::Continue => true,
        HirStmtKind::Expr(e) => e.ty.is_never(),
        HirStmtKind::If {
            branches,
            else_block: Some(eb),
        } => {
            branches.iter().all(|b| block_always_leaves(&b.body)) && block_always_leaves(eb)
        }
        HirStmtKind::Switch(sw) => {
            !sw.cases.is_empty()
                && sw.cases
                    .iter()
                    .all(|c| block_always_leaves(&c.body) || c.value.as_ref().is_some_and(|v| v.ty.is_never()))
        }
        HirStmtKind::For {
            kind: HirForKind::Infinite,
            body,
        } => !block_has_break(body),
        HirStmtKind::With { body, .. } => block_always_leaves(body),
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
            HirStmtKind::Switch(sw) if sw.cases.iter().any(|c| block_has_break(&c.body)) => {
                return true;
            }
            HirStmtKind::With { body, .. } if block_has_break(body) => {
                return true;
            }
            HirStmtKind::LocalDecl { value, .. } | HirStmtKind::Assign { value, .. } => {
                if expr_has_break(value) {
                    return true;
                }
            }
            HirStmtKind::Expr(e) if expr_has_break(e) => return true,
            // Do not descend into nested loops; their `break` targets the inner loop.
            _ => {}
        }
    }
    false
}

fn expr_has_break(expr: &HirExpr) -> bool {
    match &expr.kind {
        HirExprKind::Or { expr: inner, fallback } => {
            expr_has_break(inner)
                || match fallback.as_ref() {
                    HirOrFallback::Default(d) => expr_has_break(d),
                    HirOrFallback::Block { body, .. } => block_has_break(body),
                }
        }
        HirExprKind::If(ie) => {
            ie.branches
                .iter()
                .any(|b| expr_has_break(&b.cond) || expr_has_break(&b.value))
                || expr_has_break(&ie.else_expr)
        }
        HirExprKind::Switch(sw) => {
            expr_has_break(&sw.scrutinee)
                || sw.cases.iter().any(|c| {
                    block_has_break(&c.body) || c.value.as_ref().is_some_and(expr_has_break)
                })
        }
        _ => false,
    }
}

fn remap_pattern_bindings(pat: &mut HirPattern, remap: &HashMap<LocalId, LocalId>) {
    match pat {
        HirPattern::Wildcard
        | HirPattern::BoolLit(_)
        | HirPattern::IntRange { .. }
        | HirPattern::StringLit(_)
        | HirPattern::OptionNone => {}
        HirPattern::Binding(lid) => {
            if let Some(&target) = remap.get(lid) {
                *lid = target;
            }
        }
        HirPattern::OptionSome(sub) | HirPattern::ResultErr(sub) => {
            remap_pattern_bindings(sub, remap);
        }
        HirPattern::ResultOk(Some(sub)) => {
            remap_pattern_bindings(sub, remap);
        }
        HirPattern::ResultOk(None) => {}
        HirPattern::EnumVariant { args, .. } => {
            for a in args {
                remap_pattern_bindings(a, remap);
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum PatCtor {
    Bool(bool),
    OptionSome,
    OptionNone,
    ResultOk,
    ResultErr,
    EnumVariant(EnumId, usize),
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum CheckPat {
    Wild,
    IntRange(i128, i128),
    StringLit(String),
    Ctor(PatCtor, Vec<CheckPat>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum PatWitness {
    Wild,
    IntRange(i128, i128),
    Ctor(PatCtor, Vec<PatWitness>),
}

fn hir_to_check_pat(pat: &HirPattern) -> CheckPat {
    match pat {
        HirPattern::Wildcard | HirPattern::Binding(_) => CheckPat::Wild,
        HirPattern::BoolLit(b) => CheckPat::Ctor(PatCtor::Bool(*b), Vec::new()),
        HirPattern::IntRange { lo, hi } => CheckPat::IntRange(*lo, *hi),
        HirPattern::StringLit(s) => CheckPat::StringLit(s.clone()),
        HirPattern::OptionNone => CheckPat::Ctor(PatCtor::OptionNone, Vec::new()),
        HirPattern::OptionSome(inner) => {
            CheckPat::Ctor(PatCtor::OptionSome, vec![hir_to_check_pat(inner)])
        }
        HirPattern::ResultOk(opt) => CheckPat::Ctor(
            PatCtor::ResultOk,
            opt.as_deref().map(hir_to_check_pat).into_iter().collect(),
        ),
        HirPattern::ResultErr(inner) => {
            CheckPat::Ctor(PatCtor::ResultErr, vec![hir_to_check_pat(inner)])
        }
        HirPattern::EnumVariant {
            enum_id,
            variant_idx,
            args,
        } => CheckPat::Ctor(
            PatCtor::EnumVariant(*enum_id, *variant_idx),
            args.iter().map(hir_to_check_pat).collect(),
        ),
    }
}

/// Returns `true` if two pattern rows intersect on at least one overlapping integer range
/// or duplicate string literal (excluding pure wildcard catch-alls).
fn row_has_literal_overlap(a: &[CheckPat], b: &[CheckPat]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut saw_lit_collision = false;
    for (pa, pb) in a.iter().zip(b.iter()) {
        match pat_overlap_kind(pa, pb) {
            OverlapKind::Disjoint => return false,
            OverlapKind::WildOnly => {}
            OverlapKind::LiteralCollision => saw_lit_collision = true,
        }
    }
    saw_lit_collision
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum OverlapKind {
    Disjoint,
    WildOnly,
    LiteralCollision,
}

fn pat_overlap_kind(a: &CheckPat, b: &CheckPat) -> OverlapKind {
    match (a, b) {
        (CheckPat::Wild, _) | (_, CheckPat::Wild) => OverlapKind::WildOnly,
        (CheckPat::IntRange(a1, b1), CheckPat::IntRange(a2, b2)) => {
            if a1 <= b2 && a2 <= b1 {
                OverlapKind::LiteralCollision
            } else {
                OverlapKind::Disjoint
            }
        }
        (CheckPat::StringLit(s1), CheckPat::StringLit(s2)) => {
            if s1 == s2 {
                OverlapKind::LiteralCollision
            } else {
                OverlapKind::Disjoint
            }
        }
        (CheckPat::Ctor(c1, sub1), CheckPat::Ctor(c2, sub2)) if c1 == c2 && sub1.len() == sub2.len() => {
            let mut saw_lit = false;
            for (x, y) in sub1.iter().zip(sub2.iter()) {
                match pat_overlap_kind(x, y) {
                    OverlapKind::Disjoint => return OverlapKind::Disjoint,
                    OverlapKind::WildOnly => {}
                    OverlapKind::LiteralCollision => saw_lit = true,
                }
            }
            if saw_lit {
                OverlapKind::LiteralCollision
            } else {
                OverlapKind::WildOnly
            }
        }
        _ => OverlapKind::Disjoint,
    }
}

fn split_int_intervals(lo: i128, hi: i128, matrix: &[Vec<CheckPat>]) -> Vec<(i128, i128)> {
    let mut cuts = vec![lo];
    for row in matrix {
        if let Some(CheckPat::IntRange(a, b)) = row.first()
            && *a <= hi
            && *b >= lo
        {
            cuts.push((*a).max(lo));
            if *b < hi {
                cuts.push(*b + 1);
            }
        }
    }
    cuts.sort_unstable();
    cuts.dedup();
    let mut segs = Vec::with_capacity(cuts.len());
    for i in 0..cuts.len() {
        let seg_lo = cuts[i];
        let seg_hi = if i + 1 < cuts.len() {
            cuts[i + 1] - 1
        } else {
            hi
        };
        segs.push((seg_lo, seg_hi));
    }
    segs
}

fn specialize_matrix_int_range(matrix: &[Vec<CheckPat>], lo: i128, hi: i128) -> Vec<Vec<CheckPat>> {
    let mut out = Vec::new();
    for row in matrix {
        match row.first() {
            Some(CheckPat::IntRange(a, b)) if *a <= lo && *b >= hi => {
                out.push(row[1..].to_vec());
            }
            Some(CheckPat::Wild) => {
                out.push(row[1..].to_vec());
            }
            _ => {}
        }
    }
    out
}

fn specialize_matrix_string(matrix: &[Vec<CheckPat>], lit: &str) -> Vec<Vec<CheckPat>> {
    let mut out = Vec::new();
    for row in matrix {
        match row.first() {
            Some(CheckPat::StringLit(s)) if s == lit => {
                out.push(row[1..].to_vec());
            }
            Some(CheckPat::Wild) => {
                out.push(row[1..].to_vec());
            }
            _ => {}
        }
    }
    out
}

fn specialize_matrix(matrix: &[Vec<CheckPat>], ctor: PatCtor, arity: usize) -> Vec<Vec<CheckPat>> {
    let mut out = Vec::new();
    for row in matrix {
        match row.first() {
            Some(CheckPat::Ctor(c, sub)) if *c == ctor => {
                let mut next = sub.clone();
                next.extend_from_slice(&row[1..]);
                out.push(next);
            }
            Some(CheckPat::Wild) => {
                let mut next = vec![CheckPat::Wild; arity];
                next.extend_from_slice(&row[1..]);
                out.push(next);
            }
            _ => {}
        }
    }
    out
}

fn default_matrix(matrix: &[Vec<CheckPat>]) -> Vec<Vec<CheckPat>> {
    let mut out = Vec::new();
    for row in matrix {
        if matches!(row.first(), Some(CheckPat::Wild)) {
            out.push(row[1..].to_vec());
        }
    }
    out
}
