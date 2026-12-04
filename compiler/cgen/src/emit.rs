//! Lowers `MirModule` into the safe C11 AST (`CFile`).

use std::collections::{BTreeSet, HashMap, HashSet};

use proto_mir::{
    BinaryOp, BlockId, CheckFact, EnumId, IndexContainer, LenContainer, MirConstInit, MirFn,
    MirFnParamType, MirLocalId, MirModule, MirPrintPart, MirStmt, MirType, Operand, ParamMode,
    PayloadKind, Place, PlaceBase, Projection, Rvalue, Terminator, TypeOwner, UnaryOp,
};
use proto_sema::{ConstId, FnId, IntKind, StructId};

use crate::c_ast::{
    CBitOp, CCheck, CCmpOp, CDivOp, CExpr, CFile, CFmtPart, CFn, CFnProto, CGlobal, CInit,
    CShiftOp, CStmt, CType, CTypedef, CTypedefKind, CWrapOp, RuntimeHelper,
};

/// Builds a safe C11 AST (`CFile`) from a `MirModule`.
#[must_use]
pub fn build_c_file(mir: &MirModule) -> CFile {
    Emitter::new(mir).emit_module()
}

struct Emitter<'a> {
    mir: &'a MirModule,
    helpers: BTreeSet<RuntimeHelper>,
    needs_trap: bool,
    needs_alloc_fn: bool,
    needs_realloc_fn: bool,
    needs_free_fn: bool,
    needs_stdlib_h: bool,
    needs_stddef_h: bool,
    needs_stdio_h: bool,
    needs_inttypes_h: bool,
    needs_string_h: bool,
    forward_decls: Vec<String>,
    declared_forward_decls: HashSet<String>,
    typedefs: Vec<CTypedef>,
    rc_typedefs: Vec<CTypedef>,
    declared_types: HashSet<String>,
    declared_rc_types: HashSet<String>,
    rt_prototypes: Vec<CFnProto>,
    eq_helpers: Vec<CFn>,
    declared_rt_helpers: HashSet<String>,
    fn_c_names: Vec<String>,
    const_c_names: Vec<String>,
    global_c_names: Vec<String>,
    referenced_consts: HashSet<ConstId>,
    /// Active closure context while emitting a closure function body.
    cur_is_own_closure: bool,
    cur_captures: HashMap<MirLocalId, usize>,
}

impl<'a> Emitter<'a> {
    fn new(mir: &'a MirModule) -> Self {
        let fn_c_names = mir
            .functions
            .iter()
            .map(|f| match f.owner {
                Some(TypeOwner::Struct(sid)) => {
                    let tname = &mir.structs[sid.0].name;
                    format!("proto_fn_{}{tname}_{}{}", tname.len(), f.name.len(), f.name)
                }
                Some(TypeOwner::Enum(eid)) => {
                    let tname = &mir.enums[eid.0].name;
                    format!("proto_fn_{}{tname}_{}{}", tname.len(), f.name.len(), f.name)
                }
                None => format!("proto_fn_{}", f.name),
            })
            .collect();
        let const_c_names = mir
            .consts
            .iter()
            .map(|c| format!("proto_c_{}", c.name))
            .collect();
        let global_c_names = mir
            .globals
            .iter()
            .map(|g| format!("proto_g_{}", g.name))
            .collect();
        Self {
            mir,
            helpers: BTreeSet::new(),
            needs_trap: false,
            needs_alloc_fn: false,
            needs_realloc_fn: false,
            needs_free_fn: false,
            needs_stdlib_h: false,
            needs_stddef_h: false,
            needs_stdio_h: false,
            needs_inttypes_h: false,
            needs_string_h: false,
            forward_decls: Vec::new(),
            declared_forward_decls: HashSet::new(),
            typedefs: Vec::new(),
            rc_typedefs: Vec::new(),
            declared_types: HashSet::new(),
            declared_rc_types: HashSet::new(),
            rt_prototypes: Vec::new(),
            eq_helpers: Vec::new(),
            declared_rt_helpers: HashSet::new(),
            fn_c_names,
            const_c_names,
            global_c_names,
            referenced_consts: HashSet::new(),
            cur_is_own_closure: false,
            cur_captures: HashMap::new(),
        }
    }

    fn emit_module(mut self) -> CFile {
        // Ensure all structs and enums are declared in dependency order (with forward decls
        // so recursive types via `ref`, `weak`, `[..]T`, `[]T`, or `fn` compile cleanly in C11).
        for idx in 0..self.mir.structs.len() {
            let sid = StructId(idx);
            self.ensure_struct_declared(sid);
        }
        for idx in 0..self.mir.enums.len() {
            let eid = EnumId(idx);
            self.ensure_enum_declared(eid);
        }

        // Emit top-level mutable synchronized globals (`Atomic[T]` / `Lock[T]`).
        let mut mut_globals = Vec::with_capacity(self.mir.globals.len());
        for g in &self.mir.globals {
            let ty = self.lower_type(&g.ty);
            if matches!(ty, CType::ConstCharPtr | CType::VoidPtr | CType::Ptr(_)) {
                self.needs_stddef_h = true;
            }
            mut_globals.push((self.global_c_names[g.id.0].clone(), ty));
        }

        // When an entry point exists, emit only functions reachable from `main` (and global
        // initializers, closures, and `FnRef`s) so unused functions never trigger `-Wunused-function`.
        let reachable_fns = self
            .mir
            .entry_fn
            .map(|entry| collect_reachable_fns(self.mir, entry));

        // Collect prototypes for emitted user functions (and closure functions).
        let mut prototypes = Vec::with_capacity(self.mir.functions.len());
        for f in &self.mir.functions {
            if let Some(ref reachable) = reachable_fns
                && !reachable.contains(&f.id)
            {
                continue;
            }
            let mut params = Vec::with_capacity(f.params.len() + usize::from(f.is_closure));
            if f.is_closure {
                params.push(("proto_env".to_string(), CType::VoidPtr));
            }
            for &pid in &f.params {
                let loc = &f.locals[pid.0];
                params.push((local_c_name(loc), self.lower_type(&loc.ty)));
            }
            let ret = self.lower_type(&f.return_type);
            prototypes.push(CFnProto {
                is_static: true,
                is_inline: false,
                name: self.fn_c_names[f.id.0].clone(),
                params,
                ret,
            });
        }

        // Emit reachable user functions.
        let mut functions = Vec::with_capacity(prototypes.len() + 1);
        for f in &self.mir.functions {
            if let Some(ref reachable) = reachable_fns
                && !reachable.contains(&f.id)
            {
                continue;
            }
            functions.push(self.emit_fn(f));
        }

        // Emit C entry-point `int main(void)` if the module defines `fn main`.
        if let Some(entry_id) = self.mir.entry_fn {
            functions.push(self.emit_c_main_wrapper(entry_id));
        }

        // Emit top-level constants (only those referenced by emitted functions when `entry_fn` exists).
        let mut globals = Vec::with_capacity(self.mir.consts.len());
        for c in &self.mir.consts {
            if reachable_fns.is_some() && !self.referenced_consts.contains(&c.id) {
                continue;
            }
            let ty = self.lower_type(&c.ty);
            let init = self.lower_const_init(&c.init);
            globals.push(CGlobal {
                name: self.const_c_names[c.id.0].clone(),
                ty,
                init,
            });
        }

        if !self.helpers.is_empty() {
            self.needs_trap = true;
        }
        if self.needs_trap {
            self.needs_stdio_h = true;
            self.needs_stdlib_h = true;
        }
        if self.needs_alloc_fn || self.needs_realloc_fn || self.needs_free_fn {
            self.needs_stdlib_h = true;
            self.needs_stddef_h = true;
        }

        CFile {
            needs_stddef_h: self.needs_stddef_h,
            needs_string_h: self.needs_string_h,
            needs_inttypes_h: self.needs_inttypes_h,
            needs_stdio_h: self.needs_stdio_h,
            needs_stdlib_h: self.needs_stdlib_h,
            needs_trap: self.needs_trap,
            needs_alloc_fn: self.needs_alloc_fn,
            needs_realloc_fn: self.needs_realloc_fn,
            needs_free_fn: self.needs_free_fn,
            helpers: self.helpers,
            forward_decls: self.forward_decls,
            typedefs: self.typedefs,
            rc_typedefs: self.rc_typedefs,
            globals,
            mut_globals,
            rt_prototypes: self.rt_prototypes,
            eq_helpers: self.eq_helpers,
            prototypes,
            functions,
        }
    }

    fn ensure_forward_decl(&mut self, name: &str) {
        if self.declared_forward_decls.insert(name.to_string()) {
            self.forward_decls.push(name.to_string());
        }
    }

    fn push_rt_helper(&mut self, func: CFn) {
        self.rt_prototypes.push(CFnProto {
            is_static: func.is_static,
            is_inline: func.is_inline,
            name: func.name.clone(),
            params: func.params.clone(),
            ret: func.ret.clone(),
        });
        self.eq_helpers.push(func);
    }

    fn ensure_struct_declared(&mut self, sid: StructId) {
        let name = format!("proto_ty_{}", self.mir.structs[sid.0].name);
        if self.declared_types.contains(&name) {
            return;
        }
        self.declared_types.insert(name.clone());
        self.ensure_forward_decl(&name);
        let fields_mir = self.mir.structs[sid.0].fields.clone();
        let mut fields = Vec::with_capacity(fields_mir.len());
        for f in &fields_mir {
            let c_ty = self.lower_type(&f.ty);
            fields.push((format!("f_{}", f.name), c_ty));
        }
        let kind = if fields.is_empty() {
            CTypedefKind::ForwardEmptyMarker
        } else {
            CTypedefKind::ForwardStruct(fields)
        };
        self.typedefs.push(CTypedef { name, kind });
    }

    fn ensure_enum_declared(&mut self, eid: EnumId) {
        let name = format!("proto_ty_{}", self.mir.enums[eid.0].name);
        if self.declared_types.contains(&name) {
            return;
        }
        self.declared_types.insert(name.clone());
        self.ensure_forward_decl(&name);
        let variants_mir = self.mir.enums[eid.0].variants.clone();
        let mut union_members = Vec::new();
        for (v_idx, v) in variants_mir.iter().enumerate() {
            if v.fields.is_empty() {
                continue;
            }
            let mut fields = Vec::with_capacity(v.fields.len());
            for f in &v.fields {
                let c_ty = self.lower_type(&f.ty);
                fields.push((format!("f_{}", f.name), c_ty));
            }
            union_members.push((format!("v_{v_idx}"), fields));
        }
        self.typedefs.push(CTypedef {
            name,
            kind: CTypedefKind::ForwardTaggedUnion(union_members),
        });
    }

    fn ensure_marker_type(&mut self, name: &str) {
        if self.declared_types.insert(name.to_string()) {
            self.typedefs.push(CTypedef {
                name: name.to_string(),
                kind: CTypedefKind::EmptyMarker,
            });
        }
    }

    fn ensure_str_type(&mut self) {
        if self.declared_types.insert("proto_rt_str".to_string()) {
            self.typedefs.push(CTypedef {
                name: "proto_rt_str".to_string(),
                kind: CTypedefKind::Struct(vec![
                    ("data".to_string(), CType::ConstCharPtr),
                    ("len".to_string(), CType::Int(IntKind::Int)),
                ]),
            });
        }
    }

    fn ensure_rc_block(&mut self, inner: &MirType) -> String {
        let rc_name = format!("proto_rt_rc_{}", self.type_mangle(inner));
        if self.declared_rc_types.insert(rc_name.clone()) {
            self.ensure_forward_decl(&rc_name);
            let inner_c = self.lower_type(inner);
            self.rc_typedefs.push(CTypedef {
                name: rc_name.clone(),
                kind: CTypedefKind::ForwardStruct(vec![
                    ("strong".to_string(), CType::Int(IntKind::I64)),
                    ("weak".to_string(), CType::Int(IntKind::I64)),
                    ("val".to_string(), inner_c),
                ]),
            });
        }
        rc_name
    }

    fn ensure_closure_env_type(&mut self, fid: FnId) -> String {
        let env_name = format!("proto_rt_env_{}", fid.0);
        if self.declared_types.insert(env_name.clone()) {
            let f = &self.mir.functions[fid.0];
            let is_own = f.is_own_closure;
            let caps: Vec<MirType> = f.closure_captures.iter().map(|c| c.ty.clone()).collect();
            let mut fields = Vec::with_capacity(caps.len());
            for (i, ty) in caps.iter().enumerate() {
                let c_ty = if is_own {
                    self.lower_type(ty)
                } else {
                    CType::Ptr(Box::new(self.lower_type(ty)))
                };
                fields.push((format!("cap_{i}"), c_ty));
            }
            self.typedefs.push(CTypedef {
                name: env_name.clone(),
                kind: CTypedefKind::Struct(fields),
            });
        }
        env_name
    }

    fn type_mangle(&self, ty: &MirType) -> String {
        match ty {
            MirType::Int(k) => k.name().to_string(),
            MirType::Bool => "bool".to_string(),
            MirType::String => "str".to_string(),
            MirType::Void => "void".to_string(),
            MirType::Array { len, elem } => format!("arr_{len}_{}", self.type_mangle(elem)),
            MirType::View { elem } => format!("view_{}", self.type_mangle(elem)),
            MirType::List { elem } => format!("list_{}", self.type_mangle(elem)),
            MirType::Ref { inner } => format!("ref_{}", self.type_mangle(inner)),
            MirType::Weak { inner } => format!("weak_{}", self.type_mangle(inner)),
            MirType::Atomic { inner } => format!("atomic_{}", self.type_mangle(inner)),
            MirType::Lock { inner } => format!("lock_{}", self.type_mangle(inner)),
            MirType::Fn { params, ret, .. } => {
                let mut s = format!("fn_{}", params.len());
                for p in params {
                    let mc = match p.mode {
                        ParamMode::Read => 'r',
                        ParamMode::Mut => 'm',
                        ParamMode::Own => 'o',
                    };
                    let pm = self.type_mangle(&p.ty);
                    s.push_str(&format!("_{mc}{}_{pm}", pm.len()));
                }
                let rm = self.type_mangle(ret);
                s.push_str(&format!("_R{}_{rm}", rm.len()));
                s
            }
            MirType::Struct(sid) => format!("s{}_{}", sid.0, self.mir.structs[sid.0].name),
            MirType::Enum(eid) => format!("e{}_{}", eid.0, self.mir.enums[eid.0].name),
            MirType::Option(inner) => format!("opt_{}", self.type_mangle(inner)),
            MirType::Result { ok, err } => {
                let ok_m = self.type_mangle(ok);
                let err_m = self.type_mangle(err);
                format!("res_{}_{}_{}", ok_m.len(), ok_m, err_m)
            }
            MirType::Ptr(inner) => format!("ptr_{}", self.type_mangle(inner)),
            MirType::Env => "Env".to_string(),
            MirType::Out => "Out".to_string(),
        }
    }

    fn lower_type(&mut self, ty: &MirType) -> CType {
        match ty {
            MirType::Void => CType::Void,
            MirType::Bool => CType::Bool,
            MirType::Int(k) => CType::Int(*k),
            MirType::String => {
                self.ensure_str_type();
                CType::Named("proto_rt_str".to_string())
            }
            MirType::Struct(sid) => {
                self.ensure_struct_declared(*sid);
                CType::Named(format!("proto_ty_{}", self.mir.structs[sid.0].name))
            }
            MirType::Enum(eid) => {
                self.ensure_enum_declared(*eid);
                CType::Named(format!("proto_ty_{}", self.mir.enums[eid.0].name))
            }
            MirType::Option(inner) => {
                let inner_c = self.lower_type(inner);
                let name = format!("proto_rt_{}", self.type_mangle(ty));
                if self.declared_types.insert(name.clone()) {
                    let members = if **inner == MirType::Void {
                        Vec::new()
                    } else {
                        vec![("some".to_string(), vec![("f_0".to_string(), inner_c)])]
                    };
                    self.typedefs.push(CTypedef {
                        name: name.clone(),
                        kind: CTypedefKind::TaggedUnion(members),
                    });
                }
                CType::Named(name)
            }
            MirType::Result { ok, err } => {
                let ok_c = self.lower_type(ok);
                let err_c = self.lower_type(err);
                let name = format!("proto_rt_{}", self.type_mangle(ty));
                if self.declared_types.insert(name.clone()) {
                    let mut members = Vec::new();
                    if **ok != MirType::Void {
                        members.push(("ok".to_string(), vec![("f_0".to_string(), ok_c)]));
                    }
                    if **err != MirType::Void {
                        members.push(("err".to_string(), vec![("f_0".to_string(), err_c)]));
                    }
                    self.typedefs.push(CTypedef {
                        name: name.clone(),
                        kind: CTypedefKind::TaggedUnion(members),
                    });
                }
                CType::Named(name)
            }
            MirType::Array { len, elem } => {
                let elem_c = self.lower_type(elem);
                let name = format!("proto_rt_{}", self.type_mangle(ty));
                if self.declared_types.insert(name.clone()) {
                    self.typedefs.push(CTypedef {
                        name: name.clone(),
                        kind: CTypedefKind::FixedArray {
                            elem: elem_c,
                            len: *len,
                        },
                    });
                }
                CType::Named(name)
            }
            MirType::View { elem } => {
                let elem_c = self.lower_type(elem);
                let name = format!("proto_rt_{}", self.type_mangle(ty));
                if self.declared_types.insert(name.clone()) {
                    self.typedefs.push(CTypedef {
                        name: name.clone(),
                        kind: CTypedefKind::View { elem: elem_c },
                    });
                }
                CType::Named(name)
            }
            MirType::List { elem } => {
                let elem_c = self.lower_type(elem);
                let name = format!("proto_rt_{}", self.type_mangle(ty));
                if self.declared_types.insert(name.clone()) {
                    self.typedefs.push(CTypedef {
                        name: name.clone(),
                        kind: CTypedefKind::List { elem: elem_c },
                    });
                }
                CType::Named(name)
            }
            MirType::Ref { inner } | MirType::Weak { inner } => {
                let rc_name = self.ensure_rc_block(inner);
                CType::Ptr(Box::new(CType::Named(rc_name)))
            }
            MirType::Atomic { inner } | MirType::Lock { inner } => {
                let inner_c = self.lower_type(inner);
                let name = format!("proto_rt_{}", self.type_mangle(ty));
                if self.declared_types.insert(name.clone()) {
                    self.typedefs.push(CTypedef {
                        name: name.clone(),
                        kind: CTypedefKind::Struct(vec![("val".to_string(), inner_c)]),
                    });
                }
                CType::Named(name)
            }
            MirType::Fn { params, ret, .. } => {
                let mut c_params = Vec::with_capacity(params.len());
                for p in params {
                    let base = self.lower_type(&p.ty);
                    let p_c = if p.mode == ParamMode::Mut {
                        CType::Ptr(Box::new(base))
                    } else {
                        base
                    };
                    c_params.push(p_c);
                }
                let ret_c = self.lower_type(ret);
                let name = format!("proto_rt_{}", self.type_mangle(ty));
                if self.declared_types.insert(name.clone()) {
                    self.typedefs.push(CTypedef {
                        name: name.clone(),
                        kind: CTypedefKind::FnStruct {
                            params: c_params,
                            ret: ret_c,
                        },
                    });
                }
                CType::Named(name)
            }
            MirType::Ptr(inner) => CType::Ptr(Box::new(self.lower_type(inner))),
            MirType::Env => {
                self.ensure_marker_type("proto_rt_Env");
                CType::Named("proto_rt_Env".to_string())
            }
            MirType::Out => {
                self.ensure_marker_type("proto_rt_Out");
                CType::Named("proto_rt_Out".to_string())
            }
        }
    }

    fn fn_type_of_mir_fn(&self, fid: FnId) -> MirType {
        let f = &self.mir.functions[fid.0];
        let params = f
            .params
            .iter()
            .zip(f.param_modes.iter())
            .map(|(&pid, &mode)| {
                let raw_ty = &f.locals[pid.0].ty;
                let ty = if mode == ParamMode::Mut {
                    match raw_ty {
                        MirType::Ptr(inner) => (**inner).clone(),
                        other => other.clone(),
                    }
                } else {
                    raw_ty.clone()
                };
                MirFnParamType { mode, ty }
            })
            .collect();
        MirType::Fn {
            is_mut: false,
            params,
            ret: Box::new(f.return_type.clone()),
        }
    }

    fn str_lit_init(&mut self, s: &str) -> CInit {
        self.ensure_str_type();
        CInit::StructFields(vec![
            ("data".to_string(), CInit::Expr(CExpr::StringLit(s.to_string()))),
            (
                "len".to_string(),
                CInit::Expr(CExpr::IntLit(
                    i128::try_from(s.len()).unwrap_or(0),
                    IntKind::Int,
                )),
            ),
        ])
    }

    fn lower_const_init(&mut self, init: &MirConstInit) -> CInit {
        match init {
            MirConstInit::Int(v, k) => CInit::Expr(CExpr::IntLit(*v, *k)),
            MirConstInit::Bool(b) => CInit::Expr(CExpr::BoolLit(*b)),
            MirConstInit::String(s) => self.str_lit_init(s),
            MirConstInit::Array { elems, .. } => {
                if elems.is_empty() {
                    CInit::Zero
                } else {
                    let inner = elems.iter().map(|e| self.lower_const_init(e)).collect();
                    CInit::StructFields(vec![("data".to_string(), CInit::ArrayElems(inner))])
                }
            }
            MirConstInit::ArrayZero { .. } => CInit::Zero,
            MirConstInit::Struct { struct_id, fields } => {
                if fields.is_empty() {
                    CInit::Zero
                } else {
                    let sdef = &self.mir.structs[struct_id.0];
                    let inits = fields
                        .iter()
                        .map(|(idx, f_init)| {
                            let fname = format!("f_{}", sdef.fields[*idx].name);
                            (fname, self.lower_const_init(f_init))
                        })
                        .collect();
                    CInit::StructFields(inits)
                }
            }
            MirConstInit::EnumVariant {
                enum_id,
                variant_idx,
                args,
            } => {
                let mut fields = vec![(
                    "tag".to_string(),
                    CInit::Expr(CExpr::IntLit(
                        i128::try_from(*variant_idx).unwrap_or(0),
                        IntKind::Int,
                    )),
                )];
                if !args.is_empty() {
                    let vdef = &self.mir.enums[enum_id.0].variants[*variant_idx];
                    let v_fields: Vec<(String, CInit)> = args
                        .iter()
                        .enumerate()
                        .map(|(i, a)| (format!("f_{}", vdef.fields[i].name), self.lower_const_init(a)))
                        .collect();
                    fields.push((
                        "data".to_string(),
                        CInit::StructFields(vec![(
                            format!("v_{variant_idx}"),
                            CInit::StructFields(v_fields),
                        )]),
                    ));
                }
                CInit::StructFields(fields)
            }
            MirConstInit::OptionNone => CInit::StructFields(vec![(
                "tag".to_string(),
                CInit::Expr(CExpr::IntLit(0, IntKind::Int)),
            )]),
            MirConstInit::OptionSome(inner) => CInit::StructFields(vec![
                ("tag".to_string(), CInit::Expr(CExpr::IntLit(1, IntKind::Int))),
                (
                    "data".to_string(),
                    CInit::StructFields(vec![(
                        "some".to_string(),
                        CInit::StructFields(vec![("f_0".to_string(), self.lower_const_init(inner))]),
                    )]),
                ),
            ]),
            MirConstInit::ResultOk(opt_inner) => {
                let mut fields = vec![(
                    "tag".to_string(),
                    CInit::Expr(CExpr::IntLit(0, IntKind::Int)),
                )];
                if let Some(inner) = opt_inner {
                    fields.push((
                        "data".to_string(),
                        CInit::StructFields(vec![(
                            "ok".to_string(),
                            CInit::StructFields(vec![(
                                "f_0".to_string(),
                                self.lower_const_init(inner),
                            )]),
                        )]),
                    ));
                }
                CInit::StructFields(fields)
            }
            MirConstInit::ResultErr(inner) => CInit::StructFields(vec![
                ("tag".to_string(), CInit::Expr(CExpr::IntLit(1, IntKind::Int))),
                (
                    "data".to_string(),
                    CInit::StructFields(vec![(
                        "err".to_string(),
                        CInit::StructFields(vec![("f_0".to_string(), self.lower_const_init(inner))]),
                    )]),
                ),
            ]),
        }
    }

    fn emit_c_main_wrapper(&mut self, entry_id: FnId) -> CFn {
        let entry = &self.mir.functions[entry_id.0];
        let entry_name = self.fn_c_names[entry_id.0].clone();
        let entry_is_void = entry.return_type == MirType::Void;
        let entry_has_env = !entry.params.is_empty();
        let mut body = Vec::new();

        // 1. Initialize top-level synchronized globals in declaration order.
        for g in &self.mir.globals {
            let gname = self.global_c_names[g.id.0].clone();
            let init_fn_name = self.fn_c_names[g.init_fn.0].clone();
            body.push(CStmt::Assign {
                lhs: CExpr::Ident(gname),
                rhs: CExpr::Call {
                    callee: init_fn_name,
                    args: Vec::new(),
                },
            });
        }

        // 2. Call user `main`.
        let args = if !entry_has_env {
            Vec::new()
        } else {
            let env_ty = self.lower_type(&MirType::Env);
            body.push(CStmt::VarDecl {
                name: "env".to_string(),
                ty: env_ty,
                init: CInit::Zero,
            });
            vec![CExpr::Ident("env".to_string())]
        };

        let call = CExpr::Call {
            callee: entry_name,
            args,
        };

        // Check whether any global needs dropping (collect in reverse declaration order).
        let global_drops: Vec<(String, MirType)> = self
            .mir
            .globals
            .iter()
            .rev()
            .filter(|g| self.mir.needs_drop(&g.ty))
            .map(|g| (self.global_c_names[g.id.0].clone(), g.ty.clone()))
            .collect();

        let any_alloc = self.needs_alloc_fn || self.needs_realloc_fn || self.needs_free_fn;
        let has_post_work = !global_drops.is_empty() || any_alloc;

        if entry_is_void {
            body.push(CStmt::Expr(call));
        } else if has_post_work {
            body.push(CStmt::VarDecl {
                name: "proto_exit".to_string(),
                ty: CType::CInt,
                init: CInit::Expr(CExpr::CastToCInt(Box::new(call))),
            });
        } else {
            body.push(CStmt::Return(Some(call)));
            return CFn {
                is_static: false,
                is_inline: false,
                name: "main".to_string(),
                params: Vec::new(),
                ret: CType::CInt,
                locals: Vec::new(),
                unused_params: Vec::new(),
                body,
            };
        }

        // 3. Drop top-level globals in reverse order BEFORE the leak check.
        for (gname, gty) in global_drops {
            let drop_fn = self.ensure_drop_helper(&gty);
            body.push(CStmt::Expr(CExpr::Call {
                callee: drop_fn,
                args: vec![CExpr::AddrOf(Box::new(CExpr::Ident(gname)))],
            }));
        }

        // 4. Emit `#ifdef PROTO_CHECK_LEAKS` exit check when runtime heap allocs exist.
        if self.needs_alloc_fn || self.needs_realloc_fn || self.needs_free_fn {
            body.push(CStmt::LeakCheckExit);
        }

        if entry_is_void {
            body.push(CStmt::Return(Some(CExpr::IntLit(0, IntKind::Int))));
        } else {
            body.push(CStmt::Return(Some(CExpr::Ident("proto_exit".to_string()))));
        }

        CFn {
            is_static: false,
            is_inline: false,
            name: "main".to_string(),
            params: Vec::new(),
            ret: CType::CInt,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        }
    }

    fn emit_fn(&mut self, f: &MirFn) -> CFn {
        let mut params = Vec::with_capacity(f.params.len() + usize::from(f.is_closure));
        if f.is_closure {
            params.push(("proto_env".to_string(), CType::VoidPtr));
        }
        for &pid in &f.params {
            let loc = &f.locals[pid.0];
            params.push((local_c_name(loc), self.lower_type(&loc.ty)));
        }
        let ret = self.lower_type(&f.return_type);

        // Determine which basic blocks are jump targets so we never emit unused C labels.
        let mut referenced_blocks: HashSet<BlockId> = HashSet::new();
        for (idx, bb) in f.blocks.iter().enumerate() {
            let next_bb = BlockId(idx + 1);
            match &bb.terminator {
                Terminator::Goto(target) => {
                    if *target != next_bb {
                        referenced_blocks.insert(*target);
                    }
                }
                Terminator::Branch {
                    then_bb, else_bb, ..
                } => {
                    referenced_blocks.insert(*then_bb);
                    referenced_blocks.insert(*else_bb);
                }
                Terminator::Return(_) | Terminator::Unreachable => {}
            }
        }

        // Compute live (actually read / side-effecting) locals via fixed point so write-only
        // temps are never declared or assigned, eliminating `-Wunused-but-set-variable`.
        let live_locals = collect_live_locals(f);

        let mut capture_map = HashMap::new();
        for (idx, cap) in f.closure_captures.iter().enumerate() {
            capture_map.insert(cap.local, idx);
        }
        let uses_env = f.is_closure
            && f.closure_captures
                .iter()
                .any(|c| live_locals.contains(&c.local));

        let mut locals = Vec::new();
        let mut unused_params = Vec::new();
        if f.is_closure && !uses_env {
            unused_params.push("proto_env".to_string());
        }
        for loc in &f.locals {
            if capture_map.contains_key(&loc.id) {
                continue;
            }
            if loc.is_param {
                if !live_locals.contains(&loc.id) {
                    unused_params.push(local_c_name(loc));
                }
            } else if live_locals.contains(&loc.id) && loc.ty != MirType::Void {
                let c_ty = self.lower_type(&loc.ty);
                if matches!(c_ty, CType::ConstCharPtr | CType::VoidPtr | CType::Ptr(_)) {
                    self.needs_stddef_h = true;
                }
                locals.push((local_c_name(loc), c_ty));
            }
        }

        self.cur_is_own_closure = f.is_own_closure;
        self.cur_captures = capture_map;

        let mut body = Vec::new();
        if uses_env {
            let env_ty_name = self.ensure_closure_env_type(f.id);
            let env_ptr_ty = CType::Ptr(Box::new(CType::Named(env_ty_name)));
            body.push(CStmt::VarDecl {
                name: "proto_e".to_string(),
                ty: env_ptr_ty.clone(),
                init: CInit::Expr(CExpr::Cast {
                    ty: env_ptr_ty,
                    expr: Box::new(CExpr::Ident("proto_env".to_string())),
                }),
            });
        }

        let mut cur_line: u32 = 0;
        for (idx, bb) in f.blocks.iter().enumerate() {
            let is_reachable =
                idx == 0 || referenced_blocks.contains(&bb.id) || !bb.stmts.is_empty();
            if !is_reachable && matches!(bb.terminator, Terminator::Unreachable) {
                continue;
            }
            if referenced_blocks.contains(&bb.id) {
                body.push(CStmt::Label(format!("bb{}", bb.id.0)));
            }

            for stmt in &bb.stmts {
                match stmt {
                    MirStmt::Assign { line, .. } | MirStmt::Check { line, .. } if *line > 0 => {
                        cur_line = *line;
                    }
                    _ => {}
                }
                self.emit_stmt(f, stmt, cur_line, &live_locals, &mut body);
            }

            let next_bb = BlockId(idx + 1);
            match &bb.terminator {
                Terminator::Goto(target) => {
                    if *target != next_bb {
                        body.push(CStmt::Goto(format!("bb{}", target.0)));
                    }
                }
                Terminator::Branch {
                    cond,
                    then_bb,
                    else_bb,
                    ..
                } => {
                    let cond_c = self.emit_operand(f, cond);
                    body.push(CStmt::IfGoto {
                        cond: cond_c,
                        then_label: format!("bb{}", then_bb.0),
                        else_label: format!("bb{}", else_bb.0),
                    });
                }
                Terminator::Return(opt_op) => {
                    let expr = opt_op.as_ref().map(|op| self.emit_operand(f, op));
                    body.push(CStmt::Return(expr));
                }
                Terminator::Unreachable => {
                    if referenced_blocks.contains(&bb.id)
                        && !matches!(
                            body.last(),
                            Some(CStmt::Trap { .. } | CStmt::TrapFmt { .. })
                        )
                    {
                        self.needs_trap = true;
                        body.push(CStmt::Trap {
                            file: self.mir.file_name.clone(),
                            line: cur_line,
                            message: "reached unreachable code".to_string(),
                        });
                    }
                }
            }
        }

        self.cur_is_own_closure = false;
        self.cur_captures.clear();

        CFn {
            is_static: true,
            is_inline: false,
            name: self.fn_c_names[f.id.0].clone(),
            params,
            ret,
            locals,
            unused_params,
            body,
        }
    }

    fn emit_stmt(
        &mut self,
        f: &MirFn,
        stmt: &MirStmt,
        cur_line: u32,
        live_locals: &HashSet<MirLocalId>,
        out: &mut Vec<CStmt>,
    ) {
        match stmt {
            MirStmt::Assign {
                place,
                rvalue,
                line,
                ..
            } => {
                let effective_line = if *line > 0 { *line } else { cur_line };
                let is_dead_plain_local = place.ty == MirType::Void
                    || (place.projections.is_empty()
                        && matches!(place.base, PlaceBase::Local(id) if !live_locals.contains(&id) && !self.cur_captures.contains_key(&id)));
                if is_dead_plain_local {
                    if rvalue_has_side_effect(rvalue) {
                        let rhs = self.emit_rvalue(f, rvalue, &place.ty, effective_line);
                        out.push(CStmt::Expr(rhs));
                    }
                    return;
                }
                if place_indexes_zero_array(place) || rvalue_indexes_zero_array(rvalue) {
                    self.needs_trap = true;
                    self.needs_stdio_h = true;
                    self.needs_stdlib_h = true;
                    out.push(CStmt::Trap {
                        file: self.mir.file_name.clone(),
                        line: effective_line,
                        message: "array index out of bounds".to_string(),
                    });
                    return;
                }
                let lhs = self.emit_place(f, place);
                let rhs = self.emit_rvalue(f, rvalue, &place.ty, effective_line);
                out.push(CStmt::Assign { lhs, rhs });
            }
            MirStmt::Check {
                line,
                fact,
                proved,
                ..
            } => {
                if *proved {
                    return;
                }
                if let CheckFact::Panic { parts } = fact.as_ref() {
                    self.needs_stdio_h = true;
                    self.needs_stdlib_h = true;
                    if parts.len() == 1
                        && let MirPrintPart::Literal(msg) = &parts[0]
                    {
                        self.needs_trap = true;
                        out.push(CStmt::Trap {
                            file: self.mir.file_name.clone(),
                            line: *line,
                            message: msg.clone(),
                        });
                    } else {
                        let (fmt_parts, args) = self.build_fmt_parts(f, parts, false);
                        out.push(CStmt::TrapFmt {
                            file: self.mir.file_name.clone(),
                            line: *line,
                            fmt_parts,
                            args,
                        });
                    }
                } else {
                    let check = self.emit_check(f, *line, fact);
                    out.push(CStmt::Check(Box::new(check)));
                }
            }
            MirStmt::Call {
                dest, callee, args, ..
            } => {
                let c_args = args.iter().map(|a| self.emit_operand(f, a)).collect();
                let call = CExpr::Call {
                    callee: self.fn_c_names[callee.0].clone(),
                    args: c_args,
                };
                let write_dest = dest.as_ref().is_some_and(|d| {
                    d.ty != MirType::Void
                        && !(d.projections.is_empty()
                            && matches!(d.base, PlaceBase::Local(id) if !live_locals.contains(&id) && !self.cur_captures.contains_key(&id)))
                });
                if write_dest && let Some(d) = dest {
                    let lhs = self.emit_place(f, d);
                    out.push(CStmt::Assign { lhs, rhs: call });
                } else {
                    out.push(CStmt::Expr(call));
                }
            }
            MirStmt::CallIndirect {
                dest,
                callee,
                args,
                ..
            } => {
                let callee_c = self.emit_operand(f, callee);
                let fn_ptr = field_access(callee_c.clone(), "fn");
                let env_ptr = field_access(callee_c, "env");
                let mut c_args = Vec::with_capacity(args.len() + 1);
                c_args.push(env_ptr);
                for a in args {
                    c_args.push(self.emit_operand(f, a));
                }
                let call = CExpr::CallIndirect {
                    fn_expr: Box::new(fn_ptr),
                    args: c_args,
                };
                let write_dest = dest.as_ref().is_some_and(|d| {
                    d.ty != MirType::Void
                        && !(d.projections.is_empty()
                            && matches!(d.base, PlaceBase::Local(id) if !live_locals.contains(&id) && !self.cur_captures.contains_key(&id)))
                });
                if write_dest && let Some(d) = dest {
                    let lhs = self.emit_place(f, d);
                    out.push(CStmt::Assign { lhs, rhs: call });
                } else {
                    out.push(CStmt::Expr(call));
                }
            }
            MirStmt::ListPush {
                place,
                elem_ty,
                value,
                line,
                ..
            } => {
                let effective_line = if *line > 0 { *line } else { cur_line };
                let helper = self.ensure_list_push_helper(elem_ty);
                let p_expr = self.emit_place(f, place);
                let v_expr = self.emit_operand(f, value);
                out.push(CStmt::Expr(CExpr::Call {
                    callee: helper,
                    args: vec![
                        CExpr::AddrOf(Box::new(p_expr)),
                        v_expr,
                        CExpr::StringLit(self.mir.file_name.clone()),
                        CExpr::IntLit(i128::from(effective_line), IntKind::I32),
                    ],
                }));
            }
            MirStmt::ListClear { place, elem_ty, .. } => {
                let helper = self.ensure_list_clear_helper(elem_ty);
                let p_expr = self.emit_place(f, place);
                out.push(CStmt::Expr(CExpr::Call {
                    callee: helper,
                    args: vec![CExpr::AddrOf(Box::new(p_expr))],
                }));
            }
            MirStmt::ListTruncate {
                place,
                elem_ty,
                new_len,
                line,
                ..
            } => {
                let effective_line = if *line > 0 { *line } else { cur_line };
                let helper = self.ensure_list_truncate_helper(elem_ty);
                let p_expr = self.emit_place(f, place);
                let len_expr = self.emit_operand(f, new_len);
                out.push(CStmt::Expr(CExpr::Call {
                    callee: helper,
                    args: vec![
                        CExpr::AddrOf(Box::new(p_expr)),
                        len_expr,
                        CExpr::StringLit(self.mir.file_name.clone()),
                        CExpr::IntLit(i128::from(effective_line), IntKind::I32),
                    ],
                }));
            }
            MirStmt::ListReserve {
                place,
                elem_ty,
                cap,
                line,
                ..
            } => {
                let effective_line = if *line > 0 { *line } else { cur_line };
                let helper = self.ensure_list_reserve_helper(elem_ty);
                let p_expr = self.emit_place(f, place);
                let cap_expr = self.emit_operand(f, cap);
                out.push(CStmt::Expr(CExpr::Call {
                    callee: helper,
                    args: vec![
                        CExpr::AddrOf(Box::new(p_expr)),
                        cap_expr,
                        CExpr::StringLit(self.mir.file_name.clone()),
                        CExpr::IntLit(i128::from(effective_line), IntKind::I32),
                    ],
                }));
            }
            MirStmt::AtomicStore { place, value, .. } => {
                let p_expr = self.emit_place(f, place);
                let v_expr = self.emit_operand(f, value);
                out.push(CStmt::Assign {
                    lhs: field_access(p_expr, "val"),
                    rhs: v_expr,
                });
            }
            MirStmt::LockSet {
                place,
                inner_ty,
                value,
                ..
            } => {
                let helper = self.ensure_lock_set_helper(inner_ty);
                let p_expr = self.emit_place(f, place);
                let v_expr = self.emit_operand(f, value);
                out.push(CStmt::Expr(CExpr::Call {
                    callee: helper,
                    args: vec![CExpr::AddrOf(Box::new(p_expr)), v_expr],
                }));
            }
            MirStmt::RefCow { place, inner_ty } => {
                let helper = self.ensure_ref_cow_helper(inner_ty);
                let p_expr = self.emit_place(f, place);
                out.push(CStmt::Expr(CExpr::Call {
                    callee: helper,
                    args: vec![
                        CExpr::AddrOf(Box::new(p_expr)),
                        CExpr::StringLit(self.mir.file_name.clone()),
                        CExpr::IntLit(i128::from(cur_line), IntKind::I32),
                    ],
                }));
            }
            MirStmt::Drop { place, ty } => {
                if !self.mir.needs_drop(ty) {
                    return;
                }
                let drop_fn = self.ensure_drop_helper(ty);
                let p_expr = self.emit_place(f, place);
                out.push(CStmt::Expr(CExpr::Call {
                    callee: drop_fn,
                    args: vec![CExpr::AddrOf(Box::new(p_expr))],
                }));
            }
            MirStmt::LoanStart { .. } | MirStmt::LoanEnd(_) | MirStmt::LiveEnd { .. } => {
                // Stripped by `proto-lower` (no-op if emitted directly without `proto-lower`).
            }
            MirStmt::Print { parts } => {
                self.needs_stdio_h = true;
                let (fmt_parts, args) = self.build_fmt_parts(f, parts, true);
                out.push(CStmt::Printf { fmt_parts, args });
            }
        }
    }

    fn build_fmt_parts(
        &mut self,
        f: &MirFn,
        parts: &[MirPrintPart],
        trailing_newline: bool,
    ) -> (Vec<CFmtPart>, Vec<CExpr>) {
        let mut fmt_parts = Vec::new();
        let mut args = Vec::new();

        for part in parts {
            match part {
                MirPrintPart::Literal(s) => {
                    let escaped = s.replace('%', "%%");
                    fmt_parts.push(CFmtPart::Literal(escaped));
                }
                MirPrintPart::Value { operand, ty } => {
                    let expr = self.emit_operand(f, operand);
                    match ty {
                        MirType::Int(k) => {
                            self.needs_inttypes_h = true;
                            match k {
                                IntKind::I8 | IntKind::I16 => {
                                    fmt_parts.push(CFmtPart::Literal("%".to_string()));
                                    fmt_parts.push(CFmtPart::Macro("PRId32"));
                                    args.push(CExpr::IntCast {
                                        expr: Box::new(expr),
                                        to: IntKind::I32,
                                    });
                                }
                                IntKind::I32 => {
                                    fmt_parts.push(CFmtPart::Literal("%".to_string()));
                                    fmt_parts.push(CFmtPart::Macro("PRId32"));
                                    args.push(expr);
                                }
                                IntKind::Int => {
                                    fmt_parts.push(CFmtPart::Literal("%".to_string()));
                                    fmt_parts.push(CFmtPart::Macro("PRIdPTR"));
                                    args.push(expr);
                                }
                                IntKind::I64 => {
                                    fmt_parts.push(CFmtPart::Literal("%".to_string()));
                                    fmt_parts.push(CFmtPart::Macro("PRId64"));
                                    args.push(expr);
                                }
                                IntKind::U8 | IntKind::U16 | IntKind::W8 | IntKind::W16 => {
                                    fmt_parts.push(CFmtPart::Literal("%".to_string()));
                                    fmt_parts.push(CFmtPart::Macro("PRIu32"));
                                    args.push(CExpr::IntCast {
                                        expr: Box::new(expr),
                                        to: IntKind::U32,
                                    });
                                }
                                IntKind::U32 | IntKind::W32 => {
                                    fmt_parts.push(CFmtPart::Literal("%".to_string()));
                                    fmt_parts.push(CFmtPart::Macro("PRIu32"));
                                    args.push(expr);
                                }
                                IntKind::U64 | IntKind::W64 => {
                                    fmt_parts.push(CFmtPart::Literal("%".to_string()));
                                    fmt_parts.push(CFmtPart::Macro("PRIu64"));
                                    args.push(expr);
                                }
                            }
                        }
                        MirType::Bool => {
                            fmt_parts.push(CFmtPart::Literal("%s".to_string()));
                            args.push(CExpr::Ternary {
                                cond: Box::new(expr),
                                then_expr: Box::new(CExpr::StringLit("true".to_string())),
                                else_expr: Box::new(CExpr::StringLit("false".to_string())),
                            });
                        }
                        MirType::String => {
                            fmt_parts.push(CFmtPart::Literal("%.*s".to_string()));
                            if let Operand::ConstString(lit) = operand {
                                args.push(CExpr::CastToCInt(Box::new(CExpr::IntLit(
                                    i128::try_from(lit.len()).unwrap_or(0),
                                    IntKind::Int,
                                ))));
                                args.push(CExpr::StringLit(lit.clone()));
                            } else {
                                let data_fn = self.ensure_str_data_helper();
                                args.push(CExpr::CastToCInt(Box::new(field_access(
                                    expr.clone(),
                                    "len",
                                ))));
                                args.push(CExpr::Call {
                                    callee: data_fn,
                                    args: vec![expr],
                                });
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        if trailing_newline {
            fmt_parts.push(CFmtPart::Literal("\n".to_string()));
        }
        (fmt_parts, args)
    }

    fn emit_check(&mut self, f: &MirFn, line: u32, fact: &CheckFact) -> CCheck {
        let file = self.mir.file_name.clone();
        match fact {
            CheckFact::ArithNoOverflow { op, kind, lhs, rhs } => {
                let (wop, helper) = match op {
                    BinaryOp::Add => (CWrapOp::Add, RuntimeHelper::CheckAdd(*kind)),
                    BinaryOp::Sub => (CWrapOp::Sub, RuntimeHelper::CheckSub(*kind)),
                    BinaryOp::Mul => (CWrapOp::Mul, RuntimeHelper::CheckMul(*kind)),
                    _ => unreachable!(),
                };
                self.helpers.insert(helper);
                CCheck::ArithOverflow {
                    op: wop,
                    kind: *kind,
                    lhs: self.emit_operand(f, lhs),
                    rhs: self.emit_operand(f, rhs),
                    file,
                    line,
                }
            }
            CheckFact::NegNoOverflow { kind, operand } => {
                self.helpers.insert(RuntimeHelper::CheckNeg(*kind));
                CCheck::NegOverflow {
                    kind: *kind,
                    expr: self.emit_operand(f, operand),
                    file,
                    line,
                }
            }
            CheckFact::DivNoOverflow { kind, lhs, rhs } => {
                self.helpers.insert(RuntimeHelper::CheckDivOverflow(*kind));
                CCheck::DivOverflow {
                    kind: *kind,
                    lhs: self.emit_operand(f, lhs),
                    rhs: self.emit_operand(f, rhs),
                    file,
                    line,
                }
            }
            CheckFact::ShlNoOverflow { kind, lhs, rhs } => {
                self.helpers.insert(RuntimeHelper::CheckShlOverflow(*kind));
                let rhs_unsigned64 = matches!(
                    operand_int_kind(f, rhs),
                    Some(IntKind::U64 | IntKind::W64)
                );
                CCheck::ShlOverflow {
                    kind: *kind,
                    lhs: self.emit_operand(f, lhs),
                    rhs: self.emit_operand(f, rhs),
                    rhs_unsigned64,
                    file,
                    line,
                }
            }
            CheckFact::NonZero {
                kind,
                divisor,
                is_rem,
            } => {
                self.helpers.insert(RuntimeHelper::CheckDivZero {
                    kind: *kind,
                    is_rem: *is_rem,
                });
                CCheck::DivZero {
                    kind: *kind,
                    divisor: self.emit_operand(f, divisor),
                    is_rem: *is_rem,
                    file,
                    line,
                }
            }
            CheckFact::ShiftInRange { kind, shift } => {
                self.helpers.insert(RuntimeHelper::CheckShiftRange(*kind));
                let shift_unsigned64 = matches!(
                    operand_int_kind(f, shift),
                    Some(IntKind::U64 | IntKind::W64)
                );
                CCheck::ShiftRange {
                    kind: *kind,
                    shift: self.emit_operand(f, shift),
                    shift_unsigned64,
                    file,
                    line,
                }
            }
            CheckFact::InBounds { index, len } => {
                self.helpers.insert(RuntimeHelper::CheckBounds);
                CCheck::Bounds {
                    index: self.emit_operand(f, index),
                    len: self.emit_operand(f, len),
                    file,
                    line,
                }
            }
            CheckFact::SliceInBounds {
                start,
                end,
                len,
                inclusive,
            } => {
                self.helpers.insert(RuntimeHelper::CheckSlice);
                CCheck::SliceBounds {
                    start: self.emit_operand(f, start),
                    end: self.emit_operand(f, end),
                    len: self.emit_operand(f, len),
                    inclusive: *inclusive,
                    file,
                    line,
                }
            }
            CheckFact::InIntRange { value, from, to } => {
                self.helpers.insert(RuntimeHelper::CheckConvert {
                    from: *from,
                    to: *to,
                });
                CCheck::ConvRange {
                    expr: self.emit_operand(f, value),
                    from: *from,
                    to: *to,
                    file,
                    line,
                }
            }
            CheckFact::Assert { cond, .. } => {
                self.helpers.insert(RuntimeHelper::CheckAssert);
                CCheck::Assert {
                    cond: self.emit_operand(f, cond),
                    file,
                    line,
                }
            }
            CheckFact::NotEqual { lhs, rhs } => {
                self.helpers.insert(RuntimeHelper::CheckBorrowDistinct);
                CCheck::BorrowDistinct {
                    lhs: self.emit_operand(f, lhs),
                    rhs: self.emit_operand(f, rhs),
                    file,
                    line,
                }
            }
            CheckFact::Panic { .. } => unreachable!("Panic handled directly in emit_stmt"),
        }
    }

    fn emit_local_base(&self, f: &MirFn, id: MirLocalId) -> CExpr {
        if let Some(&cap_idx) = self.cur_captures.get(&id) {
            return CExpr::Field {
                base: Box::new(CExpr::Ident("proto_e".to_string())),
                name: format!("cap_{cap_idx}"),
                via_ptr: true,
            };
        }
        CExpr::Ident(local_c_name(&f.locals[id.0]))
    }

    fn emit_place(&mut self, f: &MirFn, place: &Place) -> CExpr {
        let mut cur = match place.base {
            PlaceBase::Local(id) => self.emit_local_base(f, id),
            PlaceBase::Deref(id) => CExpr::Deref(Box::new(self.emit_local_base(f, id))),
            PlaceBase::Global(gid) => CExpr::Ident(self.global_c_names[gid.0].clone()),
        };

        for proj in &place.projections {
            match proj {
                Projection::Field {
                    struct_id,
                    field_idx,
                    ..
                } => {
                    let fname =
                        format!("f_{}", self.mir.structs[struct_id.0].fields[*field_idx].name);
                    cur = field_access(cur, &fname);
                }
                Projection::Index {
                    index, container, ..
                } => {
                    let idx_c = self.emit_operand(f, index);
                    let data_expr = match container {
                        IndexContainer::FixedArray(_)
                        | IndexContainer::View
                        | IndexContainer::List => field_access(cur, "data"),
                    };
                    cur = CExpr::Index {
                        arr: Box::new(data_expr),
                        index: Box::new(idx_c),
                    };
                }
                Projection::RefDeref { .. } => {
                    cur = CExpr::Field {
                        base: Box::new(cur),
                        name: "val".to_string(),
                        via_ptr: true,
                    };
                }
            }
        }

        cur
    }

    fn emit_operand(&mut self, f: &MirFn, op: &Operand) -> CExpr {
        match op {
            Operand::Copy(place) => self.emit_place(f, place),
            Operand::Move(place) => {
                let p_expr = self.emit_place(f, place);
                if self.mir.needs_drop(&place.ty) {
                    let move_fn = self.ensure_move_helper(&place.ty);
                    CExpr::Call {
                        callee: move_fn,
                        args: vec![CExpr::AddrOf(Box::new(p_expr))],
                    }
                } else {
                    p_expr
                }
            }
            Operand::ConstInt(v, k) => CExpr::IntLit(*v, *k),
            Operand::ConstBool(b) => CExpr::BoolLit(*b),
            Operand::ConstString(s) => {
                let init = self.str_lit_init(s);
                CExpr::CompoundLit {
                    ty: CType::Named("proto_rt_str".to_string()),
                    init: Box::new(init),
                }
            }
            Operand::ConstRef(cid) => {
                self.referenced_consts.insert(*cid);
                CExpr::Ident(self.const_c_names[cid.0].clone())
            }
            Operand::AddrOf(place) => {
                if place.projections.is_empty()
                    && let PlaceBase::Deref(id) = place.base
                {
                    // `&(*p)` simplifies directly to `p`.
                    return self.emit_local_base(f, id);
                }
                let p = self.emit_place(f, place);
                CExpr::AddrOf(Box::new(p))
            }
            Operand::FnRef(fid) => {
                let fn_ty = self.fn_type_of_mir_fn(*fid);
                let c_fn_ty = self.lower_type(&fn_ty);
                let thunk_name = self.ensure_fn_thunk(*fid);
                self.needs_stddef_h = true;
                CExpr::CompoundLit {
                    ty: c_fn_ty,
                    init: Box::new(CInit::StructFields(vec![
                        ("fn".to_string(), CInit::Expr(CExpr::Ident(thunk_name))),
                        ("env".to_string(), CInit::Expr(CExpr::Ident("NULL".to_string()))),
                        ("drop".to_string(), CInit::Expr(CExpr::Ident("NULL".to_string()))),
                    ])),
                }
            }
        }
    }

    fn emit_rvalue(&mut self, f: &MirFn, rv: &Rvalue, dest_ty: &MirType, line: u32) -> CExpr {
        match rv {
            Rvalue::Use(op) => self.emit_operand(f, op),
            Rvalue::Unary { op, operand, ty } => {
                let inner = self.emit_operand(f, operand);
                match op {
                    UnaryOp::Not => CExpr::BoolNot(Box::new(inner)),
                    UnaryOp::BitNot => CExpr::BitNot {
                        expr: Box::new(inner),
                        kind: ty.as_int().unwrap_or(IntKind::Int),
                    },
                    UnaryOp::Neg => CExpr::WrapNeg {
                        kind: ty.as_int().unwrap_or(IntKind::Int),
                        expr: Box::new(inner),
                    },
                }
            }
            Rvalue::Binary {
                op,
                lhs,
                rhs,
                operand_ty,
                result_ty,
            } => {
                let lhs_c = self.emit_operand(f, lhs);
                let rhs_c = self.emit_operand(f, rhs);
                match op {
                    BinaryOp::Eq | BinaryOp::NotEq => {
                        let negate = *op == BinaryOp::NotEq;
                        let eq_expr = self.emit_value_eq(operand_ty, lhs_c, rhs_c);
                        if negate {
                            match eq_expr {
                                CExpr::Cmp {
                                    op: CCmpOp::Eq,
                                    lhs,
                                    rhs,
                                } => CExpr::Cmp {
                                    op: CCmpOp::NotEq,
                                    lhs,
                                    rhs,
                                },
                                other => CExpr::BoolNot(Box::new(other)),
                            }
                        } else {
                            eq_expr
                        }
                    }
                    BinaryOp::Lt | BinaryOp::LtEq | BinaryOp::Gt | BinaryOp::GtEq => {
                        let cmp = match op {
                            BinaryOp::Lt => CCmpOp::Lt,
                            BinaryOp::LtEq => CCmpOp::LtEq,
                            BinaryOp::Gt => CCmpOp::Gt,
                            BinaryOp::GtEq => CCmpOp::GtEq,
                            _ => unreachable!(),
                        };
                        CExpr::Cmp {
                            op: cmp,
                            lhs: Box::new(lhs_c),
                            rhs: Box::new(rhs_c),
                        }
                    }
                    BinaryOp::BitAnd | BinaryOp::BitOr | BinaryOp::BitXor => {
                        let bop = match op {
                            BinaryOp::BitAnd => CBitOp::And,
                            BinaryOp::BitOr => CBitOp::Or,
                            BinaryOp::BitXor => CBitOp::Xor,
                            _ => unreachable!(),
                        };
                        CExpr::Bitwise {
                            op: bop,
                            lhs: Box::new(lhs_c),
                            rhs: Box::new(rhs_c),
                            kind: result_ty.as_int().unwrap_or(IntKind::Int),
                        }
                    }
                    BinaryOp::Shl | BinaryOp::Shr => {
                        let k = result_ty.as_int().unwrap_or(IntKind::Int);
                        let sop = if *op == BinaryOp::Shl {
                            CShiftOp::Shl
                        } else {
                            CShiftOp::Shr
                        };
                        CExpr::Shift {
                            op: sop,
                            kind: k,
                            lhs: Box::new(lhs_c),
                            rhs: Box::new(rhs_c),
                        }
                    }
                    BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul => {
                        let k = result_ty.as_int().unwrap_or(IntKind::Int);
                        let wop = match op {
                            BinaryOp::Add => CWrapOp::Add,
                            BinaryOp::Sub => CWrapOp::Sub,
                            BinaryOp::Mul => CWrapOp::Mul,
                            _ => unreachable!(),
                        };
                        CExpr::WrapArith {
                            op: wop,
                            kind: k,
                            lhs: Box::new(lhs_c),
                            rhs: Box::new(rhs_c),
                        }
                    }
                    BinaryOp::Div | BinaryOp::Rem => {
                        let k = result_ty.as_int().unwrap_or(IntKind::Int);
                        let dop = if *op == BinaryOp::Div {
                            CDivOp::Div
                        } else {
                            CDivOp::Rem
                        };
                        CExpr::DivRem {
                            op: dop,
                            kind: k,
                            lhs: Box::new(lhs_c),
                            rhs: Box::new(rhs_c),
                        }
                    }
                    BinaryOp::And | BinaryOp::Or => CExpr::BoolLit(false),
                }
            }
            Rvalue::Widen { operand, to, .. } => {
                let inner = self.emit_operand(f, operand);
                CExpr::IntCast {
                    expr: Box::new(inner),
                    to: *to,
                }
            }
            Rvalue::Convert { operand, from, to } => {
                let inner = self.emit_operand(f, operand);
                if from == to {
                    inner
                } else {
                    CExpr::IntCast {
                        expr: Box::new(inner),
                        to: *to,
                    }
                }
            }
            Rvalue::ArrayToView { place, len, .. } => {
                let view_ty = self.lower_type(dest_ty);
                let arr_expr = self.emit_place(f, place);
                let data_field = field_access(arr_expr, "data");
                let data_init = if *len == 0 {
                    self.needs_stddef_h = true;
                    CInit::Expr(CExpr::Ident("NULL".to_string()))
                } else {
                    CInit::Expr(data_field)
                };
                CExpr::CompoundLit {
                    ty: view_ty,
                    init: Box::new(CInit::StructFields(vec![
                        ("data".to_string(), data_init),
                        (
                            "len".to_string(),
                            CInit::Expr(CExpr::IntLit(
                                i128::try_from(*len).unwrap_or(0),
                                IntKind::Int,
                            )),
                        ),
                    ])),
                }
            }
            Rvalue::ListToView { place, .. } => {
                let view_ty = self.lower_type(dest_ty);
                let list_expr = self.emit_place(f, place);
                CExpr::CompoundLit {
                    ty: view_ty,
                    init: Box::new(CInit::StructFields(vec![
                        ("data".to_string(), CInit::Expr(field_access(list_expr.clone(), "data"))),
                        ("len".to_string(), CInit::Expr(field_access(list_expr, "len"))),
                    ])),
                }
            }
            Rvalue::ListZero { .. } => {
                let list_ty = self.lower_type(dest_ty);
                self.needs_stddef_h = true;
                CExpr::CompoundLit {
                    ty: list_ty,
                    init: Box::new(CInit::StructFields(vec![
                        ("data".to_string(), CInit::Expr(CExpr::Ident("NULL".to_string()))),
                        ("len".to_string(), CInit::Expr(CExpr::IntLit(0, IntKind::Int))),
                        ("cap".to_string(), CInit::Expr(CExpr::IntLit(0, IntKind::Int))),
                    ])),
                }
            }
            Rvalue::ListPop { place, elem_ty } => {
                let helper = self.ensure_list_pop_helper(elem_ty);
                let p_expr = self.emit_place(f, place);
                CExpr::Call {
                    callee: helper,
                    args: vec![CExpr::AddrOf(Box::new(p_expr))],
                }
            }
            Rvalue::ListClone { place, elem_ty } => {
                let list_ty = MirType::List {
                    elem: Box::new(elem_ty.clone()),
                };
                let helper = self.ensure_clone_helper(&list_ty);
                let p_expr = self.emit_place(f, place);
                CExpr::Call {
                    callee: helper,
                    args: vec![
                        p_expr,
                        CExpr::StringLit(self.mir.file_name.clone()),
                        CExpr::IntLit(i128::from(line), IntKind::I32),
                    ],
                }
            }
            Rvalue::ListTryClone {
                place,
                elem_ty,
                err_enum,
            } => {
                let helper = self.ensure_list_try_clone_helper(elem_ty, *err_enum);
                let p_expr = self.emit_place(f, place);
                CExpr::Call {
                    callee: helper,
                    args: vec![p_expr],
                }
            }
            Rvalue::ListTryPush {
                place,
                elem_ty,
                value,
                err_enum,
            } => {
                let helper = self.ensure_list_try_push_helper(elem_ty, *err_enum);
                let p_expr = self.emit_place(f, place);
                let v_expr = self.emit_operand(f, value);
                CExpr::Call {
                    callee: helper,
                    args: vec![CExpr::AddrOf(Box::new(p_expr)), v_expr],
                }
            }
            Rvalue::ListTryReserve {
                place,
                elem_ty,
                cap,
                err_enum,
            } => {
                let helper = self.ensure_list_try_reserve_helper(elem_ty, *err_enum);
                let p_expr = self.emit_place(f, place);
                let cap_expr = self.emit_operand(f, cap);
                CExpr::Call {
                    callee: helper,
                    args: vec![
                        CExpr::AddrOf(Box::new(p_expr)),
                        cap_expr,
                        CExpr::StringLit(self.mir.file_name.clone()),
                        CExpr::IntLit(i128::from(line), IntKind::I32),
                    ],
                }
            }
            Rvalue::RefNew { inner_ty, value } => {
                let helper = self.ensure_ref_new_helper(inner_ty);
                let v_expr = self.emit_operand(f, value);
                CExpr::Call {
                    callee: helper,
                    args: vec![
                        v_expr,
                        CExpr::StringLit(self.mir.file_name.clone()),
                        CExpr::IntLit(i128::from(line), IntKind::I32),
                    ],
                }
            }
            Rvalue::RefClone { place, inner_ty } => {
                let helper = self.ensure_ref_clone_helper(inner_ty);
                let p_expr = self.emit_place(f, place);
                CExpr::Call {
                    callee: helper,
                    args: vec![p_expr],
                }
            }
            Rvalue::RefGet { place, .. } => {
                let p_expr = self.emit_place(f, place);
                CExpr::Field {
                    base: Box::new(p_expr),
                    name: "val".to_string(),
                    via_ptr: true,
                }
            }
            Rvalue::RefSame { lhs, rhs, .. } => {
                let l_c = self.emit_operand(f, lhs);
                let r_c = self.emit_operand(f, rhs);
                CExpr::Cmp {
                    op: CCmpOp::Eq,
                    lhs: Box::new(l_c),
                    rhs: Box::new(r_c),
                }
            }
            Rvalue::WeakNew { place, inner_ty } | Rvalue::WeakClone { place, inner_ty } => {
                let helper = self.ensure_weak_inc_helper(inner_ty);
                let p_expr = self.emit_place(f, place);
                CExpr::Call {
                    callee: helper,
                    args: vec![p_expr],
                }
            }
            Rvalue::WeakUpgrade { place, inner_ty } => {
                let helper = self.ensure_weak_upgrade_helper(inner_ty);
                let p_expr = self.emit_place(f, place);
                CExpr::Call {
                    callee: helper,
                    args: vec![p_expr],
                }
            }
            Rvalue::AtomicNew { value, .. } | Rvalue::LockNew { value, .. } => {
                let c_ty = self.lower_type(dest_ty);
                let v_expr = self.emit_operand(f, value);
                CExpr::CompoundLit {
                    ty: c_ty,
                    init: Box::new(CInit::StructFields(vec![(
                        "val".to_string(),
                        CInit::Expr(v_expr),
                    )])),
                }
            }
            Rvalue::AtomicLoad { place, .. } | Rvalue::LockGet { place, .. } => {
                let p_expr = self.emit_place(f, place);
                field_access(p_expr, "val")
            }
            Rvalue::AtomicAdd {
                place,
                inner_ty,
                delta,
            } => {
                let kind = inner_ty.as_int().unwrap_or(IntKind::Int);
                let helper = self.ensure_atomic_add_helper(kind);
                let p_expr = self.emit_place(f, place);
                let d_expr = self.emit_operand(f, delta);
                let mut args = vec![CExpr::AddrOf(Box::new(p_expr)), d_expr];
                if !kind.is_wrapping() {
                    args.push(CExpr::StringLit(self.mir.file_name.clone()));
                    args.push(CExpr::IntLit(i128::from(line), IntKind::I32));
                }
                CExpr::Call {
                    callee: helper,
                    args,
                }
            }
            Rvalue::LockReplace {
                place,
                inner_ty,
                value,
            } => {
                let helper = self.ensure_lock_replace_helper(inner_ty);
                let p_expr = self.emit_place(f, place);
                let v_expr = self.emit_operand(f, value);
                CExpr::Call {
                    callee: helper,
                    args: vec![CExpr::AddrOf(Box::new(p_expr)), v_expr],
                }
            }
            Rvalue::MakeClosure {
                fn_id,
                captures,
                fn_ty,
                ..
            } => {
                let c_fn_ty = self.lower_type(fn_ty);
                if captures.is_empty() {
                    self.needs_stddef_h = true;
                    CExpr::CompoundLit {
                        ty: c_fn_ty,
                        init: Box::new(CInit::StructFields(vec![
                            (
                                "fn".to_string(),
                                CInit::Expr(CExpr::Ident(self.fn_c_names[fn_id.0].clone())),
                            ),
                            ("env".to_string(), CInit::Expr(CExpr::Ident("NULL".to_string()))),
                            ("drop".to_string(), CInit::Expr(CExpr::Ident("NULL".to_string()))),
                        ])),
                    }
                } else {
                    let mk_fn = self.ensure_closure_maker(*fn_id, fn_ty);
                    let mut args: Vec<CExpr> = captures
                        .iter()
                        .map(|c| self.emit_operand(f, &c.operand))
                        .collect();
                    args.push(CExpr::StringLit(self.mir.file_name.clone()));
                    args.push(CExpr::IntLit(i128::from(line), IntKind::I32));
                    CExpr::Call {
                        callee: mk_fn,
                        args,
                    }
                }
            }
            Rvalue::Slice {
                place,
                container,
                start,
                end,
                inclusive,
                ..
            } => {
                let view_ty = self.lower_type(dest_ty);
                self.needs_stddef_h = true;
                let data_ptr = match container {
                    IndexContainer::FixedArray(0) => CExpr::Ident("NULL".to_string()),
                    IndexContainer::FixedArray(_)
                    | IndexContainer::View
                    | IndexContainer::List => {
                        let base_expr = self.emit_place(f, place);
                        field_access(base_expr, "data")
                    }
                };

                let start_c = self.emit_operand(f, start);
                let end_c = self.emit_operand(f, end);

                CExpr::SliceConstruct {
                    view_ty,
                    data_ptr: Box::new(data_ptr),
                    start: Box::new(start_c),
                    end: Box::new(end_c),
                    inclusive: *inclusive,
                }
            }
            Rvalue::Len { place, container } => match container {
                LenContainer::FixedArray(len) => {
                    CExpr::IntLit(i128::try_from(*len).unwrap_or(0), IntKind::Int)
                }
                LenContainer::View | LenContainer::List | LenContainer::String => {
                    let v = self.emit_place(f, place);
                    field_access(v, "len")
                }
            },
            Rvalue::ArrayLit { elems, .. } => {
                let arr_ty = self.lower_type(dest_ty);
                let init = if elems.is_empty() {
                    CInit::Zero
                } else {
                    let elem_inits = elems
                        .iter()
                        .map(|e| CInit::Expr(self.emit_operand(f, e)))
                        .collect();
                    CInit::StructFields(vec![("data".to_string(), CInit::ArrayElems(elem_inits))])
                };
                CExpr::CompoundLit {
                    ty: arr_ty,
                    init: Box::new(init),
                }
            }
            Rvalue::ArrayZero { .. } => {
                let arr_ty = self.lower_type(dest_ty);
                CExpr::CompoundLit {
                    ty: arr_ty,
                    init: Box::new(CInit::Zero),
                }
            }
            Rvalue::StructLit { struct_id, fields } => {
                let struct_ty = self.lower_type(dest_ty);
                let init = if fields.is_empty() {
                    CInit::Zero
                } else {
                    let sdef = &self.mir.structs[struct_id.0];
                    let inits = fields
                        .iter()
                        .map(|(idx, op)| {
                            let fname = format!("f_{}", sdef.fields[*idx].name);
                            (fname, CInit::Expr(self.emit_operand(f, op)))
                        })
                        .collect();
                    CInit::StructFields(inits)
                };
                CExpr::CompoundLit {
                    ty: struct_ty,
                    init: Box::new(init),
                }
            }
            Rvalue::EnumLit {
                enum_id,
                variant_idx,
                args,
            } => {
                let enum_ty = self.lower_type(dest_ty);
                let mut fields = vec![(
                    "tag".to_string(),
                    CInit::Expr(CExpr::IntLit(
                        i128::try_from(*variant_idx).unwrap_or(0),
                        IntKind::Int,
                    )),
                )];
                if !args.is_empty() {
                    let vdef = &self.mir.enums[enum_id.0].variants[*variant_idx];
                    let v_fields: Vec<(String, CInit)> = args
                        .iter()
                        .enumerate()
                        .map(|(i, a)| {
                            (
                                format!("f_{}", vdef.fields[i].name),
                                CInit::Expr(self.emit_operand(f, a)),
                            )
                        })
                        .collect();
                    fields.push((
                        "data".to_string(),
                        CInit::StructFields(vec![(
                            format!("v_{variant_idx}"),
                            CInit::StructFields(v_fields),
                        )]),
                    ));
                }
                CExpr::CompoundLit {
                    ty: enum_ty,
                    init: Box::new(CInit::StructFields(fields)),
                }
            }
            Rvalue::OptionSome(val) => {
                let opt_ty = self.lower_type(dest_ty);
                let val_c = self.emit_operand(f, val);
                CExpr::CompoundLit {
                    ty: opt_ty,
                    init: Box::new(CInit::StructFields(vec![
                        ("tag".to_string(), CInit::Expr(CExpr::IntLit(1, IntKind::Int))),
                        (
                            "data".to_string(),
                            CInit::StructFields(vec![(
                                "some".to_string(),
                                CInit::StructFields(vec![("f_0".to_string(), CInit::Expr(val_c))]),
                            )]),
                        ),
                    ])),
                }
            }
            Rvalue::OptionNone => {
                let opt_ty = self.lower_type(dest_ty);
                CExpr::CompoundLit {
                    ty: opt_ty,
                    init: Box::new(CInit::StructFields(vec![(
                        "tag".to_string(),
                        CInit::Expr(CExpr::IntLit(0, IntKind::Int)),
                    )])),
                }
            }
            Rvalue::ResultOk(opt_val) => {
                let res_ty = self.lower_type(dest_ty);
                let mut fields = vec![(
                    "tag".to_string(),
                    CInit::Expr(CExpr::IntLit(0, IntKind::Int)),
                )];
                if let Some(val) = opt_val {
                    let val_c = self.emit_operand(f, val);
                    fields.push((
                        "data".to_string(),
                        CInit::StructFields(vec![(
                            "ok".to_string(),
                            CInit::StructFields(vec![("f_0".to_string(), CInit::Expr(val_c))]),
                        )]),
                    ));
                }
                CExpr::CompoundLit {
                    ty: res_ty,
                    init: Box::new(CInit::StructFields(fields)),
                }
            }
            Rvalue::ResultErr(val) => {
                let res_ty = self.lower_type(dest_ty);
                let val_c = self.emit_operand(f, val);
                CExpr::CompoundLit {
                    ty: res_ty,
                    init: Box::new(CInit::StructFields(vec![
                        ("tag".to_string(), CInit::Expr(CExpr::IntLit(1, IntKind::Int))),
                        (
                            "data".to_string(),
                            CInit::StructFields(vec![(
                                "err".to_string(),
                                CInit::StructFields(vec![("f_0".to_string(), CInit::Expr(val_c))]),
                            )]),
                        ),
                    ])),
                }
            }
            Rvalue::ReadTag(place) => {
                let base = self.emit_place(f, place);
                field_access(base, "tag")
            }
            Rvalue::ReadPayload {
                place,
                kind,
                field_idx,
                move_out,
            } => {
                let base = self.emit_place(f, place);
                let data = field_access(base, "data");
                let payload_expr = match kind {
                    PayloadKind::Enum {
                        enum_id,
                        variant_idx,
                    } => {
                        let v_member = field_access(data, &format!("v_{variant_idx}"));
                        let fname = format!(
                            "f_{}",
                            self.mir.enums[enum_id.0].variants[*variant_idx].fields[*field_idx]
                                .name
                        );
                        field_access(v_member, &fname)
                    }
                    PayloadKind::OptionSome => {
                        let v_member = field_access(data, "some");
                        field_access(v_member, "f_0")
                    }
                    PayloadKind::ResultOk => {
                        let v_member = field_access(data, "ok");
                        field_access(v_member, "f_0")
                    }
                    PayloadKind::ResultErr => {
                        let v_member = field_access(data, "err");
                        field_access(v_member, "f_0")
                    }
                };
                if *move_out && self.mir.needs_drop(dest_ty) {
                    let move_fn = self.ensure_move_helper(dest_ty);
                    CExpr::Call {
                        callee: move_fn,
                        args: vec![CExpr::AddrOf(Box::new(payload_expr))],
                    }
                } else {
                    payload_expr
                }
            }
            Rvalue::AddrOfPayload {
                place,
                kind,
                field_idx,
            } => {
                let base = self.emit_place(f, place);
                let data = field_access(base, "data");
                let payload_expr = match kind {
                    PayloadKind::Enum {
                        enum_id,
                        variant_idx,
                    } => {
                        let v_member = field_access(data, &format!("v_{variant_idx}"));
                        let fname = format!(
                            "f_{}",
                            self.mir.enums[enum_id.0].variants[*variant_idx].fields[*field_idx]
                                .name
                        );
                        field_access(v_member, &fname)
                    }
                    PayloadKind::OptionSome => {
                        let v_member = field_access(data, "some");
                        field_access(v_member, "f_0")
                    }
                    PayloadKind::ResultOk => {
                        let v_member = field_access(data, "ok");
                        field_access(v_member, "f_0")
                    }
                    PayloadKind::ResultErr => {
                        let v_member = field_access(data, "err");
                        field_access(v_member, "f_0")
                    }
                };
                CExpr::AddrOf(Box::new(payload_expr))
            }
        }
    }

    // -------------------------------------------------------------------------
    // Move, Drop, Clone, List, Ref/Weak, Lock/Atomic, and Closure Helpers
    // -------------------------------------------------------------------------

    fn ensure_move_helper(&mut self, ty: &MirType) -> String {
        let fn_name = format!("proto_rt_move_{}", self.type_mangle(ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let c_ty = self.lower_type(ty);
        if matches!(c_ty, CType::ConstCharPtr | CType::VoidPtr | CType::Ptr(_)) {
            self.needs_stddef_h = true;
        }
        let p_deref = CExpr::Deref(Box::new(CExpr::Ident("p".to_string())));
        let zero_expr = zero_expr_for_type(&c_ty);
        let body = vec![
            CStmt::VarDecl {
                name: "v".to_string(),
                ty: c_ty.clone(),
                init: CInit::Expr(p_deref.clone()),
            },
            CStmt::Assign {
                lhs: p_deref,
                rhs: zero_expr,
            },
            CStmt::Return(Some(CExpr::Ident("v".to_string()))),
        ];
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: vec![("p".to_string(), CType::Ptr(Box::new(c_ty.clone())))],
            ret: c_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_drop_helper(&mut self, ty: &MirType) -> String {
        let fn_name = format!("proto_rt_drop_{}", self.type_mangle(ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let c_ty = self.lower_type(ty);
        let p_id = CExpr::Ident("p".to_string());
        let mut locals = Vec::new();
        let mut unused_params = Vec::new();
        let mut body = Vec::new();

        match ty {
            MirType::List { elem } => {
                self.needs_free_fn = true;
                self.needs_stddef_h = true;
                let data_expr = field_access_ptr(p_id.clone(), "data");
                let len_expr = field_access_ptr(p_id.clone(), "len");
                let cap_expr = field_access_ptr(p_id, "cap");
                let mut then_body = Vec::new();
                if self.mir.needs_drop(elem) {
                    let elem_drop = self.ensure_drop_helper(elem);
                    then_body.push(CStmt::VarDecl {
                        name: "i".to_string(),
                        ty: CType::Int(IntKind::Int),
                        init: CInit::Expr(len_expr.clone()),
                    });
                    let i_id = CExpr::Ident("i".to_string());
                    then_body.push(CStmt::While {
                        cond: CExpr::Cmp {
                            op: CCmpOp::Gt,
                            lhs: Box::new(i_id.clone()),
                            rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
                        },
                        body: vec![
                            CStmt::Assign {
                                lhs: i_id.clone(),
                                rhs: CExpr::WrapArith {
                                    op: CWrapOp::Sub,
                                    kind: IntKind::Int,
                                    lhs: Box::new(i_id.clone()),
                                    rhs: Box::new(CExpr::IntLit(1, IntKind::Int)),
                                },
                            },
                            CStmt::Expr(CExpr::Call {
                                callee: elem_drop,
                                args: vec![CExpr::AddrOf(Box::new(CExpr::Index {
                                    arr: Box::new(data_expr.clone()),
                                    index: Box::new(i_id),
                                }))],
                            }),
                        ],
                    });
                }
                then_body.push(CStmt::Expr(CExpr::Call {
                    callee: "proto_rt_free".to_string(),
                    args: vec![data_expr.clone()],
                }));
                then_body.push(CStmt::Assign {
                    lhs: data_expr.clone(),
                    rhs: CExpr::Ident("NULL".to_string()),
                });
                then_body.push(CStmt::Assign {
                    lhs: len_expr,
                    rhs: CExpr::IntLit(0, IntKind::Int),
                });
                then_body.push(CStmt::Assign {
                    lhs: cap_expr,
                    rhs: CExpr::IntLit(0, IntKind::Int),
                });
                body.push(CStmt::If {
                    cond: CExpr::Cmp {
                        op: CCmpOp::NotEq,
                        lhs: Box::new(data_expr),
                        rhs: Box::new(CExpr::Ident("NULL".to_string())),
                    },
                    then_body,
                    else_body: Vec::new(),
                });
            }
            MirType::Ref { inner } => {
                self.needs_free_fn = true;
                self.needs_stddef_h = true;
                let rc_id = CExpr::Ident("rc".to_string());
                body.push(CStmt::VarDecl {
                    name: "rc".to_string(),
                    ty: c_ty.clone(),
                    init: CInit::Expr(CExpr::Deref(Box::new(p_id.clone()))),
                });
                let mut zero_strong_body = Vec::new();
                if self.mir.needs_drop(inner) {
                    let inner_drop = self.ensure_drop_helper(inner);
                    zero_strong_body.push(CStmt::Expr(CExpr::Call {
                        callee: inner_drop,
                        args: vec![CExpr::AddrOf(Box::new(field_access_ptr(
                            rc_id.clone(),
                            "val",
                        )))],
                    }));
                }
                let weak_f = field_access_ptr(rc_id.clone(), "weak");
                zero_strong_body.push(CStmt::Assign {
                    lhs: weak_f.clone(),
                    rhs: CExpr::WrapArith {
                        op: CWrapOp::Sub,
                        kind: IntKind::I64,
                        lhs: Box::new(weak_f.clone()),
                        rhs: Box::new(CExpr::IntLit(1, IntKind::I64)),
                    },
                });
                zero_strong_body.push(CStmt::If {
                    cond: CExpr::Cmp {
                        op: CCmpOp::Eq,
                        lhs: Box::new(weak_f),
                        rhs: Box::new(CExpr::IntLit(0, IntKind::I64)),
                    },
                    then_body: vec![CStmt::Expr(CExpr::Call {
                        callee: "proto_rt_free".to_string(),
                        args: vec![rc_id.clone()],
                    })],
                    else_body: Vec::new(),
                });

                let strong_f = field_access_ptr(rc_id.clone(), "strong");
                let then_body = vec![
                    CStmt::Assign {
                        lhs: CExpr::Deref(Box::new(p_id)),
                        rhs: CExpr::Ident("NULL".to_string()),
                    },
                    CStmt::Assign {
                        lhs: strong_f.clone(),
                        rhs: CExpr::WrapArith {
                            op: CWrapOp::Sub,
                            kind: IntKind::I64,
                            lhs: Box::new(strong_f.clone()),
                            rhs: Box::new(CExpr::IntLit(1, IntKind::I64)),
                        },
                    },
                    CStmt::If {
                        cond: CExpr::Cmp {
                            op: CCmpOp::Eq,
                            lhs: Box::new(strong_f),
                            rhs: Box::new(CExpr::IntLit(0, IntKind::I64)),
                        },
                        then_body: zero_strong_body,
                        else_body: Vec::new(),
                    },
                ];
                body.push(CStmt::If {
                    cond: CExpr::Cmp {
                        op: CCmpOp::NotEq,
                        lhs: Box::new(rc_id),
                        rhs: Box::new(CExpr::Ident("NULL".to_string())),
                    },
                    then_body,
                    else_body: Vec::new(),
                });
            }
            MirType::Weak { .. } => {
                self.needs_free_fn = true;
                self.needs_stddef_h = true;
                let rc_id = CExpr::Ident("rc".to_string());
                body.push(CStmt::VarDecl {
                    name: "rc".to_string(),
                    ty: c_ty.clone(),
                    init: CInit::Expr(CExpr::Deref(Box::new(p_id.clone()))),
                });
                let weak_f = field_access_ptr(rc_id.clone(), "weak");
                let then_body = vec![
                    CStmt::Assign {
                        lhs: CExpr::Deref(Box::new(p_id)),
                        rhs: CExpr::Ident("NULL".to_string()),
                    },
                    CStmt::Assign {
                        lhs: weak_f.clone(),
                        rhs: CExpr::WrapArith {
                            op: CWrapOp::Sub,
                            kind: IntKind::I64,
                            lhs: Box::new(weak_f.clone()),
                            rhs: Box::new(CExpr::IntLit(1, IntKind::I64)),
                        },
                    },
                    CStmt::If {
                        cond: CExpr::Cmp {
                            op: CCmpOp::Eq,
                            lhs: Box::new(weak_f),
                            rhs: Box::new(CExpr::IntLit(0, IntKind::I64)),
                        },
                        then_body: vec![CStmt::Expr(CExpr::Call {
                            callee: "proto_rt_free".to_string(),
                            args: vec![rc_id.clone()],
                        })],
                        else_body: Vec::new(),
                    },
                ];
                body.push(CStmt::If {
                    cond: CExpr::Cmp {
                        op: CCmpOp::NotEq,
                        lhs: Box::new(rc_id),
                        rhs: Box::new(CExpr::Ident("NULL".to_string())),
                    },
                    then_body,
                    else_body: Vec::new(),
                });
            }
            MirType::Fn { .. } => {
                self.needs_stddef_h = true;
                let drop_f = field_access_ptr(p_id.clone(), "drop");
                let env_f = field_access_ptr(p_id.clone(), "env");
                let fn_f = field_access_ptr(p_id, "fn");
                let then_body = vec![
                    CStmt::VarDecl {
                        name: "d".to_string(),
                        ty: CType::DropFnPtr,
                        init: CInit::Expr(drop_f.clone()),
                    },
                    CStmt::VarDecl {
                        name: "e".to_string(),
                        ty: CType::VoidPtr,
                        init: CInit::Expr(env_f.clone()),
                    },
                    CStmt::Assign {
                        lhs: drop_f.clone(),
                        rhs: CExpr::Ident("NULL".to_string()),
                    },
                    CStmt::Assign {
                        lhs: env_f.clone(),
                        rhs: CExpr::Ident("NULL".to_string()),
                    },
                    CStmt::Assign {
                        lhs: fn_f.clone(),
                        rhs: CExpr::Ident("NULL".to_string()),
                    },
                    CStmt::Expr(CExpr::CallIndirect {
                        fn_expr: Box::new(CExpr::Ident("d".to_string())),
                        args: vec![CExpr::Ident("e".to_string())],
                    }),
                ];
                let else_body = vec![
                    CStmt::Assign {
                        lhs: fn_f,
                        rhs: CExpr::Ident("NULL".to_string()),
                    },
                    CStmt::Assign {
                        lhs: env_f.clone(),
                        rhs: CExpr::Ident("NULL".to_string()),
                    },
                    CStmt::Assign {
                        lhs: drop_f.clone(),
                        rhs: CExpr::Ident("NULL".to_string()),
                    },
                ];
                body.push(CStmt::If {
                    cond: CExpr::LogicalAnd(
                        Box::new(CExpr::Cmp {
                            op: CCmpOp::NotEq,
                            lhs: Box::new(drop_f),
                            rhs: Box::new(CExpr::Ident("NULL".to_string())),
                        }),
                        Box::new(CExpr::Cmp {
                            op: CCmpOp::NotEq,
                            lhs: Box::new(env_f),
                            rhs: Box::new(CExpr::Ident("NULL".to_string())),
                        }),
                    ),
                    then_body,
                    else_body,
                });
            }
            MirType::Lock { inner } => {
                if self.mir.needs_drop(inner) {
                    let inner_drop = self.ensure_drop_helper(inner);
                    body.push(CStmt::Expr(CExpr::Call {
                        callee: inner_drop,
                        args: vec![CExpr::AddrOf(Box::new(field_access_ptr(p_id, "val")))],
                    }));
                } else {
                    unused_params.push("p".to_string());
                }
            }
            MirType::Struct(sid) => {
                let fields: Vec<(String, MirType)> = self.mir.structs[sid.0]
                    .fields
                    .iter()
                    .map(|f| (format!("f_{}", f.name), f.ty.clone()))
                    .collect();
                for (fname, fty) in fields.iter().rev() {
                    if self.mir.needs_drop(fty) {
                        let fdrop = self.ensure_drop_helper(fty);
                        body.push(CStmt::Expr(CExpr::Call {
                            callee: fdrop,
                            args: vec![CExpr::AddrOf(Box::new(field_access_ptr(
                                p_id.clone(),
                                fname,
                            )))],
                        }));
                    }
                }
                if body.is_empty() {
                    unused_params.push("p".to_string());
                }
            }
            MirType::Enum(eid) => {
                let variants: Vec<(usize, Vec<(String, MirType)>)> = self.mir.enums[eid.0]
                    .variants
                    .iter()
                    .enumerate()
                    .map(|(idx, v)| {
                        (
                            idx,
                            v.fields
                                .iter()
                                .map(|f| (format!("f_{}", f.name), f.ty.clone()))
                                .collect(),
                        )
                    })
                    .collect();
                let mut any_drop = false;
                let tag_expr = field_access_ptr(p_id.clone(), "tag");
                let data_expr = field_access_ptr(p_id.clone(), "data");
                for (v_idx, vfields) in &variants {
                    let mut v_stmts = Vec::new();
                    let v_mem = field_access(data_expr.clone(), &format!("v_{v_idx}"));
                    for (fname, fty) in vfields.iter().rev() {
                        if self.mir.needs_drop(fty) {
                            any_drop = true;
                            let fdrop = self.ensure_drop_helper(fty);
                            v_stmts.push(CStmt::Expr(CExpr::Call {
                                callee: fdrop,
                                args: vec![CExpr::AddrOf(Box::new(field_access(
                                    v_mem.clone(),
                                    fname,
                                )))],
                            }));
                        }
                    }
                    if !v_stmts.is_empty() {
                        body.push(CStmt::If {
                            cond: CExpr::Cmp {
                                op: CCmpOp::Eq,
                                lhs: Box::new(tag_expr.clone()),
                                rhs: Box::new(CExpr::IntLit(
                                    i128::try_from(*v_idx).unwrap_or(0),
                                    IntKind::I32,
                                )),
                            },
                            then_body: v_stmts,
                            else_body: Vec::new(),
                        });
                    }
                }
                if any_drop {
                    body.push(CStmt::Assign {
                        lhs: CExpr::Deref(Box::new(p_id)),
                        rhs: zero_expr_for_type(&c_ty),
                    });
                } else {
                    unused_params.push("p".to_string());
                }
            }
            MirType::Option(inner) => {
                if self.mir.needs_drop(inner) {
                    let inner_drop = self.ensure_drop_helper(inner);
                    let tag_expr = field_access_ptr(p_id.clone(), "tag");
                    let some_val = field_access(
                        field_access(field_access_ptr(p_id, "data"), "some"),
                        "f_0",
                    );
                    body.push(CStmt::If {
                        cond: CExpr::Cmp {
                            op: CCmpOp::Eq,
                            lhs: Box::new(tag_expr.clone()),
                            rhs: Box::new(CExpr::IntLit(1, IntKind::I32)),
                        },
                        then_body: vec![
                            CStmt::Expr(CExpr::Call {
                                callee: inner_drop,
                                args: vec![CExpr::AddrOf(Box::new(some_val))],
                            }),
                            CStmt::Assign {
                                lhs: tag_expr,
                                rhs: CExpr::IntLit(0, IntKind::I32),
                            },
                        ],
                        else_body: Vec::new(),
                    });
                } else {
                    unused_params.push("p".to_string());
                }
            }
            MirType::Result { ok, err } => {
                let ok_drop = self.mir.needs_drop(ok);
                let err_drop = self.mir.needs_drop(err);
                if ok_drop || err_drop {
                    let tag_expr = field_access_ptr(p_id.clone(), "tag");
                    let data_expr = field_access_ptr(p_id.clone(), "data");
                    let then_body = if ok_drop {
                        let d = self.ensure_drop_helper(ok);
                        let ok_val = field_access(field_access(data_expr.clone(), "ok"), "f_0");
                        vec![CStmt::Expr(CExpr::Call {
                            callee: d,
                            args: vec![CExpr::AddrOf(Box::new(ok_val))],
                        })]
                    } else {
                        Vec::new()
                    };
                    let else_body = if err_drop {
                        let d = self.ensure_drop_helper(err);
                        let err_val = field_access(field_access(data_expr, "err"), "f_0");
                        vec![CStmt::Expr(CExpr::Call {
                            callee: d,
                            args: vec![CExpr::AddrOf(Box::new(err_val))],
                        })]
                    } else {
                        Vec::new()
                    };
                    if ok_drop {
                        body.push(CStmt::If {
                            cond: CExpr::Cmp {
                                op: CCmpOp::Eq,
                                lhs: Box::new(tag_expr),
                                rhs: Box::new(CExpr::IntLit(0, IntKind::I32)),
                            },
                            then_body,
                            else_body,
                        });
                    } else {
                        body.push(CStmt::If {
                            cond: CExpr::Cmp {
                                op: CCmpOp::Eq,
                                lhs: Box::new(tag_expr),
                                rhs: Box::new(CExpr::IntLit(1, IntKind::I32)),
                            },
                            then_body: else_body,
                            else_body: Vec::new(),
                        });
                    }
                    body.push(CStmt::Assign {
                        lhs: CExpr::Deref(Box::new(p_id)),
                        rhs: zero_expr_for_type(&c_ty),
                    });
                } else {
                    unused_params.push("p".to_string());
                }
            }
            MirType::Array { len, elem } if *len > 0 && self.mir.needs_drop(elem) => {
                let elem_drop = self.ensure_drop_helper(elem);
                locals.push(("i".to_string(), CType::Int(IntKind::Int)));
                let i_id = CExpr::Ident("i".to_string());
                body.push(CStmt::Assign {
                    lhs: i_id.clone(),
                    rhs: CExpr::IntLit(i128::try_from(*len).unwrap_or(0), IntKind::Int),
                });
                body.push(CStmt::While {
                    cond: CExpr::Cmp {
                        op: CCmpOp::Gt,
                        lhs: Box::new(i_id.clone()),
                        rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
                    },
                    body: vec![
                        CStmt::Assign {
                            lhs: i_id.clone(),
                            rhs: CExpr::WrapArith {
                                op: CWrapOp::Sub,
                                kind: IntKind::Int,
                                lhs: Box::new(i_id.clone()),
                                rhs: Box::new(CExpr::IntLit(1, IntKind::Int)),
                            },
                        },
                        CStmt::Expr(CExpr::Call {
                            callee: elem_drop,
                            args: vec![CExpr::AddrOf(Box::new(CExpr::Index {
                                arr: Box::new(field_access_ptr(p_id.clone(), "data")),
                                index: Box::new(i_id),
                            }))],
                        }),
                    ],
                });
            }
            _ => {
                unused_params.push("p".to_string());
            }
        }

        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("p".to_string(), CType::Ptr(Box::new(c_ty)))],
            ret: CType::Void,
            locals,
            unused_params,
            body,
        });
        fn_name
    }

    fn ensure_try_clone_val_helper(&mut self, ty: &MirType) -> String {
        let fn_name = format!("proto_rt_try_clone_val_{}", self.type_mangle(ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let c_ty = self.lower_type(ty);
        let src_id = CExpr::Ident("src".to_string());
        let out_id = CExpr::Ident("out".to_string());
        let mut body = Vec::new();

        if self.mir.is_copy_type(ty) || matches!(ty, MirType::Atomic { .. } | MirType::Fn { .. }) {
            body.push(CStmt::Assign {
                lhs: CExpr::Deref(Box::new(out_id)),
                rhs: src_id,
            });
            body.push(CStmt::Return(Some(CExpr::BoolLit(true))));
        } else {
            match ty {
                MirType::Ref { inner } => {
                    let rc_clone = self.ensure_ref_clone_helper(inner);
                    body.push(CStmt::Assign {
                        lhs: CExpr::Deref(Box::new(out_id)),
                        rhs: CExpr::Call {
                            callee: rc_clone,
                            args: vec![src_id],
                        },
                    });
                    body.push(CStmt::Return(Some(CExpr::BoolLit(true))));
                }
                MirType::Weak { inner } => {
                    let w_clone = self.ensure_weak_inc_helper(inner);
                    body.push(CStmt::Assign {
                        lhs: CExpr::Deref(Box::new(out_id)),
                        rhs: CExpr::Call {
                            callee: w_clone,
                            args: vec![src_id],
                        },
                    });
                    body.push(CStmt::Return(Some(CExpr::BoolLit(true))));
                }
                MirType::List { elem } => {
                    self.needs_alloc_fn = true;
                    if !self.mir.is_copy_type(elem) {
                        self.needs_free_fn = true;
                    }
                    self.needs_stddef_h = true;
                    let elem_c = self.lower_type(elem);
                    let src_len = field_access(src_id.clone(), "len");
                    let src_data = field_access(src_id, "data");
                    // if (src.len == 0) { *out = {NULL, 0, 0}; return true; }
                    body.push(CStmt::If {
                        cond: CExpr::Cmp {
                            op: CCmpOp::Eq,
                            lhs: Box::new(src_len.clone()),
                            rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
                        },
                        then_body: vec![
                            CStmt::Assign {
                                lhs: CExpr::Deref(Box::new(out_id.clone())),
                                rhs: zero_expr_for_type(&c_ty),
                            },
                            CStmt::Return(Some(CExpr::BoolLit(true))),
                        ],
                        else_body: Vec::new(),
                    });
                    // Overflow check: if ((size_t)src.len > SIZE_MAX / sizeof(E)) return false;
                    body.push(CStmt::If {
                        cond: CExpr::Cmp {
                            op: CCmpOp::Gt,
                            lhs: Box::new(CExpr::CastToSize(Box::new(src_len.clone()))),
                            rhs: Box::new(CExpr::SizeDiv(
                                Box::new(CExpr::Ident("SIZE_MAX".to_string())),
                                Box::new(CExpr::SizeOf(elem_c.clone())),
                            )),
                        },
                        then_body: vec![CStmt::Return(Some(CExpr::BoolLit(false)))],
                        else_body: Vec::new(),
                    });
                    let elem_ptr_ty = CType::Ptr(Box::new(elem_c.clone()));
                    body.push(CStmt::VarDecl {
                        name: "nd".to_string(),
                        ty: elem_ptr_ty.clone(),
                        init: CInit::Expr(CExpr::Cast {
                            ty: elem_ptr_ty,
                            expr: Box::new(CExpr::Call {
                                callee: "proto_rt_alloc".to_string(),
                                args: vec![CExpr::SizeMul(
                                    Box::new(CExpr::CastToSize(Box::new(src_len.clone()))),
                                    Box::new(CExpr::SizeOf(elem_c)),
                                )],
                            }),
                        }),
                    });
                    let nd_id = CExpr::Ident("nd".to_string());
                    body.push(CStmt::If {
                        cond: CExpr::Cmp {
                            op: CCmpOp::Eq,
                            lhs: Box::new(nd_id.clone()),
                            rhs: Box::new(CExpr::Ident("NULL".to_string())),
                        },
                        then_body: vec![CStmt::Return(Some(CExpr::BoolLit(false)))],
                        else_body: Vec::new(),
                    });
                    body.push(CStmt::VarDecl {
                        name: "i".to_string(),
                        ty: CType::Int(IntKind::Int),
                        init: CInit::Expr(CExpr::IntLit(0, IntKind::Int)),
                    });
                    let i_id = CExpr::Ident("i".to_string());
                    let mut loop_body = Vec::new();
                    if self.mir.is_copy_type(elem) {
                        loop_body.push(CStmt::Assign {
                            lhs: CExpr::Index {
                                arr: Box::new(nd_id.clone()),
                                index: Box::new(i_id.clone()),
                            },
                            rhs: CExpr::Index {
                                arr: Box::new(src_data),
                                index: Box::new(i_id.clone()),
                            },
                        });
                    } else {
                        let elem_try_clone = self.ensure_try_clone_val_helper(elem);
                        let mut fail_body = Vec::new();
                        if self.mir.needs_drop(elem) {
                            let elem_drop = self.ensure_drop_helper(elem);
                            fail_body.push(CStmt::While {
                                cond: CExpr::Cmp {
                                    op: CCmpOp::Gt,
                                    lhs: Box::new(i_id.clone()),
                                    rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
                                },
                                body: vec![
                                    CStmt::Assign {
                                        lhs: i_id.clone(),
                                        rhs: CExpr::WrapArith {
                                            op: CWrapOp::Sub,
                                            kind: IntKind::Int,
                                            lhs: Box::new(i_id.clone()),
                                            rhs: Box::new(CExpr::IntLit(1, IntKind::Int)),
                                        },
                                    },
                                    CStmt::Expr(CExpr::Call {
                                        callee: elem_drop,
                                        args: vec![CExpr::AddrOf(Box::new(CExpr::Index {
                                            arr: Box::new(nd_id.clone()),
                                            index: Box::new(i_id.clone()),
                                        }))],
                                    }),
                                ],
                            });
                        }
                        fail_body.push(CStmt::Expr(CExpr::Call {
                            callee: "proto_rt_free".to_string(),
                            args: vec![nd_id.clone()],
                        }));
                        fail_body.push(CStmt::Return(Some(CExpr::BoolLit(false))));
                        loop_body.push(CStmt::If {
                            cond: CExpr::BoolNot(Box::new(CExpr::Call {
                                callee: elem_try_clone,
                                args: vec![
                                    CExpr::Index {
                                        arr: Box::new(src_data),
                                        index: Box::new(i_id.clone()),
                                    },
                                    CExpr::AddrOf(Box::new(CExpr::Index {
                                        arr: Box::new(nd_id.clone()),
                                        index: Box::new(i_id.clone()),
                                    })),
                                ],
                            })),
                            then_body: fail_body,
                            else_body: Vec::new(),
                        });
                    }
                    loop_body.push(CStmt::Assign {
                        lhs: i_id.clone(),
                        rhs: CExpr::WrapArith {
                            op: CWrapOp::Add,
                            kind: IntKind::Int,
                            lhs: Box::new(i_id.clone()),
                            rhs: Box::new(CExpr::IntLit(1, IntKind::Int)),
                        },
                    });
                    body.push(CStmt::While {
                        cond: CExpr::Cmp {
                            op: CCmpOp::Lt,
                            lhs: Box::new(i_id),
                            rhs: Box::new(src_len.clone()),
                        },
                        body: loop_body,
                    });
                    body.push(CStmt::Assign {
                        lhs: field_access_ptr(out_id.clone(), "data"),
                        rhs: nd_id,
                    });
                    body.push(CStmt::Assign {
                        lhs: field_access_ptr(out_id.clone(), "len"),
                        rhs: src_len.clone(),
                    });
                    body.push(CStmt::Assign {
                        lhs: field_access_ptr(out_id, "cap"),
                        rhs: src_len,
                    });
                    body.push(CStmt::Return(Some(CExpr::BoolLit(true))));
                }
                MirType::Lock { inner } => {
                    let inner_clone = self.ensure_try_clone_val_helper(inner);
                    body.push(CStmt::Return(Some(CExpr::Call {
                        callee: inner_clone,
                        args: vec![
                            field_access(src_id, "val"),
                            CExpr::AddrOf(Box::new(field_access_ptr(out_id, "val"))),
                        ],
                    })));
                }
                MirType::Struct(sid) => {
                    let fields: Vec<(String, MirType)> = self.mir.structs[sid.0]
                        .fields
                        .iter()
                        .map(|f| (format!("f_{}", f.name), f.ty.clone()))
                        .collect();
                    body.push(CStmt::Assign {
                        lhs: CExpr::Deref(Box::new(out_id.clone())),
                        rhs: zero_expr_for_type(&c_ty),
                    });
                    for (idx, (fname, fty)) in fields.iter().enumerate() {
                        if self.mir.is_copy_type(fty) {
                            body.push(CStmt::Assign {
                                lhs: field_access_ptr(out_id.clone(), fname),
                                rhs: field_access(src_id.clone(), fname),
                            });
                        } else {
                            let fclone = self.ensure_try_clone_val_helper(fty);
                            let mut fail_body = Vec::new();
                            for (prev_name, prev_ty) in fields[..idx].iter().rev() {
                                if self.mir.needs_drop(prev_ty) {
                                    let fdrop = self.ensure_drop_helper(prev_ty);
                                    fail_body.push(CStmt::Expr(CExpr::Call {
                                        callee: fdrop,
                                        args: vec![CExpr::AddrOf(Box::new(field_access_ptr(
                                            out_id.clone(),
                                            prev_name,
                                        )))],
                                    }));
                                }
                            }
                            fail_body.push(CStmt::Return(Some(CExpr::BoolLit(false))));
                            body.push(CStmt::If {
                                cond: CExpr::BoolNot(Box::new(CExpr::Call {
                                    callee: fclone,
                                    args: vec![
                                        field_access(src_id.clone(), fname),
                                        CExpr::AddrOf(Box::new(field_access_ptr(
                                            out_id.clone(),
                                            fname,
                                        ))),
                                    ],
                                })),
                                then_body: fail_body,
                                else_body: Vec::new(),
                            });
                        }
                    }
                    body.push(CStmt::Return(Some(CExpr::BoolLit(true))));
                }
                MirType::Option(inner) => {
                    body.push(CStmt::Assign {
                        lhs: CExpr::Deref(Box::new(out_id.clone())),
                        rhs: zero_expr_for_type(&c_ty),
                    });
                    if **inner != MirType::Void {
                        let inner_clone = self.ensure_try_clone_val_helper(inner);
                        let src_tag = field_access(src_id.clone(), "tag");
                        let src_val =
                            field_access(field_access(field_access(src_id, "data"), "some"), "f_0");
                        let out_val = field_access(
                            field_access(field_access_ptr(out_id.clone(), "data"), "some"),
                            "f_0",
                        );
                        body.push(CStmt::If {
                            cond: CExpr::Cmp {
                                op: CCmpOp::Eq,
                                lhs: Box::new(src_tag),
                                rhs: Box::new(CExpr::IntLit(1, IntKind::I32)),
                            },
                            then_body: vec![
                                CStmt::If {
                                    cond: CExpr::BoolNot(Box::new(CExpr::Call {
                                        callee: inner_clone,
                                        args: vec![src_val, CExpr::AddrOf(Box::new(out_val))],
                                    })),
                                    then_body: vec![CStmt::Return(Some(CExpr::BoolLit(false)))],
                                    else_body: Vec::new(),
                                },
                                CStmt::Assign {
                                    lhs: field_access_ptr(out_id, "tag"),
                                    rhs: CExpr::IntLit(1, IntKind::I32),
                                },
                            ],
                            else_body: Vec::new(),
                        });
                    }
                    body.push(CStmt::Return(Some(CExpr::BoolLit(true))));
                }
                MirType::Result { ok, err } => {
                    body.push(CStmt::Assign {
                        lhs: CExpr::Deref(Box::new(out_id.clone())),
                        rhs: zero_expr_for_type(&c_ty),
                    });
                    let src_tag = field_access(src_id.clone(), "tag");
                    let out_tag = field_access_ptr(out_id.clone(), "tag");
                    let mut ok_body = Vec::new();
                    if **ok != MirType::Void {
                        let ok_clone = self.ensure_try_clone_val_helper(ok);
                        let src_ok = field_access(
                            field_access(field_access(src_id.clone(), "data"), "ok"),
                            "f_0",
                        );
                        let out_ok = field_access(
                            field_access(field_access_ptr(out_id.clone(), "data"), "ok"),
                            "f_0",
                        );
                        ok_body.push(CStmt::If {
                            cond: CExpr::BoolNot(Box::new(CExpr::Call {
                                callee: ok_clone,
                                args: vec![src_ok, CExpr::AddrOf(Box::new(out_ok))],
                            })),
                            then_body: vec![CStmt::Return(Some(CExpr::BoolLit(false)))],
                            else_body: Vec::new(),
                        });
                    }
                    ok_body.push(CStmt::Assign {
                        lhs: out_tag.clone(),
                        rhs: CExpr::IntLit(0, IntKind::I32),
                    });

                    let mut err_body = Vec::new();
                    if **err != MirType::Void {
                        let err_clone = self.ensure_try_clone_val_helper(err);
                        let src_err = field_access(
                            field_access(field_access(src_id, "data"), "err"),
                            "f_0",
                        );
                        let out_err = field_access(
                            field_access(field_access_ptr(out_id, "data"), "err"),
                            "f_0",
                        );
                        err_body.push(CStmt::If {
                            cond: CExpr::BoolNot(Box::new(CExpr::Call {
                                callee: err_clone,
                                args: vec![src_err, CExpr::AddrOf(Box::new(out_err))],
                            })),
                            then_body: vec![CStmt::Return(Some(CExpr::BoolLit(false)))],
                            else_body: Vec::new(),
                        });
                    }
                    err_body.push(CStmt::Assign {
                        lhs: out_tag,
                        rhs: CExpr::IntLit(1, IntKind::I32),
                    });
                    body.push(CStmt::If {
                        cond: CExpr::Cmp {
                            op: CCmpOp::Eq,
                            lhs: Box::new(src_tag),
                            rhs: Box::new(CExpr::IntLit(0, IntKind::I32)),
                        },
                        then_body: ok_body,
                        else_body: err_body,
                    });
                    body.push(CStmt::Return(Some(CExpr::BoolLit(true))));
                }
                MirType::Enum(eid) => {
                    body.push(CStmt::Assign {
                        lhs: CExpr::Deref(Box::new(out_id.clone())),
                        rhs: zero_expr_for_type(&c_ty),
                    });
                    let src_tag = field_access(src_id.clone(), "tag");
                    body.push(CStmt::Assign {
                        lhs: field_access_ptr(out_id.clone(), "tag"),
                        rhs: src_tag.clone(),
                    });
                    let variants: Vec<(usize, Vec<(String, MirType)>)> = self.mir.enums[eid.0]
                        .variants
                        .iter()
                        .enumerate()
                        .map(|(idx, v)| {
                            (
                                idx,
                                v.fields
                                    .iter()
                                    .map(|f| (format!("f_{}", f.name), f.ty.clone()))
                                    .collect(),
                            )
                        })
                        .collect();
                    for (v_idx, vfields) in &variants {
                        if vfields.is_empty() {
                            continue;
                        }
                        let mut v_stmts = Vec::new();
                        let src_v = field_access(
                            field_access(src_id.clone(), "data"),
                            &format!("v_{v_idx}"),
                        );
                        let out_v = field_access(
                            field_access_ptr(out_id.clone(), "data"),
                            &format!("v_{v_idx}"),
                        );
                        for (fi, (fname, fty)) in vfields.iter().enumerate() {
                            if self.mir.is_copy_type(fty) {
                                v_stmts.push(CStmt::Assign {
                                    lhs: field_access(out_v.clone(), fname),
                                    rhs: field_access(src_v.clone(), fname),
                                });
                            } else {
                                let fclone = self.ensure_try_clone_val_helper(fty);
                                let mut fail_body = Vec::new();
                                for (prev_name, prev_ty) in vfields[..fi].iter().rev() {
                                    if self.mir.needs_drop(prev_ty) {
                                        let fdrop = self.ensure_drop_helper(prev_ty);
                                        fail_body.push(CStmt::Expr(CExpr::Call {
                                            callee: fdrop,
                                            args: vec![CExpr::AddrOf(Box::new(field_access(
                                                out_v.clone(),
                                                prev_name,
                                            )))],
                                        }));
                                    }
                                }
                                fail_body.push(CStmt::Return(Some(CExpr::BoolLit(false))));
                                v_stmts.push(CStmt::If {
                                    cond: CExpr::BoolNot(Box::new(CExpr::Call {
                                        callee: fclone,
                                        args: vec![
                                            field_access(src_v.clone(), fname),
                                            CExpr::AddrOf(Box::new(field_access(
                                                out_v.clone(),
                                                fname,
                                            ))),
                                        ],
                                    })),
                                    then_body: fail_body,
                                    else_body: Vec::new(),
                                });
                            }
                        }
                        body.push(CStmt::If {
                            cond: CExpr::Cmp {
                                op: CCmpOp::Eq,
                                lhs: Box::new(src_tag.clone()),
                                rhs: Box::new(CExpr::IntLit(
                                    i128::try_from(*v_idx).unwrap_or(0),
                                    IntKind::I32,
                                )),
                            },
                            then_body: v_stmts,
                            else_body: Vec::new(),
                        });
                    }
                    body.push(CStmt::Return(Some(CExpr::BoolLit(true))));
                }
                MirType::Array { len, elem } => {
                    body.push(CStmt::Assign {
                        lhs: CExpr::Deref(Box::new(out_id.clone())),
                        rhs: zero_expr_for_type(&c_ty),
                    });
                    if *len > 0 {
                        let elem_clone = self.ensure_try_clone_val_helper(elem);
                        body.push(CStmt::VarDecl {
                            name: "i".to_string(),
                            ty: CType::Int(IntKind::Int),
                            init: CInit::Expr(CExpr::IntLit(0, IntKind::Int)),
                        });
                        let i_id = CExpr::Ident("i".to_string());
                        let mut fail_body = Vec::new();
                        if self.mir.needs_drop(elem) {
                            let elem_drop = self.ensure_drop_helper(elem);
                            fail_body.push(CStmt::While {
                                cond: CExpr::Cmp {
                                    op: CCmpOp::Gt,
                                    lhs: Box::new(i_id.clone()),
                                    rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
                                },
                                body: vec![
                                    CStmt::Assign {
                                        lhs: i_id.clone(),
                                        rhs: CExpr::WrapArith {
                                            op: CWrapOp::Sub,
                                            kind: IntKind::Int,
                                            lhs: Box::new(i_id.clone()),
                                            rhs: Box::new(CExpr::IntLit(1, IntKind::Int)),
                                        },
                                    },
                                    CStmt::Expr(CExpr::Call {
                                        callee: elem_drop,
                                        args: vec![CExpr::AddrOf(Box::new(CExpr::Index {
                                            arr: Box::new(field_access_ptr(out_id.clone(), "data")),
                                            index: Box::new(i_id.clone()),
                                        }))],
                                    }),
                                ],
                            });
                        }
                        fail_body.push(CStmt::Return(Some(CExpr::BoolLit(false))));
                        body.push(CStmt::While {
                            cond: CExpr::Cmp {
                                op: CCmpOp::Lt,
                                lhs: Box::new(i_id.clone()),
                                rhs: Box::new(CExpr::IntLit(
                                    i128::try_from(*len).unwrap_or(0),
                                    IntKind::Int,
                                )),
                            },
                            body: vec![
                                CStmt::If {
                                    cond: CExpr::BoolNot(Box::new(CExpr::Call {
                                        callee: elem_clone,
                                        args: vec![
                                            CExpr::Index {
                                                arr: Box::new(field_access(src_id, "data")),
                                                index: Box::new(i_id.clone()),
                                            },
                                            CExpr::AddrOf(Box::new(CExpr::Index {
                                                arr: Box::new(field_access_ptr(out_id, "data")),
                                                index: Box::new(i_id.clone()),
                                            })),
                                        ],
                                    })),
                                    then_body: fail_body,
                                    else_body: Vec::new(),
                                },
                                CStmt::Assign {
                                    lhs: i_id.clone(),
                                    rhs: CExpr::WrapArith {
                                        op: CWrapOp::Add,
                                        kind: IntKind::Int,
                                        lhs: Box::new(i_id),
                                        rhs: Box::new(CExpr::IntLit(1, IntKind::Int)),
                                    },
                                },
                            ],
                        });
                    }
                    body.push(CStmt::Return(Some(CExpr::BoolLit(true))));
                }
                _ => {
                    body.push(CStmt::Assign {
                        lhs: CExpr::Deref(Box::new(out_id)),
                        rhs: src_id,
                    });
                    body.push(CStmt::Return(Some(CExpr::BoolLit(true))));
                }
            }
        }

        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("src".to_string(), c_ty.clone()),
                ("out".to_string(), CType::Ptr(Box::new(c_ty))),
            ],
            ret: CType::Bool,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_clone_helper(&mut self, ty: &MirType) -> String {
        let fn_name = format!("proto_rt_clone_{}", self.type_mangle(ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_trap = true;
        let c_ty = self.lower_type(ty);
        let try_fn = self.ensure_try_clone_val_helper(ty);
        let body = vec![
            CStmt::VarDecl {
                name: "out".to_string(),
                ty: c_ty.clone(),
                init: CInit::Expr(zero_expr_for_type(&c_ty)),
            },
            CStmt::If {
                cond: CExpr::BoolNot(Box::new(CExpr::Call {
                    callee: try_fn,
                    args: vec![
                        CExpr::Ident("src".to_string()),
                        CExpr::AddrOf(Box::new(CExpr::Ident("out".to_string()))),
                    ],
                })),
                then_body: vec![CStmt::Expr(CExpr::Call {
                    callee: "proto_rt_trap".to_string(),
                    args: vec![
                        CExpr::Ident("file".to_string()),
                        CExpr::Ident("line".to_string()),
                        CExpr::StringLit("out of memory".to_string()),
                    ],
                })],
                else_body: Vec::new(),
            },
            CStmt::Return(Some(CExpr::Ident("out".to_string()))),
        ];
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("src".to_string(), c_ty.clone()),
                ("file".to_string(), CType::ConstCharPtr),
                ("line".to_string(), CType::Int(IntKind::I32)),
            ],
            ret: c_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_list_try_clone_helper(&mut self, elem_ty: &MirType, err_enum: EnumId) -> String {
        let list_mir_ty = MirType::List {
            elem: Box::new(elem_ty.clone()),
        };
        let fn_name = format!(
            "proto_rt_list_try_clone_{}_e{}",
            self.type_mangle(elem_ty),
            err_enum.0
        );
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let list_c_ty = self.lower_type(&list_mir_ty);
        let res_mir_ty = MirType::Result {
            ok: Box::new(list_mir_ty.clone()),
            err: Box::new(MirType::Enum(err_enum)),
        };
        let res_c_ty = self.lower_type(&res_mir_ty);
        let try_fn = self.ensure_try_clone_val_helper(&list_mir_ty);
        let body = vec![
            CStmt::VarDecl {
                name: "out".to_string(),
                ty: list_c_ty.clone(),
                init: CInit::Zero,
            },
            CStmt::If {
                cond: CExpr::BoolNot(Box::new(CExpr::Call {
                    callee: try_fn,
                    args: vec![
                        CExpr::Ident("src".to_string()),
                        CExpr::AddrOf(Box::new(CExpr::Ident("out".to_string()))),
                    ],
                })),
                then_body: vec![CStmt::Return(Some(alloc_err_expr(res_c_ty.clone())))],
                else_body: Vec::new(),
            },
            CStmt::Return(Some(CExpr::CompoundLit {
                ty: res_c_ty.clone(),
                init: Box::new(CInit::StructFields(vec![
                    ("tag".to_string(), CInit::Expr(CExpr::IntLit(0, IntKind::I32))),
                    (
                        "data".to_string(),
                        CInit::StructFields(vec![(
                            "ok".to_string(),
                            CInit::StructFields(vec![(
                                "f_0".to_string(),
                                CInit::Expr(CExpr::Ident("out".to_string())),
                            )]),
                        )]),
                    ),
                ])),
            })),
        ];
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("src".to_string(), list_c_ty)],
            ret: res_c_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_list_grow_helper(&mut self, elem_ty: &MirType) -> String {
        let fn_name = format!("proto_rt_list_grow_{}", self.type_mangle(elem_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_realloc_fn = true;
        self.needs_stddef_h = true;
        let list_mir_ty = MirType::List {
            elem: Box::new(elem_ty.clone()),
        };
        let list_c_ty = self.lower_type(&list_mir_ty);
        let elem_c = self.lower_type(elem_ty);
        let xs_id = CExpr::Ident("xs".to_string());
        let min_cap_id = CExpr::Ident("min_cap".to_string());
        let cap_f = field_access_ptr(xs_id.clone(), "cap");
        let data_f = field_access_ptr(xs_id, "data");
        let elem_ptr_ty = CType::Ptr(Box::new(elem_c.clone()));
        let body = vec![
            CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::LtEq,
                    lhs: Box::new(min_cap_id.clone()),
                    rhs: Box::new(cap_f.clone()),
                },
                then_body: vec![CStmt::Return(Some(CExpr::BoolLit(true)))],
                else_body: Vec::new(),
            },
            CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::Gt,
                    lhs: Box::new(CExpr::CastToSize(Box::new(min_cap_id.clone()))),
                    rhs: Box::new(CExpr::SizeDiv(
                        Box::new(CExpr::Ident("SIZE_MAX".to_string())),
                        Box::new(CExpr::SizeOf(elem_c.clone())),
                    )),
                },
                then_body: vec![CStmt::Return(Some(CExpr::BoolLit(false)))],
                else_body: Vec::new(),
            },
            CStmt::VarDecl {
                name: "nd".to_string(),
                ty: CType::VoidPtr,
                init: CInit::Expr(CExpr::Call {
                    callee: "proto_rt_realloc".to_string(),
                    args: vec![
                        data_f.clone(),
                        CExpr::SizeMul(
                            Box::new(CExpr::CastToSize(Box::new(min_cap_id.clone()))),
                            Box::new(CExpr::SizeOf(elem_c)),
                        ),
                    ],
                }),
            },
            CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::Eq,
                    lhs: Box::new(CExpr::Ident("nd".to_string())),
                    rhs: Box::new(CExpr::Ident("NULL".to_string())),
                },
                then_body: vec![CStmt::Return(Some(CExpr::BoolLit(false)))],
                else_body: Vec::new(),
            },
            CStmt::Assign {
                lhs: data_f,
                rhs: CExpr::Cast {
                    ty: elem_ptr_ty,
                    expr: Box::new(CExpr::Ident("nd".to_string())),
                },
            },
            CStmt::Assign {
                lhs: cap_f,
                rhs: min_cap_id,
            },
            CStmt::Return(Some(CExpr::BoolLit(true))),
        ];
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("xs".to_string(), CType::Ptr(Box::new(list_c_ty))),
                ("min_cap".to_string(), CType::Int(IntKind::Int)),
            ],
            ret: CType::Bool,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_list_push_helper(&mut self, elem_ty: &MirType) -> String {
        let fn_name = format!("proto_rt_list_push_{}", self.type_mangle(elem_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_trap = true;
        let list_mir_ty = MirType::List {
            elem: Box::new(elem_ty.clone()),
        };
        let list_c_ty = self.lower_type(&list_mir_ty);
        let elem_c = self.lower_type(elem_ty);
        let grow_fn = self.ensure_list_grow_helper(elem_ty);
        let xs_id = CExpr::Ident("xs".to_string());
        let len_f = field_access_ptr(xs_id.clone(), "len");
        let cap_f = field_access_ptr(xs_id.clone(), "cap");
        let data_f = field_access_ptr(xs_id.clone(), "data");
        let new_cap_id = CExpr::Ident("new_cap".to_string());
        let oom_trap = CStmt::Expr(CExpr::Call {
            callee: "proto_rt_trap".to_string(),
            args: vec![
                CExpr::Ident("file".to_string()),
                CExpr::Ident("line".to_string()),
                CExpr::StringLit("out of memory".to_string()),
            ],
        });

        let grow_body = vec![
            CStmt::VarDecl {
                name: "new_cap".to_string(),
                ty: CType::Int(IntKind::Int),
                init: CInit::Expr(CExpr::IntLit(4, IntKind::Int)),
            },
            CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::Gt,
                    lhs: Box::new(cap_f.clone()),
                    rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
                },
                then_body: vec![
                    CStmt::If {
                        cond: CExpr::Cmp {
                            op: CCmpOp::Gt,
                            lhs: Box::new(cap_f.clone()),
                            rhs: Box::new(CExpr::DivRem {
                                op: CDivOp::Div,
                                kind: IntKind::Int,
                                lhs: Box::new(CExpr::Ident("INTPTR_MAX".to_string())),
                                rhs: Box::new(CExpr::IntLit(2, IntKind::Int)),
                            }),
                        },
                        then_body: vec![oom_trap.clone()],
                        else_body: Vec::new(),
                    },
                    CStmt::Assign {
                        lhs: new_cap_id.clone(),
                        rhs: CExpr::WrapArith {
                            op: CWrapOp::Mul,
                            kind: IntKind::Int,
                            lhs: Box::new(cap_f.clone()),
                            rhs: Box::new(CExpr::IntLit(2, IntKind::Int)),
                        },
                    },
                ],
                else_body: Vec::new(),
            },
            CStmt::If {
                cond: CExpr::BoolNot(Box::new(CExpr::Call {
                    callee: grow_fn,
                    args: vec![xs_id, new_cap_id],
                })),
                then_body: vec![oom_trap],
                else_body: Vec::new(),
            },
        ];

        let body = vec![
            CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::Eq,
                    lhs: Box::new(len_f.clone()),
                    rhs: Box::new(cap_f),
                },
                then_body: grow_body,
                else_body: Vec::new(),
            },
            CStmt::Assign {
                lhs: CExpr::Index {
                    arr: Box::new(data_f),
                    index: Box::new(len_f.clone()),
                },
                rhs: CExpr::Ident("val".to_string()),
            },
            CStmt::Assign {
                lhs: len_f.clone(),
                rhs: CExpr::WrapArith {
                    op: CWrapOp::Add,
                    kind: IntKind::Int,
                    lhs: Box::new(len_f),
                    rhs: Box::new(CExpr::IntLit(1, IntKind::Int)),
                },
            },
        ];

        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("xs".to_string(), CType::Ptr(Box::new(list_c_ty))),
                ("val".to_string(), elem_c),
                ("file".to_string(), CType::ConstCharPtr),
                ("line".to_string(), CType::Int(IntKind::I32)),
            ],
            ret: CType::Void,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_list_try_push_helper(&mut self, elem_ty: &MirType, err_enum: EnumId) -> String {
        let fn_name = format!(
            "proto_rt_list_try_push_{}_e{}",
            self.type_mangle(elem_ty),
            err_enum.0
        );
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let list_mir_ty = MirType::List {
            elem: Box::new(elem_ty.clone()),
        };
        let list_c_ty = self.lower_type(&list_mir_ty);
        let elem_c = self.lower_type(elem_ty);
        let res_mir_ty = MirType::Result {
            ok: Box::new(MirType::Void),
            err: Box::new(MirType::Enum(err_enum)),
        };
        let res_c_ty = self.lower_type(&res_mir_ty);
        let grow_fn = self.ensure_list_grow_helper(elem_ty);
        let xs_id = CExpr::Ident("xs".to_string());
        let len_f = field_access_ptr(xs_id.clone(), "len");
        let cap_f = field_access_ptr(xs_id.clone(), "cap");
        let data_f = field_access_ptr(xs_id.clone(), "data");
        let new_cap_id = CExpr::Ident("new_cap".to_string());

        let mut oom_body = Vec::new();
        if self.mir.needs_drop(elem_ty) {
            let elem_drop = self.ensure_drop_helper(elem_ty);
            oom_body.push(CStmt::Expr(CExpr::Call {
                callee: elem_drop,
                args: vec![CExpr::AddrOf(Box::new(CExpr::Ident("val".to_string())))],
            }));
        }
        oom_body.push(CStmt::Return(Some(alloc_err_expr(res_c_ty.clone()))));

        let grow_body = vec![
            CStmt::VarDecl {
                name: "new_cap".to_string(),
                ty: CType::Int(IntKind::Int),
                init: CInit::Expr(CExpr::IntLit(4, IntKind::Int)),
            },
            CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::Gt,
                    lhs: Box::new(cap_f.clone()),
                    rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
                },
                then_body: vec![
                    CStmt::If {
                        cond: CExpr::Cmp {
                            op: CCmpOp::Gt,
                            lhs: Box::new(cap_f.clone()),
                            rhs: Box::new(CExpr::DivRem {
                                op: CDivOp::Div,
                                kind: IntKind::Int,
                                lhs: Box::new(CExpr::Ident("INTPTR_MAX".to_string())),
                                rhs: Box::new(CExpr::IntLit(2, IntKind::Int)),
                            }),
                        },
                        then_body: oom_body.clone(),
                        else_body: Vec::new(),
                    },
                    CStmt::Assign {
                        lhs: new_cap_id.clone(),
                        rhs: CExpr::WrapArith {
                            op: CWrapOp::Mul,
                            kind: IntKind::Int,
                            lhs: Box::new(cap_f.clone()),
                            rhs: Box::new(CExpr::IntLit(2, IntKind::Int)),
                        },
                    },
                ],
                else_body: Vec::new(),
            },
            CStmt::If {
                cond: CExpr::BoolNot(Box::new(CExpr::Call {
                    callee: grow_fn,
                    args: vec![xs_id, new_cap_id],
                })),
                then_body: oom_body,
                else_body: Vec::new(),
            },
        ];

        let body = vec![
            CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::Eq,
                    lhs: Box::new(len_f.clone()),
                    rhs: Box::new(cap_f),
                },
                then_body: grow_body,
                else_body: Vec::new(),
            },
            CStmt::Assign {
                lhs: CExpr::Index {
                    arr: Box::new(data_f),
                    index: Box::new(len_f.clone()),
                },
                rhs: CExpr::Ident("val".to_string()),
            },
            CStmt::Assign {
                lhs: len_f.clone(),
                rhs: CExpr::WrapArith {
                    op: CWrapOp::Add,
                    kind: IntKind::Int,
                    lhs: Box::new(len_f),
                    rhs: Box::new(CExpr::IntLit(1, IntKind::Int)),
                },
            },
            CStmt::Return(Some(CExpr::CompoundLit {
                ty: res_c_ty.clone(),
                init: Box::new(CInit::StructFields(vec![(
                    "tag".to_string(),
                    CInit::Expr(CExpr::IntLit(0, IntKind::I32)),
                )])),
            })),
        ];

        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("xs".to_string(), CType::Ptr(Box::new(list_c_ty))),
                ("val".to_string(), elem_c),
            ],
            ret: res_c_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_list_pop_helper(&mut self, elem_ty: &MirType) -> String {
        let fn_name = format!("proto_rt_list_pop_{}", self.type_mangle(elem_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let list_mir_ty = MirType::List {
            elem: Box::new(elem_ty.clone()),
        };
        let list_c_ty = self.lower_type(&list_mir_ty);
        let elem_c = self.lower_type(elem_ty);
        let opt_mir_ty = MirType::Option(Box::new(elem_ty.clone()));
        let opt_c_ty = self.lower_type(&opt_mir_ty);
        let xs_id = CExpr::Ident("xs".to_string());
        let len_f = field_access_ptr(xs_id.clone(), "len");
        let data_f = field_access_ptr(xs_id, "data");
        let slot = CExpr::Index {
            arr: Box::new(data_f),
            index: Box::new(len_f.clone()),
        };

        let mut body = vec![
            CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::Eq,
                    lhs: Box::new(len_f.clone()),
                    rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
                },
                then_body: vec![CStmt::Return(Some(CExpr::CompoundLit {
                    ty: opt_c_ty.clone(),
                    init: Box::new(CInit::StructFields(vec![(
                        "tag".to_string(),
                        CInit::Expr(CExpr::IntLit(0, IntKind::I32)),
                    )])),
                }))],
                else_body: Vec::new(),
            },
            CStmt::Assign {
                lhs: len_f.clone(),
                rhs: CExpr::WrapArith {
                    op: CWrapOp::Sub,
                    kind: IntKind::Int,
                    lhs: Box::new(len_f),
                    rhs: Box::new(CExpr::IntLit(1, IntKind::Int)),
                },
            },
            CStmt::VarDecl {
                name: "v".to_string(),
                ty: elem_c.clone(),
                init: CInit::Expr(slot.clone()),
            },
        ];
        if self.mir.needs_drop(elem_ty) {
            if matches!(elem_c, CType::ConstCharPtr | CType::VoidPtr | CType::Ptr(_)) {
                self.needs_stddef_h = true;
            }
            body.push(CStmt::Assign {
                lhs: slot,
                rhs: zero_expr_for_type(&elem_c),
            });
        }
        body.push(CStmt::Return(Some(CExpr::CompoundLit {
            ty: opt_c_ty.clone(),
            init: Box::new(CInit::StructFields(vec![
                ("tag".to_string(), CInit::Expr(CExpr::IntLit(1, IntKind::I32))),
                (
                    "data".to_string(),
                    CInit::StructFields(vec![(
                        "some".to_string(),
                        CInit::StructFields(vec![(
                            "f_0".to_string(),
                            CInit::Expr(CExpr::Ident("v".to_string())),
                        )]),
                    )]),
                ),
            ])),
        })));

        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("xs".to_string(), CType::Ptr(Box::new(list_c_ty)))],
            ret: opt_c_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_list_clear_helper(&mut self, elem_ty: &MirType) -> String {
        let fn_name = format!("proto_rt_list_clear_{}", self.type_mangle(elem_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let list_mir_ty = MirType::List {
            elem: Box::new(elem_ty.clone()),
        };
        let list_c_ty = self.lower_type(&list_mir_ty);
        let xs_id = CExpr::Ident("xs".to_string());
        let len_f = field_access_ptr(xs_id.clone(), "len");
        let data_f = field_access_ptr(xs_id, "data");
        let body = if self.mir.needs_drop(elem_ty) {
            let elem_drop = self.ensure_drop_helper(elem_ty);
            vec![CStmt::While {
                cond: CExpr::Cmp {
                    op: CCmpOp::Gt,
                    lhs: Box::new(len_f.clone()),
                    rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
                },
                body: vec![
                    CStmt::Assign {
                        lhs: len_f.clone(),
                        rhs: CExpr::WrapArith {
                            op: CWrapOp::Sub,
                            kind: IntKind::Int,
                            lhs: Box::new(len_f.clone()),
                            rhs: Box::new(CExpr::IntLit(1, IntKind::Int)),
                        },
                    },
                    CStmt::Expr(CExpr::Call {
                        callee: elem_drop,
                        args: vec![CExpr::AddrOf(Box::new(CExpr::Index {
                            arr: Box::new(data_f),
                            index: Box::new(len_f),
                        }))],
                    }),
                ],
            }]
        } else {
            vec![CStmt::Assign {
                lhs: len_f,
                rhs: CExpr::IntLit(0, IntKind::Int),
            }]
        };
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("xs".to_string(), CType::Ptr(Box::new(list_c_ty)))],
            ret: CType::Void,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_list_truncate_helper(&mut self, elem_ty: &MirType) -> String {
        let fn_name = format!("proto_rt_list_truncate_{}", self.type_mangle(elem_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_trap = true;
        let list_mir_ty = MirType::List {
            elem: Box::new(elem_ty.clone()),
        };
        let list_c_ty = self.lower_type(&list_mir_ty);
        let xs_id = CExpr::Ident("xs".to_string());
        let len_f = field_access_ptr(xs_id.clone(), "len");
        let data_f = field_access_ptr(xs_id, "data");
        let new_len_id = CExpr::Ident("new_len".to_string());

        let mut body = vec![CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::Lt,
                lhs: Box::new(new_len_id.clone()),
                rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
            },
            then_body: vec![CStmt::Expr(CExpr::Call {
                callee: "proto_rt_trap".to_string(),
                args: vec![
                    CExpr::Ident("file".to_string()),
                    CExpr::Ident("line".to_string()),
                    CExpr::StringLit("list truncate length cannot be negative".to_string()),
                ],
            })],
            else_body: Vec::new(),
        }];

        if self.mir.needs_drop(elem_ty) {
            let elem_drop = self.ensure_drop_helper(elem_ty);
            body.push(CStmt::While {
                cond: CExpr::Cmp {
                    op: CCmpOp::Gt,
                    lhs: Box::new(len_f.clone()),
                    rhs: Box::new(new_len_id),
                },
                body: vec![
                    CStmt::Assign {
                        lhs: len_f.clone(),
                        rhs: CExpr::WrapArith {
                            op: CWrapOp::Sub,
                            kind: IntKind::Int,
                            lhs: Box::new(len_f.clone()),
                            rhs: Box::new(CExpr::IntLit(1, IntKind::Int)),
                        },
                    },
                    CStmt::Expr(CExpr::Call {
                        callee: elem_drop,
                        args: vec![CExpr::AddrOf(Box::new(CExpr::Index {
                            arr: Box::new(data_f),
                            index: Box::new(len_f),
                        }))],
                    }),
                ],
            });
        } else {
            body.push(CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::Lt,
                    lhs: Box::new(new_len_id.clone()),
                    rhs: Box::new(len_f.clone()),
                },
                then_body: vec![CStmt::Assign {
                    lhs: len_f,
                    rhs: new_len_id,
                }],
                else_body: Vec::new(),
            });
        }

        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("xs".to_string(), CType::Ptr(Box::new(list_c_ty))),
                ("new_len".to_string(), CType::Int(IntKind::Int)),
                ("file".to_string(), CType::ConstCharPtr),
                ("line".to_string(), CType::Int(IntKind::I32)),
            ],
            ret: CType::Void,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_list_reserve_helper(&mut self, elem_ty: &MirType) -> String {
        let fn_name = format!("proto_rt_list_reserve_{}", self.type_mangle(elem_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_trap = true;
        let list_mir_ty = MirType::List {
            elem: Box::new(elem_ty.clone()),
        };
        let list_c_ty = self.lower_type(&list_mir_ty);
        let grow_fn = self.ensure_list_grow_helper(elem_ty);
        let cap_id = CExpr::Ident("cap".to_string());
        let body = vec![
            CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::Lt,
                    lhs: Box::new(cap_id.clone()),
                    rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
                },
                then_body: vec![CStmt::Expr(CExpr::Call {
                    callee: "proto_rt_trap".to_string(),
                    args: vec![
                        CExpr::Ident("file".to_string()),
                        CExpr::Ident("line".to_string()),
                        CExpr::StringLit("list capacity cannot be negative".to_string()),
                    ],
                })],
                else_body: Vec::new(),
            },
            CStmt::If {
                cond: CExpr::BoolNot(Box::new(CExpr::Call {
                    callee: grow_fn,
                    args: vec![CExpr::Ident("xs".to_string()), cap_id],
                })),
                then_body: vec![CStmt::Expr(CExpr::Call {
                    callee: "proto_rt_trap".to_string(),
                    args: vec![
                        CExpr::Ident("file".to_string()),
                        CExpr::Ident("line".to_string()),
                        CExpr::StringLit("out of memory".to_string()),
                    ],
                })],
                else_body: Vec::new(),
            },
        ];
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("xs".to_string(), CType::Ptr(Box::new(list_c_ty))),
                ("cap".to_string(), CType::Int(IntKind::Int)),
                ("file".to_string(), CType::ConstCharPtr),
                ("line".to_string(), CType::Int(IntKind::I32)),
            ],
            ret: CType::Void,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_list_try_reserve_helper(&mut self, elem_ty: &MirType, err_enum: EnumId) -> String {
        let fn_name = format!(
            "proto_rt_list_try_reserve_{}_e{}",
            self.type_mangle(elem_ty),
            err_enum.0
        );
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_trap = true;
        let list_mir_ty = MirType::List {
            elem: Box::new(elem_ty.clone()),
        };
        let list_c_ty = self.lower_type(&list_mir_ty);
        let res_mir_ty = MirType::Result {
            ok: Box::new(MirType::Void),
            err: Box::new(MirType::Enum(err_enum)),
        };
        let res_c_ty = self.lower_type(&res_mir_ty);
        let grow_fn = self.ensure_list_grow_helper(elem_ty);
        let cap_id = CExpr::Ident("cap".to_string());
        let body = vec![
            CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::Lt,
                    lhs: Box::new(cap_id.clone()),
                    rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
                },
                then_body: vec![CStmt::Expr(CExpr::Call {
                    callee: "proto_rt_trap".to_string(),
                    args: vec![
                        CExpr::Ident("file".to_string()),
                        CExpr::Ident("line".to_string()),
                        CExpr::StringLit("list capacity cannot be negative".to_string()),
                    ],
                })],
                else_body: Vec::new(),
            },
            CStmt::If {
                cond: CExpr::BoolNot(Box::new(CExpr::Call {
                    callee: grow_fn,
                    args: vec![CExpr::Ident("xs".to_string()), cap_id],
                })),
                then_body: vec![CStmt::Return(Some(alloc_err_expr(res_c_ty.clone())))],
                else_body: Vec::new(),
            },
            CStmt::Return(Some(CExpr::CompoundLit {
                ty: res_c_ty.clone(),
                init: Box::new(CInit::StructFields(vec![(
                    "tag".to_string(),
                    CInit::Expr(CExpr::IntLit(0, IntKind::I32)),
                )])),
            })),
        ];
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("xs".to_string(), CType::Ptr(Box::new(list_c_ty))),
                ("cap".to_string(), CType::Int(IntKind::Int)),
                ("file".to_string(), CType::ConstCharPtr),
                ("line".to_string(), CType::Int(IntKind::I32)),
            ],
            ret: res_c_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_ref_new_helper(&mut self, inner_ty: &MirType) -> String {
        let fn_name = format!("proto_rt_ref_new_{}", self.type_mangle(inner_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_alloc_fn = true;
        self.needs_trap = true;
        self.needs_stddef_h = true;
        let rc_name = self.ensure_rc_block(inner_ty);
        let rc_ty = CType::Named(rc_name);
        let rc_ptr_ty = CType::Ptr(Box::new(rc_ty.clone()));
        let inner_c = self.lower_type(inner_ty);
        let rc_id = CExpr::Ident("rc".to_string());
        let body = vec![
            CStmt::VarDecl {
                name: "rc".to_string(),
                ty: rc_ptr_ty.clone(),
                init: CInit::Expr(CExpr::Cast {
                    ty: rc_ptr_ty.clone(),
                    expr: Box::new(CExpr::Call {
                        callee: "proto_rt_alloc".to_string(),
                        args: vec![CExpr::SizeOf(rc_ty)],
                    }),
                }),
            },
            CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::Eq,
                    lhs: Box::new(rc_id.clone()),
                    rhs: Box::new(CExpr::Ident("NULL".to_string())),
                },
                then_body: vec![CStmt::Expr(CExpr::Call {
                    callee: "proto_rt_trap".to_string(),
                    args: vec![
                        CExpr::Ident("file".to_string()),
                        CExpr::Ident("line".to_string()),
                        CExpr::StringLit("out of memory".to_string()),
                    ],
                })],
                else_body: Vec::new(),
            },
            CStmt::Assign {
                lhs: field_access_ptr(rc_id.clone(), "strong"),
                rhs: CExpr::IntLit(1, IntKind::I64),
            },
            CStmt::Assign {
                lhs: field_access_ptr(rc_id.clone(), "weak"),
                rhs: CExpr::IntLit(1, IntKind::I64),
            },
            CStmt::Assign {
                lhs: field_access_ptr(rc_id.clone(), "val"),
                rhs: CExpr::Ident("val".to_string()),
            },
            CStmt::Return(Some(rc_id)),
        ];
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("val".to_string(), inner_c),
                ("file".to_string(), CType::ConstCharPtr),
                ("line".to_string(), CType::Int(IntKind::I32)),
            ],
            ret: rc_ptr_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_ref_clone_helper(&mut self, inner_ty: &MirType) -> String {
        let fn_name = format!("proto_rt_ref_clone_{}", self.type_mangle(inner_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_stddef_h = true;
        let rc_name = self.ensure_rc_block(inner_ty);
        let rc_ptr_ty = CType::Ptr(Box::new(CType::Named(rc_name)));
        let rc_id = CExpr::Ident("rc".to_string());
        let strong_f = field_access_ptr(rc_id.clone(), "strong");
        let body = vec![
            CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::NotEq,
                    lhs: Box::new(rc_id.clone()),
                    rhs: Box::new(CExpr::Ident("NULL".to_string())),
                },
                then_body: vec![CStmt::Assign {
                    lhs: strong_f.clone(),
                    rhs: CExpr::WrapArith {
                        op: CWrapOp::Add,
                        kind: IntKind::I64,
                        lhs: Box::new(strong_f),
                        rhs: Box::new(CExpr::IntLit(1, IntKind::I64)),
                    },
                }],
                else_body: Vec::new(),
            },
            CStmt::Return(Some(rc_id)),
        ];
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("rc".to_string(), rc_ptr_ty.clone())],
            ret: rc_ptr_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_ref_cow_helper(&mut self, inner_ty: &MirType) -> String {
        let fn_name = format!("proto_rt_ref_cow_{}", self.type_mangle(inner_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_alloc_fn = true;
        self.needs_trap = true;
        self.needs_stddef_h = true;
        let rc_name = self.ensure_rc_block(inner_ty);
        let rc_ty = CType::Named(rc_name);
        let rc_ptr_ty = CType::Ptr(Box::new(rc_ty.clone()));
        let p_id = CExpr::Ident("p".to_string());
        let old_id = CExpr::Ident("old_rc".to_string());
        let new_id = CExpr::Ident("new_rc".to_string());
        let cloned_val = if self.mir.is_copy_type(inner_ty) {
            field_access_ptr(old_id.clone(), "val")
        } else {
            let clone_fn = self.ensure_clone_helper(inner_ty);
            CExpr::Call {
                callee: clone_fn,
                args: vec![
                    field_access_ptr(old_id.clone(), "val"),
                    CExpr::Ident("file".to_string()),
                    CExpr::Ident("line".to_string()),
                ],
            }
        };
        let old_strong = field_access_ptr(old_id.clone(), "strong");
        let then_body = vec![
            CStmt::VarDecl {
                name: "new_rc".to_string(),
                ty: rc_ptr_ty.clone(),
                init: CInit::Expr(CExpr::Cast {
                    ty: rc_ptr_ty.clone(),
                    expr: Box::new(CExpr::Call {
                        callee: "proto_rt_alloc".to_string(),
                        args: vec![CExpr::SizeOf(rc_ty)],
                    }),
                }),
            },
            CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::Eq,
                    lhs: Box::new(new_id.clone()),
                    rhs: Box::new(CExpr::Ident("NULL".to_string())),
                },
                then_body: vec![CStmt::Expr(CExpr::Call {
                    callee: "proto_rt_trap".to_string(),
                    args: vec![
                        CExpr::Ident("file".to_string()),
                        CExpr::Ident("line".to_string()),
                        CExpr::StringLit("out of memory".to_string()),
                    ],
                })],
                else_body: Vec::new(),
            },
            CStmt::Assign {
                lhs: field_access_ptr(new_id.clone(), "strong"),
                rhs: CExpr::IntLit(1, IntKind::I64),
            },
            CStmt::Assign {
                lhs: field_access_ptr(new_id.clone(), "weak"),
                rhs: CExpr::IntLit(1, IntKind::I64),
            },
            CStmt::Assign {
                lhs: field_access_ptr(new_id.clone(), "val"),
                rhs: cloned_val,
            },
            CStmt::Assign {
                lhs: old_strong.clone(),
                rhs: CExpr::WrapArith {
                    op: CWrapOp::Sub,
                    kind: IntKind::I64,
                    lhs: Box::new(old_strong.clone()),
                    rhs: Box::new(CExpr::IntLit(1, IntKind::I64)),
                },
            },
            CStmt::Assign {
                lhs: CExpr::Deref(Box::new(p_id.clone())),
                rhs: new_id,
            },
        ];
        let body = vec![
            CStmt::VarDecl {
                name: "old_rc".to_string(),
                ty: rc_ptr_ty.clone(),
                init: CInit::Expr(CExpr::Deref(Box::new(p_id))),
            },
            CStmt::If {
                cond: CExpr::LogicalAnd(
                    Box::new(CExpr::Cmp {
                        op: CCmpOp::NotEq,
                        lhs: Box::new(old_id),
                        rhs: Box::new(CExpr::Ident("NULL".to_string())),
                    }),
                    Box::new(CExpr::Cmp {
                        op: CCmpOp::Gt,
                        lhs: Box::new(old_strong),
                        rhs: Box::new(CExpr::IntLit(1, IntKind::I64)),
                    }),
                ),
                then_body,
                else_body: Vec::new(),
            },
        ];
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("p".to_string(), CType::Ptr(Box::new(rc_ptr_ty))),
                ("file".to_string(), CType::ConstCharPtr),
                ("line".to_string(), CType::Int(IntKind::I32)),
            ],
            ret: CType::Void,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_weak_inc_helper(&mut self, inner_ty: &MirType) -> String {
        let fn_name = format!("proto_rt_weak_inc_{}", self.type_mangle(inner_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_stddef_h = true;
        let rc_name = self.ensure_rc_block(inner_ty);
        let rc_ptr_ty = CType::Ptr(Box::new(CType::Named(rc_name)));
        let rc_id = CExpr::Ident("rc".to_string());
        let weak_f = field_access_ptr(rc_id.clone(), "weak");
        let body = vec![
            CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::NotEq,
                    lhs: Box::new(rc_id.clone()),
                    rhs: Box::new(CExpr::Ident("NULL".to_string())),
                },
                then_body: vec![CStmt::Assign {
                    lhs: weak_f.clone(),
                    rhs: CExpr::WrapArith {
                        op: CWrapOp::Add,
                        kind: IntKind::I64,
                        lhs: Box::new(weak_f),
                        rhs: Box::new(CExpr::IntLit(1, IntKind::I64)),
                    },
                }],
                else_body: Vec::new(),
            },
            CStmt::Return(Some(rc_id)),
        ];
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("rc".to_string(), rc_ptr_ty.clone())],
            ret: rc_ptr_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_weak_upgrade_helper(&mut self, inner_ty: &MirType) -> String {
        let fn_name = format!("proto_rt_weak_upgrade_{}", self.type_mangle(inner_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_stddef_h = true;
        let rc_name = self.ensure_rc_block(inner_ty);
        let rc_ptr_ty = CType::Ptr(Box::new(CType::Named(rc_name)));
        let opt_ref_mir = MirType::Option(Box::new(MirType::Ref {
            inner: Box::new(inner_ty.clone()),
        }));
        let opt_c_ty = self.lower_type(&opt_ref_mir);
        let rc_id = CExpr::Ident("rc".to_string());
        let strong_f = field_access_ptr(rc_id.clone(), "strong");
        let body = vec![
            CStmt::If {
                cond: CExpr::LogicalAnd(
                    Box::new(CExpr::Cmp {
                        op: CCmpOp::NotEq,
                        lhs: Box::new(rc_id.clone()),
                        rhs: Box::new(CExpr::Ident("NULL".to_string())),
                    }),
                    Box::new(CExpr::Cmp {
                        op: CCmpOp::Gt,
                        lhs: Box::new(strong_f.clone()),
                        rhs: Box::new(CExpr::IntLit(0, IntKind::I64)),
                    }),
                ),
                then_body: vec![
                    CStmt::Assign {
                        lhs: strong_f.clone(),
                        rhs: CExpr::WrapArith {
                            op: CWrapOp::Add,
                            kind: IntKind::I64,
                            lhs: Box::new(strong_f),
                            rhs: Box::new(CExpr::IntLit(1, IntKind::I64)),
                        },
                    },
                    CStmt::Return(Some(CExpr::CompoundLit {
                        ty: opt_c_ty.clone(),
                        init: Box::new(CInit::StructFields(vec![
                            ("tag".to_string(), CInit::Expr(CExpr::IntLit(1, IntKind::I32))),
                            (
                                "data".to_string(),
                                CInit::StructFields(vec![(
                                    "some".to_string(),
                                    CInit::StructFields(vec![("f_0".to_string(), CInit::Expr(rc_id))]),
                                )]),
                            ),
                        ])),
                    })),
                ],
                else_body: Vec::new(),
            },
            CStmt::Return(Some(CExpr::CompoundLit {
                ty: opt_c_ty.clone(),
                init: Box::new(CInit::StructFields(vec![(
                    "tag".to_string(),
                    CInit::Expr(CExpr::IntLit(0, IntKind::I32)),
                )])),
            })),
        ];
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("rc".to_string(), rc_ptr_ty)],
            ret: opt_c_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_atomic_add_helper(&mut self, kind: IntKind) -> String {
        let fn_name = format!("proto_rt_atomic_add_{}", kind.name());
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let atomic_mir_ty = MirType::Atomic {
            inner: Box::new(MirType::Int(kind)),
        };
        let atomic_c_ty = self.lower_type(&atomic_mir_ty);
        let val_c_ty = CType::Int(kind);
        let a_id = CExpr::Ident("a".to_string());
        let val_f = field_access_ptr(a_id, "val");
        let delta_id = CExpr::Ident("delta".to_string());

        let mut params = vec![
            ("a".to_string(), CType::Ptr(Box::new(atomic_c_ty))),
            ("delta".to_string(), val_c_ty.clone()),
        ];
        let mut body = Vec::new();
        if !kind.is_wrapping() {
            self.helpers.insert(RuntimeHelper::CheckAdd(kind));
            params.push(("file".to_string(), CType::ConstCharPtr));
            params.push(("line".to_string(), CType::Int(IntKind::I32)));
            body.push(CStmt::Expr(CExpr::Call {
                callee: format!("proto_rt_check_add_{}", kind.name()),
                args: vec![
                    val_f.clone(),
                    delta_id.clone(),
                    CExpr::Ident("file".to_string()),
                    CExpr::Ident("line".to_string()),
                ],
            }));
        }
        body.push(CStmt::VarDecl {
            name: "old".to_string(),
            ty: val_c_ty.clone(),
            init: CInit::Expr(val_f.clone()),
        });
        body.push(CStmt::Assign {
            lhs: val_f,
            rhs: CExpr::WrapArith {
                op: CWrapOp::Add,
                kind,
                lhs: Box::new(CExpr::Ident("old".to_string())),
                rhs: Box::new(delta_id),
            },
        });
        body.push(CStmt::Return(Some(CExpr::Ident("old".to_string()))));

        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params,
            ret: val_c_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_lock_set_helper(&mut self, inner_ty: &MirType) -> String {
        let fn_name = format!("proto_rt_lock_set_{}", self.type_mangle(inner_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let lock_mir_ty = MirType::Lock {
            inner: Box::new(inner_ty.clone()),
        };
        let lock_c_ty = self.lower_type(&lock_mir_ty);
        let inner_c = self.lower_type(inner_ty);
        let l_id = CExpr::Ident("l".to_string());
        let val_f = field_access_ptr(l_id, "val");
        let mut body = Vec::new();
        if self.mir.needs_drop(inner_ty) {
            let inner_drop = self.ensure_drop_helper(inner_ty);
            body.push(CStmt::Expr(CExpr::Call {
                callee: inner_drop,
                args: vec![CExpr::AddrOf(Box::new(val_f.clone()))],
            }));
        }
        body.push(CStmt::Assign {
            lhs: val_f,
            rhs: CExpr::Ident("val".to_string()),
        });
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("l".to_string(), CType::Ptr(Box::new(lock_c_ty))),
                ("val".to_string(), inner_c),
            ],
            ret: CType::Void,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_lock_replace_helper(&mut self, inner_ty: &MirType) -> String {
        let fn_name = format!("proto_rt_lock_replace_{}", self.type_mangle(inner_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let lock_mir_ty = MirType::Lock {
            inner: Box::new(inner_ty.clone()),
        };
        let lock_c_ty = self.lower_type(&lock_mir_ty);
        let inner_c = self.lower_type(inner_ty);
        let l_id = CExpr::Ident("l".to_string());
        let val_f = field_access_ptr(l_id, "val");
        let body = vec![
            CStmt::VarDecl {
                name: "old".to_string(),
                ty: inner_c.clone(),
                init: CInit::Expr(val_f.clone()),
            },
            CStmt::Assign {
                lhs: val_f,
                rhs: CExpr::Ident("val".to_string()),
            },
            CStmt::Return(Some(CExpr::Ident("old".to_string()))),
        ];
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("l".to_string(), CType::Ptr(Box::new(lock_c_ty))),
                ("val".to_string(), inner_c.clone()),
            ],
            ret: inner_c,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_closure_env_drop(&mut self, fid: FnId) -> String {
        let fn_name = format!("proto_rt_drop_env_{}", fid.0);
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_free_fn = true;
        let is_own = self.mir.functions[fid.0].is_own_closure;
        let caps: Vec<MirType> = self.mir.functions[fid.0]
            .closure_captures
            .iter()
            .map(|c| c.ty.clone())
            .collect();
        let any_cap_needs_drop = is_own && caps.iter().any(|t| self.mir.needs_drop(t));
        let mut body = Vec::new();
        if any_cap_needs_drop {
            let env_name = self.ensure_closure_env_type(fid);
            let env_ptr_ty = CType::Ptr(Box::new(CType::Named(env_name)));
            body.push(CStmt::VarDecl {
                name: "e".to_string(),
                ty: env_ptr_ty.clone(),
                init: CInit::Expr(CExpr::Cast {
                    ty: env_ptr_ty,
                    expr: Box::new(CExpr::Ident("raw_env".to_string())),
                }),
            });
            for (i, cty) in caps.iter().enumerate().rev() {
                if self.mir.needs_drop(cty) {
                    let cdrop = self.ensure_drop_helper(cty);
                    body.push(CStmt::Expr(CExpr::Call {
                        callee: cdrop,
                        args: vec![CExpr::AddrOf(Box::new(field_access_ptr(
                            CExpr::Ident("e".to_string()),
                            &format!("cap_{i}"),
                        )))],
                    }));
                }
            }
            body.push(CStmt::Expr(CExpr::Call {
                callee: "proto_rt_free".to_string(),
                args: vec![CExpr::Ident("e".to_string())],
            }));
        } else {
            body.push(CStmt::Expr(CExpr::Call {
                callee: "proto_rt_free".to_string(),
                args: vec![CExpr::Ident("raw_env".to_string())],
            }));
        }
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("raw_env".to_string(), CType::VoidPtr)],
            ret: CType::Void,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_closure_maker(&mut self, fid: FnId, fn_ty: &MirType) -> String {
        let fn_name = format!("proto_rt_mk_closure_{}", fid.0);
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_alloc_fn = true;
        self.needs_trap = true;
        self.needs_stddef_h = true;
        let c_fn_ty = self.lower_type(fn_ty);
        let env_name = self.ensure_closure_env_type(fid);
        let env_ty = CType::Named(env_name);
        let env_ptr_ty = CType::Ptr(Box::new(env_ty.clone()));
        let drop_fn = self.ensure_closure_env_drop(fid);

        let is_own = self.mir.functions[fid.0].is_own_closure;
        let caps: Vec<MirType> = self.mir.functions[fid.0]
            .closure_captures
            .iter()
            .map(|c| c.ty.clone())
            .collect();
        let mut params = Vec::with_capacity(caps.len() + 2);
        for (i, cty) in caps.iter().enumerate() {
            let arg_ty = if is_own {
                self.lower_type(cty)
            } else {
                CType::Ptr(Box::new(self.lower_type(cty)))
            };
            params.push((format!("c_{i}"), arg_ty));
        }
        params.push(("file".to_string(), CType::ConstCharPtr));
        params.push(("line".to_string(), CType::Int(IntKind::I32)));

        let e_id = CExpr::Ident("e".to_string());
        let mut body = vec![
            CStmt::VarDecl {
                name: "e".to_string(),
                ty: env_ptr_ty.clone(),
                init: CInit::Expr(CExpr::Cast {
                    ty: env_ptr_ty,
                    expr: Box::new(CExpr::Call {
                        callee: "proto_rt_alloc".to_string(),
                        args: vec![CExpr::SizeOf(env_ty)],
                    }),
                }),
            },
            CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::Eq,
                    lhs: Box::new(e_id.clone()),
                    rhs: Box::new(CExpr::Ident("NULL".to_string())),
                },
                then_body: vec![CStmt::Expr(CExpr::Call {
                    callee: "proto_rt_trap".to_string(),
                    args: vec![
                        CExpr::Ident("file".to_string()),
                        CExpr::Ident("line".to_string()),
                        CExpr::StringLit("out of memory".to_string()),
                    ],
                })],
                else_body: Vec::new(),
            },
        ];
        for i in 0..caps.len() {
            body.push(CStmt::Assign {
                lhs: field_access_ptr(e_id.clone(), &format!("cap_{i}")),
                rhs: CExpr::Ident(format!("c_{i}")),
            });
        }
        body.push(CStmt::Return(Some(CExpr::CompoundLit {
            ty: c_fn_ty.clone(),
            init: Box::new(CInit::StructFields(vec![
                (
                    "fn".to_string(),
                    CInit::Expr(CExpr::Ident(self.fn_c_names[fid.0].clone())),
                ),
                (
                    "env".to_string(),
                    CInit::Expr(CExpr::Cast {
                        ty: CType::VoidPtr,
                        expr: Box::new(e_id),
                    }),
                ),
                ("drop".to_string(), CInit::Expr(CExpr::Ident(drop_fn))),
            ])),
        })));

        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params,
            ret: c_fn_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_fn_thunk(&mut self, fid: FnId) -> String {
        let fn_name = format!("proto_rt_thunk_{}", fid.0);
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let target_name = self.fn_c_names[fid.0].clone();
        let ret_mir = self.mir.functions[fid.0].return_type.clone();
        let param_mir_tys: Vec<MirType> = self.mir.functions[fid.0]
            .params
            .iter()
            .map(|&pid| self.mir.functions[fid.0].locals[pid.0].ty.clone())
            .collect();
        let ret_c = self.lower_type(&ret_mir);
        let mut params = vec![("proto_env".to_string(), CType::VoidPtr)];
        let mut call_args = Vec::with_capacity(param_mir_tys.len());
        for (i, pty) in param_mir_tys.iter().enumerate() {
            let pname = format!("a_{i}");
            params.push((pname.clone(), self.lower_type(pty)));
            call_args.push(CExpr::Ident(pname));
        }
        let call = CExpr::Call {
            callee: target_name,
            args: call_args,
        };
        let body = if ret_mir == MirType::Void {
            vec![CStmt::Expr(call)]
        } else {
            vec![CStmt::Return(Some(call))]
        };
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params,
            ret: ret_c,
            locals: Vec::new(),
            unused_params: vec!["proto_env".to_string()],
            body,
        });
        fn_name
    }

    // -------------------------------------------------------------------------
    // Equality & String Helpers
    // -------------------------------------------------------------------------

    fn emit_tagged_eq(
        &mut self,
        ty: &MirType,
        lhs: CExpr,
        rhs: CExpr,
        negate: bool,
    ) -> CExpr {
        if let MirType::Enum(eid) = ty
            && self.mir.enums[eid.0]
                .variants
                .iter()
                .all(|v| v.fields.is_empty())
        {
            return CExpr::Cmp {
                op: if negate { CCmpOp::NotEq } else { CCmpOp::Eq },
                lhs: Box::new(field_access(lhs, "tag")),
                rhs: Box::new(field_access(rhs, "tag")),
            };
        }

        let helper_name = self.ensure_tagged_eq_helper(ty);
        let call = CExpr::Call {
            callee: helper_name,
            args: vec![lhs, rhs],
        };
        if negate {
            CExpr::BoolNot(Box::new(call))
        } else {
            call
        }
    }

    fn ensure_tagged_eq_helper(&mut self, ty: &MirType) -> String {
        let mangle = self.type_mangle(ty);
        let fn_name = format!("proto_rt_eq_{mangle}");
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }

        let c_ty = self.lower_type(ty);
        let a_expr = CExpr::Ident("a".to_string());
        let b_expr = CExpr::Ident("b".to_string());

        let mut body = Vec::new();
        body.push(CStmt::IfGoto {
            cond: CExpr::Cmp {
                op: CCmpOp::NotEq,
                lhs: Box::new(field_access(a_expr.clone(), "tag")),
                rhs: Box::new(field_access(b_expr.clone(), "tag")),
            },
            then_label: "ne".to_string(),
            else_label: "v0".to_string(),
        });

        struct EqVariant {
            tag: i128,
            member: String,
            fields: Vec<(String, MirType)>,
        }

        let variants: Vec<EqVariant> = match ty {
            MirType::Enum(eid) => self.mir.enums[eid.0]
                .variants
                .iter()
                .enumerate()
                .map(|(idx, v)| EqVariant {
                    tag: i128::try_from(idx).unwrap_or(0),
                    member: format!("v_{idx}"),
                    fields: v
                        .fields
                        .iter()
                        .map(|f| (format!("f_{}", f.name), f.ty.clone()))
                        .collect(),
                })
                .collect(),
            MirType::Option(inner) => {
                let mut vs = vec![EqVariant {
                    tag: 0,
                    member: String::new(),
                    fields: Vec::new(),
                }];
                if **inner != MirType::Void {
                    vs.push(EqVariant {
                        tag: 1,
                        member: "some".to_string(),
                        fields: vec![("f_0".to_string(), (**inner).clone())],
                    });
                }
                vs
            }
            MirType::Result { ok, err } => {
                let mut vs = Vec::new();
                if **ok != MirType::Void {
                    vs.push(EqVariant {
                        tag: 0,
                        member: "ok".to_string(),
                        fields: vec![("f_0".to_string(), (**ok).clone())],
                    });
                } else {
                    vs.push(EqVariant {
                        tag: 0,
                        member: String::new(),
                        fields: Vec::new(),
                    });
                }
                if **err != MirType::Void {
                    vs.push(EqVariant {
                        tag: 1,
                        member: "err".to_string(),
                        fields: vec![("f_0".to_string(), (**err).clone())],
                    });
                } else {
                    vs.push(EqVariant {
                        tag: 1,
                        member: String::new(),
                        fields: Vec::new(),
                    });
                }
                vs
            }
            _ => Vec::new(),
        };

        for (i, v) in variants.iter().enumerate() {
            let tag = v.tag;
            let member = &v.member;
            let fields = &v.fields;
            body.push(CStmt::Label(format!("v{i}")));
            let next_label = if i + 1 < variants.len() {
                format!("v{}", i + 1)
            } else {
                "ok".to_string()
            };
            if fields.is_empty() {
                body.push(CStmt::IfGoto {
                    cond: CExpr::Cmp {
                        op: CCmpOp::Eq,
                        lhs: Box::new(field_access(a_expr.clone(), "tag")),
                        rhs: Box::new(CExpr::IntLit(tag, IntKind::Int)),
                    },
                    then_label: "ok".to_string(),
                    else_label: next_label,
                });
            } else {
                let body_label = format!("c{i}");
                body.push(CStmt::IfGoto {
                    cond: CExpr::Cmp {
                        op: CCmpOp::Eq,
                        lhs: Box::new(field_access(a_expr.clone(), "tag")),
                        rhs: Box::new(CExpr::IntLit(tag, IntKind::Int)),
                    },
                    then_label: body_label.clone(),
                    else_label: next_label,
                });
                body.push(CStmt::Label(body_label));
                let a_v = field_access(field_access(a_expr.clone(), "data"), member);
                let b_v = field_access(field_access(b_expr.clone(), "data"), member);
                for (fi, (fname, fty)) in fields.iter().enumerate() {
                    let fa = field_access(a_v.clone(), fname);
                    let fb = field_access(b_v.clone(), fname);
                    let eq_expr = self.emit_value_eq(fty, fa, fb);
                    let cont_label = if fi + 1 < fields.len() {
                        format!("c{i}_f{}", fi + 1)
                    } else {
                        "ok".to_string()
                    };
                    body.push(CStmt::IfGoto {
                        cond: eq_expr,
                        then_label: cont_label.clone(),
                        else_label: "ne".to_string(),
                    });
                    if fi + 1 < fields.len() {
                        body.push(CStmt::Label(cont_label));
                    }
                }
            }
        }

        body.push(CStmt::Label("ok".to_string()));
        body.push(CStmt::Return(Some(CExpr::BoolLit(true))));
        body.push(CStmt::Label("ne".to_string()));
        body.push(CStmt::Return(Some(CExpr::BoolLit(false))));

        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("a".to_string(), c_ty.clone()), ("b".to_string(), c_ty)],
            ret: CType::Bool,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_str_data_helper(&mut self) -> String {
        let fn_name = "proto_rt_str_data".to_string();
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.ensure_str_type();
        self.needs_stddef_h = true;
        let str_ty = CType::Named("proto_rt_str".to_string());
        let s_expr = CExpr::Ident("s".to_string());
        let data_expr = field_access(s_expr, "data");
        let body = vec![CStmt::Return(Some(CExpr::Ternary {
            cond: Box::new(CExpr::Cmp {
                op: CCmpOp::NotEq,
                lhs: Box::new(data_expr.clone()),
                rhs: Box::new(CExpr::Ident("NULL".to_string())),
            }),
            then_expr: Box::new(data_expr),
            else_expr: Box::new(CExpr::StringLit(String::new())),
        }))];
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("s".to_string(), str_ty)],
            ret: CType::ConstCharPtr,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_str_eq_helper(&mut self) -> String {
        let fn_name = "proto_rt_str_eq".to_string();
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.ensure_str_type();
        self.needs_string_h = true;
        let str_ty = CType::Named("proto_rt_str".to_string());
        let a = CExpr::Ident("a".to_string());
        let b = CExpr::Ident("b".to_string());
        let a_len = field_access(a.clone(), "len");
        let b_len = field_access(b.clone(), "len");
        let memcmp = CExpr::Call {
            callee: "memcmp".to_string(),
            args: vec![
                field_access(a, "data"),
                field_access(b, "data"),
                CExpr::CastToSize(Box::new(a_len.clone())),
            ],
        };
        let body = vec![
            CStmt::IfGoto {
                cond: CExpr::Cmp {
                    op: CCmpOp::NotEq,
                    lhs: Box::new(a_len.clone()),
                    rhs: Box::new(b_len),
                },
                then_label: "ne".to_string(),
                else_label: "len_ok".to_string(),
            },
            CStmt::Label("len_ok".to_string()),
            CStmt::IfGoto {
                cond: CExpr::Cmp {
                    op: CCmpOp::Eq,
                    lhs: Box::new(a_len),
                    rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
                },
                then_label: "ok".to_string(),
                else_label: "cmp".to_string(),
            },
            CStmt::Label("cmp".to_string()),
            CStmt::Return(Some(CExpr::Cmp {
                op: CCmpOp::Eq,
                lhs: Box::new(memcmp),
                rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
            })),
            CStmt::Label("ok".to_string()),
            CStmt::Return(Some(CExpr::BoolLit(true))),
            CStmt::Label("ne".to_string()),
            CStmt::Return(Some(CExpr::BoolLit(false))),
        ];
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("a".to_string(), str_ty.clone()), ("b".to_string(), str_ty)],
            ret: CType::Bool,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn emit_value_eq(&mut self, ty: &MirType, lhs: CExpr, rhs: CExpr) -> CExpr {
        match ty {
            MirType::String => {
                let fn_name = self.ensure_str_eq_helper();
                CExpr::Call {
                    callee: fn_name,
                    args: vec![lhs, rhs],
                }
            }
            MirType::Struct(sid) => self.emit_struct_eq(*sid, lhs, rhs, false),
            MirType::Array { len, elem } => self.emit_array_eq(*len, elem, lhs, rhs, false),
            MirType::View { elem } => self.emit_view_eq(elem, lhs, rhs, false),
            MirType::List { elem } => self.emit_list_eq(elem, lhs, rhs),
            MirType::Ref { inner } => self.emit_ref_eq(inner, lhs, rhs),
            MirType::Enum(_) | MirType::Option(_) | MirType::Result { .. } => {
                self.emit_tagged_eq(ty, lhs, rhs, false)
            }
            _ => CExpr::Cmp {
                op: CCmpOp::Eq,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            },
        }
    }

    fn emit_ref_eq(&mut self, inner: &MirType, lhs: CExpr, rhs: CExpr) -> CExpr {
        let mir_ty = MirType::Ref {
            inner: Box::new(inner.clone()),
        };
        let fn_name = self.ensure_ref_eq_helper(inner, &mir_ty);
        CExpr::Call {
            callee: fn_name,
            args: vec![lhs, rhs],
        }
    }

    fn ensure_ref_eq_helper(&mut self, inner: &MirType, mir_ty: &MirType) -> String {
        let fn_name = format!("proto_rt_eq_{}", self.type_mangle(mir_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_stddef_h = true;
        let c_ty = self.lower_type(mir_ty);
        let a_id = CExpr::Ident("a".to_string());
        let b_id = CExpr::Ident("b".to_string());
        let val_eq = self.emit_value_eq(
            inner,
            field_access_ptr(a_id.clone(), "val"),
            field_access_ptr(b_id.clone(), "val"),
        );
        let body = vec![
            CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::Eq,
                    lhs: Box::new(a_id.clone()),
                    rhs: Box::new(b_id.clone()),
                },
                then_body: vec![CStmt::Return(Some(CExpr::BoolLit(true)))],
                else_body: Vec::new(),
            },
            CStmt::If {
                cond: CExpr::LogicalOr(
                    Box::new(CExpr::Cmp {
                        op: CCmpOp::Eq,
                        lhs: Box::new(a_id),
                        rhs: Box::new(CExpr::Ident("NULL".to_string())),
                    }),
                    Box::new(CExpr::Cmp {
                        op: CCmpOp::Eq,
                        lhs: Box::new(b_id),
                        rhs: Box::new(CExpr::Ident("NULL".to_string())),
                    }),
                ),
                then_body: vec![CStmt::Return(Some(CExpr::BoolLit(false)))],
                else_body: Vec::new(),
            },
            CStmt::Return(Some(val_eq)),
        ];
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("a".to_string(), c_ty.clone()), ("b".to_string(), c_ty)],
            ret: CType::Bool,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn emit_list_eq(&mut self, elem: &MirType, lhs: CExpr, rhs: CExpr) -> CExpr {
        let mir_ty = MirType::List {
            elem: Box::new(elem.clone()),
        };
        let fn_name = self.ensure_view_or_list_eq_helper(elem, &mir_ty);
        CExpr::Call {
            callee: fn_name,
            args: vec![lhs, rhs],
        }
    }

    fn emit_struct_eq(
        &mut self,
        sid: StructId,
        lhs: CExpr,
        rhs: CExpr,
        negate: bool,
    ) -> CExpr {
        let mir_ty = MirType::Struct(sid);
        let fn_name = self.ensure_struct_eq_helper(sid, &mir_ty);
        let call = CExpr::Call {
            callee: fn_name,
            args: vec![lhs, rhs],
        };
        if negate {
            CExpr::BoolNot(Box::new(call))
        } else {
            call
        }
    }

    fn ensure_struct_eq_helper(&mut self, sid: StructId, mir_ty: &MirType) -> String {
        let fn_name = format!("proto_rt_eq_{}", self.type_mangle(mir_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let c_ty = self.lower_type(mir_ty);
        let fields = self.mir.structs[sid.0].fields.clone();
        let a_expr = CExpr::Ident("a".to_string());
        let b_expr = CExpr::Ident("b".to_string());

        let (body, unused_params) = if fields.is_empty() {
            (
                vec![CStmt::Return(Some(CExpr::BoolLit(true)))],
                vec!["a".to_string(), "b".to_string()],
            )
        } else {
            let mut stmts = Vec::new();
            for (fi, fdef) in fields.iter().enumerate() {
                let fname = format!("f_{}", fdef.name);
                let fa = field_access(a_expr.clone(), &fname);
                let fb = field_access(b_expr.clone(), &fname);
                let eq_expr = self.emit_value_eq(&fdef.ty, fa, fb);
                let next_label = if fi + 1 < fields.len() {
                    format!("f{}", fi + 1)
                } else {
                    "ok".to_string()
                };
                stmts.push(CStmt::IfGoto {
                    cond: eq_expr,
                    then_label: next_label.clone(),
                    else_label: "ne".to_string(),
                });
                if fi + 1 < fields.len() {
                    stmts.push(CStmt::Label(next_label));
                }
            }
            stmts.push(CStmt::Label("ok".to_string()));
            stmts.push(CStmt::Return(Some(CExpr::BoolLit(true))));
            stmts.push(CStmt::Label("ne".to_string()));
            stmts.push(CStmt::Return(Some(CExpr::BoolLit(false))));
            (stmts, Vec::new())
        };

        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("a".to_string(), c_ty.clone()), ("b".to_string(), c_ty)],
            ret: CType::Bool,
            locals: Vec::new(),
            unused_params,
            body,
        });
        fn_name
    }

    fn emit_array_eq(
        &mut self,
        len: usize,
        elem: &MirType,
        lhs: CExpr,
        rhs: CExpr,
        negate: bool,
    ) -> CExpr {
        let mir_ty = MirType::Array {
            len,
            elem: Box::new(elem.clone()),
        };
        let fn_name = self.ensure_array_eq_helper(len, elem, &mir_ty);
        let call = CExpr::Call {
            callee: fn_name,
            args: vec![lhs, rhs],
        };
        if negate {
            CExpr::BoolNot(Box::new(call))
        } else {
            call
        }
    }

    fn build_indexed_eq_loop(&mut self, elem: &MirType, len_expr: CExpr) -> Vec<CStmt> {
        let i_expr = CExpr::Ident("i".to_string());
        let a_elem = CExpr::Index {
            arr: Box::new(field_access(CExpr::Ident("a".to_string()), "data")),
            index: Box::new(i_expr.clone()),
        };
        let b_elem = CExpr::Index {
            arr: Box::new(field_access(CExpr::Ident("b".to_string()), "data")),
            index: Box::new(i_expr.clone()),
        };
        let eq_expr = self.emit_value_eq(elem, a_elem, b_elem);
        vec![
            CStmt::Label("loop".to_string()),
            CStmt::IfGoto {
                cond: CExpr::Cmp {
                    op: CCmpOp::Lt,
                    lhs: Box::new(i_expr.clone()),
                    rhs: Box::new(len_expr),
                },
                then_label: "body".to_string(),
                else_label: "ok".to_string(),
            },
            CStmt::Label("body".to_string()),
            CStmt::IfGoto {
                cond: eq_expr,
                then_label: "step".to_string(),
                else_label: "ne".to_string(),
            },
            CStmt::Label("step".to_string()),
            CStmt::Assign {
                lhs: i_expr.clone(),
                rhs: CExpr::WrapArith {
                    op: CWrapOp::Add,
                    kind: IntKind::Int,
                    lhs: Box::new(i_expr),
                    rhs: Box::new(CExpr::IntLit(1, IntKind::Int)),
                },
            },
            CStmt::Goto("loop".to_string()),
            CStmt::Label("ok".to_string()),
            CStmt::Return(Some(CExpr::BoolLit(true))),
            CStmt::Label("ne".to_string()),
            CStmt::Return(Some(CExpr::BoolLit(false))),
        ]
    }

    fn ensure_array_eq_helper(
        &mut self,
        len: usize,
        elem: &MirType,
        mir_ty: &MirType,
    ) -> String {
        let fn_name = format!("proto_rt_eq_{}", self.type_mangle(mir_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let c_ty = self.lower_type(mir_ty);
        if len == 0 {
            self.push_rt_helper(CFn {
                is_static: true,
                is_inline: false,
                name: fn_name.clone(),
                params: vec![("a".to_string(), c_ty.clone()), ("b".to_string(), c_ty)],
                ret: CType::Bool,
                locals: Vec::new(),
                unused_params: vec!["a".to_string(), "b".to_string()],
                body: vec![CStmt::Return(Some(CExpr::BoolLit(true)))],
            });
            return fn_name;
        }

        let body = self.build_indexed_eq_loop(
            elem,
            CExpr::IntLit(i128::try_from(len).unwrap_or(0), IntKind::Int),
        );
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("a".to_string(), c_ty.clone()), ("b".to_string(), c_ty)],
            ret: CType::Bool,
            locals: vec![("i".to_string(), CType::Int(IntKind::Int))],
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn emit_view_eq(
        &mut self,
        elem: &MirType,
        lhs: CExpr,
        rhs: CExpr,
        negate: bool,
    ) -> CExpr {
        let mir_ty = MirType::View {
            elem: Box::new(elem.clone()),
        };
        let fn_name = self.ensure_view_or_list_eq_helper(elem, &mir_ty);
        let call = CExpr::Call {
            callee: fn_name,
            args: vec![lhs, rhs],
        };
        if negate {
            CExpr::BoolNot(Box::new(call))
        } else {
            call
        }
    }

    fn ensure_view_or_list_eq_helper(&mut self, elem: &MirType, mir_ty: &MirType) -> String {
        let fn_name = format!("proto_rt_eq_{}", self.type_mangle(mir_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let c_ty = self.lower_type(mir_ty);
        let a_len = field_access(CExpr::Ident("a".to_string()), "len");
        let b_len = field_access(CExpr::Ident("b".to_string()), "len");
        let mut body = vec![CStmt::IfGoto {
            cond: CExpr::Cmp {
                op: CCmpOp::NotEq,
                lhs: Box::new(a_len.clone()),
                rhs: Box::new(b_len),
            },
            then_label: "ne".to_string(),
            else_label: "loop".to_string(),
        }];
        body.extend(self.build_indexed_eq_loop(elem, a_len));
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("a".to_string(), c_ty.clone()), ("b".to_string(), c_ty)],
            ret: CType::Bool,
            locals: vec![("i".to_string(), CType::Int(IntKind::Int))],
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }
}

fn zero_expr_for_type(ty: &CType) -> CExpr {
    match ty {
        CType::Bool => CExpr::BoolLit(false),
        CType::Int(k) => CExpr::IntLit(0, *k),
        CType::CInt | CType::Void | CType::Size => CExpr::IntLit(0, IntKind::Int),
        CType::ConstCharPtr | CType::VoidPtr | CType::DropFnPtr | CType::Ptr(_) => {
            CExpr::Ident("NULL".to_string())
        }
        CType::Named(_) => CExpr::CompoundLit {
            ty: ty.clone(),
            init: Box::new(CInit::Zero),
        },
    }
}

fn alloc_err_expr(res_c_ty: CType) -> CExpr {
    CExpr::CompoundLit {
        ty: res_c_ty,
        init: Box::new(CInit::StructFields(vec![
            ("tag".to_string(), CInit::Expr(CExpr::IntLit(1, IntKind::I32))),
            (
                "data".to_string(),
                CInit::StructFields(vec![(
                    "err".to_string(),
                    CInit::StructFields(vec![(
                        "f_0".to_string(),
                        CInit::StructFields(vec![(
                            "tag".to_string(),
                            CInit::Expr(CExpr::IntLit(0, IntKind::I32)),
                        )]),
                    )]),
                )]),
            ),
        ])),
    }
}

fn rvalue_has_side_effect(rv: &Rvalue) -> bool {
    matches!(
        rv,
        Rvalue::ListPop { .. }
            | Rvalue::ListTryPush { .. }
            | Rvalue::ListTryReserve { .. }
            | Rvalue::AtomicAdd { .. }
            | Rvalue::LockReplace { .. }
    )
}

fn place_indexes_zero_array(place: &Place) -> bool {
    place.projections.iter().any(|p| {
        matches!(
            p,
            Projection::Index {
                container: IndexContainer::FixedArray(0),
                ..
            }
        )
    })
}

fn operand_indexes_zero_array(op: &Operand) -> bool {
    match op {
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => place_indexes_zero_array(p),
        _ => false,
    }
}

fn rvalue_indexes_zero_array(rv: &Rvalue) -> bool {
    match rv {
        Rvalue::Use(op)
        | Rvalue::Unary { operand: op, .. }
        | Rvalue::Widen { operand: op, .. }
        | Rvalue::Convert { operand: op, .. }
        | Rvalue::OptionSome(op)
        | Rvalue::ResultErr(op)
        | Rvalue::RefNew { value: op, .. }
        | Rvalue::AtomicNew { value: op, .. }
        | Rvalue::LockNew { value: op, .. } => operand_indexes_zero_array(op),
        Rvalue::ResultOk(opt) => opt.as_ref().is_some_and(operand_indexes_zero_array),
        Rvalue::Binary { lhs, rhs, .. } | Rvalue::RefSame { lhs, rhs, .. } => {
            operand_indexes_zero_array(lhs) || operand_indexes_zero_array(rhs)
        }
        Rvalue::ArrayToView { place, .. }
        | Rvalue::ListToView { place, .. }
        | Rvalue::Len { place, .. }
        | Rvalue::ReadTag(place)
        | Rvalue::ReadPayload { place, .. }
        | Rvalue::AddrOfPayload { place, .. }
        | Rvalue::ListPop { place, .. }
        | Rvalue::ListClone { place, .. }
        | Rvalue::ListTryClone { place, .. }
        | Rvalue::RefClone { place, .. }
        | Rvalue::RefGet { place, .. }
        | Rvalue::WeakNew { place, .. }
        | Rvalue::WeakUpgrade { place, .. }
        | Rvalue::WeakClone { place, .. }
        | Rvalue::AtomicLoad { place, .. }
        | Rvalue::LockGet { place, .. } => place_indexes_zero_array(place),
        Rvalue::ListTryPush { place, value, .. } | Rvalue::LockReplace { place, value, .. } => {
            place_indexes_zero_array(place) || operand_indexes_zero_array(value)
        }
        Rvalue::ListTryReserve { place, cap, .. } => {
            place_indexes_zero_array(place) || operand_indexes_zero_array(cap)
        }
        Rvalue::AtomicAdd { place, delta, .. } => {
            place_indexes_zero_array(place) || operand_indexes_zero_array(delta)
        }
        Rvalue::Slice {
            place, start, end, ..
        } => {
            place_indexes_zero_array(place)
                || operand_indexes_zero_array(start)
                || operand_indexes_zero_array(end)
        }
        Rvalue::ArrayLit { elems, .. } | Rvalue::EnumLit { args: elems, .. } => {
            elems.iter().any(operand_indexes_zero_array)
        }
        Rvalue::StructLit { fields, .. } => {
            fields.iter().any(|(_, op)| operand_indexes_zero_array(op))
        }
        Rvalue::MakeClosure { captures, .. } => captures
            .iter()
            .any(|c| operand_indexes_zero_array(&c.operand)),
        Rvalue::ArrayZero { .. } | Rvalue::ListZero { .. } | Rvalue::OptionNone => false,
    }
}

fn local_c_name(loc: &proto_mir::MirLocal) -> String {
    if loc.is_temp {
        loc.name.clone()
    } else if loc.is_param {
        if loc.name == "_" {
            format!("p___{}", loc.id.0)
        } else {
            format!("p_{}", loc.name)
        }
    } else {
        format!("v_{}_{}", loc.name, loc.id.0)
    }
}

fn operand_int_kind(f: &MirFn, op: &Operand) -> Option<IntKind> {
    match op {
        Operand::ConstInt(_, k) => Some(*k),
        Operand::Copy(p) | Operand::Move(p) => p.ty.as_int(),
        Operand::ConstRef(_)
        | Operand::ConstBool(_)
        | Operand::ConstString(_)
        | Operand::AddrOf(_)
        | Operand::FnRef(_) => {
            let _ = f;
            None
        }
    }
}

fn collect_reachable_fns(mir: &MirModule, entry: FnId) -> HashSet<FnId> {
    let mut reachable = HashSet::new();
    let mut stack = vec![entry];
    for g in &mir.globals {
        stack.push(g.init_fn);
    }
    while let Some(fid) = stack.pop() {
        if !reachable.insert(fid) {
            continue;
        }
        let f = &mir.functions[fid.0];
        for bb in &f.blocks {
            for stmt in &bb.stmts {
                match stmt {
                    MirStmt::Call { callee, args, .. } => {
                        if !reachable.contains(callee) {
                            stack.push(*callee);
                        }
                        for a in args {
                            collect_operand_fn_refs(a, &reachable, &mut stack);
                        }
                    }
                    MirStmt::CallIndirect { callee, args, .. } => {
                        collect_operand_fn_refs(callee, &reachable, &mut stack);
                        for a in args {
                            collect_operand_fn_refs(a, &reachable, &mut stack);
                        }
                    }
                    MirStmt::Assign { rvalue, .. } => {
                        collect_rvalue_fn_refs(rvalue, &reachable, &mut stack);
                    }
                    MirStmt::ListPush { value, .. }
                    | MirStmt::AtomicStore { value, .. }
                    | MirStmt::LockSet { value, .. } => {
                        collect_operand_fn_refs(value, &reachable, &mut stack);
                    }
                    MirStmt::ListTruncate { new_len, .. } => {
                        collect_operand_fn_refs(new_len, &reachable, &mut stack);
                    }
                    MirStmt::ListReserve { cap, .. } => {
                        collect_operand_fn_refs(cap, &reachable, &mut stack);
                    }
                    MirStmt::Print { parts } => {
                        for p in parts {
                            if let MirPrintPart::Value { operand, .. } = p {
                                collect_operand_fn_refs(operand, &reachable, &mut stack);
                            }
                        }
                    }
                    MirStmt::Check { fact, proved, .. } if !*proved => {
                        if let CheckFact::Panic { parts } = fact.as_ref() {
                            for p in parts {
                                if let MirPrintPart::Value { operand, .. } = p {
                                    collect_operand_fn_refs(operand, &reachable, &mut stack);
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            if let Terminator::Return(Some(op)) = &bb.terminator {
                collect_operand_fn_refs(op, &reachable, &mut stack);
            }
        }
    }
    reachable
}

fn collect_operand_fn_refs(op: &Operand, reachable: &HashSet<FnId>, stack: &mut Vec<FnId>) {
    if let Operand::FnRef(fid) = op
        && !reachable.contains(fid)
    {
        stack.push(*fid);
    }
}

fn collect_rvalue_fn_refs(rv: &Rvalue, reachable: &HashSet<FnId>, stack: &mut Vec<FnId>) {
    match rv {
        Rvalue::MakeClosure {
            fn_id, captures, ..
        } => {
            if !reachable.contains(fn_id) {
                stack.push(*fn_id);
            }
            for c in captures {
                collect_operand_fn_refs(&c.operand, reachable, stack);
            }
        }
        Rvalue::Use(op)
        | Rvalue::Unary { operand: op, .. }
        | Rvalue::Widen { operand: op, .. }
        | Rvalue::Convert { operand: op, .. }
        | Rvalue::OptionSome(op)
        | Rvalue::ResultErr(op)
        | Rvalue::RefNew { value: op, .. }
        | Rvalue::AtomicNew { value: op, .. }
        | Rvalue::LockNew { value: op, .. }
        | Rvalue::ListTryPush { value: op, .. }
        | Rvalue::LockReplace { value: op, .. } => {
            collect_operand_fn_refs(op, reachable, stack);
        }
        Rvalue::ResultOk(Some(op)) => collect_operand_fn_refs(op, reachable, stack),
        Rvalue::Binary { lhs, rhs, .. } | Rvalue::RefSame { lhs, rhs, .. } => {
            collect_operand_fn_refs(lhs, reachable, stack);
            collect_operand_fn_refs(rhs, reachable, stack);
        }
        Rvalue::ArrayLit { elems, .. } | Rvalue::EnumLit { args: elems, .. } => {
            for e in elems {
                collect_operand_fn_refs(e, reachable, stack);
            }
        }
        Rvalue::StructLit { fields, .. } => {
            for (_, op) in fields {
                collect_operand_fn_refs(op, reachable, stack);
            }
        }
        _ => {}
    }
}

fn collect_live_locals(f: &MirFn) -> HashSet<MirLocalId> {
    let mut live = HashSet::new();
    let own_caps: HashSet<MirLocalId> = if f.is_own_closure {
        f.closure_captures.iter().map(|c| c.local).collect()
    } else {
        HashSet::new()
    };

    // Seed with all locals read by root side effects (calls, checks, prints, drops, mutations,
    // terminators, and writes through pointers, globals, projections, or own-closure captures).
    for bb in &f.blocks {
        for stmt in &bb.stmts {
            match stmt {
                MirStmt::Assign { place, rvalue, .. } => {
                    let is_root_write = match place.base {
                        PlaceBase::Deref(_) | PlaceBase::Global(_) => true,
                        PlaceBase::Local(id) => {
                            !place.projections.is_empty() || own_caps.contains(&id)
                        }
                    };
                    if is_root_write {
                        visit_place(place, &mut live);
                        visit_rvalue(rvalue, &mut live);
                    } else if rvalue_has_side_effect(rvalue) {
                        visit_rvalue(rvalue, &mut live);
                    }
                }
                MirStmt::Check { fact, proved, .. } => {
                    if !*proved {
                        visit_check_fact(fact, &mut live);
                    }
                }
                MirStmt::Call { dest, args, .. } => {
                    if let Some(d) = dest
                        && (matches!(d.base, PlaceBase::Deref(_) | PlaceBase::Global(_))
                            || !d.projections.is_empty()
                            || matches!(d.base, PlaceBase::Local(id) if own_caps.contains(&id)))
                    {
                        visit_place(d, &mut live);
                    }
                    for a in args {
                        visit_operand(a, &mut live);
                    }
                }
                MirStmt::CallIndirect {
                    dest, callee, args, ..
                } => {
                    if let Some(d) = dest
                        && (matches!(d.base, PlaceBase::Deref(_) | PlaceBase::Global(_))
                            || !d.projections.is_empty()
                            || matches!(d.base, PlaceBase::Local(id) if own_caps.contains(&id)))
                    {
                        visit_place(d, &mut live);
                    }
                    visit_operand(callee, &mut live);
                    for a in args {
                        visit_operand(a, &mut live);
                    }
                }
                MirStmt::ListPush { place, value, .. }
                | MirStmt::AtomicStore { place, value, .. }
                | MirStmt::LockSet { place, value, .. } => {
                    visit_place(place, &mut live);
                    visit_operand(value, &mut live);
                }
                MirStmt::ListTruncate { place, new_len, .. } => {
                    visit_place(place, &mut live);
                    visit_operand(new_len, &mut live);
                }
                MirStmt::ListReserve { place, cap, .. } => {
                    visit_place(place, &mut live);
                    visit_operand(cap, &mut live);
                }
                MirStmt::ListClear { place, .. }
                | MirStmt::RefCow { place, .. }
                | MirStmt::Drop { place, .. } => {
                    visit_place(place, &mut live);
                }
                MirStmt::LoanStart { .. } | MirStmt::LoanEnd(_) | MirStmt::LiveEnd { .. } => {}
                MirStmt::Print { parts } => {
                    for part in parts {
                        if let MirPrintPart::Value { operand, .. } = part {
                            visit_operand(operand, &mut live);
                        }
                    }
                }
            }
        }
        match &bb.terminator {
            Terminator::Branch { cond, .. } => visit_operand(cond, &mut live),
            Terminator::Return(Some(op)) => visit_operand(op, &mut live),
            Terminator::Goto(_) | Terminator::Return(None) | Terminator::Unreachable => {}
        }
    }

    // Propagate liveness backward through plain local assignments.
    loop {
        let before = live.len();
        for bb in &f.blocks {
            for stmt in &bb.stmts {
                if let MirStmt::Assign { place, rvalue, .. } = stmt
                    && place.projections.is_empty()
                    && let PlaceBase::Local(id) = place.base
                    && live.contains(&id)
                {
                    visit_rvalue(rvalue, &mut live);
                }
            }
        }
        if live.len() == before {
            break;
        }
    }

    live
}

fn visit_place(place: &Place, set: &mut HashSet<MirLocalId>) {
    if place_indexes_zero_array(place) {
        return;
    }
    match place.base {
        PlaceBase::Local(id) | PlaceBase::Deref(id) => {
            set.insert(id);
        }
        PlaceBase::Global(_) => {}
    }
    for proj in &place.projections {
        if let Projection::Index { index, .. } = proj {
            visit_operand(index, set);
        }
    }
}

fn visit_operand(op: &Operand, set: &mut HashSet<MirLocalId>) {
    match op {
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => visit_place(p, set),
        Operand::ConstInt(_, _)
        | Operand::ConstBool(_)
        | Operand::ConstString(_)
        | Operand::ConstRef(_)
        | Operand::FnRef(_) => {}
    }
}

fn visit_rvalue(rv: &Rvalue, set: &mut HashSet<MirLocalId>) {
    match rv {
        Rvalue::Use(op)
        | Rvalue::Unary { operand: op, .. }
        | Rvalue::Widen { operand: op, .. }
        | Rvalue::Convert { operand: op, .. }
        | Rvalue::OptionSome(op)
        | Rvalue::ResultErr(op)
        | Rvalue::RefNew { value: op, .. }
        | Rvalue::AtomicNew { value: op, .. }
        | Rvalue::LockNew { value: op, .. } => visit_operand(op, set),
        Rvalue::ResultOk(opt_op) => {
            if let Some(op) = opt_op {
                visit_operand(op, set);
            }
        }
        Rvalue::Binary { lhs, rhs, .. } | Rvalue::RefSame { lhs, rhs, .. } => {
            visit_operand(lhs, set);
            visit_operand(rhs, set);
        }
        Rvalue::ArrayToView { place, len, .. } => {
            if *len > 0 {
                visit_place(place, set);
            }
        }
        Rvalue::Len { place, container } => {
            if !matches!(container, LenContainer::FixedArray(_)) {
                visit_place(place, set);
            }
        }
        Rvalue::Slice {
            place,
            container,
            start,
            end,
            ..
        } => {
            if !matches!(container, IndexContainer::FixedArray(0)) {
                visit_place(place, set);
            }
            visit_operand(start, set);
            visit_operand(end, set);
        }
        Rvalue::ArrayLit { elems, .. } | Rvalue::EnumLit { args: elems, .. } => {
            for e in elems {
                visit_operand(e, set);
            }
        }
        Rvalue::StructLit { fields, .. } => {
            for (_, op) in fields {
                visit_operand(op, set);
            }
        }
        Rvalue::ArrayZero { .. } | Rvalue::ListZero { .. } | Rvalue::OptionNone => {}
        Rvalue::ReadTag(place)
        | Rvalue::ReadPayload { place, .. }
        | Rvalue::AddrOfPayload { place, .. }
        | Rvalue::ListToView { place, .. }
        | Rvalue::ListPop { place, .. }
        | Rvalue::ListClone { place, .. }
        | Rvalue::ListTryClone { place, .. }
        | Rvalue::RefClone { place, .. }
        | Rvalue::RefGet { place, .. }
        | Rvalue::WeakNew { place, .. }
        | Rvalue::WeakUpgrade { place, .. }
        | Rvalue::WeakClone { place, .. }
        | Rvalue::AtomicLoad { place, .. }
        | Rvalue::LockGet { place, .. } => visit_place(place, set),
        Rvalue::ListTryPush { place, value, .. } | Rvalue::LockReplace { place, value, .. } => {
            visit_place(place, set);
            visit_operand(value, set);
        }
        Rvalue::ListTryReserve { place, cap, .. } => {
            visit_place(place, set);
            visit_operand(cap, set);
        }
        Rvalue::AtomicAdd { place, delta, .. } => {
            visit_place(place, set);
            visit_operand(delta, set);
        }
        Rvalue::MakeClosure { captures, .. } => {
            for c in captures {
                visit_operand(&c.operand, set);
            }
        }
    }
}

fn field_access(base: CExpr, name: &str) -> CExpr {
    match base {
        CExpr::Deref(inner) => CExpr::Field {
            base: inner,
            name: name.to_string(),
            via_ptr: true,
        },
        other => CExpr::Field {
            base: Box::new(other),
            name: name.to_string(),
            via_ptr: false,
        },
    }
}

fn field_access_ptr(base: CExpr, name: &str) -> CExpr {
    CExpr::Field {
        base: Box::new(base),
        name: name.to_string(),
        via_ptr: true,
    }
}

fn visit_check_fact(fact: &CheckFact, set: &mut HashSet<MirLocalId>) {
    match fact {
        CheckFact::ArithNoOverflow { lhs, rhs, .. }
        | CheckFact::DivNoOverflow { lhs, rhs, .. }
        | CheckFact::ShlNoOverflow { lhs, rhs, .. }
        | CheckFact::NotEqual { lhs, rhs } => {
            visit_operand(lhs, set);
            visit_operand(rhs, set);
        }
        CheckFact::NegNoOverflow { operand, .. }
        | CheckFact::NonZero { divisor: operand, .. }
        | CheckFact::ShiftInRange { shift: operand, .. }
        | CheckFact::InIntRange { value: operand, .. }
        | CheckFact::Assert { cond: operand, .. } => visit_operand(operand, set),
        CheckFact::InBounds { index, len } => {
            visit_operand(index, set);
            visit_operand(len, set);
        }
        CheckFact::SliceInBounds {
            start, end, len, ..
        } => {
            visit_operand(start, set);
            visit_operand(end, set);
            visit_operand(len, set);
        }
        CheckFact::Panic { parts } => {
            for part in parts {
                if let MirPrintPart::Value { operand, .. } = part {
                    visit_operand(operand, set);
                }
            }
        }
    }
}
