//! Lowers `MirModule` into the safe C11 AST (`CFile`).

use std::collections::{BTreeSet, HashSet};

use proto_mir::{
    BinaryOp, BlockId, CheckFact, EnumId, IndexContainer, LenContainer, MirConstInit, MirFn,
    MirLocalId, MirModule, MirPrintPart, MirStmt, MirType, Operand, PayloadKind, Place, PlaceBase,
    Projection, Rvalue, Terminator, TypeOwner, UnaryOp,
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
    needs_stdlib_h: bool,
    needs_stddef_h: bool,
    needs_stdio_h: bool,
    needs_inttypes_h: bool,
    needs_string_h: bool,
    typedefs: Vec<CTypedef>,
    declared_types: HashSet<String>,
    eq_helpers: Vec<CFn>,
    declared_eq_helpers: HashSet<String>,
    fn_c_names: Vec<String>,
    const_c_names: Vec<String>,
    referenced_consts: HashSet<ConstId>,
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
        Self {
            mir,
            helpers: BTreeSet::new(),
            needs_trap: false,
            needs_stdlib_h: false,
            needs_stddef_h: false,
            needs_stdio_h: false,
            needs_inttypes_h: false,
            needs_string_h: false,
            typedefs: Vec::new(),
            declared_types: HashSet::new(),
            eq_helpers: Vec::new(),
            declared_eq_helpers: HashSet::new(),
            fn_c_names,
            const_c_names,
            referenced_consts: HashSet::new(),
        }
    }

    fn emit_module(mut self) -> CFile {
        // Ensure all structs and enums are declared in dependency order.
        for idx in 0..self.mir.structs.len() {
            let sid = StructId(idx);
            self.ensure_struct_declared(sid);
        }
        for idx in 0..self.mir.enums.len() {
            let eid = EnumId(idx);
            self.ensure_enum_declared(eid);
        }

        // When an entry point exists, emit only functions reachable from `main`
        // so unused functions never trigger `-Wunused-function`.
        let reachable_fns = self
            .mir
            .entry_fn
            .map(|entry| collect_reachable_fns(self.mir, entry));

        // Collect prototypes for emitted user functions.
        let mut prototypes = Vec::with_capacity(self.mir.functions.len());
        for f in &self.mir.functions {
            if let Some(ref reachable) = reachable_fns
                && !reachable.contains(&f.id)
            {
                continue;
            }
            let params = f
                .params
                .iter()
                .map(|&pid| {
                    let loc = &f.locals[pid.0];
                    (local_c_name(loc), self.lower_type(&loc.ty))
                })
                .collect();
            let ret = self.lower_type(&f.return_type);
            prototypes.push(CFnProto {
                is_static: true,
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

        CFile {
            needs_stddef_h: self.needs_stddef_h,
            needs_string_h: self.needs_string_h,
            needs_inttypes_h: self.needs_inttypes_h,
            needs_stdio_h: self.needs_stdio_h,
            needs_stdlib_h: self.needs_stdlib_h,
            needs_trap: self.needs_trap,
            helpers: self.helpers,
            typedefs: self.typedefs,
            eq_helpers: self.eq_helpers,
            globals,
            prototypes,
            functions,
        }
    }

    fn ensure_struct_declared(&mut self, sid: StructId) {
        let name = format!("proto_ty_{}", self.mir.structs[sid.0].name);
        if self.declared_types.contains(&name) {
            return;
        }
        // Mark before resolving fields to avoid infinite loops on malformed input.
        self.declared_types.insert(name.clone());
        let fields_mir = self.mir.structs[sid.0].fields.clone();
        let mut fields = Vec::with_capacity(fields_mir.len());
        for f in &fields_mir {
            let c_ty = self.lower_type(&f.ty);
            fields.push((format!("f_{}", f.name), c_ty));
        }
        let kind = if fields.is_empty() {
            CTypedefKind::EmptyMarker
        } else {
            CTypedefKind::Struct(fields)
        };
        self.typedefs.push(CTypedef { name, kind });
    }

    fn ensure_enum_declared(&mut self, eid: EnumId) {
        let name = format!("proto_ty_{}", self.mir.enums[eid.0].name);
        if self.declared_types.contains(&name) {
            return;
        }
        self.declared_types.insert(name.clone());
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
            kind: CTypedefKind::TaggedUnion(union_members),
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

    fn type_mangle(&self, ty: &MirType) -> String {
        match ty {
            MirType::Int(k) => k.name().to_string(),
            MirType::Bool => "bool".to_string(),
            MirType::String => "str".to_string(),
            MirType::Void => "void".to_string(),
            MirType::Array { len, elem } => format!("arr_{len}_{}", self.type_mangle(elem)),
            MirType::View { elem } => format!("view_{}", self.type_mangle(elem)),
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
        let mut body = Vec::new();

        let args = if entry.params.is_empty() {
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

        if entry.return_type == MirType::Void {
            body.push(CStmt::Expr(call));
            body.push(CStmt::Return(Some(CExpr::IntLit(0, IntKind::Int))));
        } else {
            body.push(CStmt::Return(Some(call)));
        }

        CFn {
            is_static: false,
            name: "main".to_string(),
            params: Vec::new(),
            ret: CType::CInt,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        }
    }

    fn emit_fn(&mut self, f: &MirFn) -> CFn {
        let params: Vec<(String, CType)> = f
            .params
            .iter()
            .map(|&pid| {
                let loc = &f.locals[pid.0];
                (local_c_name(loc), self.lower_type(&loc.ty))
            })
            .collect();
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

        // Compute live (actually read) locals via fixed point so write-only temps
        // are never declared or assigned, eliminating `-Wunused-but-set-variable`.
        let live_locals = collect_live_locals(f);

        let mut locals = Vec::new();
        let mut unused_params = Vec::new();
        for loc in &f.locals {
            if loc.is_param {
                if !live_locals.contains(&loc.id) {
                    unused_params.push(local_c_name(loc));
                }
            } else if live_locals.contains(&loc.id) && loc.ty != MirType::Void {
                let c_ty = self.lower_type(&loc.ty);
                if matches!(c_ty, CType::ConstCharPtr | CType::Ptr(_)) {
                    self.needs_stddef_h = true;
                }
                locals.push((local_c_name(loc), c_ty));
            }
        }

        let mut body = Vec::new();
        for (idx, bb) in f.blocks.iter().enumerate() {
            let is_reachable = idx == 0 || referenced_blocks.contains(&bb.id) || !bb.stmts.is_empty();
            if !is_reachable && matches!(bb.terminator, Terminator::Unreachable) {
                continue;
            }
            if referenced_blocks.contains(&bb.id) {
                body.push(CStmt::Label(format!("bb{}", bb.id.0)));
            }

            for stmt in &bb.stmts {
                self.emit_stmt(f, stmt, &live_locals, &mut body);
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
                            line: 0,
                            message: "reached unreachable code".to_string(),
                        });
                    }
                }
            }
        }

        CFn {
            is_static: true,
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
        live_locals: &HashSet<MirLocalId>,
        out: &mut Vec<CStmt>,
    ) {
        match stmt {
            MirStmt::Assign { place, rvalue, .. } => {
                if place.ty == MirType::Void {
                    return;
                }
                if place.projections.is_empty()
                    && let PlaceBase::Local(id) = place.base
                    && !live_locals.contains(&id)
                {
                    return;
                }
                if place_indexes_zero_array(place) || rvalue_indexes_zero_array(rvalue) {
                    self.needs_trap = true;
                    self.needs_stdio_h = true;
                    self.needs_stdlib_h = true;
                    out.push(CStmt::Trap {
                        file: self.mir.file_name.clone(),
                        line: 0,
                        message: "array index out of bounds".to_string(),
                    });
                    return;
                }
                let lhs = self.emit_place(f, place);
                let rhs = self.emit_rvalue(f, rvalue, &place.ty);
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
            MirStmt::Call { dest, callee, args } => {
                let c_args = args.iter().map(|a| self.emit_operand(f, a)).collect();
                let call = CExpr::Call {
                    callee: self.fn_c_names[callee.0].clone(),
                    args: c_args,
                };
                let write_dest = dest.as_ref().is_some_and(|d| {
                    d.ty != MirType::Void
                        && !(d.projections.is_empty()
                            && matches!(d.base, PlaceBase::Local(id) if !live_locals.contains(&id)))
                });
                if write_dest && let Some(d) = dest {
                    let lhs = self.emit_place(f, d);
                    out.push(CStmt::Assign { lhs, rhs: call });
                } else {
                    out.push(CStmt::Expr(call));
                }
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
            CheckFact::Panic { .. } => unreachable!("Panic handled directly in emit_stmt"),
        }
    }

    fn emit_place(&mut self, f: &MirFn, place: &Place) -> CExpr {
        let mut cur = match place.base {
            PlaceBase::Local(id) => CExpr::Ident(local_c_name(&f.locals[id.0])),
            PlaceBase::Deref(id) => {
                let ident = CExpr::Ident(local_c_name(&f.locals[id.0]));
                if place.projections.is_empty() {
                    CExpr::Deref(Box::new(ident))
                } else {
                    // Handled cleanly as `->` on the first field projection below.
                    CExpr::Deref(Box::new(ident))
                }
            }
        };

        for proj in &place.projections {
            match proj {
                Projection::Field {
                    struct_id,
                    field_idx,
                    ..
                } => {
                    let fname = format!("f_{}", self.mir.structs[struct_id.0].fields[*field_idx].name);
                    cur = match cur {
                        CExpr::Deref(inner) => CExpr::Field {
                            base: inner,
                            name: fname,
                            via_ptr: true,
                        },
                        other => CExpr::Field {
                            base: Box::new(other),
                            name: fname,
                            via_ptr: false,
                        },
                    };
                }
                Projection::Index {
                    index,
                    container,
                    ..
                } => {
                    let idx_c = self.emit_operand(f, index);
                    let data_expr = match container {
                        IndexContainer::FixedArray(_) => match cur {
                            CExpr::Deref(inner) => CExpr::Field {
                                base: inner,
                                name: "data".to_string(),
                                via_ptr: true,
                            },
                            other => CExpr::Field {
                                base: Box::new(other),
                                name: "data".to_string(),
                                via_ptr: false,
                            },
                        },
                        IndexContainer::View => field_access(cur, "data"),
                    };
                    cur = CExpr::Index {
                        arr: Box::new(data_expr),
                        index: Box::new(idx_c),
                    };
                }
            }
        }

        cur
    }

    fn emit_operand(&mut self, f: &MirFn, op: &Operand) -> CExpr {
        match op {
            Operand::Copy(place) => self.emit_place(f, place),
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
                    return CExpr::Ident(local_c_name(&f.locals[id.0]));
                }
                let p = self.emit_place(f, place);
                CExpr::AddrOf(Box::new(p))
            }
        }
    }

    fn emit_rvalue(&mut self, f: &MirFn, rv: &Rvalue, dest_ty: &MirType) -> CExpr {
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
                    BinaryOp::And | BinaryOp::Or => {
                        // Short-circuiting lowered to CFG blocks in `proto-mir`.
                        CExpr::BoolLit(false)
                    }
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
                let data_field = match arr_expr {
                    CExpr::Deref(inner) => CExpr::Field {
                        base: inner,
                        name: "data".to_string(),
                        via_ptr: true,
                    },
                    other => CExpr::Field {
                        base: Box::new(other),
                        name: "data".to_string(),
                        via_ptr: false,
                    },
                };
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
                    IndexContainer::FixedArray(_) => {
                        let base_expr = self.emit_place(f, place);
                        field_access(base_expr, "data")
                    }
                    IndexContainer::View => {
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
                LenContainer::View => {
                    let v = self.emit_place(f, place);
                    field_access(v, "len")
                }
                LenContainer::String => {
                    let s = self.emit_place(f, place);
                    field_access(s, "len")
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
            } => {
                let base = self.emit_place(f, place);
                let data = field_access(base, "data");
                match kind {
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
                }
            }
        }
    }

    fn emit_tagged_eq(
        &mut self,
        ty: &MirType,
        lhs: CExpr,
        rhs: CExpr,
        negate: bool,
    ) -> CExpr {
        // Fast path for plain enums (no payload fields on any variant): compare `.tag` directly.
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
        if self.declared_eq_helpers.contains(&fn_name) {
            return fn_name;
        }
        self.declared_eq_helpers.insert(fn_name.clone());

        let c_ty = self.lower_type(ty);
        let a_expr = CExpr::Ident("a".to_string());
        let b_expr = CExpr::Ident("b".to_string());

        let mut body = Vec::new();
        // if (a.tag != b.tag) { goto fail; } else { goto check; }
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

        self.eq_helpers.push(CFn {
            is_static: true,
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
        if !self.declared_eq_helpers.insert(fn_name.clone()) {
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
        self.eq_helpers.push(CFn {
            is_static: true,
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
        if !self.declared_eq_helpers.insert(fn_name.clone()) {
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
        self.eq_helpers.push(CFn {
            is_static: true,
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
        if !self.declared_eq_helpers.insert(fn_name.clone()) {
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

        self.eq_helpers.push(CFn {
            is_static: true,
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
        if !self.declared_eq_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let c_ty = self.lower_type(mir_ty);
        if len == 0 {
            self.eq_helpers.push(CFn {
                is_static: true,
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
        self.eq_helpers.push(CFn {
            is_static: true,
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
        let fn_name = self.ensure_view_eq_helper(elem, &mir_ty);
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

    fn ensure_view_eq_helper(&mut self, elem: &MirType, mir_ty: &MirType) -> String {
        let fn_name = format!("proto_rt_eq_{}", self.type_mangle(mir_ty));
        if !self.declared_eq_helpers.insert(fn_name.clone()) {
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
        self.eq_helpers.push(CFn {
            is_static: true,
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
        Operand::Copy(p) | Operand::AddrOf(p) => place_indexes_zero_array(p),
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
        | Rvalue::ResultErr(op) => operand_indexes_zero_array(op),
        Rvalue::ResultOk(opt) => opt.as_ref().is_some_and(operand_indexes_zero_array),
        Rvalue::Binary { lhs, rhs, .. } => {
            operand_indexes_zero_array(lhs) || operand_indexes_zero_array(rhs)
        }
        Rvalue::ArrayToView { place, .. }
        | Rvalue::Len { place, .. }
        | Rvalue::ReadTag(place)
        | Rvalue::ReadPayload { place, .. } => place_indexes_zero_array(place),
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
        Rvalue::ArrayZero { .. } | Rvalue::OptionNone => false,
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
        Operand::Copy(p) => p.ty.as_int(),
        Operand::ConstRef(_) | Operand::ConstBool(_) | Operand::ConstString(_) | Operand::AddrOf(_) => {
            let _ = f;
            None
        }
    }
}

fn collect_reachable_fns(mir: &MirModule, entry: FnId) -> HashSet<FnId> {
    let mut reachable = HashSet::new();
    let mut stack = vec![entry];
    while let Some(fid) = stack.pop() {
        if !reachable.insert(fid) {
            continue;
        }
        let f = &mir.functions[fid.0];
        for bb in &f.blocks {
            for stmt in &bb.stmts {
                if let MirStmt::Call { callee, .. } = stmt
                    && !reachable.contains(callee)
                {
                    stack.push(*callee);
                }
            }
        }
    }
    reachable
}

fn collect_live_locals(f: &MirFn) -> HashSet<MirLocalId> {
    let mut live = HashSet::new();

    // Seed with all locals read by root side effects (calls, checks, prints, terminators,
    // and writes through pointers or projections).
    for bb in &f.blocks {
        for stmt in &bb.stmts {
            match stmt {
                MirStmt::Assign { place, rvalue, .. } => {
                    let is_root_write = match place.base {
                        PlaceBase::Deref(_) => true,
                        PlaceBase::Local(_) => !place.projections.is_empty(),
                    };
                    if is_root_write {
                        visit_place(place, &mut live);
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
                        && (matches!(d.base, PlaceBase::Deref(_)) || !d.projections.is_empty())
                    {
                        visit_place(d, &mut live);
                    }
                    for a in args {
                        visit_operand(a, &mut live);
                    }
                }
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
    }
    for proj in &place.projections {
        if let Projection::Index { index, .. } = proj {
            visit_operand(index, set);
        }
    }
}

fn visit_operand(op: &Operand, set: &mut HashSet<MirLocalId>) {
    match op {
        Operand::Copy(p) | Operand::AddrOf(p) => visit_place(p, set),
        Operand::ConstInt(_, _)
        | Operand::ConstBool(_)
        | Operand::ConstString(_)
        | Operand::ConstRef(_) => {}
    }
}

fn visit_rvalue(rv: &Rvalue, set: &mut HashSet<MirLocalId>) {
    match rv {
        Rvalue::Use(op)
        | Rvalue::Unary { operand: op, .. }
        | Rvalue::Widen { operand: op, .. }
        | Rvalue::Convert { operand: op, .. } => visit_operand(op, set),
        Rvalue::Binary { lhs, rhs, .. } => {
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
        Rvalue::ArrayLit { elems, .. } => {
            for e in elems {
                visit_operand(e, set);
            }
        }
        Rvalue::StructLit { fields, .. } => {
            for (_, op) in fields {
                visit_operand(op, set);
            }
        }
        Rvalue::ArrayZero { .. } | Rvalue::OptionNone => {}
        Rvalue::EnumLit { args, .. } => {
            for a in args {
                visit_operand(a, set);
            }
        }
        Rvalue::OptionSome(op) | Rvalue::ResultErr(op) => visit_operand(op, set),
        Rvalue::ResultOk(opt_op) => {
            if let Some(op) = opt_op {
                visit_operand(op, set);
            }
        }
        Rvalue::ReadTag(place) | Rvalue::ReadPayload { place, .. } => visit_place(place, set),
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

fn visit_check_fact(fact: &CheckFact, set: &mut HashSet<MirLocalId>) {
    match fact {
        CheckFact::ArithNoOverflow { lhs, rhs, .. }
        | CheckFact::DivNoOverflow { lhs, rhs, .. }
        | CheckFact::ShlNoOverflow { lhs, rhs, .. } => {
            visit_operand(lhs, set);
            visit_operand(rhs, set);
        }
        CheckFact::NegNoOverflow { operand, .. } => visit_operand(operand, set),
        CheckFact::NonZero { divisor, .. } => visit_operand(divisor, set),
        CheckFact::ShiftInRange { shift, .. } => visit_operand(shift, set),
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
        CheckFact::InIntRange { value, .. } => visit_operand(value, set),
        CheckFact::Panic { parts } => {
            for part in parts {
                if let MirPrintPart::Value { operand, .. } = part {
                    visit_operand(operand, set);
                }
            }
        }
    }
}
