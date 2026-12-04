//! Type lowering, mangling, and typedef registration for C11 codegen.

use proto_mir::{EnumId, MirFnParamType, MirType, ParamMode};
use proto_sema::{FnId, IntKind, StructId};

use crate::c_ast::{CType, CTypedef, CTypedefKind};

use super::Emitter;

impl Emitter<'_> {
    pub(super) fn ensure_struct_declared(&mut self, sid: StructId) {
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

    pub(super) fn ensure_enum_declared(&mut self, eid: EnumId) {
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

    pub(super) fn ensure_marker_type(&mut self, name: &str) {
        if self.declared_types.insert(name.to_string()) {
            self.typedefs.push(CTypedef {
                name: name.to_string(),
                kind: CTypedefKind::EmptyMarker,
            });
        }
    }

    pub(super) fn ensure_str_type(&mut self) {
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

    pub(super) fn ensure_rc_block(&mut self, inner: &MirType) -> String {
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

    pub(super) fn ensure_closure_env_type(&mut self, fid: FnId) -> String {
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

    pub(super) fn type_mangle(&self, ty: &MirType) -> String {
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

    pub(super) fn lower_type(&mut self, ty: &MirType) -> CType {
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
            MirType::Option(inner) => self.lower_option_type(ty, inner),
            MirType::Result { ok, err } => self.lower_result_type(ty, ok, err),
            MirType::Array { len, elem } => {
                let elem_c = self.lower_type(elem);
                self.ensure_named_typedef(ty, CTypedefKind::FixedArray {
                    elem: elem_c,
                    len: *len,
                })
            }
            MirType::View { elem } => {
                let elem_c = self.lower_type(elem);
                self.ensure_named_typedef(ty, CTypedefKind::View { elem: elem_c })
            }
            MirType::List { elem } => {
                let elem_c = self.lower_type(elem);
                self.ensure_named_typedef(ty, CTypedefKind::List { elem: elem_c })
            }
            MirType::Ref { inner } | MirType::Weak { inner } => {
                let rc_name = self.ensure_rc_block(inner);
                CType::Ptr(Box::new(CType::Named(rc_name)))
            }
            MirType::Atomic { inner } | MirType::Lock { inner } => {
                let inner_c = self.lower_type(inner);
                self.ensure_named_typedef(
                    ty,
                    CTypedefKind::Struct(vec![("val".to_string(), inner_c)]),
                )
            }
            MirType::Fn { params, ret, .. } => self.lower_fn_type(ty, params, ret),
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

    fn ensure_named_typedef(&mut self, ty: &MirType, kind: CTypedefKind) -> CType {
        let name = format!("proto_rt_{}", self.type_mangle(ty));
        if self.declared_types.insert(name.clone()) {
            self.typedefs.push(CTypedef {
                name: name.clone(),
                kind,
            });
        }
        CType::Named(name)
    }

    fn lower_option_type(&mut self, ty: &MirType, inner: &MirType) -> CType {
        let inner_c = self.lower_type(inner);
        let members = if *inner == MirType::Void {
            Vec::new()
        } else {
            vec![("some".to_string(), vec![("f_0".to_string(), inner_c)])]
        };
        self.ensure_named_typedef(ty, CTypedefKind::TaggedUnion(members))
    }

    fn lower_result_type(&mut self, ty: &MirType, ok: &MirType, err: &MirType) -> CType {
        let ok_c = self.lower_type(ok);
        let err_c = self.lower_type(err);
        let mut members = Vec::new();
        if *ok != MirType::Void {
            members.push(("ok".to_string(), vec![("f_0".to_string(), ok_c)]));
        }
        if *err != MirType::Void {
            members.push(("err".to_string(), vec![("f_0".to_string(), err_c)]));
        }
        self.ensure_named_typedef(ty, CTypedefKind::TaggedUnion(members))
    }

    fn lower_fn_type(&mut self, ty: &MirType, params: &[MirFnParamType], ret: &MirType) -> CType {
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
        self.ensure_named_typedef(
            ty,
            CTypedefKind::FnStruct {
                params: c_params,
                ret: ret_c,
            },
        )
    }

    pub(super) fn fn_type_of_mir_fn(&self, fid: FnId) -> MirType {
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
}
