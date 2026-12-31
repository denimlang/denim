//! Type lowering, mangling, and typedef registration for C11 codegen.

use crate::c_ast::child;
use denim_mir::{EnumId, MirFnParamType, MirType, ParamMode};
use denim_sema::{FnId, IntKind, StructId};

use crate::c_ast::{CExpr, CInit, CType, CTypedef, CTypedefKind};

use super::Emitter;

/// Representation of `Option[T]` in generated C11.
/// Every niche layout represents `None` as all-zero bytes (`NULL` or `.tag == 0`),
/// so zero-initialized structs, arrays, locals, and moved-from slots are automatically `None`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum OptionLayout {
    /// `Option[ref T]` or `Option[weak T]`: bare RC pointer (`None` is `NULL`).
    NullPtr,
    /// `Option[[]T]`: bare view struct (`None` has `.data == NULL`).
    NullView,
    /// `Option[fn ...]`: bare closure struct (`None` has `.fn == NULL`).
    NullFn,
    /// `Option[E]` for enum `E`: bare `denim_ty_E` (`None` is `.tag == 0`; variants are `1..=N`).
    EnumNiche(EnumId),
    /// General `Option[T]`: tagged union `{ uint8_t tag; union { ... } data; }`.
    Tagged,
}

/// Smallest unsigned integer type that fits `variant_count` enum tags plus a spare niche tag
/// (`uint8_t` up to 255 variants, `uint16_t` up to 65,535, `uint32_t` otherwise).
pub(super) const fn enum_tag_kind(variant_count: usize) -> IntKind {
    if variant_count <= 255 {
        IntKind::U8
    } else if variant_count <= 65_535 {
        IntKind::U16
    } else {
        IntKind::U32
    }
}

impl Emitter<'_> {
    pub(super) fn struct_c_name(&self, sid: StructId) -> String {
        let s = &self.mir.structs[sid.0];
        let base = s.c_name.as_deref().unwrap_or(&s.name);
        match &s.pkg {
            Some(pkg) => format!("denim_ty_{pkg}_{base}"),
            None => format!("denim_ty_{base}"),
        }
    }

    pub(super) fn enum_c_name(&self, eid: EnumId) -> String {
        let e = &self.mir.enums[eid.0];
        let base = e.c_name.as_deref().unwrap_or(&e.name);
        match &e.pkg {
            Some(pkg) => format!("denim_ty_{pkg}_{base}"),
            None => format!("denim_ty_{base}"),
        }
    }

    pub(super) fn ensure_struct_declared(&mut self, sid: StructId) {
        let name = self.struct_c_name(sid);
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
        let td = CTypedef { name, kind };
        self.tree.declare_typedef(&td);
        self.typedefs.push(td);
    }

    pub(super) fn ensure_enum_declared(&mut self, eid: EnumId) {
        let name = self.enum_c_name(eid);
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
        let tag_kind = enum_tag_kind(variants_mir.len());
        let td = CTypedef {
            name,
            kind: CTypedefKind::ForwardTaggedUnion {
                tag_kind,
                variants: union_members,
            },
        };
        self.tree.declare_typedef(&td);
        self.typedefs.push(td);
    }

    pub(super) fn enum_tag_kind_of(&self, eid: EnumId) -> IntKind {
        enum_tag_kind(self.mir.enums[eid.0].variants.len())
    }

    pub(super) fn option_layout(&self, inner: &MirType) -> OptionLayout {
        match inner {
            MirType::Ref { .. }
            | MirType::Weak { .. }
            | MirType::ViewPtr { .. }
            | MirType::RawPtr(_)
            | MirType::RawMutPtr(_) => OptionLayout::NullPtr,
            MirType::View { .. } => OptionLayout::NullView,
            MirType::Fn { .. } => OptionLayout::NullFn,
            MirType::Enum(eid) => OptionLayout::EnumNiche(*eid),
            _ => OptionLayout::Tagged,
        }
    }

    pub(super) fn ensure_empty_view_sentinel(&mut self, elem_ty: &MirType) -> String {
        let name = format!("denim_rt_empty_{}", self.type_mangle(elem_ty));
        if self.declared_empty_sentinels.insert(name.clone()) {
            let elem_c = self.lower_type(elem_ty);
            if elem_c.uses_null_zero_init() {
                self.needs_stddef_h = true;
            }
            self.empty_sentinels.push((name.clone(), elem_c));
        }
        name
    }

    /// The sentinel `name`, an object of the element type it stands in for.
    pub(super) fn sentinel(&self, name: String) -> CExpr {
        let ty = self.empty_sentinels.iter().find(|(n, _)| *n == name);
        let ty = ty.map(|(_, ty)| ty.clone());
        let ty = ty.unwrap_or_else(|| panic!("`{name}` was never declared"));
        CExpr::ident(name, ty)
    }

    pub(super) fn emit_option_some_expr(&mut self, opt_ty: &MirType, val_c: CExpr) -> CExpr {
        let MirType::Option(inner) = opt_ty else {
            unreachable!("expected Option type");
        };
        match self.option_layout(inner) {
            OptionLayout::NullPtr
            | OptionLayout::NullView
            | OptionLayout::NullFn
            | OptionLayout::EnumNiche(_) => val_c,
            OptionLayout::Tagged => {
                let c_ty = self.lower_type(opt_ty);
                CExpr::compound(
                    c_ty,
                    child(
                        CInit::StructFields(vec![
                            ("tag".to_string(), CInit::Expr(CExpr::int(1, IntKind::U8))),
                            (
                                "data".to_string(),
                                CInit::StructFields(vec![(
                                    "some".to_string(),
                                    CInit::StructFields(vec![(
                                        "f_0".to_string(),
                                        CInit::Expr(val_c),
                                    )]),
                                )]),
                            ),
                        ]),
                        &mut self.tree,
                    ),
                )
            }
        }
    }

    pub(super) fn emit_option_none_expr(&mut self, opt_ty: &MirType) -> CExpr {
        let MirType::Option(inner) = opt_ty else {
            unreachable!("expected Option type");
        };
        let c_ty = self.lower_type(opt_ty);
        match self.option_layout(inner) {
            OptionLayout::NullPtr => {
                self.needs_stddef_h = true;
                CExpr::null()
            }
            OptionLayout::NullView => {
                self.needs_stddef_h = true;
                CExpr::compound(
                    c_ty,
                    child(
                        CInit::StructFields(vec![
                            ("data".to_string(), CInit::Expr(CExpr::null())),
                            ("len".to_string(), CInit::Expr(CExpr::int(0, IntKind::Int))),
                        ]),
                        &mut self.tree,
                    ),
                )
            }
            OptionLayout::NullFn => {
                self.needs_stddef_h = true;
                CExpr::compound(
                    c_ty,
                    child(
                        CInit::StructFields(vec![
                            ("fn".to_string(), CInit::Expr(CExpr::null())),
                            ("env".to_string(), CInit::Expr(CExpr::null())),
                            ("drop".to_string(), CInit::Expr(CExpr::null())),
                            ("clone".to_string(), CInit::Expr(CExpr::null())),
                        ]),
                        &mut self.tree,
                    ),
                )
            }
            OptionLayout::EnumNiche(enum_id) => CExpr::compound(
                c_ty,
                child(
                    CInit::StructFields(vec![(
                        "tag".to_string(),
                        CInit::Expr(CExpr::int(0, self.enum_tag_kind_of(enum_id))),
                    )]),
                    &mut self.tree,
                ),
            ),
            OptionLayout::Tagged => CExpr::compound(
                c_ty,
                child(
                    CInit::StructFields(vec![(
                        "tag".to_string(),
                        CInit::Expr(CExpr::int(0, IntKind::U8)),
                    )]),
                    &mut self.tree,
                ),
            ),
        }
    }

    pub(super) fn ensure_str_type(&mut self) {
        self.needs_stddef_h = true;
        if self.declared_types.insert("denim_rt_str".to_string()) {
            let td = CTypedef {
                name: "denim_rt_str".to_string(),
                kind: CTypedefKind::Struct(vec![
                    ("data".to_string(), CType::ConstCharPtr),
                    ("len".to_string(), CType::Int(IntKind::Int)),
                    ("alloc".to_string(), CType::VoidPtr),
                ]),
            };
            self.tree.declare_typedef(&td);
            self.typedefs.push(td);
        }
    }

    pub(super) fn ensure_rc_block(&mut self, inner: &MirType) -> String {
        let rc_name = format!("denim_rt_rc_{}", self.type_mangle(inner));
        if self.declared_rc_types.insert(rc_name.clone()) {
            self.ensure_forward_decl(&rc_name);
            let inner_c = self.lower_type(inner);
            let td = CTypedef {
                name: rc_name.clone(),
                // `val` comes first, so a pointer to it converts back to the block
                // (`emit_ref_make_mut_end`).
                kind: CTypedefKind::ForwardStruct(vec![
                    ("val".to_string(), inner_c),
                    ("strong".to_string(), CType::Int(IntKind::I64)),
                    ("weak".to_string(), CType::Int(IntKind::I64)),
                    ("alloc".to_string(), CType::VoidPtr),
                ]),
            };
            self.tree.declare_typedef(&td);
            self.rc_typedefs.push(td);
        }
        rc_name
    }

    pub(super) fn ensure_closure_env_type(&mut self, fid: FnId) -> String {
        let env_name = format!("denim_rt_env_{}", fid.0);
        if self.declared_types.insert(env_name.clone()) {
            let f = &self.mir.functions[fid.0];
            let is_own = f.is_own_closure;
            let caps: Vec<MirType> = f.closure_captures.iter().map(|c| c.ty.clone()).collect();
            let mut fields = Vec::with_capacity(caps.len() + usize::from(is_own));
            if is_own {
                fields.push(("alloc".to_string(), CType::VoidPtr));
            }
            for (i, ty) in caps.iter().enumerate() {
                let c_ty = if is_own {
                    self.lower_type(ty)
                } else {
                    CType::Ptr(child(self.lower_type(ty), &mut self.tree))
                };
                fields.push((format!("cap_{i}"), c_ty));
            }
            let td = CTypedef {
                name: env_name.clone(),
                kind: CTypedefKind::Struct(fields),
            };
            self.tree.declare_typedef(&td);
            self.typedefs.push(td);
        }
        env_name
    }

    pub(super) fn type_mangle(&self, ty: &MirType) -> String {
        match ty {
            MirType::Int(k) => k.name().to_string(),
            MirType::Float(fk) => fk.name().to_string(),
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
            MirType::Struct(sid) => {
                let s = &self.mir.structs[sid.0];
                format!("s{}_{}", sid.0, s.c_name.as_deref().unwrap_or(&s.name))
            }
            MirType::Enum(eid) => {
                let e = &self.mir.enums[eid.0];
                format!("e{}_{}", eid.0, e.c_name.as_deref().unwrap_or(&e.name))
            }
            MirType::Option(inner) => format!("opt_{}", self.type_mangle(inner)),
            MirType::Result { ok, err } => {
                let ok_m = self.type_mangle(ok);
                let err_m = self.type_mangle(err);
                format!("res_{}_{}_{}", ok_m.len(), ok_m, err_m)
            }
            MirType::Ptr(inner) => format!("ptr_{}", self.type_mangle(inner)),
            MirType::ViewPtr { inner, mutable } => format!(
                "{}_{}",
                if *mutable { "mptr" } else { "vptr" },
                self.type_mangle(inner)
            ),
            MirType::RawPtr(inner) => format!("rptr_{}", self.type_mangle(inner)),
            MirType::RawMutPtr(inner) => format!("rmptr_{}", self.type_mangle(inner)),
            MirType::Cap(kind) => format!("cap_{}", kind.name()),
            MirType::TypeParam { id, .. } => format!("tp_{}", id.0),
        }
    }

    /// The C type of `ty` for a name that only refers to something declared elsewhere. The
    /// typedefs keep the order in which declarations first need them.
    pub(super) fn type_without_declaring(&mut self, ty: &MirType) -> CType {
        let before = self.typedefs.len();
        let c_ty = self.lower_type(ty);
        for td in self.typedefs.split_off(before) {
            self.declared_types.remove(&td.name);
        }
        c_ty
    }

    pub(super) fn lower_type(&mut self, ty: &MirType) -> CType {
        match ty {
            MirType::Void => CType::Void,
            MirType::Bool => CType::Bool,
            MirType::Int(k) => {
                if matches!(k, IntKind::CSize | IntKind::CSSize) {
                    self.needs_stddef_h = true;
                }
                CType::Int(*k)
            }
            MirType::Float(fk) => CType::Float(*fk),
            MirType::String => {
                self.ensure_str_type();
                CType::Named("denim_rt_str".to_string())
            }
            MirType::Struct(sid) => {
                self.ensure_struct_declared(*sid);
                CType::Named(self.struct_c_name(*sid))
            }
            MirType::Enum(eid) => {
                self.ensure_enum_declared(*eid);
                CType::Named(self.enum_c_name(*eid))
            }
            MirType::Option(inner) => self.lower_option_type(ty, inner),
            MirType::Result { ok, err } => self.lower_result_type(ty, ok, err),
            MirType::Array { len, elem } => {
                let elem_c = self.lower_type(elem);
                self.ensure_named_typedef(
                    ty,
                    CTypedefKind::FixedArray {
                        elem: elem_c,
                        len: *len,
                    },
                )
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
                CType::Ptr(child(CType::Named(rc_name), &mut self.tree))
            }
            MirType::Atomic { inner } | MirType::Lock { inner } => {
                let inner_c = self.lower_type(inner);
                self.ensure_named_typedef(
                    ty,
                    CTypedefKind::Struct(vec![("val".to_string(), inner_c)]),
                )
            }
            MirType::Fn { params, ret, .. } => self.lower_fn_type(ty, params, ret),
            MirType::Ptr(inner) | MirType::ViewPtr { inner, .. } | MirType::RawMutPtr(inner) => {
                CType::Ptr(child(self.lower_type(inner), &mut self.tree))
            }
            MirType::RawPtr(inner) => {
                CType::ConstPtr(child(self.lower_type(inner), &mut self.tree))
            }
            MirType::Cap(kind) => {
                self.mark_cap_context_needed();
                CType::Named(format!("denim_rt_cap_{}", kind.name()))
            }
            MirType::TypeParam { .. } => CType::Void,
        }
    }

    fn ensure_named_typedef(&mut self, ty: &MirType, kind: CTypedefKind) -> CType {
        let name = format!("denim_rt_{}", self.type_mangle(ty));
        if self.declared_types.insert(name.clone()) {
            let td = CTypedef {
                name: name.clone(),
                kind,
            };
            self.tree.declare_typedef(&td);
            self.typedefs.push(td);
        }
        CType::Named(name)
    }

    fn lower_option_type(&mut self, ty: &MirType, inner: &MirType) -> CType {
        match self.option_layout(inner) {
            OptionLayout::NullPtr
            | OptionLayout::NullView
            | OptionLayout::NullFn
            | OptionLayout::EnumNiche(_) => self.lower_type(inner),
            OptionLayout::Tagged => {
                let inner_c = self.lower_type(inner);
                let members = if *inner == MirType::Void {
                    Vec::new()
                } else {
                    vec![("some".to_string(), vec![("f_0".to_string(), inner_c)])]
                };
                self.ensure_named_typedef(
                    ty,
                    CTypedefKind::TaggedUnion {
                        tag_kind: IntKind::U8,
                        variants: members,
                    },
                )
            }
        }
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
        let use_struct = *ok != MirType::Void
            && *err != MirType::Void
            && super::opt::approx_type_bytes(self.mir, ok, 0) <= 8
            && super::opt::approx_type_bytes(self.mir, err, 0) <= 8;
        let kind = if use_struct {
            CTypedefKind::TaggedStruct {
                tag_kind: IntKind::U8,
                variants: members,
            }
        } else {
            CTypedefKind::TaggedUnion {
                tag_kind: IntKind::U8,
                variants: members,
            }
        };
        self.ensure_named_typedef(ty, kind)
    }

    /// The C pointer a read-only parameter passes as: `const`, unless a cell inside may change.
    pub(super) fn read_ptr(&mut self, ty: &MirType, c_ty: CType) -> CType {
        if self.mir.holds_cell(ty) {
            CType::Ptr(child(c_ty, &mut self.tree))
        } else {
            CType::ConstPtr(child(c_ty, &mut self.tree))
        }
    }

    fn lower_fn_type(&mut self, ty: &MirType, params: &[MirFnParamType], ret: &MirType) -> CType {
        let mut c_params = Vec::with_capacity(params.len());
        for p in params {
            let base = self.lower_type(&p.ty);
            let p_c = if p.mode == ParamMode::Mut {
                CType::Ptr(child(base, &mut self.tree))
            } else if super::opt::param_passes_by_borrow_ptr(self.mir, p.mode, &p.ty, ret) {
                self.read_ptr(&p.ty, base)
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
