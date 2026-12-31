//! On-demand move and drop runtime helpers for owned/managed values.

use crate::c_ast::child;
use std::collections::HashSet;

use denim_mir::{EnumId, MirField, MirType};
use denim_sema::{IntKind, StructId};

use crate::c_ast::{CCmpOp, CExpr, CFn, CInit, CStmt, CType, CWrapOp};

use super::types::OptionLayout;
use super::{Emitter, field_access, field_access_ptr, zero_expr_for_type};

#[derive(Clone, Copy)]
enum SelfLinkKind {
    /// Direct `ref T` or `Option[ref T]`, both represented as `rc_T*` with `None` as `NULL`.
    Direct,
    /// `Enum(eid)` or `Option[Enum(eid)]` (no custom drop) whose variant holds a `Direct` link.
    Enum(EnumId),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum CustomDropVisit {
    Struct(StructId),
    Enum(EnumId),
}

impl Emitter<'_> {
    pub(super) fn ensure_move_helper(&mut self, ty: &MirType) -> String {
        let fn_name = format!("denim_rt_move_{}", self.type_mangle(ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let c_ty = self.lower_type(ty);
        if c_ty.uses_null_zero_init() {
            self.needs_stddef_h = true;
        }
        let p_ty = CType::Ptr(child(c_ty.clone(), &mut self.tree));
        let p_deref = CExpr::deref(
            child(CExpr::ident("p", p_ty.clone()), &mut self.tree),
            &self.tree,
        );
        let zero_expr = zero_expr_for_type(&c_ty, &mut self.tree);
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
            CStmt::Return(Some(CExpr::ident("v", c_ty.clone()))),
        ];
        let helper = CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: vec![("p".to_string(), p_ty.clone())],
            ret: c_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
        fn_name
    }

    /// `xs.swap(i, j)`: trades two values bit for bit; `a == b` is fine.
    pub(super) fn ensure_swap_helper(&mut self, ty: &MirType) -> String {
        let fn_name = format!("denim_rt_swap_{}", self.type_mangle(ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let c_ty = self.lower_type(ty);
        if c_ty.uses_null_zero_init() {
            self.needs_stddef_h = true;
        }
        let ptr_ty = CType::Ptr(child(c_ty.clone(), &mut self.tree));
        let a_deref = CExpr::deref(
            child(CExpr::ident("a", ptr_ty.clone()), &mut self.tree),
            &self.tree,
        );
        let b_deref = CExpr::deref(
            child(CExpr::ident("b", ptr_ty.clone()), &mut self.tree),
            &self.tree,
        );
        let body = vec![
            CStmt::VarDecl {
                name: "t".to_string(),
                ty: c_ty.clone(),
                init: CInit::Expr(a_deref.clone()),
            },
            CStmt::Assign {
                lhs: a_deref,
                rhs: b_deref.clone(),
            },
            CStmt::Assign {
                lhs: b_deref,
                rhs: CExpr::ident("t", c_ty.clone()),
            },
        ];

        let helper = CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: vec![("a".to_string(), ptr_ty.clone()), ("b".to_string(), ptr_ty)],
            ret: CType::Void,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
        fn_name
    }

    pub(super) fn ensure_drop_helper(&mut self, ty: &MirType) -> String {
        let fn_name = format!("denim_rt_drop_{}", self.type_mangle(ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        // A recursive type's drop calls itself while its body is still being built.
        self.tree.declare_return(&fn_name, CType::Void);
        let c_ty = self.lower_type(ty);
        let p_ty = CType::Ptr(child(c_ty.clone(), &mut self.tree));
        let p_id = CExpr::ident("p", p_ty.clone());
        let mut locals = Vec::new();
        let mut unused_params = Vec::new();
        let mut body = Vec::new();

        match ty {
            MirType::String => {
                self.needs_free_fn = true;
                self.needs_stddef_h = true;
                self.ensure_str_type();
                self.std_helpers
                    .insert(crate::c_ast::StdRuntimeHelper::StrDrop);
                body.push(CStmt::Expr(CExpr::call(
                    "denim_rt_str_drop".to_string(),
                    vec![p_id],
                    CType::Void,
                )));
            }
            MirType::List { elem } => self.build_drop_list_body(elem, p_id, &mut body),
            MirType::Ref { inner } => self.build_drop_ref_body(inner, &c_ty, p_id, &mut body),
            MirType::Weak { .. } => self.build_drop_weak_body(&c_ty, p_id, &mut body),
            MirType::Fn { .. } => self.build_drop_fn_body(p_id, &mut body),
            MirType::Cap(_) => self.build_drop_cap_body(p_id, &mut body),
            MirType::Lock { inner } => {
                if self.mir.needs_drop(inner) {
                    let inner_drop = self.ensure_drop_helper(inner);
                    body.push(CStmt::Expr(CExpr::call_in(
                        inner_drop,
                        vec![CExpr::addr_of(
                            child(
                                field_access_ptr(p_id, "val", &mut self.tree),
                                &mut self.tree,
                            ),
                            &mut self.tree,
                        )],
                        &self.tree,
                    )));
                } else {
                    unused_params.push("p".to_string());
                }
            }
            MirType::Struct(sid) => {
                self.build_drop_struct_body(*sid, &c_ty, p_id, &mut body, &mut unused_params);
            }
            MirType::Enum(eid) => {
                self.build_drop_enum_body(*eid, &c_ty, p_id, &mut body, &mut unused_params);
            }
            MirType::Option(inner) => {
                self.build_drop_option_body(inner, p_id, &mut body, &mut unused_params);
            }
            MirType::Result { ok, err } => {
                self.build_drop_result_body(ok, err, &c_ty, p_id, &mut body, &mut unused_params);
            }
            MirType::Array { len, elem } if *len > 0 && self.mir.needs_drop(elem) => {
                self.build_drop_array_body(*len, elem, p_id, &mut locals, &mut body);
            }
            _ => {
                unused_params.push("p".to_string());
            }
        }

        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("p".to_string(), p_ty.clone())],
            ret: CType::Void,
            locals,
            unused_params,
            body,
        };
        self.push_rt_helper(helper);
        fn_name
    }

    fn build_drop_list_body(&mut self, elem: &MirType, p_id: CExpr, body: &mut Vec<CStmt>) {
        self.needs_free_fn = true;
        self.needs_stddef_h = true;
        let elem_c = self.lower_type(elem);
        let data_expr = field_access_ptr(p_id.clone(), "data", &mut self.tree);
        let len_expr = field_access_ptr(p_id.clone(), "len", &mut self.tree);
        let cap_expr = field_access_ptr(p_id.clone(), "cap", &mut self.tree);
        let alloc_expr = field_access_ptr(p_id, "alloc", &mut self.tree);
        let mut then_body = Vec::new();
        if self.mir.needs_drop(elem) {
            let elem_drop = self.ensure_drop_helper(elem);
            then_body.push(CStmt::VarDecl {
                name: "i".to_string(),
                ty: CType::Int(IntKind::Int),
                init: CInit::Expr(len_expr.clone()),
            });
            let i_id = CExpr::ident("i", CType::Int(IntKind::Int));
            then_body.push(CStmt::While {
                cond: CExpr::cmp(
                    CCmpOp::Gt,
                    child(i_id.clone(), &mut self.tree),
                    child(CExpr::int(0, IntKind::Int), &mut self.tree),
                ),
                body: vec![
                    CStmt::Assign {
                        lhs: i_id.clone(),
                        rhs: CExpr::wrap_arith(
                            CWrapOp::Sub,
                            IntKind::Int,
                            child(i_id.clone(), &mut self.tree),
                            child(CExpr::int(1, IntKind::Int), &mut self.tree),
                        ),
                    },
                    CStmt::Expr(CExpr::call_in(
                        elem_drop,
                        vec![CExpr::addr_of(
                            child(
                                CExpr::index(
                                    child(data_expr.clone(), &mut self.tree),
                                    child(i_id, &mut self.tree),
                                    &self.tree,
                                ),
                                &mut self.tree,
                            ),
                            &mut self.tree,
                        )],
                        &self.tree,
                    )),
                ],
            });
        }
        then_body.push(CStmt::Expr(CExpr::call(
            "denim_rt_a_free".to_string(),
            vec![
                alloc_expr.clone(),
                data_expr.clone(),
                CExpr::size_mul(
                    child(
                        CExpr::cast_to_size(child(cap_expr.clone(), &mut self.tree)),
                        &mut self.tree,
                    ),
                    child(CExpr::size_of(elem_c), &mut self.tree),
                ),
            ],
            CType::Void,
        )));
        then_body.push(CStmt::Assign {
            lhs: data_expr.clone(),
            rhs: CExpr::null(),
        });
        then_body.push(CStmt::Assign {
            lhs: len_expr,
            rhs: CExpr::int(0, IntKind::Int),
        });
        then_body.push(CStmt::Assign {
            lhs: cap_expr,
            rhs: CExpr::int(0, IntKind::Int),
        });
        then_body.push(CStmt::Assign {
            lhs: alloc_expr,
            rhs: CExpr::null(),
        });
        body.push(CStmt::If {
            cond: CExpr::cmp(
                CCmpOp::NotEq,
                child(data_expr, &mut self.tree),
                child(CExpr::null(), &mut self.tree),
            ),
            then_body,
            else_body: Vec::new(),
        });
    }

    fn build_drop_ref_body(
        &mut self,
        inner: &MirType,
        c_ty: &CType,
        p_id: CExpr,
        body: &mut Vec<CStmt>,
    ) {
        self.needs_free_fn = true;
        self.needs_stddef_h = true;
        if self.try_build_drop_ref_loop(inner, c_ty, p_id.clone(), body) {
            return;
        }
        let rc_id = CExpr::ident("rc", c_ty.clone());
        body.push(CStmt::VarDecl {
            name: "rc".to_string(),
            ty: c_ty.clone(),
            init: CInit::Expr(CExpr::deref(
                child(p_id.clone(), &mut self.tree),
                &self.tree,
            )),
        });
        let mut zero_strong_body = Vec::new();
        if self.mir.needs_drop(inner) {
            let inner_drop = self.ensure_drop_helper(inner);
            zero_strong_body.push(CStmt::Expr(CExpr::call_in(
                inner_drop,
                vec![CExpr::addr_of(
                    child(
                        field_access_ptr(rc_id.clone(), "val", &mut self.tree),
                        &mut self.tree,
                    ),
                    &mut self.tree,
                )],
                &self.tree,
            )));
        }
        let weak_f = field_access_ptr(rc_id.clone(), "weak", &mut self.tree);
        zero_strong_body.push(CStmt::Assign {
            lhs: weak_f.clone(),
            rhs: CExpr::wrap_arith(
                CWrapOp::Sub,
                IntKind::I64,
                child(weak_f.clone(), &mut self.tree),
                child(CExpr::int(1, IntKind::I64), &mut self.tree),
            ),
        });
        let rc_struct_ty = match c_ty {
            CType::Ptr(inner) => self.tree[*inner].clone(),
            other => other.clone(),
        };
        zero_strong_body.push(CStmt::If {
            cond: CExpr::cmp(
                CCmpOp::Eq,
                child(weak_f, &mut self.tree),
                child(CExpr::int(0, IntKind::I64), &mut self.tree),
            ),
            then_body: vec![CStmt::Expr(CExpr::call(
                "denim_rt_a_free".to_string(),
                vec![
                    field_access_ptr(rc_id.clone(), "alloc", &mut self.tree),
                    rc_id.clone(),
                    CExpr::size_of(rc_struct_ty),
                ],
                CType::Void,
            ))],
            else_body: Vec::new(),
        });

        let strong_f = field_access_ptr(rc_id.clone(), "strong", &mut self.tree);
        let then_body = vec![
            CStmt::Assign {
                lhs: CExpr::deref(child(p_id, &mut self.tree), &self.tree),
                rhs: CExpr::null(),
            },
            CStmt::Assign {
                lhs: strong_f.clone(),
                rhs: CExpr::wrap_arith(
                    CWrapOp::Sub,
                    IntKind::I64,
                    child(strong_f.clone(), &mut self.tree),
                    child(CExpr::int(1, IntKind::I64), &mut self.tree),
                ),
            },
            CStmt::If {
                cond: CExpr::cmp(
                    CCmpOp::Eq,
                    child(strong_f, &mut self.tree),
                    child(CExpr::int(0, IntKind::I64), &mut self.tree),
                ),
                then_body: zero_strong_body,
                else_body: Vec::new(),
            },
        ];
        body.push(CStmt::If {
            cond: CExpr::cmp(
                CCmpOp::NotEq,
                child(rc_id, &mut self.tree),
                child(CExpr::null(), &mut self.tree),
            ),
            then_body,
            else_body: Vec::new(),
        });
    }

    fn is_direct_self_link(ty: &MirType, target_inner: &MirType) -> bool {
        match ty {
            MirType::Ref { inner } => inner.as_ref() == target_inner,
            MirType::Option(opt) => match opt.as_ref() {
                MirType::Ref { inner } => inner.as_ref() == target_inner,
                _ => false,
            },
            _ => false,
        }
    }

    fn self_link_kind(
        &self,
        ty: &MirType,
        target_inner: &MirType,
        allow_enum: bool,
    ) -> Option<SelfLinkKind> {
        if Self::is_direct_self_link(ty, target_inner) {
            return Some(SelfLinkKind::Direct);
        }
        if !allow_enum {
            return None;
        }
        let eid = match ty {
            MirType::Enum(eid) => *eid,
            MirType::Option(opt) => match opt.as_ref() {
                MirType::Enum(eid) => *eid,
                _ => return None,
            },
            _ => return None,
        };
        if self.mir.enums[eid.0].drop_fn.is_some() {
            return None;
        }
        let has_tail_variant = self.mir.enums[eid.0].variants.iter().any(|v| {
            self.find_tail_link(&v.fields, target_inner, false)
                .is_some()
        });
        has_tail_variant.then_some(SelfLinkKind::Enum(eid))
    }

    /// Returns the lowest-index (dropped-last) self-link field that can be unrolled into a
    /// loop without changing the order of any custom `drop` method.
    fn find_tail_link(
        &self,
        fields: &[MirField],
        target_inner: &MirType,
        allow_enum: bool,
    ) -> Option<(usize, SelfLinkKind)> {
        let (idx, kind) = fields.iter().enumerate().find_map(|(i, f)| {
            self.self_link_kind(&f.ty, target_inner, allow_enum)
                .map(|k| (i, k))
        })?;
        // Fields before `idx` are normally dropped after the recursive call; moving their
        // drops before the next node is safe only when none of them can run a custom `drop`.
        let mut seen = HashSet::new();
        for f in &fields[..idx] {
            if self.may_run_custom_drop(&f.ty, &mut seen) {
                return None;
            }
        }
        Some((idx, kind))
    }

    fn may_run_custom_drop(&self, ty: &MirType, seen: &mut HashSet<CustomDropVisit>) -> bool {
        match ty {
            MirType::Int(_)
            | MirType::Float(_)
            | MirType::Bool
            | MirType::String
            | MirType::Void
            | MirType::View { .. }
            | MirType::Weak { .. }
            | MirType::Atomic { .. }
            | MirType::Ptr(_)
            | MirType::ViewPtr { .. }
            | MirType::RawPtr(_)
            | MirType::RawMutPtr(_)
            | MirType::TypeParam { .. } => false,
            MirType::Fn { .. } | MirType::Cap(_) => true,
            MirType::Array { len, elem } => *len > 0 && self.may_run_custom_drop(elem, seen),
            MirType::List { elem }
            | MirType::Ref { inner: elem }
            | MirType::Lock { inner: elem }
            | MirType::Option(elem) => self.may_run_custom_drop(elem, seen),
            MirType::Result { ok, err } => {
                self.may_run_custom_drop(ok, seen) || self.may_run_custom_drop(err, seen)
            }
            MirType::Struct(sid) => {
                if self.mir.structs[sid.0].drop_fn.is_some() {
                    return true;
                }
                if !seen.insert(CustomDropVisit::Struct(*sid)) {
                    return false;
                }
                self.mir.structs[sid.0]
                    .fields
                    .iter()
                    .any(|f| self.may_run_custom_drop(&f.ty, seen))
            }
            MirType::Enum(eid) => {
                if self.mir.enums[eid.0].drop_fn.is_some() {
                    return true;
                }
                if !seen.insert(CustomDropVisit::Enum(*eid)) {
                    return false;
                }
                self.mir.enums[eid.0].variants.iter().any(|v| {
                    v.fields
                        .iter()
                        .any(|f| self.may_run_custom_drop(&f.ty, seen))
                })
            }
        }
    }

    fn try_build_drop_ref_loop(
        &mut self,
        inner: &MirType,
        c_ty: &CType,
        p_id: CExpr,
        body: &mut Vec<CStmt>,
    ) -> bool {
        let rc_id = CExpr::ident("rc", c_ty.clone());
        let next_id = CExpr::ident("next", c_ty.clone());
        let val_stmts = match inner {
            MirType::Struct(sid) => {
                if self.is_std_resource_struct(*sid) {
                    return false;
                }
                let Some((link_idx, link_kind)) =
                    self.find_tail_link(&self.mir.structs[sid.0].fields, inner, true)
                else {
                    return false;
                };
                self.build_struct_loop_step(*sid, link_idx, link_kind, &rc_id, &next_id)
            }
            MirType::Enum(eid) => {
                let variant_links: Vec<Option<usize>> = self.mir.enums[eid.0]
                    .variants
                    .iter()
                    .map(|v| {
                        self.find_tail_link(&v.fields, inner, false)
                            .map(|(idx, _)| idx)
                    })
                    .collect();
                if !variant_links.iter().any(Option::is_some) {
                    return false;
                }
                self.build_enum_loop_step(*eid, &variant_links, &rc_id, &next_id)
            }
            _ => return false,
        };

        let rc_struct_ty = match c_ty {
            CType::Ptr(pt) => self.tree[*pt].clone(),
            other => other.clone(),
        };
        body.push(CStmt::VarDecl {
            name: "rc".to_string(),
            ty: c_ty.clone(),
            init: CInit::Expr(CExpr::deref(
                child(p_id.clone(), &mut self.tree),
                &self.tree,
            )),
        });
        body.push(CStmt::If {
            cond: CExpr::cmp(
                CCmpOp::NotEq,
                child(rc_id.clone(), &mut self.tree),
                child(CExpr::null(), &mut self.tree),
            ),
            then_body: vec![CStmt::Assign {
                lhs: CExpr::deref(child(p_id, &mut self.tree), &self.tree),
                rhs: CExpr::null(),
            }],
            else_body: Vec::new(),
        });

        let strong_f = field_access_ptr(rc_id.clone(), "strong", &mut self.tree);
        let weak_f = field_access_ptr(rc_id.clone(), "weak", &mut self.tree);
        let mut loop_body = vec![
            CStmt::Assign {
                lhs: strong_f.clone(),
                rhs: CExpr::wrap_arith(
                    CWrapOp::Sub,
                    IntKind::I64,
                    child(strong_f.clone(), &mut self.tree),
                    child(CExpr::int(1, IntKind::I64), &mut self.tree),
                ),
            },
            CStmt::If {
                cond: CExpr::cmp(
                    CCmpOp::NotEq,
                    child(strong_f, &mut self.tree),
                    child(CExpr::int(0, IntKind::I64), &mut self.tree),
                ),
                then_body: vec![CStmt::Return(None)],
                else_body: Vec::new(),
            },
            CStmt::VarDecl {
                name: "next".to_string(),
                ty: c_ty.clone(),
                init: CInit::Expr(CExpr::null()),
            },
        ];
        loop_body.extend(val_stmts);
        loop_body.push(CStmt::Assign {
            lhs: weak_f.clone(),
            rhs: CExpr::wrap_arith(
                CWrapOp::Sub,
                IntKind::I64,
                child(weak_f.clone(), &mut self.tree),
                child(CExpr::int(1, IntKind::I64), &mut self.tree),
            ),
        });
        loop_body.push(CStmt::If {
            cond: CExpr::cmp(
                CCmpOp::Eq,
                child(weak_f, &mut self.tree),
                child(CExpr::int(0, IntKind::I64), &mut self.tree),
            ),
            then_body: vec![CStmt::Expr(CExpr::call(
                "denim_rt_a_free".to_string(),
                vec![
                    field_access_ptr(rc_id.clone(), "alloc", &mut self.tree),
                    rc_id.clone(),
                    CExpr::size_of(rc_struct_ty),
                ],
                CType::Void,
            ))],
            else_body: Vec::new(),
        });
        loop_body.push(CStmt::Assign {
            lhs: rc_id.clone(),
            rhs: next_id,
        });
        body.push(CStmt::While {
            cond: CExpr::cmp(
                CCmpOp::NotEq,
                child(rc_id, &mut self.tree),
                child(CExpr::null(), &mut self.tree),
            ),
            body: loop_body,
        });
        true
    }

    fn build_struct_loop_step(
        &mut self,
        sid: StructId,
        link_idx: usize,
        link_kind: SelfLinkKind,
        rc_id: &CExpr,
        next_id: &CExpr,
    ) -> Vec<CStmt> {
        let val_expr = field_access_ptr(rc_id.clone(), "val", &mut self.tree);
        let drop_fn = self.mir.structs[sid.0].drop_fn;
        let fields: Vec<(String, MirType)> = self.mir.structs[sid.0]
            .fields
            .iter()
            .map(|f| (format!("f_{}", f.name), f.ty.clone()))
            .collect();
        let mut stmts = Vec::new();
        for (idx, (fname, fty)) in fields.iter().enumerate().rev() {
            let f_expr = field_access(val_expr.clone(), fname, &mut self.tree);
            if idx == link_idx {
                match link_kind {
                    SelfLinkKind::Direct => {
                        stmts.push(CStmt::Assign {
                            lhs: next_id.clone(),
                            rhs: f_expr.clone(),
                        });
                        stmts.push(CStmt::Assign {
                            lhs: f_expr,
                            rhs: CExpr::null(),
                        });
                    }
                    SelfLinkKind::Enum(link_eid) => {
                        self.emit_enum_link_extract(
                            link_eid,
                            &MirType::Struct(sid),
                            f_expr,
                            next_id,
                            &mut stmts,
                        );
                    }
                }
            } else if self.mir.needs_drop(fty) {
                let fdrop = self.ensure_drop_helper(fty);
                stmts.push(CStmt::Expr(CExpr::call_in(
                    fdrop,
                    vec![CExpr::addr_of(
                        child(f_expr, &mut self.tree),
                        &mut self.tree,
                    )],
                    &self.tree,
                )));
            }
        }
        let Some(drop_fid) = drop_fn else {
            return stmts;
        };
        let mut all = vec![CStmt::Expr(CExpr::call_in(
            self.fn_c_names[drop_fid.0].clone(),
            vec![CExpr::addr_of(
                child(val_expr.clone(), &mut self.tree),
                &mut self.tree,
            )],
            &self.tree,
        ))];
        all.extend(stmts);
        let val_c_ty = self.lower_type(&MirType::Struct(sid));
        all.push(CStmt::Assign {
            lhs: val_expr,
            rhs: zero_expr_for_type(&val_c_ty, &mut self.tree),
        });
        all
    }

    fn emit_enum_link_extract(
        &mut self,
        link_eid: EnumId,
        target_inner: &MirType,
        enum_expr: CExpr,
        next_id: &CExpr,
        out: &mut Vec<CStmt>,
    ) {
        let variant_links: Vec<Option<usize>> = self.mir.enums[link_eid.0]
            .variants
            .iter()
            .map(|v| {
                self.find_tail_link(&v.fields, target_inner, false)
                    .map(|(idx, _)| idx)
            })
            .collect();
        self.emit_enum_variant_drops(link_eid, &variant_links, &enum_expr, next_id, out);
        let enum_c_ty = self.lower_type(&MirType::Enum(link_eid));
        out.push(CStmt::Assign {
            lhs: enum_expr,
            rhs: zero_expr_for_type(&enum_c_ty, &mut self.tree),
        });
    }

    fn build_enum_loop_step(
        &mut self,
        eid: EnumId,
        variant_links: &[Option<usize>],
        rc_id: &CExpr,
        next_id: &CExpr,
    ) -> Vec<CStmt> {
        let val_expr = field_access_ptr(rc_id.clone(), "val", &mut self.tree);
        let drop_fn = self.mir.enums[eid.0].drop_fn;
        let tag_kind = self.enum_tag_kind_of(eid);
        let enum_c_ty = self.lower_type(&MirType::Enum(eid));
        let mut stmts = Vec::new();
        if let Some(drop_fid) = drop_fn {
            stmts.push(CStmt::Expr(CExpr::call_in(
                self.fn_c_names[drop_fid.0].clone(),
                vec![CExpr::addr_of(
                    child(val_expr.clone(), &mut self.tree),
                    &mut self.tree,
                )],
                &self.tree,
            )));
        }
        self.emit_enum_variant_drops(eid, variant_links, &val_expr, next_id, &mut stmts);
        stmts.push(CStmt::Assign {
            lhs: val_expr.clone(),
            rhs: zero_expr_for_type(&enum_c_ty, &mut self.tree),
        });
        if drop_fn.is_some() {
            vec![CStmt::If {
                cond: CExpr::cmp(
                    CCmpOp::NotEq,
                    child(
                        field_access(val_expr, "tag", &mut self.tree),
                        &mut self.tree,
                    ),
                    child(CExpr::int(0, tag_kind), &mut self.tree),
                ),
                then_body: stmts,
                else_body: Vec::new(),
            }]
        } else {
            stmts
        }
    }

    fn emit_enum_variant_drops(
        &mut self,
        eid: EnumId,
        variant_links: &[Option<usize>],
        enum_expr: &CExpr,
        next_id: &CExpr,
        out: &mut Vec<CStmt>,
    ) {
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
        let tag_expr = field_access(enum_expr.clone(), "tag", &mut self.tree);
        let data_expr = field_access(enum_expr.clone(), "data", &mut self.tree);
        let tag_kind = self.enum_tag_kind_of(eid);
        for (v_idx, vfields) in &variants {
            // A variant without fields has no member in the union.
            if vfields.is_empty() {
                continue;
            }
            let link_idx = variant_links[*v_idx];
            let mut v_stmts = Vec::new();
            let v_mem = field_access(data_expr.clone(), &format!("v_{v_idx}"), &mut self.tree);
            for (f_idx, (fname, fty)) in vfields.iter().enumerate().rev() {
                let f_expr = field_access(v_mem.clone(), fname, &mut self.tree);
                if Some(f_idx) == link_idx {
                    v_stmts.push(CStmt::Assign {
                        lhs: next_id.clone(),
                        rhs: f_expr.clone(),
                    });
                    v_stmts.push(CStmt::Assign {
                        lhs: f_expr,
                        rhs: CExpr::null(),
                    });
                } else if self.mir.needs_drop(fty) {
                    let fdrop = self.ensure_drop_helper(fty);
                    v_stmts.push(CStmt::Expr(CExpr::call_in(
                        fdrop,
                        vec![CExpr::addr_of(
                            child(f_expr, &mut self.tree),
                            &mut self.tree,
                        )],
                        &self.tree,
                    )));
                }
            }
            if !v_stmts.is_empty() {
                out.push(CStmt::If {
                    cond: CExpr::cmp(
                        CCmpOp::Eq,
                        child(tag_expr.clone(), &mut self.tree),
                        child(
                            CExpr::int(i128::try_from(*v_idx + 1).unwrap_or(1), tag_kind),
                            &mut self.tree,
                        ),
                    ),
                    then_body: v_stmts,
                    else_body: Vec::new(),
                });
            }
        }
    }

    fn build_drop_weak_body(&mut self, c_ty: &CType, p_id: CExpr, body: &mut Vec<CStmt>) {
        self.needs_free_fn = true;
        self.needs_stddef_h = true;
        let rc_id = CExpr::ident("rc", c_ty.clone());
        body.push(CStmt::VarDecl {
            name: "rc".to_string(),
            ty: c_ty.clone(),
            init: CInit::Expr(CExpr::deref(
                child(p_id.clone(), &mut self.tree),
                &self.tree,
            )),
        });
        let rc_struct_ty = match c_ty {
            CType::Ptr(inner) => self.tree[*inner].clone(),
            other => other.clone(),
        };
        let weak_f = field_access_ptr(rc_id.clone(), "weak", &mut self.tree);
        let then_body = vec![
            CStmt::Assign {
                lhs: CExpr::deref(child(p_id, &mut self.tree), &self.tree),
                rhs: CExpr::null(),
            },
            CStmt::Assign {
                lhs: weak_f.clone(),
                rhs: CExpr::wrap_arith(
                    CWrapOp::Sub,
                    IntKind::I64,
                    child(weak_f.clone(), &mut self.tree),
                    child(CExpr::int(1, IntKind::I64), &mut self.tree),
                ),
            },
            CStmt::If {
                cond: CExpr::cmp(
                    CCmpOp::Eq,
                    child(weak_f, &mut self.tree),
                    child(CExpr::int(0, IntKind::I64), &mut self.tree),
                ),
                then_body: vec![CStmt::Expr(CExpr::call(
                    "denim_rt_a_free".to_string(),
                    vec![
                        field_access_ptr(rc_id.clone(), "alloc", &mut self.tree),
                        rc_id.clone(),
                        CExpr::size_of(rc_struct_ty),
                    ],
                    CType::Void,
                ))],
                else_body: Vec::new(),
            },
        ];
        body.push(CStmt::If {
            cond: CExpr::cmp(
                CCmpOp::NotEq,
                child(rc_id, &mut self.tree),
                child(CExpr::null(), &mut self.tree),
            ),
            then_body,
            else_body: Vec::new(),
        });
    }

    fn build_drop_fn_body(&mut self, p_id: CExpr, body: &mut Vec<CStmt>) {
        self.needs_stddef_h = true;
        let drop_f = field_access_ptr(p_id.clone(), "drop", &mut self.tree);
        let env_f = field_access_ptr(p_id.clone(), "env", &mut self.tree);
        let fn_f = field_access_ptr(p_id, "fn", &mut self.tree);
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
                rhs: CExpr::null(),
            },
            CStmt::Assign {
                lhs: env_f.clone(),
                rhs: CExpr::null(),
            },
            CStmt::Assign {
                lhs: fn_f.clone(),
                rhs: CExpr::null(),
            },
            CStmt::Expr(CExpr::call_indirect(
                child(CExpr::ident("d", CType::DropFnPtr), &mut self.tree),
                vec![CExpr::ident("e", CType::VoidPtr)],
                &self.tree,
            )),
        ];
        let else_body = vec![
            CStmt::Assign {
                lhs: fn_f,
                rhs: CExpr::null(),
            },
            CStmt::Assign {
                lhs: env_f.clone(),
                rhs: CExpr::null(),
            },
            CStmt::Assign {
                lhs: drop_f.clone(),
                rhs: CExpr::null(),
            },
        ];
        body.push(CStmt::If {
            cond: CExpr::and(
                child(
                    CExpr::cmp(
                        CCmpOp::NotEq,
                        child(drop_f, &mut self.tree),
                        child(CExpr::null(), &mut self.tree),
                    ),
                    &mut self.tree,
                ),
                child(
                    CExpr::cmp(
                        CCmpOp::NotEq,
                        child(env_f, &mut self.tree),
                        child(CExpr::null(), &mut self.tree),
                    ),
                    &mut self.tree,
                ),
            ),
            then_body,
            else_body,
        });
    }

    fn build_drop_cap_body(&mut self, p_id: CExpr, body: &mut Vec<CStmt>) {
        self.mark_cap_context_needed();
        let vt_f = field_access_ptr(p_id.clone(), "vt", &mut self.tree);
        let ctx_f = field_access_ptr(p_id, "ctx", &mut self.tree);
        let drop_f = field_access_ptr(vt_f.clone(), "drop", &mut self.tree);
        let then_body = vec![
            CStmt::VarDecl {
                name: "d".to_string(),
                ty: CType::DropFnPtr,
                init: CInit::Expr(drop_f.clone()),
            },
            CStmt::VarDecl {
                name: "c".to_string(),
                ty: CType::VoidPtr,
                init: CInit::Expr(ctx_f.clone()),
            },
            CStmt::Assign {
                lhs: ctx_f.clone(),
                rhs: CExpr::null(),
            },
            CStmt::Assign {
                lhs: vt_f.clone(),
                rhs: CExpr::null(),
            },
            CStmt::Expr(CExpr::call_indirect(
                child(CExpr::ident("d", CType::DropFnPtr), &mut self.tree),
                vec![CExpr::ident("c", CType::VoidPtr)],
                &self.tree,
            )),
        ];
        let else_body = vec![
            CStmt::Assign {
                lhs: ctx_f,
                rhs: CExpr::null(),
            },
            CStmt::Assign {
                lhs: vt_f.clone(),
                rhs: CExpr::null(),
            },
        ];
        body.push(CStmt::If {
            cond: CExpr::and(
                child(
                    CExpr::cmp(
                        CCmpOp::NotEq,
                        child(vt_f, &mut self.tree),
                        child(CExpr::null(), &mut self.tree),
                    ),
                    &mut self.tree,
                ),
                child(
                    CExpr::cmp(
                        CCmpOp::NotEq,
                        child(drop_f, &mut self.tree),
                        child(CExpr::null(), &mut self.tree),
                    ),
                    &mut self.tree,
                ),
            ),
            then_body,
            else_body,
        });
    }

    pub(super) fn is_std_resource_struct(&self, sid: StructId) -> bool {
        self.mir.structs[sid.0].is_std_resource_struct()
    }

    fn build_drop_struct_body(
        &mut self,
        sid: StructId,
        c_ty: &CType,
        p_id: CExpr,
        body: &mut Vec<CStmt>,
        unused_params: &mut Vec<String>,
    ) {
        if self.is_std_resource_struct(sid) {
            self.build_drop_resource_body(sid, p_id, body, unused_params);
            return;
        }
        let drop_fn = self.mir.structs[sid.0].drop_fn;
        if let Some(drop_fid) = drop_fn {
            body.push(CStmt::Expr(CExpr::call_in(
                self.fn_c_names[drop_fid.0].clone(),
                vec![p_id.clone()],
                &self.tree,
            )));
        }
        let fields: Vec<(String, MirType)> = self.mir.structs[sid.0]
            .fields
            .iter()
            .map(|f| (format!("f_{}", f.name), f.ty.clone()))
            .collect();
        for (fname, fty) in fields.iter().rev() {
            if self.mir.needs_drop(fty) {
                let fdrop = self.ensure_drop_helper(fty);
                body.push(CStmt::Expr(CExpr::call_in(
                    fdrop,
                    vec![CExpr::addr_of(
                        child(
                            field_access_ptr(p_id.clone(), fname, &mut self.tree),
                            &mut self.tree,
                        ),
                        &mut self.tree,
                    )],
                    &self.tree,
                )));
            }
        }
        if drop_fn.is_some() {
            body.push(CStmt::Assign {
                lhs: CExpr::deref(child(p_id, &mut self.tree), &self.tree),
                rhs: zero_expr_for_type(c_ty, &mut self.tree),
            });
        } else if body.is_empty() {
            unused_params.push("p".to_string());
        }
    }

    fn build_drop_resource_body(
        &mut self,
        sid: StructId,
        p_id: CExpr,
        body: &mut Vec<CStmt>,
        unused_params: &mut Vec<String>,
    ) {
        let pkg = self.mir.structs[sid.0].pkg.as_deref();
        let name = self.mir.structs[sid.0].name.as_str();
        match (pkg, name) {
            (Some("std_io"), "Stream") => {
                self.mark_std_io_needed();
                self.std_helpers
                    .insert(crate::c_ast::StdRuntimeHelper::StreamDrop);
                let fd_f = field_access_ptr(p_id.clone(), "f_fd", &mut self.tree);
                let owned_f = field_access_ptr(p_id.clone(), "f_owned", &mut self.tree);
                let sim_f = field_access_ptr(p_id, "f_sim", &mut self.tree);
                body.push(CStmt::Expr(CExpr::call(
                    "denim_rt_stream_drop_raw".to_string(),
                    vec![fd_f.clone(), owned_f.clone(), sim_f.clone()],
                    CType::Void,
                )));
                body.push(CStmt::Assign {
                    lhs: fd_f,
                    rhs: CExpr::int(-1, IntKind::Int),
                });
                body.push(CStmt::Assign {
                    lhs: owned_f,
                    rhs: CExpr::boolean(false),
                });
                body.push(CStmt::Assign {
                    lhs: sim_f,
                    rhs: CExpr::int(0, IntKind::Int),
                });
            }
            (Some("std_fs"), "SimDir") => {
                self.mark_cap_context_needed();
                self.std_helpers
                    .insert(crate::c_ast::StdRuntimeHelper::FsDir);
                let h_f = field_access_ptr(p_id, "f_handle", &mut self.tree);
                body.push(CStmt::Expr(CExpr::call(
                    "denim_rt_fs_dir_drop_raw".to_string(),
                    vec![h_f.clone()],
                    CType::Void,
                )));
                body.push(CStmt::Assign {
                    lhs: h_f,
                    rhs: CExpr::int(0, IntKind::Int),
                });
            }
            (Some("std_sim"), "Disk") => {
                self.mark_cap_context_needed();
                self.std_helpers
                    .insert(crate::c_ast::StdRuntimeHelper::SimDiskDrop);
                let h_f = field_access_ptr(p_id, "f_handle", &mut self.tree);
                body.push(CStmt::Expr(CExpr::call(
                    "denim_rt_sim_disk_drop".to_string(),
                    vec![h_f.clone()],
                    CType::Void,
                )));
                body.push(CStmt::Assign {
                    lhs: h_f,
                    rhs: CExpr::int(0, IntKind::Int),
                });
            }
            _ => {
                unused_params.push("p".to_string());
            }
        }
    }

    fn build_drop_enum_body(
        &mut self,
        eid: EnumId,
        c_ty: &CType,
        p_id: CExpr,
        body: &mut Vec<CStmt>,
        unused_params: &mut Vec<String>,
    ) {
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
        let drop_fn = self.mir.enums[eid.0].drop_fn;
        let mut any_drop = drop_fn.is_some();
        let tag_expr = field_access_ptr(p_id.clone(), "tag", &mut self.tree);
        let data_expr = field_access_ptr(p_id.clone(), "data", &mut self.tree);
        let tag_kind = self.enum_tag_kind_of(eid);
        if let Some(drop_fid) = drop_fn {
            body.push(CStmt::If {
                cond: CExpr::cmp(
                    CCmpOp::Eq,
                    child(tag_expr.clone(), &mut self.tree),
                    child(CExpr::int(0, tag_kind), &mut self.tree),
                ),
                then_body: vec![CStmt::Return(None)],
                else_body: Vec::new(),
            });
            body.push(CStmt::Expr(CExpr::call_in(
                self.fn_c_names[drop_fid.0].clone(),
                vec![p_id.clone()],
                &self.tree,
            )));
        }
        for (v_idx, vfields) in &variants {
            // A variant without fields has no member in the union.
            if vfields.is_empty() {
                continue;
            }
            let mut v_stmts = Vec::new();
            let v_mem = field_access(data_expr.clone(), &format!("v_{v_idx}"), &mut self.tree);
            for (fname, fty) in vfields.iter().rev() {
                if self.mir.needs_drop(fty) {
                    any_drop = true;
                    let fdrop = self.ensure_drop_helper(fty);
                    v_stmts.push(CStmt::Expr(CExpr::call_in(
                        fdrop,
                        vec![CExpr::addr_of(
                            child(
                                field_access(v_mem.clone(), fname, &mut self.tree),
                                &mut self.tree,
                            ),
                            &mut self.tree,
                        )],
                        &self.tree,
                    )));
                }
            }
            if !v_stmts.is_empty() {
                body.push(CStmt::If {
                    cond: CExpr::cmp(
                        CCmpOp::Eq,
                        child(tag_expr.clone(), &mut self.tree),
                        child(
                            CExpr::int(i128::try_from(*v_idx + 1).unwrap_or(1), tag_kind),
                            &mut self.tree,
                        ),
                    ),
                    then_body: v_stmts,
                    else_body: Vec::new(),
                });
            }
        }
        if any_drop {
            body.push(CStmt::Assign {
                lhs: CExpr::deref(child(p_id, &mut self.tree), &self.tree),
                rhs: zero_expr_for_type(c_ty, &mut self.tree),
            });
        } else {
            unused_params.push("p".to_string());
        }
    }

    fn build_drop_option_body(
        &mut self,
        inner: &MirType,
        p_id: CExpr,
        body: &mut Vec<CStmt>,
        unused_params: &mut Vec<String>,
    ) {
        if !self.mir.needs_drop(inner) {
            unused_params.push("p".to_string());
            return;
        }
        let inner_drop = self.ensure_drop_helper(inner);
        match self.option_layout(inner) {
            OptionLayout::NullPtr | OptionLayout::NullFn => {
                // `drop_ref`, `drop_weak`, and `drop_fn` are already null-safe and clear `*p`.
                body.push(CStmt::Expr(CExpr::call_in(
                    inner_drop,
                    vec![p_id],
                    &self.tree,
                )));
            }
            OptionLayout::NullView => {
                unused_params.push("p".to_string());
            }
            OptionLayout::EnumNiche(_) => {
                // Enum variants are 1-based (`1..=N`) and `None` is `0`, so `drop_E` is already
                // a no-op on `tag == 0` and zeroes `*p` back to `None` after dropping.
                body.push(CStmt::Expr(CExpr::call_in(
                    inner_drop,
                    vec![p_id],
                    &self.tree,
                )));
            }
            OptionLayout::Tagged => {
                let tag_expr = field_access_ptr(p_id.clone(), "tag", &mut self.tree);
                let some_val = field_access(
                    field_access(
                        field_access_ptr(p_id, "data", &mut self.tree),
                        "some",
                        &mut self.tree,
                    ),
                    "f_0",
                    &mut self.tree,
                );
                body.push(CStmt::If {
                    cond: CExpr::cmp(
                        CCmpOp::Eq,
                        child(tag_expr.clone(), &mut self.tree),
                        child(CExpr::int(1, IntKind::U8), &mut self.tree),
                    ),
                    then_body: vec![
                        CStmt::Expr(CExpr::call_in(
                            inner_drop,
                            vec![CExpr::addr_of(
                                child(some_val, &mut self.tree),
                                &mut self.tree,
                            )],
                            &self.tree,
                        )),
                        CStmt::Assign {
                            lhs: tag_expr,
                            rhs: CExpr::int(0, IntKind::U8),
                        },
                    ],
                    else_body: Vec::new(),
                });
            }
        }
    }

    fn build_drop_result_body(
        &mut self,
        ok: &MirType,
        err: &MirType,
        c_ty: &CType,
        p_id: CExpr,
        body: &mut Vec<CStmt>,
        unused_params: &mut Vec<String>,
    ) {
        let ok_drop = self.mir.needs_drop(ok);
        let err_drop = self.mir.needs_drop(err);
        if !ok_drop && !err_drop {
            unused_params.push("p".to_string());
            return;
        }
        let tag_expr = field_access_ptr(p_id.clone(), "tag", &mut self.tree);
        let data_expr = field_access_ptr(p_id.clone(), "data", &mut self.tree);
        let then_body = if ok_drop {
            let d = self.ensure_drop_helper(ok);
            let ok_val = field_access(
                field_access(data_expr.clone(), "ok", &mut self.tree),
                "f_0",
                &mut self.tree,
            );
            vec![CStmt::Expr(CExpr::call_in(
                d,
                vec![CExpr::addr_of(
                    child(ok_val, &mut self.tree),
                    &mut self.tree,
                )],
                &self.tree,
            ))]
        } else {
            Vec::new()
        };
        let else_body = if err_drop {
            let d = self.ensure_drop_helper(err);
            let err_val = field_access(
                field_access(data_expr, "err", &mut self.tree),
                "f_0",
                &mut self.tree,
            );
            vec![CStmt::Expr(CExpr::call_in(
                d,
                vec![CExpr::addr_of(
                    child(err_val, &mut self.tree),
                    &mut self.tree,
                )],
                &self.tree,
            ))]
        } else {
            Vec::new()
        };
        if ok_drop {
            body.push(CStmt::If {
                cond: CExpr::cmp(
                    CCmpOp::Eq,
                    child(tag_expr, &mut self.tree),
                    child(
                        CExpr::converted(
                            CExpr::int(0, IntKind::I32),
                            CType::Int(IntKind::U8),
                            &mut self.tree,
                        ),
                        &mut self.tree,
                    ),
                ),
                then_body,
                else_body,
            });
        } else {
            body.push(CStmt::If {
                cond: CExpr::cmp(
                    CCmpOp::Eq,
                    child(tag_expr, &mut self.tree),
                    child(
                        CExpr::converted(
                            CExpr::int(1, IntKind::I32),
                            CType::Int(IntKind::U8),
                            &mut self.tree,
                        ),
                        &mut self.tree,
                    ),
                ),
                then_body: else_body,
                else_body: Vec::new(),
            });
        }
        body.push(CStmt::Assign {
            lhs: CExpr::deref(child(p_id, &mut self.tree), &self.tree),
            rhs: zero_expr_for_type(c_ty, &mut self.tree),
        });
    }

    fn build_drop_array_body(
        &mut self,
        len: usize,
        elem: &MirType,
        p_id: CExpr,
        locals: &mut Vec<(String, CType)>,
        body: &mut Vec<CStmt>,
    ) {
        let elem_drop = self.ensure_drop_helper(elem);
        locals.push(("i".to_string(), CType::Int(IntKind::Int)));
        let i_id = CExpr::ident("i", CType::Int(IntKind::Int));
        body.push(CStmt::Assign {
            lhs: i_id.clone(),
            rhs: CExpr::int(i128::try_from(len).unwrap_or(0), IntKind::Int),
        });
        body.push(CStmt::While {
            cond: CExpr::cmp(
                CCmpOp::Gt,
                child(i_id.clone(), &mut self.tree),
                child(CExpr::int(0, IntKind::Int), &mut self.tree),
            ),
            body: vec![
                CStmt::Assign {
                    lhs: i_id.clone(),
                    rhs: CExpr::wrap_arith(
                        CWrapOp::Sub,
                        IntKind::Int,
                        child(i_id.clone(), &mut self.tree),
                        child(CExpr::int(1, IntKind::Int), &mut self.tree),
                    ),
                },
                CStmt::Expr(CExpr::call_in(
                    elem_drop,
                    vec![CExpr::addr_of(
                        child(
                            CExpr::index(
                                child(
                                    field_access_ptr(p_id, "data", &mut self.tree),
                                    &mut self.tree,
                                ),
                                child(i_id, &mut self.tree),
                                &self.tree,
                            ),
                            &mut self.tree,
                        ),
                        &mut self.tree,
                    )],
                    &self.tree,
                )),
            ],
        });
    }
}
