//! On-demand move and drop runtime helpers for owned/managed values.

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
        let a_deref = CExpr::Deref(Box::new(CExpr::Ident("a".to_string())));
        let b_deref = CExpr::Deref(Box::new(CExpr::Ident("b".to_string())));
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
                rhs: CExpr::Ident("t".to_string()),
            },
        ];
        let ptr_ty = CType::Ptr(Box::new(c_ty));
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: vec![("a".to_string(), ptr_ty.clone()), ("b".to_string(), ptr_ty)],
            ret: CType::Void,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    pub(super) fn ensure_drop_helper(&mut self, ty: &MirType) -> String {
        let fn_name = format!("denim_rt_drop_{}", self.type_mangle(ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let c_ty = self.lower_type(ty);
        let p_id = CExpr::Ident("p".to_string());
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
                body.push(CStmt::Expr(CExpr::Call {
                    callee: "denim_rt_str_drop".to_string(),
                    args: vec![p_id],
                }));
            }
            MirType::List { elem } => self.build_drop_list_body(elem, p_id, &mut body),
            MirType::Ref { inner } => self.build_drop_ref_body(inner, &c_ty, p_id, &mut body),
            MirType::Weak { .. } => self.build_drop_weak_body(&c_ty, p_id, &mut body),
            MirType::Fn { .. } => self.build_drop_fn_body(p_id, &mut body),
            MirType::Cap(_) => self.build_drop_cap_body(p_id, &mut body),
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

    fn build_drop_list_body(&mut self, elem: &MirType, p_id: CExpr, body: &mut Vec<CStmt>) {
        self.needs_free_fn = true;
        self.needs_stddef_h = true;
        let elem_c = self.lower_type(elem);
        let data_expr = field_access_ptr(p_id.clone(), "data");
        let len_expr = field_access_ptr(p_id.clone(), "len");
        let cap_expr = field_access_ptr(p_id.clone(), "cap");
        let alloc_expr = field_access_ptr(p_id, "alloc");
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
            callee: "denim_rt_a_free".to_string(),
            args: vec![
                alloc_expr.clone(),
                data_expr.clone(),
                CExpr::SizeMul(
                    Box::new(CExpr::CastToSize(Box::new(cap_expr.clone()))),
                    Box::new(CExpr::SizeOf(elem_c)),
                ),
            ],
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
        then_body.push(CStmt::Assign {
            lhs: alloc_expr,
            rhs: CExpr::Ident("NULL".to_string()),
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
        let rc_struct_ty = match c_ty {
            CType::Ptr(inner) => inner.as_ref().clone(),
            other => other.clone(),
        };
        zero_strong_body.push(CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::Eq,
                lhs: Box::new(weak_f),
                rhs: Box::new(CExpr::IntLit(0, IntKind::I64)),
            },
            then_body: vec![CStmt::Expr(CExpr::Call {
                callee: "denim_rt_a_free".to_string(),
                args: vec![
                    field_access_ptr(rc_id.clone(), "alloc"),
                    rc_id.clone(),
                    CExpr::SizeOf(rc_struct_ty),
                ],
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
        let rc_id = CExpr::Ident("rc".to_string());
        let next_id = CExpr::Ident("next".to_string());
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
            CType::Ptr(pt) => pt.as_ref().clone(),
            other => other.clone(),
        };
        body.push(CStmt::VarDecl {
            name: "rc".to_string(),
            ty: c_ty.clone(),
            init: CInit::Expr(CExpr::Deref(Box::new(p_id.clone()))),
        });
        body.push(CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::NotEq,
                lhs: Box::new(rc_id.clone()),
                rhs: Box::new(CExpr::Ident("NULL".to_string())),
            },
            then_body: vec![CStmt::Assign {
                lhs: CExpr::Deref(Box::new(p_id)),
                rhs: CExpr::Ident("NULL".to_string()),
            }],
            else_body: Vec::new(),
        });

        let strong_f = field_access_ptr(rc_id.clone(), "strong");
        let weak_f = field_access_ptr(rc_id.clone(), "weak");
        let mut loop_body = vec![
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
                    op: CCmpOp::NotEq,
                    lhs: Box::new(strong_f),
                    rhs: Box::new(CExpr::IntLit(0, IntKind::I64)),
                },
                then_body: vec![CStmt::Return(None)],
                else_body: Vec::new(),
            },
            CStmt::VarDecl {
                name: "next".to_string(),
                ty: c_ty.clone(),
                init: CInit::Expr(CExpr::Ident("NULL".to_string())),
            },
        ];
        loop_body.extend(val_stmts);
        loop_body.push(CStmt::Assign {
            lhs: weak_f.clone(),
            rhs: CExpr::WrapArith {
                op: CWrapOp::Sub,
                kind: IntKind::I64,
                lhs: Box::new(weak_f.clone()),
                rhs: Box::new(CExpr::IntLit(1, IntKind::I64)),
            },
        });
        loop_body.push(CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::Eq,
                lhs: Box::new(weak_f),
                rhs: Box::new(CExpr::IntLit(0, IntKind::I64)),
            },
            then_body: vec![CStmt::Expr(CExpr::Call {
                callee: "denim_rt_a_free".to_string(),
                args: vec![
                    field_access_ptr(rc_id.clone(), "alloc"),
                    rc_id.clone(),
                    CExpr::SizeOf(rc_struct_ty),
                ],
            })],
            else_body: Vec::new(),
        });
        loop_body.push(CStmt::Assign {
            lhs: rc_id.clone(),
            rhs: next_id,
        });
        body.push(CStmt::While {
            cond: CExpr::Cmp {
                op: CCmpOp::NotEq,
                lhs: Box::new(rc_id),
                rhs: Box::new(CExpr::Ident("NULL".to_string())),
            },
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
        let val_expr = field_access_ptr(rc_id.clone(), "val");
        let drop_fn = self.mir.structs[sid.0].drop_fn;
        let fields: Vec<(String, MirType)> = self.mir.structs[sid.0]
            .fields
            .iter()
            .map(|f| (format!("f_{}", f.name), f.ty.clone()))
            .collect();
        let mut stmts = Vec::new();
        for (idx, (fname, fty)) in fields.iter().enumerate().rev() {
            let f_expr = field_access(val_expr.clone(), fname);
            if idx == link_idx {
                match link_kind {
                    SelfLinkKind::Direct => {
                        stmts.push(CStmt::Assign {
                            lhs: next_id.clone(),
                            rhs: f_expr.clone(),
                        });
                        stmts.push(CStmt::Assign {
                            lhs: f_expr,
                            rhs: CExpr::Ident("NULL".to_string()),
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
                stmts.push(CStmt::Expr(CExpr::Call {
                    callee: fdrop,
                    args: vec![CExpr::AddrOf(Box::new(f_expr))],
                }));
            }
        }
        if let Some(drop_fid) = drop_fn {
            let val_c_ty = self.lower_type(&MirType::Struct(sid));
            let live_f = field_access(val_expr.clone(), "_denim_live");
            let mut guarded = vec![
                CStmt::Assign {
                    lhs: live_f.clone(),
                    rhs: CExpr::BoolLit(false),
                },
                CStmt::Expr(CExpr::Call {
                    callee: self.fn_c_names[drop_fid.0].clone(),
                    args: vec![CExpr::AddrOf(Box::new(val_expr.clone()))],
                }),
            ];
            guarded.extend(stmts);
            guarded.push(CStmt::Assign {
                lhs: val_expr,
                rhs: zero_expr_for_type(&val_c_ty),
            });
            vec![CStmt::If {
                cond: live_f,
                then_body: guarded,
                else_body: Vec::new(),
            }]
        } else {
            stmts
        }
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
            rhs: zero_expr_for_type(&enum_c_ty),
        });
    }

    fn build_enum_loop_step(
        &mut self,
        eid: EnumId,
        variant_links: &[Option<usize>],
        rc_id: &CExpr,
        next_id: &CExpr,
    ) -> Vec<CStmt> {
        let val_expr = field_access_ptr(rc_id.clone(), "val");
        let drop_fn = self.mir.enums[eid.0].drop_fn;
        let tag_kind = self.enum_tag_kind_of(eid);
        let enum_c_ty = self.lower_type(&MirType::Enum(eid));
        let mut stmts = Vec::new();
        if let Some(drop_fid) = drop_fn {
            stmts.push(CStmt::Expr(CExpr::Call {
                callee: self.fn_c_names[drop_fid.0].clone(),
                args: vec![CExpr::AddrOf(Box::new(val_expr.clone()))],
            }));
        }
        self.emit_enum_variant_drops(eid, variant_links, &val_expr, next_id, &mut stmts);
        stmts.push(CStmt::Assign {
            lhs: val_expr.clone(),
            rhs: zero_expr_for_type(&enum_c_ty),
        });
        if drop_fn.is_some() {
            vec![CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::NotEq,
                    lhs: Box::new(field_access(val_expr, "tag")),
                    rhs: Box::new(CExpr::IntLit(0, tag_kind)),
                },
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
        let tag_expr = field_access(enum_expr.clone(), "tag");
        let data_expr = field_access(enum_expr.clone(), "data");
        let tag_kind = self.enum_tag_kind_of(eid);
        for (v_idx, vfields) in &variants {
            let link_idx = variant_links[*v_idx];
            let mut v_stmts = Vec::new();
            let v_mem = field_access(data_expr.clone(), &format!("v_{v_idx}"));
            for (f_idx, (fname, fty)) in vfields.iter().enumerate().rev() {
                let f_expr = field_access(v_mem.clone(), fname);
                if Some(f_idx) == link_idx {
                    v_stmts.push(CStmt::Assign {
                        lhs: next_id.clone(),
                        rhs: f_expr.clone(),
                    });
                    v_stmts.push(CStmt::Assign {
                        lhs: f_expr,
                        rhs: CExpr::Ident("NULL".to_string()),
                    });
                } else if self.mir.needs_drop(fty) {
                    let fdrop = self.ensure_drop_helper(fty);
                    v_stmts.push(CStmt::Expr(CExpr::Call {
                        callee: fdrop,
                        args: vec![CExpr::AddrOf(Box::new(f_expr))],
                    }));
                }
            }
            if !v_stmts.is_empty() {
                out.push(CStmt::If {
                    cond: CExpr::Cmp {
                        op: CCmpOp::Eq,
                        lhs: Box::new(tag_expr.clone()),
                        rhs: Box::new(CExpr::IntLit(
                            i128::try_from(*v_idx + 1).unwrap_or(1),
                            tag_kind,
                        )),
                    },
                    then_body: v_stmts,
                    else_body: Vec::new(),
                });
            }
        }
    }

    fn build_drop_weak_body(&mut self, c_ty: &CType, p_id: CExpr, body: &mut Vec<CStmt>) {
        self.needs_free_fn = true;
        self.needs_stddef_h = true;
        let rc_id = CExpr::Ident("rc".to_string());
        body.push(CStmt::VarDecl {
            name: "rc".to_string(),
            ty: c_ty.clone(),
            init: CInit::Expr(CExpr::Deref(Box::new(p_id.clone()))),
        });
        let rc_struct_ty = match c_ty {
            CType::Ptr(inner) => inner.as_ref().clone(),
            other => other.clone(),
        };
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
                    callee: "denim_rt_a_free".to_string(),
                    args: vec![
                        field_access_ptr(rc_id.clone(), "alloc"),
                        rc_id.clone(),
                        CExpr::SizeOf(rc_struct_ty),
                    ],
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

    fn build_drop_fn_body(&mut self, p_id: CExpr, body: &mut Vec<CStmt>) {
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

    fn build_drop_cap_body(&mut self, p_id: CExpr, body: &mut Vec<CStmt>) {
        self.mark_cap_context_needed();
        let vt_f = field_access_ptr(p_id.clone(), "vt");
        let ctx_f = field_access_ptr(p_id, "ctx");
        let drop_f = field_access_ptr(vt_f.clone(), "drop");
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
                rhs: CExpr::Ident("NULL".to_string()),
            },
            CStmt::Assign {
                lhs: vt_f.clone(),
                rhs: CExpr::Ident("NULL".to_string()),
            },
            CStmt::Expr(CExpr::CallIndirect {
                fn_expr: Box::new(CExpr::Ident("d".to_string())),
                args: vec![CExpr::Ident("c".to_string())],
            }),
        ];
        let else_body = vec![
            CStmt::Assign {
                lhs: ctx_f,
                rhs: CExpr::Ident("NULL".to_string()),
            },
            CStmt::Assign {
                lhs: vt_f.clone(),
                rhs: CExpr::Ident("NULL".to_string()),
            },
        ];
        body.push(CStmt::If {
            cond: CExpr::LogicalAnd(
                Box::new(CExpr::Cmp {
                    op: CCmpOp::NotEq,
                    lhs: Box::new(vt_f),
                    rhs: Box::new(CExpr::Ident("NULL".to_string())),
                }),
                Box::new(CExpr::Cmp {
                    op: CCmpOp::NotEq,
                    lhs: Box::new(drop_f),
                    rhs: Box::new(CExpr::Ident("NULL".to_string())),
                }),
            ),
            then_body,
            else_body,
        });
    }

    pub(super) fn is_std_resource_struct(&self, sid: StructId) -> bool {
        self.mir.structs[sid.0].is_std_resource_struct()
    }

    pub(super) fn has_user_drop_struct(&self, sid: StructId) -> bool {
        self.mir.structs[sid.0].drop_fn.is_some() && !self.is_std_resource_struct(sid)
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
            let live_f = field_access_ptr(p_id.clone(), "_denim_live");
            body.push(CStmt::If {
                cond: CExpr::BoolNot(Box::new(live_f.clone())),
                then_body: vec![CStmt::Return(None)],
                else_body: Vec::new(),
            });
            body.push(CStmt::Assign {
                lhs: live_f,
                rhs: CExpr::BoolLit(false),
            });
            body.push(CStmt::Expr(CExpr::Call {
                callee: self.fn_c_names[drop_fid.0].clone(),
                args: vec![p_id.clone()],
            }));
        }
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
        if drop_fn.is_some() {
            body.push(CStmt::Assign {
                lhs: CExpr::Deref(Box::new(p_id)),
                rhs: zero_expr_for_type(c_ty),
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
                let fd_f = field_access_ptr(p_id.clone(), "f_fd");
                let owned_f = field_access_ptr(p_id.clone(), "f_owned");
                let sim_f = field_access_ptr(p_id, "f_sim");
                body.push(CStmt::Expr(CExpr::Call {
                    callee: "denim_rt_stream_drop_raw".to_string(),
                    args: vec![fd_f.clone(), owned_f.clone(), sim_f.clone()],
                }));
                body.push(CStmt::Assign {
                    lhs: fd_f,
                    rhs: CExpr::IntLit(-1, IntKind::Int),
                });
                body.push(CStmt::Assign {
                    lhs: owned_f,
                    rhs: CExpr::BoolLit(false),
                });
                body.push(CStmt::Assign {
                    lhs: sim_f,
                    rhs: CExpr::IntLit(0, IntKind::Int),
                });
            }
            (Some("std_fs"), "SimDir") => {
                self.mark_cap_context_needed();
                self.std_helpers
                    .insert(crate::c_ast::StdRuntimeHelper::FsDir);
                let h_f = field_access_ptr(p_id, "f_handle");
                body.push(CStmt::Expr(CExpr::Call {
                    callee: "denim_rt_fs_dir_drop_raw".to_string(),
                    args: vec![h_f.clone()],
                }));
                body.push(CStmt::Assign {
                    lhs: h_f,
                    rhs: CExpr::IntLit(0, IntKind::Int),
                });
            }
            (Some("std_sim"), "Disk") => {
                self.mark_cap_context_needed();
                self.std_helpers
                    .insert(crate::c_ast::StdRuntimeHelper::SimDiskDrop);
                let h_f = field_access_ptr(p_id, "f_handle");
                body.push(CStmt::Expr(CExpr::Call {
                    callee: "denim_rt_sim_disk_drop".to_string(),
                    args: vec![h_f.clone()],
                }));
                body.push(CStmt::Assign {
                    lhs: h_f,
                    rhs: CExpr::IntLit(0, IntKind::Int),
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
        let tag_expr = field_access_ptr(p_id.clone(), "tag");
        let data_expr = field_access_ptr(p_id.clone(), "data");
        let tag_kind = self.enum_tag_kind_of(eid);
        if let Some(drop_fid) = drop_fn {
            body.push(CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::Eq,
                    lhs: Box::new(tag_expr.clone()),
                    rhs: Box::new(CExpr::IntLit(0, tag_kind)),
                },
                then_body: vec![CStmt::Return(None)],
                else_body: Vec::new(),
            });
            body.push(CStmt::Expr(CExpr::Call {
                callee: self.fn_c_names[drop_fid.0].clone(),
                args: vec![p_id.clone()],
            }));
        }
        for (v_idx, vfields) in &variants {
            let mut v_stmts = Vec::new();
            let v_mem = field_access(data_expr.clone(), &format!("v_{v_idx}"));
            for (fname, fty) in vfields.iter().rev() {
                if self.mir.needs_drop(fty) {
                    any_drop = true;
                    let fdrop = self.ensure_drop_helper(fty);
                    v_stmts.push(CStmt::Expr(CExpr::Call {
                        callee: fdrop,
                        args: vec![CExpr::AddrOf(Box::new(field_access(v_mem.clone(), fname)))],
                    }));
                }
            }
            if !v_stmts.is_empty() {
                body.push(CStmt::If {
                    cond: CExpr::Cmp {
                        op: CCmpOp::Eq,
                        lhs: Box::new(tag_expr.clone()),
                        rhs: Box::new(CExpr::IntLit(
                            i128::try_from(*v_idx + 1).unwrap_or(1),
                            tag_kind,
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
                rhs: zero_expr_for_type(c_ty),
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
                body.push(CStmt::Expr(CExpr::Call {
                    callee: inner_drop,
                    args: vec![p_id],
                }));
            }
            OptionLayout::NullView => {
                unused_params.push("p".to_string());
            }
            OptionLayout::EnumNiche(_) => {
                // Enum variants are 1-based (`1..=N`) and `None` is `0`, so `drop_E` is already
                // a no-op on `tag == 0` and zeroes `*p` back to `None` after dropping.
                body.push(CStmt::Expr(CExpr::Call {
                    callee: inner_drop,
                    args: vec![p_id],
                }));
            }
            OptionLayout::Tagged => {
                let tag_expr = field_access_ptr(p_id.clone(), "tag");
                let some_val =
                    field_access(field_access(field_access_ptr(p_id, "data"), "some"), "f_0");
                body.push(CStmt::If {
                    cond: CExpr::Cmp {
                        op: CCmpOp::Eq,
                        lhs: Box::new(tag_expr.clone()),
                        rhs: Box::new(CExpr::IntLit(1, IntKind::U8)),
                    },
                    then_body: vec![
                        CStmt::Expr(CExpr::Call {
                            callee: inner_drop,
                            args: vec![CExpr::AddrOf(Box::new(some_val))],
                        }),
                        CStmt::Assign {
                            lhs: tag_expr,
                            rhs: CExpr::IntLit(0, IntKind::U8),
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
            rhs: zero_expr_for_type(c_ty),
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
        let i_id = CExpr::Ident("i".to_string());
        body.push(CStmt::Assign {
            lhs: i_id.clone(),
            rhs: CExpr::IntLit(i128::try_from(len).unwrap_or(0), IntKind::Int),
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
                        arr: Box::new(field_access_ptr(p_id, "data")),
                        index: Box::new(i_id),
                    }))],
                }),
            ],
        });
    }
}
