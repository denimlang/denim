//! Composite `try_clone` bodies (`Result`, `enum`, fixed arrays) and public allocator-aware
//! `clone` / `clone_in` / `try_clone` / `try_clone_in` entry wrappers.

use denim_mir::{EnumId, MirType};
use denim_sema::IntKind;

use crate::c_ast::{CCmpOp, CExpr, CFn, CInit, CStmt, CType, CWrapOp};

use super::{Emitter, alloc_err_expr, field_access, field_access_ptr, zero_expr_for_type};

impl Emitter<'_> {
    pub(super) fn build_try_clone_result_body(
        &mut self,
        ok: &MirType,
        err: &MirType,
        c_ty: &CType,
        src_id: CExpr,
        out_id: CExpr,
        body: &mut Vec<CStmt>,
    ) {
        body.push(CStmt::Assign {
            lhs: CExpr::Deref(Box::new(out_id.clone())),
            rhs: zero_expr_for_type(c_ty),
        });
        let src_tag = field_access(src_id.clone(), "tag");
        let out_tag = field_access_ptr(out_id.clone(), "tag");
        let mut ok_body = Vec::new();
        if *ok != MirType::Void {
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
                    args: vec![
                        src_ok,
                        CExpr::Ident("alloc".to_string()),
                        CExpr::AddrOf(Box::new(out_ok)),
                    ],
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
        if *err != MirType::Void {
            let err_clone = self.ensure_try_clone_val_helper(err);
            let src_err = field_access(field_access(field_access(src_id, "data"), "err"), "f_0");
            let out_err =
                field_access(field_access(field_access_ptr(out_id, "data"), "err"), "f_0");
            err_body.push(CStmt::If {
                cond: CExpr::BoolNot(Box::new(CExpr::Call {
                    callee: err_clone,
                    args: vec![
                        src_err,
                        CExpr::Ident("alloc".to_string()),
                        CExpr::AddrOf(Box::new(out_err)),
                    ],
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

    pub(super) fn build_try_clone_enum_body(
        &mut self,
        eid: EnumId,
        c_ty: &CType,
        src_id: CExpr,
        out_id: CExpr,
        body: &mut Vec<CStmt>,
    ) {
        body.push(CStmt::Assign {
            lhs: CExpr::Deref(Box::new(out_id.clone())),
            rhs: zero_expr_for_type(c_ty),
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
        let tag_kind = self.enum_tag_kind_of(eid);
        for (v_idx, vfields) in &variants {
            if vfields.is_empty() {
                continue;
            }
            let mut v_stmts = Vec::new();
            let src_v = field_access(field_access(src_id.clone(), "data"), &format!("v_{v_idx}"));
            let out_v = field_access(
                field_access_ptr(out_id.clone(), "data"),
                &format!("v_{v_idx}"),
            );
            for (fi, (fname, fty)) in vfields.iter().enumerate() {
                if self.mir.is_copy_type(fty) && !self.mir.has_custom_clone(fty) {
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
                                CExpr::Ident("alloc".to_string()),
                                CExpr::AddrOf(Box::new(field_access(out_v.clone(), fname))),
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
                        i128::try_from(*v_idx + 1).unwrap_or(1),
                        tag_kind,
                    )),
                },
                then_body: v_stmts,
                else_body: Vec::new(),
            });
        }
        body.push(CStmt::Return(Some(CExpr::BoolLit(true))));
    }

    pub(super) fn build_try_clone_array_body(
        &mut self,
        len: usize,
        elem: &MirType,
        c_ty: &CType,
        src_id: CExpr,
        out_id: CExpr,
        body: &mut Vec<CStmt>,
    ) {
        body.push(CStmt::Assign {
            lhs: CExpr::Deref(Box::new(out_id.clone())),
            rhs: zero_expr_for_type(c_ty),
        });
        if len > 0 {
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
                        i128::try_from(len).unwrap_or(0),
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
                                CExpr::Ident("alloc".to_string()),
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

    pub(super) fn custom_clone_fns_of(
        &self,
        ty: &MirType,
    ) -> (Option<denim_sema::FnId>, Option<denim_sema::FnId>) {
        match ty {
            MirType::Struct(sid) => {
                let s = &self.mir.structs[sid.0];
                (s.clone_fn, s.try_clone_fn)
            }
            MirType::Enum(eid) => {
                let e = &self.mir.enums[eid.0];
                (e.clone_fn, e.try_clone_fn)
            }
            _ => (None, None),
        }
    }

    pub(super) fn emit_custom_clone_arg(&self, fid: denim_sema::FnId, src: CExpr) -> CExpr {
        if self
            .const_ptr_params
            .get(fid.0)
            .and_then(|p| p.first())
            .copied()
            .unwrap_or(false)
        {
            CExpr::AddrOf(Box::new(src))
        } else {
            src
        }
    }

    fn push_custom_clone_alloc_switch(&mut self, body: &mut Vec<CStmt>) -> CStmt {
        self.mark_cap_context_needed();
        self.needs_stddef_h = true;
        let alloc_id = CExpr::Ident("alloc".to_string());
        let ctx_alloc = field_access(CExpr::Ident("denim_rt_ctx".to_string()), "alloc");
        let prev_alloc = CExpr::Ident("_prev_alloc".to_string());
        let alloc_cap_ty = CType::Named("denim_rt_cap_Alloc".to_string());
        let alloc_hdr_ptr_ty = CType::Ptr(Box::new(CType::Named("denim_rt_alloc_hdr".to_string())));
        body.push(CStmt::VarDecl {
            name: "_prev_alloc".to_string(),
            ty: alloc_cap_ty.clone(),
            init: CInit::Expr(ctx_alloc.clone()),
        });
        body.push(CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::NotEq,
                lhs: Box::new(alloc_id.clone()),
                rhs: Box::new(CExpr::Ident("NULL".to_string())),
            },
            then_body: vec![
                CStmt::VarDecl {
                    name: "_hdr".to_string(),
                    ty: alloc_hdr_ptr_ty.clone(),
                    init: CInit::Expr(CExpr::Cast {
                        ty: alloc_hdr_ptr_ty,
                        expr: Box::new(alloc_id.clone()),
                    }),
                },
                CStmt::Assign {
                    lhs: ctx_alloc.clone(),
                    rhs: CExpr::CompoundLit {
                        ty: alloc_cap_ty,
                        init: Box::new(CInit::StructFields(vec![
                            ("ctx".to_string(), CInit::Expr(alloc_id.clone())),
                            (
                                "vt".to_string(),
                                CInit::Expr(field_access_ptr(
                                    CExpr::Ident("_hdr".to_string()),
                                    "vt",
                                )),
                            ),
                        ])),
                    },
                },
            ],
            else_body: Vec::new(),
        });
        CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::NotEq,
                lhs: Box::new(alloc_id),
                rhs: Box::new(CExpr::Ident("NULL".to_string())),
            },
            then_body: vec![CStmt::Assign {
                lhs: ctx_alloc,
                rhs: prev_alloc,
            }],
            else_body: Vec::new(),
        }
    }

    pub(super) fn build_try_clone_custom_body(
        &mut self,
        clone_fn: Option<denim_sema::FnId>,
        try_clone_fn: Option<denim_sema::FnId>,
        src_id: CExpr,
        out_id: CExpr,
        body: &mut Vec<CStmt>,
    ) {
        let restore_stmt = self.push_custom_clone_alloc_switch(body);
        if let Some(tc_fid) = try_clone_fn {
            let res_mir_ty = self.mir.functions[tc_fid.0].return_type.clone();
            let res_c_ty = self.lower_type(&res_mir_ty);
            let src_arg = self.emit_custom_clone_arg(tc_fid, src_id);
            body.push(CStmt::VarDecl {
                name: "_res".to_string(),
                ty: res_c_ty,
                init: CInit::Expr(CExpr::Call {
                    callee: self.fn_c_names[tc_fid.0].clone(),
                    args: vec![src_arg],
                }),
            });
            body.push(restore_stmt);
            let res_id = CExpr::Ident("_res".to_string());
            let ok_val = field_access(
                field_access(field_access(res_id.clone(), "data"), "ok"),
                "f_0",
            );
            body.push(CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::Eq,
                    lhs: Box::new(field_access(res_id, "tag")),
                    rhs: Box::new(CExpr::IntLit(0, IntKind::I32)),
                },
                then_body: vec![
                    CStmt::Assign {
                        lhs: CExpr::Deref(Box::new(out_id)),
                        rhs: ok_val,
                    },
                    CStmt::Return(Some(CExpr::BoolLit(true))),
                ],
                else_body: vec![CStmt::Return(Some(CExpr::BoolLit(false)))],
            });
        } else if let Some(c_fid) = clone_fn {
            let src_arg = self.emit_custom_clone_arg(c_fid, src_id);
            body.push(CStmt::Assign {
                lhs: CExpr::Deref(Box::new(out_id)),
                rhs: CExpr::Call {
                    callee: self.fn_c_names[c_fid.0].clone(),
                    args: vec![src_arg],
                },
            });
            body.push(restore_stmt);
            body.push(CStmt::Return(Some(CExpr::BoolLit(true))));
        }
    }

    pub(super) fn ensure_clone_helper(&mut self, ty: &MirType) -> String {
        let fn_name = format!("denim_rt_clone_{}", self.type_mangle(ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let src_c_ty = self.lower_type(ty);
        if let (Some(c_fid), _) = self.custom_clone_fns_of(ty) {
            let src_arg = self.emit_custom_clone_arg(c_fid, CExpr::Ident("src".to_string()));
            let body = vec![CStmt::Return(Some(CExpr::Call {
                callee: self.fn_c_names[c_fid.0].clone(),
                args: vec![src_arg],
            }))];
            self.push_rt_helper(CFn {
                is_static: true,
                is_inline: false,
                name: fn_name.clone(),
                params: vec![
                    ("src".to_string(), src_c_ty.clone()),
                    ("file".to_string(), CType::ConstCharPtr),
                    ("line".to_string(), CType::Int(IntKind::I32)),
                ],
                ret: src_c_ty,
                locals: Vec::new(),
                unused_params: vec!["file".to_string(), "line".to_string()],
                body,
            });
            return fn_name;
        }
        self.needs_trap = true;
        self.needs_stddef_h = true;
        let (out_ty, try_fn) = match ty {
            MirType::View { elem } => (
                MirType::List { elem: elem.clone() },
                self.ensure_try_clone_view_to_list_helper(elem),
            ),
            _ => (ty.clone(), self.ensure_try_clone_val_helper(ty)),
        };
        let out_c_ty = self.lower_type(&out_ty);
        let body = vec![
            CStmt::VarDecl {
                name: "out".to_string(),
                ty: out_c_ty.clone(),
                init: CInit::Expr(zero_expr_for_type(&out_c_ty)),
            },
            CStmt::If {
                cond: CExpr::BoolNot(Box::new(CExpr::Call {
                    callee: try_fn,
                    args: vec![
                        CExpr::Ident("src".to_string()),
                        CExpr::Ident("NULL".to_string()),
                        CExpr::AddrOf(Box::new(CExpr::Ident("out".to_string()))),
                    ],
                })),
                then_body: vec![CStmt::Expr(CExpr::Call {
                    callee: "denim_rt_trap".to_string(),
                    args: vec![
                        CExpr::Ident("file".to_string()),
                        CExpr::Ident("line".to_string()),
                        CExpr::IntLit(0, IntKind::I32),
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
                ("src".to_string(), src_c_ty),
                ("file".to_string(), CType::ConstCharPtr),
                ("line".to_string(), CType::Int(IntKind::I32)),
            ],
            ret: out_c_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    pub(super) fn ensure_list_try_clone_helper(
        &mut self,
        elem_ty: &MirType,
        err_enum: EnumId,
    ) -> String {
        let list_mir_ty = MirType::List {
            elem: Box::new(elem_ty.clone()),
        };
        self.ensure_value_try_clone_helper(&list_mir_ty, err_enum)
    }

    pub(super) fn ensure_clone_in_helper(&mut self, ty: &MirType) -> String {
        let fn_name = format!("denim_rt_clone_in_{}", self.type_mangle(ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let src_c_ty = self.lower_type(ty);
        if let (Some(c_fid), _) = self.custom_clone_fns_of(ty) {
            let mut body = Vec::new();
            let restore_stmt = self.push_custom_clone_alloc_switch(&mut body);
            let src_arg = self.emit_custom_clone_arg(c_fid, CExpr::Ident("src".to_string()));
            body.push(CStmt::VarDecl {
                name: "_out".to_string(),
                ty: src_c_ty.clone(),
                init: CInit::Expr(CExpr::Call {
                    callee: self.fn_c_names[c_fid.0].clone(),
                    args: vec![src_arg],
                }),
            });
            body.push(restore_stmt);
            body.push(CStmt::Return(Some(CExpr::Ident("_out".to_string()))));
            self.push_rt_helper(CFn {
                is_static: true,
                is_inline: false,
                name: fn_name.clone(),
                params: vec![
                    ("src".to_string(), src_c_ty.clone()),
                    ("alloc".to_string(), CType::VoidPtr),
                    ("file".to_string(), CType::ConstCharPtr),
                    ("line".to_string(), CType::Int(IntKind::I32)),
                ],
                ret: src_c_ty,
                locals: Vec::new(),
                unused_params: vec!["file".to_string(), "line".to_string()],
                body,
            });
            return fn_name;
        }
        self.needs_trap = true;
        self.needs_stddef_h = true;
        let (out_ty, try_fn) = match ty {
            MirType::View { elem } => (
                MirType::List { elem: elem.clone() },
                self.ensure_try_clone_view_to_list_helper(elem),
            ),
            _ => (ty.clone(), self.ensure_try_clone_val_helper(ty)),
        };
        let out_c_ty = self.lower_type(&out_ty);
        let body = vec![
            CStmt::VarDecl {
                name: "out".to_string(),
                ty: out_c_ty.clone(),
                init: CInit::Expr(zero_expr_for_type(&out_c_ty)),
            },
            CStmt::If {
                cond: CExpr::BoolNot(Box::new(CExpr::Call {
                    callee: try_fn,
                    args: vec![
                        CExpr::Ident("src".to_string()),
                        CExpr::Ident("alloc".to_string()),
                        CExpr::AddrOf(Box::new(CExpr::Ident("out".to_string()))),
                    ],
                })),
                then_body: vec![CStmt::Expr(CExpr::Call {
                    callee: "denim_rt_trap".to_string(),
                    args: vec![
                        CExpr::Ident("file".to_string()),
                        CExpr::Ident("line".to_string()),
                        CExpr::IntLit(0, IntKind::I32),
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
                ("src".to_string(), src_c_ty),
                ("alloc".to_string(), CType::VoidPtr),
                ("file".to_string(), CType::ConstCharPtr),
                ("line".to_string(), CType::Int(IntKind::I32)),
            ],
            ret: out_c_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    pub(super) fn ensure_value_try_clone_helper(
        &mut self,
        ty: &MirType,
        err_enum: EnumId,
    ) -> String {
        let fn_name = format!(
            "denim_rt_try_clone_{}_e{}",
            self.type_mangle(ty),
            err_enum.0
        );
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_stddef_h = true;
        let src_c_ty = self.lower_type(ty);
        let (out_ty, try_fn) = match ty {
            MirType::View { elem } => (
                MirType::List { elem: elem.clone() },
                self.ensure_try_clone_view_to_list_helper(elem),
            ),
            _ => (ty.clone(), self.ensure_try_clone_val_helper(ty)),
        };
        let out_c_ty = self.lower_type(&out_ty);
        let res_mir_ty = MirType::Result {
            ok: Box::new(out_ty),
            err: Box::new(MirType::Enum(err_enum)),
        };
        let res_c_ty = self.lower_type(&res_mir_ty);
        let body = build_try_clone_res_body(
            &out_c_ty,
            &res_c_ty,
            try_fn,
            CExpr::Ident("NULL".to_string()),
        );
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("src".to_string(), src_c_ty)],
            ret: res_c_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    pub(super) fn ensure_try_clone_in_helper(&mut self, ty: &MirType, err_enum: EnumId) -> String {
        let fn_name = format!(
            "denim_rt_try_clone_in_{}_e{}",
            self.type_mangle(ty),
            err_enum.0
        );
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_stddef_h = true;
        let src_c_ty = self.lower_type(ty);
        let (out_ty, try_fn) = match ty {
            MirType::View { elem } => (
                MirType::List { elem: elem.clone() },
                self.ensure_try_clone_view_to_list_helper(elem),
            ),
            _ => (ty.clone(), self.ensure_try_clone_val_helper(ty)),
        };
        let out_c_ty = self.lower_type(&out_ty);
        let res_mir_ty = MirType::Result {
            ok: Box::new(out_ty),
            err: Box::new(MirType::Enum(err_enum)),
        };
        let res_c_ty = self.lower_type(&res_mir_ty);
        let body = build_try_clone_res_body(
            &out_c_ty,
            &res_c_ty,
            try_fn,
            CExpr::Ident("alloc".to_string()),
        );
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("src".to_string(), src_c_ty),
                ("alloc".to_string(), CType::VoidPtr),
            ],
            ret: res_c_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }
}

fn build_try_clone_res_body(
    c_ty: &CType,
    res_c_ty: &CType,
    try_fn: String,
    alloc_arg: CExpr,
) -> Vec<CStmt> {
    vec![
        CStmt::VarDecl {
            name: "out".to_string(),
            ty: c_ty.clone(),
            init: CInit::Expr(zero_expr_for_type(c_ty)),
        },
        CStmt::If {
            cond: CExpr::BoolNot(Box::new(CExpr::Call {
                callee: try_fn,
                args: vec![
                    CExpr::Ident("src".to_string()),
                    alloc_arg,
                    CExpr::AddrOf(Box::new(CExpr::Ident("out".to_string()))),
                ],
            })),
            then_body: vec![CStmt::Return(Some(alloc_err_expr(res_c_ty.clone())))],
            else_body: Vec::new(),
        },
        CStmt::Return(Some(CExpr::CompoundLit {
            ty: res_c_ty.clone(),
            init: Box::new(CInit::StructFields(vec![
                (
                    "tag".to_string(),
                    CInit::Expr(CExpr::IntLit(0, IntKind::I32)),
                ),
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
    ]
}
