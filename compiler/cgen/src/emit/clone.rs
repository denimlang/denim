//! On-demand deep-clone and fallible try-clone runtime helpers.

use proto_mir::{EnumId, MirType};
use proto_sema::{IntKind, StructId};

use crate::c_ast::{CCmpOp, CExpr, CFn, CInit, CStmt, CType, CWrapOp};

use super::types::OptionLayout;
use super::{Emitter, alloc_err_expr, field_access, field_access_ptr, zero_expr_for_type};

impl Emitter<'_> {
    pub(super) fn ensure_try_clone_val_helper(&mut self, ty: &MirType) -> String {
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
            self.build_try_clone_non_copy_body(ty, &c_ty, src_id, out_id, &mut body);
        }

        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("src".to_string(), c_ty.clone()),
                ("alloc".to_string(), CType::VoidPtr),
                ("out".to_string(), CType::Ptr(Box::new(c_ty))),
            ],
            ret: CType::Bool,
            locals: Vec::new(),
            unused_params: vec!["alloc".to_string()],
            body,
        });
        fn_name
    }

    fn build_try_clone_non_copy_body(
        &mut self,
        ty: &MirType,
        c_ty: &CType,
        src_id: CExpr,
        out_id: CExpr,
        body: &mut Vec<CStmt>,
    ) {
        match ty {
            MirType::String => {
                self.needs_alloc_fn = true;
                self.needs_stddef_h = true;
                self.ensure_str_type();
                self.std_helpers
                    .insert(crate::c_ast::StdRuntimeHelper::StrClone);
                body.push(CStmt::Return(Some(CExpr::Call {
                    callee: "proto_rt_str_try_clone_in".to_string(),
                    args: vec![src_id, CExpr::Ident("alloc".to_string()), out_id],
                })));
            }
            MirType::Ref { inner } => {
                self.build_try_clone_ref_body(inner, src_id, out_id, body);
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
                self.build_try_clone_list_body(elem, c_ty, src_id, out_id, body);
            }
            MirType::Lock { inner } => {
                let inner_clone = self.ensure_try_clone_val_helper(inner);
                body.push(CStmt::Return(Some(CExpr::Call {
                    callee: inner_clone,
                    args: vec![
                        field_access(src_id, "val"),
                        CExpr::Ident("alloc".to_string()),
                        CExpr::AddrOf(Box::new(field_access_ptr(out_id, "val"))),
                    ],
                })));
            }
            MirType::Struct(sid) => {
                self.build_try_clone_struct_body(*sid, c_ty, src_id, out_id, body);
            }
            MirType::Option(inner) => {
                self.build_try_clone_option_body(inner, c_ty, src_id, out_id, body);
            }
            MirType::Result { ok, err } => {
                self.build_try_clone_result_body(ok, err, c_ty, src_id, out_id, body);
            }
            MirType::Enum(eid) => {
                self.build_try_clone_enum_body(*eid, c_ty, src_id, out_id, body);
            }
            MirType::Array { len, elem } => {
                self.build_try_clone_array_body(*len, elem, c_ty, src_id, out_id, body);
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

    fn build_try_clone_ref_body(
        &mut self,
        inner: &MirType,
        src_id: CExpr,
        out_id: CExpr,
        body: &mut Vec<CStmt>,
    ) {
        self.needs_alloc_fn = true;
        self.needs_free_fn = true;
        self.needs_stddef_h = true;
        let rc_clone = self.ensure_ref_clone_helper(inner);
        let rc_name = self.ensure_rc_block(inner);
        let rc_ty = CType::Named(rc_name);
        let rc_ptr_ty = CType::Ptr(Box::new(rc_ty.clone()));
        let alloc_id = CExpr::Ident("alloc".to_string());
        body.push(CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::Eq,
                lhs: Box::new(alloc_id.clone()),
                rhs: Box::new(CExpr::Ident("NULL".to_string())),
            },
            then_body: vec![
                CStmt::Assign {
                    lhs: CExpr::Deref(Box::new(out_id.clone())),
                    rhs: CExpr::Call {
                        callee: rc_clone,
                        args: vec![src_id.clone()],
                    },
                },
                CStmt::Return(Some(CExpr::BoolLit(true))),
            ],
            else_body: Vec::new(),
        });
        body.push(CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::Eq,
                lhs: Box::new(src_id.clone()),
                rhs: Box::new(CExpr::Ident("NULL".to_string())),
            },
            then_body: vec![
                CStmt::Assign {
                    lhs: CExpr::Deref(Box::new(out_id.clone())),
                    rhs: CExpr::Ident("NULL".to_string()),
                },
                CStmt::Return(Some(CExpr::BoolLit(true))),
            ],
            else_body: Vec::new(),
        });
        let rc_id = CExpr::Ident("rc".to_string());
        body.push(CStmt::VarDecl {
            name: "rc".to_string(),
            ty: rc_ptr_ty.clone(),
            init: CInit::Expr(CExpr::Cast {
                ty: rc_ptr_ty,
                expr: Box::new(CExpr::Call {
                    callee: "proto_rt_a_alloc".to_string(),
                    args: vec![alloc_id.clone(), CExpr::SizeOf(rc_ty.clone())],
                }),
            }),
        });
        body.push(CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::Eq,
                lhs: Box::new(rc_id.clone()),
                rhs: Box::new(CExpr::Ident("NULL".to_string())),
            },
            then_body: vec![CStmt::Return(Some(CExpr::BoolLit(false)))],
            else_body: Vec::new(),
        });
        let inner_clone = self.ensure_try_clone_val_helper(inner);
        body.push(CStmt::If {
            cond: CExpr::BoolNot(Box::new(CExpr::Call {
                callee: inner_clone,
                args: vec![
                    field_access_ptr(src_id, "val"),
                    alloc_id.clone(),
                    CExpr::AddrOf(Box::new(field_access_ptr(rc_id.clone(), "val"))),
                ],
            })),
            then_body: vec![
                CStmt::Expr(CExpr::Call {
                    callee: "proto_rt_a_free".to_string(),
                    args: vec![alloc_id.clone(), rc_id.clone(), CExpr::SizeOf(rc_ty)],
                }),
                CStmt::Return(Some(CExpr::BoolLit(false))),
            ],
            else_body: Vec::new(),
        });
        body.push(CStmt::Assign {
            lhs: field_access_ptr(rc_id.clone(), "strong"),
            rhs: CExpr::IntLit(1, IntKind::I64),
        });
        body.push(CStmt::Assign {
            lhs: field_access_ptr(rc_id.clone(), "weak"),
            rhs: CExpr::IntLit(1, IntKind::I64),
        });
        body.push(CStmt::Assign {
            lhs: field_access_ptr(rc_id.clone(), "alloc"),
            rhs: alloc_id,
        });
        body.push(CStmt::Assign {
            lhs: CExpr::Deref(Box::new(out_id)),
            rhs: rc_id,
        });
        body.push(CStmt::Return(Some(CExpr::BoolLit(true))));
    }

    fn build_try_clone_list_body(
        &mut self,
        elem: &MirType,
        c_ty: &CType,
        src_id: CExpr,
        out_id: CExpr,
        body: &mut Vec<CStmt>,
    ) {
        self.needs_alloc_fn = true;
        if !self.mir.is_copy_type(elem) {
            self.needs_free_fn = true;
        }
        self.needs_stddef_h = true;
        let elem_c = self.lower_type(elem);
        let src_len = field_access(src_id.clone(), "len");
        let src_data = field_access(src_id, "data");
        body.push(build_resolve_alloc_decl());
        let al_id = CExpr::Ident("al".to_string());
        // if (src.len == 0) { *out = {NULL, 0, 0, al}; return true; }
        body.push(CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::Eq,
                lhs: Box::new(src_len.clone()),
                rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
            },
            then_body: vec![
                CStmt::Assign {
                    lhs: CExpr::Deref(Box::new(out_id.clone())),
                    rhs: zero_expr_for_type(c_ty),
                },
                CStmt::Assign {
                    lhs: field_access_ptr(out_id.clone(), "alloc"),
                    rhs: al_id.clone(),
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
        let alloc_bytes = CExpr::SizeMul(
            Box::new(CExpr::CastToSize(Box::new(src_len.clone()))),
            Box::new(CExpr::SizeOf(elem_c)),
        );
        body.push(CStmt::VarDecl {
            name: "nd".to_string(),
            ty: elem_ptr_ty.clone(),
            init: CInit::Expr(CExpr::Cast {
                ty: elem_ptr_ty,
                expr: Box::new(CExpr::Call {
                    callee: "proto_rt_a_alloc".to_string(),
                    args: vec![al_id.clone(), alloc_bytes.clone()],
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
        let loop_body =
            self.build_try_clone_list_loop_body(elem, src_data, &nd_id, &i_id, &al_id, &alloc_bytes);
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
            lhs: field_access_ptr(out_id.clone(), "cap"),
            rhs: src_len,
        });
        body.push(CStmt::Assign {
            lhs: field_access_ptr(out_id, "alloc"),
            rhs: al_id,
        });
        body.push(CStmt::Return(Some(CExpr::BoolLit(true))));
    }

    fn build_try_clone_list_loop_body(
        &mut self,
        elem: &MirType,
        src_data: CExpr,
        nd_id: &CExpr,
        i_id: &CExpr,
        al_id: &CExpr,
        alloc_bytes: &CExpr,
    ) -> Vec<CStmt> {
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
                callee: "proto_rt_a_free".to_string(),
                args: vec![al_id.clone(), nd_id.clone(), alloc_bytes.clone()],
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
                        CExpr::Ident("alloc".to_string()),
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
        loop_body
    }

    fn build_try_clone_struct_body(
        &mut self,
        sid: StructId,
        c_ty: &CType,
        src_id: CExpr,
        out_id: CExpr,
        body: &mut Vec<CStmt>,
    ) {
        let fields: Vec<(String, MirType)> = self.mir.structs[sid.0]
            .fields
            .iter()
            .map(|f| (format!("f_{}", f.name), f.ty.clone()))
            .collect();
        body.push(CStmt::Assign {
            lhs: CExpr::Deref(Box::new(out_id.clone())),
            rhs: zero_expr_for_type(c_ty),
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
                            CExpr::Ident("alloc".to_string()),
                            CExpr::AddrOf(Box::new(field_access_ptr(out_id.clone(), fname))),
                        ],
                    })),
                    then_body: fail_body,
                    else_body: Vec::new(),
                });
            }
        }
        body.push(CStmt::Return(Some(CExpr::BoolLit(true))));
    }

    fn build_try_clone_option_body(
        &mut self,
        inner: &MirType,
        c_ty: &CType,
        src_id: CExpr,
        out_id: CExpr,
        body: &mut Vec<CStmt>,
    ) {
        let opt_ty = MirType::Option(Box::new(inner.clone()));
        match self.option_layout(inner) {
            OptionLayout::NullPtr => {
                self.needs_stddef_h = true;
                let inner_clone = self.ensure_try_clone_val_helper(inner);
                body.push(CStmt::If {
                    cond: CExpr::Cmp {
                        op: CCmpOp::Eq,
                        lhs: Box::new(src_id.clone()),
                        rhs: Box::new(CExpr::Ident("NULL".to_string())),
                    },
                    then_body: vec![
                        CStmt::Assign {
                            lhs: CExpr::Deref(Box::new(out_id.clone())),
                            rhs: CExpr::Ident("NULL".to_string()),
                        },
                        CStmt::Return(Some(CExpr::BoolLit(true))),
                    ],
                    else_body: Vec::new(),
                });
                body.push(CStmt::Return(Some(CExpr::Call {
                    callee: inner_clone,
                    args: vec![src_id, CExpr::Ident("alloc".to_string()), out_id],
                })));
            }
            OptionLayout::EnumNiche(enum_id) => {
                let tag_kind = self.enum_tag_kind_of(enum_id);
                let none_expr = self.emit_option_none_expr(&opt_ty);
                let inner_clone = self.ensure_try_clone_val_helper(inner);
                body.push(CStmt::If {
                    cond: CExpr::Cmp {
                        op: CCmpOp::Eq,
                        lhs: Box::new(field_access(src_id.clone(), "tag")),
                        rhs: Box::new(CExpr::IntLit(0, tag_kind)),
                    },
                    then_body: vec![
                        CStmt::Assign {
                            lhs: CExpr::Deref(Box::new(out_id.clone())),
                            rhs: none_expr,
                        },
                        CStmt::Return(Some(CExpr::BoolLit(true))),
                    ],
                    else_body: Vec::new(),
                });
                body.push(CStmt::Return(Some(CExpr::Call {
                    callee: inner_clone,
                    args: vec![src_id, CExpr::Ident("alloc".to_string()), out_id],
                })));
            }
            OptionLayout::NullView | OptionLayout::NullFn => {
                body.push(CStmt::Assign {
                    lhs: CExpr::Deref(Box::new(out_id)),
                    rhs: src_id,
                });
                body.push(CStmt::Return(Some(CExpr::BoolLit(true))));
            }
            OptionLayout::Tagged => {
                body.push(CStmt::Assign {
                    lhs: CExpr::Deref(Box::new(out_id.clone())),
                    rhs: zero_expr_for_type(c_ty),
                });
                if *inner != MirType::Void {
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
                            rhs: Box::new(CExpr::IntLit(1, IntKind::U8)),
                        },
                        then_body: vec![
                            CStmt::If {
                                cond: CExpr::BoolNot(Box::new(CExpr::Call {
                                    callee: inner_clone,
                                    args: vec![
                                        src_val,
                                        CExpr::Ident("alloc".to_string()),
                                        CExpr::AddrOf(Box::new(out_val)),
                                    ],
                                })),
                                then_body: vec![CStmt::Return(Some(CExpr::BoolLit(false)))],
                                else_body: Vec::new(),
                            },
                            CStmt::Assign {
                                lhs: field_access_ptr(out_id, "tag"),
                                rhs: CExpr::IntLit(1, IntKind::U8),
                            },
                        ],
                        else_body: Vec::new(),
                    });
                }
                body.push(CStmt::Return(Some(CExpr::BoolLit(true))));
            }
        }
    }

    fn build_try_clone_result_body(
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
            let out_err = field_access(
                field_access(field_access_ptr(out_id, "data"), "err"),
                "f_0",
            );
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

    fn build_try_clone_enum_body(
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

    fn build_try_clone_array_body(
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

    pub(super) fn ensure_clone_helper(&mut self, ty: &MirType) -> String {
        let fn_name = format!("proto_rt_clone_{}", self.type_mangle(ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_trap = true;
        self.needs_stddef_h = true;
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
                        CExpr::Ident("NULL".to_string()),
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
        let fn_name = format!("proto_rt_clone_in_{}", self.type_mangle(ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_trap = true;
        self.needs_stddef_h = true;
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
                        CExpr::Ident("alloc".to_string()),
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
                ("alloc".to_string(), CType::VoidPtr),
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

    pub(super) fn ensure_value_try_clone_helper(
        &mut self,
        ty: &MirType,
        err_enum: EnumId,
    ) -> String {
        let fn_name = format!("proto_rt_try_clone_{}_e{}", self.type_mangle(ty), err_enum.0);
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_stddef_h = true;
        let c_ty = self.lower_type(ty);
        let res_mir_ty = MirType::Result {
            ok: Box::new(ty.clone()),
            err: Box::new(MirType::Enum(err_enum)),
        };
        let res_c_ty = self.lower_type(&res_mir_ty);
        let try_fn = self.ensure_try_clone_val_helper(ty);
        let body = build_try_clone_res_body(
            &c_ty,
            &res_c_ty,
            try_fn,
            CExpr::Ident("NULL".to_string()),
        );
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("src".to_string(), c_ty)],
            ret: res_c_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    pub(super) fn ensure_try_clone_in_helper(
        &mut self,
        ty: &MirType,
        err_enum: EnumId,
    ) -> String {
        let fn_name = format!(
            "proto_rt_try_clone_in_{}_e{}",
            self.type_mangle(ty),
            err_enum.0
        );
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_stddef_h = true;
        let c_ty = self.lower_type(ty);
        let res_mir_ty = MirType::Result {
            ok: Box::new(ty.clone()),
            err: Box::new(MirType::Enum(err_enum)),
        };
        let res_c_ty = self.lower_type(&res_mir_ty);
        let try_fn = self.ensure_try_clone_val_helper(ty);
        let body = build_try_clone_res_body(
            &c_ty,
            &res_c_ty,
            try_fn,
            CExpr::Ident("alloc".to_string()),
        );
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("src".to_string(), c_ty),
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

fn build_resolve_alloc_decl() -> CStmt {
    CStmt::VarDecl {
        name: "al".to_string(),
        ty: CType::VoidPtr,
        init: CInit::Expr(CExpr::Ternary {
            cond: Box::new(CExpr::Cmp {
                op: CCmpOp::NotEq,
                lhs: Box::new(CExpr::Ident("alloc".to_string())),
                rhs: Box::new(CExpr::Ident("NULL".to_string())),
            }),
            then_expr: Box::new(CExpr::Ident("alloc".to_string())),
            else_expr: Box::new(CExpr::Call {
                callee: "proto_rt_cur_alloc".to_string(),
                args: Vec::new(),
            }),
        }),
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
    ]
}
