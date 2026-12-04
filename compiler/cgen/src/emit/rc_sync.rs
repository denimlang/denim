//! On-demand runtime helpers for `ref`, `weak`, `Atomic`, and `Lock` operations.

use proto_mir::MirType;
use proto_sema::IntKind;

use crate::c_ast::{CCmpOp, CExpr, CFn, CInit, CStmt, CType, CWrapOp, RuntimeHelper};

use super::{Emitter, field_access_ptr};

impl Emitter<'_> {
    pub(super) fn ensure_ref_new_helper(&mut self, inner_ty: &MirType) -> String {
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
        let mut body = build_rc_alloc_stmts(
            "rc",
            &rc_ty,
            &rc_ptr_ty,
            CExpr::Ident("val".to_string()),
        );
        body.push(CStmt::Return(Some(rc_id)));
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

    pub(super) fn ensure_ref_clone_helper(&mut self, inner_ty: &MirType) -> String {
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

    pub(super) fn ensure_ref_cow_helper(&mut self, inner_ty: &MirType) -> String {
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
        let mut then_body = build_rc_alloc_stmts("new_rc", &rc_ty, &rc_ptr_ty, cloned_val);
        then_body.push(CStmt::Assign {
            lhs: old_strong.clone(),
            rhs: CExpr::WrapArith {
                op: CWrapOp::Sub,
                kind: IntKind::I64,
                lhs: Box::new(old_strong.clone()),
                rhs: Box::new(CExpr::IntLit(1, IntKind::I64)),
            },
        });
        then_body.push(CStmt::Assign {
            lhs: CExpr::Deref(Box::new(p_id.clone())),
            rhs: new_id,
        });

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

    pub(super) fn ensure_weak_inc_helper(&mut self, inner_ty: &MirType) -> String {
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

    pub(super) fn ensure_weak_upgrade_helper(&mut self, inner_ty: &MirType) -> String {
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
                                    CInit::StructFields(vec![(
                                        "f_0".to_string(),
                                        CInit::Expr(rc_id),
                                    )]),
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

    pub(super) fn ensure_atomic_add_helper(&mut self, kind: IntKind) -> String {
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

    pub(super) fn ensure_lock_set_helper(&mut self, inner_ty: &MirType) -> String {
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

    pub(super) fn ensure_lock_replace_helper(&mut self, inner_ty: &MirType) -> String {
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
}

fn build_rc_alloc_stmts(
    var_name: &str,
    rc_ty: &CType,
    rc_ptr_ty: &CType,
    val_expr: CExpr,
) -> Vec<CStmt> {
    let rc_id = CExpr::Ident(var_name.to_string());
    vec![
        CStmt::VarDecl {
            name: var_name.to_string(),
            ty: rc_ptr_ty.clone(),
            init: CInit::Expr(CExpr::Cast {
                ty: rc_ptr_ty.clone(),
                expr: Box::new(CExpr::Call {
                    callee: "proto_rt_alloc".to_string(),
                    args: vec![CExpr::SizeOf(rc_ty.clone())],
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
            lhs: field_access_ptr(rc_id, "val"),
            rhs: val_expr,
        },
    ]
}
