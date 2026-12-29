//! On-demand runtime helpers for `ref`, `weak`, `Atomic`, and `Lock` operations.

use denim_mir::{EnumId, MirFn, MirType, Operand};
use denim_sema::IntKind;

use crate::c_ast::{CCmpOp, CExpr, CFn, CInit, CStmt, CType, CWrapOp, RuntimeHelper};

use super::{Emitter, alloc_err_expr, field_access_ptr};

impl Emitter<'_> {
    pub(super) fn ensure_ref_new_helper(&mut self, inner_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_ref_new_{}", self.type_mangle(inner_ty));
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
            CExpr::Call {
                callee: "denim_rt_cur_alloc".to_string(),
                args: Vec::new(),
            },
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

    pub(super) fn ensure_ref_try_new_helper(
        &mut self,
        inner_ty: &MirType,
        err_enum: EnumId,
    ) -> String {
        let fn_name = format!(
            "denim_rt_ref_try_new_{}_e{}",
            self.type_mangle(inner_ty),
            err_enum.0
        );
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_alloc_fn = true;
        self.needs_stddef_h = true;
        let rc_name = self.ensure_rc_block(inner_ty);
        let rc_ty = CType::Named(rc_name);
        let rc_ptr_ty = CType::Ptr(Box::new(rc_ty.clone()));
        let inner_c = self.lower_type(inner_ty);
        let res_mir_ty = MirType::Result {
            ok: Box::new(MirType::Ref {
                inner: Box::new(inner_ty.clone()),
            }),
            err: Box::new(MirType::Enum(err_enum)),
        };
        let res_c_ty = self.lower_type(&res_mir_ty);
        let inner_drop = if self.mir.needs_drop(inner_ty) {
            Some(self.ensure_drop_helper(inner_ty))
        } else {
            None
        };
        let body = build_ref_try_new_body(&rc_ty, &rc_ptr_ty, &res_c_ty, inner_drop);
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("val".to_string(), inner_c)],
            ret: res_c_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    pub(super) fn ensure_ref_clone_helper(&mut self, inner_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_ref_clone_{}", self.type_mangle(inner_ty));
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

    /// The `make_mut` helpers leave `strong` at 0, so `upgrade` gives `None` while the block
    /// runs: the block has the only strong handle and writes the value in place.
    pub(super) fn emit_ref_make_mut_end(
        &mut self,
        f: &MirFn,
        value: &Operand,
        out: &mut Vec<CStmt>,
    ) {
        let (Operand::Copy(place) | Operand::Move(place)) = value else {
            unreachable!("make_mut ends with the block's value pointer");
        };
        let MirType::Ptr(inner_ty) = &place.ty else {
            unreachable!("a make_mut binding is a pointer to the value");
        };
        let rc_name = self.ensure_rc_block(inner_ty);
        let rc = CExpr::Cast {
            ty: CType::Ptr(Box::new(CType::Named(rc_name))),
            expr: Box::new(CExpr::Cast {
                ty: CType::VoidPtr,
                expr: Box::new(self.emit_operand(f, value)),
            }),
        };
        out.push(CStmt::Assign {
            lhs: field_access_ptr(rc, "strong"),
            rhs: CExpr::IntLit(1, IntKind::I64),
        });
    }

    pub(super) fn ensure_ref_make_mut_helper(&mut self, inner_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_ref_make_mut_{}", self.type_mangle(inner_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_alloc_fn = true;
        self.needs_trap = true;
        self.needs_stddef_h = true;
        let rc_name = self.ensure_rc_block(inner_ty);
        let rc_ty = CType::Named(rc_name);
        let rc_ptr_ty = CType::Ptr(Box::new(rc_ty.clone()));
        let inner_ptr_ty = CType::Ptr(Box::new(self.lower_type(inner_ty)));
        let p_id = CExpr::Ident("p".to_string());
        let old_id = CExpr::Ident("old_rc".to_string());
        let new_id = CExpr::Ident("new_rc".to_string());
        let cloned_val = if self.mir.is_copy_type(inner_ty) && !self.mir.has_custom_clone(inner_ty)
        {
            field_access_ptr(old_id.clone(), "val")
        } else {
            let clone_fn = self.ensure_clone_in_helper(inner_ty);
            CExpr::Call {
                callee: clone_fn,
                args: vec![
                    field_access_ptr(old_id.clone(), "val"),
                    field_access_ptr(old_id.clone(), "alloc"),
                    CExpr::Ident("file".to_string()),
                    CExpr::Ident("line".to_string()),
                ],
            }
        };
        let old_strong = field_access_ptr(old_id.clone(), "strong");
        let mut then_body = build_rc_alloc_stmts(
            "new_rc",
            &rc_ty,
            &rc_ptr_ty,
            field_access_ptr(old_id.clone(), "alloc"),
            cloned_val,
        );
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
                init: CInit::Expr(CExpr::Deref(Box::new(p_id.clone()))),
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
            CStmt::Assign {
                lhs: field_access_ptr(CExpr::Deref(Box::new(p_id.clone())), "strong"),
                rhs: CExpr::IntLit(0, IntKind::I64),
            },
            CStmt::Return(Some(CExpr::AddrOf(Box::new(field_access_ptr(
                CExpr::Deref(Box::new(p_id)),
                "val",
            ))))),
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
            ret: inner_ptr_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    pub(super) fn ensure_ref_try_make_mut_helper(
        &mut self,
        inner_ty: &MirType,
        err_enum: EnumId,
    ) -> String {
        let fn_name = format!(
            "denim_rt_ref_try_make_mut_{}_e{}",
            self.type_mangle(inner_ty),
            err_enum.0
        );
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_alloc_fn = true;
        self.needs_stddef_h = true;
        let rc_name = self.ensure_rc_block(inner_ty);
        let rc_ty = CType::Named(rc_name);
        let rc_ptr_ty = CType::Ptr(Box::new(rc_ty.clone()));
        let res_mir_ty = MirType::Result {
            ok: Box::new(MirType::Ptr(Box::new(inner_ty.clone()))),
            err: Box::new(MirType::Enum(err_enum)),
        };
        let res_c_ty = self.lower_type(&res_mir_ty);
        let try_clone = if self.mir.is_copy_type(inner_ty) && !self.mir.has_custom_clone(inner_ty) {
            None
        } else {
            self.needs_free_fn = true;
            Some(self.ensure_try_clone_val_helper(inner_ty))
        };
        let body = build_ref_try_make_mut_body(&rc_ty, &rc_ptr_ty, &res_c_ty, try_clone);
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("p".to_string(), CType::Ptr(Box::new(rc_ptr_ty)))],
            ret: res_c_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    pub(super) fn ensure_weak_inc_helper(&mut self, inner_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_weak_inc_{}", self.type_mangle(inner_ty));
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
        let fn_name = format!("denim_rt_weak_upgrade_{}", self.type_mangle(inner_ty));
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
        let some_expr = self.emit_option_some_expr(&opt_ref_mir, rc_id.clone());
        let none_expr = self.emit_option_none_expr(&opt_ref_mir);
        let body = vec![
            CStmt::If {
                cond: CExpr::LogicalAnd(
                    Box::new(CExpr::Cmp {
                        op: CCmpOp::NotEq,
                        lhs: Box::new(rc_id),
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
                    CStmt::Return(Some(some_expr)),
                ],
                else_body: Vec::new(),
            },
            CStmt::Return(Some(none_expr)),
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
        let fn_name = format!("denim_rt_atomic_add_{}", kind.name());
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
        let mut body = vec![CStmt::VarDecl {
            name: "old".to_string(),
            ty: val_c_ty.clone(),
            init: CInit::Expr(val_f.clone()),
        }];
        if !kind.is_wrapping() {
            self.helpers.insert(RuntimeHelper::CheckAdd(kind));
            params.push(("file".to_string(), CType::ConstCharPtr));
            params.push(("line".to_string(), CType::Int(IntKind::I32)));
            body.push(CStmt::Assign {
                lhs: val_f,
                rhs: CExpr::Call {
                    callee: format!("denim_rt_check_add_{}_loc", kind.name()),
                    args: vec![
                        CExpr::Ident("old".to_string()),
                        delta_id,
                        CExpr::Ident("file".to_string()),
                        CExpr::Ident("line".to_string()),
                        CExpr::IntLit(0, IntKind::I32),
                    ],
                },
            });
        } else {
            body.push(CStmt::Assign {
                lhs: val_f,
                rhs: CExpr::WrapArith {
                    op: CWrapOp::Add,
                    kind,
                    lhs: Box::new(CExpr::Ident("old".to_string())),
                    rhs: Box::new(delta_id),
                },
            });
        }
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

    /// A plain read and write, as every `Atomic` operation is until M9.
    pub(super) fn ensure_atomic_cas_helper(&mut self, inner_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_atomic_cas_{}", self.type_mangle(inner_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let atomic_c_ty = self.lower_type(&MirType::Atomic {
            inner: Box::new(inner_ty.clone()),
        });
        let val_c_ty = self.lower_type(inner_ty);
        let val_f = field_access_ptr(CExpr::Ident("a".to_string()), "val");
        let body = vec![
            CStmt::VarDecl {
                name: "same".to_string(),
                ty: CType::Bool,
                init: CInit::Expr(CExpr::Cmp {
                    op: CCmpOp::Eq,
                    lhs: Box::new(val_f.clone()),
                    rhs: Box::new(CExpr::Ident("current".to_string())),
                }),
            },
            CStmt::If {
                cond: CExpr::Ident("same".to_string()),
                then_body: vec![CStmt::Assign {
                    lhs: val_f,
                    rhs: CExpr::Ident("new_val".to_string()),
                }],
                else_body: Vec::new(),
            },
            CStmt::Return(Some(CExpr::Ident("same".to_string()))),
        ];
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("a".to_string(), CType::Ptr(Box::new(atomic_c_ty))),
                ("current".to_string(), val_c_ty.clone()),
                ("new_val".to_string(), val_c_ty),
            ],
            ret: CType::Bool,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    pub(super) fn ensure_lock_set_helper(&mut self, inner_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_lock_set_{}", self.type_mangle(inner_ty));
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
        let fn_name = format!("denim_rt_lock_replace_{}", self.type_mangle(inner_ty));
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

    pub(super) fn ensure_replace_helper(&mut self, ty: &MirType) -> String {
        let fn_name = format!("denim_rt_replace_{}", self.type_mangle(ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let val_c = self.lower_type(ty);
        let p_deref = CExpr::Deref(Box::new(CExpr::Ident("p".to_string())));
        let body = vec![
            CStmt::VarDecl {
                name: "old".to_string(),
                ty: val_c.clone(),
                init: CInit::Expr(p_deref.clone()),
            },
            CStmt::Assign {
                lhs: p_deref,
                rhs: CExpr::Ident("val".to_string()),
            },
            CStmt::Return(Some(CExpr::Ident("old".to_string()))),
        ];
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("p".to_string(), CType::Ptr(Box::new(val_c.clone()))),
                ("val".to_string(), val_c.clone()),
            ],
            ret: val_c,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }
}

fn build_ref_try_new_body(
    rc_ty: &CType,
    rc_ptr_ty: &CType,
    res_c_ty: &CType,
    inner_drop: Option<String>,
) -> Vec<CStmt> {
    let rc_id = CExpr::Ident("rc".to_string());
    let mut oom_body = Vec::new();
    if let Some(drop_fn) = inner_drop {
        oom_body.push(CStmt::Expr(CExpr::Call {
            callee: drop_fn,
            args: vec![CExpr::AddrOf(Box::new(CExpr::Ident("val".to_string())))],
        }));
    }
    oom_body.push(CStmt::Return(Some(alloc_err_expr(res_c_ty.clone()))));
    vec![
        CStmt::VarDecl {
            name: "al".to_string(),
            ty: CType::VoidPtr,
            init: CInit::Expr(CExpr::Call {
                callee: "denim_rt_cur_alloc".to_string(),
                args: Vec::new(),
            }),
        },
        CStmt::VarDecl {
            name: "rc".to_string(),
            ty: rc_ptr_ty.clone(),
            init: CInit::Expr(CExpr::Cast {
                ty: rc_ptr_ty.clone(),
                expr: Box::new(CExpr::Call {
                    callee: "denim_rt_a_alloc".to_string(),
                    args: vec![CExpr::Ident("al".to_string()), CExpr::SizeOf(rc_ty.clone())],
                }),
            }),
        },
        CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::Eq,
                lhs: Box::new(rc_id.clone()),
                rhs: Box::new(CExpr::Ident("NULL".to_string())),
            },
            then_body: oom_body,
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
            lhs: field_access_ptr(rc_id.clone(), "alloc"),
            rhs: CExpr::Ident("al".to_string()),
        },
        CStmt::Assign {
            lhs: field_access_ptr(rc_id.clone(), "val"),
            rhs: CExpr::Ident("val".to_string()),
        },
        CStmt::Return(Some(CExpr::CompoundLit {
            ty: res_c_ty.clone(),
            init: Box::new(CInit::StructFields(vec![
                (
                    "tag".to_string(),
                    CInit::Expr(CExpr::IntLit(0, IntKind::U8)),
                ),
                (
                    "data".to_string(),
                    CInit::StructFields(vec![(
                        "ok".to_string(),
                        CInit::StructFields(vec![("f_0".to_string(), CInit::Expr(rc_id))]),
                    )]),
                ),
            ])),
        })),
    ]
}

fn build_ref_try_make_mut_clone_branch(
    rc_ty: &CType,
    rc_ptr_ty: &CType,
    res_c_ty: &CType,
    try_clone: Option<String>,
) -> Vec<CStmt> {
    let p_id = CExpr::Ident("p".to_string());
    let old_id = CExpr::Ident("old_rc".to_string());
    let new_id = CExpr::Ident("new_rc".to_string());
    let al_id = CExpr::Ident("al".to_string());
    let old_strong = field_access_ptr(old_id.clone(), "strong");

    let mut then_body = vec![
        CStmt::VarDecl {
            name: "al".to_string(),
            ty: CType::VoidPtr,
            init: CInit::Expr(field_access_ptr(old_id.clone(), "alloc")),
        },
        CStmt::VarDecl {
            name: "new_rc".to_string(),
            ty: rc_ptr_ty.clone(),
            init: CInit::Expr(CExpr::Cast {
                ty: rc_ptr_ty.clone(),
                expr: Box::new(CExpr::Call {
                    callee: "denim_rt_a_alloc".to_string(),
                    args: vec![al_id.clone(), CExpr::SizeOf(rc_ty.clone())],
                }),
            }),
        },
        CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::Eq,
                lhs: Box::new(new_id.clone()),
                rhs: Box::new(CExpr::Ident("NULL".to_string())),
            },
            then_body: vec![CStmt::Return(Some(alloc_err_expr(res_c_ty.clone())))],
            else_body: Vec::new(),
        },
    ];
    if let Some(try_clone_fn) = try_clone {
        then_body.push(CStmt::If {
            cond: CExpr::BoolNot(Box::new(CExpr::Call {
                callee: try_clone_fn,
                args: vec![
                    field_access_ptr(old_id.clone(), "val"),
                    al_id.clone(),
                    CExpr::AddrOf(Box::new(field_access_ptr(new_id.clone(), "val"))),
                ],
            })),
            then_body: vec![
                CStmt::Expr(CExpr::Call {
                    callee: "denim_rt_a_free".to_string(),
                    args: vec![al_id.clone(), new_id.clone(), CExpr::SizeOf(rc_ty.clone())],
                }),
                CStmt::Return(Some(alloc_err_expr(res_c_ty.clone()))),
            ],
            else_body: Vec::new(),
        });
    } else {
        then_body.push(CStmt::Assign {
            lhs: field_access_ptr(new_id.clone(), "val"),
            rhs: field_access_ptr(old_id.clone(), "val"),
        });
    }
    then_body.extend([
        CStmt::Assign {
            lhs: field_access_ptr(new_id.clone(), "strong"),
            rhs: CExpr::IntLit(1, IntKind::I64),
        },
        CStmt::Assign {
            lhs: field_access_ptr(new_id.clone(), "weak"),
            rhs: CExpr::IntLit(1, IntKind::I64),
        },
        CStmt::Assign {
            lhs: field_access_ptr(new_id.clone(), "alloc"),
            rhs: al_id,
        },
        CStmt::Assign {
            lhs: old_strong.clone(),
            rhs: CExpr::WrapArith {
                op: CWrapOp::Sub,
                kind: IntKind::I64,
                lhs: Box::new(old_strong),
                rhs: Box::new(CExpr::IntLit(1, IntKind::I64)),
            },
        },
        CStmt::Assign {
            lhs: CExpr::Deref(Box::new(p_id)),
            rhs: new_id.clone(),
        },
        CStmt::Assign {
            lhs: old_id,
            rhs: new_id,
        },
    ]);
    then_body
}

fn build_ref_try_make_mut_body(
    rc_ty: &CType,
    rc_ptr_ty: &CType,
    res_c_ty: &CType,
    try_clone: Option<String>,
) -> Vec<CStmt> {
    let p_id = CExpr::Ident("p".to_string());
    let old_id = CExpr::Ident("old_rc".to_string());
    let old_strong = field_access_ptr(old_id.clone(), "strong");
    let then_body = build_ref_try_make_mut_clone_branch(rc_ty, rc_ptr_ty, res_c_ty, try_clone);

    let ok_expr = CExpr::CompoundLit {
        ty: res_c_ty.clone(),
        init: Box::new(CInit::StructFields(vec![
            (
                "tag".to_string(),
                CInit::Expr(CExpr::IntLit(0, IntKind::U8)),
            ),
            (
                "data".to_string(),
                CInit::StructFields(vec![(
                    "ok".to_string(),
                    CInit::StructFields(vec![(
                        "f_0".to_string(),
                        CInit::Expr(CExpr::AddrOf(Box::new(field_access_ptr(
                            old_id.clone(),
                            "val",
                        )))),
                    )]),
                )]),
            ),
        ])),
    };

    vec![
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
        CStmt::Assign {
            lhs: field_access_ptr(CExpr::Ident("old_rc".to_string()), "strong"),
            rhs: CExpr::IntLit(0, IntKind::I64),
        },
        CStmt::Return(Some(ok_expr)),
    ]
}

fn build_rc_alloc_stmts(
    var_name: &str,
    rc_ty: &CType,
    rc_ptr_ty: &CType,
    alloc_expr: CExpr,
    val_expr: CExpr,
) -> Vec<CStmt> {
    let rc_id = CExpr::Ident(var_name.to_string());
    vec![
        CStmt::VarDecl {
            name: "al".to_string(),
            ty: CType::VoidPtr,
            init: CInit::Expr(alloc_expr),
        },
        CStmt::VarDecl {
            name: var_name.to_string(),
            ty: rc_ptr_ty.clone(),
            init: CInit::Expr(CExpr::Cast {
                ty: rc_ptr_ty.clone(),
                expr: Box::new(CExpr::Call {
                    callee: "denim_rt_a_alloc".to_string(),
                    args: vec![CExpr::Ident("al".to_string()), CExpr::SizeOf(rc_ty.clone())],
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
        CStmt::Assign {
            lhs: field_access_ptr(rc_id.clone(), "strong"),
            rhs: CExpr::IntLit(1, IntKind::I64),
        },
        CStmt::Assign {
            lhs: field_access_ptr(rc_id.clone(), "weak"),
            rhs: CExpr::IntLit(1, IntKind::I64),
        },
        CStmt::Assign {
            lhs: field_access_ptr(rc_id.clone(), "alloc"),
            rhs: CExpr::Ident("al".to_string()),
        },
        CStmt::Assign {
            lhs: field_access_ptr(rc_id, "val"),
            rhs: val_expr,
        },
    ]
}
