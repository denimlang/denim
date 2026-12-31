//! On-demand runtime helpers for `ref`, `weak`, `Atomic`, and `Lock` operations.

use crate::c_ast::CTree;
use crate::c_ast::child;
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
        let rc_ptr_ty = CType::Ptr(child(rc_ty.clone(), &mut self.tree));
        let inner_c = self.lower_type(inner_ty);
        let rc_id = CExpr::ident("rc", rc_ptr_ty.clone());
        let mut body = build_rc_alloc_stmts(
            "rc",
            &rc_ty,
            &rc_ptr_ty,
            CExpr::call("denim_rt_cur_alloc".to_string(), Vec::new(), CType::VoidPtr),
            CExpr::ident("val", inner_c.clone()),
            &mut self.tree,
        );
        body.push(CStmt::Return(Some(rc_id)));
        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("val".to_string(), inner_c.clone()),
                ("file".to_string(), CType::ConstCharPtr),
                ("line".to_string(), CType::Int(IntKind::I32)),
            ],
            ret: rc_ptr_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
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
        let rc_ptr_ty = CType::Ptr(child(rc_ty.clone(), &mut self.tree));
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
        let body =
            build_ref_try_new_body(&rc_ty, &rc_ptr_ty, &res_c_ty, inner_drop, &mut self.tree);
        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("val".to_string(), inner_c)],
            ret: res_c_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
        fn_name
    }

    pub(super) fn ensure_ref_clone_helper(&mut self, inner_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_ref_clone_{}", self.type_mangle(inner_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_stddef_h = true;
        let rc_name = self.ensure_rc_block(inner_ty);
        let rc_ptr_ty = CType::Ptr(child(CType::Named(rc_name), &mut self.tree));
        let rc_id = CExpr::ident("rc", rc_ptr_ty.clone());
        let strong_f = field_access_ptr(rc_id.clone(), "strong", &mut self.tree);
        let body = vec![
            CStmt::If {
                cond: CExpr::cmp(
                    CCmpOp::NotEq,
                    child(rc_id.clone(), &mut self.tree),
                    child(CExpr::null(), &mut self.tree),
                ),
                then_body: vec![CStmt::Assign {
                    lhs: strong_f.clone(),
                    rhs: CExpr::wrap_arith(
                        CWrapOp::Add,
                        IntKind::I64,
                        child(strong_f, &mut self.tree),
                        child(CExpr::int(1, IntKind::I64), &mut self.tree),
                    ),
                }],
                else_body: Vec::new(),
            },
            CStmt::Return(Some(rc_id)),
        ];
        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("rc".to_string(), rc_ptr_ty.clone())],
            ret: rc_ptr_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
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
        let rc = CExpr::cast(
            CType::Ptr(child(CType::Named(rc_name), &mut self.tree)),
            child(
                CExpr::cast(
                    CType::VoidPtr,
                    child(self.emit_operand(f, value), &mut self.tree),
                ),
                &mut self.tree,
            ),
        );
        out.push(CStmt::Assign {
            lhs: field_access_ptr(rc, "strong", &mut self.tree),
            rhs: CExpr::int(1, IntKind::I64),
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
        let rc_ptr_ty = CType::Ptr(child(rc_ty.clone(), &mut self.tree));
        let inner_ptr_ty = CType::Ptr(child(self.lower_type(inner_ty), &mut self.tree));
        let p_id = CExpr::ident("p", CType::Ptr(child(rc_ptr_ty.clone(), &mut self.tree)));
        let old_id = CExpr::ident("old_rc", rc_ptr_ty.clone());
        let new_id = CExpr::ident("new_rc", rc_ptr_ty.clone());
        let cloned_val = if self.mir.is_copy_type(inner_ty) && !self.mir.has_custom_clone(inner_ty)
        {
            field_access_ptr(old_id.clone(), "val", &mut self.tree)
        } else {
            let clone_fn = self.ensure_clone_in_helper(inner_ty);
            CExpr::call_in(
                clone_fn,
                vec![
                    field_access_ptr(old_id.clone(), "val", &mut self.tree),
                    field_access_ptr(old_id.clone(), "alloc", &mut self.tree),
                    CExpr::ident("file", CType::ConstCharPtr),
                    CExpr::ident("line", CType::Int(IntKind::I32)),
                ],
                &self.tree,
            )
        };
        let old_strong = field_access_ptr(old_id.clone(), "strong", &mut self.tree);
        let mut then_body = build_rc_alloc_stmts(
            "new_rc",
            &rc_ty,
            &rc_ptr_ty,
            field_access_ptr(old_id.clone(), "alloc", &mut self.tree),
            cloned_val,
            &mut self.tree,
        );
        then_body.push(CStmt::Assign {
            lhs: old_strong.clone(),
            rhs: CExpr::wrap_arith(
                CWrapOp::Sub,
                IntKind::I64,
                child(old_strong.clone(), &mut self.tree),
                child(CExpr::int(1, IntKind::I64), &mut self.tree),
            ),
        });
        then_body.push(CStmt::Assign {
            lhs: CExpr::deref(child(p_id.clone(), &mut self.tree), &self.tree),
            rhs: new_id,
        });

        let body = vec![
            CStmt::VarDecl {
                name: "old_rc".to_string(),
                ty: rc_ptr_ty.clone(),
                init: CInit::Expr(CExpr::deref(
                    child(p_id.clone(), &mut self.tree),
                    &self.tree,
                )),
            },
            CStmt::If {
                cond: CExpr::and(
                    child(
                        CExpr::cmp(
                            CCmpOp::NotEq,
                            child(old_id, &mut self.tree),
                            child(CExpr::null(), &mut self.tree),
                        ),
                        &mut self.tree,
                    ),
                    child(
                        CExpr::cmp(
                            CCmpOp::Gt,
                            child(old_strong, &mut self.tree),
                            child(CExpr::int(1, IntKind::I64), &mut self.tree),
                        ),
                        &mut self.tree,
                    ),
                ),
                then_body,
                else_body: Vec::new(),
            },
            CStmt::Assign {
                lhs: field_access_ptr(
                    CExpr::deref(child(p_id.clone(), &mut self.tree), &self.tree),
                    "strong",
                    &mut self.tree,
                ),
                rhs: CExpr::int(0, IntKind::I64),
            },
            CStmt::Return(Some(CExpr::addr_of(
                child(
                    field_access_ptr(
                        CExpr::deref(child(p_id, &mut self.tree), &self.tree),
                        "val",
                        &mut self.tree,
                    ),
                    &mut self.tree,
                ),
                &mut self.tree,
            ))),
        ];
        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                (
                    "p".to_string(),
                    CType::Ptr(child(rc_ptr_ty, &mut self.tree)),
                ),
                ("file".to_string(), CType::ConstCharPtr),
                ("line".to_string(), CType::Int(IntKind::I32)),
            ],
            ret: inner_ptr_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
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
        let rc_ptr_ty = CType::Ptr(child(rc_ty.clone(), &mut self.tree));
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
        let body =
            build_ref_try_make_mut_body(&rc_ty, &rc_ptr_ty, &res_c_ty, try_clone, &mut self.tree);
        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![(
                "p".to_string(),
                CType::Ptr(child(rc_ptr_ty, &mut self.tree)),
            )],
            ret: res_c_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
        fn_name
    }

    pub(super) fn ensure_weak_inc_helper(&mut self, inner_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_weak_inc_{}", self.type_mangle(inner_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_stddef_h = true;
        let rc_name = self.ensure_rc_block(inner_ty);
        let rc_ptr_ty = CType::Ptr(child(CType::Named(rc_name), &mut self.tree));
        let rc_id = CExpr::ident("rc", rc_ptr_ty.clone());
        let weak_f = field_access_ptr(rc_id.clone(), "weak", &mut self.tree);
        let body = vec![
            CStmt::If {
                cond: CExpr::cmp(
                    CCmpOp::NotEq,
                    child(rc_id.clone(), &mut self.tree),
                    child(CExpr::null(), &mut self.tree),
                ),
                then_body: vec![CStmt::Assign {
                    lhs: weak_f.clone(),
                    rhs: CExpr::wrap_arith(
                        CWrapOp::Add,
                        IntKind::I64,
                        child(weak_f, &mut self.tree),
                        child(CExpr::int(1, IntKind::I64), &mut self.tree),
                    ),
                }],
                else_body: Vec::new(),
            },
            CStmt::Return(Some(rc_id)),
        ];
        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("rc".to_string(), rc_ptr_ty.clone())],
            ret: rc_ptr_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
        fn_name
    }

    pub(super) fn ensure_weak_upgrade_helper(&mut self, inner_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_weak_upgrade_{}", self.type_mangle(inner_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_stddef_h = true;
        let rc_name = self.ensure_rc_block(inner_ty);
        let rc_ptr_ty = CType::Ptr(child(CType::Named(rc_name), &mut self.tree));
        let opt_ref_mir = MirType::Option(Box::new(MirType::Ref {
            inner: Box::new(inner_ty.clone()),
        }));
        let opt_c_ty = self.lower_type(&opt_ref_mir);
        let rc_id = CExpr::ident("rc", rc_ptr_ty.clone());
        let strong_f = field_access_ptr(rc_id.clone(), "strong", &mut self.tree);
        let some_expr = self.emit_option_some_expr(&opt_ref_mir, rc_id.clone());
        let none_expr = self.emit_option_none_expr(&opt_ref_mir);
        let body = vec![
            CStmt::If {
                cond: CExpr::and(
                    child(
                        CExpr::cmp(
                            CCmpOp::NotEq,
                            child(rc_id, &mut self.tree),
                            child(CExpr::null(), &mut self.tree),
                        ),
                        &mut self.tree,
                    ),
                    child(
                        CExpr::cmp(
                            CCmpOp::Gt,
                            child(strong_f.clone(), &mut self.tree),
                            child(CExpr::int(0, IntKind::I64), &mut self.tree),
                        ),
                        &mut self.tree,
                    ),
                ),
                then_body: vec![
                    CStmt::Assign {
                        lhs: strong_f.clone(),
                        rhs: CExpr::wrap_arith(
                            CWrapOp::Add,
                            IntKind::I64,
                            child(strong_f, &mut self.tree),
                            child(CExpr::int(1, IntKind::I64), &mut self.tree),
                        ),
                    },
                    CStmt::Return(Some(some_expr)),
                ],
                else_body: Vec::new(),
            },
            CStmt::Return(Some(none_expr)),
        ];
        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("rc".to_string(), rc_ptr_ty.clone())],
            ret: opt_c_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
        fn_name
    }

    /// A sequentially consistent operation of C11's memory model on `val`. It is a builtin of
    /// GCC and Clang, so the C includes no header for it.
    pub(super) fn atomic_op(
        &mut self,
        name: &str,
        val: CExpr,
        rest: Vec<CExpr>,
        ret: CType,
    ) -> CExpr {
        let seq_cst = CExpr::ident("__ATOMIC_SEQ_CST", CType::CInt);
        let mut args = vec![CExpr::addr_of(child(val, &mut self.tree), &mut self.tree)];
        args.extend(rest);
        // A compare and exchange is strong, and names an order for each way out.
        if name == "__atomic_compare_exchange_n" {
            args.push(CExpr::boolean(false));
            args.push(seq_cst.clone());
        }
        args.push(seq_cst);
        CExpr::call(name.to_string(), args, ret)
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
        let a_ty = CType::Ptr(child(atomic_c_ty.clone(), &mut self.tree));
        let a_id = CExpr::ident("a", a_ty.clone());
        let val_f = field_access_ptr(a_id, "val", &mut self.tree);
        let delta_id = CExpr::ident("delta", val_c_ty.clone());

        let mut params = vec![
            ("a".to_string(), a_ty.clone()),
            ("delta".to_string(), val_c_ty.clone()),
        ];
        let mut body = Vec::new();
        if kind.is_wrapping() {
            let old = self.atomic_op(
                "__atomic_fetch_add",
                val_f,
                vec![delta_id],
                val_c_ty.clone(),
            );
            body.push(CStmt::Return(Some(old)));
        } else {
            // No atomic add traps on overflow, so the sum is checked first and stored only if
            // the value is still the one it was made from.
            self.helpers.insert(RuntimeHelper::CheckAdd(kind));
            params.push(("file".to_string(), CType::ConstCharPtr));
            params.push(("line".to_string(), CType::Int(IntKind::I32)));
            let old_id = CExpr::ident("old", val_c_ty.clone());
            let load = self.atomic_op(
                "__atomic_load_n",
                val_f.clone(),
                Vec::new(),
                val_c_ty.clone(),
            );
            body.push(CStmt::VarDecl {
                name: "old".to_string(),
                ty: val_c_ty.clone(),
                init: CInit::Expr(load),
            });
            let sum = CExpr::call(
                format!("denim_rt_check_add_{}_loc", kind.name()),
                vec![
                    old_id.clone(),
                    delta_id,
                    CExpr::ident("file", CType::ConstCharPtr),
                    CExpr::ident("line", CType::Int(IntKind::I32)),
                    CExpr::int(0, IntKind::I32),
                ],
                CType::Int(kind),
            );
            // A failed exchange puts the value it found in `old`.
            let expected = CExpr::addr_of(child(old_id.clone(), &mut self.tree), &mut self.tree);
            let stored = self.atomic_op(
                "__atomic_compare_exchange_n",
                val_f,
                vec![expected, sum],
                CType::Bool,
            );
            body.push(CStmt::While {
                cond: CExpr::not(child(stored, &mut self.tree)),
                body: Vec::new(),
            });
            body.push(CStmt::Return(Some(old_id)));
        }

        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params,
            ret: val_c_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
        fn_name
    }

    pub(super) fn ensure_atomic_cas_helper(&mut self, inner_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_atomic_cas_{}", self.type_mangle(inner_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let atomic_c_ty = self.lower_type(&MirType::Atomic {
            inner: Box::new(inner_ty.clone()),
        });
        let val_c_ty = self.lower_type(inner_ty);
        let a_ty = CType::Ptr(child(atomic_c_ty.clone(), &mut self.tree));
        let val_f = field_access_ptr(CExpr::ident("a", a_ty.clone()), "val", &mut self.tree);
        let expected = CExpr::addr_of(
            child(CExpr::ident("current", val_c_ty.clone()), &mut self.tree),
            &mut self.tree,
        );
        let stored = self.atomic_op(
            "__atomic_compare_exchange_n",
            val_f,
            vec![expected, CExpr::ident("new_val", val_c_ty.clone())],
            CType::Bool,
        );
        let body = vec![CStmt::Return(Some(stored))];
        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("a".to_string(), a_ty.clone()),
                ("current".to_string(), val_c_ty.clone()),
                ("new_val".to_string(), val_c_ty.clone()),
            ],
            ret: CType::Bool,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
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
        let l_ty = CType::Ptr(child(lock_c_ty.clone(), &mut self.tree));
        let l_id = CExpr::ident("l", l_ty.clone());
        let val_f = field_access_ptr(l_id, "val", &mut self.tree);
        let mut body = Vec::new();
        if self.mir.needs_drop(inner_ty) {
            let inner_drop = self.ensure_drop_helper(inner_ty);
            body.push(CStmt::Expr(CExpr::call_in(
                inner_drop,
                vec![CExpr::addr_of(
                    child(val_f.clone(), &mut self.tree),
                    &mut self.tree,
                )],
                &self.tree,
            )));
        }
        body.push(CStmt::Assign {
            lhs: val_f,
            rhs: CExpr::ident("val", inner_c.clone()),
        });
        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("l".to_string(), l_ty.clone()),
                ("val".to_string(), inner_c.clone()),
            ],
            ret: CType::Void,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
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
        let l_ty = CType::Ptr(child(lock_c_ty.clone(), &mut self.tree));
        let l_id = CExpr::ident("l", l_ty.clone());
        let val_f = field_access_ptr(l_id, "val", &mut self.tree);
        let body = vec![
            CStmt::VarDecl {
                name: "old".to_string(),
                ty: inner_c.clone(),
                init: CInit::Expr(val_f.clone()),
            },
            CStmt::Assign {
                lhs: val_f,
                rhs: CExpr::ident("val", inner_c.clone()),
            },
            CStmt::Return(Some(CExpr::ident("old", inner_c.clone()))),
        ];
        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("l".to_string(), l_ty.clone()),
                ("val".to_string(), inner_c.clone()),
            ],
            ret: inner_c,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
        fn_name
    }

    pub(super) fn ensure_replace_helper(&mut self, ty: &MirType) -> String {
        let fn_name = format!("denim_rt_replace_{}", self.type_mangle(ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let val_c = self.lower_type(ty);
        let p_ty = CType::Ptr(child(val_c.clone(), &mut self.tree));
        let p_deref = CExpr::deref(
            child(CExpr::ident("p", p_ty.clone()), &mut self.tree),
            &self.tree,
        );
        let body = vec![
            CStmt::VarDecl {
                name: "old".to_string(),
                ty: val_c.clone(),
                init: CInit::Expr(p_deref.clone()),
            },
            CStmt::Assign {
                lhs: p_deref,
                rhs: CExpr::ident("val", val_c.clone()),
            },
            CStmt::Return(Some(CExpr::ident("old", val_c.clone()))),
        ];
        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("p".to_string(), p_ty.clone()),
                ("val".to_string(), val_c.clone()),
            ],
            ret: val_c,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
        fn_name
    }
}

fn build_ref_try_new_body(
    rc_ty: &CType,
    rc_ptr_ty: &CType,
    res_c_ty: &CType,
    inner_drop: Option<String>,
    tree: &mut CTree,
) -> Vec<CStmt> {
    let rc_id = CExpr::ident("rc", rc_ptr_ty.clone());
    let mut oom_body = Vec::new();
    let val_ty = field_access_ptr(rc_id.clone(), "val", tree).ty;
    if let Some(drop_fn) = inner_drop {
        oom_body.push(CStmt::Expr(CExpr::call_in(
            drop_fn,
            vec![CExpr::addr_of(
                child(CExpr::ident("val", val_ty.clone()), tree),
                tree,
            )],
            tree,
        )));
    }
    oom_body.push(CStmt::Return(Some(alloc_err_expr(res_c_ty.clone(), tree))));
    vec![
        CStmt::VarDecl {
            name: "al".to_string(),
            ty: CType::VoidPtr,
            init: CInit::Expr(CExpr::call(
                "denim_rt_cur_alloc".to_string(),
                Vec::new(),
                CType::VoidPtr,
            )),
        },
        CStmt::VarDecl {
            name: "rc".to_string(),
            ty: rc_ptr_ty.clone(),
            init: CInit::Expr(CExpr::cast(
                rc_ptr_ty.clone(),
                child(
                    CExpr::call(
                        "denim_rt_a_alloc".to_string(),
                        vec![
                            CExpr::ident("al", CType::VoidPtr),
                            CExpr::size_of(rc_ty.clone()),
                        ],
                        CType::VoidPtr,
                    ),
                    tree,
                ),
            )),
        },
        CStmt::If {
            cond: CExpr::cmp(
                CCmpOp::Eq,
                child(rc_id.clone(), tree),
                child(CExpr::null(), tree),
            ),
            then_body: oom_body,
            else_body: Vec::new(),
        },
        CStmt::Assign {
            lhs: field_access_ptr(rc_id.clone(), "strong", tree),
            rhs: CExpr::int(1, IntKind::I64),
        },
        CStmt::Assign {
            lhs: field_access_ptr(rc_id.clone(), "weak", tree),
            rhs: CExpr::int(1, IntKind::I64),
        },
        CStmt::Assign {
            lhs: field_access_ptr(rc_id.clone(), "alloc", tree),
            rhs: CExpr::ident("al", CType::VoidPtr),
        },
        CStmt::Assign {
            lhs: field_access_ptr(rc_id.clone(), "val", tree),
            rhs: CExpr::ident("val", val_ty.clone()),
        },
        CStmt::Return(Some(CExpr::compound(
            res_c_ty.clone(),
            child(
                CInit::StructFields(vec![
                    ("tag".to_string(), CInit::Expr(CExpr::int(0, IntKind::U8))),
                    (
                        "data".to_string(),
                        CInit::StructFields(vec![(
                            "ok".to_string(),
                            CInit::StructFields(vec![("f_0".to_string(), CInit::Expr(rc_id))]),
                        )]),
                    ),
                ]),
                tree,
            ),
        ))),
    ]
}

fn build_ref_try_make_mut_clone_branch(
    rc_ty: &CType,
    rc_ptr_ty: &CType,
    res_c_ty: &CType,
    try_clone: Option<String>,
    tree: &mut CTree,
) -> Vec<CStmt> {
    let p_id = CExpr::ident("p", CType::Ptr(child(rc_ptr_ty.clone(), tree)));
    let old_id = CExpr::ident("old_rc", rc_ptr_ty.clone());
    let new_id = CExpr::ident("new_rc", rc_ptr_ty.clone());
    let al_id = CExpr::ident("al", CType::VoidPtr);
    let old_strong = field_access_ptr(old_id.clone(), "strong", tree);

    let mut then_body = vec![
        CStmt::VarDecl {
            name: "al".to_string(),
            ty: CType::VoidPtr,
            init: CInit::Expr(field_access_ptr(old_id.clone(), "alloc", tree)),
        },
        CStmt::VarDecl {
            name: "new_rc".to_string(),
            ty: rc_ptr_ty.clone(),
            init: CInit::Expr(CExpr::cast(
                rc_ptr_ty.clone(),
                child(
                    CExpr::call(
                        "denim_rt_a_alloc".to_string(),
                        vec![al_id.clone(), CExpr::size_of(rc_ty.clone())],
                        CType::VoidPtr,
                    ),
                    tree,
                ),
            )),
        },
        CStmt::If {
            cond: CExpr::cmp(
                CCmpOp::Eq,
                child(new_id.clone(), tree),
                child(CExpr::null(), tree),
            ),
            then_body: vec![CStmt::Return(Some(alloc_err_expr(res_c_ty.clone(), tree)))],
            else_body: Vec::new(),
        },
    ];
    if let Some(try_clone_fn) = try_clone {
        then_body.push(CStmt::If {
            cond: CExpr::not(child(
                CExpr::call_in(
                    try_clone_fn,
                    vec![
                        field_access_ptr(old_id.clone(), "val", tree),
                        al_id.clone(),
                        CExpr::addr_of(
                            child(field_access_ptr(new_id.clone(), "val", tree), tree),
                            tree,
                        ),
                    ],
                    tree,
                ),
                tree,
            )),
            then_body: vec![
                CStmt::Expr(CExpr::call(
                    "denim_rt_a_free".to_string(),
                    vec![al_id.clone(), new_id.clone(), CExpr::size_of(rc_ty.clone())],
                    CType::Void,
                )),
                CStmt::Return(Some(alloc_err_expr(res_c_ty.clone(), tree))),
            ],
            else_body: Vec::new(),
        });
    } else {
        then_body.push(CStmt::Assign {
            lhs: field_access_ptr(new_id.clone(), "val", tree),
            rhs: field_access_ptr(old_id.clone(), "val", tree),
        });
    }
    then_body.extend([
        CStmt::Assign {
            lhs: field_access_ptr(new_id.clone(), "strong", tree),
            rhs: CExpr::int(1, IntKind::I64),
        },
        CStmt::Assign {
            lhs: field_access_ptr(new_id.clone(), "weak", tree),
            rhs: CExpr::int(1, IntKind::I64),
        },
        CStmt::Assign {
            lhs: field_access_ptr(new_id.clone(), "alloc", tree),
            rhs: al_id,
        },
        CStmt::Assign {
            lhs: old_strong.clone(),
            rhs: CExpr::wrap_arith(
                CWrapOp::Sub,
                IntKind::I64,
                child(old_strong, tree),
                child(CExpr::int(1, IntKind::I64), tree),
            ),
        },
        CStmt::Assign {
            lhs: CExpr::deref(child(p_id, tree), tree),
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
    tree: &mut CTree,
) -> Vec<CStmt> {
    let p_id = CExpr::ident("p", CType::Ptr(child(rc_ptr_ty.clone(), tree)));
    let old_id = CExpr::ident("old_rc", rc_ptr_ty.clone());
    let old_strong = field_access_ptr(old_id.clone(), "strong", tree);
    let then_body =
        build_ref_try_make_mut_clone_branch(rc_ty, rc_ptr_ty, res_c_ty, try_clone, tree);

    let ok_expr = CExpr::compound(
        res_c_ty.clone(),
        child(
            CInit::StructFields(vec![
                ("tag".to_string(), CInit::Expr(CExpr::int(0, IntKind::U8))),
                (
                    "data".to_string(),
                    CInit::StructFields(vec![(
                        "ok".to_string(),
                        CInit::StructFields(vec![(
                            "f_0".to_string(),
                            CInit::Expr(CExpr::addr_of(
                                child(field_access_ptr(old_id.clone(), "val", tree), tree),
                                tree,
                            )),
                        )]),
                    )]),
                ),
            ]),
            tree,
        ),
    );

    vec![
        CStmt::VarDecl {
            name: "old_rc".to_string(),
            ty: rc_ptr_ty.clone(),
            init: CInit::Expr(CExpr::deref(child(p_id, tree), tree)),
        },
        CStmt::If {
            cond: CExpr::and(
                child(
                    CExpr::cmp(
                        CCmpOp::NotEq,
                        child(old_id, tree),
                        child(CExpr::null(), tree),
                    ),
                    tree,
                ),
                child(
                    CExpr::cmp(
                        CCmpOp::Gt,
                        child(old_strong, tree),
                        child(CExpr::int(1, IntKind::I64), tree),
                    ),
                    tree,
                ),
            ),
            then_body,
            else_body: Vec::new(),
        },
        CStmt::Assign {
            lhs: field_access_ptr(CExpr::ident("old_rc", rc_ptr_ty.clone()), "strong", tree),
            rhs: CExpr::int(0, IntKind::I64),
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
    tree: &mut CTree,
) -> Vec<CStmt> {
    let rc_id = CExpr::ident(var_name, rc_ptr_ty.clone());
    vec![
        CStmt::VarDecl {
            name: "al".to_string(),
            ty: CType::VoidPtr,
            init: CInit::Expr(alloc_expr),
        },
        CStmt::VarDecl {
            name: var_name.to_string(),
            ty: rc_ptr_ty.clone(),
            init: CInit::Expr(CExpr::cast(
                rc_ptr_ty.clone(),
                child(
                    CExpr::call(
                        "denim_rt_a_alloc".to_string(),
                        vec![
                            CExpr::ident("al", CType::VoidPtr),
                            CExpr::size_of(rc_ty.clone()),
                        ],
                        CType::VoidPtr,
                    ),
                    tree,
                ),
            )),
        },
        CStmt::If {
            cond: CExpr::cmp(
                CCmpOp::Eq,
                child(rc_id.clone(), tree),
                child(CExpr::null(), tree),
            ),
            then_body: vec![CStmt::Expr(CExpr::call(
                "denim_rt_trap".to_string(),
                vec![
                    CExpr::ident("file", CType::ConstCharPtr),
                    CExpr::ident("line", CType::Int(IntKind::I32)),
                    CExpr::int(0, IntKind::I32),
                    CExpr::string("out of memory".to_string()),
                ],
                CType::Void,
            ))],
            else_body: Vec::new(),
        },
        CStmt::Assign {
            lhs: field_access_ptr(rc_id.clone(), "strong", tree),
            rhs: CExpr::int(1, IntKind::I64),
        },
        CStmt::Assign {
            lhs: field_access_ptr(rc_id.clone(), "weak", tree),
            rhs: CExpr::int(1, IntKind::I64),
        },
        CStmt::Assign {
            lhs: field_access_ptr(rc_id.clone(), "alloc", tree),
            rhs: CExpr::ident("al", CType::VoidPtr),
        },
        CStmt::Assign {
            lhs: field_access_ptr(rc_id, "val", tree),
            rhs: val_expr,
        },
    ]
}
