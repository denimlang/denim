//! On-demand closure environment drop, closure maker, and function-reference thunk helpers.

use denim_mir::MirType;
use denim_sema::{FnId, IntKind};

use crate::c_ast::{CCmpOp, CExpr, CFn, CInit, CStmt, CType};

use super::{Emitter, field_access, field_access_ptr};

impl Emitter<'_> {
    pub(super) fn ensure_closure_env_drop(&mut self, fid: FnId) -> String {
        let fn_name = format!("denim_rt_drop_env_{}", fid.0);
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_free_fn = true;
        let is_own = self.mir.functions[fid.0].is_own_closure;
        let caps: Vec<MirType> = self.mir.functions[fid.0]
            .closure_captures
            .iter()
            .map(|c| c.ty.clone())
            .collect();
        let any_cap_needs_drop = is_own && caps.iter().any(|t| self.mir.needs_drop(t));
        let mut body = Vec::new();
        let env_name = self.ensure_closure_env_type(fid);
        let env_ty = CType::Named(env_name);
        let env_ptr_ty = CType::Ptr(Box::new(env_ty.clone()));
        if is_own {
            body.push(CStmt::VarDecl {
                name: "e".to_string(),
                ty: env_ptr_ty.clone(),
                init: CInit::Expr(CExpr::Cast {
                    ty: env_ptr_ty,
                    expr: Box::new(CExpr::Ident("raw_env".to_string())),
                }),
            });
            if any_cap_needs_drop {
                for (i, cty) in caps.iter().enumerate().rev() {
                    if self.mir.needs_drop(cty) {
                        let cdrop = self.ensure_drop_helper(cty);
                        body.push(CStmt::Expr(CExpr::Call {
                            callee: cdrop,
                            args: vec![CExpr::AddrOf(Box::new(field_access_ptr(
                                CExpr::Ident("e".to_string()),
                                &format!("cap_{i}"),
                            )))],
                        }));
                    }
                }
            }
            body.push(CStmt::Expr(CExpr::Call {
                callee: "denim_rt_a_free".to_string(),
                args: vec![
                    field_access_ptr(CExpr::Ident("e".to_string()), "alloc"),
                    CExpr::Ident("e".to_string()),
                    CExpr::SizeOf(env_ty),
                ],
            }));
        } else {
            body.push(CStmt::Expr(CExpr::Call {
                callee: "denim_rt_free".to_string(),
                args: vec![CExpr::Ident("raw_env".to_string())],
            }));
        }
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("raw_env".to_string(), CType::VoidPtr)],
            ret: CType::Void,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    /// Emits `bool denim_rt_clone_env_<id>(void *raw_env, void *alloc, void **out)`: copies an
    /// `own` closure's environment and deep-clones every capture. On a failed allocation it drops
    /// the captures already copied and returns `false`.
    fn ensure_closure_env_clone(&mut self, fid: FnId) -> String {
        let fn_name = format!("denim_rt_clone_env_{}", fid.0);
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_alloc_fn = true;
        self.needs_free_fn = true;
        self.needs_stddef_h = true;
        let caps: Vec<MirType> = self.mir.functions[fid.0]
            .closure_captures
            .iter()
            .map(|c| c.ty.clone())
            .collect();
        let env_ty = CType::Named(self.ensure_closure_env_type(fid));
        let env_ptr_ty = CType::Ptr(Box::new(env_ty.clone()));
        let id = |n: &str| CExpr::Ident(n.to_string());
        let call = |callee: &str, args: Vec<CExpr>| CExpr::Call {
            callee: callee.to_string(),
            args,
        };
        let is_null = |e: CExpr| CExpr::Cmp {
            op: CCmpOp::Eq,
            lhs: Box::new(e),
            rhs: Box::new(CExpr::Ident("NULL".to_string())),
        };
        let env_ptr = |name: &str, expr: CExpr| CStmt::VarDecl {
            name: name.to_string(),
            ty: env_ptr_ty.clone(),
            init: CInit::Expr(CExpr::Cast {
                ty: env_ptr_ty.clone(),
                expr: Box::new(expr),
            }),
        };
        let fail = CStmt::Return(Some(CExpr::BoolLit(false)));
        let mut body = vec![
            env_ptr("src", id("raw_env")),
            CStmt::VarDecl {
                name: "al".to_string(),
                ty: CType::VoidPtr,
                init: CInit::Expr(id("alloc")),
            },
            CStmt::If {
                cond: is_null(id("al")),
                then_body: vec![CStmt::Assign {
                    lhs: id("al"),
                    rhs: call("denim_rt_cur_alloc", Vec::new()),
                }],
                else_body: Vec::new(),
            },
            env_ptr(
                "e",
                call(
                    "denim_rt_a_alloc",
                    vec![id("al"), CExpr::SizeOf(env_ty.clone())],
                ),
            ),
            CStmt::If {
                cond: is_null(id("e")),
                then_body: vec![fail.clone()],
                else_body: Vec::new(),
            },
            CStmt::Assign {
                lhs: field_access_ptr(id("e"), "alloc"),
                rhs: id("al"),
            },
        ];
        let mut undo: Vec<CStmt> = Vec::new();
        for (i, cty) in caps.iter().enumerate() {
            let field = format!("cap_{i}");
            let clone_cap = self.ensure_try_clone_val_helper(cty);
            let copied = CExpr::AddrOf(Box::new(field_access_ptr(id("e"), &field)));
            let mut then_body: Vec<CStmt> = undo.iter().rev().cloned().collect();
            then_body.push(CStmt::Expr(call(
                "denim_rt_a_free",
                vec![id("al"), id("e"), CExpr::SizeOf(env_ty.clone())],
            )));
            then_body.push(fail.clone());
            body.push(CStmt::If {
                cond: CExpr::BoolNot(Box::new(call(
                    &clone_cap,
                    vec![
                        field_access_ptr(id("src"), &field),
                        id("alloc"),
                        copied.clone(),
                    ],
                ))),
                then_body,
                else_body: Vec::new(),
            });
            if self.mir.needs_drop(cty) {
                let drop_cap = self.ensure_drop_helper(cty);
                undo.push(CStmt::Expr(call(&drop_cap, vec![copied])));
            }
        }
        body.push(CStmt::Assign {
            lhs: CExpr::Deref(Box::new(id("out"))),
            rhs: id("e"),
        });
        body.push(CStmt::Return(Some(CExpr::BoolLit(true))));
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("raw_env".to_string(), CType::VoidPtr),
                ("alloc".to_string(), CType::VoidPtr),
                ("out".to_string(), CType::Ptr(Box::new(CType::VoidPtr))),
            ],
            ret: CType::Bool,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    /// Body of the clone helper for a `fn(...)` value: a function without captures is copied as
    /// it is, a closure gets a copy of its environment.
    pub(super) fn build_try_clone_fn_body(
        &mut self,
        src: &CExpr,
        out: &CExpr,
        body: &mut Vec<CStmt>,
    ) {
        self.needs_stddef_h = true;
        let clone_env = field_access(src.clone(), "clone");
        body.push(CStmt::Assign {
            lhs: CExpr::Deref(Box::new(out.clone())),
            rhs: src.clone(),
        });
        body.push(CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::Eq,
                lhs: Box::new(clone_env.clone()),
                rhs: Box::new(CExpr::Ident("NULL".to_string())),
            },
            then_body: vec![CStmt::Return(Some(CExpr::BoolLit(true)))],
            else_body: Vec::new(),
        });
        body.push(CStmt::Return(Some(CExpr::CallIndirect {
            fn_expr: Box::new(clone_env),
            args: vec![
                field_access(src.clone(), "env"),
                CExpr::Ident("alloc".to_string()),
                CExpr::AddrOf(Box::new(field_access_ptr(out.clone(), "env"))),
            ],
        })));
    }

    pub(super) fn ensure_closure_maker(&mut self, fid: FnId, fn_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_mk_closure_{}", fid.0);
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_alloc_fn = true;
        self.needs_trap = true;
        self.needs_stddef_h = true;
        let c_fn_ty = self.lower_type(fn_ty);
        let env_name = self.ensure_closure_env_type(fid);
        let env_ty = CType::Named(env_name);
        let env_ptr_ty = CType::Ptr(Box::new(env_ty.clone()));
        let drop_fn = self.ensure_closure_env_drop(fid);
        let is_own = self.mir.functions[fid.0].is_own_closure;
        let clone_fn = if is_own {
            self.ensure_closure_env_clone(fid)
        } else {
            "NULL".to_string()
        };

        let caps: Vec<MirType> = self.mir.functions[fid.0]
            .closure_captures
            .iter()
            .map(|c| c.ty.clone())
            .collect();
        let mut params = Vec::with_capacity(caps.len() + 2);
        for (i, cty) in caps.iter().enumerate() {
            let arg_ty = if is_own {
                self.lower_type(cty)
            } else {
                CType::Ptr(Box::new(self.lower_type(cty)))
            };
            params.push((format!("c_{i}"), arg_ty));
        }
        params.push(("file".to_string(), CType::ConstCharPtr));
        params.push(("line".to_string(), CType::Int(IntKind::I32)));

        let e_id = CExpr::Ident("e".to_string());
        let mut body = build_closure_env_alloc_stmts(is_own, &env_ty, &env_ptr_ty, &e_id);
        for i in 0..caps.len() {
            body.push(CStmt::Assign {
                lhs: field_access_ptr(e_id.clone(), &format!("cap_{i}")),
                rhs: CExpr::Ident(format!("c_{i}")),
            });
        }
        body.push(CStmt::Return(Some(CExpr::CompoundLit {
            ty: c_fn_ty.clone(),
            init: Box::new(CInit::StructFields(vec![
                (
                    "fn".to_string(),
                    CInit::Expr(CExpr::Ident(self.fn_c_names[fid.0].clone())),
                ),
                (
                    "env".to_string(),
                    CInit::Expr(CExpr::Cast {
                        ty: CType::VoidPtr,
                        expr: Box::new(e_id),
                    }),
                ),
                ("drop".to_string(), CInit::Expr(CExpr::Ident(drop_fn))),
                ("clone".to_string(), CInit::Expr(CExpr::Ident(clone_fn))),
            ])),
        })));

        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params,
            ret: c_fn_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    pub(super) fn emit_closure_capture_operand(
        &mut self,
        f: &denim_mir::MirFn,
        fn_id: FnId,
        is_own: bool,
        idx: usize,
        cap: &denim_mir::MirCaptureInit,
    ) -> CExpr {
        let expr = self.emit_operand(f, &cap.operand);
        if !is_own && !cap.mutated {
            let cap_ty = self.mir.functions[fn_id.0].closure_captures[idx].ty.clone();
            CExpr::Cast {
                ty: CType::Ptr(Box::new(self.lower_type(&cap_ty))),
                expr: Box::new(expr),
            }
        } else {
            expr
        }
    }

    pub(super) fn ensure_fn_thunk(&mut self, fid: FnId) -> String {
        let fn_name = format!("denim_rt_thunk_{}", fid.0);
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let target_name = self.fn_c_names[fid.0].clone();
        let ret_mir = self.mir.functions[fid.0].return_type.clone();
        let param_mir_tys: Vec<MirType> = self.mir.functions[fid.0]
            .params
            .iter()
            .map(|&pid| self.mir.functions[fid.0].locals[pid.0].ty.clone())
            .collect();
        let param_modes = self.mir.functions[fid.0].param_modes.clone();
        let ret_c = self.lower_type(&ret_mir);
        let mut params = vec![("denim_env".to_string(), CType::VoidPtr)];
        let mut call_args = Vec::with_capacity(param_mir_tys.len());
        for (i, pty) in param_mir_tys.iter().enumerate() {
            let pname = format!("a_{i}");
            let mode = param_modes
                .get(i)
                .copied()
                .unwrap_or(denim_sema::ParamMode::Read);
            let thunk_is_const_ptr =
                super::opt::param_passes_by_borrow_ptr(self.mir, mode, pty, &ret_mir);
            let base_c = self.lower_type(pty);
            let param_c = if thunk_is_const_ptr {
                CType::ConstPtr(Box::new(base_c))
            } else {
                base_c
            };
            params.push((pname.clone(), param_c));
            let pass_const_ptr = self.const_ptr_params[fid.0]
                .get(i)
                .copied()
                .unwrap_or(false);
            if thunk_is_const_ptr {
                call_args.push(CExpr::Ident(pname));
            } else if pass_const_ptr {
                call_args.push(CExpr::AddrOf(Box::new(CExpr::Ident(pname))));
            } else {
                call_args.push(CExpr::Ident(pname));
            }
        }
        let call = CExpr::Call {
            callee: target_name,
            args: call_args,
        };
        let body = if ret_mir == MirType::Void {
            vec![CStmt::Expr(call)]
        } else {
            vec![CStmt::Return(Some(call))]
        };
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params,
            ret: ret_c,
            locals: Vec::new(),
            unused_params: vec!["denim_env".to_string()],
            body,
        });
        fn_name
    }
}

fn build_closure_env_alloc_stmts(
    is_own: bool,
    env_ty: &CType,
    env_ptr_ty: &CType,
    e_id: &CExpr,
) -> Vec<CStmt> {
    let mut body = Vec::new();
    if is_own {
        body.push(CStmt::VarDecl {
            name: "al".to_string(),
            ty: CType::VoidPtr,
            init: CInit::Expr(CExpr::Call {
                callee: "denim_rt_cur_alloc".to_string(),
                args: Vec::new(),
            }),
        });
        body.push(CStmt::VarDecl {
            name: "e".to_string(),
            ty: env_ptr_ty.clone(),
            init: CInit::Expr(CExpr::Cast {
                ty: env_ptr_ty.clone(),
                expr: Box::new(CExpr::Call {
                    callee: "denim_rt_a_alloc".to_string(),
                    args: vec![
                        CExpr::Ident("al".to_string()),
                        CExpr::SizeOf(env_ty.clone()),
                    ],
                }),
            }),
        });
    } else {
        body.push(CStmt::VarDecl {
            name: "e".to_string(),
            ty: env_ptr_ty.clone(),
            init: CInit::Expr(CExpr::Cast {
                ty: env_ptr_ty.clone(),
                expr: Box::new(CExpr::Call {
                    callee: "denim_rt_alloc".to_string(),
                    args: vec![CExpr::SizeOf(env_ty.clone())],
                }),
            }),
        });
    }
    body.push(CStmt::If {
        cond: CExpr::Cmp {
            op: CCmpOp::Eq,
            lhs: Box::new(e_id.clone()),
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
    });
    if is_own {
        body.push(CStmt::Assign {
            lhs: field_access_ptr(e_id.clone(), "alloc"),
            rhs: CExpr::Ident("al".to_string()),
        });
    }
    body
}
