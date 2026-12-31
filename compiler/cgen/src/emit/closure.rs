//! On-demand closure environment drop, closure maker, and function-reference thunk helpers.

use crate::c_ast::CTree;
use crate::c_ast::child;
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
        let env_ptr_ty = CType::Ptr(child(env_ty.clone(), &mut self.tree));
        if is_own {
            body.push(CStmt::VarDecl {
                name: "e".to_string(),
                ty: env_ptr_ty.clone(),
                init: CInit::Expr(CExpr::cast(
                    env_ptr_ty.clone(),
                    child(CExpr::ident("raw_env", CType::VoidPtr), &mut self.tree),
                )),
            });
            if any_cap_needs_drop {
                for (i, cty) in caps.iter().enumerate().rev() {
                    if self.mir.needs_drop(cty) {
                        let cdrop = self.ensure_drop_helper(cty);
                        body.push(CStmt::Expr(CExpr::call_in(
                            cdrop,
                            vec![CExpr::addr_of(
                                child(
                                    field_access_ptr(
                                        CExpr::ident("e", env_ptr_ty.clone()),
                                        &format!("cap_{i}"),
                                        &mut self.tree,
                                    ),
                                    &mut self.tree,
                                ),
                                &mut self.tree,
                            )],
                            &self.tree,
                        )));
                    }
                }
            }
            body.push(CStmt::Expr(CExpr::call(
                "denim_rt_a_free".to_string(),
                vec![
                    field_access_ptr(
                        CExpr::ident("e", env_ptr_ty.clone()),
                        "alloc",
                        &mut self.tree,
                    ),
                    CExpr::ident("e", env_ptr_ty.clone()),
                    CExpr::size_of(env_ty),
                ],
                CType::Void,
            )));
        } else {
            body.push(CStmt::Expr(CExpr::call(
                "denim_rt_free".to_string(),
                vec![CExpr::ident("raw_env", CType::VoidPtr)],
                CType::Void,
            )));
        }
        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("raw_env".to_string(), CType::VoidPtr)],
            ret: CType::Void,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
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
        let env_ptr_ty = CType::Ptr(child(env_ty.clone(), &mut self.tree));
        let out_ty = CType::Ptr(child(CType::VoidPtr, &mut self.tree));
        // The function's parameters and locals.
        let id = |n: &str| {
            let ty = match n {
                "src" | "e" => env_ptr_ty.clone(),
                "out" => out_ty.clone(),
                _ => CType::VoidPtr,
            };
            CExpr::ident(n, ty)
        };
        let call = |callee: &str, args: Vec<CExpr>, ret: CType| CExpr::call(callee, args, ret);
        let is_null = |e: CExpr, tree: &mut CTree| {
            CExpr::cmp(CCmpOp::Eq, child(e, tree), child(CExpr::null(), tree))
        };
        let env_ptr = |name: &str, expr: CExpr, tree: &mut CTree| CStmt::VarDecl {
            name: name.to_string(),
            ty: env_ptr_ty.clone(),
            init: CInit::Expr(CExpr::cast(env_ptr_ty.clone(), child(expr, tree))),
        };
        let fail = CStmt::Return(Some(CExpr::boolean(false)));
        let mut body = vec![
            env_ptr("src", id("raw_env"), &mut self.tree),
            CStmt::VarDecl {
                name: "al".to_string(),
                ty: CType::VoidPtr,
                init: CInit::Expr(id("alloc")),
            },
            CStmt::If {
                cond: is_null(id("al"), &mut self.tree),
                then_body: vec![CStmt::Assign {
                    lhs: id("al"),
                    rhs: call("denim_rt_cur_alloc", Vec::new(), CType::VoidPtr),
                }],
                else_body: Vec::new(),
            },
            env_ptr(
                "e",
                call(
                    "denim_rt_a_alloc",
                    vec![id("al"), CExpr::size_of(env_ty.clone())],
                    CType::VoidPtr,
                ),
                &mut self.tree,
            ),
            CStmt::If {
                cond: is_null(id("e"), &mut self.tree),
                then_body: vec![fail.clone()],
                else_body: Vec::new(),
            },
            CStmt::Assign {
                lhs: field_access_ptr(id("e"), "alloc", &mut self.tree),
                rhs: id("al"),
            },
        ];
        let mut undo: Vec<CStmt> = Vec::new();
        for (i, cty) in caps.iter().enumerate() {
            let field = format!("cap_{i}");
            let clone_cap = self.ensure_try_clone_val_helper(cty);
            let copied = CExpr::addr_of(
                child(
                    field_access_ptr(id("e"), &field, &mut self.tree),
                    &mut self.tree,
                ),
                &mut self.tree,
            );
            let mut then_body: Vec<CStmt> = undo.iter().rev().cloned().collect();
            then_body.push(CStmt::Expr(call(
                "denim_rt_a_free",
                vec![id("al"), id("e"), CExpr::size_of(env_ty.clone())],
                CType::Void,
            )));
            then_body.push(fail.clone());
            body.push(CStmt::If {
                cond: CExpr::not(child(
                    call(
                        &clone_cap,
                        vec![
                            field_access_ptr(id("src"), &field, &mut self.tree),
                            id("alloc"),
                            copied.clone(),
                        ],
                        CType::Bool,
                    ),
                    &mut self.tree,
                )),
                then_body,
                else_body: Vec::new(),
            });
            if self.mir.needs_drop(cty) {
                let drop_cap = self.ensure_drop_helper(cty);
                undo.push(CStmt::Expr(call(&drop_cap, vec![copied], CType::Void)));
            }
        }
        body.push(CStmt::Assign {
            lhs: CExpr::deref(child(id("out"), &mut self.tree), &self.tree),
            rhs: id("e"),
        });
        body.push(CStmt::Return(Some(CExpr::boolean(true))));
        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("raw_env".to_string(), CType::VoidPtr),
                ("alloc".to_string(), CType::VoidPtr),
                (
                    "out".to_string(),
                    CType::Ptr(child(CType::VoidPtr, &mut self.tree)),
                ),
            ],
            ret: CType::Bool,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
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
        let clone_env = field_access(src.clone(), "clone", &mut self.tree);
        body.push(CStmt::Assign {
            lhs: CExpr::deref(child(out.clone(), &mut self.tree), &self.tree),
            rhs: src.clone(),
        });
        body.push(CStmt::If {
            cond: CExpr::cmp(
                CCmpOp::Eq,
                child(clone_env.clone(), &mut self.tree),
                child(CExpr::null(), &mut self.tree),
            ),
            then_body: vec![CStmt::Return(Some(CExpr::boolean(true)))],
            else_body: Vec::new(),
        });
        body.push(CStmt::Return(Some(CExpr::call_indirect(
            child(clone_env, &mut self.tree),
            vec![
                field_access(src.clone(), "env", &mut self.tree),
                CExpr::ident("alloc", CType::VoidPtr),
                CExpr::addr_of(
                    child(
                        field_access_ptr(out.clone(), "env", &mut self.tree),
                        &mut self.tree,
                    ),
                    &mut self.tree,
                ),
            ],
            &self.tree,
        ))));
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
        let env_ptr_ty = CType::Ptr(child(env_ty.clone(), &mut self.tree));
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
                CType::Ptr(child(self.lower_type(cty), &mut self.tree))
            };
            params.push((format!("c_{i}"), arg_ty));
        }
        params.push(("file".to_string(), CType::ConstCharPtr));
        params.push(("line".to_string(), CType::Int(IntKind::I32)));

        let e_id = CExpr::ident("e", env_ptr_ty.clone());
        let mut body =
            build_closure_env_alloc_stmts(is_own, &env_ty, &env_ptr_ty, &e_id, &mut self.tree);
        for (i, (_, ty)) in params.iter().take(caps.len()).enumerate() {
            body.push(CStmt::Assign {
                lhs: field_access_ptr(e_id.clone(), &format!("cap_{i}"), &mut self.tree),
                rhs: CExpr::ident(format!("c_{i}"), ty.clone()),
            });
        }
        body.push(CStmt::Return(Some(CExpr::compound(
            c_fn_ty.clone(),
            child(
                CInit::StructFields(vec![
                    (
                        "fn".to_string(),
                        CInit::Expr(CExpr::fn_value(self.fn_c_names[fid.0].clone(), &self.tree)),
                    ),
                    (
                        "env".to_string(),
                        CInit::Expr(CExpr::cast(CType::VoidPtr, child(e_id, &mut self.tree))),
                    ),
                    (
                        "drop".to_string(),
                        CInit::Expr(CExpr::fn_value(drop_fn, &self.tree)),
                    ),
                    (
                        "clone".to_string(),
                        CInit::Expr(if is_own {
                            CExpr::fn_value(clone_fn, &self.tree)
                        } else {
                            CExpr::null()
                        }),
                    ),
                ]),
                &mut self.tree,
            ),
        ))));

        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params,
            ret: c_fn_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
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
            CExpr::cast(
                CType::Ptr(child(self.lower_type(&cap_ty), &mut self.tree)),
                child(expr, &mut self.tree),
            )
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
                self.read_ptr(pty, base_c)
            } else {
                base_c
            };
            params.push((pname.clone(), param_c.clone()));
            let pass_const_ptr = self.const_ptr_params[fid.0]
                .get(i)
                .copied()
                .unwrap_or(false);
            if thunk_is_const_ptr {
                call_args.push(CExpr::ident(pname, param_c));
            } else if pass_const_ptr {
                call_args.push(CExpr::addr_of(
                    child(CExpr::ident(pname, param_c), &mut self.tree),
                    &mut self.tree,
                ));
            } else {
                call_args.push(CExpr::ident(pname, param_c));
            }
        }
        let call = CExpr::call_in(target_name, call_args, &self.tree);
        let body = if ret_mir == MirType::Void {
            vec![CStmt::Expr(call)]
        } else {
            vec![CStmt::Return(Some(call))]
        };
        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params,
            ret: ret_c,
            locals: Vec::new(),
            unused_params: vec!["denim_env".to_string()],
            body,
        };
        self.push_rt_helper(helper);
        fn_name
    }
}

fn build_closure_env_alloc_stmts(
    is_own: bool,
    env_ty: &CType,
    env_ptr_ty: &CType,
    e_id: &CExpr,
    tree: &mut CTree,
) -> Vec<CStmt> {
    let mut body = Vec::new();
    if is_own {
        body.push(CStmt::VarDecl {
            name: "al".to_string(),
            ty: CType::VoidPtr,
            init: CInit::Expr(CExpr::call(
                "denim_rt_cur_alloc".to_string(),
                Vec::new(),
                CType::VoidPtr,
            )),
        });
        body.push(CStmt::VarDecl {
            name: "e".to_string(),
            ty: env_ptr_ty.clone(),
            init: CInit::Expr(CExpr::cast(
                env_ptr_ty.clone(),
                child(
                    CExpr::call(
                        "denim_rt_a_alloc".to_string(),
                        vec![
                            CExpr::ident("al", CType::VoidPtr),
                            CExpr::size_of(env_ty.clone()),
                        ],
                        CType::VoidPtr,
                    ),
                    tree,
                ),
            )),
        });
    } else {
        body.push(CStmt::VarDecl {
            name: "e".to_string(),
            ty: env_ptr_ty.clone(),
            init: CInit::Expr(CExpr::cast(
                env_ptr_ty.clone(),
                child(
                    CExpr::call(
                        "denim_rt_alloc".to_string(),
                        vec![CExpr::size_of(env_ty.clone())],
                        CType::VoidPtr,
                    ),
                    tree,
                ),
            )),
        });
    }
    body.push(CStmt::If {
        cond: CExpr::cmp(
            CCmpOp::Eq,
            child(e_id.clone(), tree),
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
    });
    if is_own {
        body.push(CStmt::Assign {
            lhs: field_access_ptr(e_id.clone(), "alloc", tree),
            rhs: CExpr::ident("al", CType::VoidPtr),
        });
    }
    body
}
