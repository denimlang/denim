//! C11 emission for `{expr}` string formatting and `{expr=}` debug layout.

use crate::c_ast::CTree;
use crate::c_ast::child;
use denim_mir::{
    EnumId, FormatAlign, FormatKind, FormatRadix, FormatSpec, MirFn, MirPrintPart, MirType,
    Operand, Place,
};
use denim_sema::{FloatKind, FnId, IntKind, StructId};

use crate::c_ast::{
    CCmpOp, CExpr, CFn, CFnProto, CInit, CStmt, CType, CTypedef, CTypedefKind, CWrapOp,
    StdRuntimeHelper,
};

use super::fmt_debug_seq::{
    build_80col_guard, call_fmt_cstr, call_fmt_int, call_nl_indent, indent_plus_4,
    qualify_type_name,
};
use super::fmt_debug_seq::{dbg_indent, dbg_one_line, dbg_w};
use super::{Emitter, field_access, field_access_ptr};

#[derive(Clone, Copy, PartialEq, Eq)]
enum FmtCbRet {
    Void,
    ResultVoid,
    ResultInt(IntKind),
}

fn make_fmt_cb_slice_expr(
    arg_is_str: bool,
    slice_c_ty: &CType,
    empty_sentinel: Option<&str>,
    ptr_expr: CExpr,
    len_expr: CExpr,
    tree: &mut CTree,
) -> CExpr {
    let is_zero = CExpr::cmp(
        CCmpOp::Eq,
        child(len_expr.clone(), tree),
        child(CExpr::int(0, IntKind::U64), tree),
    );
    let len_i = CExpr::int_cast(child(len_expr, tree), IntKind::Int);
    if arg_is_str {
        CExpr::compound(
            slice_c_ty.clone(),
            child(
                CInit::StructFields(vec![
                    (
                        "data".to_string(),
                        CInit::Expr(CExpr::ternary(
                            child(is_zero, tree),
                            child(CExpr::string(String::new()), tree),
                            child(ptr_expr, tree),
                            tree,
                        )),
                    ),
                    ("len".to_string(), CInit::Expr(len_i)),
                    ("alloc".to_string(), CInit::Expr(CExpr::null())),
                ]),
                tree,
            ),
        )
    } else {
        let sentinel_ptr = CExpr::addr_of(
            child(
                CExpr::ident(
                    empty_sentinel.unwrap_or("").to_string(),
                    CType::Int(IntKind::U8),
                ),
                tree,
            ),
            tree,
        );
        let byte_ptr = CExpr::cast(
            CType::Ptr(child(CType::Int(IntKind::U8), tree)),
            child(
                CExpr::cast(CType::Named("uintptr_t".to_string()), child(ptr_expr, tree)),
                tree,
            ),
        );
        CExpr::compound(
            slice_c_ty.clone(),
            child(
                CInit::StructFields(vec![
                    (
                        "data".to_string(),
                        CInit::Expr(CExpr::ternary(
                            child(is_zero, tree),
                            child(sentinel_ptr, tree),
                            child(byte_ptr, tree),
                            tree,
                        )),
                    ),
                    ("len".to_string(), CInit::Expr(len_i)),
                ]),
                tree,
            ),
        )
    }
}

impl Emitter<'_> {
    /// Marks runtime headers needed when `denim_rt_fmt_writer` is emitted.
    pub(super) fn mark_fmt_writer_needed(&mut self) {
        self.needs_fmt_writer = true;
        self.needs_string_h = true;
        self.needs_stddef_h = true;
    }

    /// Emits `MirStmt::Print` using `denim_rt_fmt_writer` backed by a fixed stack buffer
    /// written directly to fd 1 (`print`) or fd 2 (`eprint`) via `write(2)` (never allocates).
    pub(super) fn emit_fmt_print(
        &mut self,
        f: &MirFn,
        parts: &[MirPrintPart],
        to_stderr: bool,
        out: &mut Vec<CStmt>,
    ) {
        self.mark_fmt_writer_needed();
        self.needs_unistd_h = true;
        self.needs_errno_h = true;
        let (helper, writer_ctor) = if to_stderr {
            (StdRuntimeHelper::FmtStderr, "denim_rt_fmt_writer_stderr")
        } else {
            (StdRuntimeHelper::FmtStdout, "denim_rt_fmt_writer_stdout")
        };
        self.std_helpers.insert(helper);
        let w_name = self.alloc_fmt_writer_local();
        let buf_name = self.alloc_io_buf_local();
        let w_id = self.var(w_name);
        let buf_data = field_access(self.var(buf_name), "data", &mut self.tree);
        out.push(CStmt::Assign {
            lhs: w_id.clone(),
            rhs: CExpr::call_in(
                writer_ctor.to_string(),
                vec![
                    buf_data,
                    CExpr::converted(CExpr::int(1024, IntKind::U64), CType::Size, &mut self.tree),
                ],
                &self.tree,
            ),
        });
        let w_ptr = CExpr::addr_of(child(w_id, &mut self.tree), &mut self.tree);
        self.emit_fmt_parts_to_writer(f, parts, &w_ptr, out);
        out.push(CStmt::Expr(CExpr::call(
            "denim_rt_fmt_write_bytes".to_string(),
            vec![
                w_ptr.clone(),
                CExpr::string("\n".to_string()),
                CExpr::converted(CExpr::int(1, IntKind::U64), CType::Size, &mut self.tree),
            ],
            CType::Void,
        )));
        out.push(CStmt::Expr(CExpr::call(
            "denim_rt_fmt_flush".to_string(),
            vec![w_ptr],
            CType::Void,
        )));
    }

    /// Emits `panic(...)` using `denim_rt_fmt_writer` into a fixed stack buffer (never allocates).
    pub(super) fn emit_fmt_panic(
        &mut self,
        f: &MirFn,
        parts: &[MirPrintPart],
        line: u32,
        check_id: u32,
        out: &mut Vec<CStmt>,
    ) {
        self.mark_fmt_writer_needed();
        self.std_helpers.insert(StdRuntimeHelper::FmtFixed);
        let buf_var = self.alloc_io_buf_local();
        let w_var = self.alloc_fmt_writer_local();
        out.push(CStmt::Assign {
            lhs: self.var(w_var.clone()),
            rhs: CExpr::call(
                "denim_rt_fmt_writer_fixed".to_string(),
                vec![
                    field_access(self.var(buf_var.clone()), "data", &mut self.tree),
                    CExpr::converted(CExpr::int(1024, IntKind::U64), CType::Size, &mut self.tree),
                ],
                CType::Named("denim_rt_fmt_writer".to_string()),
            ),
        });
        let w_ptr = CExpr::addr_of(child(self.var(w_var), &mut self.tree), &mut self.tree);
        self.emit_fmt_parts_to_writer(f, parts, &w_ptr, out);
        out.push(CStmt::TrapFmt {
            file: self.cur_file.clone(),
            line,
            use_call_loc: false,
            check_id,
            fmt_parts: vec![crate::c_ast::CFmtPart::Literal("%s".to_string())],
            args: vec![field_access(self.var(buf_var), "data", &mut self.tree)],
        });
    }

    /// Emits `MirStmt::Assign` whose RHS is `Rvalue::Format` (`String` or `Writer`).
    pub(super) fn emit_fmt_assign(
        &mut self,
        f: &MirFn,
        dest: Option<&Place>,
        kind: &FormatKind,
        parts: &[MirPrintPart],
        line: u32,
        out: &mut Vec<CStmt>,
    ) {
        self.mark_fmt_writer_needed();
        match kind {
            FormatKind::String => {
                if let Some(place) = dest {
                    self.emit_fmt_string_assign(f, place, parts, line, out);
                }
            }
            FormatKind::Writer {
                receiver,
                write_fn,
                arg_is_str,
                ret_ty,
            } => {
                self.emit_fmt_writer_cb_assign(
                    f,
                    dest,
                    receiver,
                    *write_fn,
                    *arg_is_str,
                    ret_ty,
                    parts,
                    out,
                );
            }
        }
    }

    fn emit_fmt_string_assign(
        &mut self,
        f: &MirFn,
        place: &Place,
        parts: &[MirPrintPart],
        line: u32,
        out: &mut Vec<CStmt>,
    ) {
        self.needs_fmt_str = true;
        self.ensure_str_type();
        self.needs_realloc_fn = true;
        self.needs_trap = true;
        self.needs_stdlib_h = true;
        self.mark_cap_context_needed();
        let w_name = self.alloc_fmt_writer_local();
        let w_id = self.var(w_name);
        out.push(CStmt::Assign {
            lhs: w_id.clone(),
            rhs: CExpr::call(
                "denim_rt_fmt_writer_alloc".to_string(),
                vec![
                    CExpr::call_in("denim_rt_cur_alloc".to_string(), Vec::new(), &self.tree),
                    CExpr::string(self.cur_file.clone()),
                    CExpr::int(i128::from(line), IntKind::I32),
                ],
                CType::Named("denim_rt_fmt_writer".to_string()),
            ),
        });
        let w_ptr = CExpr::addr_of(child(w_id, &mut self.tree), &mut self.tree);
        self.emit_fmt_parts_to_writer(f, parts, &w_ptr, out);
        let lhs = self.emit_place(f, place);
        out.push(CStmt::Assign {
            lhs,
            rhs: CExpr::call(
                "denim_rt_fmt_finish_str".to_string(),
                vec![w_ptr],
                CType::Named("denim_rt_str".to_string()),
            ),
        });
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_fmt_writer_cb_assign(
        &mut self,
        f: &MirFn,
        dest: Option<&Place>,
        receiver: &Operand,
        write_fn: FnId,
        arg_is_str: bool,
        ret_ty: &MirType,
        parts: &[MirPrintPart],
        out: &mut Vec<CStmt>,
    ) {
        self.needs_fmt_cb = true;
        let (trampoline, ctx_ty_name, ret_mode) =
            self.ensure_fmt_writer_cb_trampoline(write_fn, arg_is_str, ret_ty);
        let ctx_name = format!("denim_fmt_ctx_{}", self.cur_extra_locals.len());
        let ctx_ty = CType::Named(ctx_ty_name);
        self.cur_extra_locals
            .push((ctx_name.clone(), ctx_ty.clone()));
        let w_name = self.alloc_fmt_writer_local();
        let buf_name = self.alloc_io_buf_local();
        let ctx_id = self.var(ctx_name);
        let w_id = self.var(w_name);
        let recv_expr = self.emit_operand(f, receiver);
        out.push(CStmt::Assign {
            lhs: ctx_id.clone(),
            rhs: CExpr::compound(
                ctx_ty,
                child(
                    CInit::StructFields(vec![("recv".to_string(), CInit::Expr(recv_expr))]),
                    &mut self.tree,
                ),
            ),
        });
        let ctx_ptr = CExpr::addr_of(child(ctx_id.clone(), &mut self.tree), &mut self.tree);
        let buf_data = field_access(self.var(buf_name), "data", &mut self.tree);
        out.push(CStmt::Assign {
            lhs: w_id.clone(),
            rhs: CExpr::call(
                "denim_rt_fmt_writer_cb".to_string(),
                vec![
                    CExpr::fn_value(trampoline.clone(), &self.tree),
                    ctx_ptr.clone(),
                    buf_data,
                    CExpr::converted(CExpr::int(1024, IntKind::U64), CType::Size, &mut self.tree),
                ],
                CType::Named("denim_rt_fmt_writer".to_string()),
            ),
        });
        let w_ptr = CExpr::addr_of(child(w_id, &mut self.tree), &mut self.tree);
        self.emit_fmt_parts_to_writer(f, parts, &w_ptr, out);
        out.push(CStmt::Expr(CExpr::call(
            "denim_rt_fmt_cb_flush".to_string(),
            vec![w_ptr],
            CType::Void,
        )));
        if ret_mode == FmtCbRet::Void {
            return;
        }
        out.push(CStmt::If {
            cond: CExpr::and(
                child(
                    CExpr::not(child(
                        field_access(ctx_id.clone(), "called", &mut self.tree),
                        &mut self.tree,
                    )),
                    &mut self.tree,
                ),
                child(
                    CExpr::not(child(
                        field_access(ctx_id.clone(), "has_err", &mut self.tree),
                        &mut self.tree,
                    )),
                    &mut self.tree,
                ),
            ),
            then_body: vec![CStmt::Expr(CExpr::cast(
                CType::Void,
                child(
                    CExpr::call_in(
                        trampoline,
                        vec![
                            ctx_ptr,
                            CExpr::string(String::new()),
                            CExpr::converted(
                                CExpr::int(0, IntKind::U64),
                                CType::Size,
                                &mut self.tree,
                            ),
                        ],
                        &self.tree,
                    ),
                    &mut self.tree,
                ),
            ))],
            else_body: Vec::new(),
        });
        let Some(place) = dest else { return };
        let res_ty = self.lower_type(ret_ty);
        let ok_lit = match ret_mode {
            FmtCbRet::Void => return,
            FmtCbRet::ResultVoid => CExpr::compound(
                res_ty,
                child(
                    CInit::StructFields(vec![(
                        "tag".to_string(),
                        CInit::Expr(CExpr::int(0, IntKind::U8)),
                    )]),
                    &mut self.tree,
                ),
            ),
            FmtCbRet::ResultInt(_) => CExpr::compound(
                res_ty,
                child(
                    CInit::StructFields(vec![
                        ("tag".to_string(), CInit::Expr(CExpr::int(0, IntKind::U8))),
                        (
                            "data".to_string(),
                            CInit::StructFields(vec![(
                                "ok".to_string(),
                                CInit::StructFields(vec![(
                                    "f_0".to_string(),
                                    CInit::Expr(field_access(
                                        ctx_id.clone(),
                                        "written",
                                        &mut self.tree,
                                    )),
                                )]),
                            )]),
                        ),
                    ]),
                    &mut self.tree,
                ),
            ),
        };
        out.push(CStmt::Assign {
            lhs: self.emit_place(f, place),
            rhs: CExpr::ternary(
                child(
                    field_access(ctx_id.clone(), "has_err", &mut self.tree),
                    &mut self.tree,
                ),
                child(
                    field_access(ctx_id, "result", &mut self.tree),
                    &mut self.tree,
                ),
                child(ok_lit, &mut self.tree),
                &self.tree,
            ),
        });
    }

    fn ensure_fmt_writer_cb_trampoline(
        &mut self,
        write_fn: FnId,
        arg_is_str: bool,
        ret_ty: &MirType,
    ) -> (String, String, FmtCbRet) {
        let ret_mode = match ret_ty {
            MirType::Result { ok, .. } if **ok == MirType::Void => FmtCbRet::ResultVoid,
            MirType::Result { ok, .. } => {
                let ik = match ok.as_ref() {
                    MirType::Int(k) => *k,
                    _ => IntKind::Int,
                };
                FmtCbRet::ResultInt(ik)
            }
            _ => FmtCbRet::Void,
        };
        let trampoline_name = format!("denim_rt_fmt_cb_{}", write_fn.0);
        let ctx_ty_name = format!("denim_rt_fmt_cb_ctx_{}", write_fn.0);
        if !self.declared_rt_helpers.insert(trampoline_name.clone()) {
            return (trampoline_name, ctx_ty_name, ret_mode);
        }
        let target_fn = &self.mir.functions[write_fn.0];
        let recv_mir_ty = target_fn.locals[target_fn.params[0].0].ty.clone();
        let recv_c_ty = self.lower_type(&recv_mir_ty);
        let res_c_ty = (ret_mode != FmtCbRet::Void).then(|| self.lower_type(ret_ty));
        let mut ctx_fields = vec![("recv".to_string(), recv_c_ty)];
        if let Some(rc_ty) = &res_c_ty {
            ctx_fields.push(("result".to_string(), rc_ty.clone()));
            if let FmtCbRet::ResultInt(ik) = ret_mode {
                ctx_fields.push(("written".to_string(), CType::Int(ik)));
            }
            ctx_fields.push(("has_err".to_string(), CType::Bool));
            ctx_fields.push(("called".to_string(), CType::Bool));
        }
        let td = CTypedef {
            name: ctx_ty_name.clone(),
            kind: CTypedefKind::Struct(ctx_fields),
        };
        self.tree.declare_typedef(&td);
        self.typedefs.push(td);
        let fn_name = self.fn_c_names[write_fn.0].clone();
        let recv_const_ptr = self.const_ptr_params[write_fn.0]
            .first()
            .copied()
            .unwrap_or(false);
        let arg_const_ptr = self.const_ptr_params[write_fn.0]
            .get(1)
            .copied()
            .unwrap_or(false);
        let slice_c_ty = if arg_is_str {
            self.ensure_str_type();
            CType::Named("denim_rt_str".to_string())
        } else {
            self.lower_type(&MirType::View {
                elem: Box::new(MirType::Int(IntKind::U8)),
            })
        };
        let empty_sentinel =
            (!arg_is_str).then(|| self.ensure_empty_view_sentinel(&MirType::Int(IntKind::U8)));
        let (locals, body) = self.build_fmt_cb_trampoline_body(
            &ctx_ty_name,
            &fn_name,
            recv_const_ptr,
            arg_const_ptr,
            arg_is_str,
            &slice_c_ty,
            empty_sentinel.as_deref(),
            ret_mode,
            res_c_ty,
        );
        let params = vec![
            ("raw".to_string(), CType::VoidPtr),
            ("s".to_string(), CType::ConstCharPtr),
            ("n".to_string(), CType::Size),
        ];
        self.tree.declare_fn(&trampoline_name, &params, CType::Bool);
        self.rt_prototypes.push(CFnProto {
            is_static: true,
            is_inline: false,
            name: trampoline_name.clone(),
            params: params.clone(),
            ret: CType::Bool,
        });
        self.eq_helpers.push(CFn {
            is_static: true,
            is_inline: false,
            name: trampoline_name.clone(),
            params,
            unused_params: Vec::new(),
            ret: CType::Bool,
            locals,
            body,
        });
        (trampoline_name, ctx_ty_name, ret_mode)
    }

    #[allow(clippy::too_many_arguments)]
    fn build_fmt_cb_trampoline_body(
        &mut self,
        ctx_ty_name: &str,
        fn_name: &str,
        recv_const_ptr: bool,
        arg_const_ptr: bool,
        arg_is_str: bool,
        slice_c_ty: &CType,
        empty_sentinel: Option<&str>,
        ret_mode: FmtCbRet,
        res_c_ty: Option<CType>,
    ) -> (Vec<(String, CType)>, Vec<CStmt>) {
        let ctx_ptr_ty = CType::Ptr(child(CType::Named(ctx_ty_name.to_string()), &mut self.tree));
        let mut locals = vec![
            ("ctx".to_string(), ctx_ptr_ty.clone()),
            ("slice".to_string(), slice_c_ty.clone()),
        ];
        let ctx_id = CExpr::ident("ctx", ctx_ptr_ty.clone());
        let slice_id = CExpr::ident("slice", slice_c_ty.clone());
        let recv_field = field_access_ptr(ctx_id.clone(), "recv", &mut self.tree);
        let recv_arg = if recv_const_ptr {
            CExpr::addr_of(child(recv_field, &mut self.tree), &mut self.tree)
        } else {
            recv_field
        };
        let slice_arg = if arg_const_ptr {
            CExpr::addr_of(child(slice_id.clone(), &mut self.tree), &mut self.tree)
        } else {
            slice_id.clone()
        };
        let mut body = vec![CStmt::Assign {
            lhs: ctx_id.clone(),
            rhs: CExpr::cast(
                ctx_ptr_ty.clone(),
                child(CExpr::ident("raw", CType::VoidPtr), &mut self.tree),
            ),
        }];
        let n_u = CExpr::int_cast(
            child(CExpr::ident("n", CType::Size), &mut self.tree),
            IntKind::U64,
        );
        let call_expr = CExpr::call_in(fn_name.to_string(), vec![recv_arg, slice_arg], &self.tree);
        match ret_mode {
            FmtCbRet::Void => {
                body.push(CStmt::Assign {
                    lhs: slice_id,
                    rhs: make_fmt_cb_slice_expr(
                        arg_is_str,
                        slice_c_ty,
                        empty_sentinel,
                        CExpr::ident("s", CType::ConstCharPtr),
                        n_u,
                        &mut self.tree,
                    ),
                });
                body.push(CStmt::Expr(call_expr));
                body.push(CStmt::Return(Some(CExpr::boolean(true))));
            }
            FmtCbRet::ResultVoid => {
                locals.push((
                    "r".to_string(),
                    res_c_ty.clone().unwrap_or(CType::Int(IntKind::U8)),
                ));
                let r_id = CExpr::ident("r", res_c_ty.clone().unwrap_or(CType::Int(IntKind::U8)));
                body.push(CStmt::Assign {
                    lhs: field_access_ptr(ctx_id.clone(), "called", &mut self.tree),
                    rhs: CExpr::boolean(true),
                });
                body.push(CStmt::Assign {
                    lhs: slice_id,
                    rhs: make_fmt_cb_slice_expr(
                        arg_is_str,
                        slice_c_ty,
                        empty_sentinel,
                        CExpr::ident("s", CType::ConstCharPtr),
                        n_u,
                        &mut self.tree,
                    ),
                });
                body.push(CStmt::Assign {
                    lhs: r_id.clone(),
                    rhs: call_expr,
                });
                body.push(CStmt::If {
                    cond: CExpr::cmp(
                        CCmpOp::NotEq,
                        child(
                            field_access(r_id.clone(), "tag", &mut self.tree),
                            &mut self.tree,
                        ),
                        child(CExpr::int(0, IntKind::U8), &mut self.tree),
                    ),
                    then_body: vec![
                        CStmt::Assign {
                            lhs: field_access_ptr(ctx_id.clone(), "result", &mut self.tree),
                            rhs: r_id,
                        },
                        CStmt::Assign {
                            lhs: field_access_ptr(ctx_id, "has_err", &mut self.tree),
                            rhs: CExpr::boolean(true),
                        },
                        CStmt::Return(Some(CExpr::boolean(false))),
                    ],
                    else_body: Vec::new(),
                });
                body.push(CStmt::Return(Some(CExpr::boolean(true))));
            }
            FmtCbRet::ResultInt(ik) => {
                self.build_fmt_cb_result_int_body(
                    &mut locals,
                    &mut body,
                    &ctx_id,
                    slice_id,
                    arg_is_str,
                    slice_c_ty,
                    empty_sentinel,
                    n_u,
                    call_expr,
                    ik,
                    res_c_ty,
                );
            }
        }
        (locals, body)
    }

    #[allow(clippy::too_many_arguments)]
    fn build_fmt_cb_result_int_body(
        &mut self,
        locals: &mut Vec<(String, CType)>,
        body: &mut Vec<CStmt>,
        ctx_id: &CExpr,
        slice_id: CExpr,
        arg_is_str: bool,
        slice_c_ty: &CType,
        empty_sentinel: Option<&str>,
        n_u: CExpr,
        call_expr: CExpr,
        ik: IntKind,
        res_c_ty: Option<CType>,
    ) {
        locals.push((
            "r".to_string(),
            res_c_ty.clone().unwrap_or(CType::Int(IntKind::U8)),
        ));
        locals.push(("off".to_string(), CType::Int(IntKind::U64)));
        locals.push(("rem".to_string(), CType::Int(IntKind::U64)));
        locals.push(("wrote".to_string(), CType::Int(IntKind::Int)));
        let r_id = CExpr::ident("r", res_c_ty.clone().unwrap_or(CType::Int(IntKind::U8)));
        let off_id = CExpr::ident("off", CType::Int(IntKind::U64));
        let rem_id = CExpr::ident("rem", CType::Int(IntKind::U64));
        let wrote_id = CExpr::ident("wrote", CType::Int(IntKind::Int));
        body.push(CStmt::Assign {
            lhs: field_access_ptr(ctx_id.clone(), "called", &mut self.tree),
            rhs: CExpr::boolean(true),
        });
        body.push(CStmt::Assign {
            lhs: off_id.clone(),
            rhs: CExpr::int(0, IntKind::U64),
        });
        let ptr_at_off = CExpr::addr_of(
            child(
                CExpr::index(
                    child(CExpr::ident("s", CType::ConstCharPtr), &mut self.tree),
                    child(off_id.clone(), &mut self.tree),
                    &self.tree,
                ),
                &mut self.tree,
            ),
            &mut self.tree,
        );
        let ok_f0 = field_access(
            field_access(
                field_access(r_id.clone(), "data", &mut self.tree),
                "ok",
                &mut self.tree,
            ),
            "f_0",
            &mut self.tree,
        );
        let loop_cond = CExpr::or(
            child(
                CExpr::cmp(
                    CCmpOp::Lt,
                    child(off_id.clone(), &mut self.tree),
                    child(n_u.clone(), &mut self.tree),
                ),
                &mut self.tree,
            ),
            child(
                CExpr::and(
                    child(
                        CExpr::cmp(
                            CCmpOp::Eq,
                            child(n_u.clone(), &mut self.tree),
                            child(CExpr::int(0, IntKind::U64), &mut self.tree),
                        ),
                        &mut self.tree,
                    ),
                    child(
                        CExpr::cmp(
                            CCmpOp::Eq,
                            child(off_id.clone(), &mut self.tree),
                            child(CExpr::int(0, IntKind::U64), &mut self.tree),
                        ),
                        &mut self.tree,
                    ),
                ),
                &mut self.tree,
            ),
        );
        let loop_body = vec![
            CStmt::Assign {
                lhs: rem_id.clone(),
                rhs: CExpr::wrap_arith(
                    CWrapOp::Sub,
                    IntKind::U64,
                    child(n_u.clone(), &mut self.tree),
                    child(off_id.clone(), &mut self.tree),
                ),
            },
            CStmt::Assign {
                lhs: slice_id,
                rhs: make_fmt_cb_slice_expr(
                    arg_is_str,
                    slice_c_ty,
                    empty_sentinel,
                    ptr_at_off,
                    rem_id,
                    &mut self.tree,
                ),
            },
            CStmt::Assign {
                lhs: r_id.clone(),
                rhs: call_expr,
            },
            CStmt::If {
                cond: CExpr::cmp(
                    CCmpOp::NotEq,
                    child(
                        field_access(r_id.clone(), "tag", &mut self.tree),
                        &mut self.tree,
                    ),
                    child(CExpr::int(0, IntKind::U8), &mut self.tree),
                ),
                then_body: vec![
                    CStmt::Assign {
                        lhs: field_access_ptr(ctx_id.clone(), "result", &mut self.tree),
                        rhs: r_id,
                    },
                    CStmt::Assign {
                        lhs: field_access_ptr(ctx_id.clone(), "has_err", &mut self.tree),
                        rhs: CExpr::boolean(true),
                    },
                    CStmt::Return(Some(CExpr::boolean(false))),
                ],
                else_body: Vec::new(),
            },
            CStmt::If {
                cond: CExpr::cmp(
                    CCmpOp::Eq,
                    child(n_u, &mut self.tree),
                    child(CExpr::int(0, IntKind::U64), &mut self.tree),
                ),
                then_body: vec![CStmt::Return(Some(CExpr::boolean(true)))],
                else_body: Vec::new(),
            },
            CStmt::Assign {
                lhs: wrote_id.clone(),
                rhs: CExpr::int_cast(child(ok_f0.clone(), &mut self.tree), IntKind::Int),
            },
            CStmt::If {
                cond: CExpr::cmp(
                    CCmpOp::LtEq,
                    child(wrote_id.clone(), &mut self.tree),
                    child(CExpr::int(0, IntKind::Int), &mut self.tree),
                ),
                then_body: vec![CStmt::Return(Some(CExpr::boolean(true)))],
                else_body: Vec::new(),
            },
            CStmt::Assign {
                lhs: field_access_ptr(ctx_id.clone(), "written", &mut self.tree),
                rhs: CExpr::wrap_arith(
                    CWrapOp::Add,
                    ik,
                    child(
                        field_access_ptr(ctx_id.clone(), "written", &mut self.tree),
                        &mut self.tree,
                    ),
                    child(ok_f0, &mut self.tree),
                ),
            },
            CStmt::Assign {
                lhs: off_id.clone(),
                rhs: CExpr::wrap_arith(
                    CWrapOp::Add,
                    IntKind::U64,
                    child(off_id, &mut self.tree),
                    child(
                        CExpr::int_cast(child(wrote_id, &mut self.tree), IntKind::U64),
                        &mut self.tree,
                    ),
                ),
            },
        ];
        body.push(CStmt::While {
            cond: loop_cond,
            body: loop_body,
        });
        body.push(CStmt::Return(Some(CExpr::boolean(true))));
    }

    fn alloc_fmt_writer_local(&mut self) -> String {
        let name = format!("denim_fmt_w_{}", self.cur_extra_locals.len());
        self.cur_extra_locals.push((
            name.clone(),
            CType::Named("denim_rt_fmt_writer".to_string()),
        ));
        name
    }

    fn alloc_io_buf_local(&mut self) -> String {
        let name = "denim_io_buf".to_string();
        if !self.cur_extra_locals.iter().any(|(n, _)| n == &name) {
            self.cur_extra_locals
                .push((name.clone(), CType::Named("denim_rt_io_buf".to_string())));
        }
        name
    }

    fn emit_fmt_parts_to_writer(
        &mut self,
        f: &MirFn,
        parts: &[MirPrintPart],
        w_ptr: &CExpr,
        out: &mut Vec<CStmt>,
    ) {
        for part in parts {
            match part {
                MirPrintPart::Literal(lit) => {
                    if !lit.is_empty() {
                        out.push(CStmt::Expr(CExpr::call(
                            "denim_rt_fmt_write_bytes".to_string(),
                            vec![
                                w_ptr.clone(),
                                CExpr::string(lit.clone()),
                                CExpr::converted(
                                    CExpr::int(
                                        i128::try_from(lit.len()).unwrap_or(0),
                                        IntKind::U64,
                                    ),
                                    CType::Size,
                                    &mut self.tree,
                                ),
                            ],
                            CType::Void,
                        )));
                    }
                }
                MirPrintPart::Value {
                    operand,
                    ty,
                    debug_label,
                    spec,
                    format_fn,
                } => {
                    let val_c = self.emit_operand(f, operand);
                    if let Some(label) = debug_label {
                        self.std_helpers.insert(StdRuntimeHelper::FmtCstr);
                        out.push(call_fmt_cstr(w_ptr, &format!("{label} = ")));
                        let dbg_fn = self.ensure_dbg_helper(ty);
                        out.push(CStmt::Expr(CExpr::call_in(
                            dbg_fn,
                            vec![
                                w_ptr.clone(),
                                val_c,
                                CExpr::int(0, IntKind::I32),
                                CExpr::boolean(false),
                            ],
                            &self.tree,
                        )));
                    } else if let Some(fid) = format_fn {
                        self.emit_user_format_value(w_ptr, val_c, ty, *fid, *spec, out);
                    } else if let Some(spec) = spec {
                        self.emit_spec_fmt_value(w_ptr, val_c, ty, *spec, out);
                    } else {
                        self.emit_plain_fmt_value(w_ptr, val_c, ty, out);
                    }
                }
            }
        }
    }

    fn emit_user_format_value(
        &mut self,
        w_ptr: &CExpr,
        val_c: CExpr,
        ty: &MirType,
        fid: denim_sema::FnId,
        spec: Option<FormatSpec>,
        out: &mut Vec<CStmt>,
    ) {
        self.mark_fmt_writer_needed();
        let writer_ty = self.mir.functions[fid.0]
            .params
            .get(1)
            .map(|pid| match &self.mir.functions[fid.0].locals[pid.0].ty {
                MirType::Ptr(inner) => (**inner).clone(),
                other => other.clone(),
            })
            .unwrap_or(MirType::Void);
        let writer_c_ty = self.lower_type(&writer_ty);
        let fn_name = self.fn_c_names[fid.0].clone();
        let pass_by_ptr = self.const_ptr_params[fid.0]
            .first()
            .copied()
            .unwrap_or(false);

        let val_c_ty = self.lower_type(ty);
        let arg_idx = self.cur_extra_locals.len();
        let arg_tmp = format!("denim_fmt_v_{arg_idx}");
        self.cur_extra_locals.push((arg_tmp.clone(), val_c_ty));
        out.push(CStmt::Assign {
            lhs: self.var(arg_tmp.clone()),
            rhs: val_c,
        });
        let arg0 = if pass_by_ptr {
            CExpr::addr_of(child(self.var(arg_tmp), &mut self.tree), &mut self.tree)
        } else {
            self.var(arg_tmp)
        };

        let fw_name = format!("denim_fmt_w_{arg_idx}");
        self.cur_extra_locals.push((fw_name.clone(), writer_c_ty));
        let fw_id = self.var(fw_name);

        let width = spec.and_then(|s| s.width).unwrap_or(0);
        if width == 0 {
            out.push(CStmt::Assign {
                lhs: field_access(fw_id.clone(), "f_ptr", &mut self.tree),
                rhs: CExpr::cast(
                    CType::Int(IntKind::Int),
                    child(w_ptr.clone(), &mut self.tree),
                ),
            });
            out.push(CStmt::Expr(CExpr::call_in(
                fn_name,
                vec![
                    arg0,
                    CExpr::addr_of(child(fw_id, &mut self.tree), &mut self.tree),
                ],
                &self.tree,
            )));
            return;
        }
        let left_align = spec.is_some_and(|s| s.align == FormatAlign::Left);
        self.emit_user_format_padded(w_ptr, arg_idx, arg0, fw_id, fn_name, width, left_align, out);
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_user_format_padded(
        &mut self,
        w_ptr: &CExpr,
        arg_idx: usize,
        arg0: CExpr,
        fw_id: CExpr,
        fn_name: String,
        width: u32,
        left_align: bool,
        out: &mut Vec<CStmt>,
    ) {
        self.std_helpers.insert(StdRuntimeHelper::FmtPadded);
        let mw_name = format!("denim_fmt_mw_{arg_idx}");
        self.cur_extra_locals.push((
            mw_name.clone(),
            CType::Named("denim_rt_fmt_writer".to_string()),
        ));
        let mw_id = self.var(mw_name);
        out.push(CStmt::Assign {
            lhs: mw_id.clone(),
            rhs: CExpr::compound(
                CType::Named("denim_rt_fmt_writer".to_string()),
                child(crate::c_ast::CInit::Zero, &mut self.tree),
            ),
        });
        out.push(CStmt::Assign {
            lhs: field_access(mw_id.clone(), "measure_only", &mut self.tree),
            rhs: CExpr::boolean(true),
        });
        out.push(CStmt::Assign {
            lhs: field_access(mw_id.clone(), "count_chars", &mut self.tree),
            rhs: CExpr::boolean(true),
        });
        out.push(CStmt::Assign {
            lhs: field_access(fw_id.clone(), "f_ptr", &mut self.tree),
            rhs: CExpr::cast(
                CType::Int(IntKind::Int),
                child(
                    CExpr::addr_of(child(mw_id.clone(), &mut self.tree), &mut self.tree),
                    &mut self.tree,
                ),
            ),
        });
        out.push(CStmt::Expr(CExpr::call_in(
            fn_name.clone(),
            vec![
                arg0.clone(),
                CExpr::addr_of(child(fw_id.clone(), &mut self.tree), &mut self.tree),
            ],
            &self.tree,
        )));

        let width_expr = CExpr::cast_to_size(child(
            CExpr::int(i128::from(width), IntKind::U64),
            &mut self.tree,
        ));
        let chars_expr = field_access(mw_id, "char_count", &mut self.tree);
        let pad_cond = CExpr::cmp(
            crate::c_ast::CCmpOp::Gt,
            child(width_expr.clone(), &mut self.tree),
            child(chars_expr.clone(), &mut self.tree),
        );
        let pad_call = CStmt::Expr(CExpr::call(
            "denim_rt_fmt_pad_spaces".to_string(),
            vec![
                w_ptr.clone(),
                CExpr::cast_to_size(child(
                    CExpr::wrap_arith(
                        crate::c_ast::CWrapOp::Sub,
                        IntKind::U64,
                        child(
                            CExpr::int_cast(child(width_expr, &mut self.tree), IntKind::U64),
                            &mut self.tree,
                        ),
                        child(
                            CExpr::int_cast(child(chars_expr, &mut self.tree), IntKind::U64),
                            &mut self.tree,
                        ),
                    ),
                    &mut self.tree,
                )),
            ],
            CType::Void,
        ));
        let lbl_pad = format!("denim_fmt_pad_{arg_idx}");
        let lbl_done = format!("denim_fmt_done_{arg_idx}");
        let emit_pad = |out: &mut Vec<CStmt>| {
            out.push(CStmt::IfGoto {
                cond: pad_cond,
                then_label: lbl_pad.clone(),
                else_label: lbl_done.clone(),
            });
            out.push(CStmt::Label(lbl_pad));
            out.push(pad_call);
            out.push(CStmt::Label(lbl_done));
        };
        let emit_call = |out: &mut Vec<CStmt>| {
            out.push(CStmt::Assign {
                lhs: field_access(fw_id.clone(), "f_ptr", &mut self.tree),
                rhs: CExpr::cast(
                    CType::Int(IntKind::Int),
                    child(w_ptr.clone(), &mut self.tree),
                ),
            });
            out.push(CStmt::Expr(CExpr::call_in(
                fn_name,
                vec![
                    arg0,
                    CExpr::addr_of(child(fw_id, &mut self.tree), &mut self.tree),
                ],
                &self.tree,
            )));
        };
        if left_align {
            emit_call(out);
            emit_pad(out);
        } else {
            emit_pad(out);
            emit_call(out);
        }
    }

    fn emit_plain_fmt_value(
        &mut self,
        w_ptr: &CExpr,
        val_c: CExpr,
        ty: &MirType,
        out: &mut Vec<CStmt>,
    ) {
        match ty {
            MirType::Int(k) => {
                self.mark_fmt_int(*k);
                out.push(call_fmt_int(w_ptr, val_c, *k, &mut self.tree));
            }
            MirType::Float(fk) => {
                self.emit_float_fmt_call(w_ptr, val_c, *fk, None, out);
            }
            MirType::Bool => {
                self.std_helpers.insert(StdRuntimeHelper::FmtBool);
                out.push(CStmt::Expr(CExpr::call(
                    "denim_rt_fmt_bool".to_string(),
                    vec![w_ptr.clone(), val_c],
                    CType::Void,
                )));
            }
            MirType::String => {
                self.ensure_str_type();
                self.std_helpers.insert(StdRuntimeHelper::FmtStr);
                out.push(CStmt::Expr(CExpr::call(
                    "denim_rt_fmt_str".to_string(),
                    vec![w_ptr.clone(), val_c],
                    CType::Void,
                )));
            }
            MirType::Enum(_) => {
                let dbg_fn = self.ensure_dbg_helper(ty);
                out.push(CStmt::Expr(CExpr::call_in(
                    dbg_fn,
                    vec![
                        w_ptr.clone(),
                        val_c,
                        CExpr::int(0, IntKind::I32),
                        CExpr::boolean(false),
                    ],
                    &self.tree,
                )));
            }
            _ => {
                let dbg_fn = self.ensure_dbg_helper(ty);
                out.push(CStmt::Expr(CExpr::call_in(
                    dbg_fn,
                    vec![
                        w_ptr.clone(),
                        val_c,
                        CExpr::int(0, IntKind::I32),
                        CExpr::boolean(false),
                    ],
                    &self.tree,
                )));
            }
        }
    }

    fn emit_spec_fmt_value(
        &mut self,
        w_ptr: &CExpr,
        val_c: CExpr,
        ty: &MirType,
        spec: FormatSpec,
        out: &mut Vec<CStmt>,
    ) {
        let width_c = CExpr::cast_to_size(child(
            CExpr::int(i128::from(spec.width.unwrap_or(0)), IntKind::U64),
            &mut self.tree,
        ));
        let left_c = CExpr::boolean(spec.align == FormatAlign::Left);
        match ty {
            MirType::Int(k) => {
                let val_c = CExpr::read_int(val_c, *k, &mut self.tree);
                let (helper, callee, cast_to) = if k.is_signed() {
                    (
                        StdRuntimeHelper::FmtI64Spec,
                        "denim_rt_fmt_i64_spec",
                        IntKind::I64,
                    )
                } else {
                    (
                        StdRuntimeHelper::FmtU64Spec,
                        "denim_rt_fmt_u64_spec",
                        IntKind::U64,
                    )
                };
                self.std_helpers.insert(helper);
                let (radix, upper) = match spec.radix {
                    FormatRadix::Dec => (10u32, false),
                    FormatRadix::HexLower => (16u32, false),
                    FormatRadix::HexUpper => (16u32, true),
                    FormatRadix::Octal => (8u32, false),
                    FormatRadix::Bin => (2u32, false),
                };
                out.push(CStmt::Expr(CExpr::call_in(
                    callee.to_string(),
                    vec![
                        w_ptr.clone(),
                        CExpr::int_cast(child(val_c, &mut self.tree), cast_to),
                        CExpr::int(i128::from(radix), IntKind::U32),
                        CExpr::boolean(upper),
                        width_c,
                        left_c,
                        CExpr::boolean(spec.zero_pad),
                    ],
                    &self.tree,
                )));
            }
            MirType::Float(fk) => {
                self.emit_float_fmt_call(w_ptr, val_c, *fk, Some(spec), out);
            }
            MirType::String => {
                self.ensure_str_type();
                self.std_helpers.insert(StdRuntimeHelper::FmtStr);
                self.std_helpers.insert(StdRuntimeHelper::FmtPadded);
                self.std_helpers.insert(StdRuntimeHelper::FmtStrPadded);
                out.push(CStmt::Expr(CExpr::call(
                    "denim_rt_fmt_str_padded".to_string(),
                    vec![w_ptr.clone(), val_c, width_c, left_c],
                    CType::Void,
                )));
            }
            MirType::Bool => {
                self.std_helpers.insert(StdRuntimeHelper::FmtBool);
                self.std_helpers.insert(StdRuntimeHelper::FmtPadded);
                self.std_helpers.insert(StdRuntimeHelper::FmtBoolPadded);
                out.push(CStmt::Expr(CExpr::call(
                    "denim_rt_fmt_bool_padded".to_string(),
                    vec![w_ptr.clone(), val_c, width_c, left_c],
                    CType::Void,
                )));
            }
            _ => {
                let padded_fn = self.ensure_fmt_padded_helper(ty);
                out.push(CStmt::Expr(CExpr::call_in(
                    padded_fn,
                    vec![w_ptr.clone(), val_c, width_c, left_c],
                    &self.tree,
                )));
            }
        }
    }

    fn ensure_fmt_padded_helper(&mut self, ty: &MirType) -> String {
        let mangle = self.type_mangle(ty);
        let padded_name = format!("denim_rt_fmt_padded_{mangle}");
        if !self.declared_rt_helpers.insert(padded_name.clone()) {
            return padded_name;
        }
        self.mark_fmt_writer_needed();
        self.std_helpers.insert(StdRuntimeHelper::FmtPadded);
        let dbg_fn = self.ensure_dbg_helper(ty);
        let c_ty = self.lower_type(ty);
        let w_ty = CType::Ptr(child(
            CType::Named("denim_rt_fmt_writer".to_string()),
            &mut self.tree,
        ));
        let emit_name = format!("denim_rt_fmt_emit_{mangle}");
        let emit_params = vec![
            ("w".to_string(), w_ty.clone()),
            (
                "ctx".to_string(),
                CType::ConstPtr(child(CType::Void, &mut self.tree)),
            ),
        ];
        self.tree.declare_fn(&emit_name, &emit_params, CType::Void);
        self.rt_prototypes.push(CFnProto {
            is_static: true,
            is_inline: false,
            name: emit_name.clone(),
            params: emit_params.clone(),
            ret: CType::Void,
        });
        let val_from_ctx = CExpr::deref(
            child(
                CExpr::cast(
                    CType::ConstPtr(child(c_ty.clone(), &mut self.tree)),
                    child(
                        CExpr::ident("ctx", CType::ConstPtr(child(CType::Void, &mut self.tree))),
                        &mut self.tree,
                    ),
                ),
                &mut self.tree,
            ),
            &self.tree,
        );
        self.eq_helpers.push(CFn {
            is_static: true,
            is_inline: false,
            name: emit_name.clone(),
            params: emit_params,
            ret: CType::Void,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body: vec![CStmt::Expr(CExpr::call_in(
                dbg_fn,
                vec![
                    dbg_w(&mut self.tree),
                    val_from_ctx,
                    CExpr::int(0, IntKind::I32),
                    CExpr::boolean(false),
                ],
                &self.tree,
            ))],
        });

        let padded_params = vec![
            ("w".to_string(), w_ty),
            ("v".to_string(), c_ty.clone()),
            ("width".to_string(), CType::Size),
            ("left_align".to_string(), CType::Bool),
        ];
        self.tree
            .declare_fn(&padded_name, &padded_params, CType::Void);
        self.rt_prototypes.push(CFnProto {
            is_static: true,
            is_inline: false,
            name: padded_name.clone(),
            params: padded_params.clone(),
            ret: CType::Void,
        });
        self.eq_helpers.push(CFn {
            is_static: true,
            is_inline: false,
            name: padded_name.clone(),
            params: padded_params,
            ret: CType::Void,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body: vec![CStmt::Expr(CExpr::call(
                "denim_rt_fmt_padded".to_string(),
                vec![
                    dbg_w(&mut self.tree),
                    CExpr::ident("width", CType::Size),
                    CExpr::ident("left_align", CType::Bool),
                    CExpr::fn_value(emit_name, &self.tree),
                    CExpr::addr_of(
                        child(CExpr::ident("v", c_ty.clone()), &mut self.tree),
                        &mut self.tree,
                    ),
                ],
                CType::Void,
            ))],
        });
        padded_name
    }

    /// Generates an on-demand `static void denim_rt_dbg_<mangled>(w, v, indent, one_line)` helper.
    pub(super) fn ensure_dbg_helper(&mut self, ty: &MirType) -> String {
        let fn_name = format!("denim_rt_dbg_{}", self.type_mangle(ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.mark_fmt_writer_needed();
        let c_ty = self.lower_type(ty);
        let w_ty = CType::Ptr(child(
            CType::Named("denim_rt_fmt_writer".to_string()),
            &mut self.tree,
        ));
        let params = vec![
            ("w".to_string(), w_ty),
            ("v".to_string(), c_ty.clone()),
            ("indent".to_string(), CType::CInt),
            ("one_line".to_string(), CType::Bool),
        ];
        // Forward-declare first so recursive types (`ref Node` -> `Option[ref Node]`) compile cleanly.
        self.tree.declare_fn(&fn_name, &params, CType::Void);
        self.rt_prototypes.push(CFnProto {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: params.clone(),
            ret: CType::Void,
        });

        let mut locals = Vec::new();
        let mut unused_params = Vec::new();
        let mut body = Vec::new();
        self.build_dbg_body(
            ty,
            &fn_name,
            &mut locals,
            &mut unused_params,
            &c_ty,
            &mut body,
        );
        self.eq_helpers.push(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params,
            ret: CType::Void,
            locals,
            unused_params,
            body,
        });
        fn_name
    }

    fn emit_float_fmt_call(
        &mut self,
        w_ptr: &CExpr,
        val_c: CExpr,
        fk: FloatKind,
        spec: Option<FormatSpec>,
        out: &mut Vec<CStmt>,
    ) {
        self.needs_string_h = true;
        self.needs_stddef_h = true;
        self.std_helpers.insert(StdRuntimeHelper::FmtFloatBuf);
        let width_c = CExpr::cast_to_size(child(
            CExpr::int(
                i128::from(spec.and_then(|s| s.width).unwrap_or(0)),
                IntKind::U64,
            ),
            &mut self.tree,
        ));
        let left_c = CExpr::boolean(spec.is_some_and(|s| s.align == FormatAlign::Left));
        let zero_c = CExpr::boolean(spec.is_some_and(|s| s.zero_pad));
        if let Some(prec) = spec.and_then(|s| s.precision) {
            self.std_helpers.insert(StdRuntimeHelper::FloatPrintFixed);
            let f64_val = match fk {
                FloatKind::F64 => val_c,
                FloatKind::F32 => {
                    CExpr::cast(CType::Float(FloatKind::F64), child(val_c, &mut self.tree))
                }
            };
            out.push(CStmt::Expr(CExpr::call(
                "denim_rt_fmt_f64_fixed".to_string(),
                vec![
                    w_ptr.clone(),
                    f64_val,
                    CExpr::int(i128::from(prec), IntKind::U32),
                    width_c,
                    left_c,
                    zero_c,
                ],
                CType::Void,
            )));
        } else {
            let (helper, callee) = match fk {
                FloatKind::F64 => (StdRuntimeHelper::FloatPrintF64, "denim_rt_fmt_f64"),
                FloatKind::F32 => (StdRuntimeHelper::FloatPrintF32, "denim_rt_fmt_f32"),
            };
            self.std_helpers.insert(helper);
            out.push(CStmt::Expr(CExpr::call_in(
                callee.to_string(),
                vec![w_ptr.clone(), val_c, width_c, left_c, zero_c],
                &self.tree,
            )));
        }
    }

    fn mark_fmt_int(&mut self, kind: IntKind) {
        if kind.is_signed() {
            self.std_helpers.insert(StdRuntimeHelper::FmtI64);
        } else {
            self.std_helpers.insert(StdRuntimeHelper::FmtU64);
        }
    }

    fn mark_fmt_quoted(&mut self) {
        self.ensure_str_type();
        self.std_helpers.insert(StdRuntimeHelper::FmtQuoted);
    }

    fn build_dbg_body(
        &mut self,
        ty: &MirType,
        self_fn: &str,
        locals: &mut Vec<(String, CType)>,
        unused_params: &mut Vec<String>,
        c_ty: &CType,
        body: &mut Vec<CStmt>,
    ) {
        let w = dbg_w(&mut self.tree);
        let v = CExpr::ident("v", c_ty.clone());
        match ty {
            MirType::Int(k) => {
                self.mark_fmt_int(*k);
                unused_params.extend(["indent".into(), "one_line".into()]);
                body.push(call_fmt_int(&w, v, *k, &mut self.tree));
            }
            MirType::Float(fk) => {
                unused_params.extend(["indent".into(), "one_line".into()]);
                self.emit_float_fmt_call(&w, v, *fk, None, body);
            }
            MirType::Bool => {
                self.std_helpers.insert(StdRuntimeHelper::FmtBool);
                unused_params.extend(["indent".into(), "one_line".into()]);
                body.push(CStmt::Expr(CExpr::call(
                    "denim_rt_fmt_bool".to_string(),
                    vec![w, v],
                    CType::Void,
                )));
            }
            MirType::String => {
                self.mark_fmt_quoted();
                unused_params.extend(["indent".into(), "one_line".into()]);
                body.push(CStmt::Expr(CExpr::call(
                    "denim_rt_fmt_quoted".to_string(),
                    vec![w, v],
                    CType::Void,
                )));
            }
            MirType::Void => {
                self.std_helpers.insert(StdRuntimeHelper::FmtCstr);
                unused_params.extend(["v".into(), "indent".into(), "one_line".into()]);
                body.push(call_fmt_cstr(&w, "()"));
            }
            MirType::Weak { .. } => {
                self.std_helpers.insert(StdRuntimeHelper::FmtCstr);
                unused_params.extend(["v".into(), "indent".into(), "one_line".into()]);
                body.push(call_fmt_cstr(&w, "weak"));
            }
            MirType::Cap(kind) => {
                self.std_helpers.insert(StdRuntimeHelper::FmtCstr);
                unused_params.extend(["v".into(), "indent".into(), "one_line".into()]);
                body.push(call_fmt_cstr(&w, kind.name()));
            }
            MirType::Fn { .. } => {
                self.std_helpers.insert(StdRuntimeHelper::FmtCstr);
                unused_params.extend(["v".into(), "indent".into(), "one_line".into()]);
                let sig = self.format_mir_type_name(ty);
                body.push(call_fmt_cstr(&w, &sig));
            }
            MirType::Ref { inner } => {
                self.std_helpers.insert(StdRuntimeHelper::FmtCstr);
                self.build_dbg_ref_body(&v, inner, body);
            }
            MirType::ViewPtr { inner, .. } => {
                let inner_fn = self.ensure_dbg_helper(inner);
                body.push(CStmt::Expr(CExpr::call_in(
                    inner_fn,
                    vec![
                        w,
                        CExpr::deref(child(v, &mut self.tree), &self.tree),
                        dbg_indent(),
                        dbg_one_line(),
                    ],
                    &self.tree,
                )));
            }
            MirType::Atomic { inner } | MirType::Lock { inner } => {
                let label = if matches!(ty, MirType::Atomic { .. }) {
                    "Atomic("
                } else {
                    "Lock("
                };
                self.build_dbg_sync_body(label, inner, &w, v, body);
            }
            MirType::Struct(sid) => {
                self.build_dbg_struct_body(&v, *sid, self_fn, unused_params, body);
            }
            MirType::Enum(eid) => {
                self.build_dbg_enum_body(&v, *eid, self_fn, unused_params, body);
            }
            MirType::Option(inner) => {
                self.build_dbg_option_body(&v, inner, self_fn, body);
            }
            MirType::Result { ok, err } => {
                self.build_dbg_result_body(&v, ok, err, self_fn, body);
            }
            MirType::Array { len, elem } => {
                self.build_dbg_seq_body(&v, Some(*len), elem, self_fn, locals, unused_params, body);
            }
            MirType::View { elem } | MirType::List { elem } => {
                self.build_dbg_seq_body(&v, None, elem, self_fn, locals, unused_params, body);
            }
            MirType::Ptr(inner) => {
                let inner_fn = self.ensure_dbg_helper(inner);
                body.push(CStmt::Expr(CExpr::call_in(
                    inner_fn,
                    vec![
                        w,
                        CExpr::deref(child(v, &mut self.tree), &self.tree),
                        dbg_indent(),
                        dbg_one_line(),
                    ],
                    &self.tree,
                )));
            }
            MirType::RawPtr(_) | MirType::RawMutPtr(_) => {
                self.std_helpers.insert(StdRuntimeHelper::FmtCstr);
                let label = if matches!(ty, MirType::RawPtr(_)) {
                    "<RawPtr>"
                } else {
                    "<RawMutPtr>"
                };
                body.push(call_fmt_cstr(&w, label));
                unused_params.extend([
                    "v".to_string(),
                    "indent".to_string(),
                    "one_line".to_string(),
                ]);
            }
            MirType::TypeParam { .. } => {
                unused_params.extend([
                    "w".to_string(),
                    "v".to_string(),
                    "indent".to_string(),
                    "one_line".to_string(),
                ]);
            }
        }
    }

    fn build_dbg_sync_body(
        &mut self,
        label: &str,
        inner: &MirType,
        w: &CExpr,
        v: CExpr,
        body: &mut Vec<CStmt>,
    ) {
        self.std_helpers.insert(StdRuntimeHelper::FmtCstr);
        let inner_fn = self.ensure_dbg_helper(inner);
        body.push(call_fmt_cstr(w, label));
        body.push(CStmt::Expr(CExpr::call_in(
            inner_fn,
            vec![
                w.clone(),
                field_access(v, "val", &mut self.tree),
                dbg_indent(),
                dbg_one_line(),
            ],
            &self.tree,
        )));
        body.push(call_fmt_cstr(w, ")"));
    }

    fn build_dbg_ref_body(&mut self, v: &CExpr, inner: &MirType, body: &mut Vec<CStmt>) {
        let w = dbg_w(&mut self.tree);
        let v = v.clone();
        let indent = dbg_indent();
        let one_line = dbg_one_line();
        let inner_fn = self.ensure_dbg_helper(inner);
        body.push(CStmt::If {
            cond: CExpr::cmp(
                CCmpOp::Eq,
                child(v.clone(), &mut self.tree),
                child(CExpr::null(), &mut self.tree),
            ),
            then_body: vec![call_fmt_cstr(&w, "null"), CStmt::Return(None)],
            else_body: Vec::new(),
        });
        body.push(CStmt::If {
            cond: CExpr::cmp(
                CCmpOp::Gt,
                child(indent.clone(), &mut self.tree),
                child(CExpr::int(64, IntKind::I32), &mut self.tree),
            ),
            then_body: vec![call_fmt_cstr(&w, "..."), CStmt::Return(None)],
            else_body: Vec::new(),
        });
        body.push(CStmt::Expr(CExpr::call_in(
            inner_fn,
            vec![
                w,
                field_access_ptr(v, "val", &mut self.tree),
                indent,
                one_line,
            ],
            &self.tree,
        )));
    }

    fn build_dbg_struct_body(
        &mut self,
        v: &CExpr,
        sid: StructId,
        self_fn: &str,
        unused_params: &mut Vec<String>,
        body: &mut Vec<CStmt>,
    ) {
        let w = dbg_w(&mut self.tree);
        let v = v.clone();
        let sdef = &self.mir.structs[sid.0];
        let name = qualify_type_name(sdef.pkg.as_deref(), &sdef.name);
        let fields: Vec<(String, MirType)> = sdef
            .fields
            .iter()
            .map(|f| (f.name.clone(), f.ty.clone()))
            .collect();
        self.std_helpers.insert(StdRuntimeHelper::FmtCstr);
        if fields.is_empty() {
            unused_params.extend(["v".into(), "indent".into(), "one_line".into()]);
            body.push(call_fmt_cstr(&w, &format!("{name}{{}}")));
            return;
        }
        self.std_helpers.insert(StdRuntimeHelper::FmtMeasure);
        self.std_helpers.insert(StdRuntimeHelper::FmtNlIndent);
        body.push(build_80col_guard(self_fn, &v, &mut self.tree));

        let mut single = vec![call_fmt_cstr(&w, &format!("{name}{{"))];
        let mut multi = vec![call_fmt_cstr(&w, &format!("{name}{{"))];
        for (idx, (fname, fty)) in fields.iter().enumerate() {
            let f_fn = self.ensure_dbg_helper(fty);
            let f_val = field_access(v.clone(), &format!("f_{fname}"), &mut self.tree);
            if idx > 0 {
                single.push(call_fmt_cstr(&w, ", "));
            }
            single.push(call_fmt_cstr(&w, &format!("{fname}: ")));
            single.push(CStmt::Expr(CExpr::call_in(
                f_fn.clone(),
                vec![w.clone(), f_val.clone(), dbg_indent(), CExpr::boolean(true)],
                &self.tree,
            )));

            let child_ind = indent_plus_4(&mut self.tree);
            multi.push(call_nl_indent(&w, child_ind.clone()));
            multi.push(call_fmt_cstr(&w, &format!("{fname}: ")));
            multi.push(CStmt::Expr(CExpr::call_in(
                f_fn,
                vec![w.clone(), f_val, child_ind, CExpr::boolean(false)],
                &self.tree,
            )));
            multi.push(call_fmt_cstr(&w, ","));
        }
        single.push(call_fmt_cstr(&w, "}"));
        multi.push(call_nl_indent(&w, dbg_indent()));
        multi.push(call_fmt_cstr(&w, "}"));
        body.push(CStmt::If {
            cond: dbg_one_line(),
            then_body: single,
            else_body: multi,
        });
    }

    fn build_dbg_error_set_body(
        &mut self,
        v: &CExpr,
        eid: EnumId,
        variants: &[(String, Vec<(String, MirType)>)],
        unused_params: &mut Vec<String>,
        body: &mut Vec<CStmt>,
    ) {
        let w = dbg_w(&mut self.tree);
        let v = v.clone();
        let tag_kind = self.enum_tag_kind_of(eid);
        let tag_expr = field_access(v.clone(), "tag", &mut self.tree);
        for (v_idx, (_, vfields)) in variants.iter().enumerate() {
            let mut branch = Vec::new();
            if let Some((fname, fty)) = vfields.first() {
                let f_fn = self.ensure_dbg_helper(fty);
                let v_mem = field_access(
                    field_access(v.clone(), "data", &mut self.tree),
                    &format!("v_{v_idx}"),
                    &mut self.tree,
                );
                let f_val = field_access(v_mem, &format!("f_{fname}"), &mut self.tree);
                branch.push(CStmt::Expr(CExpr::call_in(
                    f_fn,
                    vec![w.clone(), f_val, dbg_indent(), dbg_one_line()],
                    &self.tree,
                )));
            }
            body.push(CStmt::If {
                cond: CExpr::cmp(
                    CCmpOp::Eq,
                    child(tag_expr.clone(), &mut self.tree),
                    child(
                        CExpr::int(i128::try_from(v_idx + 1).unwrap_or(1), tag_kind),
                        &mut self.tree,
                    ),
                ),
                then_body: branch,
                else_body: Vec::new(),
            });
        }
        if variants.iter().all(|(_, fs)| fs.is_empty()) {
            unused_params.extend(["w".into(), "indent".into(), "one_line".into()]);
        }
    }

    fn build_dbg_enum_body(
        &mut self,
        v: &CExpr,
        eid: EnumId,
        self_fn: &str,
        unused_params: &mut Vec<String>,
        body: &mut Vec<CStmt>,
    ) {
        let w = dbg_w(&mut self.tree);
        let v = v.clone();
        let edef = &self.mir.enums[eid.0];
        let is_error_set = edef.is_error_set;
        let ename = qualify_type_name(edef.pkg.as_deref(), &edef.name);
        let tag_kind = self.enum_tag_kind_of(eid);
        let variants: Vec<(String, Vec<(String, MirType)>)> = edef
            .variants
            .iter()
            .map(|vr| {
                (
                    vr.name.clone(),
                    vr.fields
                        .iter()
                        .map(|f| (f.name.clone(), f.ty.clone()))
                        .collect(),
                )
            })
            .collect();
        if is_error_set {
            self.build_dbg_error_set_body(&v, eid, &variants, unused_params, body);
            return;
        }
        self.std_helpers.insert(StdRuntimeHelper::FmtCstr);
        let any_payload = variants.iter().any(|(_, fs)| !fs.is_empty());
        if !any_payload {
            unused_params.extend(["indent".into(), "one_line".into()]);
        } else {
            self.std_helpers.insert(StdRuntimeHelper::FmtMeasure);
            self.std_helpers.insert(StdRuntimeHelper::FmtNlIndent);
            body.push(build_80col_guard(self_fn, &v, &mut self.tree));
        }

        let tag_expr = field_access(v.clone(), "tag", &mut self.tree);
        for (v_idx, (vname, vfields)) in variants.iter().enumerate() {
            let full = format!("{ename}.{vname}");
            let mut branch = Vec::new();
            if vfields.is_empty() {
                branch.push(call_fmt_cstr(&w, &full));
            } else {
                let v_mem = field_access(
                    field_access(v.clone(), "data", &mut self.tree),
                    &format!("v_{v_idx}"),
                    &mut self.tree,
                );
                let mut single = vec![call_fmt_cstr(&w, &format!("{full}("))];
                let mut multi = vec![call_fmt_cstr(&w, &format!("{full}("))];
                for (f_idx, (fname, fty)) in vfields.iter().enumerate() {
                    let f_fn = self.ensure_dbg_helper(fty);
                    let f_val = field_access(v_mem.clone(), &format!("f_{fname}"), &mut self.tree);
                    if f_idx > 0 {
                        single.push(call_fmt_cstr(&w, ", "));
                    }
                    single.push(call_fmt_cstr(&w, &format!("{fname}: ")));
                    single.push(CStmt::Expr(CExpr::call_in(
                        f_fn.clone(),
                        vec![w.clone(), f_val.clone(), dbg_indent(), CExpr::boolean(true)],
                        &self.tree,
                    )));

                    let child_ind = indent_plus_4(&mut self.tree);
                    multi.push(call_nl_indent(&w, child_ind.clone()));
                    multi.push(call_fmt_cstr(&w, &format!("{fname}: ")));
                    multi.push(CStmt::Expr(CExpr::call_in(
                        f_fn,
                        vec![w.clone(), f_val, child_ind, CExpr::boolean(false)],
                        &self.tree,
                    )));
                    multi.push(call_fmt_cstr(&w, ","));
                }
                single.push(call_fmt_cstr(&w, ")"));
                multi.push(call_nl_indent(&w, dbg_indent()));
                multi.push(call_fmt_cstr(&w, ")"));
                branch.push(CStmt::If {
                    cond: dbg_one_line(),
                    then_body: single,
                    else_body: multi,
                });
            }
            branch.push(CStmt::Return(None));
            body.push(CStmt::If {
                cond: CExpr::cmp(
                    CCmpOp::Eq,
                    child(tag_expr.clone(), &mut self.tree),
                    child(
                        CExpr::int(i128::try_from(v_idx + 1).unwrap_or(1), tag_kind),
                        &mut self.tree,
                    ),
                ),
                then_body: branch,
                else_body: Vec::new(),
            });
        }
    }
}
