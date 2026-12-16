//! C11 emission for `{expr}` string formatting and `{expr=}` debug layout.

use denim_mir::{
    EnumId, FormatAlign, FormatKind, FormatRadix, FormatSpec, MirFn, MirPrintPart, MirType, Place,
};
use denim_sema::{FloatKind, IntKind, StructId};

use crate::c_ast::{CCmpOp, CExpr, CFn, CFnProto, CInit, CStmt, CType, StdRuntimeHelper};

use super::fmt_debug_seq::{
    build_80col_guard, call_fmt_cstr, call_fmt_int, call_nl_indent, indent_plus_4,
    qualify_type_name,
};
use super::{Emitter, field_access, field_access_ptr};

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
        let w_id = CExpr::Ident(w_name);
        let buf_data = field_access(CExpr::Ident(buf_name), "data");
        out.push(CStmt::Assign {
            lhs: w_id.clone(),
            rhs: CExpr::Call {
                callee: writer_ctor.to_string(),
                args: vec![buf_data, CExpr::IntLit(1024, IntKind::U64)],
            },
        });
        let w_ptr = CExpr::AddrOf(Box::new(w_id));
        self.emit_fmt_parts_to_writer(f, parts, &w_ptr, out);
        out.push(CStmt::Expr(CExpr::Call {
            callee: "denim_rt_fmt_write_bytes".to_string(),
            args: vec![
                w_ptr.clone(),
                CExpr::StringLit("\n".to_string()),
                CExpr::IntLit(1, IntKind::U64),
            ],
        }));
        out.push(CStmt::Expr(CExpr::Call {
            callee: "denim_rt_fmt_flush".to_string(),
            args: vec![w_ptr],
        }));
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
            lhs: CExpr::Ident(w_var.clone()),
            rhs: CExpr::Call {
                callee: "denim_rt_fmt_writer_fixed".to_string(),
                args: vec![
                    field_access(CExpr::Ident(buf_var.clone()), "data"),
                    CExpr::IntLit(1024, IntKind::U64),
                ],
            },
        });
        let w_ptr = CExpr::AddrOf(Box::new(CExpr::Ident(w_var)));
        self.emit_fmt_parts_to_writer(f, parts, &w_ptr, out);
        out.push(CStmt::TrapFmt {
            file: self.cur_file.clone(),
            line,
            use_call_loc: false,
            check_id,
            fmt_parts: vec![crate::c_ast::CFmtPart::Literal("%s".to_string())],
            args: vec![field_access(CExpr::Ident(buf_var), "data")],
        });
    }

    /// Emits `MirStmt::Assign` whose RHS is `Rvalue::Format` (`String` or `StreamWrite`).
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
            FormatKind::StreamWrite { stream, ret_ty } => {
                self.emit_fmt_stream_assign(f, dest, stream, ret_ty, parts, out);
            }
            FormatKind::BuilderWrite {
                builder,
                fallible,
                ret_ty,
            } => {
                self.emit_fmt_builder_assign(f, dest, builder, *fallible, ret_ty, parts, line, out);
            }
            FormatKind::FmtWriter { writer } => {
                let w_val = self.emit_operand(f, writer);
                let w_ptr = CExpr::Cast {
                    expr: Box::new(field_access_ptr(w_val, "f_ptr")),
                    ty: CType::Ptr(Box::new(CType::Named("denim_rt_fmt_writer".to_string()))),
                };
                self.emit_fmt_parts_to_writer(f, parts, &w_ptr, out);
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
        let w_id = CExpr::Ident(w_name);
        out.push(CStmt::Assign {
            lhs: w_id.clone(),
            rhs: CExpr::Call {
                callee: "denim_rt_fmt_writer_alloc".to_string(),
                args: vec![
                    CExpr::Call {
                        callee: "denim_rt_cur_alloc".to_string(),
                        args: Vec::new(),
                    },
                    CExpr::StringLit(self.cur_file.clone()),
                    CExpr::IntLit(i128::from(line), IntKind::I32),
                ],
            },
        });
        let w_ptr = CExpr::AddrOf(Box::new(w_id));
        self.emit_fmt_parts_to_writer(f, parts, &w_ptr, out);
        let lhs = self.emit_place(f, place);
        out.push(CStmt::Assign {
            lhs,
            rhs: CExpr::Call {
                callee: "denim_rt_fmt_finish_str".to_string(),
                args: vec![w_ptr],
            },
        });
    }

    fn emit_fmt_stream_assign(
        &mut self,
        f: &MirFn,
        dest: Option<&Place>,
        stream: &denim_mir::Operand,
        ret_ty: &MirType,
        parts: &[MirPrintPart],
        out: &mut Vec<CStmt>,
    ) {
        self.needs_fmt_stream = true;
        self.needs_unistd_h = true;
        self.needs_errno_h = true;
        let w_name = self.alloc_fmt_writer_local();
        let buf_name = self.alloc_io_buf_local();
        let w_id = CExpr::Ident(w_name);
        let buf_data = field_access(CExpr::Ident(buf_name), "data");
        let s_expr = self.emit_operand(f, stream);
        out.push(CStmt::Assign {
            lhs: w_id.clone(),
            rhs: CExpr::Call {
                callee: "denim_rt_fmt_writer_stream".to_string(),
                args: vec![
                    field_access(s_expr.clone(), "f_fd"),
                    field_access(s_expr, "f_sim"),
                    buf_data,
                    CExpr::IntLit(1024, IntKind::U64),
                ],
            },
        });
        let w_ptr = CExpr::AddrOf(Box::new(w_id.clone()));
        self.emit_fmt_parts_to_writer(f, parts, &w_ptr, out);
        out.push(CStmt::Expr(CExpr::Call {
            callee: "denim_rt_fmt_flush".to_string(),
            args: vec![w_ptr],
        }));
        let Some(place) = dest else { return };
        let res_ty = self.lower_type(ret_ty);
        let lhs = self.emit_place(f, place);
        let err_expr = field_access(w_id.clone(), "err");
        let ok_lit = CExpr::CompoundLit {
            ty: res_ty.clone(),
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
                            CInit::Expr(field_access(w_id, "written")),
                        )]),
                    )]),
                ),
            ])),
        };
        let err_lit = CExpr::CompoundLit {
            ty: res_ty,
            init: Box::new(CInit::StructFields(vec![
                (
                    "tag".to_string(),
                    CInit::Expr(CExpr::IntLit(1, IntKind::U8)),
                ),
                (
                    "data".to_string(),
                    CInit::StructFields(vec![(
                        "err".to_string(),
                        CInit::StructFields(vec![(
                            "f_0".to_string(),
                            CInit::Expr(CExpr::CompoundLit {
                                ty: self.err_type_of_result(ret_ty),
                                init: Box::new(CInit::StructFields(vec![(
                                    "tag".to_string(),
                                    CInit::Expr(CExpr::IntCast {
                                        expr: Box::new(err_expr.clone()),
                                        to: IntKind::U8,
                                    }),
                                )])),
                            }),
                        )]),
                    )]),
                ),
            ])),
        };
        out.push(CStmt::Assign {
            lhs,
            rhs: CExpr::Ternary {
                cond: Box::new(CExpr::Cmp {
                    op: CCmpOp::Eq,
                    lhs: Box::new(err_expr),
                    rhs: Box::new(CExpr::IntLit(0, IntKind::I32)),
                }),
                then_expr: Box::new(ok_lit),
                else_expr: Box::new(err_lit),
            },
        });
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_fmt_builder_assign(
        &mut self,
        f: &MirFn,
        dest: Option<&Place>,
        builder: &denim_mir::Operand,
        fallible: bool,
        ret_ty: &MirType,
        parts: &[MirPrintPart],
        line: u32,
        out: &mut Vec<CStmt>,
    ) {
        self.needs_fmt_builder = true;
        self.needs_realloc_fn = true;
        self.needs_stddef_h = true;
        self.std_helpers.insert(StdRuntimeHelper::CurAlloc);
        if !fallible {
            self.needs_trap = true;
            self.needs_stdlib_h = true;
        }
        let w_name = self.alloc_fmt_writer_local();
        let w_id = CExpr::Ident(w_name);
        let b_expr = self.emit_operand(f, builder);
        let buf_expr = field_access_ptr(b_expr, "f_buf");
        out.push(CStmt::Assign {
            lhs: w_id.clone(),
            rhs: CExpr::Call {
                callee: "denim_rt_fmt_writer_builder".to_string(),
                args: vec![
                    CExpr::Cast {
                        ty: CType::VoidPtr,
                        expr: Box::new(field_access(buf_expr.clone(), "data")),
                    },
                    CExpr::CastToSize(Box::new(field_access(buf_expr.clone(), "len"))),
                    CExpr::CastToSize(Box::new(field_access(buf_expr.clone(), "cap"))),
                    field_access(buf_expr.clone(), "alloc"),
                    CExpr::BoolLit(fallible),
                    CExpr::StringLit(self.cur_file.clone()),
                    CExpr::IntLit(i128::from(line), IntKind::I32),
                ],
            },
        });
        let w_ptr = CExpr::AddrOf(Box::new(w_id.clone()));
        self.emit_fmt_parts_to_writer(f, parts, &w_ptr, out);
        self.emit_fmt_builder_writeback(f, dest, &buf_expr, &w_id, fallible, ret_ty, out);
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_fmt_builder_writeback(
        &mut self,
        f: &MirFn,
        dest: Option<&Place>,
        buf_expr: &CExpr,
        w_id: &CExpr,
        fallible: bool,
        ret_ty: &MirType,
        out: &mut Vec<CStmt>,
    ) {
        out.push(CStmt::Assign {
            lhs: field_access(buf_expr.clone(), "data"),
            rhs: CExpr::Cast {
                ty: CType::Ptr(Box::new(CType::Int(IntKind::U8))),
                expr: Box::new(field_access(w_id.clone(), "buf")),
            },
        });
        out.push(CStmt::Assign {
            lhs: field_access(buf_expr.clone(), "len"),
            rhs: CExpr::IntCast {
                expr: Box::new(field_access(w_id.clone(), "len")),
                to: IntKind::Int,
            },
        });
        out.push(CStmt::Assign {
            lhs: field_access(buf_expr.clone(), "cap"),
            rhs: CExpr::IntCast {
                expr: Box::new(field_access(w_id.clone(), "cap")),
                to: IntKind::Int,
            },
        });
        out.push(CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::NotEq,
                lhs: Box::new(field_access(w_id.clone(), "buf")),
                rhs: Box::new(CExpr::Ident("NULL".to_string())),
            },
            then_body: vec![CStmt::Assign {
                lhs: field_access(buf_expr.clone(), "alloc"),
                rhs: field_access(w_id.clone(), "alloc"),
            }],
            else_body: Vec::new(),
        });
        if !fallible {
            return;
        }
        let Some(place) = dest else { return };
        let res_ty = self.lower_type(ret_ty);
        let ok_lit = CExpr::CompoundLit {
            ty: res_ty.clone(),
            init: Box::new(CInit::StructFields(vec![(
                "tag".to_string(),
                CInit::Expr(CExpr::IntLit(0, IntKind::U8)),
            )])),
        };
        let err_lit = super::alloc_err_expr(res_ty);
        out.push(CStmt::Assign {
            lhs: self.emit_place(f, place),
            rhs: CExpr::Ternary {
                cond: Box::new(CExpr::Cmp {
                    op: CCmpOp::Eq,
                    lhs: Box::new(field_access(w_id.clone(), "err")),
                    rhs: Box::new(CExpr::IntLit(0, IntKind::I32)),
                }),
                then_expr: Box::new(ok_lit),
                else_expr: Box::new(err_lit),
            },
        });
    }

    fn err_type_of_result(&mut self, ret_ty: &MirType) -> CType {
        match ret_ty {
            MirType::Result { err, .. } => self.lower_type(err),
            _ => CType::Int(IntKind::U8),
        }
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
                        out.push(CStmt::Expr(CExpr::Call {
                            callee: "denim_rt_fmt_write_bytes".to_string(),
                            args: vec![
                                w_ptr.clone(),
                                CExpr::StringLit(lit.clone()),
                                CExpr::IntLit(i128::try_from(lit.len()).unwrap_or(0), IntKind::U64),
                            ],
                        }));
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
                        out.push(CStmt::Expr(CExpr::Call {
                            callee: dbg_fn,
                            args: vec![
                                w_ptr.clone(),
                                val_c,
                                CExpr::IntLit(0, IntKind::I32),
                                CExpr::BoolLit(false),
                            ],
                        }));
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
            lhs: CExpr::Ident(arg_tmp.clone()),
            rhs: val_c,
        });
        let arg0 = if pass_by_ptr {
            CExpr::AddrOf(Box::new(CExpr::Ident(arg_tmp)))
        } else {
            CExpr::Ident(arg_tmp)
        };

        let fw_name = format!("denim_fmt_w_{arg_idx}");
        self.cur_extra_locals.push((fw_name.clone(), writer_c_ty));
        let fw_id = CExpr::Ident(fw_name);

        let width = spec.and_then(|s| s.width).unwrap_or(0);
        if width == 0 {
            out.push(CStmt::Assign {
                lhs: field_access(fw_id.clone(), "f_ptr"),
                rhs: CExpr::Cast {
                    expr: Box::new(w_ptr.clone()),
                    ty: CType::Int(IntKind::Int),
                },
            });
            out.push(CStmt::Expr(CExpr::Call {
                callee: fn_name,
                args: vec![arg0, CExpr::AddrOf(Box::new(fw_id))],
            }));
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
        let mw_id = CExpr::Ident(mw_name);
        out.push(CStmt::Assign {
            lhs: mw_id.clone(),
            rhs: CExpr::CompoundLit {
                ty: CType::Named("denim_rt_fmt_writer".to_string()),
                init: Box::new(crate::c_ast::CInit::Zero),
            },
        });
        out.push(CStmt::Assign {
            lhs: field_access(mw_id.clone(), "measure_only"),
            rhs: CExpr::BoolLit(true),
        });
        out.push(CStmt::Assign {
            lhs: field_access(mw_id.clone(), "count_chars"),
            rhs: CExpr::BoolLit(true),
        });
        out.push(CStmt::Assign {
            lhs: field_access(fw_id.clone(), "f_ptr"),
            rhs: CExpr::Cast {
                expr: Box::new(CExpr::AddrOf(Box::new(mw_id.clone()))),
                ty: CType::Int(IntKind::Int),
            },
        });
        out.push(CStmt::Expr(CExpr::Call {
            callee: fn_name.clone(),
            args: vec![arg0.clone(), CExpr::AddrOf(Box::new(fw_id.clone()))],
        }));

        let width_expr =
            CExpr::CastToSize(Box::new(CExpr::IntLit(i128::from(width), IntKind::U64)));
        let chars_expr = field_access(mw_id, "char_count");
        let pad_cond = CExpr::Cmp {
            op: crate::c_ast::CCmpOp::Gt,
            lhs: Box::new(width_expr.clone()),
            rhs: Box::new(chars_expr.clone()),
        };
        let pad_call = CStmt::Expr(CExpr::Call {
            callee: "denim_rt_fmt_pad_spaces".to_string(),
            args: vec![
                w_ptr.clone(),
                CExpr::CastToSize(Box::new(CExpr::WrapArith {
                    op: crate::c_ast::CWrapOp::Sub,
                    kind: IntKind::U64,
                    lhs: Box::new(CExpr::IntCast {
                        expr: Box::new(width_expr),
                        to: IntKind::U64,
                    }),
                    rhs: Box::new(CExpr::IntCast {
                        expr: Box::new(chars_expr),
                        to: IntKind::U64,
                    }),
                })),
            ],
        });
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
                lhs: field_access(fw_id.clone(), "f_ptr"),
                rhs: CExpr::Cast {
                    expr: Box::new(w_ptr.clone()),
                    ty: CType::Int(IntKind::Int),
                },
            });
            out.push(CStmt::Expr(CExpr::Call {
                callee: fn_name,
                args: vec![arg0, CExpr::AddrOf(Box::new(fw_id))],
            }));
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
                out.push(call_fmt_int(w_ptr, val_c, *k));
            }
            MirType::Float(fk) => {
                self.emit_float_fmt_call(w_ptr, val_c, *fk, None, out);
            }
            MirType::Bool => {
                self.std_helpers.insert(StdRuntimeHelper::FmtBool);
                out.push(CStmt::Expr(CExpr::Call {
                    callee: "denim_rt_fmt_bool".to_string(),
                    args: vec![w_ptr.clone(), val_c],
                }));
            }
            MirType::String => {
                self.ensure_str_type();
                self.std_helpers.insert(StdRuntimeHelper::FmtStr);
                out.push(CStmt::Expr(CExpr::Call {
                    callee: "denim_rt_fmt_str".to_string(),
                    args: vec![w_ptr.clone(), val_c],
                }));
            }
            MirType::Enum(_) => {
                let dbg_fn = self.ensure_dbg_helper(ty);
                out.push(CStmt::Expr(CExpr::Call {
                    callee: dbg_fn,
                    args: vec![
                        w_ptr.clone(),
                        val_c,
                        CExpr::IntLit(0, IntKind::I32),
                        CExpr::BoolLit(false),
                    ],
                }));
            }
            _ => {
                let dbg_fn = self.ensure_dbg_helper(ty);
                out.push(CStmt::Expr(CExpr::Call {
                    callee: dbg_fn,
                    args: vec![
                        w_ptr.clone(),
                        val_c,
                        CExpr::IntLit(0, IntKind::I32),
                        CExpr::BoolLit(false),
                    ],
                }));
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
        let width_c = CExpr::CastToSize(Box::new(CExpr::IntLit(
            i128::from(spec.width.unwrap_or(0)),
            IntKind::U64,
        )));
        let left_c = CExpr::BoolLit(spec.align == FormatAlign::Left);
        match ty {
            MirType::Int(k) => {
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
                    FormatRadix::Bin => (2u32, false),
                };
                out.push(CStmt::Expr(CExpr::Call {
                    callee: callee.to_string(),
                    args: vec![
                        w_ptr.clone(),
                        CExpr::IntCast {
                            expr: Box::new(val_c),
                            to: cast_to,
                        },
                        CExpr::IntLit(i128::from(radix), IntKind::U32),
                        CExpr::BoolLit(upper),
                        width_c,
                        left_c,
                        CExpr::BoolLit(spec.zero_pad),
                    ],
                }));
            }
            MirType::Float(fk) => {
                self.emit_float_fmt_call(w_ptr, val_c, *fk, Some(spec), out);
            }
            MirType::String => {
                self.ensure_str_type();
                self.std_helpers.insert(StdRuntimeHelper::FmtStr);
                self.std_helpers.insert(StdRuntimeHelper::FmtPadded);
                self.std_helpers.insert(StdRuntimeHelper::FmtStrPadded);
                out.push(CStmt::Expr(CExpr::Call {
                    callee: "denim_rt_fmt_str_padded".to_string(),
                    args: vec![w_ptr.clone(), val_c, width_c, left_c],
                }));
            }
            MirType::Bool => {
                self.std_helpers.insert(StdRuntimeHelper::FmtBool);
                self.std_helpers.insert(StdRuntimeHelper::FmtPadded);
                self.std_helpers.insert(StdRuntimeHelper::FmtBoolPadded);
                out.push(CStmt::Expr(CExpr::Call {
                    callee: "denim_rt_fmt_bool_padded".to_string(),
                    args: vec![w_ptr.clone(), val_c, width_c, left_c],
                }));
            }
            _ => {
                let padded_fn = self.ensure_fmt_padded_helper(ty);
                out.push(CStmt::Expr(CExpr::Call {
                    callee: padded_fn,
                    args: vec![w_ptr.clone(), val_c, width_c, left_c],
                }));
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
        let w_ty = CType::Ptr(Box::new(CType::Named("denim_rt_fmt_writer".to_string())));
        let emit_name = format!("denim_rt_fmt_emit_{mangle}");
        let emit_params = vec![
            ("w".to_string(), w_ty.clone()),
            ("ctx".to_string(), CType::ConstPtr(Box::new(CType::Void))),
        ];
        self.rt_prototypes.push(CFnProto {
            is_static: true,
            is_inline: false,
            name: emit_name.clone(),
            params: emit_params.clone(),
            ret: CType::Void,
        });
        let val_from_ctx = CExpr::Deref(Box::new(CExpr::Cast {
            expr: Box::new(CExpr::Ident("ctx".to_string())),
            ty: CType::ConstPtr(Box::new(c_ty.clone())),
        }));
        self.eq_helpers.push(CFn {
            is_static: true,
            is_inline: false,
            name: emit_name.clone(),
            params: emit_params,
            ret: CType::Void,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body: vec![CStmt::Expr(CExpr::Call {
                callee: dbg_fn,
                args: vec![
                    CExpr::Ident("w".to_string()),
                    val_from_ctx,
                    CExpr::IntLit(0, IntKind::I32),
                    CExpr::BoolLit(false),
                ],
            })],
        });

        let padded_params = vec![
            ("w".to_string(), w_ty),
            ("v".to_string(), c_ty),
            ("width".to_string(), CType::Size),
            ("left_align".to_string(), CType::Bool),
        ];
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
            body: vec![CStmt::Expr(CExpr::Call {
                callee: "denim_rt_fmt_padded".to_string(),
                args: vec![
                    CExpr::Ident("w".to_string()),
                    CExpr::Ident("width".to_string()),
                    CExpr::Ident("left_align".to_string()),
                    CExpr::Ident(emit_name),
                    CExpr::AddrOf(Box::new(CExpr::Ident("v".to_string()))),
                ],
            })],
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
        let w_ty = CType::Ptr(Box::new(CType::Named("denim_rt_fmt_writer".to_string())));
        let params = vec![
            ("w".to_string(), w_ty),
            ("v".to_string(), c_ty),
            ("indent".to_string(), CType::CInt),
            ("one_line".to_string(), CType::Bool),
        ];
        // Forward-declare first so recursive types (`ref Node` -> `Option[ref Node]`) compile cleanly.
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
        self.build_dbg_body(ty, &fn_name, &mut locals, &mut unused_params, &mut body);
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
        let width_c = CExpr::CastToSize(Box::new(CExpr::IntLit(
            i128::from(spec.and_then(|s| s.width).unwrap_or(0)),
            IntKind::U64,
        )));
        let left_c = CExpr::BoolLit(spec.is_some_and(|s| s.align == FormatAlign::Left));
        let zero_c = CExpr::BoolLit(spec.is_some_and(|s| s.zero_pad));
        if let Some(prec) = spec.and_then(|s| s.precision) {
            self.std_helpers.insert(StdRuntimeHelper::FloatPrintFixed);
            let f64_val = match fk {
                FloatKind::F64 => val_c,
                FloatKind::F32 => CExpr::Cast {
                    ty: CType::Float(FloatKind::F64),
                    expr: Box::new(val_c),
                },
            };
            out.push(CStmt::Expr(CExpr::Call {
                callee: "denim_rt_fmt_f64_fixed".to_string(),
                args: vec![
                    w_ptr.clone(),
                    f64_val,
                    CExpr::IntLit(i128::from(prec), IntKind::U32),
                    width_c,
                    left_c,
                    zero_c,
                ],
            }));
        } else {
            let (helper, callee) = match fk {
                FloatKind::F64 => (StdRuntimeHelper::FloatPrintF64, "denim_rt_fmt_f64"),
                FloatKind::F32 => (StdRuntimeHelper::FloatPrintF32, "denim_rt_fmt_f32"),
            };
            self.std_helpers.insert(helper);
            out.push(CStmt::Expr(CExpr::Call {
                callee: callee.to_string(),
                args: vec![w_ptr.clone(), val_c, width_c, left_c, zero_c],
            }));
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
        body: &mut Vec<CStmt>,
    ) {
        let w = CExpr::Ident("w".to_string());
        let v = CExpr::Ident("v".to_string());
        match ty {
            MirType::Int(k) => {
                self.mark_fmt_int(*k);
                unused_params.extend(["indent".into(), "one_line".into()]);
                body.push(call_fmt_int(&w, v, *k));
            }
            MirType::Float(fk) => {
                unused_params.extend(["indent".into(), "one_line".into()]);
                self.emit_float_fmt_call(&w, v, *fk, None, body);
            }
            MirType::Bool => {
                self.std_helpers.insert(StdRuntimeHelper::FmtBool);
                unused_params.extend(["indent".into(), "one_line".into()]);
                body.push(CStmt::Expr(CExpr::Call {
                    callee: "denim_rt_fmt_bool".to_string(),
                    args: vec![w, v],
                }));
            }
            MirType::String => {
                self.mark_fmt_quoted();
                unused_params.extend(["indent".into(), "one_line".into()]);
                body.push(CStmt::Expr(CExpr::Call {
                    callee: "denim_rt_fmt_quoted".to_string(),
                    args: vec![w, v],
                }));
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
                self.build_dbg_ref_body(inner, body);
            }
            MirType::ViewPtr { inner, .. } => {
                let inner_fn = self.ensure_dbg_helper(inner);
                body.push(CStmt::Expr(CExpr::Call {
                    callee: inner_fn,
                    args: vec![
                        w,
                        CExpr::Deref(Box::new(v)),
                        CExpr::Ident("indent".to_string()),
                        CExpr::Ident("one_line".to_string()),
                    ],
                }));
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
                self.build_dbg_struct_body(*sid, self_fn, unused_params, body);
            }
            MirType::Enum(eid) => {
                self.build_dbg_enum_body(*eid, self_fn, unused_params, body);
            }
            MirType::Option(inner) => {
                self.build_dbg_option_body(inner, self_fn, body);
            }
            MirType::Result { ok, err } => {
                self.build_dbg_result_body(ok, err, self_fn, body);
            }
            MirType::Array { len, elem } => {
                self.build_dbg_seq_body(Some(*len), elem, self_fn, locals, unused_params, body);
            }
            MirType::View { elem } | MirType::List { elem } => {
                self.build_dbg_seq_body(None, elem, self_fn, locals, unused_params, body);
            }
            MirType::Ptr(inner) => {
                let inner_fn = self.ensure_dbg_helper(inner);
                body.push(CStmt::Expr(CExpr::Call {
                    callee: inner_fn,
                    args: vec![
                        w,
                        CExpr::Deref(Box::new(v)),
                        CExpr::Ident("indent".to_string()),
                        CExpr::Ident("one_line".to_string()),
                    ],
                }));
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
        body.push(CStmt::Expr(CExpr::Call {
            callee: inner_fn,
            args: vec![
                w.clone(),
                field_access(v, "val"),
                CExpr::Ident("indent".to_string()),
                CExpr::Ident("one_line".to_string()),
            ],
        }));
        body.push(call_fmt_cstr(w, ")"));
    }

    fn build_dbg_ref_body(&mut self, inner: &MirType, body: &mut Vec<CStmt>) {
        let w = CExpr::Ident("w".to_string());
        let v = CExpr::Ident("v".to_string());
        let indent = CExpr::Ident("indent".to_string());
        let one_line = CExpr::Ident("one_line".to_string());
        let inner_fn = self.ensure_dbg_helper(inner);
        body.push(CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::Eq,
                lhs: Box::new(v.clone()),
                rhs: Box::new(CExpr::Ident("NULL".to_string())),
            },
            then_body: vec![call_fmt_cstr(&w, "null"), CStmt::Return(None)],
            else_body: Vec::new(),
        });
        body.push(CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::Gt,
                lhs: Box::new(indent.clone()),
                rhs: Box::new(CExpr::IntLit(64, IntKind::I32)),
            },
            then_body: vec![call_fmt_cstr(&w, "..."), CStmt::Return(None)],
            else_body: Vec::new(),
        });
        body.push(CStmt::Expr(CExpr::Call {
            callee: inner_fn,
            args: vec![w, field_access_ptr(v, "val"), indent, one_line],
        }));
    }

    fn build_dbg_struct_body(
        &mut self,
        sid: StructId,
        self_fn: &str,
        unused_params: &mut Vec<String>,
        body: &mut Vec<CStmt>,
    ) {
        let w = CExpr::Ident("w".to_string());
        let v = CExpr::Ident("v".to_string());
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
        body.push(build_80col_guard(self_fn));

        let mut single = vec![call_fmt_cstr(&w, &format!("{name}{{"))];
        let mut multi = vec![call_fmt_cstr(&w, &format!("{name}{{"))];
        for (idx, (fname, fty)) in fields.iter().enumerate() {
            let f_fn = self.ensure_dbg_helper(fty);
            let f_val = field_access(v.clone(), &format!("f_{fname}"));
            if idx > 0 {
                single.push(call_fmt_cstr(&w, ", "));
            }
            single.push(call_fmt_cstr(&w, &format!("{fname}: ")));
            single.push(CStmt::Expr(CExpr::Call {
                callee: f_fn.clone(),
                args: vec![
                    w.clone(),
                    f_val.clone(),
                    CExpr::Ident("indent".to_string()),
                    CExpr::BoolLit(true),
                ],
            }));

            let child_ind = indent_plus_4();
            multi.push(call_nl_indent(&w, child_ind.clone()));
            multi.push(call_fmt_cstr(&w, &format!("{fname}: ")));
            multi.push(CStmt::Expr(CExpr::Call {
                callee: f_fn,
                args: vec![w.clone(), f_val, child_ind, CExpr::BoolLit(false)],
            }));
            multi.push(call_fmt_cstr(&w, ","));
        }
        single.push(call_fmt_cstr(&w, "}"));
        multi.push(call_nl_indent(&w, CExpr::Ident("indent".to_string())));
        multi.push(call_fmt_cstr(&w, "}"));
        body.push(CStmt::If {
            cond: CExpr::Ident("one_line".to_string()),
            then_body: single,
            else_body: multi,
        });
    }

    fn build_dbg_error_set_body(
        &mut self,
        eid: EnumId,
        variants: &[(String, Vec<(String, MirType)>)],
        unused_params: &mut Vec<String>,
        body: &mut Vec<CStmt>,
    ) {
        let w = CExpr::Ident("w".to_string());
        let v = CExpr::Ident("v".to_string());
        let tag_kind = self.enum_tag_kind_of(eid);
        let tag_expr = field_access(v.clone(), "tag");
        for (v_idx, (_, vfields)) in variants.iter().enumerate() {
            let mut branch = Vec::new();
            if let Some((fname, fty)) = vfields.first() {
                let f_fn = self.ensure_dbg_helper(fty);
                let v_mem = field_access(field_access(v.clone(), "data"), &format!("v_{v_idx}"));
                let f_val = field_access(v_mem, &format!("f_{fname}"));
                branch.push(CStmt::Expr(CExpr::Call {
                    callee: f_fn,
                    args: vec![
                        w.clone(),
                        f_val,
                        CExpr::Ident("indent".to_string()),
                        CExpr::Ident("one_line".to_string()),
                    ],
                }));
            }
            body.push(CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::Eq,
                    lhs: Box::new(tag_expr.clone()),
                    rhs: Box::new(CExpr::IntLit(
                        i128::try_from(v_idx + 1).unwrap_or(1),
                        tag_kind,
                    )),
                },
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
        eid: EnumId,
        self_fn: &str,
        unused_params: &mut Vec<String>,
        body: &mut Vec<CStmt>,
    ) {
        let w = CExpr::Ident("w".to_string());
        let v = CExpr::Ident("v".to_string());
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
            self.build_dbg_error_set_body(eid, &variants, unused_params, body);
            return;
        }
        self.std_helpers.insert(StdRuntimeHelper::FmtCstr);
        let any_payload = variants.iter().any(|(_, fs)| !fs.is_empty());
        if !any_payload {
            unused_params.extend(["indent".into(), "one_line".into()]);
        } else {
            self.std_helpers.insert(StdRuntimeHelper::FmtMeasure);
            self.std_helpers.insert(StdRuntimeHelper::FmtNlIndent);
            body.push(build_80col_guard(self_fn));
        }

        let tag_expr = field_access(v.clone(), "tag");
        for (v_idx, (vname, vfields)) in variants.iter().enumerate() {
            let full = format!("{ename}.{vname}");
            let mut branch = Vec::new();
            if vfields.is_empty() {
                branch.push(call_fmt_cstr(&w, &full));
            } else {
                let v_mem = field_access(field_access(v.clone(), "data"), &format!("v_{v_idx}"));
                let mut single = vec![call_fmt_cstr(&w, &format!("{full}("))];
                let mut multi = vec![call_fmt_cstr(&w, &format!("{full}("))];
                for (f_idx, (fname, fty)) in vfields.iter().enumerate() {
                    let f_fn = self.ensure_dbg_helper(fty);
                    let f_val = field_access(v_mem.clone(), &format!("f_{fname}"));
                    if f_idx > 0 {
                        single.push(call_fmt_cstr(&w, ", "));
                    }
                    single.push(call_fmt_cstr(&w, &format!("{fname}: ")));
                    single.push(CStmt::Expr(CExpr::Call {
                        callee: f_fn.clone(),
                        args: vec![
                            w.clone(),
                            f_val.clone(),
                            CExpr::Ident("indent".to_string()),
                            CExpr::BoolLit(true),
                        ],
                    }));

                    let child_ind = indent_plus_4();
                    multi.push(call_nl_indent(&w, child_ind.clone()));
                    multi.push(call_fmt_cstr(&w, &format!("{fname}: ")));
                    multi.push(CStmt::Expr(CExpr::Call {
                        callee: f_fn,
                        args: vec![w.clone(), f_val, child_ind, CExpr::BoolLit(false)],
                    }));
                    multi.push(call_fmt_cstr(&w, ","));
                }
                single.push(call_fmt_cstr(&w, ")"));
                multi.push(call_nl_indent(&w, CExpr::Ident("indent".to_string())));
                multi.push(call_fmt_cstr(&w, ")"));
                branch.push(CStmt::If {
                    cond: CExpr::Ident("one_line".to_string()),
                    then_body: single,
                    else_body: multi,
                });
            }
            branch.push(CStmt::Return(None));
            body.push(CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::Eq,
                    lhs: Box::new(tag_expr.clone()),
                    rhs: Box::new(CExpr::IntLit(
                        i128::try_from(v_idx + 1).unwrap_or(1),
                        tag_kind,
                    )),
                },
                then_body: branch,
                else_body: Vec::new(),
            });
        }
    }
}
