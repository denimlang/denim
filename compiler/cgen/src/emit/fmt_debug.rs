//! C11 emission for `{expr}` string formatting and `{expr=}` debug layout (`LEX-12`).

use proto_mir::{EnumId, FormatKind, MirFn, MirPrintPart, MirType, Place};
use proto_sema::{IntKind, StructId};

use crate::c_ast::{
    CCmpOp, CExpr, CFn, CFnProto, CInit, CStmt, CType, CWrapOp, StdRuntimeHelper,
};

use super::types::OptionLayout;
use super::{Emitter, field_access, field_access_ptr};

impl Emitter<'_> {
    /// Marks runtime headers needed when `proto_rt_fmt_writer` is emitted.
    pub(super) fn mark_fmt_writer_needed(&mut self) {
        self.needs_fmt_writer = true;
        self.needs_stdio_h = true;
        self.needs_inttypes_h = true;
        self.needs_string_h = true;
        self.needs_stddef_h = true;
        self.ensure_str_type();
    }

    /// Returns `true` if `print(...)` needs `proto_rt_fmt_writer` (debug `{expr=}` or enum `{e}`).
    pub(super) fn print_needs_fmt_writer(parts: &[MirPrintPart]) -> bool {
        parts.iter().any(|p| match p {
            MirPrintPart::Literal(_) => false,
            MirPrintPart::Value {
                ty, debug_label, ..
            } => debug_label.is_some() || matches!(ty, MirType::Enum(_)),
        })
    }

    /// Emits `MirStmt::Print` using `proto_rt_fmt_writer` writing directly to `stdout` (no alloc).
    pub(super) fn emit_fmt_print(&mut self, f: &MirFn, parts: &[MirPrintPart], out: &mut Vec<CStmt>) {
        self.mark_fmt_writer_needed();
        self.std_helpers.insert(StdRuntimeHelper::FmtStdout);
        self.std_helpers.insert(StdRuntimeHelper::FmtCstr);
        let w_name = self.alloc_fmt_writer_local();
        let w_id = CExpr::Ident(w_name);
        out.push(CStmt::Assign {
            lhs: w_id.clone(),
            rhs: CExpr::Call {
                callee: "proto_rt_fmt_writer_stdout".to_string(),
                args: Vec::new(),
            },
        });
        let w_ptr = CExpr::AddrOf(Box::new(w_id));
        self.emit_fmt_parts_to_writer(f, parts, &w_ptr, out);
        out.push(call_fmt_cstr(&w_ptr, "\n"));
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
        self.needs_realloc_fn = true;
        self.needs_trap = true;
        self.needs_stdlib_h = true;
        self.mark_cap_context_needed();
        let w_name = self.alloc_fmt_writer_local();
        let w_id = CExpr::Ident(w_name);
        out.push(CStmt::Assign {
            lhs: w_id.clone(),
            rhs: CExpr::Call {
                callee: "proto_rt_fmt_writer_alloc".to_string(),
                args: vec![
                    CExpr::Call {
                        callee: "proto_rt_cur_alloc".to_string(),
                        args: Vec::new(),
                    },
                    CExpr::StringLit(self.mir.file_name.clone()),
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
                callee: "proto_rt_fmt_finish_str".to_string(),
                args: vec![w_ptr],
            },
        });
    }

    fn emit_fmt_stream_assign(
        &mut self,
        f: &MirFn,
        dest: Option<&Place>,
        stream: &proto_mir::Operand,
        ret_ty: &MirType,
        parts: &[MirPrintPart],
        out: &mut Vec<CStmt>,
    ) {
        self.needs_fmt_stream = true;
        let w_name = self.alloc_fmt_writer_local();
        let w_id = CExpr::Ident(w_name);
        let s_expr = self.emit_operand(f, stream);
        out.push(CStmt::Assign {
            lhs: w_id.clone(),
            rhs: CExpr::Call {
                callee: "proto_rt_fmt_writer_stream".to_string(),
                args: vec![field_access(s_expr, "f_fd")],
            },
        });
        let w_ptr = CExpr::AddrOf(Box::new(w_id.clone()));
        self.emit_fmt_parts_to_writer(f, parts, &w_ptr, out);
        let Some(place) = dest else { return };
        let res_ty = self.lower_type(ret_ty);
        let lhs = self.emit_place(f, place);
        let err_expr = field_access(w_id.clone(), "err");
        let ok_lit = CExpr::CompoundLit {
            ty: res_ty.clone(),
            init: Box::new(CInit::StructFields(vec![
                ("tag".to_string(), CInit::Expr(CExpr::IntLit(0, IntKind::U8))),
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
                ("tag".to_string(), CInit::Expr(CExpr::IntLit(1, IntKind::U8))),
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

    fn err_type_of_result(&mut self, ret_ty: &MirType) -> CType {
        match ret_ty {
            MirType::Result { err, .. } => self.lower_type(err),
            _ => CType::Int(IntKind::U8),
        }
    }

    fn alloc_fmt_writer_local(&mut self) -> String {
        let name = format!("proto_fmt_w_{}", self.cur_extra_locals.len());
        self.cur_extra_locals
            .push((name.clone(), CType::Named("proto_rt_fmt_writer".to_string())));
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
                            callee: "proto_rt_fmt_write_bytes".to_string(),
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
                    } else {
                        self.emit_plain_fmt_value(w_ptr, val_c, ty, out);
                    }
                }
            }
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
            MirType::Bool => {
                self.std_helpers.insert(StdRuntimeHelper::FmtBool);
                out.push(CStmt::Expr(CExpr::Call {
                    callee: "proto_rt_fmt_bool".to_string(),
                    args: vec![w_ptr.clone(), val_c],
                }));
            }
            MirType::String => {
                self.std_helpers.insert(StdRuntimeHelper::FmtStr);
                out.push(CStmt::Expr(CExpr::Call {
                    callee: "proto_rt_fmt_str".to_string(),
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

    /// Generates an on-demand `static void proto_rt_dbg_<mangled>(w, v, indent, one_line)` helper.
    pub(super) fn ensure_dbg_helper(&mut self, ty: &MirType) -> String {
        let fn_name = format!("proto_rt_dbg_{}", self.type_mangle(ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.mark_fmt_writer_needed();
        let c_ty = self.lower_type(ty);
        let w_ty = CType::Ptr(Box::new(CType::Named("proto_rt_fmt_writer".to_string())));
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
        self.build_dbg_body(
            ty,
            &fn_name,
            &mut locals,
            &mut unused_params,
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

    fn mark_fmt_int(&mut self, kind: IntKind) {
        if kind.is_signed() {
            self.std_helpers.insert(StdRuntimeHelper::FmtI64);
        } else {
            self.std_helpers.insert(StdRuntimeHelper::FmtU64);
        }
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
            MirType::Bool => {
                self.std_helpers.insert(StdRuntimeHelper::FmtBool);
                unused_params.extend(["indent".into(), "one_line".into()]);
                body.push(CStmt::Expr(CExpr::Call {
                    callee: "proto_rt_fmt_bool".to_string(),
                    args: vec![w, v],
                }));
            }
            MirType::String => {
                self.std_helpers.insert(StdRuntimeHelper::FmtQuoted);
                unused_params.extend(["indent".into(), "one_line".into()]);
                body.push(CStmt::Expr(CExpr::Call {
                    callee: "proto_rt_fmt_quoted".to_string(),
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
            MirType::Atomic { inner } | MirType::Lock { inner } => {
                self.std_helpers.insert(StdRuntimeHelper::FmtCstr);
                let label = if matches!(ty, MirType::Atomic { .. }) {
                    "Atomic("
                } else {
                    "Lock("
                };
                let inner_fn = self.ensure_dbg_helper(inner);
                body.push(call_fmt_cstr(&w, label));
                body.push(CStmt::Expr(CExpr::Call {
                    callee: inner_fn,
                    args: vec![
                        w.clone(),
                        field_access(v, "val"),
                        CExpr::Ident("indent".to_string()),
                        CExpr::Ident("one_line".to_string()),
                    ],
                }));
                body.push(call_fmt_cstr(&w, ")"));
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
        }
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

    fn build_dbg_option_body(&mut self, inner: &MirType, self_fn: &str, body: &mut Vec<CStmt>) {
        let w = CExpr::Ident("w".to_string());
        let v = CExpr::Ident("v".to_string());
        let inner_fn = self.ensure_dbg_helper(inner);
        let (is_some_cond, inner_val) = match self.option_layout(inner) {
            OptionLayout::NullPtr => (
                CExpr::Cmp {
                    op: CCmpOp::NotEq,
                    lhs: Box::new(v.clone()),
                    rhs: Box::new(CExpr::Ident("NULL".to_string())),
                },
                v,
            ),
            OptionLayout::NullView => (
                CExpr::Cmp {
                    op: CCmpOp::NotEq,
                    lhs: Box::new(field_access(v.clone(), "data")),
                    rhs: Box::new(CExpr::Ident("NULL".to_string())),
                },
                v,
            ),
            OptionLayout::NullFn => (
                CExpr::Cmp {
                    op: CCmpOp::NotEq,
                    lhs: Box::new(field_access(v.clone(), "fn")),
                    rhs: Box::new(CExpr::Ident("NULL".to_string())),
                },
                v,
            ),
            OptionLayout::EnumNiche(eid) => {
                let tag_kind = self.enum_tag_kind_of(eid);
                (
                    CExpr::Cmp {
                        op: CCmpOp::NotEq,
                        lhs: Box::new(field_access(v.clone(), "tag")),
                        rhs: Box::new(CExpr::IntLit(0, tag_kind)),
                    },
                    v,
                )
            }
            OptionLayout::Tagged => (
                CExpr::Cmp {
                    op: CCmpOp::Eq,
                    lhs: Box::new(field_access(v.clone(), "tag")),
                    rhs: Box::new(CExpr::IntLit(1, IntKind::U8)),
                },
                field_access(field_access(field_access(v, "data"), "some"), "f_0"),
            ),
        };
        self.std_helpers.insert(StdRuntimeHelper::FmtCstr);
        self.std_helpers.insert(StdRuntimeHelper::FmtMeasure);
        self.std_helpers.insert(StdRuntimeHelper::FmtNlIndent);
        let mut some_body = vec![build_80col_guard(self_fn)];
        emit_wrapped_value_body(&w, "Some(", &inner_fn, inner_val, &mut some_body);
        body.push(CStmt::If {
            cond: is_some_cond,
            then_body: some_body,
            else_body: vec![call_fmt_cstr(&w, "None")],
        });
    }

    fn build_dbg_result_body(
        &mut self,
        ok: &MirType,
        err: &MirType,
        self_fn: &str,
        body: &mut Vec<CStmt>,
    ) {
        let w = CExpr::Ident("w".to_string());
        let v = CExpr::Ident("v".to_string());
        let tag = field_access(v.clone(), "tag");
        let data = field_access(v, "data");

        self.std_helpers.insert(StdRuntimeHelper::FmtCstr);
        let mut ok_body = Vec::new();
        if *ok == MirType::Void {
            ok_body.push(call_fmt_cstr(&w, "Ok()"));
        } else {
            self.std_helpers.insert(StdRuntimeHelper::FmtMeasure);
            self.std_helpers.insert(StdRuntimeHelper::FmtNlIndent);
            let ok_fn = self.ensure_dbg_helper(ok);
            let ok_val = field_access(field_access(data.clone(), "ok"), "f_0");
            ok_body.push(build_80col_guard(self_fn));
            emit_wrapped_value_body(&w, "Ok(", &ok_fn, ok_val, &mut ok_body);
        }

        let mut err_body = Vec::new();
        if *err == MirType::Void {
            err_body.push(call_fmt_cstr(&w, "Err()"));
        } else {
            self.std_helpers.insert(StdRuntimeHelper::FmtMeasure);
            self.std_helpers.insert(StdRuntimeHelper::FmtNlIndent);
            let err_fn = self.ensure_dbg_helper(err);
            let err_val = field_access(field_access(data, "err"), "f_0");
            err_body.push(build_80col_guard(self_fn));
            emit_wrapped_value_body(&w, "Err(", &err_fn, err_val, &mut err_body);
        }

        body.push(CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::Eq,
                lhs: Box::new(tag),
                rhs: Box::new(CExpr::IntLit(0, IntKind::U8)),
            },
            then_body: ok_body,
            else_body: err_body,
        });
    }

    fn build_dbg_seq_body(
        &mut self,
        fixed_len: Option<usize>,
        elem: &MirType,
        self_fn: &str,
        locals: &mut Vec<(String, CType)>,
        unused_params: &mut Vec<String>,
        body: &mut Vec<CStmt>,
    ) {
        let w = CExpr::Ident("w".to_string());
        let v = CExpr::Ident("v".to_string());
        self.std_helpers.insert(StdRuntimeHelper::FmtCstr);
        if fixed_len == Some(0) {
            unused_params.extend(["v".into(), "indent".into(), "one_line".into()]);
            body.push(call_fmt_cstr(&w, "[]"));
            return;
        }
        self.std_helpers.insert(StdRuntimeHelper::FmtMeasure);
        self.std_helpers.insert(StdRuntimeHelper::FmtNlIndent);
        self.std_helpers.insert(StdRuntimeHelper::FmtI64);
        let elem_fn = self.ensure_dbg_helper(elem);
        let len_expr = match fixed_len {
            Some(n) => CExpr::IntLit(i128::try_from(n).unwrap_or(0), IntKind::Int),
            None => field_access(v.clone(), "len"),
        };
        locals.push(("n".to_string(), CType::Int(IntKind::Int)));
        locals.push(("show".to_string(), CType::Int(IntKind::Int)));
        locals.push(("i".to_string(), CType::Int(IntKind::Int)));
        let n_id = CExpr::Ident("n".to_string());
        let show_id = CExpr::Ident("show".to_string());
        let i_id = CExpr::Ident("i".to_string());

        body.push(CStmt::Assign {
            lhs: n_id.clone(),
            rhs: len_expr,
        });
        body.push(CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::LtEq,
                lhs: Box::new(n_id.clone()),
                rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
            },
            then_body: vec![call_fmt_cstr(&w, "[]"), CStmt::Return(None)],
            else_body: Vec::new(),
        });
        body.push(build_80col_guard(self_fn));
        body.push(CStmt::Assign {
            lhs: show_id.clone(),
            rhs: CExpr::Ternary {
                cond: Box::new(CExpr::Cmp {
                    op: CCmpOp::Gt,
                    lhs: Box::new(n_id.clone()),
                    rhs: Box::new(CExpr::IntLit(20, IntKind::Int)),
                }),
                then_expr: Box::new(CExpr::IntLit(20, IntKind::Int)),
                else_expr: Box::new(n_id.clone()),
            },
        });

        let is_scalar = self.is_packable_scalar_type(elem);
        if is_scalar {
            locals.push(("first_on_line".to_string(), CType::Bool));
        }
        let elem_expr = CExpr::Index {
            arr: Box::new(field_access(v, "data")),
            index: Box::new(i_id.clone()),
        };
        body.push(call_fmt_cstr(&w, "["));
        if is_scalar {
            body.push(CStmt::If {
                cond: CExpr::BoolNot(Box::new(CExpr::Ident("one_line".to_string()))),
                then_body: vec![
                    call_nl_indent(&w, indent_plus_4()),
                    CStmt::Assign {
                        lhs: CExpr::Ident("first_on_line".to_string()),
                        rhs: CExpr::BoolLit(true),
                    },
                ],
                else_body: Vec::new(),
            });
        }
        body.push(CStmt::Assign {
            lhs: i_id.clone(),
            rhs: CExpr::IntLit(0, IntKind::Int),
        });
        let loop_body = if is_scalar {
            build_dbg_packed_seq_loop_body(&w, &elem_fn, &elem_expr, &i_id)
        } else {
            build_dbg_seq_loop_body(&w, &elem_fn, &elem_expr, &i_id)
        };
        body.push(CStmt::While {
            cond: CExpr::Cmp {
                op: CCmpOp::Lt,
                lhs: Box::new(i_id),
                rhs: Box::new(show_id.clone()),
            },
            body: loop_body,
        });
        emit_dbg_seq_tail(&w, &n_id, &show_id, body);
    }

    fn is_packable_scalar_type(&self, ty: &MirType) -> bool {
        match ty {
            MirType::Int(_) | MirType::Bool => true,
            MirType::Enum(eid) => self.mir.enums[eid.0]
                .variants
                .iter()
                .all(|v| v.fields.is_empty()),
            _ => false,
        }
    }

    fn format_mir_type_name(&self, ty: &MirType) -> String {
        match ty {
            MirType::Int(k) => k.name().to_string(),
            MirType::Bool => "bool".to_string(),
            MirType::String => "string".to_string(),
            MirType::Void => "void".to_string(),
            MirType::Cap(k) => k.name().to_string(),
            MirType::Array { len, elem } => format!("[{len}]{}", self.format_mir_type_name(elem)),
            MirType::View { elem } => format!("[]{}", self.format_mir_type_name(elem)),
            MirType::List { elem } => format!("[..]{}", self.format_mir_type_name(elem)),
            MirType::Ref { inner } => format!("ref {}", self.format_mir_type_name(inner)),
            MirType::Weak { inner } => format!("weak {}", self.format_mir_type_name(inner)),
            MirType::Atomic { inner } => format!("Atomic[{}]", self.format_mir_type_name(inner)),
            MirType::Lock { inner } => format!("Lock[{}]", self.format_mir_type_name(inner)),
            MirType::Option(inner) => format!("Option[{}]", self.format_mir_type_name(inner)),
            MirType::Result { ok, err } => format!(
                "Result[{}, {}]",
                self.format_mir_type_name(ok),
                self.format_mir_type_name(err)
            ),
            MirType::Struct(sid) => {
                let s = &self.mir.structs[sid.0];
                qualify_type_name(s.pkg.as_deref(), &s.name)
            }
            MirType::Enum(eid) => {
                let e = &self.mir.enums[eid.0];
                qualify_type_name(e.pkg.as_deref(), &e.name)
            }
            MirType::Ptr(inner) => self.format_mir_type_name(inner),
            MirType::Fn {
                is_mut,
                params,
                ret,
            } => {
                let prefix = if *is_mut { "mut fn(" } else { "fn(" };
                let p_strs: Vec<String> = params
                    .iter()
                    .map(|p| {
                        let m = match p.mode {
                            proto_sema::ParamMode::Read => "",
                            proto_sema::ParamMode::Mut => "mut ",
                            proto_sema::ParamMode::Own => "own ",
                        };
                        format!("{m}{}", self.format_mir_type_name(&p.ty))
                    })
                    .collect();
                if **ret == MirType::Void {
                    format!("{prefix}{})", p_strs.join(", "))
                } else {
                    format!(
                        "{prefix}{}) -> {}",
                        p_strs.join(", "),
                        self.format_mir_type_name(ret)
                    )
                }
            }
        }
    }
}

fn qualify_type_name(pkg: Option<&str>, name: &str) -> String {
    match pkg {
        Some(p) => {
            let short = p.strip_prefix("std_").unwrap_or(p);
            format!("{short}.{name}")
        }
        None => name.to_string(),
    }
}

fn call_fmt_cstr(w_ptr: &CExpr, s: &str) -> CStmt {
    CStmt::Expr(CExpr::Call {
        callee: "proto_rt_fmt_cstr".to_string(),
        args: vec![w_ptr.clone(), CExpr::StringLit(s.to_string())],
    })
}

fn call_fmt_int(w_ptr: &CExpr, val_c: CExpr, kind: IntKind) -> CStmt {
    if kind.is_signed() {
        CStmt::Expr(CExpr::Call {
            callee: "proto_rt_fmt_i64".to_string(),
            args: vec![
                w_ptr.clone(),
                CExpr::IntCast {
                    expr: Box::new(val_c),
                    to: IntKind::I64,
                },
            ],
        })
    } else {
        CStmt::Expr(CExpr::Call {
            callee: "proto_rt_fmt_u64".to_string(),
            args: vec![
                w_ptr.clone(),
                CExpr::IntCast {
                    expr: Box::new(val_c),
                    to: IntKind::U64,
                },
            ],
        })
    }
}

fn call_nl_indent(w_ptr: &CExpr, indent: CExpr) -> CStmt {
    CStmt::Expr(CExpr::Call {
        callee: "proto_rt_fmt_nl_indent".to_string(),
        args: vec![w_ptr.clone(), indent],
    })
}

fn indent_plus_4() -> CExpr {
    CExpr::WrapArith {
        op: CWrapOp::Add,
        kind: IntKind::I32,
        lhs: Box::new(CExpr::Ident("indent".to_string())),
        rhs: Box::new(CExpr::IntLit(4, IntKind::I32)),
    }
}

/// Emits the automatic 80-column check: when `!one_line`, measures single-line width
/// and delegates to `one_line = true` if it fits in 80 columns.
fn build_80col_guard(self_fn: &str) -> CStmt {
    let m_id = CExpr::Ident("m".to_string());
    CStmt::If {
        cond: CExpr::BoolNot(Box::new(CExpr::Ident("one_line".to_string()))),
        then_body: vec![
            CStmt::VarDecl {
                name: "m".to_string(),
                ty: CType::Named("proto_rt_fmt_writer".to_string()),
                init: CInit::Expr(CExpr::Call {
                    callee: "proto_rt_fmt_writer_measure".to_string(),
                    args: vec![field_access_ptr(CExpr::Ident("w".to_string()), "col")],
                }),
            },
            CStmt::Expr(CExpr::Call {
                callee: self_fn.to_string(),
                args: vec![
                    CExpr::AddrOf(Box::new(m_id.clone())),
                    CExpr::Ident("v".to_string()),
                    CExpr::Ident("indent".to_string()),
                    CExpr::BoolLit(true),
                ],
            }),
            CStmt::If {
                cond: CExpr::BoolNot(Box::new(field_access(m_id, "overflow"))),
                then_body: vec![
                    CStmt::Expr(CExpr::Call {
                        callee: self_fn.to_string(),
                        args: vec![
                            CExpr::Ident("w".to_string()),
                            CExpr::Ident("v".to_string()),
                            CExpr::Ident("indent".to_string()),
                            CExpr::BoolLit(true),
                        ],
                    }),
                    CStmt::Return(None),
                ],
                else_body: Vec::new(),
            },
        ],
        else_body: Vec::new(),
    }
}

fn emit_wrapped_value_body(
    w: &CExpr,
    prefix: &str,
    inner_fn: &str,
    inner_val: CExpr,
    out: &mut Vec<CStmt>,
) {
    let child_ind = indent_plus_4();
    let single = vec![
        call_fmt_cstr(w, prefix),
        CStmt::Expr(CExpr::Call {
            callee: inner_fn.to_string(),
            args: vec![
                w.clone(),
                inner_val.clone(),
                CExpr::Ident("indent".to_string()),
                CExpr::BoolLit(true),
            ],
        }),
        call_fmt_cstr(w, ")"),
    ];
    let multi = vec![
        call_fmt_cstr(w, prefix),
        call_nl_indent(w, child_ind.clone()),
        CStmt::Expr(CExpr::Call {
            callee: inner_fn.to_string(),
            args: vec![w.clone(), inner_val, child_ind, CExpr::BoolLit(false)],
        }),
        call_nl_indent(w, CExpr::Ident("indent".to_string())),
        call_fmt_cstr(w, ")"),
    ];
    out.push(CStmt::If {
        cond: CExpr::Ident("one_line".to_string()),
        then_body: single,
        else_body: multi,
    });
}

fn build_dbg_seq_loop_body(
    w: &CExpr,
    elem_fn: &str,
    elem_expr: &CExpr,
    i_id: &CExpr,
) -> Vec<CStmt> {
    let child_ind = indent_plus_4();
    vec![
        CStmt::If {
            cond: CExpr::Ident("one_line".to_string()),
            then_body: vec![
                CStmt::If {
                    cond: CExpr::Cmp {
                        op: CCmpOp::Gt,
                        lhs: Box::new(i_id.clone()),
                        rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
                    },
                    then_body: vec![call_fmt_cstr(w, ", ")],
                    else_body: Vec::new(),
                },
                CStmt::Expr(CExpr::Call {
                    callee: elem_fn.to_string(),
                    args: vec![
                        w.clone(),
                        elem_expr.clone(),
                        CExpr::Ident("indent".to_string()),
                        CExpr::BoolLit(true),
                    ],
                }),
            ],
            else_body: vec![
                call_nl_indent(w, child_ind.clone()),
                CStmt::Expr(CExpr::Call {
                    callee: elem_fn.to_string(),
                    args: vec![w.clone(), elem_expr.clone(), child_ind, CExpr::BoolLit(false)],
                }),
                call_fmt_cstr(w, ","),
            ],
        },
        CStmt::Assign {
            lhs: i_id.clone(),
            rhs: CExpr::WrapArith {
                op: CWrapOp::Add,
                kind: IntKind::Int,
                lhs: Box::new(i_id.clone()),
                rhs: Box::new(CExpr::IntLit(1, IntKind::Int)),
            },
        },
    ]
}

fn build_dbg_packed_seq_loop_body(
    w: &CExpr,
    elem_fn: &str,
    elem_expr: &CExpr,
    i_id: &CExpr,
) -> Vec<CStmt> {
    let child_ind = indent_plus_4();
    let im_id = CExpr::Ident("im".to_string());
    let first_id = CExpr::Ident("first_on_line".to_string());
    let projected_col = CExpr::WrapArith {
        op: CWrapOp::Add,
        kind: IntKind::I32,
        lhs: Box::new(CExpr::WrapArith {
            op: CWrapOp::Add,
            kind: IntKind::I32,
            lhs: Box::new(field_access_ptr(w.clone(), "col")),
            rhs: Box::new(field_access(im_id.clone(), "col")),
        }),
        rhs: Box::new(CExpr::IntLit(2, IntKind::I32)),
    };
    vec![
        CStmt::If {
            cond: CExpr::Ident("one_line".to_string()),
            then_body: vec![
                CStmt::If {
                    cond: CExpr::Cmp {
                        op: CCmpOp::Gt,
                        lhs: Box::new(i_id.clone()),
                        rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
                    },
                    then_body: vec![call_fmt_cstr(w, ", ")],
                    else_body: Vec::new(),
                },
                CStmt::Expr(CExpr::Call {
                    callee: elem_fn.to_string(),
                    args: vec![
                        w.clone(),
                        elem_expr.clone(),
                        CExpr::Ident("indent".to_string()),
                        CExpr::BoolLit(true),
                    ],
                }),
            ],
            else_body: vec![
                CStmt::VarDecl {
                    name: "im".to_string(),
                    ty: CType::Named("proto_rt_fmt_writer".to_string()),
                    init: CInit::Expr(CExpr::Call {
                        callee: "proto_rt_fmt_writer_measure".to_string(),
                        args: vec![CExpr::IntLit(0, IntKind::I32)],
                    }),
                },
                CStmt::Expr(CExpr::Call {
                    callee: elem_fn.to_string(),
                    args: vec![
                        CExpr::AddrOf(Box::new(im_id)),
                        elem_expr.clone(),
                        child_ind.clone(),
                        CExpr::BoolLit(true),
                    ],
                }),
                CStmt::If {
                    cond: CExpr::BoolNot(Box::new(first_id.clone())),
                    then_body: vec![CStmt::If {
                        cond: CExpr::Cmp {
                            op: CCmpOp::Gt,
                            lhs: Box::new(projected_col),
                            rhs: Box::new(CExpr::IntLit(80, IntKind::I32)),
                        },
                        then_body: vec![call_nl_indent(w, child_ind.clone())],
                        else_body: vec![call_fmt_cstr(w, " ")],
                    }],
                    else_body: Vec::new(),
                },
                CStmt::Expr(CExpr::Call {
                    callee: elem_fn.to_string(),
                    args: vec![w.clone(), elem_expr.clone(), child_ind, CExpr::BoolLit(true)],
                }),
                call_fmt_cstr(w, ","),
                CStmt::Assign {
                    lhs: first_id,
                    rhs: CExpr::BoolLit(false),
                },
            ],
        },
        CStmt::Assign {
            lhs: i_id.clone(),
            rhs: CExpr::WrapArith {
                op: CWrapOp::Add,
                kind: IntKind::Int,
                lhs: Box::new(i_id.clone()),
                rhs: Box::new(CExpr::IntLit(1, IntKind::Int)),
            },
        },
    ]
}

fn emit_dbg_seq_tail(w: &CExpr, n_id: &CExpr, show_id: &CExpr, body: &mut Vec<CStmt>) {
    let more_expr = CExpr::WrapArith {
        op: CWrapOp::Sub,
        kind: IntKind::Int,
        lhs: Box::new(n_id.clone()),
        rhs: Box::new(show_id.clone()),
    };
    body.push(CStmt::If {
        cond: CExpr::Cmp {
            op: CCmpOp::Gt,
            lhs: Box::new(n_id.clone()),
            rhs: Box::new(show_id.clone()),
        },
        then_body: vec![
            CStmt::If {
                cond: CExpr::Ident("one_line".to_string()),
                then_body: vec![call_fmt_cstr(w, ", ... ")],
                else_body: vec![
                    call_nl_indent(w, indent_plus_4()),
                    call_fmt_cstr(w, "... "),
                ],
            },
            call_fmt_int(w, more_expr, IntKind::Int),
            call_fmt_cstr(w, " more"),
        ],
        else_body: Vec::new(),
    });
    body.push(CStmt::If {
        cond: CExpr::BoolNot(Box::new(CExpr::Ident("one_line".to_string()))),
        then_body: vec![call_nl_indent(w, CExpr::Ident("indent".to_string()))],
        else_body: Vec::new(),
    });
    body.push(call_fmt_cstr(w, "]"));
}
