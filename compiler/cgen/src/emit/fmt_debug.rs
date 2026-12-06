//! C11 emission for `{expr}` string formatting and `{expr=}` debug layout (`LEX-12`).

use proto_mir::{EnumId, FormatKind, MirFn, MirPrintPart, MirType, Place};
use proto_sema::{IntKind, StructId};

use crate::c_ast::{CCmpOp, CExpr, CFn, CFnProto, CInit, CStmt, CType, StdRuntimeHelper};

use super::fmt_debug_seq::{
    build_80col_guard, call_fmt_cstr, call_fmt_int, call_nl_indent, indent_plus_4,
    qualify_type_name,
};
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
    pub(super) fn emit_fmt_print(
        &mut self,
        f: &MirFn,
        parts: &[MirPrintPart],
        out: &mut Vec<CStmt>,
    ) {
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

    fn err_type_of_result(&mut self, ret_ty: &MirType) -> CType {
        match ret_ty {
            MirType::Result { err, .. } => self.lower_type(err),
            _ => CType::Int(IntKind::U8),
        }
    }

    fn alloc_fmt_writer_local(&mut self) -> String {
        let name = format!("proto_fmt_w_{}", self.cur_extra_locals.len());
        self.cur_extra_locals.push((
            name.clone(),
            CType::Named("proto_rt_fmt_writer".to_string()),
        ));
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
}
