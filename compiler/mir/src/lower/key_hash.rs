//! MIR lowering for `k.hash(mut h)` (`HirMethod::KeyHash`) on `Key` types.

use std::collections::HashSet;

use denim_sema::hir::{HirCallArg, HirExpr, HirFn};
use denim_sema::{BinaryOp, EnumId, FnId, IntKind, ParamMode, Span, StructId, Type, TypeOwner};

use crate::ir::{
    IndexContainer, LenContainer, MirStmt, MirType, Operand, PayloadKind, Place, Projection,
    Rvalue, Terminator,
};

use super::FnBuilder;

struct HasherFns {
    write_u64: FnId,
    write_u8: FnId,
    write_bytes: FnId,
}

impl FnBuilder<'_, '_> {
    fn find_hasher_fns(&self) -> Option<HasherFns> {
        let hasher_sid = self
            .hir_mod
            .structs
            .iter()
            .find(|s| s.pkg.as_deref() == Some("std_core") && s.name == "Hasher")
            .map(|s| s.id)?;
        let mut write_u64 = None;
        let mut write_u8 = None;
        let mut write_bytes = None;
        for f in &self.hir_mod.functions {
            if f.pkg.as_deref() == Some("std_core")
                && f.owner == Some(TypeOwner::Struct(hasher_sid))
            {
                match f.name.as_str() {
                    "write_u64" => write_u64 = Some(f.id),
                    "write_u8" => write_u8 = Some(f.id),
                    "write_bytes" => write_bytes = Some(f.id),
                    _ => {}
                }
            }
        }
        Some(HasherFns {
            write_u64: write_u64?,
            write_u8: write_u8?,
            write_bytes: write_bytes?,
        })
    }

    pub(super) fn lower_key_hash(
        &mut self,
        receiver: &HirExpr,
        args: &[HirCallArg],
        span: Span,
        hir_fn: &HirFn,
    ) {
        let Some(h_arg) = args.first() else {
            return;
        };
        if receiver.ty.contains_type_param() {
            self.lower_key_hash_generic(receiver, h_arg, span, hir_fn);
            return;
        }
        let Some(hasher_fns) = self.find_hasher_fns() else {
            return;
        };
        self.call_temp_loans.push(Vec::new());
        let raw_recv = self.lower_expr_operand(receiver, hir_fn);
        if self.terminated {
            for loan_id in self.call_temp_loans.pop().unwrap_or_default() {
                self.release_active_mut_loan(loan_id);
            }
            return;
        }
        let recv_op = self.protect_read_operand_before_mut(raw_recv, receiver.span, false);
        let h_place = self.lower_as_addressable_place(&h_arg.value, hir_fn);
        let temp_loans = self.call_temp_loans.pop().unwrap_or_default();
        if self.terminated {
            for loan_id in temp_loans {
                self.release_active_mut_loan(loan_id);
            }
            return;
        }
        self.emit_dirty_struct_checks_for_operand(&recv_op, span, hir_fn);
        if !self.terminated {
            let val_place = self.ensure_hash_place(recv_op, &receiver.ty);
            let mut vs = HashSet::new();
            let mut ve = HashSet::new();
            self.lower_hash_place(
                &val_place,
                &receiver.ty,
                &h_place,
                &hasher_fns,
                span,
                &mut vs,
                &mut ve,
            );
            self.mark_place_write_for_structs(&h_place, span, hir_fn);
        }
        for loan_id in temp_loans.into_iter().rev() {
            self.emit(MirStmt::LoanEnd(loan_id));
            self.release_active_mut_loan(loan_id);
        }
    }

    fn lower_key_hash_generic(
        &mut self,
        receiver: &HirExpr,
        h_arg: &HirCallArg,
        span: Span,
        hir_fn: &HirFn,
    ) {
        self.call_temp_loans.push(Vec::new());
        let raw_recv = self.lower_expr_operand(receiver, hir_fn);
        if self.terminated {
            for loan_id in self.call_temp_loans.pop().unwrap_or_default() {
                self.release_active_mut_loan(loan_id);
            }
            return;
        }
        let recv_op = self.protect_read_operand_before_mut(raw_recv, receiver.span, false);
        let h_place = self.lower_as_addressable_place(&h_arg.value, hir_fn);
        let temp_loans = self.call_temp_loans.pop().unwrap_or_default();
        if self.terminated {
            for loan_id in temp_loans {
                self.release_active_mut_loan(loan_id);
            }
            return;
        }
        self.emit_dirty_struct_checks_for_operand(&recv_op, span, hir_fn);
        if !self.terminated {
            self.emit(MirStmt::ConceptCall {
                dest: None,
                args: vec![recv_op, Operand::AddrOf(h_place.clone())],
                arg_spans: vec![receiver.span, h_arg.span],
                arg_modes: vec![ParamMode::Read, ParamMode::Mut],
                span,
                line: self.current_line,
            });
            self.mark_place_write_for_structs(&h_place, span, hir_fn);
        }
        for loan_id in temp_loans.into_iter().rev() {
            self.emit(MirStmt::LoanEnd(loan_id));
            self.release_active_mut_loan(loan_id);
        }
    }

    fn ensure_hash_place(&mut self, op: Operand, hir_ty: &Type) -> Place {
        match op {
            Operand::Copy(p) | Operand::Move(p) => p,
            other => {
                let mir_ty = self.lower_ty(hir_ty);
                let tmp = self.alloc_temp_no_drop(mir_ty.clone());
                let p = Place::local(tmp, mir_ty);
                self.emit_assign(p.clone(), Rvalue::Use(other));
                p
            }
        }
    }

    fn emit_hasher_call(&mut self, callee: FnId, h_place: &Place, arg: Operand, span: Span) {
        self.emit(MirStmt::Call {
            dest: None,
            callee,
            args: vec![Operand::AddrOf(h_place.clone()), arg],
            arg_spans: vec![span, span],
            span,
            line: self.current_line,
        });
    }

    fn emit_hash_int_as_u64(
        &mut self,
        op: Operand,
        from: IntKind,
        h_place: &Place,
        hasher_fns: &HasherFns,
        span: Span,
    ) {
        let u64_op = if from == IntKind::U64 {
            op
        } else {
            let u64_ty = MirType::Int(IntKind::U64);
            let tmp = Place::local(self.alloc_temp(u64_ty.clone()), u64_ty);
            self.emit_assign(
                tmp.clone(),
                Rvalue::Convert {
                    operand: op,
                    from,
                    to: IntKind::U64,
                },
            );
            Operand::Copy(tmp)
        };
        self.emit_hasher_call(hasher_fns.write_u64, h_place, u64_op, span);
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_hash_place(
        &mut self,
        val_place: &Place,
        hir_ty: &Type,
        h_place: &Place,
        hasher_fns: &HasherFns,
        span: Span,
        vs: &mut HashSet<StructId>,
        ve: &mut HashSet<EnumId>,
    ) {
        match hir_ty.peel_alias() {
            Type::Int(kind) => {
                self.emit_hash_int_as_u64(
                    Operand::Copy(val_place.clone()),
                    *kind,
                    h_place,
                    hasher_fns,
                    span,
                );
            }
            Type::Bool => self.lower_hash_bool(val_place, h_place, hasher_fns, span),
            Type::String => self.lower_hash_string(val_place, h_place, hasher_fns, span),
            Type::List(el) => {
                self.lower_hash_seq(val_place, el, None, true, h_place, hasher_fns, span, vs, ve);
            }
            Type::View(el) => {
                self.lower_hash_seq(
                    val_place, el, None, false, h_place, hasher_fns, span, vs, ve,
                );
            }
            Type::Array { len, elem } => {
                self.lower_hash_seq(
                    val_place,
                    elem,
                    Some(*len),
                    false,
                    h_place,
                    hasher_fns,
                    span,
                    vs,
                    ve,
                );
            }
            Type::Option(inner) => {
                self.lower_hash_option(val_place, inner, h_place, hasher_fns, span, vs, ve);
            }
            Type::Result { ok, err } => {
                self.lower_hash_result(val_place, ok, err, h_place, hasher_fns, span, vs, ve);
            }
            Type::Ref(inner) => {
                let inner_mir = self.lower_ty(inner);
                let mut inner_place = val_place.clone();
                inner_place.projections.push(Projection::RefDeref {
                    inner_ty: inner_mir.clone(),
                });
                inner_place.ty = inner_mir;
                self.lower_hash_place(&inner_place, inner, h_place, hasher_fns, span, vs, ve);
            }
            Type::Ptr(inner) | Type::MutPtr(inner) => {
                let inner_mir = self.lower_ty(inner);
                let mut inner_place = val_place.clone();
                inner_place.projections.push(Projection::PtrDeref {
                    inner_ty: inner_mir.clone(),
                });
                inner_place.ty = inner_mir;
                self.lower_hash_place(&inner_place, inner, h_place, hasher_fns, span, vs, ve);
            }
            Type::Struct(sid) => {
                self.lower_hash_struct(val_place, *sid, h_place, hasher_fns, span, vs, ve);
            }
            Type::Enum(eid) => {
                self.lower_hash_enum(val_place, *eid, h_place, hasher_fns, span, vs, ve);
            }
            Type::Distinct(did) => {
                if let Some(fid) = self.hir_mod.distincts[did.0].hash_fn {
                    self.emit(MirStmt::Call {
                        dest: None,
                        callee: fid,
                        args: vec![
                            Operand::Copy(val_place.clone()),
                            Operand::AddrOf(h_place.clone()),
                        ],
                        arg_spans: vec![span, span],
                        span,
                        line: self.current_line,
                    });
                } else {
                    let base_ty = self.hir_mod.distincts[did.0].base_ty.clone();
                    self.lower_hash_place(val_place, &base_ty, h_place, hasher_fns, span, vs, ve);
                }
            }
            _ => {}
        }
    }

    fn lower_hash_bool(
        &mut self,
        val_place: &Place,
        h_place: &Place,
        hasher_fns: &HasherFns,
        span: Span,
    ) {
        let u8_ty = MirType::Int(IntKind::U8);
        let byte_place = Place::local(self.alloc_temp(u8_ty.clone()), u8_ty);
        let true_bb = self.new_block();
        let false_bb = self.new_block();
        let join_bb = self.new_block();
        self.terminate_branch(Operand::Copy(val_place.clone()), true_bb, false_bb);

        self.switch_to(true_bb);
        self.emit_assign(
            byte_place.clone(),
            Rvalue::Use(Operand::ConstInt(1, IntKind::U8)),
        );
        self.terminate(Terminator::Goto(join_bb));

        self.switch_to(false_bb);
        self.emit_assign(
            byte_place.clone(),
            Rvalue::Use(Operand::ConstInt(0, IntKind::U8)),
        );
        self.terminate(Terminator::Goto(join_bb));

        self.switch_to(join_bb);
        self.emit_hasher_call(
            hasher_fns.write_u8,
            h_place,
            Operand::Copy(byte_place),
            span,
        );
    }

    fn lower_hash_string(
        &mut self,
        val_place: &Place,
        h_place: &Place,
        hasher_fns: &HasherFns,
        span: Span,
    ) {
        let int_ty = MirType::Int(IntKind::Int);
        let len_place = Place::local(self.alloc_temp(int_ty.clone()), int_ty);
        self.emit_assign(
            len_place.clone(),
            Rvalue::Len {
                place: val_place.clone(),
                container: LenContainer::String,
            },
        );
        self.emit_hash_int_as_u64(
            Operand::Copy(len_place),
            IntKind::Int,
            h_place,
            hasher_fns,
            span,
        );
        let u8_ty = MirType::Int(IntKind::U8);
        let view_ty = MirType::View {
            elem: Box::new(u8_ty.clone()),
        };
        let bytes_place = Place::local(self.alloc_temp(view_ty.clone()), view_ty);
        self.emit_assign(
            bytes_place.clone(),
            Rvalue::ListToView {
                place: val_place.clone(),
                elem_ty: u8_ty,
            },
        );
        self.emit_hasher_call(
            hasher_fns.write_bytes,
            h_place,
            Operand::Copy(bytes_place),
            span,
        );
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_hash_option(
        &mut self,
        val_place: &Place,
        inner: &Type,
        h_place: &Place,
        hasher_fns: &HasherFns,
        span: Span,
        vs: &mut HashSet<StructId>,
        ve: &mut HashSet<EnumId>,
    ) {
        let i32_ty = MirType::Int(IntKind::I32);
        let tag = Place::local(self.alloc_temp(i32_ty.clone()), i32_ty.clone());
        self.emit_assign(tag.clone(), Rvalue::ReadTag(val_place.clone()));
        self.emit_hash_int_as_u64(
            Operand::Copy(tag.clone()),
            IntKind::I32,
            h_place,
            hasher_fns,
            span,
        );
        let is_some = Place::local(self.alloc_temp(MirType::Bool), MirType::Bool);
        self.emit_assign(
            is_some.clone(),
            Rvalue::Binary {
                op: BinaryOp::NotEq,
                lhs: Operand::Copy(tag),
                rhs: Operand::ConstInt(0, IntKind::I32),
                operand_ty: i32_ty,
                result_ty: MirType::Bool,
            },
        );
        let some_bb = self.new_block();
        let done_bb = self.new_block();
        self.terminate_branch(Operand::Copy(is_some), some_bb, done_bb);

        self.switch_to(some_bb);
        let inner_mir = self.lower_ty(inner);
        let pay = Place::local(self.alloc_temp_no_drop(inner_mir.clone()), inner_mir);
        self.emit_assign(
            pay.clone(),
            Rvalue::ReadPayload {
                place: val_place.clone(),
                kind: PayloadKind::OptionSome,
                field_idx: 0,
                move_out: false,
            },
        );
        self.lower_hash_place(&pay, inner, h_place, hasher_fns, span, vs, ve);
        self.terminate(Terminator::Goto(done_bb));

        self.switch_to(done_bb);
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_hash_result(
        &mut self,
        val_place: &Place,
        ok: &Type,
        err: &Type,
        h_place: &Place,
        hasher_fns: &HasherFns,
        span: Span,
        vs: &mut HashSet<StructId>,
        ve: &mut HashSet<EnumId>,
    ) {
        let i32_ty = MirType::Int(IntKind::I32);
        let tag = Place::local(self.alloc_temp(i32_ty.clone()), i32_ty.clone());
        self.emit_assign(tag.clone(), Rvalue::ReadTag(val_place.clone()));
        self.emit_hash_int_as_u64(
            Operand::Copy(tag.clone()),
            IntKind::I32,
            h_place,
            hasher_fns,
            span,
        );
        let is_ok = Place::local(self.alloc_temp(MirType::Bool), MirType::Bool);
        self.emit_assign(
            is_ok.clone(),
            Rvalue::Binary {
                op: BinaryOp::Eq,
                lhs: Operand::Copy(tag),
                rhs: Operand::ConstInt(0, IntKind::I32),
                operand_ty: i32_ty,
                result_ty: MirType::Bool,
            },
        );
        let ok_bb = self.new_block();
        let err_bb = self.new_block();
        let done_bb = self.new_block();
        self.terminate_branch(Operand::Copy(is_ok), ok_bb, err_bb);

        self.switch_to(ok_bb);
        if *ok.peel_alias() != Type::Void {
            let ok_mir = self.lower_ty(ok);
            let pay = Place::local(self.alloc_temp_no_drop(ok_mir.clone()), ok_mir);
            self.emit_assign(
                pay.clone(),
                Rvalue::ReadPayload {
                    place: val_place.clone(),
                    kind: PayloadKind::ResultOk,
                    field_idx: 0,
                    move_out: false,
                },
            );
            self.lower_hash_place(&pay, ok, h_place, hasher_fns, span, vs, ve);
        }
        self.terminate(Terminator::Goto(done_bb));

        self.switch_to(err_bb);
        if *err.peel_alias() != Type::Void {
            let err_mir = self.lower_ty(err);
            let pay = Place::local(self.alloc_temp_no_drop(err_mir.clone()), err_mir);
            self.emit_assign(
                pay.clone(),
                Rvalue::ReadPayload {
                    place: val_place.clone(),
                    kind: PayloadKind::ResultErr,
                    field_idx: 0,
                    move_out: false,
                },
            );
            self.lower_hash_place(&pay, err, h_place, hasher_fns, span, vs, ve);
        }
        self.terminate(Terminator::Goto(done_bb));

        self.switch_to(done_bb);
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_hash_struct(
        &mut self,
        val_place: &Place,
        sid: StructId,
        h_place: &Place,
        hasher_fns: &HasherFns,
        span: Span,
        vs: &mut HashSet<StructId>,
        ve: &mut HashSet<EnumId>,
    ) {
        let custom = self.hir_mod.structs[sid.0].hash_fn.filter(|fid| {
            !self
                .hir_mod
                .functions
                .get(fid.0)
                .is_some_and(|f| f.is_generic_template)
        });
        if let Some(fid) = custom {
            self.emit(MirStmt::Call {
                dest: None,
                callee: fid,
                args: vec![
                    Operand::Copy(val_place.clone()),
                    Operand::AddrOf(h_place.clone()),
                ],
                arg_spans: vec![span, span],
                span,
                line: self.current_line,
            });
            return;
        }
        if !vs.insert(sid) {
            return;
        }
        let fields: Vec<Type> = self.hir_mod.structs[sid.0]
            .fields
            .iter()
            .map(|f| f.ty.clone())
            .collect();
        for (idx, fty) in fields.iter().enumerate() {
            let f_mir = self.lower_ty(fty);
            let mut fp = val_place.clone();
            fp.projections.push(Projection::Field {
                struct_id: sid,
                field_idx: idx,
                field_ty: f_mir.clone(),
            });
            fp.ty = f_mir;
            self.lower_hash_place(&fp, fty, h_place, hasher_fns, span, vs, ve);
        }
        vs.remove(&sid);
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_hash_enum(
        &mut self,
        val_place: &Place,
        eid: EnumId,
        h_place: &Place,
        hasher_fns: &HasherFns,
        span: Span,
        vs: &mut HashSet<StructId>,
        ve: &mut HashSet<EnumId>,
    ) {
        let custom = self.hir_mod.enums[eid.0].hash_fn.filter(|fid| {
            !self
                .hir_mod
                .functions
                .get(fid.0)
                .is_some_and(|f| f.is_generic_template)
        });
        if let Some(fid) = custom {
            self.emit(MirStmt::Call {
                dest: None,
                callee: fid,
                args: vec![
                    Operand::Copy(val_place.clone()),
                    Operand::AddrOf(h_place.clone()),
                ],
                arg_spans: vec![span, span],
                span,
                line: self.current_line,
            });
            return;
        }
        let i32_ty = MirType::Int(IntKind::I32);
        let tag = Place::local(self.alloc_temp(i32_ty.clone()), i32_ty.clone());
        self.emit_assign(tag.clone(), Rvalue::ReadTag(val_place.clone()));
        self.emit_hash_int_as_u64(
            Operand::Copy(tag.clone()),
            IntKind::I32,
            h_place,
            hasher_fns,
            span,
        );
        if !ve.insert(eid) {
            return;
        }
        let variants: Vec<Vec<Type>> = self.hir_mod.enums[eid.0]
            .variants
            .iter()
            .map(|v| v.fields.iter().map(|f| f.ty.clone()).collect())
            .collect();
        if variants.iter().any(|vf| !vf.is_empty()) {
            let done_bb = self.new_block();
            for (vidx, vfields) in variants.iter().enumerate() {
                if vfields.is_empty() {
                    continue;
                }
                let is_v = Place::local(self.alloc_temp(MirType::Bool), MirType::Bool);
                self.emit_assign(
                    is_v.clone(),
                    Rvalue::Binary {
                        op: BinaryOp::Eq,
                        lhs: Operand::Copy(tag.clone()),
                        rhs: Operand::ConstInt(i128::try_from(vidx).unwrap_or(0), IntKind::I32),
                        operand_ty: i32_ty.clone(),
                        result_ty: MirType::Bool,
                    },
                );
                let v_bb = self.new_block();
                let next_v_bb = self.new_block();
                self.terminate_branch(Operand::Copy(is_v), v_bb, next_v_bb);

                self.switch_to(v_bb);
                let kind = PayloadKind::Enum {
                    enum_id: eid,
                    variant_idx: vidx,
                };
                for (fidx, fty) in vfields.iter().enumerate() {
                    let f_mir = self.lower_ty(fty);
                    let pay = Place::local(self.alloc_temp_no_drop(f_mir.clone()), f_mir);
                    self.emit_assign(
                        pay.clone(),
                        Rvalue::ReadPayload {
                            place: val_place.clone(),
                            kind,
                            field_idx: fidx,
                            move_out: false,
                        },
                    );
                    self.lower_hash_place(&pay, fty, h_place, hasher_fns, span, vs, ve);
                }
                self.terminate(Terminator::Goto(done_bb));
                self.switch_to(next_v_bb);
            }
            self.terminate(Terminator::Goto(done_bb));
            self.switch_to(done_bb);
        }
        ve.remove(&eid);
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_hash_seq(
        &mut self,
        seq_place: &Place,
        elem_ty: &Type,
        fixed_len: Option<usize>,
        is_list: bool,
        h_place: &Place,
        hasher_fns: &HasherFns,
        span: Span,
        vs: &mut HashSet<StructId>,
        ve: &mut HashSet<EnumId>,
    ) {
        let int_ty = MirType::Int(IntKind::Int);
        let (len_op, container) = if let Some(n) = fixed_len {
            (
                Operand::ConstInt(i128::try_from(n).unwrap_or(0), IntKind::Int),
                IndexContainer::FixedArray(n),
            )
        } else {
            let len_c = if is_list {
                LenContainer::List
            } else {
                LenContainer::View
            };
            let idx_c = if is_list {
                IndexContainer::List
            } else {
                IndexContainer::View
            };
            let len_place = Place::local(self.alloc_temp(int_ty.clone()), int_ty.clone());
            self.emit_assign(
                len_place.clone(),
                Rvalue::Len {
                    place: seq_place.clone(),
                    container: len_c,
                },
            );
            self.emit_hash_int_as_u64(
                Operand::Copy(len_place.clone()),
                IntKind::Int,
                h_place,
                hasher_fns,
                span,
            );
            (Operand::Copy(len_place), idx_c)
        };

        if *elem_ty.peel_alias() == Type::Int(IntKind::U8) {
            let u8_ty = MirType::Int(IntKind::U8);
            let view_ty = MirType::View {
                elem: Box::new(u8_ty.clone()),
            };
            let bytes_op = if let Some(n) = fixed_len {
                let vp = Place::local(self.alloc_temp(view_ty.clone()), view_ty);
                self.emit_assign(
                    vp.clone(),
                    Rvalue::ArrayToView {
                        place: seq_place.clone(),
                        len: n,
                        elem_ty: u8_ty,
                    },
                );
                Operand::Copy(vp)
            } else if is_list {
                let vp = Place::local(self.alloc_temp(view_ty.clone()), view_ty);
                self.emit_assign(
                    vp.clone(),
                    Rvalue::ListToView {
                        place: seq_place.clone(),
                        elem_ty: u8_ty,
                    },
                );
                Operand::Copy(vp)
            } else {
                Operand::Copy(seq_place.clone())
            };
            self.emit_hasher_call(hasher_fns.write_bytes, h_place, bytes_op, span);
            return;
        }

        let i_place = Place::local(self.alloc_temp(int_ty.clone()), int_ty.clone());
        self.emit_assign(
            i_place.clone(),
            Rvalue::Use(Operand::ConstInt(0, IntKind::Int)),
        );
        let loop_bb = self.new_block();
        let body_bb = self.new_block();
        let done_bb = self.new_block();
        self.terminate(Terminator::Goto(loop_bb));

        self.switch_to(loop_bb);
        let cond = Place::local(self.alloc_temp(MirType::Bool), MirType::Bool);
        self.emit_assign(
            cond.clone(),
            Rvalue::Binary {
                op: BinaryOp::Lt,
                lhs: Operand::Copy(i_place.clone()),
                rhs: len_op,
                operand_ty: int_ty.clone(),
                result_ty: MirType::Bool,
            },
        );
        self.terminate_branch(Operand::Copy(cond), body_bb, done_bb);

        self.switch_to(body_bb);
        let elem_mir = self.lower_ty(elem_ty);
        let mut elem_place = seq_place.clone();
        elem_place.projections.push(Projection::Index {
            index: Operand::Copy(i_place.clone()),
            container,
            elem_ty: elem_mir.clone(),
        });
        elem_place.ty = elem_mir;
        self.lower_hash_place(&elem_place, elem_ty, h_place, hasher_fns, span, vs, ve);
        let next_i = Place::local(self.alloc_temp(int_ty.clone()), int_ty.clone());
        self.emit_assign(
            next_i.clone(),
            Rvalue::Binary {
                op: BinaryOp::Add,
                lhs: Operand::Copy(i_place.clone()),
                rhs: Operand::ConstInt(1, IntKind::Int),
                operand_ty: int_ty.clone(),
                result_ty: int_ty,
            },
        );
        self.emit_assign(i_place, Rvalue::Use(Operand::Copy(next_i)));
        self.terminate(Terminator::Goto(loop_bb));

        self.switch_to(done_bb);
    }
}
