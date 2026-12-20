//! MIR lowering for equality on `distinct` types with custom `eq` methods
//! (including containers and aggregates holding them, since `MirType` erases `distinct`).

use std::collections::HashSet;

use denim_sema::{BinaryOp, DistinctId, EnumId, IntKind, Span, StructId, Type, UnaryOp};

use crate::ir::{
    IndexContainer, LenContainer, MirStmt, MirType, Operand, PayloadKind, Place, Projection,
    Rvalue, Terminator,
};

use super::FnBuilder;

impl FnBuilder<'_, '_> {
    pub(super) fn hir_ty_contains_distinct_eq(&self, ty: &Type) -> bool {
        let mut vs = HashSet::new();
        let mut ve = HashSet::new();
        let mut vd = HashSet::new();
        self.hir_ty_contains_distinct_eq_inner(ty, &mut vs, &mut ve, &mut vd)
    }

    fn hir_ty_contains_distinct_eq_inner(
        &self,
        ty: &Type,
        vs: &mut HashSet<StructId>,
        ve: &mut HashSet<EnumId>,
        vd: &mut HashSet<DistinctId>,
    ) -> bool {
        match ty {
            Type::Alias { target, .. } => {
                self.hir_ty_contains_distinct_eq_inner(target, vs, ve, vd)
            }
            Type::Distinct(did) => {
                if self.hir_mod.distincts[did.0].eq_fn.is_some() {
                    return true;
                }
                if !vd.insert(*did) {
                    return false;
                }
                self.hir_ty_contains_distinct_eq_inner(
                    &self.hir_mod.distincts[did.0].base_ty,
                    vs,
                    ve,
                    vd,
                )
            }
            Type::Struct(sid) => {
                if self.hir_mod.structs[sid.0].eq_fn.is_some() {
                    return false;
                }
                if !vs.insert(*sid) {
                    return false;
                }
                self.hir_mod.structs[sid.0]
                    .fields
                    .iter()
                    .any(|f| self.hir_ty_contains_distinct_eq_inner(&f.ty, vs, ve, vd))
            }
            Type::Enum(eid) => {
                if self.hir_mod.enums[eid.0].eq_fn.is_some() {
                    return false;
                }
                if !ve.insert(*eid) {
                    return false;
                }
                self.hir_mod.enums[eid.0].variants.iter().any(|v| {
                    v.fields
                        .iter()
                        .any(|f| self.hir_ty_contains_distinct_eq_inner(&f.ty, vs, ve, vd))
                })
            }
            Type::Option(inner)
            | Type::List(inner)
            | Type::View(inner)
            | Type::Array { elem: inner, .. }
            | Type::Ref(inner)
            | Type::Ptr(inner)
            | Type::MutPtr(inner) => self.hir_ty_contains_distinct_eq_inner(inner, vs, ve, vd),
            Type::Result { ok, err } => {
                self.hir_ty_contains_distinct_eq_inner(ok, vs, ve, vd)
                    || self.hir_ty_contains_distinct_eq_inner(err, vs, ve, vd)
            }
            _ => false,
        }
    }

    pub(super) fn lower_distinct_eq_op(
        &mut self,
        op: BinaryOp,
        hir_ty: &Type,
        lhs: Operand,
        rhs: Operand,
        dest: Place,
        span: Span,
    ) {
        if op == BinaryOp::NotEq {
            let tmp = self.alloc_temp(MirType::Bool);
            let tmp_place = Place::local(tmp, MirType::Bool);
            self.lower_custom_distinct_eq(hir_ty, lhs, rhs, tmp_place.clone(), span);
            self.emit_assign(
                dest,
                Rvalue::Unary {
                    op: UnaryOp::Not,
                    operand: Operand::Copy(tmp_place),
                    ty: MirType::Bool,
                },
            );
        } else {
            self.lower_custom_distinct_eq(hir_ty, lhs, rhs, dest, span);
        }
    }

    fn ensure_operand_place(&mut self, op: Operand, hir_ty: &Type) -> Place {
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

    fn lower_custom_distinct_eq(
        &mut self,
        hir_ty: &Type,
        lhs: Operand,
        rhs: Operand,
        dest: Place,
        span: Span,
    ) {
        if !self.hir_ty_contains_distinct_eq(hir_ty) {
            let operand_ty = self.lower_ty(hir_ty);
            self.emit_assign(
                dest,
                Rvalue::Binary {
                    op: BinaryOp::Eq,
                    lhs,
                    rhs,
                    operand_ty,
                    result_ty: MirType::Bool,
                },
            );
            return;
        }
        match hir_ty.peel_alias() {
            Type::Distinct(did) => {
                if let Some(eq_fid) = self.hir_mod.distincts[did.0].eq_fn {
                    self.emit(MirStmt::Call {
                        dest: Some(dest),
                        callee: eq_fid,
                        args: vec![lhs, rhs],
                        arg_spans: vec![span, span],
                        span,
                        line: self.current_line,
                    });
                } else {
                    let base_ty = self.hir_mod.distincts[did.0].base_ty.clone();
                    self.lower_custom_distinct_eq(&base_ty, lhs, rhs, dest, span);
                }
            }
            Type::Option(inner) => {
                self.lower_distinct_option_eq(hir_ty, inner, lhs, rhs, dest, span);
            }
            Type::Struct(sid) => {
                self.lower_distinct_struct_eq(*sid, hir_ty, lhs, rhs, dest, span);
            }
            Type::Enum(eid) => {
                self.lower_distinct_enum_eq(*eid, hir_ty, lhs, rhs, dest, span);
            }
            Type::List(el) => {
                self.lower_distinct_seq_eq(hir_ty, el, None, true, lhs, rhs, dest, span);
            }
            Type::View(el) => {
                self.lower_distinct_seq_eq(hir_ty, el, None, false, lhs, rhs, dest, span);
            }
            Type::Array { len, elem } => {
                self.lower_distinct_seq_eq(hir_ty, elem, Some(*len), false, lhs, rhs, dest, span);
            }
            Type::Ref(inner) => {
                self.lower_distinct_ref_eq(hir_ty, inner, lhs, rhs, dest, span);
            }
            Type::Result { ok, err } => {
                self.lower_distinct_result_eq(hir_ty, ok, err, lhs, rhs, dest, span);
            }
            _ => {
                let operand_ty = self.lower_ty(hir_ty);
                self.emit_assign(
                    dest,
                    Rvalue::Binary {
                        op: BinaryOp::Eq,
                        lhs,
                        rhs,
                        operand_ty,
                        result_ty: MirType::Bool,
                    },
                );
            }
        }
    }

    fn lower_distinct_option_eq(
        &mut self,
        opt_ty: &Type,
        inner: &Type,
        lhs: Operand,
        rhs: Operand,
        dest: Place,
        span: Span,
    ) {
        let lp = self.ensure_operand_place(lhs, opt_ty);
        let rp = self.ensure_operand_place(rhs, opt_ty);
        let i32_ty = MirType::Int(IntKind::I32);
        let lt = Place::local(self.alloc_temp(i32_ty.clone()), i32_ty.clone());
        let rt = Place::local(self.alloc_temp(i32_ty.clone()), i32_ty.clone());
        self.emit_assign(lt.clone(), Rvalue::ReadTag(lp.clone()));
        self.emit_assign(rt.clone(), Rvalue::ReadTag(rp.clone()));

        let same_tag = Place::local(self.alloc_temp(MirType::Bool), MirType::Bool);
        self.emit_assign(
            same_tag.clone(),
            Rvalue::Binary {
                op: BinaryOp::Eq,
                lhs: Operand::Copy(lt.clone()),
                rhs: Operand::Copy(rt),
                operand_ty: i32_ty.clone(),
                result_ty: MirType::Bool,
            },
        );
        let tag_eq_bb = self.new_block();
        let none_bb = self.new_block();
        let some_bb = self.new_block();
        let ne_bb = self.new_block();
        let done_bb = self.new_block();
        self.terminate_branch(Operand::Copy(same_tag), tag_eq_bb, ne_bb);

        self.switch_to(tag_eq_bb);
        let is_none = Place::local(self.alloc_temp(MirType::Bool), MirType::Bool);
        self.emit_assign(
            is_none.clone(),
            Rvalue::Binary {
                op: BinaryOp::Eq,
                lhs: Operand::Copy(lt),
                rhs: Operand::ConstInt(0, IntKind::I32),
                operand_ty: i32_ty,
                result_ty: MirType::Bool,
            },
        );
        self.terminate_branch(Operand::Copy(is_none), none_bb, some_bb);

        self.switch_to(none_bb);
        self.emit_assign(dest.clone(), Rvalue::Use(Operand::ConstBool(true)));
        self.terminate(Terminator::Goto(done_bb));

        self.switch_to(some_bb);
        let inner_mir = self.lower_ty(inner);
        let lpay = Place::local(
            self.alloc_temp_no_drop(inner_mir.clone()),
            inner_mir.clone(),
        );
        let rpay = Place::local(self.alloc_temp_no_drop(inner_mir.clone()), inner_mir);
        self.emit_assign(
            lpay.clone(),
            Rvalue::ReadPayload {
                place: lp,
                kind: PayloadKind::OptionSome,
                field_idx: 0,
                move_out: false,
            },
        );
        self.emit_assign(
            rpay.clone(),
            Rvalue::ReadPayload {
                place: rp,
                kind: PayloadKind::OptionSome,
                field_idx: 0,
                move_out: false,
            },
        );
        self.lower_custom_distinct_eq(
            inner,
            Operand::Copy(lpay),
            Operand::Copy(rpay),
            dest.clone(),
            span,
        );
        self.terminate(Terminator::Goto(done_bb));

        self.switch_to(ne_bb);
        self.emit_assign(dest, Rvalue::Use(Operand::ConstBool(false)));
        self.terminate(Terminator::Goto(done_bb));

        self.switch_to(done_bb);
    }

    fn lower_distinct_struct_eq(
        &mut self,
        sid: StructId,
        struct_ty: &Type,
        lhs: Operand,
        rhs: Operand,
        dest: Place,
        span: Span,
    ) {
        let lp = self.ensure_operand_place(lhs, struct_ty);
        let rp = self.ensure_operand_place(rhs, struct_ty);
        let fields: Vec<Type> = self.hir_mod.structs[sid.0]
            .fields
            .iter()
            .map(|f| f.ty.clone())
            .collect();
        let ne_bb = self.new_block();
        let done_bb = self.new_block();
        for (idx, fty) in fields.iter().enumerate() {
            let f_mir = self.lower_ty(fty);
            let mut lf = lp.clone();
            lf.projections.push(Projection::Field {
                struct_id: sid,
                field_idx: idx,
                field_ty: f_mir.clone(),
            });
            lf.ty = f_mir.clone();
            let mut rf = rp.clone();
            rf.projections.push(Projection::Field {
                struct_id: sid,
                field_idx: idx,
                field_ty: f_mir.clone(),
            });
            rf.ty = f_mir;
            let eq_tmp = Place::local(self.alloc_temp(MirType::Bool), MirType::Bool);
            self.lower_custom_distinct_eq(
                fty,
                Operand::Copy(lf),
                Operand::Copy(rf),
                eq_tmp.clone(),
                span,
            );
            let next_bb = self.new_block();
            self.terminate_branch(Operand::Copy(eq_tmp), next_bb, ne_bb);
            self.switch_to(next_bb);
        }
        self.emit_assign(dest.clone(), Rvalue::Use(Operand::ConstBool(true)));
        self.terminate(Terminator::Goto(done_bb));

        self.switch_to(ne_bb);
        self.emit_assign(dest, Rvalue::Use(Operand::ConstBool(false)));
        self.terminate(Terminator::Goto(done_bb));

        self.switch_to(done_bb);
    }

    fn lower_distinct_enum_eq(
        &mut self,
        eid: EnumId,
        enum_ty: &Type,
        lhs: Operand,
        rhs: Operand,
        dest: Place,
        span: Span,
    ) {
        let lp = self.ensure_operand_place(lhs, enum_ty);
        let rp = self.ensure_operand_place(rhs, enum_ty);
        let i32_ty = MirType::Int(IntKind::I32);
        let lt = Place::local(self.alloc_temp(i32_ty.clone()), i32_ty.clone());
        let rt = Place::local(self.alloc_temp(i32_ty.clone()), i32_ty.clone());
        self.emit_assign(lt.clone(), Rvalue::ReadTag(lp.clone()));
        self.emit_assign(rt.clone(), Rvalue::ReadTag(rp.clone()));

        let same_tag = Place::local(self.alloc_temp(MirType::Bool), MirType::Bool);
        self.emit_assign(
            same_tag.clone(),
            Rvalue::Binary {
                op: BinaryOp::Eq,
                lhs: Operand::Copy(lt.clone()),
                rhs: Operand::Copy(rt),
                operand_ty: i32_ty.clone(),
                result_ty: MirType::Bool,
            },
        );
        let check_bb = self.new_block();
        let ok_bb = self.new_block();
        let ne_bb = self.new_block();
        let done_bb = self.new_block();
        self.terminate_branch(Operand::Copy(same_tag), check_bb, ne_bb);
        self.switch_to(check_bb);

        let variants: Vec<Vec<Type>> = self.hir_mod.enums[eid.0]
            .variants
            .iter()
            .map(|v| v.fields.iter().map(|f| f.ty.clone()).collect())
            .collect();
        for (vidx, vfields) in variants.iter().enumerate() {
            if vfields.is_empty() {
                continue;
            }
            let is_v = Place::local(self.alloc_temp(MirType::Bool), MirType::Bool);
            self.emit_assign(
                is_v.clone(),
                Rvalue::Binary {
                    op: BinaryOp::Eq,
                    lhs: Operand::Copy(lt.clone()),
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
                let lpay = Place::local(self.alloc_temp_no_drop(f_mir.clone()), f_mir.clone());
                let rpay = Place::local(self.alloc_temp_no_drop(f_mir.clone()), f_mir);
                self.emit_assign(
                    lpay.clone(),
                    Rvalue::ReadPayload {
                        place: lp.clone(),
                        kind,
                        field_idx: fidx,
                        move_out: false,
                    },
                );
                self.emit_assign(
                    rpay.clone(),
                    Rvalue::ReadPayload {
                        place: rp.clone(),
                        kind,
                        field_idx: fidx,
                        move_out: false,
                    },
                );
                let eq_tmp = Place::local(self.alloc_temp(MirType::Bool), MirType::Bool);
                self.lower_custom_distinct_eq(
                    fty,
                    Operand::Copy(lpay),
                    Operand::Copy(rpay),
                    eq_tmp.clone(),
                    span,
                );
                let next_f_bb = self.new_block();
                self.terminate_branch(Operand::Copy(eq_tmp), next_f_bb, ne_bb);
                self.switch_to(next_f_bb);
            }
            self.terminate(Terminator::Goto(ok_bb));
            self.switch_to(next_v_bb);
        }
        self.terminate(Terminator::Goto(ok_bb));

        self.switch_to(ok_bb);
        self.emit_assign(dest.clone(), Rvalue::Use(Operand::ConstBool(true)));
        self.terminate(Terminator::Goto(done_bb));

        self.switch_to(ne_bb);
        self.emit_assign(dest, Rvalue::Use(Operand::ConstBool(false)));
        self.terminate(Terminator::Goto(done_bb));

        self.switch_to(done_bb);
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_distinct_seq_eq(
        &mut self,
        seq_ty: &Type,
        elem_ty: &Type,
        fixed_len: Option<usize>,
        is_list: bool,
        lhs: Operand,
        rhs: Operand,
        dest: Place,
        span: Span,
    ) {
        let lp = self.ensure_operand_place(lhs, seq_ty);
        let rp = self.ensure_operand_place(rhs, seq_ty);
        let int_ty = MirType::Int(IntKind::Int);
        let ne_bb = self.new_block();
        let ok_bb = self.new_block();
        let done_bb = self.new_block();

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
            let llen = Place::local(self.alloc_temp(int_ty.clone()), int_ty.clone());
            let rlen = Place::local(self.alloc_temp(int_ty.clone()), int_ty.clone());
            self.emit_assign(
                llen.clone(),
                Rvalue::Len {
                    place: lp.clone(),
                    container: len_c,
                },
            );
            self.emit_assign(
                rlen.clone(),
                Rvalue::Len {
                    place: rp.clone(),
                    container: len_c,
                },
            );
            let same_len = Place::local(self.alloc_temp(MirType::Bool), MirType::Bool);
            self.emit_assign(
                same_len.clone(),
                Rvalue::Binary {
                    op: BinaryOp::Eq,
                    lhs: Operand::Copy(llen.clone()),
                    rhs: Operand::Copy(rlen),
                    operand_ty: int_ty.clone(),
                    result_ty: MirType::Bool,
                },
            );
            let init_bb = self.new_block();
            self.terminate_branch(Operand::Copy(same_len), init_bb, ne_bb);
            self.switch_to(init_bb);
            (Operand::Copy(llen), idx_c)
        };

        let i_place = Place::local(self.alloc_temp(int_ty.clone()), int_ty.clone());
        self.emit_assign(
            i_place.clone(),
            Rvalue::Use(Operand::ConstInt(0, IntKind::Int)),
        );
        let loop_bb = self.new_block();
        let body_bb = self.new_block();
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
        self.terminate_branch(Operand::Copy(cond), body_bb, ok_bb);

        self.switch_to(body_bb);
        let elem_mir = self.lower_ty(elem_ty);
        let mut le = lp;
        le.projections.push(Projection::Index {
            index: Operand::Copy(i_place.clone()),
            container,
            elem_ty: elem_mir.clone(),
        });
        le.ty = elem_mir.clone();
        let mut re = rp;
        re.projections.push(Projection::Index {
            index: Operand::Copy(i_place.clone()),
            container,
            elem_ty: elem_mir.clone(),
        });
        re.ty = elem_mir;
        let eq_tmp = Place::local(self.alloc_temp(MirType::Bool), MirType::Bool);
        self.lower_custom_distinct_eq(
            elem_ty,
            Operand::Copy(le),
            Operand::Copy(re),
            eq_tmp.clone(),
            span,
        );
        let step_bb = self.new_block();
        self.terminate_branch(Operand::Copy(eq_tmp), step_bb, ne_bb);

        self.switch_to(step_bb);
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

        self.switch_to(ok_bb);
        self.emit_assign(dest.clone(), Rvalue::Use(Operand::ConstBool(true)));
        self.terminate(Terminator::Goto(done_bb));

        self.switch_to(ne_bb);
        self.emit_assign(dest, Rvalue::Use(Operand::ConstBool(false)));
        self.terminate(Terminator::Goto(done_bb));

        self.switch_to(done_bb);
    }

    fn lower_distinct_ref_eq(
        &mut self,
        ref_ty: &Type,
        inner: &Type,
        lhs: Operand,
        rhs: Operand,
        dest: Place,
        span: Span,
    ) {
        let lp = self.ensure_operand_place(lhs, ref_ty);
        let rp = self.ensure_operand_place(rhs, ref_ty);
        let inner_mir = self.lower_ty(inner);
        let same = Place::local(self.alloc_temp(MirType::Bool), MirType::Bool);
        self.emit_assign(
            same.clone(),
            Rvalue::RefSame {
                lhs: Operand::Copy(lp.clone()),
                rhs: Operand::Copy(rp.clone()),
                inner_ty: inner_mir.clone(),
            },
        );
        let ok_bb = self.new_block();
        let cmp_bb = self.new_block();
        let done_bb = self.new_block();
        self.terminate_branch(Operand::Copy(same), ok_bb, cmp_bb);

        self.switch_to(ok_bb);
        self.emit_assign(dest.clone(), Rvalue::Use(Operand::ConstBool(true)));
        self.terminate(Terminator::Goto(done_bb));

        self.switch_to(cmp_bb);
        let lv = Place::local(
            self.alloc_temp_no_drop(inner_mir.clone()),
            inner_mir.clone(),
        );
        let rv = Place::local(
            self.alloc_temp_no_drop(inner_mir.clone()),
            inner_mir.clone(),
        );
        self.emit_assign(
            lv.clone(),
            Rvalue::RefGet {
                place: lp,
                inner_ty: inner_mir.clone(),
            },
        );
        self.emit_assign(
            rv.clone(),
            Rvalue::RefGet {
                place: rp,
                inner_ty: inner_mir,
            },
        );
        self.lower_custom_distinct_eq(inner, Operand::Copy(lv), Operand::Copy(rv), dest, span);
        self.terminate(Terminator::Goto(done_bb));

        self.switch_to(done_bb);
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_distinct_result_eq(
        &mut self,
        res_ty: &Type,
        ok_ty: &Type,
        err_ty: &Type,
        lhs: Operand,
        rhs: Operand,
        dest: Place,
        span: Span,
    ) {
        let lp = self.ensure_operand_place(lhs, res_ty);
        let rp = self.ensure_operand_place(rhs, res_ty);
        let i32_ty = MirType::Int(IntKind::I32);
        let lt = Place::local(self.alloc_temp(i32_ty.clone()), i32_ty.clone());
        let rt = Place::local(self.alloc_temp(i32_ty.clone()), i32_ty.clone());
        self.emit_assign(lt.clone(), Rvalue::ReadTag(lp.clone()));
        self.emit_assign(rt.clone(), Rvalue::ReadTag(rp.clone()));

        let same_tag = Place::local(self.alloc_temp(MirType::Bool), MirType::Bool);
        self.emit_assign(
            same_tag.clone(),
            Rvalue::Binary {
                op: BinaryOp::Eq,
                lhs: Operand::Copy(lt.clone()),
                rhs: Operand::Copy(rt),
                operand_ty: i32_ty.clone(),
                result_ty: MirType::Bool,
            },
        );
        let tag_eq_bb = self.new_block();
        let ok_arm_bb = self.new_block();
        let err_arm_bb = self.new_block();
        let ne_bb = self.new_block();
        let done_bb = self.new_block();
        self.terminate_branch(Operand::Copy(same_tag), tag_eq_bb, ne_bb);

        self.switch_to(tag_eq_bb);
        let is_ok = Place::local(self.alloc_temp(MirType::Bool), MirType::Bool);
        self.emit_assign(
            is_ok.clone(),
            Rvalue::Binary {
                op: BinaryOp::Eq,
                lhs: Operand::Copy(lt),
                rhs: Operand::ConstInt(0, IntKind::I32),
                operand_ty: i32_ty,
                result_ty: MirType::Bool,
            },
        );
        self.terminate_branch(Operand::Copy(is_ok), ok_arm_bb, err_arm_bb);

        self.switch_to(ok_arm_bb);
        if *ok_ty == Type::Void {
            self.emit_assign(dest.clone(), Rvalue::Use(Operand::ConstBool(true)));
        } else {
            let ok_mir = self.lower_ty(ok_ty);
            let lpay = Place::local(self.alloc_temp_no_drop(ok_mir.clone()), ok_mir.clone());
            let rpay = Place::local(self.alloc_temp_no_drop(ok_mir.clone()), ok_mir);
            self.emit_assign(
                lpay.clone(),
                Rvalue::ReadPayload {
                    place: lp.clone(),
                    kind: PayloadKind::ResultOk,
                    field_idx: 0,
                    move_out: false,
                },
            );
            self.emit_assign(
                rpay.clone(),
                Rvalue::ReadPayload {
                    place: rp.clone(),
                    kind: PayloadKind::ResultOk,
                    field_idx: 0,
                    move_out: false,
                },
            );
            self.lower_custom_distinct_eq(
                ok_ty,
                Operand::Copy(lpay),
                Operand::Copy(rpay),
                dest.clone(),
                span,
            );
        }
        self.terminate(Terminator::Goto(done_bb));

        self.switch_to(err_arm_bb);
        if *err_ty == Type::Void {
            self.emit_assign(dest.clone(), Rvalue::Use(Operand::ConstBool(true)));
        } else {
            let err_mir = self.lower_ty(err_ty);
            let lpay = Place::local(self.alloc_temp_no_drop(err_mir.clone()), err_mir.clone());
            let rpay = Place::local(self.alloc_temp_no_drop(err_mir.clone()), err_mir);
            self.emit_assign(
                lpay.clone(),
                Rvalue::ReadPayload {
                    place: lp,
                    kind: PayloadKind::ResultErr,
                    field_idx: 0,
                    move_out: false,
                },
            );
            self.emit_assign(
                rpay.clone(),
                Rvalue::ReadPayload {
                    place: rp,
                    kind: PayloadKind::ResultErr,
                    field_idx: 0,
                    move_out: false,
                },
            );
            self.lower_custom_distinct_eq(
                err_ty,
                Operand::Copy(lpay),
                Operand::Copy(rpay),
                dest.clone(),
                span,
            );
        }
        self.terminate(Terminator::Goto(done_bb));

        self.switch_to(ne_bb);
        self.emit_assign(dest, Rvalue::Use(Operand::ConstBool(false)));
        self.terminate(Terminator::Goto(done_bb));

        self.switch_to(done_bb);
    }
}
