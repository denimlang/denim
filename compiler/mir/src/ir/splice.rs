//! Splicing lowered struct-rule check templates into a MIR function CFG.

use proto_sema::{ParamMode, Span};

use super::{
    BasicBlock, BlockId, CheckFact, FormatKind, MirCaptureInit, MirFn, MirLocal, MirLocalId,
    MirPrintPart, MirStmt, MirType, Operand, Place, PlaceBase, Projection, Rvalue, Terminator,
};

struct SpliceCtx<'a> {
    struct_place: &'a Place,
    local_base: usize,
    span: Span,
    line: u32,
}

impl SpliceCtx<'_> {
    fn remap_local(&self, id: MirLocalId) -> MirLocalId {
        debug_assert!(id.0 > 0, "placeholder local 0 must be remapped via place");
        MirLocalId(self.local_base + id.0 - 1)
    }

    fn remap_place(&self, place: &Place) -> Place {
        let projs: Vec<Projection> = place
            .projections
            .iter()
            .map(|p| match p {
                Projection::Field {
                    struct_id,
                    field_idx,
                    field_ty,
                } => Projection::Field {
                    struct_id: *struct_id,
                    field_idx: *field_idx,
                    field_ty: field_ty.clone(),
                },
                Projection::Index {
                    index,
                    elem_ty,
                    container,
                } => Projection::Index {
                    index: self.remap_operand(index),
                    elem_ty: elem_ty.clone(),
                    container: *container,
                },
                Projection::RefDeref { inner_ty } => Projection::RefDeref {
                    inner_ty: inner_ty.clone(),
                },
            })
            .collect();
        match place.base {
            PlaceBase::Local(MirLocalId(0)) => {
                let mut out = self.struct_place.clone();
                out.projections.extend(projs);
                out.ty = place.ty.clone();
                out
            }
            PlaceBase::Local(id) => Place {
                base: PlaceBase::Local(self.remap_local(id)),
                projections: projs,
                ty: place.ty.clone(),
            },
            PlaceBase::Deref(id) => Place {
                base: PlaceBase::Deref(self.remap_local(id)),
                projections: projs,
                ty: place.ty.clone(),
            },
            PlaceBase::Global(gid) => Place {
                base: PlaceBase::Global(gid),
                projections: projs,
                ty: place.ty.clone(),
            },
        }
    }

    fn remap_operand(&self, op: &Operand) -> Operand {
        match op {
            Operand::Copy(p) => Operand::Copy(self.remap_place(p)),
            Operand::Move(p) => Operand::Move(self.remap_place(p)),
            Operand::AddrOf(p) => Operand::AddrOf(self.remap_place(p)),
            Operand::ConstInt(v, k) => Operand::ConstInt(*v, *k),
            Operand::ConstBool(b) => Operand::ConstBool(*b),
            Operand::ConstString(s) => Operand::ConstString(s.clone()),
            Operand::ConstRef(cid) => Operand::ConstRef(*cid),
            Operand::FnRef(fid) => Operand::FnRef(*fid),
        }
    }

    fn remap_operands(&self, ops: &[Operand]) -> Vec<Operand> {
        ops.iter().map(|o| self.remap_operand(o)).collect()
    }

    fn remap_print_parts(&self, parts: &[MirPrintPart]) -> Vec<MirPrintPart> {
        parts
            .iter()
            .map(|p| match p {
                MirPrintPart::Literal(s) => MirPrintPart::Literal(s.clone()),
                MirPrintPart::Value {
                    operand,
                    ty,
                    debug_label,
                    spec,
                    format_fn,
                } => MirPrintPart::Value {
                    operand: self.remap_operand(operand),
                    ty: ty.clone(),
                    debug_label: debug_label.clone(),
                    spec: *spec,
                    format_fn: *format_fn,
                },
            })
            .collect()
    }

    fn remap_fact(&self, fact: &CheckFact) -> CheckFact {
        match fact {
            CheckFact::ArithNoOverflow { op, kind, lhs, rhs } => CheckFact::ArithNoOverflow {
                op: *op,
                kind: *kind,
                lhs: self.remap_operand(lhs),
                rhs: self.remap_operand(rhs),
            },
            CheckFact::NegNoOverflow { kind, operand } => CheckFact::NegNoOverflow {
                kind: *kind,
                operand: self.remap_operand(operand),
            },
            CheckFact::DivNoOverflow { kind, lhs, rhs } => CheckFact::DivNoOverflow {
                kind: *kind,
                lhs: self.remap_operand(lhs),
                rhs: self.remap_operand(rhs),
            },
            CheckFact::ShlNoOverflow { kind, lhs, rhs } => CheckFact::ShlNoOverflow {
                kind: *kind,
                lhs: self.remap_operand(lhs),
                rhs: self.remap_operand(rhs),
            },
            CheckFact::NonZero {
                kind,
                divisor,
                is_rem,
            } => CheckFact::NonZero {
                kind: *kind,
                divisor: self.remap_operand(divisor),
                is_rem: *is_rem,
            },
            CheckFact::ShiftInRange { kind, shift } => CheckFact::ShiftInRange {
                kind: *kind,
                shift: self.remap_operand(shift),
            },
            CheckFact::InBounds { index, len } => CheckFact::InBounds {
                index: self.remap_operand(index),
                len: self.remap_operand(len),
            },
            CheckFact::SliceInBounds {
                start,
                end,
                len,
                inclusive,
            } => CheckFact::SliceInBounds {
                start: self.remap_operand(start),
                end: self.remap_operand(end),
                len: self.remap_operand(len),
                inclusive: *inclusive,
            },
            CheckFact::InIntRange { value, from, to } => CheckFact::InIntRange {
                value: self.remap_operand(value),
                from: *from,
                to: *to,
            },
            CheckFact::Panic { parts } => CheckFact::Panic {
                parts: self.remap_print_parts(parts),
            },
            CheckFact::Assert {
                cond,
                is_test,
                message,
                walks_list,
                origin,
            } => CheckFact::Assert {
                cond: self.remap_operand(cond),
                is_test: *is_test,
                message: self.remap_print_parts(message),
                walks_list: *walks_list,
                origin: *origin,
            },
            CheckFact::DisjointRanges {
                a_start,
                a_end,
                a_incl,
                b_start,
                b_end,
                b_incl,
            } => CheckFact::DisjointRanges {
                a_start: self.remap_operand(a_start),
                a_end: self.remap_operand(a_end),
                a_incl: *a_incl,
                b_start: self.remap_operand(b_start),
                b_end: self.remap_operand(b_end),
                b_incl: *b_incl,
            },
        }
    }

    fn remap_rvalue(&self, rv: &Rvalue) -> Rvalue {
        match rv {
            Rvalue::Use(op) => Rvalue::Use(self.remap_operand(op)),
            Rvalue::Unary { op, operand, ty } => Rvalue::Unary {
                op: *op,
                operand: self.remap_operand(operand),
                ty: ty.clone(),
            },
            Rvalue::Binary {
                op,
                lhs,
                rhs,
                operand_ty,
                result_ty,
            } => Rvalue::Binary {
                op: *op,
                lhs: self.remap_operand(lhs),
                rhs: self.remap_operand(rhs),
                operand_ty: operand_ty.clone(),
                result_ty: result_ty.clone(),
            },
            Rvalue::Widen { operand, from, to } => Rvalue::Widen {
                operand: self.remap_operand(operand),
                from: *from,
                to: *to,
            },
            Rvalue::Convert { operand, from, to } => Rvalue::Convert {
                operand: self.remap_operand(operand),
                from: *from,
                to: *to,
            },
            Rvalue::ArrayToView {
                place,
                len,
                elem_ty,
            } => Rvalue::ArrayToView {
                place: self.remap_place(place),
                len: *len,
                elem_ty: elem_ty.clone(),
            },
            Rvalue::Slice {
                place,
                container,
                elem_ty,
                start,
                end,
                inclusive,
            } => Rvalue::Slice {
                place: self.remap_place(place),
                container: *container,
                elem_ty: elem_ty.clone(),
                start: self.remap_operand(start),
                end: self.remap_operand(end),
                inclusive: *inclusive,
            },
            Rvalue::Len { place, container } => Rvalue::Len {
                place: self.remap_place(place),
                container: *container,
            },
            Rvalue::ArrayLit { elem_ty, elems } => Rvalue::ArrayLit {
                elem_ty: elem_ty.clone(),
                elems: self.remap_operands(elems),
            },
            Rvalue::ArrayZero { len, elem_ty } => Rvalue::ArrayZero {
                len: *len,
                elem_ty: elem_ty.clone(),
            },
            Rvalue::StructLit { struct_id, fields } => Rvalue::StructLit {
                struct_id: *struct_id,
                fields: fields
                    .iter()
                    .map(|(i, op)| (*i, self.remap_operand(op)))
                    .collect(),
            },
            Rvalue::EnumLit {
                enum_id,
                variant_idx,
                args,
            } => Rvalue::EnumLit {
                enum_id: *enum_id,
                variant_idx: *variant_idx,
                args: self.remap_operands(args),
            },
            other => self.remap_rvalue_containers(other),
        }
    }

    fn remap_rvalue_containers(&self, rv: &Rvalue) -> Rvalue {
        match rv {
            Rvalue::OptionSome(op) => Rvalue::OptionSome(self.remap_operand(op)),
            Rvalue::OptionNone => Rvalue::OptionNone,
            Rvalue::ResultOk(op) => Rvalue::ResultOk(op.as_ref().map(|o| self.remap_operand(o))),
            Rvalue::ResultErr(op) => Rvalue::ResultErr(self.remap_operand(op)),
            Rvalue::ReadTag(p) => Rvalue::ReadTag(self.remap_place(p)),
            Rvalue::ReadPayload {
                place,
                kind,
                field_idx,
                move_out,
            } => Rvalue::ReadPayload {
                place: self.remap_place(place),
                kind: *kind,
                field_idx: *field_idx,
                move_out: *move_out,
            },
            Rvalue::AddrOfPayload {
                place,
                kind,
                field_idx,
            } => Rvalue::AddrOfPayload {
                place: self.remap_place(place),
                kind: *kind,
                field_idx: *field_idx,
            },
            Rvalue::ListToView { place, elem_ty } => Rvalue::ListToView {
                place: self.remap_place(place),
                elem_ty: elem_ty.clone(),
            },
            Rvalue::ListZero { elem_ty } => Rvalue::ListZero {
                elem_ty: elem_ty.clone(),
            },
            Rvalue::ListLit { elem_ty, elems } => Rvalue::ListLit {
                elem_ty: elem_ty.clone(),
                elems: self.remap_operands(elems),
            },
            Rvalue::TryListLit {
                elem_ty,
                elems,
                err_enum,
            } => Rvalue::TryListLit {
                elem_ty: elem_ty.clone(),
                elems: self.remap_operands(elems),
                err_enum: *err_enum,
            },
            Rvalue::ListPop { place, elem_ty } => Rvalue::ListPop {
                place: self.remap_place(place),
                elem_ty: elem_ty.clone(),
            },
            Rvalue::ListClone { place, elem_ty } => Rvalue::ListClone {
                place: self.remap_place(place),
                elem_ty: elem_ty.clone(),
            },
            Rvalue::ListTryClone {
                place,
                elem_ty,
                err_enum,
            } => Rvalue::ListTryClone {
                place: self.remap_place(place),
                elem_ty: elem_ty.clone(),
                err_enum: *err_enum,
            },
            Rvalue::ListTryPush {
                place,
                elem_ty,
                value,
                err_enum,
            } => Rvalue::ListTryPush {
                place: self.remap_place(place),
                elem_ty: elem_ty.clone(),
                value: self.remap_operand(value),
                err_enum: *err_enum,
            },
            Rvalue::ListTryReserve {
                place,
                elem_ty,
                cap,
                err_enum,
            } => Rvalue::ListTryReserve {
                place: self.remap_place(place),
                elem_ty: elem_ty.clone(),
                cap: self.remap_operand(cap),
                err_enum: *err_enum,
            },
            other => self.remap_rvalue_ref_sync(other),
        }
    }

    fn remap_rvalue_ref_sync(&self, rv: &Rvalue) -> Rvalue {
        match rv {
            Rvalue::RefNew { inner_ty, value } => Rvalue::RefNew {
                inner_ty: inner_ty.clone(),
                value: self.remap_operand(value),
            },
            Rvalue::RefClone { place, inner_ty } => Rvalue::RefClone {
                place: self.remap_place(place),
                inner_ty: inner_ty.clone(),
            },
            Rvalue::RefTryNew {
                inner_ty,
                value,
                err_enum,
            } => Rvalue::RefTryNew {
                inner_ty: inner_ty.clone(),
                value: self.remap_operand(value),
                err_enum: *err_enum,
            },
            Rvalue::ValueClone { place, ty } => Rvalue::ValueClone {
                place: self.remap_place(place),
                ty: ty.clone(),
            },
            Rvalue::ValueTryClone {
                place,
                ty,
                err_enum,
            } => Rvalue::ValueTryClone {
                place: self.remap_place(place),
                ty: ty.clone(),
                err_enum: *err_enum,
            },
            Rvalue::CloneIn { place, ty } => Rvalue::CloneIn {
                place: self.remap_place(place),
                ty: ty.clone(),
            },
            Rvalue::TryCloneIn {
                place,
                ty,
                err_enum,
            } => Rvalue::TryCloneIn {
                place: self.remap_place(place),
                ty: ty.clone(),
                err_enum: *err_enum,
            },
            Rvalue::RefGet { place, inner_ty } => Rvalue::RefGet {
                place: self.remap_place(place),
                inner_ty: inner_ty.clone(),
            },
            Rvalue::RefMakeMut { place, inner_ty } => Rvalue::RefMakeMut {
                place: self.remap_place(place),
                inner_ty: inner_ty.clone(),
            },
            Rvalue::RefTryMakeMut {
                place,
                inner_ty,
                err_enum,
            } => Rvalue::RefTryMakeMut {
                place: self.remap_place(place),
                inner_ty: inner_ty.clone(),
                err_enum: *err_enum,
            },
            Rvalue::RefSame { lhs, rhs, inner_ty } => Rvalue::RefSame {
                lhs: self.remap_operand(lhs),
                rhs: self.remap_operand(rhs),
                inner_ty: inner_ty.clone(),
            },
            Rvalue::WeakNew { place, inner_ty } => Rvalue::WeakNew {
                place: self.remap_place(place),
                inner_ty: inner_ty.clone(),
            },
            Rvalue::WeakUpgrade { place, inner_ty } => Rvalue::WeakUpgrade {
                place: self.remap_place(place),
                inner_ty: inner_ty.clone(),
            },
            Rvalue::WeakClone { place, inner_ty } => Rvalue::WeakClone {
                place: self.remap_place(place),
                inner_ty: inner_ty.clone(),
            },
            other => self.remap_rvalue_sync_closure(other),
        }
    }

    fn remap_rvalue_sync_closure(&self, rv: &Rvalue) -> Rvalue {
        match rv {
            Rvalue::AtomicNew { inner_ty, value } => Rvalue::AtomicNew {
                inner_ty: inner_ty.clone(),
                value: self.remap_operand(value),
            },
            Rvalue::AtomicLoad { place, inner_ty } => Rvalue::AtomicLoad {
                place: self.remap_place(place),
                inner_ty: inner_ty.clone(),
            },
            Rvalue::AtomicAdd {
                place,
                inner_ty,
                delta,
            } => Rvalue::AtomicAdd {
                place: self.remap_place(place),
                inner_ty: inner_ty.clone(),
                delta: self.remap_operand(delta),
            },
            Rvalue::LockNew { inner_ty, value } => Rvalue::LockNew {
                inner_ty: inner_ty.clone(),
                value: self.remap_operand(value),
            },
            Rvalue::LockGet { place, inner_ty } => Rvalue::LockGet {
                place: self.remap_place(place),
                inner_ty: inner_ty.clone(),
            },
            Rvalue::LockReplace {
                place,
                inner_ty,
                value,
            } => Rvalue::LockReplace {
                place: self.remap_place(place),
                inner_ty: inner_ty.clone(),
                value: self.remap_operand(value),
            },
            Rvalue::StdIntrinsic { kind, args, ret_ty } => Rvalue::StdIntrinsic {
                kind: *kind,
                args: self.remap_operands(args),
                ret_ty: ret_ty.clone(),
            },
            Rvalue::MakeClosure {
                fn_id,
                is_own,
                mutates_capture,
                captures,
                fn_ty,
            } => Rvalue::MakeClosure {
                fn_id: *fn_id,
                is_own: *is_own,
                mutates_capture: *mutates_capture,
                captures: captures
                    .iter()
                    .map(|c| MirCaptureInit {
                        operand: self.remap_operand(&c.operand),
                        outer_place: self.remap_place(&c.outer_place),
                        ty: c.ty.clone(),
                        mutable: c.mutable,
                        mutated: c.mutated,
                        by_move: c.by_move,
                        span: self.span,
                    })
                    .collect(),
                fn_ty: fn_ty.clone(),
            },
            Rvalue::Format { kind, parts } => Rvalue::Format {
                kind: match kind {
                    FormatKind::String => FormatKind::String,
                    FormatKind::StreamWrite { stream, ret_ty } => FormatKind::StreamWrite {
                        stream: self.remap_operand(stream),
                        ret_ty: ret_ty.clone(),
                    },
                    FormatKind::BuilderWrite {
                        builder,
                        fallible,
                        ret_ty,
                    } => FormatKind::BuilderWrite {
                        builder: self.remap_operand(builder),
                        fallible: *fallible,
                        ret_ty: ret_ty.clone(),
                    },
                    FormatKind::FmtWriter { writer } => FormatKind::FmtWriter {
                        writer: self.remap_operand(writer),
                    },
                },
                parts: self.remap_print_parts(parts),
            },
            _ => unreachable!("handled in remap_rvalue"),
        }
    }

    fn remap_stmt(&self, stmt: &MirStmt) -> Option<MirStmt> {
        let span = self.span;
        let line = self.line;
        Some(match stmt {
            MirStmt::Assign { place, rvalue, .. } => MirStmt::Assign {
                place: self.remap_place(place),
                rvalue: Box::new(self.remap_rvalue(rvalue)),
                span,
                line,
            },
            MirStmt::Check {
                kind,
                fact,
                proved,
                certified,
                check_id,
                template_check_idx,
                ..
            } => MirStmt::Check {
                kind: *kind,
                span,
                line,
                fact: Box::new(self.remap_fact(fact)),
                proved: *proved,
                certified: *certified,
                check_id: *check_id,
                template_check_idx: *template_check_idx,
            },
            MirStmt::Call {
                dest, callee, args, ..
            } => MirStmt::Call {
                dest: dest.as_ref().map(|p| self.remap_place(p)),
                callee: *callee,
                args: self.remap_operands(args),
                arg_spans: vec![span; args.len()],
                span,
                line,
            },
            MirStmt::CallIndirect {
                dest,
                callee,
                args,
                arg_modes,
                ret_ty,
                ..
            } => MirStmt::CallIndirect {
                dest: dest.as_ref().map(|p| self.remap_place(p)),
                callee: self.remap_operand(callee),
                args: self.remap_operands(args),
                arg_spans: vec![span; args.len()],
                arg_modes: arg_modes.clone(),
                ret_ty: ret_ty.clone(),
                span,
                line,
            },
            MirStmt::ConceptCall {
                dest,
                args,
                arg_modes,
                ..
            } => MirStmt::ConceptCall {
                dest: dest.as_ref().map(|p| self.remap_place(p)),
                args: self.remap_operands(args),
                arg_spans: vec![span; args.len()],
                arg_modes: arg_modes.clone(),
                span,
                line,
            },
            MirStmt::ListPush {
                place,
                elem_ty,
                value,
                ..
            } => MirStmt::ListPush {
                place: self.remap_place(place),
                elem_ty: elem_ty.clone(),
                value: self.remap_operand(value),
                span,
                line,
            },
            MirStmt::ListClear { place, elem_ty, .. } => MirStmt::ListClear {
                place: self.remap_place(place),
                elem_ty: elem_ty.clone(),
                span,
                line,
            },
            other => return self.remap_stmt_extra(other),
        })
    }

    fn remap_stmt_extra(&self, stmt: &MirStmt) -> Option<MirStmt> {
        let span = self.span;
        let line = self.line;
        Some(match stmt {
            MirStmt::ListTruncate {
                place,
                elem_ty,
                new_len,
                ..
            } => MirStmt::ListTruncate {
                place: self.remap_place(place),
                elem_ty: elem_ty.clone(),
                new_len: self.remap_operand(new_len),
                span,
                line,
            },
            MirStmt::ListReserve {
                place,
                elem_ty,
                cap,
                ..
            } => MirStmt::ListReserve {
                place: self.remap_place(place),
                elem_ty: elem_ty.clone(),
                cap: self.remap_operand(cap),
                span,
                line,
            },
            MirStmt::AtomicStore {
                place,
                inner_ty,
                value,
                ..
            } => MirStmt::AtomicStore {
                place: self.remap_place(place),
                inner_ty: inner_ty.clone(),
                value: self.remap_operand(value),
                span,
                line,
            },
            MirStmt::LockSet {
                place,
                inner_ty,
                value,
                ..
            } => MirStmt::LockSet {
                place: self.remap_place(place),
                inner_ty: inner_ty.clone(),
                value: self.remap_operand(value),
                span,
                line,
            },
            MirStmt::LoanStart { .. } | MirStmt::LoanEnd(_) => return None,
            MirStmt::LiveEnd { local } => MirStmt::LiveEnd {
                local: self.remap_local(*local),
            },
            MirStmt::Drop { place, ty } => MirStmt::Drop {
                place: self.remap_place(place),
                ty: ty.clone(),
            },
            MirStmt::ContextPush {
                kind,
                value,
                slot_id,
                holder,
                is_alloc_none,
            } => MirStmt::ContextPush {
                kind: *kind,
                value: self.remap_operand(value),
                slot_id: *slot_id,
                holder: holder.map(|h| self.remap_local(h)),
                is_alloc_none: *is_alloc_none,
            },
            MirStmt::ContextPop {
                kind,
                slot_id,
                prev_holder,
                prev_alloc_none,
            } => MirStmt::ContextPop {
                kind: *kind,
                slot_id: *slot_id,
                prev_holder: prev_holder.map(|h| self.remap_local(h)),
                prev_alloc_none: *prev_alloc_none,
            },
            MirStmt::Print {
                parts, to_stderr, ..
            } => MirStmt::Print {
                parts: self.remap_print_parts(parts),
                to_stderr: *to_stderr,
                span,
                line,
            },
            _ => unreachable!("handled in remap_stmt"),
        })
    }

    fn remap_terminator(&self, term: &Terminator, base_bb: usize, after_bb: BlockId) -> Terminator {
        match term {
            Terminator::Goto(b) => Terminator::Goto(BlockId(base_bb + b.0)),
            Terminator::Branch {
                cond,
                then_bb,
                else_bb,
                ..
            } => Terminator::Branch {
                cond: self.remap_operand(cond),
                then_bb: BlockId(base_bb + then_bb.0),
                else_bb: BlockId(base_bb + else_bb.0),
                line: self.line,
            },
            Terminator::Return(_) => Terminator::Goto(after_bb),
            Terminator::Unreachable => Terminator::Unreachable,
        }
    }
}

fn split_block_at(func: &mut MirFn, bb_idx: usize, stmt_idx: usize) -> BlockId {
    let tail_stmts = func.blocks[bb_idx].stmts.split_off(stmt_idx);
    let old_term = std::mem::replace(&mut func.blocks[bb_idx].terminator, Terminator::Unreachable);
    let old_term_line = func.blocks[bb_idx].term_line;
    let old_term_span = func.blocks[bb_idx].term_span;
    let alloc_holder = func.blocks[bb_idx].alloc_holder;
    let in_alloc_none = func.blocks[bb_idx].in_alloc_none;
    let after_bb = BlockId(func.blocks.len());
    func.blocks.push(BasicBlock {
        id: after_bb,
        stmts: tail_stmts,
        terminator: old_term,
        term_line: old_term_line,
        term_span: old_term_span,
        alloc_holder,
        in_alloc_none,
    });
    after_bb
}

/// Splices a lowered struct-rule check template (`Local(0)` = struct placeholder) into `func`
/// before `(bb_idx, stmt_idx)`, stamping `span` and `line` onto the spliced checks.
pub fn splice_self_check(
    func: &mut MirFn,
    bb_idx: usize,
    stmt_idx: usize,
    template: &MirFn,
    struct_place: &Place,
    span: Span,
    line: u32,
) {
    if template.blocks.is_empty() {
        return;
    }
    let local_base = func.locals.len();
    for l in template.locals.iter().skip(1) {
        let mut cloned = l.clone();
        let new_id = func.locals.len();
        cloned.id = MirLocalId(new_id);
        cloned.name = format!("_t_sr{new_id}");
        cloned.is_param = false;
        cloned.decl_span = span;
        cloned.decl_line = line;
        func.locals.push(cloned);
    }
    let ctx = SpliceCtx {
        struct_place,
        local_base,
        span,
        line,
    };

    if template.blocks.len() == 1
        && matches!(template.blocks[0].terminator, Terminator::Return(_))
        && template.test_assert_regions.is_empty()
    {
        let stmts: Vec<MirStmt> = template.blocks[0]
            .stmts
            .iter()
            .filter_map(|s| ctx.remap_stmt(s))
            .collect();
        func.blocks[bb_idx].stmts.splice(stmt_idx..stmt_idx, stmts);
        return;
    }

    let alloc_holder = func.blocks[bb_idx].alloc_holder;
    let in_alloc_none = func.blocks[bb_idx].in_alloc_none;
    let after_bb = split_block_at(func, bb_idx, stmt_idx);
    let base_bb = func.blocks.len();
    for (i, tbb) in template.blocks.iter().enumerate() {
        let stmts: Vec<MirStmt> = tbb.stmts.iter().filter_map(|s| ctx.remap_stmt(s)).collect();
        let terminator = ctx.remap_terminator(&tbb.terminator, base_bb, after_bb);
        func.blocks.push(BasicBlock {
            id: BlockId(base_bb + i),
            stmts,
            terminator,
            term_line: line,
            term_span: span,
            alloc_holder,
            in_alloc_none,
        });
    }
    for &(entry, after) in &template.test_assert_regions {
        func.test_assert_regions
            .push((BlockId(base_bb + entry.0), BlockId(base_bb + after.0)));
    }
    func.blocks[bb_idx].terminator = Terminator::Goto(BlockId(base_bb));
    func.blocks[bb_idx].term_line = line;
    func.blocks[bb_idx].term_span = span;
}

/// Allocates a `bool` guard temporary in `func` for a conditional lend-end check.
pub fn alloc_guard_flag(func: &mut MirFn, span: Span, line: u32) -> MirLocalId {
    let flag_id = MirLocalId(func.locals.len());
    func.locals.push(MirLocal {
        id: flag_id,
        name: format!("_t_lg{}", flag_id.0),
        ty: MirType::Bool,
        is_param: false,
        is_temp: true,
        is_mut: true,
        mode: ParamMode::Read,
        is_ghost: false,
        is_with_loan: false,
        is_borrowed: false,
        decl_depth: 1,
        source_expr: None,
        decl_span: span,
        decl_line: line,
    });
    flag_id
}

/// Builds `flag_id = value` for a guard temporary allocated by `alloc_guard_flag`.
#[must_use]
pub fn assign_guard_flag_stmt(flag_id: MirLocalId, value: bool, span: Span, line: u32) -> MirStmt {
    MirStmt::Assign {
        place: Place::local(flag_id, MirType::Bool),
        rvalue: Box::new(Rvalue::Use(Operand::ConstBool(value))),
        span,
        line,
    }
}

/// Splices `template` at `(bb_idx, stmt_idx)` behind `if flag_id { ... }`.
#[allow(clippy::too_many_arguments)]
pub fn splice_guarded_self_check(
    func: &mut MirFn,
    bb_idx: usize,
    stmt_idx: usize,
    flag_id: MirLocalId,
    template: &MirFn,
    struct_place: &Place,
    span: Span,
    line: u32,
) {
    let alloc_holder = func.blocks[bb_idx].alloc_holder;
    let in_alloc_none = func.blocks[bb_idx].in_alloc_none;
    let after_bb = split_block_at(func, bb_idx, stmt_idx);
    let check_bb = BlockId(func.blocks.len());
    func.blocks.push(BasicBlock {
        id: check_bb,
        stmts: vec![assign_guard_flag_stmt(flag_id, false, span, line)],
        terminator: Terminator::Goto(after_bb),
        term_line: line,
        term_span: span,
        alloc_holder,
        in_alloc_none,
    });
    func.blocks[bb_idx].terminator = Terminator::Branch {
        cond: Operand::Copy(Place::local(flag_id, MirType::Bool)),
        then_bb: check_bb,
        else_bb: after_bb,
        line,
    };
    func.blocks[bb_idx].term_line = line;
    func.blocks[bb_idx].term_span = span;
    splice_self_check(func, check_bb.0, 1, template, struct_place, span, line);
}
