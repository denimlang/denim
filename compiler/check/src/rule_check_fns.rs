//! Checks that each generated rule check function has exactly the body its rule asks for.

use denim_mir::{
    AssertOrigin, BasicBlock, BinaryOp, BlockId, CheckFact, CheckKind, IndexContainer, IntKind,
    LenContainer, MirElemBoundSpec, MirElemRuleSpec, MirFn, MirLocalId, MirModule, MirRuleCmpOp,
    MirStmt, MirStruct, MirStructBound, MirStructRule, MirType, Operand, ParamMode, Place,
    Projection, Rvalue, Span, StructId, Terminator,
};

use crate::{CheckError, effective_span};

pub(crate) fn verify_elem_rule_check_fn(source: &str, func: &MirFn, errors: &mut Vec<CheckError>) {
    let Some(ref spec) = func.rule_check_elem else {
        return;
    };
    let matches = expected_elem_check_body(func, spec)
        .is_some_and(|expected| bodies_match(&func.blocks, &expected));
    if !matches {
        errors.push(CheckError::new(
            "element rule check function body does not match rule",
            effective_span(source, func.span, func.decl_line),
        ));
    }
}

pub(crate) fn verify_coll_rule_check_fn(source: &str, func: &MirFn, errors: &mut Vec<CheckError>) {
    let Some(ref spec) = func.rule_check_coll else {
        return;
    };
    let matches = expected_coll_check_body(func, spec)
        .is_some_and(|expected| bodies_match(&func.blocks, &expected));
    if !matches {
        errors.push(CheckError::new(
            "collection element rule check function body does not match rule",
            effective_span(source, func.span, func.decl_line),
        ));
    }
}

pub(crate) fn verify_struct_rule_check_fn(
    source: &str,
    mir: &MirModule,
    func: &MirFn,
    errors: &mut Vec<CheckError>,
) {
    let Some(struct_id) = func.rule_check_struct else {
        return;
    };
    let matches = expected_struct_check_body(mir, func, struct_id)
        .is_some_and(|expected| bodies_match(&func.blocks, &expected));
    if !matches {
        errors.push(CheckError::new(
            "struct rule check function body does not match rule",
            effective_span(source, func.span, func.decl_line),
        ));
    }
}

fn expected_elem_check_body(func: &MirFn, spec: &MirElemRuleSpec) -> Option<Vec<BasicBlock>> {
    if !params_are_read_prefix(func, 1) {
        return None;
    }
    let elem_ty = func.locals[0].ty.clone();
    let elem_op = Operand::Copy(Place::local(MirLocalId(0), elem_ty.clone()));
    let mut next_local = func.params.len();
    let mut stmts = Vec::new();
    let cond =
        push_elem_rule_cond_stmts(spec, &elem_op, &elem_ty, func, &mut next_local, &mut stmts)?;
    stmts.push(assert_stmt(
        cond,
        false,
        AssertOrigin::ElemRule {
            rule_span: Span::new(0, 0),
        },
    ));
    Some(vec![make_block(0, stmts, Terminator::Return(None))])
}

fn expected_coll_check_body(func: &MirFn, spec: &MirElemRuleSpec) -> Option<Vec<BasicBlock>> {
    if !params_are_read_prefix(func, 1) {
        return None;
    }
    let coll_ty = func.locals[0].ty.clone();
    let (container, len_container, elem_ty) = collection_info(&coll_ty)?;
    let int_ty = MirType::Int(IntKind::Int);
    let mut next_local = func.params.len();
    let len_id = alloc_typed_local(func, &mut next_local, &int_ty)?;
    let idx_id = alloc_typed_local(func, &mut next_local, &int_ty)?;
    let cond_id = alloc_typed_local(func, &mut next_local, &MirType::Bool)?;
    let elem_id = alloc_typed_local(func, &mut next_local, &elem_ty)?;

    let coll_place = Place::local(MirLocalId(0), coll_ty);
    let len_place = Place::local(len_id, int_ty.clone());
    let idx_place = Place::local(idx_id, int_ty.clone());
    let cond_place = Place::local(cond_id, MirType::Bool);
    let elem_place = Place::local(elem_id, elem_ty.clone());

    let entry_stmts = vec![
        assign_stmt(
            len_place.clone(),
            Rvalue::Len {
                place: coll_place.clone(),
                container: len_container,
            },
        ),
        assign_stmt(
            idx_place.clone(),
            Rvalue::Use(Operand::ConstInt(0, IntKind::Int)),
        ),
    ];
    let header_stmts = vec![assign_stmt(
        cond_place.clone(),
        Rvalue::Binary {
            op: BinaryOp::Lt,
            lhs: Operand::Copy(idx_place.clone()),
            rhs: Operand::Copy(len_place),
            operand_ty: int_ty.clone(),
            result_ty: MirType::Bool,
        },
    )];

    let mut indexed_place = coll_place;
    indexed_place.projections.push(Projection::Index {
        index: Operand::Copy(idx_place.clone()),
        elem_ty: elem_ty.clone(),
        container,
    });
    indexed_place.ty = elem_ty.clone();

    let elem_op = Operand::Copy(elem_place.clone());
    let mut body_stmts = vec![assign_stmt(
        elem_place,
        Rvalue::Use(Operand::Copy(indexed_place)),
    )];
    let rule_cond = push_elem_rule_cond_stmts(
        spec,
        &elem_op,
        &elem_ty,
        func,
        &mut next_local,
        &mut body_stmts,
    )?;
    body_stmts.push(assert_stmt(
        rule_cond,
        true,
        AssertOrigin::ElemRule {
            rule_span: Span::new(0, 0),
        },
    ));
    body_stmts.push(assign_stmt(
        idx_place.clone(),
        Rvalue::Binary {
            op: BinaryOp::Add,
            lhs: Operand::Copy(idx_place),
            rhs: Operand::ConstInt(1, IntKind::Int),
            operand_ty: int_ty.clone(),
            result_ty: int_ty,
        },
    ));

    Some(vec![
        make_block(0, entry_stmts, Terminator::Goto(BlockId(1))),
        make_block(
            1,
            header_stmts,
            Terminator::Branch {
                cond: Operand::Copy(cond_place),
                then_bb: BlockId(2),
                else_bb: BlockId(3),
                line: 0,
            },
        ),
        make_block(2, body_stmts, Terminator::Goto(BlockId(1))),
        make_block(3, Vec::new(), Terminator::Return(None)),
    ])
}

struct StructBodyBuilder<'a> {
    mir: &'a MirModule,
    st: &'a MirStruct,
    func: &'a MirFn,
    blocks: Vec<BasicBlock>,
    cur_bb: usize,
    next_local: usize,
    terminated: bool,
}

impl StructBodyBuilder<'_> {
    fn origin(&self) -> AssertOrigin {
        AssertOrigin::StructInvariant {
            struct_id: self.st.id,
            rule_span: Span::new(0, 0),
        }
    }

    fn resolve_bound(&mut self, bound: &MirStructBound) -> Option<Operand> {
        let stmts = &mut self.blocks[self.cur_bb].stmts;
        resolve_struct_bound(
            self.mir,
            self.st,
            self.func,
            bound,
            &mut self.next_local,
            stmts,
        )
    }

    fn push_rule(&mut self, rule: &MirStructRule) -> Option<()> {
        match rule {
            MirStructRule::FieldCmp { field_idx, op, rhs } => {
                self.push_field_cmp(*field_idx, *op, rhs)
            }
            MirStructRule::FieldRange {
                field_idx,
                lo,
                hi,
                inclusive,
            } => self.push_field_range(*field_idx, lo, hi, *inclusive),
            MirStructRule::FieldElem {
                field_idx,
                callee,
                spec,
                extra_args,
            } => self.push_field_elem(*field_idx, *callee, spec, extra_args),
            MirStructRule::Invariant {
                head_stmts,
                head_terminator,
                tail_blocks,
                continue_block,
                local_count,
            } => {
                self.blocks[self.cur_bb]
                    .stmts
                    .extend(head_stmts.iter().cloned());
                if let Some(term) = head_terminator {
                    self.blocks[self.cur_bb].terminator = term.clone();
                    self.blocks.extend(tail_blocks.iter().cloned());
                    if let Some(next_bb) = continue_block {
                        if next_bb.0 >= self.blocks.len() {
                            return None;
                        }
                        self.cur_bb = next_bb.0;
                    } else {
                        self.terminated = true;
                    }
                }
                self.next_local += *local_count;
                Some(())
            }
        }
    }

    fn push_field_cmp(
        &mut self,
        field_idx: usize,
        op: MirRuleCmpOp,
        rhs: &MirStructBound,
    ) -> Option<()> {
        let (field_place, field_ty) = struct_field_place(self.st, field_idx)?;
        let rhs_op = self.resolve_bound(rhs)?;
        let cond = push_bool_binop(
            self.func,
            &mut self.next_local,
            &mut self.blocks[self.cur_bb].stmts,
            cmp_op_to_binary(op),
            Operand::Copy(field_place),
            rhs_op,
            field_ty,
        )?;
        let origin = self.origin();
        self.blocks[self.cur_bb]
            .stmts
            .push(assert_stmt(cond, false, origin));
        Some(())
    }

    fn push_field_range(
        &mut self,
        field_idx: usize,
        lo: &MirStructBound,
        hi: &MirStructBound,
        inclusive: bool,
    ) -> Option<()> {
        let (field_place, field_ty) = struct_field_place(self.st, field_idx)?;
        let lo_op = self.resolve_bound(lo)?;
        let hi_op = self.resolve_bound(hi)?;
        let origin = self.origin();
        let stmts = &mut self.blocks[self.cur_bb].stmts;
        let c1 = push_bool_binop(
            self.func,
            &mut self.next_local,
            stmts,
            BinaryOp::GtEq,
            Operand::Copy(field_place.clone()),
            lo_op,
            field_ty.clone(),
        )?;
        let hi_binop = if inclusive {
            BinaryOp::LtEq
        } else {
            BinaryOp::Lt
        };
        let c2 = push_bool_binop(
            self.func,
            &mut self.next_local,
            stmts,
            hi_binop,
            Operand::Copy(field_place),
            hi_op,
            field_ty,
        )?;
        let cond = push_bool_binop(
            self.func,
            &mut self.next_local,
            stmts,
            BinaryOp::And,
            c1,
            c2,
            MirType::Bool,
        )?;
        stmts.push(assert_stmt(cond, false, origin));
        Some(())
    }

    fn push_field_elem(
        &mut self,
        field_idx: usize,
        callee: denim_mir::FnId,
        spec: &MirElemRuleSpec,
        extra_args: &[MirStructBound],
    ) -> Option<()> {
        let (field_place, field_ty) = struct_field_place(self.st, field_idx)?;
        let callee_fn = self.mir.functions.get(callee.0)?;
        if callee_fn.rule_check_coll.as_ref() != Some(spec) {
            return None;
        }
        if callee_fn.params.len() != 1 + extra_args.len() {
            return None;
        }
        if callee_fn.locals.first().map(|l| &l.ty) != Some(&field_ty) {
            return None;
        }
        let mut args = Vec::with_capacity(1 + extra_args.len());
        args.push(Operand::Copy(field_place));
        for arg in extra_args {
            args.push(self.resolve_bound(arg)?);
        }
        self.blocks[self.cur_bb].stmts.push(MirStmt::Call {
            dest: None,
            callee,
            args,
            arg_spans: Vec::new(),
            span: Span::new(0, 0),
            line: 0,
        });
        Some(())
    }
}

fn expected_struct_check_body(
    mir: &MirModule,
    func: &MirFn,
    struct_id: StructId,
) -> Option<Vec<BasicBlock>> {
    if !params_are_read_prefix(func, 1) || func.params.len() != 1 {
        return None;
    }
    if func.locals[0].ty != MirType::Struct(struct_id) {
        return None;
    }
    let st = mir.structs.get(struct_id.0)?;
    if st.rules.is_empty() || st.rule_check_fn != Some(func.id) {
        return None;
    }
    let mut builder = StructBodyBuilder {
        mir,
        st,
        func,
        blocks: vec![make_block(0, Vec::new(), Terminator::Return(None))],
        cur_bb: 0,
        next_local: 1,
        terminated: false,
    };
    for rule in &st.rules {
        if builder.terminated {
            return None;
        }
        builder.push_rule(rule)?;
    }
    if !builder.terminated {
        builder.blocks[builder.cur_bb].terminator = Terminator::Return(None);
    }
    Some(builder.blocks)
}

fn params_are_read_prefix(func: &MirFn, min_params: usize) -> bool {
    func.return_type == MirType::Void
        && func.params.len() >= min_params
        && func.param_modes.len() == func.params.len()
        && func.param_modes.iter().all(|m| *m == ParamMode::Read)
        && func
            .params
            .iter()
            .enumerate()
            .all(|(i, id)| id.0 == i && i < func.locals.len())
}

fn alloc_typed_local(
    func: &MirFn,
    next_local: &mut usize,
    expected_ty: &MirType,
) -> Option<MirLocalId> {
    let idx = *next_local;
    let local = func.locals.get(idx)?;
    if local.ty != *expected_ty {
        return None;
    }
    *next_local = idx + 1;
    Some(MirLocalId(idx))
}

fn push_bool_binop(
    func: &MirFn,
    next_local: &mut usize,
    stmts: &mut Vec<MirStmt>,
    op: BinaryOp,
    lhs: Operand,
    rhs: Operand,
    operand_ty: MirType,
) -> Option<Operand> {
    let id = alloc_typed_local(func, next_local, &MirType::Bool)?;
    let place = Place::local(id, MirType::Bool);
    stmts.push(assign_stmt(
        place.clone(),
        Rvalue::Binary {
            op,
            lhs,
            rhs,
            operand_ty,
            result_ty: MirType::Bool,
        },
    ));
    Some(Operand::Copy(place))
}

fn push_elem_rule_cond_stmts(
    spec: &MirElemRuleSpec,
    elem_op: &Operand,
    elem_ty: &MirType,
    func: &MirFn,
    next_local: &mut usize,
    stmts: &mut Vec<MirStmt>,
) -> Option<Operand> {
    let elem_int_kind = elem_ty.as_int().unwrap_or(IntKind::Int);
    let resolve_bound = |bound: MirElemBoundSpec| -> Option<Operand> {
        match bound {
            MirElemBoundSpec::Int(v) => Some(Operand::ConstInt(v, elem_int_kind)),
            MirElemBoundSpec::Param(idx) => {
                if idx == 0 || idx >= func.params.len() {
                    return None;
                }
                let ty = func.locals.get(idx)?.ty.clone();
                Some(Operand::Copy(Place::local(MirLocalId(idx), ty)))
            }
        }
    };
    match spec {
        MirElemRuleSpec::Cmp { op, rhs } => push_bool_binop(
            func,
            next_local,
            stmts,
            cmp_op_to_binary(*op),
            elem_op.clone(),
            resolve_bound(*rhs)?,
            elem_ty.clone(),
        ),
        MirElemRuleSpec::Range { lo, hi, inclusive } => {
            let c1 = push_bool_binop(
                func,
                next_local,
                stmts,
                BinaryOp::GtEq,
                elem_op.clone(),
                resolve_bound(*lo)?,
                elem_ty.clone(),
            )?;
            let hi_op = if *inclusive {
                BinaryOp::LtEq
            } else {
                BinaryOp::Lt
            };
            let c2 = push_bool_binop(
                func,
                next_local,
                stmts,
                hi_op,
                elem_op.clone(),
                resolve_bound(*hi)?,
                elem_ty.clone(),
            )?;
            push_bool_binop(
                func,
                next_local,
                stmts,
                BinaryOp::And,
                c1,
                c2,
                MirType::Bool,
            )
        }
    }
}

fn struct_field_place(st: &MirStruct, field_idx: usize) -> Option<(Place, MirType)> {
    let field_ty = st.fields.get(field_idx)?.ty.clone();
    let mut place = Place::local(MirLocalId(0), MirType::Struct(st.id));
    place.projections.push(Projection::Field {
        struct_id: st.id,
        field_idx,
        field_ty: field_ty.clone(),
    });
    place.ty = field_ty.clone();
    Some((place, field_ty))
}

fn resolve_struct_bound(
    mir: &MirModule,
    st: &MirStruct,
    func: &MirFn,
    bound: &MirStructBound,
    next_local: &mut usize,
    stmts: &mut Vec<MirStmt>,
) -> Option<Operand> {
    match bound {
        MirStructBound::Int(v, kind) => Some(Operand::ConstInt(*v, *kind)),
        MirStructBound::Const(cid) => Some(Operand::ConstRef(*cid)),
        MirStructBound::Field(field_idx) => {
            let (place, field_ty) = struct_field_place(st, *field_idx)?;
            if field_ty.is_copy(&mir.structs, &mir.enums) {
                let id = alloc_typed_local(func, next_local, &field_ty)?;
                let temp = Place::local(id, field_ty);
                stmts.push(assign_stmt(temp.clone(), Rvalue::Use(Operand::Copy(place))));
                Some(Operand::Copy(temp))
            } else {
                Some(Operand::Copy(place))
            }
        }
    }
}

fn collection_info(ty: &MirType) -> Option<(IndexContainer, LenContainer, MirType)> {
    match ty {
        MirType::Array { len, elem } => Some((
            IndexContainer::FixedArray(*len),
            LenContainer::FixedArray(*len),
            (**elem).clone(),
        )),
        MirType::View { elem } => {
            Some((IndexContainer::View, LenContainer::View, (**elem).clone()))
        }
        MirType::List { elem } => {
            Some((IndexContainer::List, LenContainer::List, (**elem).clone()))
        }
        _ => None,
    }
}

fn cmp_op_to_binary(op: MirRuleCmpOp) -> BinaryOp {
    match op {
        MirRuleCmpOp::Eq => BinaryOp::Eq,
        MirRuleCmpOp::NotEq => BinaryOp::NotEq,
        MirRuleCmpOp::Lt => BinaryOp::Lt,
        MirRuleCmpOp::LtEq => BinaryOp::LtEq,
        MirRuleCmpOp::Gt => BinaryOp::Gt,
        MirRuleCmpOp::GtEq => BinaryOp::GtEq,
    }
}

fn make_block(id: usize, stmts: Vec<MirStmt>, terminator: Terminator) -> BasicBlock {
    BasicBlock {
        id: BlockId(id),
        stmts,
        terminator,
        term_line: 0,
        term_span: Span::new(0, 0),
        alloc_holder: None,
        in_alloc_none: false,
    }
}

fn assign_stmt(place: Place, rvalue: Rvalue) -> MirStmt {
    MirStmt::Assign {
        place,
        rvalue: Box::new(rvalue),
        span: Span::new(0, 0),
        line: 0,
    }
}

fn assert_stmt(cond: Operand, walks_list: bool, origin: AssertOrigin) -> MirStmt {
    MirStmt::Check {
        kind: CheckKind::Assert,
        span: Span::new(0, 0),
        line: 0,
        fact: Box::new(CheckFact::Assert {
            cond,
            is_test: false,
            message: Vec::new(),
            walks_list,
            origin,
        }),
        proved: false,
        certified: false,
        check_id: 0,
        template_check_idx: None,
    }
}

fn bodies_match(actual: &[BasicBlock], expected: &[BasicBlock]) -> bool {
    actual.len() == expected.len()
        && actual.iter().zip(expected.iter()).all(|(a, e)| {
            a.id == e.id
                && a.stmts.len() == e.stmts.len()
                && a.stmts
                    .iter()
                    .zip(e.stmts.iter())
                    .all(|(sa, se)| stmts_match(sa, se))
                && terminators_match(&a.terminator, &e.terminator)
        })
}

fn stmts_match(a: &MirStmt, b: &MirStmt) -> bool {
    match (a, b) {
        (
            MirStmt::Assign {
                place: pa,
                rvalue: ra,
                ..
            },
            MirStmt::Assign {
                place: pb,
                rvalue: rb,
                ..
            },
        ) => pa == pb && ra == rb,
        (
            MirStmt::Check {
                kind: ka, fact: fa, ..
            },
            MirStmt::Check {
                kind: kb, fact: fb, ..
            },
        ) => ka == kb && check_facts_match(fa, fb),
        (
            MirStmt::Call {
                dest: da,
                callee: ca,
                args: aa,
                ..
            },
            MirStmt::Call {
                dest: db,
                callee: cb,
                args: ab,
                ..
            },
        ) => da == db && ca == cb && aa == ab,
        (
            MirStmt::CallIndirect {
                dest: da,
                callee: ca,
                args: aa,
                arg_modes: ma,
                ret_ty: ra,
                ..
            },
            MirStmt::CallIndirect {
                dest: db,
                callee: cb,
                args: ab,
                arg_modes: mb,
                ret_ty: rb,
                ..
            },
        ) => da == db && ca == cb && aa == ab && ma == mb && ra == rb,
        (
            MirStmt::LoanStart {
                loan_id: la,
                holder: ha,
                target: ta,
                mutable: ma,
                kind: ka,
                ..
            },
            MirStmt::LoanStart {
                loan_id: lb,
                holder: hb,
                target: tb,
                mutable: mb,
                kind: kb,
                ..
            },
        ) => la == lb && ha == hb && ta == tb && ma == mb && ka == kb,
        (MirStmt::LoanEnd(x), MirStmt::LoanEnd(y)) => x == y,
        (MirStmt::LiveEnd { local: x }, MirStmt::LiveEnd { local: y }) => x == y,
        (MirStmt::Drop { place: pa, ty: ta }, MirStmt::Drop { place: pb, ty: tb }) => {
            pa == pb && ta == tb
        }
        (MirStmt::ContextPush { .. }, MirStmt::ContextPush { .. })
        | (MirStmt::ContextPop { .. }, MirStmt::ContextPop { .. }) => a == b,
        _ => false,
    }
}

fn check_facts_match(a: &CheckFact, b: &CheckFact) -> bool {
    match (a, b) {
        (
            CheckFact::Assert {
                cond: ca,
                is_test: ta,
                walks_list: wa,
                origin: oa,
                ..
            },
            CheckFact::Assert {
                cond: cb,
                is_test: tb,
                walks_list: wb,
                origin: ob,
                ..
            },
        ) => ca == cb && ta == tb && wa == wb && origins_match(*oa, *ob),
        _ => a == b,
    }
}

fn origins_match(a: AssertOrigin, b: AssertOrigin) -> bool {
    match (a, b) {
        (AssertOrigin::ElemRule { .. }, AssertOrigin::ElemRule { .. })
        | (AssertOrigin::CalleePromise { .. }, AssertOrigin::CalleePromise { .. })
        | (AssertOrigin::LoopTermination { .. }, AssertOrigin::LoopTermination { .. }) => true,
        (
            AssertOrigin::StructInvariant { struct_id: sa, .. },
            AssertOrigin::StructInvariant { struct_id: sb, .. },
        ) => sa == sb,
        (
            AssertOrigin::EnumFieldRule { enum_id: ea, .. },
            AssertOrigin::EnumFieldRule { enum_id: eb, .. },
        ) => ea == eb,
        (
            AssertOrigin::CallerReq {
                callee: ca,
                inferred: ia,
                ..
            },
            AssertOrigin::CallerReq {
                callee: cb,
                inferred: ib,
                ..
            },
        ) => ca == cb && ia == ib,
        _ => a == b,
    }
}

fn terminators_match(a: &Terminator, b: &Terminator) -> bool {
    match (a, b) {
        (Terminator::Goto(x), Terminator::Goto(y)) => x == y,
        (
            Terminator::Branch {
                cond: ca,
                then_bb: ta,
                else_bb: ea,
                ..
            },
            Terminator::Branch {
                cond: cb,
                then_bb: tb,
                else_bb: eb,
                ..
            },
        ) => ca == cb && ta == tb && ea == eb,
        (Terminator::Return(x), Terminator::Return(y)) => x == y,
        (Terminator::Unreachable, Terminator::Unreachable) => true,
        _ => false,
    }
}
