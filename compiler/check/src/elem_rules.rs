//! Checks that every write to a collection with an element rule is followed by the rule check it needs.

#![forbid(unsafe_code)]

use std::collections::{HashMap, HashSet, VecDeque};

use denim_mir::{
    BlockId, LoanKind, MirConstInit, MirElemBoundSpec, MirElemRule, MirElemRuleSpec, MirFn,
    MirLocalId, MirModule, MirRuleBound, MirRuleCmpOp, MirStmt, MirType, Operand, ParamMode, Place,
    PlaceBase, Projection, Rvalue, Span, Terminator,
};

use crate::{CheckError, CheckFix, effective_span};

#[derive(Copy, Clone, PartialEq, Eq, Hash)]
struct StmtPos {
    block: usize,
    stmt: usize,
}

#[derive(Copy, Clone)]
struct StmtLoc {
    pos: StmtPos,
    span: Span,
    line: u32,
}

#[derive(Clone, PartialEq)]
enum ActiveLoanKind {
    Collection { rule: MirElemRule, mutable: bool },
    Element { rule: MirElemRule, mutable: bool },
}

#[derive(Clone)]
struct LoanRecord {
    start_pos: StmtPos,
    holder: MirLocalId,
    target: Place,
    mutable: bool,
    loan_kind: LoanKind,
    span: Span,
    line: u32,
    kind: Option<ActiveLoanKind>,
    reachable_ends: Vec<StmtPos>,
    escapes_unchecked: bool,
}

#[derive(Clone)]
enum PlaceRole {
    None,
    Collection {
        rule: MirElemRule,
        readonly_loan: bool,
    },
    Element {
        rule: MirElemRule,
        readonly_loan: bool,
    },
    VerifiedElemLoanDeref {
        rule: MirElemRule,
    },
}

enum CheckTarget<'a> {
    Operand(&'a Operand),
    ConstInt(i128),
    LoanEnd {
        holder: MirLocalId,
        target: &'a Place,
    },
}

struct CallSite<'a> {
    dest: Option<&'a Place>,
    callee_index: Option<usize>,
    args: &'a [Operand],
    arg_spans: &'a [Span],
    arg_modes: Option<&'a [ParamMode]>,
    span: Span,
    line: u32,
}

#[derive(Clone, PartialEq, Eq)]
enum LocalFacts {
    Empty,
    Rules(Vec<MirElemRule>),
}

type FactMap = HashMap<MirLocalId, LocalFacts>;

struct ElemRuleChecker<'a> {
    source: &'a str,
    mir: &'a MirModule,
    func: &'a MirFn,
    predecessors: Vec<Vec<usize>>,
    loans: Vec<LoanRecord>,
    active_at: HashMap<StmtPos, Vec<usize>>,
    candidate_rules: Vec<MirElemRule>,
    block_in: Vec<Option<FactMap>>,
}

pub(crate) fn check_fn_elem_rules(
    source: &str,
    mir: &MirModule,
    fn_index: usize,
    errors: &mut Vec<CheckError>,
) {
    let Some(func) = mir.functions.get(fn_index) else {
        return;
    };
    if func.is_generic_template || func.blocks.is_empty() {
        return;
    }
    if func.rule_check_elem.is_some() {
        crate::rule_check_fns::verify_elem_rule_check_fn(source, func, errors);
        return;
    }
    if func.rule_check_coll.is_some() {
        crate::rule_check_fns::verify_coll_rule_check_fn(source, func, errors);
        return;
    }
    let predecessors = build_predecessors(func);
    let block_count = func.blocks.len();
    let mut checker = ElemRuleChecker {
        source,
        mir,
        func,
        predecessors,
        loans: Vec::new(),
        active_at: HashMap::new(),
        candidate_rules: Vec::new(),
        block_in: vec![None; block_count],
    };
    checker.collect_and_verify_loans(errors);
    checker.collect_candidate_rules();
    checker.compute_dataflow();
    checker.verify_all_stmts(errors);
}

fn block_index(func: &MirFn, id: BlockId) -> Option<usize> {
    if func.blocks.get(id.0).is_some_and(|block| block.id == id) {
        Some(id.0)
    } else {
        func.blocks.iter().position(|block| block.id == id)
    }
}

fn build_predecessors(func: &MirFn) -> Vec<Vec<usize>> {
    let mut predecessors = vec![Vec::new(); func.blocks.len()];
    let mut push_edge = |from_block: usize, to_id: BlockId| {
        if let Some(to_block) = block_index(func, to_id)
            && !predecessors[to_block].contains(&from_block)
        {
            predecessors[to_block].push(from_block);
        }
    };
    for (block_idx, block) in func.blocks.iter().enumerate() {
        match &block.terminator {
            Terminator::Goto(target) => push_edge(block_idx, *target),
            Terminator::Branch {
                then_bb, else_bb, ..
            } => {
                push_edge(block_idx, *then_bb);
                push_edge(block_idx, *else_bb);
            }
            Terminator::Return(_) | Terminator::Unreachable => {}
        }
    }
    predecessors
}

fn place_as_local(place: &Place) -> Option<MirLocalId> {
    if let PlaceBase::Local(id) = place.base
        && place.projections.is_empty()
    {
        Some(id)
    } else {
        None
    }
}

fn assign_to_local(stmt: &MirStmt) -> Option<(MirLocalId, &Rvalue)> {
    let MirStmt::Assign { place, rvalue, .. } = stmt else {
        return None;
    };
    Some((place_as_local(place)?, rvalue.as_ref()))
}

fn operand_is_local(operand: &Operand, id: MirLocalId) -> bool {
    matches!(operand, Operand::Copy(place) | Operand::Move(place) if place_as_local(place) == Some(id))
}

fn same_place(a: &Place, b: &Place) -> bool {
    a.base == b.base && a.projections == b.projections
}

fn is_cleanup_stmt(stmt: &MirStmt) -> bool {
    matches!(stmt, MirStmt::LiveEnd { .. } | MirStmt::Drop { .. })
}

fn only_cleanup_stmts(stmts: &[MirStmt]) -> bool {
    stmts.iter().all(is_cleanup_stmt)
}

fn is_collection_type(ty: &MirType) -> bool {
    matches!(
        ty,
        MirType::Array { .. } | MirType::List { .. } | MirType::View { .. }
    )
}

fn is_readonly_role(role: &PlaceRole) -> bool {
    matches!(
        role,
        PlaceRole::Collection {
            readonly_loan: true,
            ..
        } | PlaceRole::Element {
            readonly_loan: true,
            ..
        }
    )
}

fn operand_matches_target(operand: &Operand, target: &CheckTarget<'_>) -> bool {
    match target {
        CheckTarget::Operand(expected) => match (operand, expected) {
            (Operand::ConstInt(a, _), Operand::ConstInt(b, _)) => a == b,
            (Operand::ConstBool(a), Operand::ConstBool(b)) => a == b,
            (
                Operand::Copy(place_a) | Operand::Move(place_a),
                Operand::Copy(place_b) | Operand::Move(place_b),
            ) => same_place(place_a, place_b),
            _ => operand == *expected,
        },
        CheckTarget::ConstInt(value) => matches!(operand, Operand::ConstInt(a, _) if a == value),
        CheckTarget::LoanEnd { holder, target } => match operand {
            Operand::Copy(place) | Operand::Move(place) => {
                (matches!(place.base, PlaceBase::Deref(id) if id == *holder)
                    && place.projections.is_empty())
                    || same_place(place, target)
            }
            _ => false,
        },
    }
}

fn operand_matches_bound(operand: &Operand, bound: &MirRuleBound) -> bool {
    match bound {
        MirRuleBound::Int(value) => matches!(operand, Operand::ConstInt(a, _) if a == value),
        MirRuleBound::Local(id) => operand_is_local(operand, *id),
        MirRuleBound::Place(bound_place) => {
            matches!(operand, Operand::Copy(place) | Operand::Move(place) if same_place(place, bound_place))
        }
        MirRuleBound::SelfField(field_idx) => match operand {
            Operand::Copy(place) | Operand::Move(place) => matches!(
                place.projections.last(),
                Some(Projection::Field { field_idx: idx, .. }) if idx == field_idx
            ),
            _ => false,
        },
    }
}

fn bound_spec_matches(
    spec_bound: MirElemBoundSpec,
    rule_bound: &MirRuleBound,
    args: &[Operand],
) -> bool {
    match spec_bound {
        MirElemBoundSpec::Int(value) => matches!(rule_bound, MirRuleBound::Int(v) if *v == value),
        MirElemBoundSpec::Param(param_idx) => args
            .get(param_idx)
            .is_some_and(|operand| operand_matches_bound(operand, rule_bound)),
    }
}

fn peel_rule_layer(rule: &MirElemRule) -> Option<MirElemRule> {
    let MirElemRule::Nested { depth, inner } = rule else {
        return None;
    };
    if *depth > 2 {
        Some(MirElemRule::Nested {
            depth: depth - 1,
            inner: inner.clone(),
        })
    } else {
        Some((**inner).clone())
    }
}

fn leaf_rule(rule: &MirElemRule) -> &MirElemRule {
    match rule {
        MirElemRule::Nested { inner, .. } => leaf_rule(inner),
        _ => rule,
    }
}

fn instantiate_rule_from_operands(
    rule: &MirElemRule,
    fields: &[(usize, Operand)],
) -> Option<MirElemRule> {
    let map_bound = |bound: &MirRuleBound| -> Option<MirRuleBound> {
        let MirRuleBound::SelfField(field_idx) = bound else {
            return Some(bound.clone());
        };
        let (_, operand) = fields.iter().find(|(idx, _)| idx == field_idx)?;
        match operand {
            Operand::ConstInt(value, _) => Some(MirRuleBound::Int(*value)),
            Operand::Copy(place) | Operand::Move(place) => Some(
                place_as_local(place)
                    .map(MirRuleBound::Local)
                    .unwrap_or_else(|| MirRuleBound::Place(place.clone())),
            ),
            _ => None,
        }
    };
    match rule {
        MirElemRule::Cmp { op, rhs } => Some(MirElemRule::Cmp {
            op: *op,
            rhs: map_bound(rhs)?,
        }),
        MirElemRule::Range { lo, hi, inclusive } => Some(MirElemRule::Range {
            lo: map_bound(lo)?,
            hi: map_bound(hi)?,
            inclusive: *inclusive,
        }),
        MirElemRule::Nested { depth, inner } => Some(MirElemRule::Nested {
            depth: *depth,
            inner: Box::new(instantiate_rule_from_operands(inner, fields)?),
        }),
    }
}

fn places_overlap(a: &Place, b: &Place) -> bool {
    if (matches!(a.base, PlaceBase::Deref(_)) || matches!(b.base, PlaceBase::Deref(_)))
        && a.base != b.base
    {
        return true;
    }
    if a.base != b.base {
        return false;
    }
    let min_len = a.projections.len().min(b.projections.len());
    for i in 0..min_len {
        if let (
            Projection::Field {
                field_idx: field_a, ..
            },
            Projection::Field {
                field_idx: field_b, ..
            },
        ) = (&a.projections[i], &b.projections[i])
            && field_a != field_b
        {
            return false;
        }
    }
    true
}

fn place_mentions_bound(written: &Place, bound: &MirRuleBound) -> bool {
    match bound {
        MirRuleBound::Int(_) => false,
        MirRuleBound::Local(id) => match written.base {
            PlaceBase::Local(written_id) => written_id == *id,
            PlaceBase::Deref(_) => true,
            PlaceBase::Global(_) => false,
        },
        MirRuleBound::Place(bound_place) => places_overlap(written, bound_place),
        MirRuleBound::SelfField(_) => matches!(written.base, PlaceBase::Deref(_)),
    }
}

fn place_clobbers_rule(written: &Place, rule: &MirElemRule) -> bool {
    match rule {
        MirElemRule::Cmp { rhs, .. } => place_mentions_bound(written, rhs),
        MirElemRule::Range { lo, hi, .. } => {
            place_mentions_bound(written, lo) || place_mentions_bound(written, hi)
        }
        MirElemRule::Nested { inner, .. } => place_clobbers_rule(written, inner),
    }
}

fn place_clobbers_operand(written: &Place, operand: &Operand) -> bool {
    match operand {
        Operand::Copy(place) | Operand::Move(place) | Operand::AddrOf(place) => {
            places_overlap(written, place)
        }
        _ => false,
    }
}

fn stmt_clobbers(stmt: &MirStmt, tracked_operand: Option<&Operand>, rule: &MirElemRule) -> bool {
    let writes = |place: &Place| {
        place_clobbers_rule(place, rule)
            || tracked_operand.is_some_and(|operand| place_clobbers_operand(place, operand))
    };
    match stmt {
        MirStmt::Assign { place, rvalue, .. } => {
            matches!(
                rvalue.as_ref(),
                Rvalue::ListTryPush { place: collection, .. }
                    | Rvalue::ListTryInsert { place: collection, .. }
                    | Rvalue::Replace { place: collection, .. }
                    if writes(collection)
            ) || writes(place)
        }
        MirStmt::ListPush { place, .. }
        | MirStmt::ListInsert { place, .. }
        | MirStmt::AtomicStore { place, .. }
        | MirStmt::LockSet { place, .. } => writes(place),
        MirStmt::Swap { a, b, .. } => writes(a) || writes(b),
        MirStmt::Call { dest, args, .. }
        | MirStmt::CallIndirect { dest, args, .. }
        | MirStmt::ConceptCall { dest, args, .. } => {
            dest.as_ref().is_some_and(writes)
                || args
                    .iter()
                    .any(|arg| matches!(arg, Operand::AddrOf(place) if writes(place)))
        }
        _ => false,
    }
}

fn call_site_of_stmt(stmt: &MirStmt) -> Option<CallSite<'_>> {
    match stmt {
        MirStmt::Call {
            dest,
            callee,
            args,
            arg_spans,
            span,
            line,
        } => Some(CallSite {
            dest: dest.as_ref(),
            callee_index: Some(callee.0),
            args,
            arg_spans,
            arg_modes: None,
            span: *span,
            line: *line,
        }),
        MirStmt::CallIndirect {
            dest,
            args,
            arg_spans,
            arg_modes,
            span,
            line,
            ..
        }
        | MirStmt::ConceptCall {
            dest,
            args,
            arg_spans,
            arg_modes,
            span,
            line,
        } => Some(CallSite {
            dest: dest.as_ref(),
            callee_index: None,
            args,
            arg_spans,
            arg_modes: Some(arg_modes.as_slice()),
            span: *span,
            line: *line,
        }),
        _ => None,
    }
}

impl LocalFacts {
    fn satisfies(&self, rule: &MirElemRule) -> bool {
        match self {
            LocalFacts::Empty => true,
            LocalFacts::Rules(rules) => rules.contains(rule),
        }
    }

    fn add_rule(&mut self, rule: MirElemRule) {
        if let LocalFacts::Rules(rules) = self
            && !rules.contains(&rule)
        {
            rules.push(rule);
        }
    }
}

fn push_unique_rule(rules: &mut Vec<MirElemRule>, rule: MirElemRule) {
    let mut current = Some(rule);
    while let Some(item) = current {
        let next = peel_rule_layer(&item);
        if !rules.contains(&item) {
            rules.push(item);
        }
        current = next;
    }
}

fn const_int_satisfies_rule(value: i128, rule: &MirElemRule) -> bool {
    match rule {
        MirElemRule::Cmp {
            op,
            rhs: MirRuleBound::Int(rhs),
        } => match op {
            MirRuleCmpOp::Eq => value == *rhs,
            MirRuleCmpOp::NotEq => value != *rhs,
            MirRuleCmpOp::Lt => value < *rhs,
            MirRuleCmpOp::LtEq => value <= *rhs,
            MirRuleCmpOp::Gt => value > *rhs,
            MirRuleCmpOp::GtEq => value >= *rhs,
        },
        MirElemRule::Range {
            lo: MirRuleBound::Int(lo),
            hi: MirRuleBound::Int(hi),
            inclusive,
        } => {
            value >= *lo
                && if *inclusive {
                    value <= *hi
                } else {
                    value < *hi
                }
        }
        _ => false,
    }
}

fn const_init_satisfies_rule(init: &MirConstInit, rule: &MirElemRule) -> bool {
    match init {
        MirConstInit::Array { elems, .. } => {
            if let Some(inner) = peel_rule_layer(rule) {
                elems
                    .iter()
                    .all(|elem| const_init_satisfies_rule(elem, &inner))
            } else {
                elems.iter().all(|elem| {
                    matches!(elem, MirConstInit::Int(value, _) if const_int_satisfies_rule(*value, rule))
                })
            }
        }
        MirConstInit::ArrayZero { len, .. } => {
            *len == 0 || const_int_satisfies_rule(0, leaf_rule(rule))
        }
        _ => false,
    }
}

fn operand_to_bound(operand: &Operand) -> Option<MirRuleBound> {
    match operand {
        Operand::ConstInt(value, _) => Some(MirRuleBound::Int(*value)),
        Operand::Copy(place) | Operand::Move(place) => Some(
            place_as_local(place)
                .map(MirRuleBound::Local)
                .unwrap_or_else(|| MirRuleBound::Place(place.clone())),
        ),
        _ => None,
    }
}

fn bound_from_spec(spec_bound: MirElemBoundSpec, args: &[Operand]) -> Option<MirRuleBound> {
    match spec_bound {
        MirElemBoundSpec::Int(value) => Some(MirRuleBound::Int(value)),
        MirElemBoundSpec::Param(idx) => operand_to_bound(args.get(idx)?),
    }
}

fn rule_from_spec(spec: &MirElemRuleSpec, args: &[Operand]) -> Option<MirElemRule> {
    match spec {
        MirElemRuleSpec::Cmp { op, rhs } => Some(MirElemRule::Cmp {
            op: *op,
            rhs: bound_from_spec(*rhs, args)?,
        }),
        MirElemRuleSpec::Range { lo, hi, inclusive } => Some(MirElemRule::Range {
            lo: bound_from_spec(*lo, args)?,
            hi: bound_from_spec(*hi, args)?,
            inclusive: *inclusive,
        }),
    }
}

fn instantiate_callee_rule(
    callee_fn: &MirFn,
    raw_rule: &MirElemRule,
    args: &[Operand],
) -> Option<MirElemRule> {
    let map_bound = |bound: &MirRuleBound| -> Option<MirRuleBound> {
        let MirRuleBound::Local(param_id) = bound else {
            return Some(bound.clone());
        };
        let param_idx = callee_fn.params.iter().position(|id| id == param_id)?;
        operand_to_bound(args.get(param_idx)?)
    };
    match raw_rule {
        MirElemRule::Cmp { op, rhs } => Some(MirElemRule::Cmp {
            op: *op,
            rhs: map_bound(rhs)?,
        }),
        MirElemRule::Range { lo, hi, inclusive } => Some(MirElemRule::Range {
            lo: map_bound(lo)?,
            hi: map_bound(hi)?,
            inclusive: *inclusive,
        }),
        MirElemRule::Nested { depth, inner } => Some(MirElemRule::Nested {
            depth: *depth,
            inner: Box::new(instantiate_callee_rule(callee_fn, inner, args)?),
        }),
    }
}

fn meet_local_facts(a: &LocalFacts, b: &LocalFacts) -> Option<LocalFacts> {
    match (a, b) {
        (LocalFacts::Empty, LocalFacts::Empty) => Some(LocalFacts::Empty),
        (LocalFacts::Empty, LocalFacts::Rules(rules))
        | (LocalFacts::Rules(rules), LocalFacts::Empty) => {
            if rules.is_empty() {
                None
            } else {
                Some(LocalFacts::Rules(rules.clone()))
            }
        }
        (LocalFacts::Rules(left), LocalFacts::Rules(right)) => {
            let shared: Vec<MirElemRule> = left
                .iter()
                .filter(|rule| right.contains(rule))
                .cloned()
                .collect();
            if shared.is_empty() {
                None
            } else {
                Some(LocalFacts::Rules(shared))
            }
        }
    }
}

fn meet_fact_maps(a: &FactMap, b: &FactMap) -> FactMap {
    let mut out = FactMap::new();
    for (local, left) in a {
        if let Some(right) = b.get(local)
            && let Some(merged) = meet_local_facts(left, right)
        {
            out.insert(*local, merged);
        }
    }
    out
}

fn kill_clobbered_rules(facts: &mut FactMap, written: &Place) {
    let mut empty_locals = Vec::new();
    for (local, entry) in facts.iter_mut() {
        if let LocalFacts::Rules(rules) = entry {
            rules.retain(|rule| !place_clobbers_rule(written, rule));
            if rules.is_empty() {
                empty_locals.push(*local);
            }
        }
    }
    for local in empty_locals {
        facts.remove(&local);
    }
}

fn wrap_nested_rule(rule: MirElemRule) -> MirElemRule {
    match rule {
        MirElemRule::Nested { depth, inner } => MirElemRule::Nested {
            depth: depth.saturating_add(1),
            inner,
        },
        inner => MirElemRule::Nested {
            depth: 2,
            inner: Box::new(inner),
        },
    }
}

impl<'a> ElemRuleChecker<'a> {
    fn emit_error(&self, errors: &mut Vec<CheckError>, span: Span, line: u32, message: &str) {
        errors.push(CheckError::new(
            String::from(message),
            effective_span(self.source, span, line),
        ));
    }

    fn emit_missing_collection_check(
        &self,
        errors: &mut Vec<CheckError>,
        span: Span,
        line: u32,
        rule: &MirElemRule,
    ) {
        self.emit_missing_check(errors, span, line);
        if matches!(rule, MirElemRule::Nested { .. })
            && let Some(error) = errors.last_mut()
        {
            error.message = String::from(
                "the rows of a nested array with an element rule are stored without a check",
            );
            error.check_fix = Some(CheckFix::NestedElemRule);
        }
    }

    fn emit_missing_check(&self, errors: &mut Vec<CheckError>, span: Span, line: u32) {
        let mut eff = effective_span(self.source, span, line);
        if eff.start == 0 && eff.end == 0 {
            eff = effective_span(self.source, self.func.span, self.func.decl_line);
        }
        let write_line = if line > 0 {
            line
        } else {
            crate::line_of_offset(self.source, eff.start)
        };
        let message = if write_line > 0 {
            let write_line = self
                .mir
                .resolve_loc(Span::new(0, 0), write_line, self.func.span)
                .1;
            format!("element rule check missing for write on line {write_line}")
        } else {
            String::from("element rule check missing")
        };
        errors.push(CheckError::new(message, eff));
    }

    fn local_rule(&self, id: MirLocalId) -> Option<MirElemRule> {
        let local = self
            .func
            .locals
            .get(id.0)
            .filter(|local| local.id == id)
            .or_else(|| self.func.locals.iter().find(|local| local.id == id))?;
        Some(self.instantiate_rule(local.elem_rule.as_ref()?, None))
    }

    fn is_for_elem_loop_loan(&self, loan: &LoanRecord) -> bool {
        loan.loan_kind == LoanKind::For
            && self.func.locals.get(loan.holder.0).is_some_and(
                |local| matches!(&local.ty, MirType::Ptr(inner) if !is_collection_type(inner)),
            )
    }

    fn closure_capture_has_rule(&self, loan: &LoanRecord, rule: &MirElemRule) -> bool {
        if loan.loan_kind != LoanKind::Closure {
            return false;
        }
        let stmts = &self.func.blocks[loan.start_pos.block].stmts;
        for stmt in stmts[..loan.start_pos.stmt].iter().rev() {
            let MirStmt::Assign { place, rvalue, .. } = stmt else {
                continue;
            };
            if place_as_local(place) != Some(loan.holder) {
                continue;
            }
            let Rvalue::MakeClosure {
                fn_id, captures, ..
            } = rvalue.as_ref()
            else {
                return false;
            };
            let Some(closure_fn) = self.mir.functions.get(fn_id.0) else {
                return false;
            };
            for (capture_init, capture_meta) in captures.iter().zip(&closure_fn.closure_captures) {
                if matches!(
                    &capture_init.operand,
                    Operand::AddrOf(target) if same_place(target, &loan.target)
                ) {
                    let capture_rule = closure_fn
                        .locals
                        .get(capture_meta.local.0)
                        .and_then(|local| local.elem_rule.as_ref());
                    return capture_rule == Some(rule);
                }
            }
            return false;
        }
        false
    }

    fn instantiate_bound(
        &self,
        bound: &MirRuleBound,
        parent: Option<(&PlaceBase, &[Projection], &Projection)>,
    ) -> MirRuleBound {
        let MirRuleBound::SelfField(other_field_idx) = bound else {
            return bound.clone();
        };
        if let Some((base, prefix, Projection::Field { struct_id, .. })) = parent
            && let Some(struct_def) = self.mir.structs.get(struct_id.0)
            && let Some(field) = struct_def.fields.get(*other_field_idx)
        {
            let mut projections = prefix.to_vec();
            projections.push(Projection::Field {
                struct_id: *struct_id,
                field_idx: *other_field_idx,
                field_ty: field.ty.clone(),
            });
            return MirRuleBound::Place(Place {
                base: *base,
                projections,
                ty: field.ty.clone(),
            });
        }
        bound.clone()
    }

    fn instantiate_rule(
        &self,
        rule: &MirElemRule,
        parent: Option<(&PlaceBase, &[Projection], &Projection)>,
    ) -> MirElemRule {
        match rule {
            MirElemRule::Cmp { op, rhs } => MirElemRule::Cmp {
                op: *op,
                rhs: self.instantiate_bound(rhs, parent),
            },
            MirElemRule::Range { lo, hi, inclusive } => MirElemRule::Range {
                lo: self.instantiate_bound(lo, parent),
                hi: self.instantiate_bound(hi, parent),
                inclusive: *inclusive,
            },
            MirElemRule::Nested { depth, inner } => MirElemRule::Nested {
                depth: *depth,
                inner: Box::new(self.instantiate_rule(inner, parent)),
            },
        }
    }

    fn trace_loan(
        &self,
        start_pos: StmtPos,
        loan_id: u32,
        include_prev_assign: bool,
    ) -> (Vec<StmtPos>, Vec<StmtPos>, bool) {
        let mut active = Vec::new();
        let mut ends = Vec::new();
        let mut escapes = false;
        let mut seen_blocks = HashSet::new();
        if include_prev_assign && start_pos.stmt > 0 {
            active.push(StmtPos {
                block: start_pos.block,
                stmt: start_pos.stmt - 1,
            });
        }
        let mut queue = VecDeque::from([(start_pos.block, start_pos.stmt + 1)]);
        while let Some((block_idx, from_stmt)) = queue.pop_front() {
            let block = &self.func.blocks[block_idx];
            let mut ended = false;
            for (stmt_idx, stmt) in block.stmts.iter().enumerate().skip(from_stmt) {
                let pos = StmtPos {
                    block: block_idx,
                    stmt: stmt_idx,
                };
                if pos == start_pos {
                    escapes = true;
                    ended = true;
                    break;
                }
                active.push(pos);
                if matches!(stmt, MirStmt::LoanEnd(id) if *id == loan_id) {
                    if !ends.contains(&pos) {
                        ends.push(pos);
                    }
                    ended = true;
                    break;
                }
            }
            if !ended {
                active.push(StmtPos {
                    block: block_idx,
                    stmt: block.stmts.len(),
                });
                self.enqueue_successors(block_idx, &mut seen_blocks, &mut queue, &mut escapes);
            }
        }
        (active, ends, escapes)
    }

    fn enqueue_successors(
        &self,
        block_idx: usize,
        seen: &mut HashSet<usize>,
        queue: &mut VecDeque<(usize, usize)>,
        escapes: &mut bool,
    ) {
        let mut push_block = |id: BlockId| {
            if let Some(next_block) = block_index(self.func, id)
                && seen.insert(next_block)
            {
                queue.push_back((next_block, 0));
            }
        };
        match &self.func.blocks[block_idx].terminator {
            Terminator::Goto(target) => push_block(*target),
            Terminator::Branch {
                then_bb, else_bb, ..
            } => {
                push_block(*then_bb);
                push_block(*else_bb);
            }
            Terminator::Return(_) => *escapes = true,
            Terminator::Unreachable => {}
        }
    }

    fn collect_and_verify_loans(&mut self, errors: &mut Vec<CheckError>) {
        for (block_idx, block) in self.func.blocks.iter().enumerate() {
            for (stmt_idx, stmt) in block.stmts.iter().enumerate() {
                let MirStmt::LoanStart {
                    loan_id,
                    holder,
                    target,
                    mutable,
                    kind,
                    span,
                    line,
                } = stmt
                else {
                    continue;
                };
                let prev_is_addr_of = stmt_idx > 0
                    && matches!(
                        &block.stmts[stmt_idx - 1],
                        MirStmt::Assign { place, rvalue, .. }
                        if place_as_local(place) == Some(*holder)
                            && matches!(rvalue.as_ref(), Rvalue::Use(Operand::AddrOf(p)) if same_place(p, target))
                    );
                let start_pos = StmtPos {
                    block: block_idx,
                    stmt: stmt_idx,
                };
                let (active, ends, escapes) = self.trace_loan(start_pos, *loan_id, prev_is_addr_of);
                let loan_idx = self.loans.len();
                for pos in active {
                    self.active_at.entry(pos).or_default().push(loan_idx);
                }
                self.loans.push(LoanRecord {
                    start_pos,
                    holder: *holder,
                    target: target.clone(),
                    mutable: *mutable,
                    loan_kind: *kind,
                    span: *span,
                    line: *line,
                    kind: None,
                    reachable_ends: ends,
                    escapes_unchecked: escapes,
                });
            }
        }
        self.resolve_loan_kinds();
        self.verify_loans(errors);
    }

    fn resolve_loan_kinds(&mut self) {
        for _ in 0..self.loans.len().max(1) {
            let mut changed = false;
            for i in 0..self.loans.len() {
                let role = self.classify_place(&self.loans[i].target, self.loans[i].start_pos);
                let mutable = self.loans[i].mutable;
                let new_kind = match role {
                    PlaceRole::Collection { rule, .. } => {
                        Some(ActiveLoanKind::Collection { rule, mutable })
                    }
                    PlaceRole::Element { rule, .. } | PlaceRole::VerifiedElemLoanDeref { rule } => {
                        Some(ActiveLoanKind::Element { rule, mutable })
                    }
                    PlaceRole::None => None,
                };
                if self.loans[i].kind != new_kind {
                    self.loans[i].kind = new_kind;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }

    fn verify_loans(&self, errors: &mut Vec<CheckError>) {
        for loan in &self.loans {
            let target_role = self.classify_place(&loan.target, loan.start_pos);
            if loan.mutable && is_readonly_role(&target_role) {
                self.emit_error(
                    errors,
                    loan.span,
                    loan.line,
                    "mutable loan through immutable element-ruled loan",
                );
                continue;
            }
            if !loan.mutable {
                continue;
            }
            match &loan.kind {
                Some(ActiveLoanKind::Collection { rule, .. }) => {
                    let holder_ok = if loan.loan_kind == LoanKind::For {
                        if let Some(inner_rule) = peel_rule_layer(rule) {
                            self.local_rule(loan.holder).as_ref() == Some(&inner_rule)
                                || self.func.locals.get(loan.holder.0).is_some_and(|local| {
                                    local.is_temp && !matches!(local.ty, MirType::Ptr(_))
                                })
                        } else {
                            self.is_for_elem_loop_loan(loan)
                        }
                    } else {
                        self.closure_capture_has_rule(loan, rule)
                            || self.local_rule(loan.holder).as_ref() == Some(rule)
                    };
                    if !holder_ok {
                        self.emit_error(
                            errors,
                            loan.span,
                            loan.line,
                            "mutable loan of element-ruled collection requires matching elem_rule on holder",
                        );
                    }
                }
                Some(ActiveLoanKind::Element { rule, .. }) => {
                    self.verify_mut_elem_loan(loan, rule, errors);
                }
                None => {}
            }
        }
    }

    fn verify_mut_elem_loan(
        &self,
        loan: &LoanRecord,
        rule: &MirElemRule,
        errors: &mut Vec<CheckError>,
    ) {
        if loan.escapes_unchecked {
            self.emit_error(
                errors,
                loan.span,
                loan.line,
                "mutable loan of ruled element reaches return without LoanEnd check",
            );
        }
        for &end_pos in &loan.reachable_ends {
            if !self.loan_end_has_check_call(loan, end_pos, rule) {
                self.emit_error(
                    errors,
                    loan.span,
                    loan.line,
                    "LoanEnd of mutable ruled element loan missing preceding element rule check",
                );
            }
        }
    }

    fn active_loan_for_holder(&self, holder: MirLocalId, pos: StmtPos) -> Option<&LoanRecord> {
        self.active_at
            .get(&pos)?
            .iter()
            .rev()
            .filter_map(|&loan_idx| self.loans.get(loan_idx))
            .find(|loan| loan.holder == holder)
    }

    fn has_matching_loan(&self, holder: MirLocalId, target: &Place, pos: StmtPos) -> bool {
        self.active_at.get(&pos).is_some_and(|loan_indices| {
            loan_indices.iter().any(|&loan_idx| {
                self.loans
                    .get(loan_idx)
                    .is_some_and(|loan| loan.holder == holder && same_place(&loan.target, target))
            })
        })
    }

    fn classify_place_base(&self, base: &PlaceBase, pos: StmtPos) -> PlaceRole {
        match base {
            PlaceBase::Local(id) => self
                .local_rule(*id)
                .map(|rule| PlaceRole::Collection {
                    rule,
                    readonly_loan: false,
                })
                .unwrap_or(PlaceRole::None),
            PlaceBase::Deref(id) => {
                let Some(loan) = self.active_loan_for_holder(*id, pos) else {
                    return self
                        .local_rule(*id)
                        .map(|rule| PlaceRole::Collection {
                            rule,
                            readonly_loan: false,
                        })
                        .unwrap_or(PlaceRole::None);
                };
                match &loan.kind {
                    Some(ActiveLoanKind::Element {
                        rule,
                        mutable: true,
                    }) => PlaceRole::VerifiedElemLoanDeref { rule: rule.clone() },
                    Some(ActiveLoanKind::Element {
                        rule,
                        mutable: false,
                    }) => PlaceRole::Element {
                        rule: rule.clone(),
                        readonly_loan: true,
                    },
                    Some(ActiveLoanKind::Collection { rule, mutable }) => {
                        let effective_rule = if loan.loan_kind == LoanKind::For
                            && let Some(inner_rule) = peel_rule_layer(rule)
                        {
                            inner_rule
                        } else {
                            rule.clone()
                        };
                        PlaceRole::Collection {
                            rule: effective_rule,
                            readonly_loan: !*mutable,
                        }
                    }
                    None => self
                        .local_rule(*id)
                        .map(|rule| PlaceRole::Collection {
                            rule,
                            readonly_loan: !loan.mutable,
                        })
                        .unwrap_or(PlaceRole::None),
                }
            }
            PlaceBase::Global(_) => PlaceRole::None,
        }
    }

    fn classify_place(&self, place: &Place, pos: StmtPos) -> PlaceRole {
        let mut current = self.classify_place_base(&place.base, pos);
        for (projection_idx, projection) in place.projections.iter().enumerate() {
            let readonly = is_readonly_role(&current);
            match projection {
                Projection::RefDeref { .. } | Projection::PtrDeref { .. } => {}
                Projection::Field {
                    struct_id,
                    field_idx,
                    ..
                } => {
                    let field_rule = self
                        .mir
                        .structs
                        .get(struct_id.0)
                        .and_then(|struct_def| struct_def.fields.get(*field_idx))
                        .and_then(|field| field.elem_rule.as_ref());
                    if let Some(raw_rule) = field_rule {
                        let rule = self.instantiate_rule(
                            raw_rule,
                            Some((
                                &place.base,
                                &place.projections[..projection_idx],
                                projection,
                            )),
                        );
                        current = PlaceRole::Collection {
                            rule,
                            readonly_loan: readonly,
                        };
                    } else if let PlaceRole::VerifiedElemLoanDeref { rule } = current {
                        current = PlaceRole::Element {
                            rule,
                            readonly_loan: false,
                        };
                    } else if !matches!(current, PlaceRole::Element { .. }) {
                        current = PlaceRole::None;
                    }
                }
                Projection::Index { .. } => match current {
                    PlaceRole::Collection {
                        rule,
                        readonly_loan,
                    } => {
                        current = if let Some(inner_rule) = peel_rule_layer(&rule) {
                            PlaceRole::Collection {
                                rule: inner_rule,
                                readonly_loan,
                            }
                        } else {
                            PlaceRole::Element {
                                rule,
                                readonly_loan,
                            }
                        };
                    }
                    PlaceRole::VerifiedElemLoanDeref { rule } => {
                        current = PlaceRole::Element {
                            rule,
                            readonly_loan: false,
                        };
                    }
                    PlaceRole::Element { .. } | PlaceRole::None => {}
                },
            }
        }
        current
    }

    fn skip_cleanup_stmts(&self, pos: StmtPos) -> StmtPos {
        let stmts = &self.func.blocks[pos.block].stmts;
        let mut stmt_idx = pos.stmt;
        while stmt_idx < stmts.len() && is_cleanup_stmt(&stmts[stmt_idx]) {
            stmt_idx += 1;
        }
        StmtPos {
            block: pos.block,
            stmt: stmt_idx,
        }
    }

    fn spec_matches_rule(spec: &MirElemRuleSpec, rule: &MirElemRule, args: &[Operand]) -> bool {
        match (spec, rule) {
            (
                MirElemRuleSpec::Cmp {
                    op: spec_op,
                    rhs: spec_rhs,
                },
                MirElemRule::Cmp {
                    op: rule_op,
                    rhs: rule_rhs,
                },
            ) => spec_op == rule_op && bound_spec_matches(*spec_rhs, rule_rhs, args),
            (
                MirElemRuleSpec::Range {
                    lo: spec_lo,
                    hi: spec_hi,
                    inclusive: spec_inclusive,
                },
                MirElemRule::Range {
                    lo: rule_lo,
                    hi: rule_hi,
                    inclusive: rule_inclusive,
                },
            ) => {
                spec_inclusive == rule_inclusive
                    && bound_spec_matches(*spec_lo, rule_lo, args)
                    && bound_spec_matches(*spec_hi, rule_hi, args)
            }
            _ => false,
        }
    }

    fn stmt_matches_elem_check_call(
        &self,
        stmt: &MirStmt,
        target: &CheckTarget<'_>,
        rule: &MirElemRule,
    ) -> bool {
        let MirStmt::Call { callee, args, .. } = stmt else {
            return false;
        };
        let Some(callee_fn) = self.mir.functions.get(callee.0) else {
            return false;
        };
        let Some(spec) = callee_fn.rule_check_elem.as_ref() else {
            return false;
        };
        let Some(elem_arg) = args.first() else {
            return false;
        };
        operand_matches_target(elem_arg, target) && Self::spec_matches_rule(spec, rule, args)
    }

    fn stmt_matches_coll_check_call(
        &self,
        stmt: &MirStmt,
        collection: &Place,
        rule: &MirElemRule,
    ) -> bool {
        let MirStmt::Call { callee, args, .. } = stmt else {
            return false;
        };
        let Some(callee_fn) = self.mir.functions.get(callee.0) else {
            return false;
        };
        let Some(spec) = callee_fn.rule_check_coll.as_ref() else {
            return false;
        };
        let Some(coll_arg) = args.first() else {
            return false;
        };
        let expected = Operand::Copy(collection.clone());
        operand_matches_target(coll_arg, &CheckTarget::Operand(&expected))
            && Self::spec_matches_rule(spec, rule, args)
    }

    fn advance_past_cleanup(&self, raw_pos: StmtPos) -> StmtPos {
        let mut pos = self.skip_cleanup_stmts(raw_pos);
        if pos.stmt == self.func.blocks[pos.block].stmts.len()
            && let Terminator::Goto(next_id) = self.func.blocks[pos.block].terminator
            && let Some(next_block) = block_index(self.func, next_id)
            && self.predecessors[next_block] == [pos.block]
        {
            pos = self.skip_cleanup_stmts(StmtPos {
                block: next_block,
                stmt: 0,
            });
        }
        pos
    }

    fn match_check_call_at(
        &self,
        raw_pos: StmtPos,
        target: &CheckTarget<'_>,
        rule: &MirElemRule,
    ) -> Option<StmtPos> {
        let pos = self.advance_past_cleanup(raw_pos);
        let stmt = self.func.blocks[pos.block].stmts.get(pos.stmt)?;
        if self.stmt_matches_elem_check_call(stmt, target, rule) {
            Some(StmtPos {
                block: pos.block,
                stmt: pos.stmt + 1,
            })
        } else {
            None
        }
    }

    fn loan_end_has_check_call(
        &self,
        loan: &LoanRecord,
        end_pos: StmtPos,
        rule: &MirElemRule,
    ) -> bool {
        let target = CheckTarget::LoanEnd {
            holder: loan.holder,
            target: &loan.target,
        };
        let stmts = &self.func.blocks[end_pos.block].stmts;
        let min_stmt = if end_pos.block == loan.start_pos.block {
            loan.start_pos.stmt + 1
        } else {
            0
        };
        (min_stmt..end_pos.stmt).any(|stmt_idx| {
            self.stmt_matches_elem_check_call(&stmts[stmt_idx], &target, rule)
                && only_cleanup_stmts(&stmts[stmt_idx + 1..end_pos.stmt])
        })
    }

    fn has_preceding_check_call(
        &self,
        write_pos: StmtPos,
        initial_value: Option<&Operand>,
        rule: &MirElemRule,
    ) -> bool {
        let mut current_block = write_pos.block;
        let mut limit = write_pos.stmt;
        let mut tracked_value = initial_value.cloned();
        let mut visited_blocks = HashSet::new();
        while visited_blocks.insert(current_block) {
            let stmts = &self.func.blocks[current_block].stmts;
            for stmt_idx in (0..limit).rev() {
                let target = match tracked_value.as_ref() {
                    Some(operand) => CheckTarget::Operand(operand),
                    None => CheckTarget::ConstInt(0),
                };
                if self.stmt_matches_elem_check_call(&stmts[stmt_idx], &target, rule) {
                    return true;
                }
                if let (Some(tracked), Some((dst_local, Rvalue::Use(src_operand)))) =
                    (&tracked_value, assign_to_local(&stmts[stmt_idx]))
                    && operand_is_local(tracked, dst_local)
                    && let MirStmt::Assign { place, .. } = &stmts[stmt_idx]
                    && !place_clobbers_rule(place, rule)
                {
                    tracked_value = Some(src_operand.clone());
                    continue;
                }
                if stmt_clobbers(&stmts[stmt_idx], tracked_value.as_ref(), rule) {
                    return false;
                }
            }
            if self.predecessors[current_block].len() != 1 {
                return false;
            }
            current_block = self.predecessors[current_block][0];
            limit = self.func.blocks[current_block].stmts.len();
        }
        false
    }

    fn has_coll_check_call_after(
        &self,
        write_pos: StmtPos,
        collection: &Place,
        rule: &MirElemRule,
    ) -> bool {
        let pos = self.advance_past_cleanup(StmtPos {
            block: write_pos.block,
            stmt: write_pos.stmt + 1,
        });
        self.func.blocks[pos.block]
            .stmts
            .get(pos.stmt)
            .is_some_and(|stmt| self.stmt_matches_coll_check_call(stmt, collection, rule))
    }

    fn collect_candidate_rules(&mut self) {
        let mut rules = Vec::new();
        if let Some(ret_rule) = self.func.return_elem_rule.as_ref() {
            push_unique_rule(&mut rules, self.instantiate_rule(ret_rule, None));
        }
        for local in &self.func.locals {
            if let Some(raw_rule) = local.elem_rule.as_ref() {
                push_unique_rule(&mut rules, self.instantiate_rule(raw_rule, None));
            }
        }
        for block in &self.func.blocks {
            for stmt in &block.stmts {
                self.collect_stmt_candidate_rules(stmt, &mut rules);
            }
        }
        self.candidate_rules = rules;
    }

    fn collect_stmt_candidate_rules(&self, stmt: &MirStmt, rules: &mut Vec<MirElemRule>) {
        if let MirStmt::Call { callee, args, .. } = stmt
            && let Some(callee_fn) = self.mir.functions.get(callee.0)
        {
            if let Some(spec) = callee_fn
                .rule_check_elem
                .as_ref()
                .or(callee_fn.rule_check_coll.as_ref())
                && let Some(rule) = rule_from_spec(spec, args)
            {
                push_unique_rule(rules, rule);
            }
            if let Some(ret_rule) = callee_fn.return_elem_rule.as_ref() {
                push_unique_rule(rules, ret_rule.clone());
            }
            for param_id in &callee_fn.params {
                if let Some(raw_rule) = callee_fn
                    .locals
                    .get(param_id.0)
                    .and_then(|local| local.elem_rule.as_ref())
                    && let Some(rule) = instantiate_callee_rule(callee_fn, raw_rule, args)
                {
                    push_unique_rule(rules, rule);
                }
            }
        }
        if let MirStmt::Assign { rvalue, .. } = stmt {
            match rvalue.as_ref() {
                Rvalue::StructLit { struct_id, fields } => {
                    if let Some(struct_def) = self.mir.structs.get(struct_id.0) {
                        for field in &struct_def.fields {
                            if let Some(raw_rule) = field.elem_rule.as_ref()
                                && let Some(rule) = instantiate_rule_from_operands(raw_rule, fields)
                            {
                                push_unique_rule(rules, rule);
                            }
                        }
                    }
                }
                Rvalue::MakeClosure { fn_id, .. } => {
                    if let Some(closure_fn) = self.mir.functions.get(fn_id.0) {
                        for capture in &closure_fn.closure_captures {
                            if let Some(raw_rule) = closure_fn
                                .locals
                                .get(capture.local.0)
                                .and_then(|local| local.elem_rule.as_ref())
                            {
                                push_unique_rule(rules, raw_rule.clone());
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }

    fn initial_entry_facts(&self) -> FactMap {
        let mut facts = FactMap::new();
        for &param_id in &self.func.params {
            if let Some(rule) = self.local_rule(param_id) {
                facts.insert(param_id, LocalFacts::Rules(vec![rule]));
            }
        }
        for local in &self.func.locals {
            if local.is_param
                && !facts.contains_key(&local.id)
                && let Some(rule) = self.local_rule(local.id)
            {
                facts.insert(local.id, LocalFacts::Rules(vec![rule]));
            }
        }
        for capture in &self.func.closure_captures {
            if let Some(rule) = self.local_rule(capture.local) {
                facts.insert(capture.local, LocalFacts::Rules(vec![rule]));
            }
        }
        facts
    }

    fn compute_dataflow(&mut self) {
        if self.func.blocks.is_empty() {
            return;
        }
        self.block_in[0] = Some(self.initial_entry_facts());
        let mut queue = VecDeque::from([0usize]);
        let mut in_queue = vec![false; self.func.blocks.len()];
        in_queue[0] = true;
        while let Some(block_idx) = queue.pop_front() {
            in_queue[block_idx] = false;
            let Some(mut facts) = self.block_in[block_idx].clone() else {
                continue;
            };
            self.transfer_block(block_idx, &mut facts);
            let mut propagate = |target_id: BlockId| {
                let Some(next_idx) = block_index(self.func, target_id) else {
                    return;
                };
                let changed = match &self.block_in[next_idx] {
                    None => {
                        self.block_in[next_idx] = Some(facts.clone());
                        true
                    }
                    Some(existing) => {
                        let merged = meet_fact_maps(existing, &facts);
                        if &merged != existing {
                            self.block_in[next_idx] = Some(merged);
                            true
                        } else {
                            false
                        }
                    }
                };
                if changed && !in_queue[next_idx] {
                    in_queue[next_idx] = true;
                    queue.push_back(next_idx);
                }
            };
            match &self.func.blocks[block_idx].terminator {
                Terminator::Goto(target) => propagate(*target),
                Terminator::Branch {
                    then_bb, else_bb, ..
                } => {
                    propagate(*then_bb);
                    propagate(*else_bb);
                }
                Terminator::Return(_) | Terminator::Unreachable => {}
            }
        }
    }

    fn transfer_block(&self, block_idx: usize, facts: &mut FactMap) {
        let block = &self.func.blocks[block_idx];
        for (stmt_idx, stmt) in block.stmts.iter().enumerate() {
            let pos = StmtPos {
                block: block_idx,
                stmt: stmt_idx,
            };
            self.transfer_stmt(pos, stmt, facts);
        }
    }

    fn transfer_stmt(&self, pos: StmtPos, stmt: &MirStmt, facts: &mut FactMap) {
        if let Some(call_site) = call_site_of_stmt(stmt) {
            self.transfer_call(pos, &call_site, facts);
            return;
        }
        match stmt {
            MirStmt::Assign { place, rvalue, .. } => {
                self.transfer_assign(pos, place, rvalue, facts);
            }
            MirStmt::ListPush { place, value, .. } | MirStmt::ListInsert { place, value, .. } => {
                self.transfer_list_append_like(pos, place, value, facts);
            }
            MirStmt::ListClear { place, .. } => {
                kill_clobbered_rules(facts, place);
                if let Some(id) = self.direct_collection_local(place, pos) {
                    facts.insert(id, LocalFacts::Empty);
                }
            }
            MirStmt::ListTruncate { place, .. } | MirStmt::ListReserve { place, .. } => {
                kill_clobbered_rules(facts, place);
            }
            MirStmt::Swap { a, b, .. } => {
                self.transfer_swap(pos, a, b, facts);
            }
            MirStmt::LoanStart {
                target,
                mutable: true,
                ..
            } => {
                self.transfer_mut_loan_start(pos, target, facts);
            }
            MirStmt::AtomicStore { place, .. } | MirStmt::LockSet { place, .. } => {
                kill_clobbered_rules(facts, place);
                if let Some(id) = self.direct_collection_local(place, pos) {
                    facts.remove(&id);
                }
            }
            MirStmt::Drop { place, .. } => {
                if let Some(id) = place_as_local(place) {
                    facts.remove(&id);
                }
            }
            MirStmt::Check { .. }
            | MirStmt::Call { .. }
            | MirStmt::CallIndirect { .. }
            | MirStmt::ConceptCall { .. }
            | MirStmt::LoanStart { mutable: false, .. }
            | MirStmt::LoanEnd(_)
            | MirStmt::RefMakeMutEnd { .. }
            | MirStmt::LiveEnd { .. }
            | MirStmt::ContextPush { .. }
            | MirStmt::ContextPop { .. }
            | MirStmt::Print { .. }
            | MirStmt::RawWrite { .. } => {}
        }
    }

    fn direct_collection_local(&self, place: &Place, pos: StmtPos) -> Option<MirLocalId> {
        if !place.projections.is_empty() {
            return None;
        }
        match place.base {
            PlaceBase::Local(id) => Some(id),
            PlaceBase::Deref(id) if self.active_loan_for_holder(id, pos).is_none() => Some(id),
            _ => None,
        }
    }

    fn transfer_assign(&self, pos: StmtPos, place: &Place, rvalue: &Rvalue, facts: &mut FactMap) {
        if let Rvalue::ListTryPush {
            place: collection,
            value,
            ..
        }
        | Rvalue::ListTryInsert {
            place: collection,
            value,
            ..
        } = rvalue
        {
            self.transfer_list_append_like(pos, collection, value, facts);
        }
        if let Rvalue::Replace {
            place: target,
            value,
            ..
        } = rvalue
        {
            let val_rv = Rvalue::Use(value.clone());
            let computed_target = if self.direct_collection_local(target, pos).is_some() {
                self.facts_for_rvalue(pos, &val_rv, facts)
            } else {
                None
            };
            kill_clobbered_rules(facts, target);
            if let Some(id) = self.direct_collection_local(target, pos) {
                match computed_target {
                    Some(entry) => {
                        facts.insert(id, entry);
                    }
                    None => {
                        facts.remove(&id);
                    }
                }
            } else {
                self.transfer_projected_write(pos, target, &val_rv, facts);
            }
        }
        let computed = if self.direct_collection_local(place, pos).is_some() {
            self.facts_for_rvalue(pos, rvalue, facts)
        } else {
            None
        };
        kill_clobbered_rules(facts, place);
        if let Some(id) = self.direct_collection_local(place, pos) {
            match computed {
                Some(entry) => {
                    facts.insert(id, entry);
                }
                None => {
                    facts.remove(&id);
                }
            }
            return;
        }
        self.transfer_projected_write(pos, place, rvalue, facts);
    }

    fn transfer_projected_write(
        &self,
        pos: StmtPos,
        place: &Place,
        rvalue: &Rvalue,
        facts: &mut FactMap,
    ) {
        let base_id = match place.base {
            PlaceBase::Local(id) => Some(id),
            PlaceBase::Deref(id) if self.active_loan_for_holder(id, pos).is_none() => Some(id),
            _ => None,
        };
        let Some(id) = base_id else {
            return;
        };
        if matches!(place.projections.as_slice(), [Projection::Index { .. }]) {
            let Some(existing) = facts.get(&id).cloned() else {
                return;
            };
            let kept = match existing {
                LocalFacts::Empty => Vec::new(),
                LocalFacts::Rules(rules) => rules
                    .into_iter()
                    .filter(|rule| self.elem_write_preserves_rule(pos, rvalue, facts, rule))
                    .collect(),
            };
            if kept.is_empty() {
                facts.remove(&id);
            } else {
                facts.insert(id, LocalFacts::Rules(kept));
            }
        } else {
            facts.remove(&id);
        }
    }

    fn elem_write_preserves_rule(
        &self,
        pos: StmtPos,
        rvalue: &Rvalue,
        facts: &FactMap,
        rule: &MirElemRule,
    ) -> bool {
        if let Some(inner) = peel_rule_layer(rule) {
            self.rvalue_satisfies_rule(pos, rvalue, facts, &inner)
        } else {
            matches!(
                rvalue,
                Rvalue::Use(value) if self.has_preceding_check_call(pos, Some(value), rule)
            )
        }
    }

    fn transfer_list_append_like(
        &self,
        pos: StmtPos,
        place: &Place,
        value: &Operand,
        facts: &mut FactMap,
    ) {
        kill_clobbered_rules(facts, place);
        let Some(id) = self.direct_collection_local(place, pos) else {
            return;
        };
        let Some(existing) = facts.get(&id).cloned() else {
            return;
        };
        let candidates: Vec<MirElemRule> = match existing {
            LocalFacts::Empty => self.candidate_rules.clone(),
            LocalFacts::Rules(rules) => rules,
        };
        let kept: Vec<MirElemRule> = candidates
            .into_iter()
            .filter(|rule| {
                if let Some(inner) = peel_rule_layer(rule) {
                    self.operand_satisfies_rule(value, pos, facts, &inner)
                } else {
                    self.has_preceding_check_call(pos, Some(value), rule)
                }
            })
            .collect();
        if kept.is_empty() {
            facts.remove(&id);
        } else {
            facts.insert(id, LocalFacts::Rules(kept));
        }
    }

    fn transfer_swap(&self, pos: StmtPos, a: &Place, b: &Place, facts: &mut FactMap) {
        kill_clobbered_rules(facts, a);
        kill_clobbered_rules(facts, b);
        let same_coll = a.base == b.base
            && matches!(a.projections.as_slice(), [Projection::Index { .. }])
            && matches!(b.projections.as_slice(), [Projection::Index { .. }]);
        if same_coll {
            return;
        }
        for place in [a, b] {
            if let PlaceBase::Local(id) = place.base {
                facts.remove(&id);
            } else if let PlaceBase::Deref(id) = place.base
                && self.active_loan_for_holder(id, pos).is_none()
            {
                facts.remove(&id);
            }
        }
    }

    fn transfer_mut_loan_start(&self, pos: StmtPos, target: &Place, facts: &mut FactMap) {
        let root_id = match target.base {
            PlaceBase::Local(id) => Some(id),
            PlaceBase::Deref(id) if self.active_loan_for_holder(id, pos).is_none() => Some(id),
            _ => None,
        };
        let Some(id) = root_id else {
            return;
        };
        let enforced = self.local_rule(id);
        let Some(existing) = facts.get(&id).cloned() else {
            return;
        };
        let kept = match (existing, enforced) {
            (LocalFacts::Empty, Some(rule)) => vec![rule],
            (LocalFacts::Rules(rules), Some(rule)) => {
                rules.into_iter().filter(|r| r == &rule).collect()
            }
            _ => Vec::new(),
        };
        if kept.is_empty() {
            facts.remove(&id);
        } else {
            facts.insert(id, LocalFacts::Rules(kept));
        }
    }

    fn transfer_call(&self, pos: StmtPos, call: &CallSite<'_>, facts: &mut FactMap) {
        let callee_fn = call
            .callee_index
            .and_then(|idx| self.mir.functions.get(idx));
        if let Some(func) = callee_fn
            && let Some(spec) = func.rule_check_coll.as_ref()
            && let Some(rule) = rule_from_spec(spec, call.args)
            && let Some(Operand::Copy(place) | Operand::Move(place) | Operand::AddrOf(place)) =
                call.args.first()
            && let Some(id) = self.direct_collection_local(place, pos)
        {
            match facts.get_mut(&id) {
                Some(entry) => entry.add_rule(rule),
                None => {
                    facts.insert(id, LocalFacts::Rules(vec![rule]));
                }
            }
            return;
        }
        for (arg_idx, arg) in call.args.iter().enumerate() {
            let Operand::AddrOf(target) = arg else {
                continue;
            };
            kill_clobbered_rules(facts, target);
            self.transfer_mut_call_arg(pos, call, callee_fn, arg_idx, target, facts);
        }
        if let Some(dest) = call.dest {
            kill_clobbered_rules(facts, dest);
            if let Some(id) = self.direct_collection_local(dest, pos) {
                if let Some(ret_rule) = callee_fn
                    .and_then(|func| func.return_elem_rule.as_ref())
                    .and_then(|raw| instantiate_callee_rule(callee_fn?, raw, call.args))
                {
                    facts.insert(id, LocalFacts::Rules(vec![ret_rule]));
                } else {
                    facts.remove(&id);
                }
            }
        }
    }

    fn transfer_mut_call_arg(
        &self,
        pos: StmtPos,
        call: &CallSite<'_>,
        callee_fn: Option<&MirFn>,
        arg_idx: usize,
        target: &Place,
        facts: &mut FactMap,
    ) {
        let is_mut_param = self.call_arg_is_mut(call, callee_fn, arg_idx);
        if !is_mut_param {
            return;
        }
        if let Some(id) = self.direct_collection_local(target, pos) {
            let param_rule = callee_fn.and_then(|func| {
                let param_id = func.params.get(arg_idx)?;
                let raw = func.locals.get(param_id.0)?.elem_rule.as_ref()?;
                instantiate_callee_rule(func, raw, call.args)
            });
            let kept = match (facts.get(&id), param_rule) {
                (Some(LocalFacts::Empty), Some(rule)) => vec![rule],
                (Some(LocalFacts::Rules(rules)), Some(rule)) => {
                    rules.iter().filter(|r| *r == &rule).cloned().collect()
                }
                _ => Vec::new(),
            };
            if kept.is_empty() {
                facts.remove(&id);
            } else {
                facts.insert(id, LocalFacts::Rules(kept));
            }
            return;
        }
        let base_id = match target.base {
            PlaceBase::Local(id) => Some(id),
            PlaceBase::Deref(id) if self.active_loan_for_holder(id, pos).is_none() => Some(id),
            _ => None,
        };
        if let Some(id) = base_id {
            if matches!(target.projections.as_slice(), [Projection::Index { .. }]) {
                let target_operand = Operand::Copy(target.clone());
                let after = StmtPos {
                    block: pos.block,
                    stmt: pos.stmt + 1,
                };
                let kept = match facts.get(&id) {
                    Some(LocalFacts::Rules(rules)) => rules
                        .iter()
                        .filter(|rule| {
                            peel_rule_layer(rule).is_none()
                                && self
                                    .match_check_call_at(
                                        after,
                                        &CheckTarget::Operand(&target_operand),
                                        rule,
                                    )
                                    .is_some()
                        })
                        .cloned()
                        .collect(),
                    _ => Vec::new(),
                };
                if kept.is_empty() {
                    facts.remove(&id);
                } else {
                    facts.insert(id, LocalFacts::Rules(kept));
                }
            } else {
                facts.remove(&id);
            }
        }
    }

    fn facts_for_rvalue(
        &self,
        pos: StmtPos,
        rvalue: &Rvalue,
        facts: &FactMap,
    ) -> Option<LocalFacts> {
        if self.rvalue_is_guaranteed_empty(rvalue, pos, facts) {
            return Some(LocalFacts::Empty);
        }
        let matched: Vec<MirElemRule> = self
            .candidate_rules
            .iter()
            .filter(|rule| self.rvalue_satisfies_rule(pos, rvalue, facts, rule))
            .cloned()
            .collect();
        if matched.is_empty() {
            None
        } else {
            Some(LocalFacts::Rules(matched))
        }
    }

    fn rvalue_is_guaranteed_empty(&self, rvalue: &Rvalue, pos: StmtPos, facts: &FactMap) -> bool {
        match rvalue {
            Rvalue::ListZero { .. } => true,
            Rvalue::ArrayZero { len, .. } => *len == 0,
            Rvalue::ArrayLit { elems, .. } | Rvalue::ListLit { elems, .. } => elems.is_empty(),
            Rvalue::Use(Operand::ConstRef(const_id)) => {
                self.mir.consts.get(const_id.0).is_some_and(|constant| {
                    matches!(&constant.init, MirConstInit::Array { elems, .. } if elems.is_empty())
                        || matches!(&constant.init, MirConstInit::ArrayZero { len: 0, .. })
                })
            }
            Rvalue::Use(Operand::Copy(place) | Operand::Move(place))
            | Rvalue::ArrayToView { place, .. }
            | Rvalue::ListToView { place, .. }
            | Rvalue::ReadString(place)
            | Rvalue::Slice { place, .. }
            | Rvalue::ListClone { place, .. }
            | Rvalue::ListTryClone { place, .. }
            | Rvalue::ValueClone { place, .. } => self
                .direct_collection_local(place, pos)
                .is_some_and(|id| matches!(facts.get(&id), Some(LocalFacts::Empty))),
            _ => false,
        }
    }

    fn operand_satisfies_rule(
        &self,
        operand: &Operand,
        pos: StmtPos,
        facts: &FactMap,
        rule: &MirElemRule,
    ) -> bool {
        match operand {
            Operand::ConstRef(const_id) => {
                self.mir.consts.get(const_id.0).is_some_and(|constant| {
                    const_init_satisfies_rule(&constant.init, rule)
                        || matches!(
                            &constant.init,
                            MirConstInit::ArrayZero { len, .. }
                                if *len > 0 && self.has_preceding_check_call(pos, None, leaf_rule(rule))
                        )
                })
            }
            Operand::Copy(place) | Operand::Move(place) | Operand::AddrOf(place) => {
                self.place_satisfies_rule(place, pos, facts, rule, 0)
            }
            _ => false,
        }
    }

    fn place_base_satisfies_rule(
        &self,
        base: &PlaceBase,
        pos: StmtPos,
        facts: &FactMap,
        rule: &MirElemRule,
        depth: usize,
    ) -> bool {
        if depth > 16 {
            return false;
        }
        match base {
            PlaceBase::Local(id) => facts.get(id).is_some_and(|entry| entry.satisfies(rule)),
            PlaceBase::Deref(id) => {
                if let Some(loan) = self.active_loan_for_holder(*id, pos) {
                    let needed = if loan.loan_kind == LoanKind::For {
                        wrap_nested_rule(rule.clone())
                    } else {
                        rule.clone()
                    };
                    self.place_satisfies_rule(&loan.target, pos, facts, &needed, depth + 1)
                } else {
                    facts.get(id).is_some_and(|entry| entry.satisfies(rule))
                }
            }
            PlaceBase::Global(_) => false,
        }
    }

    fn place_satisfies_rule(
        &self,
        src: &Place,
        pos: StmtPos,
        facts: &FactMap,
        rule: &MirElemRule,
        depth: usize,
    ) -> bool {
        if depth > 16 {
            return false;
        }
        let mut needed = rule.clone();
        let mut idx = src.projections.len();
        while idx > 0 {
            idx -= 1;
            match &src.projections[idx] {
                Projection::RefDeref { .. } | Projection::PtrDeref { .. } => {}
                Projection::Index { .. } => {
                    needed = wrap_nested_rule(needed);
                }
                Projection::Field {
                    struct_id,
                    field_idx,
                    ..
                } => {
                    let field_rule = self
                        .mir
                        .structs
                        .get(struct_id.0)
                        .and_then(|struct_def| struct_def.fields.get(*field_idx))
                        .and_then(|field| field.elem_rule.as_ref())
                        .map(|raw| {
                            self.instantiate_rule(
                                raw,
                                Some((&src.base, &src.projections[..idx], &src.projections[idx])),
                            )
                        });
                    return field_rule.as_ref() == Some(&needed);
                }
            }
        }
        self.place_base_satisfies_rule(&src.base, pos, facts, &needed, depth)
    }

    fn rvalue_satisfies_rule(
        &self,
        pos: StmtPos,
        rvalue: &Rvalue,
        facts: &FactMap,
        rule: &MirElemRule,
    ) -> bool {
        match rvalue {
            Rvalue::ListZero { .. } => true,
            Rvalue::ArrayZero { len, .. } => {
                *len == 0 || (*len > 0 && self.has_preceding_check_call(pos, None, leaf_rule(rule)))
            }
            Rvalue::ArrayLit { elems, .. } | Rvalue::ListLit { elems, .. } => {
                if let Some(elem_coll_rule) = peel_rule_layer(rule) {
                    elems
                        .iter()
                        .all(|elem| self.operand_satisfies_rule(elem, pos, facts, &elem_coll_rule))
                } else {
                    elems
                        .iter()
                        .all(|elem| self.has_preceding_check_call(pos, Some(elem), rule))
                }
            }
            Rvalue::Use(operand) => self.operand_satisfies_rule(operand, pos, facts, rule),
            Rvalue::ArrayToView { place, .. }
            | Rvalue::ListToView { place, .. }
            | Rvalue::ReadString(place)
            | Rvalue::Slice { place, .. }
            | Rvalue::ListClone { place, .. }
            | Rvalue::ListTryClone { place, .. }
            | Rvalue::ValueClone { place, .. } => {
                self.place_satisfies_rule(place, pos, facts, rule, 0)
            }
            _ => false,
        }
    }

    fn has_preceding_coll_check_call(
        &self,
        call_pos: StmtPos,
        arg: &Operand,
        rule: &MirElemRule,
    ) -> bool {
        let mut current_block = call_pos.block;
        let mut limit = call_pos.stmt;
        let mut visited_blocks = HashSet::new();
        while visited_blocks.insert(current_block) {
            let stmts = &self.func.blocks[current_block].stmts;
            for stmt_idx in (0..limit).rev() {
                let stmt = &stmts[stmt_idx];
                if let MirStmt::Call { callee, args, .. } = stmt
                    && let Some(callee_fn) = self.mir.functions.get(callee.0)
                    && let Some(spec) = callee_fn.rule_check_coll.as_ref()
                    && let Some(coll_arg) = args.first()
                    && Self::spec_matches_rule(spec, rule, args)
                {
                    if operand_matches_target(coll_arg, &CheckTarget::Operand(arg)) {
                        return true;
                    }
                    if let Operand::Copy(place) | Operand::Move(place) = coll_arg
                        && let Some(tmp_id) = place_as_local(place)
                        && self.local_copied_from_operand(
                            StmtPos {
                                block: current_block,
                                stmt: stmt_idx,
                            },
                            tmp_id,
                            arg,
                            rule,
                        )
                    {
                        return true;
                    }
                }
                if stmt_clobbers(stmt, Some(arg), rule) {
                    return false;
                }
            }
            if self.predecessors[current_block].len() != 1 {
                return false;
            }
            current_block = self.predecessors[current_block][0];
            limit = self.func.blocks[current_block].stmts.len();
        }
        false
    }

    fn local_copied_from_operand(
        &self,
        check_pos: StmtPos,
        tmp_id: MirLocalId,
        expected: &Operand,
        rule: &MirElemRule,
    ) -> bool {
        let stmts = &self.func.blocks[check_pos.block].stmts;
        for stmt in stmts[..check_pos.stmt].iter().rev() {
            if let Some((dst_id, Rvalue::Use(src))) = assign_to_local(stmt)
                && dst_id == tmp_id
            {
                return operand_matches_target(src, &CheckTarget::Operand(expected));
            }
            let tmp_op = Operand::Copy(Place::local(tmp_id, MirType::Void));
            if stmt_clobbers(stmt, Some(&tmp_op), rule) || stmt_clobbers(stmt, Some(expected), rule)
            {
                return false;
            }
        }
        false
    }

    fn verify_all_stmts(&self, errors: &mut Vec<CheckError>) {
        for (block_idx, block) in self.func.blocks.iter().enumerate() {
            let mut facts = self.block_in[block_idx].clone().unwrap_or_default();
            for (stmt_idx, stmt) in block.stmts.iter().enumerate() {
                let pos = StmtPos {
                    block: block_idx,
                    stmt: stmt_idx,
                };
                if let Some(call_site) = call_site_of_stmt(stmt) {
                    self.verify_call(pos, call_site, &facts, errors);
                } else {
                    self.verify_non_call_stmt(pos, stmt, &facts, errors);
                }
                self.transfer_stmt(pos, stmt, &mut facts);
            }
            self.verify_terminator(block_idx, &facts, errors);
        }
    }

    fn verify_non_call_stmt(
        &self,
        pos: StmtPos,
        stmt: &MirStmt,
        facts: &FactMap,
        errors: &mut Vec<CheckError>,
    ) {
        match stmt {
            MirStmt::Assign {
                place,
                rvalue,
                span,
                line,
            } => self.verify_assign(
                StmtLoc {
                    pos,
                    span: *span,
                    line: *line,
                },
                place,
                rvalue,
                facts,
                errors,
            ),
            MirStmt::ListPush {
                place,
                value,
                span,
                line,
                ..
            }
            | MirStmt::ListInsert {
                place,
                value,
                span,
                line,
                ..
            } => self.verify_list_push(
                StmtLoc {
                    pos,
                    span: *span,
                    line: *line,
                },
                place,
                value,
                facts,
                errors,
            ),
            MirStmt::Swap {
                a, b, span, line, ..
            } => self.verify_swap(
                StmtLoc {
                    pos,
                    span: *span,
                    line: *line,
                },
                a,
                b,
                facts,
                errors,
            ),
            MirStmt::AtomicStore {
                place,
                value,
                span,
                line,
                ..
            }
            | MirStmt::LockSet {
                place,
                value,
                span,
                line,
                ..
            } => self.verify_assign(
                StmtLoc {
                    pos,
                    span: *span,
                    line: *line,
                },
                place,
                &Rvalue::Use(value.clone()),
                facts,
                errors,
            ),
            _ => {}
        }
    }

    fn verify_terminator(&self, block_idx: usize, facts: &FactMap, errors: &mut Vec<CheckError>) {
        let Some(ret_rule) = self.func.return_elem_rule.as_ref() else {
            return;
        };
        let block = &self.func.blocks[block_idx];
        let Terminator::Return(Some(value)) = &block.terminator else {
            return;
        };
        let end_pos = StmtPos {
            block: block_idx,
            stmt: block.stmts.len(),
        };
        let instantiated = self.instantiate_rule(ret_rule, None);
        if !self.operand_satisfies_rule(value, end_pos, facts, &instantiated)
            && !self.has_preceding_coll_check_call(end_pos, value, &instantiated)
        {
            self.emit_missing_collection_check(
                errors,
                self.func.span,
                self.func.decl_line,
                &instantiated,
            );
        }
    }

    fn verify_list_push(
        &self,
        loc: StmtLoc,
        collection: &Place,
        value: &Operand,
        facts: &FactMap,
        errors: &mut Vec<CheckError>,
    ) {
        if let PlaceRole::Collection {
            rule,
            readonly_loan,
        } = self.classify_place(collection, loc.pos)
        {
            let value_ok = if let Some(elem_coll_rule) = peel_rule_layer(&rule) {
                self.operand_satisfies_rule(value, loc.pos, facts, &elem_coll_rule)
            } else {
                self.has_preceding_check_call(loc.pos, Some(value), &rule)
            };
            if readonly_loan || !value_ok {
                self.emit_missing_check(errors, loc.span, loc.line);
            }
        }
    }

    fn verify_addr_of_assign(
        &self,
        loc: StmtLoc,
        dest: &Place,
        target: &Place,
        errors: &mut Vec<CheckError>,
    ) {
        match self.classify_place(target, loc.pos) {
            PlaceRole::Collection { rule, .. } => {
                let holder_ok = place_as_local(dest).is_some_and(|holder| {
                    self.has_matching_loan(holder, target, loc.pos)
                        || self.local_rule(holder).as_ref() == Some(&rule)
                });
                if !holder_ok {
                    self.emit_missing_check(errors, loc.span, loc.line);
                }
            }
            PlaceRole::Element { .. } | PlaceRole::VerifiedElemLoanDeref { .. } => {
                let holder_ok = place_as_local(dest)
                    .is_some_and(|holder| self.has_matching_loan(holder, target, loc.pos));
                if !holder_ok {
                    self.emit_missing_check(errors, loc.span, loc.line);
                }
            }
            PlaceRole::None => {}
        }
    }

    fn verify_struct_lit_elem_rules(
        &self,
        loc: StmtLoc,
        struct_index: usize,
        fields: &[(usize, Operand)],
        facts: &FactMap,
        errors: &mut Vec<CheckError>,
    ) {
        let Some(struct_def) = self.mir.structs.get(struct_index) else {
            return;
        };
        for (field_idx, field) in struct_def.fields.iter().enumerate() {
            let Some(raw_rule) = field.elem_rule.as_ref() else {
                continue;
            };
            let field_operand = fields
                .iter()
                .find(|(idx, _)| *idx == field_idx)
                .map(|(_, operand)| operand);
            let field_ok = field_operand
                .zip(instantiate_rule_from_operands(raw_rule, fields))
                .is_some_and(|(operand, rule)| {
                    self.operand_satisfies_rule(operand, loc.pos, facts, &rule)
                });
            if !field_ok {
                self.emit_missing_collection_check(errors, loc.span, loc.line, raw_rule);
            }
        }
    }

    fn verify_closure_capture_elem_rules(
        &self,
        loc: StmtLoc,
        fn_index: usize,
        captures: &[denim_mir::MirCaptureInit],
        facts: &FactMap,
        errors: &mut Vec<CheckError>,
    ) {
        let Some(closure_fn) = self.mir.functions.get(fn_index) else {
            return;
        };
        for (capture_init, capture_meta) in captures.iter().zip(&closure_fn.closure_captures) {
            let Some(raw_rule) = closure_fn
                .locals
                .get(capture_meta.local.0)
                .and_then(|local| local.elem_rule.as_ref())
            else {
                continue;
            };
            if matches!(capture_init.operand, Operand::AddrOf(_)) {
                continue;
            }
            if !self.operand_satisfies_rule(&capture_init.operand, loc.pos, facts, raw_rule) {
                self.emit_missing_check(errors, loc.span, loc.line);
            }
        }
    }

    fn verify_assign(
        &self,
        loc: StmtLoc,
        place: &Place,
        rvalue: &Rvalue,
        facts: &FactMap,
        errors: &mut Vec<CheckError>,
    ) {
        if let Rvalue::Use(Operand::AddrOf(target)) = rvalue {
            self.verify_addr_of_assign(loc, place, target, errors);
        }
        if let Rvalue::ListTryPush {
            place: collection,
            value,
            ..
        }
        | Rvalue::ListTryInsert {
            place: collection,
            value,
            ..
        } = rvalue
        {
            self.verify_list_push(loc, collection, value, facts, errors);
        }
        if let Rvalue::Replace {
            place: target,
            value,
            ..
        } = rvalue
        {
            let val_rv = Rvalue::Use(value.clone());
            match self.classify_place(target, loc.pos) {
                PlaceRole::Collection {
                    rule,
                    readonly_loan,
                } if readonly_loan
                    || (!self.rvalue_satisfies_rule(loc.pos, &val_rv, facts, &rule)
                        && !self.has_coll_check_call_after(loc.pos, target, &rule)) =>
                {
                    self.emit_missing_check(errors, loc.span, loc.line);
                }
                PlaceRole::Element {
                    rule,
                    readonly_loan,
                } if readonly_loan
                    || !self.has_preceding_check_call(loc.pos, Some(value), &rule) =>
                {
                    self.emit_missing_check(errors, loc.span, loc.line);
                }
                _ => {}
            }
        }
        if let Rvalue::StructLit { struct_id, fields } = rvalue {
            self.verify_struct_lit_elem_rules(loc, struct_id.0, fields, facts, errors);
        }
        if let Rvalue::MakeClosure {
            fn_id, captures, ..
        } = rvalue
        {
            self.verify_closure_capture_elem_rules(loc, fn_id.0, captures, facts, errors);
        }
        match self.classify_place(place, loc.pos) {
            PlaceRole::Collection {
                rule,
                readonly_loan,
            } if readonly_loan
                || (!self.rvalue_satisfies_rule(loc.pos, rvalue, facts, &rule)
                    && !self.has_coll_check_call_after(loc.pos, place, &rule)) =>
            {
                self.emit_missing_collection_check(errors, loc.span, loc.line, &rule);
            }
            PlaceRole::Element {
                rule,
                readonly_loan,
            } if readonly_loan
                || !matches!(
                    rvalue,
                    Rvalue::Use(value) if self.has_preceding_check_call(loc.pos, Some(value), &rule)
                ) =>
            {
                self.emit_missing_check(errors, loc.span, loc.line);
            }
            _ => {}
        }
    }

    fn verify_swap(
        &self,
        loc: StmtLoc,
        a: &Place,
        b: &Place,
        facts: &FactMap,
        errors: &mut Vec<CheckError>,
    ) {
        let role_a = self.classify_place(a, loc.pos);
        let role_b = self.classify_place(b, loc.pos);
        if is_readonly_role(&role_a) || is_readonly_role(&role_b) {
            self.emit_missing_check(errors, loc.span, loc.line);
            return;
        }
        if matches!(role_a, PlaceRole::Collection { .. })
            || matches!(role_b, PlaceRole::Collection { .. })
        {
            let a_ok = match &role_a {
                PlaceRole::Collection { rule, .. } => {
                    self.place_satisfies_rule(b, loc.pos, facts, rule, 0)
                }
                _ => true,
            };
            let b_ok = match &role_b {
                PlaceRole::Collection { rule, .. } => {
                    self.place_satisfies_rule(a, loc.pos, facts, rule, 0)
                }
                _ => true,
            };
            if !a_ok || !b_ok {
                self.emit_missing_check(errors, loc.span, loc.line);
            }
            return;
        }
        let operand_a = Operand::Copy(a.clone());
        let operand_b = Operand::Copy(b.clone());
        let same_coll = a.base == b.base
            && matches!(a.projections.as_slice(), [Projection::Index { .. }])
            && matches!(b.projections.as_slice(), [Projection::Index { .. }]);
        let ok = match (&role_a, &role_b) {
            (PlaceRole::Element { rule: rule_a, .. }, PlaceRole::Element { rule: rule_b, .. }) => {
                (same_coll && rule_a == rule_b)
                    || (self.has_preceding_check_call(loc.pos, Some(&operand_b), rule_a)
                        && self.has_preceding_check_call(loc.pos, Some(&operand_a), rule_b))
            }
            (PlaceRole::Element { rule: rule_a, .. }, _) => {
                self.has_preceding_check_call(loc.pos, Some(&operand_b), rule_a)
            }
            (_, PlaceRole::Element { rule: rule_b, .. }) => {
                self.has_preceding_check_call(loc.pos, Some(&operand_a), rule_b)
            }
            _ => true,
        };
        if !ok {
            self.emit_missing_check(errors, loc.span, loc.line);
        }
    }

    fn verify_call_dest(&self, pos: StmtPos, call: &CallSite<'_>, errors: &mut Vec<CheckError>) {
        let Some(dest) = call.dest else {
            return;
        };
        match self.classify_place(dest, pos) {
            PlaceRole::Collection {
                rule,
                readonly_loan,
            } => {
                let return_matches = call
                    .callee_index
                    .and_then(|idx| self.mir.functions.get(idx))
                    .and_then(|func| {
                        instantiate_callee_rule(func, func.return_elem_rule.as_ref()?, call.args)
                    })
                    == Some(rule.clone());
                if readonly_loan
                    || (!return_matches && !self.has_coll_check_call_after(pos, dest, &rule))
                {
                    self.emit_missing_collection_check(errors, call.span, call.line, &rule);
                }
            }
            PlaceRole::Element { .. } => {
                self.emit_missing_check(errors, call.span, call.line);
            }
            _ => {}
        }
    }

    fn call_arg_is_mut(
        &self,
        call: &CallSite<'_>,
        callee_fn: Option<&MirFn>,
        arg_idx: usize,
    ) -> bool {
        match call.arg_modes {
            Some(modes) => modes
                .get(arg_idx)
                .is_none_or(|mode| *mode == ParamMode::Mut),
            None => callee_fn.is_none_or(|func| {
                func.param_modes
                    .get(arg_idx)
                    .is_none_or(|mode| *mode == ParamMode::Mut)
                    || func
                        .params
                        .get(arg_idx)
                        .and_then(|param_id| func.locals.get(param_id.0))
                        .is_some_and(|local| local.mode == ParamMode::Mut)
            }),
        }
    }

    fn verify_call_arg_elem_rules(
        &self,
        pos: StmtPos,
        call: &CallSite<'_>,
        facts: &FactMap,
        errors: &mut Vec<CheckError>,
    ) {
        let Some(callee_fn) = call
            .callee_index
            .and_then(|idx| self.mir.functions.get(idx))
        else {
            return;
        };
        if callee_fn.rule_check_elem.is_some() || callee_fn.rule_check_coll.is_some() {
            return;
        }
        for (arg_idx, arg) in call.args.iter().enumerate() {
            let Some(param_id) = callee_fn.params.get(arg_idx) else {
                continue;
            };
            let Some(raw_rule) = callee_fn
                .locals
                .get(param_id.0)
                .and_then(|local| local.elem_rule.as_ref())
            else {
                continue;
            };
            let Some(expected_rule) = instantiate_callee_rule(callee_fn, raw_rule, call.args)
            else {
                let arg_span = call.arg_spans.get(arg_idx).copied().unwrap_or(call.span);
                self.emit_missing_check(errors, arg_span, call.line);
                continue;
            };
            let ok = self.operand_satisfies_rule(arg, pos, facts, &expected_rule)
                || self.has_preceding_coll_check_call(pos, arg, &expected_rule);
            if !ok {
                let arg_span = call.arg_spans.get(arg_idx).copied().unwrap_or(call.span);
                self.emit_missing_collection_check(errors, arg_span, call.line, &expected_rule);
            }
        }
    }

    fn collect_mut_call_elem_checks(
        &self,
        pos: StmtPos,
        call: &CallSite<'_>,
        errors: &mut Vec<CheckError>,
    ) -> Vec<(Span, Place, MirElemRule)> {
        let callee_fn = call
            .callee_index
            .and_then(|idx| self.mir.functions.get(idx));
        let mut pending_checks = Vec::new();
        for (arg_idx, arg) in call.args.iter().enumerate() {
            let Operand::AddrOf(target) = arg else {
                continue;
            };
            if !self.call_arg_is_mut(call, callee_fn, arg_idx) {
                continue;
            }
            let arg_span = call.arg_spans.get(arg_idx).copied().unwrap_or(call.span);
            let expected_rule = callee_fn.and_then(|func| {
                let param_id = func.params.get(arg_idx)?;
                let raw = func.locals.get(param_id.0)?.elem_rule.as_ref()?;
                instantiate_callee_rule(func, raw, call.args)
            });
            match self.classify_place(target, pos) {
                PlaceRole::Collection {
                    rule,
                    readonly_loan,
                } if readonly_loan || expected_rule.as_ref() != Some(&rule) => {
                    self.emit_missing_check(errors, arg_span, call.line);
                }
                PlaceRole::Element {
                    readonly_loan: true,
                    ..
                } => {
                    self.emit_missing_check(errors, arg_span, call.line);
                }
                PlaceRole::Element {
                    rule,
                    readonly_loan: false,
                }
                | PlaceRole::VerifiedElemLoanDeref { rule } => {
                    pending_checks.push((arg_span, target.clone(), rule));
                }
                _ => {}
            }
        }
        pending_checks
    }

    fn verify_call(
        &self,
        pos: StmtPos,
        call: CallSite<'_>,
        facts: &FactMap,
        errors: &mut Vec<CheckError>,
    ) {
        self.verify_call_dest(pos, &call, errors);
        self.verify_call_arg_elem_rules(pos, &call, facts, errors);
        let mut pending_checks = self.collect_mut_call_elem_checks(pos, &call, errors);
        let mut current_pos = StmtPos {
            block: pos.block,
            stmt: pos.stmt + 1,
        };
        while let Some((matched_idx, after_pos)) =
            pending_checks
                .iter()
                .enumerate()
                .find_map(|(idx, (_, place, rule))| {
                    let target_operand = Operand::Copy(place.clone());
                    self.match_check_call_at(
                        current_pos,
                        &CheckTarget::Operand(&target_operand),
                        rule,
                    )
                    .map(|next_pos| (idx, next_pos))
                })
        {
            pending_checks.remove(matched_idx);
            current_pos = after_pos;
        }
        for (arg_span, _, _) in pending_checks {
            self.emit_missing_check(errors, arg_span, call.line);
        }
    }
}
