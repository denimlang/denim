//! Plain-English wording for unproved runtime checks (moved out of `denim-prove`).

use std::collections::{BTreeMap, HashSet};

use denim_mir::{
    CheckFact, LenContainer, MirFn, MirLocalId, MirModule, MirStmt, MirType, Operand, Place,
    PlaceBase, Projection, Rvalue,
};
use denim_prove::{
    CoreState, Interval, OperandFact, PlaceBaseKey, PlaceKey, Sym, UnprovedEvidence,
};
use denim_sema::IntKind;

use super::KnownFact;

pub(super) struct ReportCtx<'a> {
    pub module: &'a MirModule,
    pub func: &'a MirFn,
    pub temp_len_names: BTreeMap<MirLocalId, String>,
}

pub(super) struct UnprovedReport {
    pub reason: String,
    pub full_reason: Option<String>,
    pub known: Vec<KnownFact>,
    pub missing: Option<String>,
    /// Condition that, tested before the check, would prove it.
    pub guard: Option<String>,
}

/// Scans `func` to map temporary locals holding `Rvalue::Len { place }` back to `a.len`.
pub(super) fn collect_temp_len_names(
    module: &MirModule,
    func: &MirFn,
) -> BTreeMap<MirLocalId, String> {
    let mut candidates: BTreeMap<MirLocalId, Option<String>> = BTreeMap::new();
    for bb in &func.blocks {
        for stmt in &bb.stmts {
            if let MirStmt::Assign { place, rvalue, .. } = stmt
                && place.projections.is_empty()
                && let PlaceBase::Local(lid) = place.base
                && func.locals[lid.0].is_temp
            {
                if let Rvalue::Len {
                    place: src_place,
                    container: LenContainer::View | LenContainer::List | LenContainer::String,
                } = rvalue.as_ref()
                {
                    let base = format_simple_place(src_place, func, module);
                    if is_hidden_temp_name(&base) {
                        candidates.insert(lid, None);
                    } else {
                        let alias = format!("{base}.len");
                        let entry = candidates.entry(lid).or_insert_with(|| Some(alias.clone()));
                        if entry.as_deref() != Some(alias.as_str()) {
                            *entry = None;
                        }
                    }
                } else {
                    candidates.insert(lid, None);
                }
            }
        }
    }
    candidates
        .into_iter()
        .filter_map(|(k, v)| v.map(|s| (k, s)))
        .collect()
}

/// Formats a `CheckFact` in readable form, resolving `.len` temporaries back to `a.len`.
pub(super) fn describe_fact(fact: &CheckFact, ctx: &ReportCtx<'_>) -> String {
    match fact {
        CheckFact::ArithNoOverflow { op, kind, lhs, rhs } => format!(
            "{} {} {} in {}",
            fmt_operand(lhs, ctx),
            op.as_str(),
            fmt_operand(rhs, ctx),
            kind.name()
        ),
        CheckFact::NegNoOverflow { kind, operand } => {
            format!("-{} in {}", fmt_operand(operand, ctx), kind.name())
        }
        CheckFact::DivNoOverflow { kind, lhs, rhs } => format!(
            "{} / {} in {}",
            fmt_operand(lhs, ctx),
            fmt_operand(rhs, ctx),
            kind.name()
        ),
        CheckFact::ShlNoOverflow { kind, lhs, rhs } => format!(
            "{} << {} in {}",
            fmt_operand(lhs, ctx),
            fmt_operand(rhs, ctx),
            kind.name()
        ),
        CheckFact::NonZero { divisor, .. } => format!("{} != 0", fmt_operand(divisor, ctx)),
        CheckFact::ShiftInRange { kind, shift } => {
            format!(
                "0 <= {} < {}",
                fmt_operand(shift, ctx),
                kind.bit_width_for(ctx.func.int_width)
            )
        }
        CheckFact::InBounds { index, len } => {
            let i = fmt_operand(index, ctx);
            format!("0 <= {i} && {i} < {}", fmt_operand(len, ctx))
        }
        CheckFact::SliceInBounds {
            start,
            end,
            len,
            inclusive,
        } => {
            let s = fmt_operand(start, ctx);
            let e = fmt_operand(end, ctx);
            let l = fmt_operand(len, ctx);
            if *inclusive {
                format!("0 <= {s} && {s} <= {e} && {e} < {l}")
            } else {
                format!("0 <= {s} && {s} <= {e} && {e} <= {l}")
            }
        }
        CheckFact::InIntRange { value, to, .. } => {
            format!("{} in {}", fmt_operand(value, ctx), to.name())
        }
        CheckFact::Panic { .. } => "unreachable (panic)".to_string(),
        CheckFact::StackDepth { .. } => "stack depth".to_string(),
        CheckFact::Assert {
            cond,
            is_test,
            origin,
            ..
        } => {
            if let denim_mir::AssertOrigin::LoopTermination { recursive_call, .. } = origin {
                if *recursive_call {
                    "recursion".to_string()
                } else {
                    "loop termination".to_string()
                }
            } else if *is_test {
                format!("test assert({})", fmt_operand(cond, ctx))
            } else {
                format!("assert({})", fmt_operand(cond, ctx))
            }
        }
        CheckFact::DisjointRanges {
            a_start,
            a_end,
            a_incl,
            b_start,
            b_end,
            b_incl,
        } => {
            if let Some((lhs, rhs)) = fact.as_point_pair() {
                format!("{} != {}", fmt_operand(lhs, ctx), fmt_operand(rhs, ctx))
            } else {
                let op_a = if *a_incl { "..=" } else { ".." };
                let op_b = if *b_incl { "..=" } else { ".." };
                format!(
                    "{}{op_a}{} disjoint from {}{op_b}{}",
                    fmt_operand(a_start, ctx),
                    fmt_operand(a_end, ctx),
                    fmt_operand(b_start, ctx),
                    fmt_operand(b_end, ctx),
                )
            }
        }
    }
}

/// Produces structured plain-English report details for an unproved check from raw evidence.
pub(super) fn build_unproved_report(
    evidence: Option<&UnprovedEvidence>,
    fact: &CheckFact,
    ctx: &ReportCtx<'_>,
) -> UnprovedReport {
    let fallback;
    let ev = match evidence {
        Some(ev) => ev,
        None => {
            fallback = UnprovedEvidence {
                core: CoreState::default(),
                operands: vec![
                    OperandFact {
                        sym: None,
                        interval: Interval::TOP,
                        type_bounds: Interval::TOP,
                    };
                    fact.operands().len()
                ],
                diffs: Vec::new(),
                fact_limit_reached: false,
            };
            &fallback
        }
    };
    match fact {
        CheckFact::InBounds { index, len } => report_in_bounds(ev, index, len, ctx),
        CheckFact::SliceInBounds {
            start,
            end,
            len,
            inclusive,
        } => report_slice_in_bounds(ev, start, end, len, *inclusive, ctx),
        CheckFact::NonZero {
            divisor, is_rem, ..
        } => {
            let (d_name, d_ok) = fmt_operand_report(divisor, ctx);
            let dc = expr_for_cmp(&d_name);
            let reason = if *is_rem {
                "remainder (%) divisor could be 0".to_string()
            } else {
                "divisor could be 0".to_string()
            };
            let known = collect_known_facts(&ev.core, &[(&ev.operands[0], &d_name, d_ok)], ctx);
            let guard = if d_ok {
                Some(format!("{dc} != 0"))
            } else {
                None
            };
            UnprovedReport {
                reason,
                full_reason: None,
                known,
                missing: Some(format!("{dc} != 0")),
                guard,
            }
        }
        CheckFact::ArithNoOverflow { .. }
        | CheckFact::NegNoOverflow { .. }
        | CheckFact::DivNoOverflow { .. }
        | CheckFact::ShlNoOverflow { .. } => report_overflow_check(ev, fact, ctx),
        CheckFact::ShiftInRange { kind, shift } => report_shift_in_range(ev, *kind, shift, ctx),
        CheckFact::InIntRange { value, to, .. } => report_in_int_range(ev, value, *to, ctx),
        // Added after proving, so it has no report entry.
        CheckFact::StackDepth { .. } => unreachable!("the stack test is never put to the prover"),
        CheckFact::Panic { .. } => UnprovedReport {
            reason: "reachable panic".to_string(),
            full_reason: None,
            known: Vec::new(),
            missing: None,
            guard: None,
        },
        CheckFact::Assert {
            cond,
            is_test,
            message,
            origin,
            ..
        } => report_assert_check(ev, cond, *is_test, message, origin, ctx),
        CheckFact::DisjointRanges { .. } => report_disjoint_ranges(ev, fact, ctx),
    }
}

fn report_disjoint_ranges(
    ev: &UnprovedEvidence,
    fact: &CheckFact,
    ctx: &ReportCtx<'_>,
) -> UnprovedReport {
    let CheckFact::DisjointRanges {
        a_start,
        a_end,
        a_incl,
        b_start,
        b_end,
        b_incl,
    } = fact
    else {
        unreachable!("report_disjoint_ranges called with non-DisjointRanges fact");
    };
    if let Some((lhs, rhs)) = fact.as_point_pair() {
        let (a_name, a_ok) = fmt_operand_report(lhs, ctx);
        let (b_name, b_ok) = fmt_operand_report(rhs, ctx);
        let known = collect_known_facts(
            &ev.core,
            &[
                (&ev.operands[0], &a_name, a_ok),
                (&ev.operands[1], &b_name, b_ok),
            ],
            ctx,
        );
        let guard = if a_ok && b_ok {
            Some(format!("{a_name} != {b_name}"))
        } else {
            None
        };
        return UnprovedReport {
            reason: "values could be equal".to_string(),
            full_reason: None,
            known,
            missing: Some(format!("{a_name} != {b_name}")),
            guard,
        };
    }
    let (a0, a0_ok) = fmt_operand_report(a_start, ctx);
    let (a1, a1_ok) = fmt_operand_report(a_end, ctx);
    let (b0, b0_ok) = fmt_operand_report(b_start, ctx);
    let (b1, b1_ok) = fmt_operand_report(b_end, ctx);
    let known = collect_known_facts(
        &ev.core,
        &[
            (&ev.operands[0], &a0, a0_ok),
            (&ev.operands[1], &a1, a1_ok),
            (&ev.operands[2], &b0, b0_ok),
            (&ev.operands[3], &b1, b1_ok),
        ],
        ctx,
    );
    let op_a = if *a_incl { "..=" } else { ".." };
    let op_b = if *b_incl { "..=" } else { ".." };
    UnprovedReport {
        reason: "ranges could overlap".to_string(),
        full_reason: None,
        known,
        missing: Some(format!("{a0}{op_a}{a1} and {b0}{op_b}{b1} do not overlap")),
        guard: None,
    }
}

fn report_overflow_check(
    ev: &UnprovedEvidence,
    fact: &CheckFact,
    ctx: &ReportCtx<'_>,
) -> UnprovedReport {
    match fact {
        CheckFact::ArithNoOverflow { op, kind, lhs, rhs } => {
            let (a_name, a_ok) = fmt_operand_report(lhs, ctx);
            let (b_name, b_ok) = fmt_operand_report(rhs, ctx);
            let known = collect_known_facts(
                &ev.core,
                &[
                    (&ev.operands[0], &a_name, a_ok),
                    (&ev.operands[1], &b_name, b_ok),
                ],
                ctx,
            );
            let expr_str = format!("{a_name} {} {b_name}", op.as_str());
            UnprovedReport {
                reason: format!("could overflow {}", kind.name()),
                full_reason: None,
                known,
                missing: Some(format!("{expr_str} fits in {}", kind.name())),
                guard: None,
            }
        }
        CheckFact::NegNoOverflow { kind, operand } => {
            let (x_name, x_ok) = fmt_operand_report(operand, ctx);
            let xc = expr_for_cmp(&x_name);
            let known = collect_known_facts(&ev.core, &[(&ev.operands[0], &x_name, x_ok)], ctx);
            let min_v = kind.min_value_for(ctx.func.int_width);
            let guard = if x_ok {
                Some(format!("{xc} > {min_v}"))
            } else {
                None
            };
            UnprovedReport {
                reason: format!("negation could overflow {}", kind.name()),
                full_reason: None,
                known,
                missing: Some(format!("-{x_name} fits in {}", kind.name())),
                guard,
            }
        }
        CheckFact::DivNoOverflow { kind, lhs, rhs } => {
            let (a_name, a_ok) = fmt_operand_report(lhs, ctx);
            let (b_name, b_ok) = fmt_operand_report(rhs, ctx);
            let known = collect_known_facts(
                &ev.core,
                &[
                    (&ev.operands[0], &a_name, a_ok),
                    (&ev.operands[1], &b_name, b_ok),
                ],
                ctx,
            );
            let min_label =
                if *kind == IntKind::Int && ctx.func.int_width != denim_sema::IntWidth::Pin64 {
                    "MinInt".to_string()
                } else {
                    kind.min_value_for(ctx.func.int_width).to_string()
                };
            let ac = expr_for_cmp(&a_name);
            let bc = expr_for_cmp(&b_name);
            UnprovedReport {
                reason: format!("division could overflow {}", kind.name()),
                full_reason: None,
                known,
                missing: Some(format!("{ac} != {min_label} or {bc} != -1")),
                guard: None,
            }
        }
        CheckFact::ShlNoOverflow { kind, lhs, rhs } => {
            let (a_name, a_ok) = fmt_operand_report(lhs, ctx);
            let (b_name, b_ok) = fmt_operand_report(rhs, ctx);
            let known = collect_known_facts(
                &ev.core,
                &[
                    (&ev.operands[0], &a_name, a_ok),
                    (&ev.operands[1], &b_name, b_ok),
                ],
                ctx,
            );
            UnprovedReport {
                reason: format!("shift could overflow {}", kind.name()),
                full_reason: None,
                known,
                missing: Some(format!("{a_name} << {b_name} fits in {}", kind.name())),
                guard: None,
            }
        }
        _ => unreachable!(),
    }
}

fn report_assert_check(
    ev: &UnprovedEvidence,
    cond: &Operand,
    is_test: bool,
    message: &[denim_mir::MirPrintPart],
    origin: &denim_mir::AssertOrigin,
    ctx: &ReportCtx<'_>,
) -> UnprovedReport {
    if matches!(origin, denim_mir::AssertOrigin::LoopTermination { .. })
        && let Some(denim_mir::MirPrintPart::Literal(lit)) = message.first()
    {
        return UnprovedReport {
            reason: lit.clone(),
            full_reason: Some(lit.clone()),
            known: Vec::new(),
            missing: None,
            guard: None,
        };
    }

    let (cmp_missing, mut ref_ops) = collect_assert_cond_info(cond, ctx);
    for part in message {
        if let denim_mir::MirPrintPart::Value { operand, .. } = part {
            push_unique_operand(&mut ref_ops, operand);
        }
    }

    if !matches!(
        origin,
        denim_mir::AssertOrigin::Body | denim_mir::AssertOrigin::LoopInvariant { .. }
    ) && let Some(denim_mir::MirPrintPart::Literal(lit)) = message.first()
    {
        for (prefix, noun) in [
            ("rule failed: ", "rule"),
            ("requirement failed: ", "requirement"),
            ("promise failed: ", "promise"),
        ] {
            if let Some(rest) = lit.strip_prefix(prefix) {
                let rule_text = rest.split(" (").next().unwrap_or(rest).trim();
                let missing = cmp_missing.unwrap_or_else(|| rule_text.to_string());
                let known = collect_known_for_operands(&ev.core, &ref_ops, Some(&missing), ctx);
                let full_reason = if let denim_mir::AssertOrigin::CallerReq {
                    callee, inferred, ..
                } = origin
                    && *inferred
                {
                    let callee_name = ctx
                        .module
                        .functions
                        .get(callee.0)
                        .map_or("callee", |f| f.name.as_str());
                    format!("{noun} `{missing}` needed by `{callee_name}` could fail")
                } else {
                    format!("{noun} `{rule_text}` could fail")
                };
                return UnprovedReport {
                    reason: format!("{noun} could fail"),
                    full_reason: Some(full_reason),
                    known,
                    missing: Some(missing),
                    guard: None,
                };
            }
        }
    }
    let kw = if is_test { "test assert" } else { "assert" };
    let missing = cmp_missing.or_else(|| {
        let (cond_name, ok) = fmt_operand_report(cond, ctx);
        ok.then_some(cond_name)
    });
    let known = collect_known_for_operands(&ev.core, &ref_ops, missing.as_deref(), ctx);
    UnprovedReport {
        reason: format!("{kw} could fail"),
        full_reason: None,
        known,
        missing,
        guard: None,
    }
}

fn push_unique_operand<'a>(out: &mut Vec<&'a Operand>, op: &'a Operand) {
    if !out.contains(&op) {
        out.push(op);
    }
}

fn resolve_single_use_temp<'a>(mut op: &'a Operand, ctx: &'a ReportCtx<'a>) -> &'a Operand {
    for _ in 0..8 {
        let (Operand::Copy(p) | Operand::Move(p)) = op else {
            break;
        };
        if !p.projections.is_empty() {
            break;
        }
        let PlaceBase::Local(lid) = p.base else {
            break;
        };
        if !ctx.func.locals[lid.0].is_temp || ctx.temp_len_names.contains_key(&lid) {
            break;
        }
        let mut found: Option<&'a Operand> = None;
        let mut count = 0usize;
        for bb in &ctx.func.blocks {
            for stmt in &bb.stmts {
                if let MirStmt::Assign { place, rvalue, .. } = stmt
                    && place.projections.is_empty()
                    && place.base == PlaceBase::Local(lid)
                {
                    count += 1;
                    if let Rvalue::Use(src) = rvalue.as_ref() {
                        found = Some(src);
                    } else {
                        found = None;
                    }
                }
            }
        }
        if count == 1
            && let Some(src) = found
        {
            op = src;
        } else {
            break;
        }
    }
    op
}

fn collect_assert_cond_info<'a>(
    cond: &'a Operand,
    ctx: &'a ReportCtx<'a>,
) -> (Option<String>, Vec<&'a Operand>) {
    let mut ops: Vec<&'a Operand> = Vec::new();
    let Some(cond_local) = (match resolve_single_use_temp(cond, ctx) {
        Operand::Copy(p) | Operand::Move(p) if p.projections.is_empty() => match p.base {
            PlaceBase::Local(id) => Some(id),
            _ => None,
        },
        _ => None,
    }) else {
        return (None, ops);
    };

    let mut total_assigns = 0usize;
    let mut cmp_defs: Vec<(denim_sema::BinaryOp, &'a Operand, &'a Operand)> = Vec::new();
    for bb in &ctx.func.blocks {
        for stmt in &bb.stmts {
            if let MirStmt::Assign { place, rvalue, .. } = stmt
                && place.projections.is_empty()
                && place.base == PlaceBase::Local(cond_local)
            {
                total_assigns += 1;
                if let Rvalue::Binary { op, lhs, rhs, .. } = rvalue.as_ref()
                    && matches!(
                        op,
                        denim_sema::BinaryOp::Lt
                            | denim_sema::BinaryOp::LtEq
                            | denim_sema::BinaryOp::Gt
                            | denim_sema::BinaryOp::GtEq
                            | denim_sema::BinaryOp::Eq
                            | denim_sema::BinaryOp::NotEq
                    )
                {
                    let lhs = resolve_single_use_temp(lhs, ctx);
                    let rhs = resolve_single_use_temp(rhs, ctx);
                    cmp_defs.push((*op, lhs, rhs));
                    push_unique_operand(&mut ops, lhs);
                    push_unique_operand(&mut ops, rhs);
                }
            }
        }
    }

    let cmp_missing = if total_assigns == 1 && cmp_defs.len() == 1 {
        let (op, lhs, rhs) = cmp_defs[0];
        let (lhs_name, lhs_ok) = fmt_operand_report(lhs, ctx);
        let (rhs_name, rhs_ok) = fmt_operand_report(rhs, ctx);
        if lhs_ok && rhs_ok {
            Some(format!(
                "{} {} {}",
                expr_for_cmp(&lhs_name),
                op.as_str(),
                expr_for_cmp(&rhs_name)
            ))
        } else {
            None
        }
    } else {
        None
    };

    (cmp_missing, ops)
}

fn static_type_bounds(ty: &MirType) -> Interval {
    match ty {
        MirType::Int(IntKind::Int) => Interval::TOP,
        MirType::Int(k) => Interval::range(k.min_value(), k.max_value()),
        MirType::Bool => Interval::range(0, 1),
        _ => Interval::TOP,
    }
}

fn operand_fact_from_core(core: &CoreState, op: &Operand) -> OperandFact {
    match op {
        Operand::Copy(p) | Operand::Move(p) => {
            let type_bounds = static_type_bounds(&p.ty);
            let sym = PlaceKey::from_place(p).map(Sym::Place);
            let interval = sym
                .as_ref()
                .and_then(|s| core.intervals.get(s).copied())
                .unwrap_or(type_bounds);
            OperandFact {
                sym,
                interval,
                type_bounds,
            }
        }
        Operand::ConstInt(v, _) => OperandFact {
            sym: None,
            interval: Interval::exact(*v),
            type_bounds: Interval::exact(*v),
        },
        Operand::ConstBool(b) => {
            let v = i128::from(*b);
            OperandFact {
                sym: None,
                interval: Interval::exact(v),
                type_bounds: Interval::range(0, 1),
            }
        }
        _ => OperandFact {
            sym: None,
            interval: Interval::TOP,
            type_bounds: Interval::TOP,
        },
    }
}

fn contains_missing_var(missing: &str, name: &str) -> bool {
    let is_ident_char = |c: char| c.is_alphanumeric() || c == '_';
    for (start, _) in missing.match_indices(name) {
        let end = start + name.len();
        let left_ok = missing[..start]
            .chars()
            .next_back()
            .is_none_or(|c| !is_ident_char(c) && c != '.');
        let right_ok = missing[end..]
            .chars()
            .next()
            .is_none_or(|c| !is_ident_char(c) && c != '.');
        if left_ok && right_ok {
            return true;
        }
    }
    false
}

fn collect_known_for_operands(
    core: &CoreState,
    operands: &[&Operand],
    missing: Option<&str>,
    ctx: &ReportCtx<'_>,
) -> Vec<KnownFact> {
    let evaluated: Vec<(OperandFact, String, bool)> = operands
        .iter()
        .filter_map(|op| {
            let (name, ok) = fmt_operand_report(op, ctx);
            if !ok || is_hidden_temp_name(&name) {
                return None;
            }
            Some((operand_fact_from_core(core, op), name, true))
        })
        .collect();
    let use_missing_filter = missing.is_some_and(|m| {
        evaluated
            .iter()
            .any(|(_, name, _)| contains_missing_var(m, name))
    });
    let mut seen_names: HashSet<&str> = HashSet::new();
    let mut refs: Vec<(&OperandFact, &String, bool)> = Vec::new();
    for (fact, name, ok) in &evaluated {
        if use_missing_filter
            && let Some(m) = missing
            && !contains_missing_var(m, name)
        {
            continue;
        }
        if seen_names.insert(name.as_str()) {
            refs.push((fact, name, *ok));
        }
    }
    collect_known_facts(core, &refs, ctx)
}

fn report_in_bounds(
    ev: &UnprovedEvidence,
    index: &Operand,
    len: &Operand,
    ctx: &ReportCtx<'_>,
) -> UnprovedReport {
    let (i_name, i_ok) = fmt_operand_report(index, ctx);
    let (l_name, l_ok) = fmt_operand_report(len, ctx);
    let idx = &ev.operands[0];
    let len_v = &ev.operands[1];
    let non_neg = idx.interval.lo.is_some_and(|l| l >= 0);
    let diff = ev.diff_bound(0, 1);
    let lt_len = diff.is_some_and(|c| c <= -1);
    let le_len = diff == Some(0);
    let reason = match (non_neg, lt_len, le_len) {
        (false, false, true) => "index could be negative, or equal to length".to_string(),
        (false, false, false) => "index could be negative, or past the end".to_string(),
        (true, false, true) => "index could be equal to length".to_string(),
        (true, false, false) => "index could be past the end".to_string(),
        (false, true, _) => "index could be negative".to_string(),
        (true, true, _) => "index could be out of bounds".to_string(),
    };
    let known = match (non_neg, lt_len) {
        (true, true) => Vec::new(),
        (false, true) => collect_known_facts(&ev.core, &[(idx, &i_name, i_ok)], ctx),
        _ => collect_known_facts(
            &ev.core,
            &[(idx, &i_name, i_ok), (len_v, &l_name, l_ok)],
            ctx,
        ),
    };
    let ic = expr_for_cmp(&i_name);
    let lc = expr_for_cmp(&l_name);
    let missing = match (non_neg, lt_len) {
        (false, false) => Some(format!("{ic} >= 0, and {ic} < {lc}")),
        (false, true) => Some(format!("{ic} >= 0")),
        (true, false) => Some(format!("{ic} < {lc}")),
        (true, true) => None,
    };
    let guard = if i_ok && l_ok {
        match (non_neg, lt_len) {
            (false, false) => Some(format!("{ic} >= 0 && {ic} < {lc}")),
            (false, true) => Some(format!("{ic} >= 0")),
            (true, false) => Some(format!("{ic} < {lc}")),
            (true, true) => None,
        }
    } else {
        None
    };
    UnprovedReport {
        reason,
        full_reason: None,
        known,
        missing,
        guard,
    }
}

fn report_slice_in_bounds(
    ev: &UnprovedEvidence,
    start: &Operand,
    end: &Operand,
    len: &Operand,
    inclusive: bool,
    ctx: &ReportCtx<'_>,
) -> UnprovedReport {
    let (s_name, s_ok) = fmt_operand_report(start, ctx);
    let (e_name, e_ok) = fmt_operand_report(end, ctx);
    let (l_name, l_ok) = fmt_operand_report(len, ctx);
    let sc = expr_for_cmp(&s_name);
    let ec = expr_for_cmp(&e_name);
    let lc = expr_for_cmp(&l_name);
    let s = &ev.operands[0];
    let e = &ev.operands[1];
    let l = &ev.operands[2];
    let mut parts = Vec::new();
    let mut need_s = false;
    let mut need_e = false;
    let mut need_l = false;
    if !s.interval.lo.is_some_and(|v| v >= 0) {
        parts.push(format!("{sc} >= 0"));
        need_s = true;
    }
    if !ev.diff_bound(0, 1).is_some_and(|c| c <= 0) {
        parts.push(format!("{sc} <= {ec}"));
        need_s = true;
        need_e = true;
    }
    if inclusive {
        if !ev.diff_bound(1, 2).is_some_and(|c| c <= -1) {
            parts.push(format!("{ec} < {lc}"));
            need_e = true;
            need_l = true;
        }
    } else if !ev.diff_bound(1, 2).is_some_and(|c| c <= 0) {
        parts.push(format!("{ec} <= {lc}"));
        need_e = true;
        need_l = true;
    }
    let mut known_ops = Vec::new();
    if need_s {
        known_ops.push((s, &s_name, s_ok));
    }
    if need_e {
        known_ops.push((e, &e_name, e_ok));
    }
    if need_l {
        known_ops.push((l, &l_name, l_ok));
    }
    let known = collect_known_facts(&ev.core, &known_ops, ctx);
    let missing = (!parts.is_empty()).then(|| join_with_and(&parts));
    let guard = if parts.is_empty() || !(s_ok && e_ok && l_ok) {
        None
    } else {
        Some(parts.join(" && "))
    };
    UnprovedReport {
        reason: "slice bounds could be out of range".to_string(),
        full_reason: None,
        known,
        missing,
        guard,
    }
}

fn report_shift_in_range(
    ev: &UnprovedEvidence,
    kind: IntKind,
    shift: &Operand,
    ctx: &ReportCtx<'_>,
) -> UnprovedReport {
    let (s_name, s_ok) = fmt_operand_report(shift, ctx);
    let sc = expr_for_cmp(&s_name);
    let s = &ev.operands[0];
    let w = i128::from(kind.bit_width_for(ctx.func.int_width));
    let ge0 = s.interval.lo.is_some_and(|l| l >= 0);
    let ltw = s.interval.hi.is_some_and(|h| h < w);
    let reason = match (ge0, ltw) {
        (false, false) => format!("shift count could be negative or >= {w}"),
        (true, false) => format!("shift count could be >= {w}"),
        (false, true) => "shift count could be negative".to_string(),
        (true, true) => format!("shift count could be outside 0..{w}"),
    };
    let missing = match (ge0, ltw) {
        (false, false) => Some(format!("{sc} >= 0, and {sc} < {w}")),
        (false, true) => Some(format!("{sc} >= 0")),
        (true, false) => Some(format!("{sc} < {w}")),
        (true, true) => None,
    };
    let guard = if s_ok {
        match (ge0, ltw) {
            (false, false) => Some(format!("{sc} >= 0 && {sc} < {w}")),
            (false, true) => Some(format!("{sc} >= 0")),
            (true, false) => Some(format!("{sc} < {w}")),
            (true, true) => None,
        }
    } else {
        None
    };
    let known = collect_known_facts(&ev.core, &[(s, &s_name, s_ok)], ctx);
    UnprovedReport {
        reason,
        full_reason: None,
        known,
        missing,
        guard,
    }
}

fn report_in_int_range(
    ev: &UnprovedEvidence,
    value: &Operand,
    to: IntKind,
    ctx: &ReportCtx<'_>,
) -> UnprovedReport {
    let (v_name, v_ok) = fmt_operand_report(value, ctx);
    let vc = expr_for_cmp(&v_name);
    let v = &ev.operands[0];
    let min_v = to.min_value_for(ctx.func.int_width);
    let max_v = to.max_value_for(ctx.func.int_width);
    let ge_min = v.interval.lo.is_some_and(|l| l >= min_v);
    let le_max = v.interval.hi.is_some_and(|h| h <= max_v);
    let missing = match (ge_min, le_max) {
        (false, true) if min_v == 0 => Some(format!("{vc} >= 0")),
        (false, false) | (false, true) | (true, false) => {
            Some(format!("{vc} fits in {}", to.name()))
        }
        (true, true) => None,
    };
    let guard = if v_ok {
        match (ge_min, le_max) {
            (false, false) => Some(format!("{vc} >= {min_v} && {vc} <= {max_v}")),
            (false, true) => Some(format!("{vc} >= {min_v}")),
            (true, false) => Some(format!("{vc} <= {max_v}")),
            (true, true) => None,
        }
    } else {
        None
    };
    let known = collect_known_facts(&ev.core, &[(v, &v_name, v_ok)], ctx);
    UnprovedReport {
        reason: format!("could be outside {}", to.name()),
        full_reason: None,
        known,
        missing,
        guard,
    }
}

fn join_with_and(parts: &[String]) -> String {
    match parts {
        [] => String::new(),
        [a] => a.clone(),
        [a, b] => format!("{a}, and {b}"),
        _ => {
            let (last, init) = parts.split_last().expect("non-empty");
            format!("{}, and {last}", init.join(", "))
        }
    }
}

fn display_interval(iv: Interval, name: &str) -> Option<String> {
    match (iv.lo, iv.hi) {
        (Some(a), Some(b)) if a == b => Some(format!("{name} == {a}")),
        (Some(a), Some(b)) => Some(format!("{name} in {a}..={b}")),
        (Some(a), None) => Some(format!("{name} >= {a}")),
        (None, Some(b)) => Some(format!("{name} <= {b}")),
        (None, None) => None,
    }
}

fn is_temp_place_sym(sym: &Sym, ctx: &ReportCtx<'_>) -> bool {
    match sym {
        Sym::Place(pk) => {
            let loc = &ctx.func.locals[pk.base_local_id().0];
            loc.is_temp && !ctx.temp_len_names.contains_key(&loc.id)
        }
        Sym::Len(pk) => {
            let loc = &ctx.func.locals[pk.base_local_id().0];
            loc.is_temp && loc.source_expr.is_none() && !ctx.temp_len_names.contains_key(&loc.id)
        }
        Sym::Tag(_)
        | Sym::Payload { .. }
        | Sym::ElemLen { .. }
        | Sym::EntryParam { .. }
        | Sym::CallPre { .. } => true,
        Sym::MaxInt | Sym::MinInt => false,
    }
}

fn is_expr_temp_sym(sym: &Sym, ctx: &ReportCtx<'_>) -> bool {
    match sym {
        Sym::Place(pk) | Sym::Len(pk) => {
            let loc = &ctx.func.locals[pk.base_local_id().0];
            loc.is_temp && loc.source_expr.is_some()
        }
        _ => false,
    }
}

fn format_place_key(pk: &PlaceKey, ctx: &ReportCtx<'_>) -> String {
    let loc = &ctx.func.locals[pk.base_local_id().0];
    let mut s = if loc.is_temp && pk.fields.is_empty() {
        if let Some(src) = &loc.source_expr {
            return src.clone();
        }
        if let Some(alias) = ctx.temp_len_names.get(&loc.id) {
            return alias.clone();
        }
        loc.name.clone()
    } else if loc.is_temp {
        loc.source_expr.clone().unwrap_or_else(|| loc.name.clone())
    } else {
        loc.name.clone()
    };
    let mut cur_ty: Option<&MirType> = Some(match pk.base {
        PlaceBaseKey::Local(_) => &loc.ty,
        PlaceBaseKey::Deref(_) => match &loc.ty {
            MirType::Ptr(inner) => inner.as_ref(),
            other => other,
        },
    });
    for &fidx in &pk.fields {
        if let Some(MirType::Struct(sid)) = cur_ty
            && let Some(st) = ctx.module.structs.get(sid.0)
            && let Some(field) = st.fields.get(fidx)
        {
            s.push('.');
            s.push_str(&field.name);
            cur_ty = Some(&field.ty);
        } else {
            s.push_str(&format!(".{fidx}"));
            cur_ty = None;
        }
    }
    s
}

fn format_simple_place(place: &Place, func: &MirFn, module: &MirModule) -> String {
    let mut s = match place.base {
        PlaceBase::Local(id) | PlaceBase::Deref(id) => {
            let loc = &func.locals[id.0];
            if loc.is_temp {
                loc.source_expr.clone().unwrap_or_else(|| loc.name.clone())
            } else {
                loc.name.clone()
            }
        }
        PlaceBase::Global(gid) => module
            .globals
            .get(gid.0)
            .map_or_else(|| format!("global#{}", gid.0), |g| g.name.clone()),
    };
    for proj in &place.projections {
        match proj {
            Projection::Field {
                struct_id,
                field_idx,
                ..
            } => {
                if let Some(st) = module.structs.get(struct_id.0)
                    && let Some(f) = st.fields.get(*field_idx)
                {
                    s.push('.');
                    s.push_str(&f.name);
                } else {
                    s.push_str(&format!(".{field_idx}"));
                }
            }
            Projection::Index { .. } => s.push_str("[_]"),
            Projection::RefDeref { .. } | Projection::PtrDeref { .. } => {}
        }
    }
    s
}

fn fmt_sym_name(sym: &Sym, ctx: &ReportCtx<'_>) -> String {
    match sym {
        Sym::Place(pk) => format_place_key(pk, ctx),
        Sym::Len(pk) => format!("{}.len", format_place_key(pk, ctx)),
        Sym::Tag(pk) => format!("{}.tag", format_place_key(pk, ctx)),
        Sym::Payload { .. }
        | Sym::ElemLen { .. }
        | Sym::EntryParam { .. }
        | Sym::CallPre { .. } => "_t0".to_string(),
        Sym::MaxInt => "int.MAX".to_string(),
        Sym::MinInt => "int.MIN".to_string(),
    }
}

fn is_hidden_temp_name(name: &str) -> bool {
    name.split(['.', '[', ']', ' ', '(', ')']).any(|part| {
        (part.starts_with("_t") && part.len() > 2 && part[2..].bytes().all(|b| b.is_ascii_digit()))
            || (part.starts_with("_lt")
                && part.len() > 3
                && part[3..].bytes().all(|b| b.is_ascii_digit()))
    })
}

fn fmt_operand_report(op: &Operand, ctx: &ReportCtx<'_>) -> (String, bool) {
    let raw = fmt_operand(op, ctx);
    if is_hidden_temp_name(&raw)
        || (raw.contains("_t") || raw.contains("_lt")) && operand_has_unnamed_temp(op, ctx)
    {
        ("this value".to_string(), false)
    } else {
        (raw, true)
    }
}

fn operand_has_unnamed_temp(op: &Operand, ctx: &ReportCtx<'_>) -> bool {
    match op {
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => place_has_unnamed_temp(p, ctx),
        _ => false,
    }
}

fn place_has_unnamed_temp(p: &Place, ctx: &ReportCtx<'_>) -> bool {
    let base_id = match p.base {
        PlaceBase::Local(id) | PlaceBase::Deref(id) => id,
        PlaceBase::Global(_) => return false,
    };
    let loc = &ctx.func.locals[base_id.0];
    if loc.is_temp && loc.source_expr.is_none() && !ctx.temp_len_names.contains_key(&loc.id) {
        return true;
    }
    p.projections.iter().any(|proj| match proj {
        Projection::Index { index, .. } => operand_has_unnamed_temp(index, ctx),
        Projection::Field { .. } | Projection::RefDeref { .. } | Projection::PtrDeref { .. } => {
            false
        }
    })
}

fn expr_for_cmp(name: &str) -> String {
    let needs_parens = name.starts_with("if ")
        || name.starts_with("switch ")
        || name.contains(" & ")
        || name.contains(" | ")
        || name.contains(" ^ ")
        || name.contains(" << ")
        || name.contains(" >> ")
        || name.contains(" && ")
        || name.contains(" || ")
        || name.contains(" or ");
    if needs_parens && !(name.starts_with('(') && name.ends_with(')')) {
        format!("({name})")
    } else {
        name.to_string()
    }
}

fn is_exact_const_iv(iv: Interval) -> bool {
    matches!((iv.lo, iv.hi), (Some(a), Some(b)) if a == b)
}

/// True when `name` is pure constant arithmetic (digits, numeric literals, and
/// arithmetic/grouping operators, with no variables), so printing `known 1 + 1 == 2`
/// would only restate the arithmetic of the checked value.
fn is_const_arith_expr(name: &str) -> bool {
    let bytes = name.as_bytes();
    let mut i = 0;
    let mut saw_digit = false;
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_digit() {
            saw_digit = true;
            if b == b'0'
                && i + 1 < bytes.len()
                && matches!(bytes[i + 1], b'x' | b'X' | b'b' | b'B' | b'o' | b'O')
            {
                i += 2;
                while i < bytes.len() && (bytes[i].is_ascii_hexdigit() || bytes[i] == b'_') {
                    i += 1;
                }
            } else {
                i += 1;
                while i < bytes.len() && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                    i += 1;
                }
            }
        } else if matches!(
            b,
            b' ' | b'\t'
                | b'+'
                | b'-'
                | b'*'
                | b'/'
                | b'%'
                | b'('
                | b')'
                | b'&'
                | b'|'
                | b'^'
                | b'<'
                | b'>'
                | b'~'
        ) {
            i += 1;
        } else {
            return false;
        }
    }
    saw_digit
}

fn core_syms_equal(core: &CoreState, a: &Sym, b: &Sym) -> bool {
    core.diffs.get(&(a.clone(), b.clone())) == Some(&0)
        && core.diffs.get(&(b.clone(), a.clone())) == Some(&0)
}

struct RawKnownFact {
    fact: KnownFact,
    bound: FactBound,
}

enum FactBound {
    Lower {
        name: String,
        lo: i128,
    },
    Upper {
        name: String,
        hi: String,
        inclusive: bool,
    },
    Other,
}

fn diff_upper_bound(rhs: &str, c: i128) -> (String, bool) {
    if c == 0 {
        (rhs.to_string(), true)
    } else if c == -1 {
        (rhs.to_string(), false)
    } else if c > 0 {
        (format!("{rhs} + {c}"), true)
    } else {
        (format!("{rhs} - {}", c.unsigned_abs()), true)
    }
}

fn strip_outer_parens(mut s: &str) -> &str {
    loop {
        let t = s.trim();
        let bytes = t.as_bytes();
        if bytes.len() >= 2 && bytes[0] == b'(' && bytes[bytes.len() - 1] == b')' {
            let mut depth = 0i32;
            let mut closes_outer = true;
            for (i, &b) in bytes.iter().enumerate() {
                if b == b'(' {
                    depth += 1;
                } else if b == b')' {
                    depth -= 1;
                    if depth == 0 && i + 1 < bytes.len() {
                        closes_outer = false;
                        break;
                    }
                }
            }
            if closes_outer && depth == 0 {
                s = &t[1..t.len() - 1];
                continue;
            }
        }
        return t;
    }
}

fn parse_linear_term(raw: &str) -> (Option<&str>, i128) {
    let mut s = strip_outer_parens(raw);
    let mut offset: i128 = 0;
    loop {
        if let Ok(v) = s.parse::<i128>() {
            return match offset.checked_add(v) {
                Some(total) => (None, total),
                None => (Some(s), offset),
            };
        }
        if let Some((head, tail)) = split_trailing_const_term(s)
            && let Some(next_off) = offset.checked_add(tail)
        {
            offset = next_off;
            s = strip_outer_parens(head);
            continue;
        }
        if let Some((head_val, rest)) = split_leading_const_add(s)
            && let Some(next_off) = offset.checked_add(head_val)
        {
            offset = next_off;
            s = strip_outer_parens(rest);
            continue;
        }
        return (Some(s), offset);
    }
}

fn split_trailing_const_term(s: &str) -> Option<(&str, i128)> {
    let bytes = s.as_bytes();
    let mut depth = 0i32;
    let mut i = bytes.len();
    while i >= 3 {
        i -= 1;
        match bytes[i] {
            b')' | b']' => depth += 1,
            b'(' | b'[' => depth -= 1,
            b'+' | b'-'
                if depth == 0
                    && i >= 1
                    && i + 1 < bytes.len()
                    && bytes[i - 1] == b' '
                    && bytes[i + 1] == b' ' =>
            {
                let tail = s[i + 2..].trim();
                if let Ok(v) = tail.parse::<i128>() {
                    let signed = if bytes[i] == b'+' {
                        v
                    } else {
                        v.checked_neg()?
                    };
                    return Some((s[..i - 1].trim(), signed));
                }
            }
            _ => {}
        }
    }
    None
}

fn split_leading_const_add(s: &str) -> Option<(i128, &str)> {
    let (lhs, rhs) = s.split_once(" + ")?;
    let v = lhs.trim().parse::<i128>().ok()?;
    Some((v, rhs.trim()))
}

fn split_fact_relation(text: &str) -> Option<(&str, &str, &str)> {
    for op in [" == ", " != ", " <= ", " >= ", " < ", " > "] {
        if let Some((lhs, rhs)) = text.split_once(op) {
            return Some((lhs.trim(), op.trim(), rhs.trim()));
        }
    }
    None
}

fn is_always_true_fact(text: &str) -> bool {
    let Some((lhs, op, rhs)) = split_fact_relation(text) else {
        return false;
    };
    let (base_l, off_l) = parse_linear_term(lhs);
    let (base_r, off_r) = parse_linear_term(rhs);
    if base_l != base_r {
        return false;
    }
    match op {
        "==" => off_l == off_r,
        "!=" => off_l != off_r,
        "<=" => off_l <= off_r,
        "<" => off_l < off_r,
        ">=" => off_l >= off_r,
        ">" => off_l > off_r,
        _ => false,
    }
}

fn finalize_known_facts(raw: Vec<RawKnownFact>) -> Vec<KnownFact> {
    let raw: Vec<RawKnownFact> = raw
        .into_iter()
        .filter(|item| !is_always_true_fact(&item.fact.text))
        .collect();
    let mut consumed = vec![false; raw.len()];
    let mut merged: Vec<Option<KnownFact>> = vec![None; raw.len()];
    for i in 0..raw.len() {
        if consumed[i] {
            continue;
        }
        let FactBound::Lower { name: lo_name, lo } = &raw[i].bound else {
            continue;
        };
        let Some(j) = (0..raw.len()).find(|&j| {
            !consumed[j]
                && matches!(
                    &raw[j].bound,
                    FactBound::Upper { name: hi_name, .. } if hi_name == lo_name
                )
        }) else {
            continue;
        };
        let FactBound::Upper { hi, inclusive, .. } = &raw[j].bound else {
            continue;
        };
        let op = if *inclusive { "..=" } else { ".." };
        let line = match (raw[i].fact.line, raw[j].fact.line) {
            (Some(a), Some(b)) => Some(a.max(b)),
            (a, b) => a.or(b),
        };
        merged[i.min(j)] = Some(KnownFact {
            text: format!("{lo_name} in {lo}{op}{hi}"),
            line,
        });
        consumed[i] = true;
        consumed[j] = true;
    }
    let mut out = Vec::with_capacity(raw.len());
    for (idx, item) in raw.into_iter().enumerate() {
        if let Some(combined) = merged[idx].take() {
            out.push(combined);
        } else if !consumed[idx] {
            out.push(item.fact);
        }
    }
    out
}

/// Collects known prover facts about a single hovered symbol (`local`, `param`, or `local.field`),
/// rendered by the same `collect_sym_known_facts` logic that prints `denim report`'s `known` lines.
pub(crate) fn collect_hover_known_facts(
    module: &MirModule,
    func: &MirFn,
    core: &CoreState,
    pk: &PlaceKey,
    name: &str,
) -> Vec<String> {
    let ctx = ReportCtx {
        module,
        func,
        temp_len_names: collect_temp_len_names(module, func),
    };
    let mut emitted_pairs = HashSet::new();
    let mut emitted_diffs = Vec::new();
    let mut seen = HashSet::new();
    let mut facts = Vec::new();

    let ty = place_key_ty(pk, &ctx);
    let (sym, label, type_b) = match ty {
        Some(MirType::View { .. } | MirType::List { .. } | MirType::String) => (
            Sym::Len(pk.clone()),
            format!("{name}.len"),
            Interval::at_least(0),
        ),
        Some(t) => (
            Sym::Place(pk.clone()),
            name.to_string(),
            static_type_bounds(t),
        ),
        None => return Vec::new(),
    };
    let iv = core.intervals.get(&sym).copied().unwrap_or(type_b);
    let op_fact = OperandFact {
        sym: Some(sym.clone()),
        interval: iv,
        type_bounds: type_b,
    };
    collect_sym_known_facts(
        core,
        &sym,
        &op_fact,
        &label,
        &ctx,
        &mut emitted_pairs,
        &mut emitted_diffs,
        &mut seen,
        &mut facts,
    );
    finalize_known_facts(facts)
        .into_iter()
        .map(|k| k.text)
        .collect()
}

fn make_diff_fact(lhs: &str, rhs: &str, c: i128, is_eq: bool) -> (String, FactBound) {
    if is_eq {
        (format!("{lhs} == {rhs}"), FactBound::Other)
    } else {
        let (hi, inclusive) = diff_upper_bound(rhs, c);
        (
            format_diff_relation(lhs, rhs, c),
            FactBound::Upper {
                name: lhs.to_string(),
                hi,
                inclusive,
            },
        )
    }
}

fn collect_known_facts(
    core: &CoreState,
    operands: &[(&OperandFact, &String, bool)],
    ctx: &ReportCtx<'_>,
) -> Vec<KnownFact> {
    let mut facts: Vec<RawKnownFact> = Vec::new();
    let mut seen: HashSet<String> = HashSet::new();
    let mut emitted_pairs: HashSet<(Sym, Sym)> = HashSet::new();
    let mut emitted_diffs: Vec<(Sym, Sym, i128)> = Vec::new();

    collect_operand_pair_facts(
        core,
        operands,
        ctx,
        &mut emitted_pairs,
        &mut emitted_diffs,
        &mut seen,
        &mut facts,
    );

    for (v, name, ok) in operands {
        if *ok
            && !is_hidden_temp_name(name)
            && let Some(sym) = &v.sym
        {
            collect_sym_known_facts(
                core,
                sym,
                v,
                name,
                ctx,
                &mut emitted_pairs,
                &mut emitted_diffs,
                &mut seen,
                &mut facts,
            );
        }
    }

    if facts.is_empty() {
        for (v, name, ok) in operands {
            let is_full_type_range =
                v.interval == v.type_bounds && v.interval.lo.is_some() && v.interval.hi.is_some();
            if *ok
                && !is_hidden_temp_name(name)
                && !is_const_arith_expr(name)
                && v.sym.is_some()
                && !is_full_type_range
                && let Some(text) = display_interval(v.interval, name)
                && seen.insert(text.clone())
            {
                facts.push(RawKnownFact {
                    fact: KnownFact { text, line: None },
                    bound: FactBound::Other,
                });
            }
        }
    }
    finalize_known_facts(facts)
}

fn collect_operand_pair_facts(
    core: &CoreState,
    operands: &[(&OperandFact, &String, bool)],
    ctx: &ReportCtx<'_>,
    emitted_pairs: &mut HashSet<(Sym, Sym)>,
    emitted_diffs: &mut Vec<(Sym, Sym, i128)>,
    seen: &mut HashSet<String>,
    facts: &mut Vec<RawKnownFact>,
) {
    for (idx_a, (va, name_a, ok_a)) in operands.iter().enumerate() {
        let Some(sa) = ok_a
            .then_some(va.sym.as_ref())
            .flatten()
            .filter(|_| !is_hidden_temp_name(name_a))
        else {
            continue;
        };
        for (idx_b, (vb, name_b, ok_b)) in operands.iter().enumerate() {
            if idx_a == idx_b || !ok_b || name_a == name_b || is_hidden_temp_name(name_b) {
                continue;
            }
            let Some(sb) = &vb.sym else {
                continue;
            };
            if sa == sb {
                continue;
            }
            if let Some(&c) = core.diffs.get(&(sa.clone(), sb.clone())) {
                let is_eq = c == 0 && core.diffs.get(&(sb.clone(), sa.clone())) == Some(&0);
                if is_eq && idx_a > idx_b {
                    continue;
                }
                if is_eq && is_exact_const_iv(va.interval) && is_exact_const_iv(vb.interval) {
                    emitted_pairs.insert((sa.clone(), sb.clone()));
                    emitted_pairs.insert((sb.clone(), sa.clone()));
                    continue;
                }
                if !is_eq
                    && let Some(a_hi) = va.interval.hi
                    && let Some(b_lo) = sym_known_lo(core, sb, ctx)
                    && a_hi.checked_sub(b_lo).is_some_and(|bound| bound <= c)
                {
                    continue;
                }
                let (text, bound) = make_diff_fact(name_a, name_b, c, is_eq);
                if is_always_true_fact(&text) {
                    continue;
                }
                let line = core
                    .prov
                    .diff_line
                    .get(&(sa.clone(), sb.clone()))
                    .copied()
                    .filter(|&l| l != 0);
                emitted_pairs.insert((sa.clone(), sb.clone()));
                emitted_diffs.push((sa.clone(), sb.clone(), c));
                if is_eq {
                    emitted_pairs.insert((sb.clone(), sa.clone()));
                    emitted_diffs.push((sb.clone(), sa.clone(), 0));
                }
                if seen.insert(text.clone()) {
                    facts.push(RawKnownFact {
                        fact: KnownFact { text, line },
                        bound,
                    });
                }
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_sym_known_facts(
    core: &CoreState,
    sym: &Sym,
    op_fact: &OperandFact,
    name: &str,
    ctx: &ReportCtx<'_>,
    emitted_pairs: &mut HashSet<(Sym, Sym)>,
    emitted_diffs: &mut Vec<(Sym, Sym, i128)>,
    seen: &mut HashSet<String>,
    facts: &mut Vec<RawKnownFact>,
) {
    let type_b = op_fact.type_bounds;
    let iv = op_fact.interval;
    let exact_const = is_exact_const_iv(iv);
    let is_trivial_len_nonneg = name.ends_with(".len") && iv == Interval::at_least(0);
    if iv != type_b
        && !is_trivial_len_nonneg
        && !is_const_arith_expr(name)
        && let Some(text) = display_interval(iv, name)
    {
        let lo_l = (iv.lo != type_b.lo)
            .then(|| core.prov.lo_line.get(sym).copied().filter(|&l| l != 0))
            .flatten();
        let hi_l = (iv.hi != type_b.hi)
            .then(|| core.prov.hi_line.get(sym).copied().filter(|&l| l != 0))
            .flatten();
        let line = match (lo_l, hi_l) {
            (Some(a), Some(b)) => Some(a.max(b)),
            (a, b) => a.or(b),
        };
        let bound = match (iv.lo, iv.hi) {
            (Some(lo), None) => FactBound::Lower {
                name: name.to_string(),
                lo,
            },
            _ => FactBound::Other,
        };
        if seen.insert(text.clone()) {
            facts.push(RawKnownFact {
                fact: KnownFact { text, line },
                bound,
            });
        }
    }

    if !exact_const {
        for (ds, c) in &core.diseqs_const {
            if ds == sym {
                let text = format!("{name} != {c}");
                let line = core
                    .prov
                    .diseq_const_line
                    .get(&(ds.clone(), *c))
                    .copied()
                    .filter(|&l| l != 0);
                if seen.insert(text.clone()) {
                    facts.push(RawKnownFact {
                        fact: KnownFact { text, line },
                        bound: FactBound::Other,
                    });
                }
            }
        }
    }

    collect_sym_diff_facts(
        core,
        sym,
        iv,
        exact_const,
        name,
        ctx,
        emitted_pairs,
        emitted_diffs,
        seen,
        facts,
    );
}

#[allow(clippy::too_many_arguments)]
fn collect_sym_diff_facts(
    core: &CoreState,
    sym: &Sym,
    iv: Interval,
    exact_const: bool,
    name: &str,
    ctx: &ReportCtx<'_>,
    emitted_pairs: &mut HashSet<(Sym, Sym)>,
    emitted_diffs: &mut Vec<(Sym, Sym, i128)>,
    seen: &mut HashSet<String>,
    facts: &mut Vec<RawKnownFact>,
) {
    let mut emitted_eq_targets: Vec<Sym> = Vec::new();
    for ((u, w), &c) in &core.diffs {
        if u == sym && !is_temp_place_sym(w, ctx) {
            let w_name = fmt_sym_name(w, ctx);
            if w_name == name || is_hidden_temp_name(&w_name) {
                continue;
            }
            if emitted_pairs.contains(&(u.clone(), w.clone())) {
                continue;
            }
            let is_eq = c == 0 && core.diffs.get(&(w.clone(), u.clone())) == Some(&0);
            if exact_const
                && (is_eq
                    || core
                        .intervals
                        .get(w)
                        .copied()
                        .is_some_and(is_exact_const_iv))
            {
                continue;
            }
            if is_eq && has_better_equal_sym(core, u, w, &emitted_eq_targets, ctx) {
                continue;
            }
            if !is_eq && restates_emitted_diff(core, u, w, c, emitted_diffs) {
                continue;
            }
            if !is_eq
                && let Some(u_hi) = iv.hi
                && let Some(w_lo) = sym_known_lo(core, w, ctx)
                && u_hi.checked_sub(w_lo).is_some_and(|bound| bound <= c)
            {
                continue;
            }
            let (text, bound) = make_diff_fact(name, &w_name, c, is_eq);
            if is_always_true_fact(&text) {
                continue;
            }
            let line = core
                .prov
                .diff_line
                .get(&(u.clone(), w.clone()))
                .copied()
                .filter(|&l| l != 0);
            if line.is_some() && seen.insert(text.clone()) {
                emitted_pairs.insert((u.clone(), w.clone()));
                emitted_diffs.push((u.clone(), w.clone(), c));
                if is_eq {
                    emitted_pairs.insert((w.clone(), u.clone()));
                    emitted_diffs.push((w.clone(), u.clone(), 0));
                    emitted_eq_targets.push(w.clone());
                }
                facts.push(RawKnownFact {
                    fact: KnownFact { text, line },
                    bound,
                });
            }
        }
    }
}

fn sym_known_lo(core: &CoreState, sym: &Sym, ctx: &ReportCtx<'_>) -> Option<i128> {
    let iv_lo = core.intervals.get(sym).and_then(|iv| iv.lo);
    let static_lo = match sym {
        Sym::Len(pk) => match place_key_ty(pk, ctx) {
            Some(MirType::Array { len, .. }) => i128::try_from(*len).ok(),
            _ => Some(0),
        },
        Sym::Tag(_) | Sym::ElemLen { .. } => Some(0),
        Sym::Place(pk) => place_key_ty(pk, ctx).and_then(|ty| static_type_bounds(ty).lo),
        Sym::Payload { .. } | Sym::EntryParam { .. } | Sym::CallPre { .. } => None,
        Sym::MaxInt => Some(i32::MAX as i128),
        Sym::MinInt => Some(i64::MIN as i128),
    };
    match (iv_lo, static_lo) {
        (Some(a), Some(b)) => Some(a.max(b)),
        (a, b) => a.or(b),
    }
}

fn place_key_ty<'a>(pk: &PlaceKey, ctx: &'a ReportCtx<'a>) -> Option<&'a MirType> {
    let (id, deref) = match pk.base {
        PlaceBaseKey::Local(id) => (id, false),
        PlaceBaseKey::Deref(id) => (id, true),
    };
    let loc = ctx.func.locals.get(id)?;
    let mut cur_ty: &MirType = if deref {
        match &loc.ty {
            MirType::Ptr(inner) => inner.as_ref(),
            other => other,
        }
    } else {
        &loc.ty
    };
    for &fidx in &pk.fields {
        let MirType::Struct(sid) = cur_ty else {
            return None;
        };
        cur_ty = &ctx.module.structs.get(sid.0)?.fields.get(fidx)?.ty;
    }
    Some(cur_ty)
}

fn restates_emitted_diff(
    core: &CoreState,
    u: &Sym,
    w: &Sym,
    c: i128,
    emitted_diffs: &[(Sym, Sym, i128)],
) -> bool {
    emitted_diffs
        .iter()
        .any(|(eu, ew, ec)| eu == u && *ec <= c && core_syms_equal(core, w, ew))
}

fn has_better_equal_sym(
    core: &CoreState,
    u: &Sym,
    w: &Sym,
    emitted_eq_targets: &[Sym],
    ctx: &ReportCtx<'_>,
) -> bool {
    if emitted_eq_targets
        .iter()
        .any(|prev| core_syms_equal(core, prev, w))
    {
        return true;
    }
    is_expr_temp_sym(w, ctx)
        && core.diffs.iter().any(|((a, w2), &c2)| {
            a == u
                && c2 == 0
                && w2 != w
                && !is_temp_place_sym(w2, ctx)
                && !is_expr_temp_sym(w2, ctx)
                && core.diffs.get(&(w2.clone(), u.clone())) == Some(&0)
                && core
                    .prov
                    .diff_line
                    .get(&(u.clone(), w2.clone()))
                    .is_some_and(|&l| l != 0)
        })
}

fn format_diff_relation(lhs: &str, rhs: &str, c: i128) -> String {
    if c == 0 {
        format!("{lhs} <= {rhs}")
    } else if c == -1 {
        format!("{lhs} < {rhs}")
    } else if c > 0 {
        format!("{lhs} <= {rhs} + {c}")
    } else {
        format!("{lhs} <= {rhs} - {}", c.unsigned_abs())
    }
}

fn fmt_operand(op: &Operand, ctx: &ReportCtx<'_>) -> String {
    match op {
        Operand::Copy(p) | Operand::Move(p) => fmt_place(p, ctx),
        Operand::ConstInt(v, _) => v.to_string(),
        Operand::ConstIntLimit { is_max, .. } => {
            if *is_max { "int.MAX" } else { "int.MIN" }.to_string()
        }
        Operand::ConstBool(b) => b.to_string(),
        Operand::ConstString(s) => format!("{s:?}"),
        Operand::ConstRef(cid) => ctx
            .module
            .consts
            .get(cid.0)
            .map_or_else(|| format!("const#{}", cid.0), |c| c.name.clone()),
        Operand::AddrOf(p) => format!("&{}", fmt_place(p, ctx)),
        Operand::FnRef(fid) => ctx.module.functions.get(fid.0).map_or_else(
            || format!("fn#{}", fid.0),
            |f| f.display_name(&ctx.module.structs, &ctx.module.enums),
        ),
    }
}

fn fmt_place(p: &Place, ctx: &ReportCtx<'_>) -> String {
    if let Some(pk) = PlaceKey::from_place(p) {
        return format_place_key(&pk, ctx);
    }
    let mut s = match p.base {
        PlaceBase::Local(id) | PlaceBase::Deref(id) => {
            let loc = &ctx.func.locals[id.0];
            if loc.is_temp {
                loc.source_expr.clone().unwrap_or_else(|| loc.name.clone())
            } else {
                loc.name.clone()
            }
        }
        PlaceBase::Global(gid) => ctx
            .module
            .globals
            .get(gid.0)
            .map_or_else(|| format!("global#{}", gid.0), |g| g.name.clone()),
    };
    for proj in &p.projections {
        match proj {
            Projection::Field {
                struct_id,
                field_idx,
                ..
            } => {
                if let Some(st) = ctx.module.structs.get(struct_id.0)
                    && let Some(f) = st.fields.get(*field_idx)
                {
                    s.push('.');
                    s.push_str(&f.name);
                } else {
                    s.push_str(&format!(".{field_idx}"));
                }
            }
            Projection::Index { index, .. } => {
                s.push_str(&format!("[{}]", fmt_operand(index, ctx)));
            }
            Projection::RefDeref { .. } | Projection::PtrDeref { .. } => {}
        }
    }
    s
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn always_true_facts_are_detected_and_filtered() {
        for taut in [
            "i + 1 <= i + 1",
            "x == x",
            "x <= x",
            "x >= x",
            "i <= i + 1",
            "i < i + 1",
            "i - 1 < i",
            "i - 1 <= i",
            "1 + i == i + 1",
            "x != x + 1",
            "0 <= 1",
            "3 == 3",
        ] {
            assert!(is_always_true_fact(taut), "expected always-true: {taut}");
        }

        for real in [
            "i >= 0",
            "i < items.len",
            "i + 1 <= items.len",
            "x == y",
            "x != 0",
            "i + 1 <= i",
            "i + 1 < i",
            "i == i + 1",
        ] {
            assert!(!is_always_true_fact(real), "must keep real fact: {real}");
        }

        // Filtering happens before range merging so `i + 1 >= 0` does not merge with `i + 1 <= i + 1`.
        let out = finalize_known_facts(vec![
            RawKnownFact {
                fact: KnownFact {
                    text: "i + 1 >= 0".to_string(),
                    line: Some(3),
                },
                bound: FactBound::Lower {
                    name: "i + 1".to_string(),
                    lo: 0,
                },
            },
            RawKnownFact {
                fact: KnownFact {
                    text: "i + 1 <= i + 1".to_string(),
                    line: Some(4),
                },
                bound: FactBound::Upper {
                    name: "i + 1".to_string(),
                    hi: "i + 1".to_string(),
                    inclusive: true,
                },
            },
            RawKnownFact {
                fact: KnownFact {
                    text: "x == x".to_string(),
                    line: Some(5),
                },
                bound: FactBound::Other,
            },
        ]);
        assert_eq!(out.len(), 1);
        assert_eq!(out[0].text, "i + 1 >= 0");
    }

    #[test]
    fn lower_and_upper_bounds_merge_into_single_range() {
        let excl = finalize_known_facts(vec![
            RawKnownFact {
                fact: KnownFact {
                    text: "nl >= 0".to_string(),
                    line: Some(7),
                },
                bound: FactBound::Lower {
                    name: "nl".to_string(),
                    lo: 0,
                },
            },
            RawKnownFact {
                fact: KnownFact {
                    text: "nl < self.buf.len".to_string(),
                    line: Some(7),
                },
                bound: FactBound::Upper {
                    name: "nl".to_string(),
                    hi: "self.buf.len".to_string(),
                    inclusive: false,
                },
            },
        ]);
        assert_eq!(
            excl,
            vec![KnownFact {
                text: "nl in 0..self.buf.len".to_string(),
                line: Some(7),
            }]
        );

        let incl = finalize_known_facts(vec![
            RawKnownFact {
                fact: KnownFact {
                    text: "nl <= self.buf.len".to_string(),
                    line: Some(15),
                },
                bound: FactBound::Upper {
                    name: "nl".to_string(),
                    hi: "self.buf.len".to_string(),
                    inclusive: true,
                },
            },
            RawKnownFact {
                fact: KnownFact {
                    text: "nl >= 0".to_string(),
                    line: Some(12),
                },
                bound: FactBound::Lower {
                    name: "nl".to_string(),
                    lo: 0,
                },
            },
        ]);
        assert_eq!(
            incl,
            vec![KnownFact {
                text: "nl in 0..=self.buf.len".to_string(),
                line: Some(15),
            }]
        );
    }
}
