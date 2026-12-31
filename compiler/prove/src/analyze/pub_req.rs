//! Detecting missing caller requirements on `pub fn` untouched parameters,
//! and static refutation detection for broken contracts.

use std::collections::HashSet;

use denim_mir::{
    AssertOrigin, CheckFact, MirFn, MirLocalId, MirStmt, Operand, Place, PlaceBase, Rvalue,
    Terminator,
};

use denim_sema::{IntKind, IntWidth};

use crate::PubMissingReq;
use crate::domain::{AbsState, FnEnv};
use crate::summary::find_mutated_value_params;

/// Returns `true` iff `cond` is provably ALWAYS false in a reachable `state`.
/// Used to reject statically broken promises (`return 20` for `-> int in 0..=10`)
/// and statically broken call-site requirements (`show(150)` for `Percent`).
#[must_use]
pub(super) fn is_assert_statically_refuted(
    state: &AbsState,
    cond: &Operand,
    env: &FnEnv<'_>,
) -> bool {
    let AbsState::Live { core, bools, .. } = state else {
        return false;
    };
    match cond {
        Operand::ConstBool(false) => true,
        Operand::ConstBool(true) => false,
        Operand::Copy(p) | Operand::Move(p) if p.projections.is_empty() => {
            if let PlaceBase::Local(lid) = p.base
                && let Some(bf) = bools.get(&lid)
            {
                return match &bf.if_true {
                    None => true,
                    Some(tc) => {
                        let mut c = core.clone();
                        !c.meet_with(tc, env)
                    }
                };
            }
            false
        }
        _ => false,
    }
}

/// Computes the set of parameter `MirLocalId`s in `func` that are untouched in the body:
/// never mutated and never tested in any branch condition.
pub(super) fn compute_untouched_params(func: &MirFn, env: &FnEnv<'_>) -> HashSet<MirLocalId> {
    let mutated = find_mutated_value_params(func, env);
    let mut touched: HashSet<MirLocalId> = HashSet::new();
    for &pid in &func.params {
        if mutated.contains(&pid) || func.locals[pid.0].is_mut {
            touched.insert(pid);
        }
    }

    // Collect every local that feeds into any `Terminator::Branch` condition.
    let mut branch_locals: HashSet<MirLocalId> = HashSet::new();
    for bb in &func.blocks {
        if let Terminator::Branch { cond, .. } = &bb.terminator {
            collect_operand_base(cond, &mut branch_locals);
        }
    }
    // Backward-propagate through simple assignments so `c := xs.len > 0; if c` marks `xs` touched.
    loop {
        let mut changed = false;
        for bb in &func.blocks {
            for stmt in &bb.stmts {
                if let MirStmt::Assign { place, rvalue, .. } = stmt
                    && place.projections.is_empty()
                    && let PlaceBase::Local(dst) = place.base
                    && branch_locals.contains(&dst)
                {
                    let before = branch_locals.len();
                    rvalue.visit_operands(|op| collect_operand_base(op, &mut branch_locals));
                    if let Rvalue::Len { place: lp, .. } = rvalue.as_ref() {
                        collect_place_base(lp, &mut branch_locals);
                    }
                    if branch_locals.len() != before {
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    let mut untouched = HashSet::new();
    for &pid in &func.params {
        if !touched.contains(&pid) && !branch_locals.contains(&pid) {
            untouched.insert(pid);
        }
    }
    untouched
}

/// Maps temporary locals defined by `Rvalue::Len { place }` back to the container's param local.
pub(super) fn collect_param_len_temps(
    func: &MirFn,
) -> std::collections::HashMap<MirLocalId, (MirLocalId, String)> {
    let mut map = std::collections::HashMap::new();
    for bb in &func.blocks {
        for stmt in &bb.stmts {
            if let MirStmt::Assign { place, rvalue, .. } = stmt
                && place.projections.is_empty()
                && let PlaceBase::Local(dst) = place.base
                && let Rvalue::Len { place: lp, .. } = rvalue.as_ref()
                && lp.projections.is_empty()
                && let PlaceBase::Local(src) | PlaceBase::Deref(src) = lp.base
                && func.locals[src.0].is_param
            {
                let name = format!("{}.len", func.locals[src.0].name);
                map.insert(dst, (src, name));
            }
        }
    }
    map
}

/// Checks whether an unproved check in a `pub fn` triggers a missing-requirement error:
/// its missing fact depends solely on untouched caller parameters.
#[must_use]
pub(super) fn check_pub_missing_req(
    func: &MirFn,
    fact: &CheckFact,
    untouched: &HashSet<MirLocalId>,
    len_temps: &std::collections::HashMap<MirLocalId, (MirLocalId, String)>,
    qualifies: bool,
) -> Option<PubMissingReq> {
    if !func.vis_pub
        || func.is_std
        || func.is_test
        || func.is_closure
        || func.is_global_init
        || func.name == "main"
        || func.checks_its_own_requirements()
    {
        return None;
    }

    let mut req = match fact {
        CheckFact::InBounds { index, len } => {
            check_in_bounds_req(func, index, len, untouched, len_temps)
        }
        CheckFact::SliceInBounds {
            start,
            end,
            len,
            inclusive,
        } => check_slice_req(func, start, end, len, *inclusive, untouched, len_temps),
        CheckFact::NonZero { divisor, .. } => {
            let (ok, d_str, _) = operand_from_untouched(func, divisor, untouched, len_temps)?;
            if !ok {
                return None;
            }
            Some(PubMissingReq {
                missing_fact: format!("{d_str} != 0"),
                require_code: Some(format!("assert({d_str} != 0)")),
                handle_code: format!("if {d_str} == 0 {{ return ... }}"),
            })
        }
        CheckFact::ShiftInRange { kind, shift } => {
            let (ok, s_str, _) = operand_from_untouched(func, shift, untouched, len_temps)?;
            if !ok {
                return None;
            }
            let w = kind.bit_width_for(func.int_width);
            Some(PubMissingReq {
                missing_fact: format!("{s_str} >= 0 && {s_str} < {w}"),
                require_code: Some(format!("assert({s_str} >= 0 && {s_str} < {w})")),
                handle_code: format!("if {s_str} < 0 || {s_str} >= {w} {{ return ... }}"),
            })
        }
        CheckFact::InIntRange { value, from, to } => {
            let (ok, v_str, _) = operand_from_untouched(func, value, untouched, len_temps)?;
            if !ok {
                return None;
            }
            let is_len = matches!(value, Operand::Copy(p) | Operand::Move(p)
                if matches!(p.base, PlaceBase::Local(id) if len_temps.contains_key(&id)));
            conversion_req(&v_str, is_len, *from, *to, func.int_width)
        }
        CheckFact::Assert {
            origin: AssertOrigin::CallerReq { .. },
            ..
        }
        | CheckFact::ArithNoOverflow { .. }
        | CheckFact::NegNoOverflow { .. }
        | CheckFact::DivNoOverflow { .. }
        | CheckFact::ShlNoOverflow { .. }
        | CheckFact::Panic { .. }
        | CheckFact::StackDepth { .. }
        | CheckFact::Assert { .. }
        | CheckFact::DisjointRanges { .. } => None,
    }?;
    if !qualifies {
        req.require_code = None;
    }
    Some(req)
}

/// What `to(value)` needs of its caller, in code that compiles: a side that always holds is left
/// out, and a bound the type of `value` cannot hold on every target is compared in 64 bits.
fn conversion_req(
    value: &str,
    is_len: bool,
    from: IntKind,
    to: IntKind,
    width: IntWidth,
) -> Option<PubMissingReq> {
    let lo = to.min_value_for(width);
    let hi = to.max_value_for(width);
    let written = |bound: i128| {
        if !from.is_c_type() && from.fits_i128_for(bound, width) {
            value.to_string()
        } else if from.is_unsigned() {
            format!("u64({value})")
        } else {
            format!("i64({value})")
        }
    };
    let mut keeps = Vec::new();
    let mut breaks = Vec::new();
    let smallest = if is_len { 0 } else { from.possible_min_value() };
    if smallest < lo {
        keeps.push(format!("{} >= {lo}", written(lo)));
        breaks.push(format!("{} < {lo}", written(lo)));
    }
    if from.possible_max_value() > hi {
        keeps.push(format!("{} <= {hi}", written(hi)));
        breaks.push(format!("{} > {hi}", written(hi)));
    }
    if keeps.is_empty() {
        return None;
    }
    let req = keeps.join(" && ");
    Some(PubMissingReq {
        missing_fact: req.clone(),
        require_code: Some(format!("assert({req})")),
        handle_code: format!("if {} {{ return ... }}", breaks.join(" || ")),
    })
}

fn check_in_bounds_req(
    func: &MirFn,
    index: &Operand,
    len: &Operand,
    untouched: &HashSet<MirLocalId>,
    len_temps: &std::collections::HashMap<MirLocalId, (MirLocalId, String)>,
) -> Option<PubMissingReq> {
    let (idx_ok, idx_str, idx_const) = operand_from_untouched(func, index, untouched, len_temps)?;
    let (len_ok, len_str, _) = operand_from_untouched(func, len, untouched, len_temps)?;
    if !idx_ok && !len_ok {
        return None;
    }
    let (req, neg) = if let Some(c) = idx_const {
        if c == 0 {
            (format!("{len_str} > 0"), format!("{len_str} == 0"))
        } else if c > 0 {
            (format!("{len_str} > {c}"), format!("{len_str} <= {c}"))
        } else {
            return None;
        }
    } else {
        (
            format!("{idx_str} >= 0 && {idx_str} < {len_str}"),
            format!("{idx_str} < 0 || {idx_str} >= {len_str}"),
        )
    };
    Some(PubMissingReq {
        missing_fact: req.clone(),
        require_code: Some(format!("assert({req})")),
        handle_code: format!("if {neg} {{ return ... }}"),
    })
}

fn check_slice_req(
    func: &MirFn,
    start: &Operand,
    end: &Operand,
    len: &Operand,
    inclusive: bool,
    untouched: &HashSet<MirLocalId>,
    len_temps: &std::collections::HashMap<MirLocalId, (MirLocalId, String)>,
) -> Option<PubMissingReq> {
    let (s_ok, s_str, s_const) = operand_from_untouched(func, start, untouched, len_temps)?;
    let (e_ok, e_str, _) = operand_from_untouched(func, end, untouched, len_temps)?;
    let (l_ok, l_str, _) = operand_from_untouched(func, len, untouched, len_temps)?;
    if !s_ok && !e_ok && !l_ok {
        return None;
    }
    let hi_cmp = if inclusive { "<" } else { "<=" };
    let hi_neg = if inclusive { ">=" } else { ">" };
    let (req, neg) = if s_const == Some(0) {
        (
            format!("{e_str} >= 0 && {e_str} {hi_cmp} {l_str}"),
            format!("{e_str} < 0 || {e_str} {hi_neg} {l_str}"),
        )
    } else {
        (
            format!("{s_str} >= 0 && {s_str} <= {e_str} && {e_str} {hi_cmp} {l_str}"),
            format!("{s_str} < 0 || {s_str} > {e_str} || {e_str} {hi_neg} {l_str}"),
        )
    };
    Some(PubMissingReq {
        missing_fact: req.clone(),
        require_code: Some(format!("assert({req})")),
        handle_code: format!("if {neg} {{ return ... }}"),
    })
}

/// Returns `Some((uses_param, display_text, const_value))` if `op` is either a constant
/// or directly derived from an untouched parameter (or its `.len`).
fn operand_from_untouched(
    func: &MirFn,
    op: &Operand,
    untouched: &HashSet<MirLocalId>,
    len_temps: &std::collections::HashMap<MirLocalId, (MirLocalId, String)>,
) -> Option<(bool, String, Option<i128>)> {
    match op {
        Operand::ConstInt(v, _) => Some((false, v.to_string(), Some(*v))),
        Operand::Copy(p) | Operand::Move(p) if p.projections.is_empty() => {
            let (PlaceBase::Local(lid) | PlaceBase::Deref(lid)) = p.base else {
                return None;
            };
            if untouched.contains(&lid) {
                return Some((true, func.locals[lid.0].name.clone(), None));
            }
            if let Some((param_id, len_name)) = len_temps.get(&lid)
                && untouched.contains(param_id)
            {
                return Some((true, len_name.clone(), None));
            }
            None
        }
        _ => None,
    }
}

fn collect_operand_base(op: &Operand, out: &mut HashSet<MirLocalId>) {
    if let Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) = op {
        collect_place_base(p, out);
    }
}

fn collect_place_base(p: &Place, out: &mut HashSet<MirLocalId>) {
    if let PlaceBase::Local(id) | PlaceBase::Deref(id) = p.base {
        out.insert(id);
    }
}
