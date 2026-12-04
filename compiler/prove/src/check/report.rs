//! Human-readable check descriptions and unproved-check report generation.

use std::collections::HashSet;

use proto_mir::{CheckFact, Operand, Place};
use proto_sema::IntKind;

use crate::KnownFact;
use crate::domain::{AbsState, CoreState, FnEnv, Interval, PlaceKey, Sym};

use super::{OperandVal, eval_operand, operand_diff_bound};

/// Formats a `CheckFact` in readable form, resolving `.len` temporaries back to `a.len`.
#[must_use]
pub fn describe_fact(fact: &CheckFact, env: &FnEnv<'_>) -> String {
    match fact {
        CheckFact::ArithNoOverflow { op, kind, lhs, rhs } => format!(
            "{} {} {} in {}",
            fmt_operand(lhs, env),
            op.as_str(),
            fmt_operand(rhs, env),
            kind.name()
        ),
        CheckFact::NegNoOverflow { kind, operand } => {
            format!("-{} in {}", fmt_operand(operand, env), kind.name())
        }
        CheckFact::DivNoOverflow { kind, lhs, rhs } => format!(
            "{} / {} in {}",
            fmt_operand(lhs, env),
            fmt_operand(rhs, env),
            kind.name()
        ),
        CheckFact::ShlNoOverflow { kind, lhs, rhs } => format!(
            "{} << {} in {}",
            fmt_operand(lhs, env),
            fmt_operand(rhs, env),
            kind.name()
        ),
        CheckFact::NonZero { divisor, .. } => format!("{} != 0", fmt_operand(divisor, env)),
        CheckFact::ShiftInRange { kind, shift } => {
            format!("0 <= {} < {}", fmt_operand(shift, env), kind.bit_width())
        }
        CheckFact::InBounds { index, len } => {
            let i = fmt_operand(index, env);
            format!("0 <= {i} && {i} < {}", fmt_operand(len, env))
        }
        CheckFact::SliceInBounds {
            start,
            end,
            len,
            inclusive,
        } => {
            let s = fmt_operand(start, env);
            let e = fmt_operand(end, env);
            let l = fmt_operand(len, env);
            if *inclusive {
                format!("0 <= {s} && {s} <= {e} && {e} < {l}")
            } else {
                format!("0 <= {s} && {s} <= {e} && {e} <= {l}")
            }
        }
        CheckFact::InIntRange { value, to, .. } => {
            format!("{} in {}", fmt_operand(value, env), to.name())
        }
        CheckFact::Panic { .. } => "unreachable (panic)".to_string(),
        CheckFact::Assert { cond, is_test } => {
            if *is_test {
                format!("test assert({})", fmt_operand(cond, env))
            } else {
                format!("assert({})", fmt_operand(cond, env))
            }
        }
        CheckFact::NotEqual { lhs, rhs } => {
            format!("{} != {}", fmt_operand(lhs, env), fmt_operand(rhs, env))
        }
    }
}

/// Structured plain-English explanation of an unproved runtime check (`contracts.md` §5).
pub struct UnprovedReport {
    pub reason: String,
    pub known: Vec<KnownFact>,
    pub missing: Option<String>,
    pub fixes: Vec<String>,
}

/// Produces structured plain-English report details for why `fact` could not be proved in `state`.
#[must_use]
pub fn build_unproved_report(
    state: &AbsState,
    fact: &CheckFact,
    env: &FnEnv<'_>,
) -> UnprovedReport {
    let AbsState::Live { core, .. } = state else {
        return UnprovedReport {
            reason: "unreachable".to_string(),
            known: Vec::new(),
            missing: None,
            fixes: Vec::new(),
        };
    };
    match fact {
        CheckFact::InBounds { index, len } => report_in_bounds(core, index, len, env),
        CheckFact::SliceInBounds {
            start,
            end,
            len,
            inclusive,
        } => report_slice_in_bounds(core, start, end, len, *inclusive, env),
        CheckFact::NonZero {
            divisor, is_rem, ..
        } => {
            let (d_name, d_ok) = fmt_operand_report(divisor, env);
            let dc = expr_for_cmp(&d_name);
            let d = eval_operand(core, divisor, env);
            let op_name = if *is_rem { "remainder" } else { "division" };
            let known = collect_known_facts(core, &[(&d, &d_name, d_ok)], env);
            let fixes = if d_ok {
                vec![format!("if {dc} != 0 {{")]
            } else {
                Vec::new()
            };
            UnprovedReport {
                reason: format!("`{d_name}` could be `0` in {op_name}"),
                known,
                missing: Some(format!("{dc} != 0")),
                fixes,
            }
        }
        CheckFact::ArithNoOverflow { .. }
        | CheckFact::NegNoOverflow { .. }
        | CheckFact::DivNoOverflow { .. }
        | CheckFact::ShlNoOverflow { .. } => report_overflow_check(core, fact, env),
        CheckFact::ShiftInRange { kind, shift } => report_shift_in_range(core, *kind, shift, env),
        CheckFact::InIntRange { value, to, .. } => report_in_int_range(core, value, *to, env),
        CheckFact::Panic { .. } => UnprovedReport {
            reason: "reachable `panic`".to_string(),
            known: Vec::new(),
            missing: None,
            fixes: Vec::new(),
        },
        CheckFact::Assert { cond, is_test } => {
            let (c_name, c_ok) = fmt_operand_report(cond, env);
            let kw = if *is_test { "test assert" } else { "assert" };
            let reason = if c_ok {
                format!("`{kw}({c_name})` could not be proved")
            } else {
                format!("`{kw}` condition could not be proved")
            };
            UnprovedReport {
                reason,
                known: Vec::new(),
                missing: c_ok.then_some(c_name),
                fixes: Vec::new(),
            }
        }
        CheckFact::NotEqual { lhs, rhs } => {
            let (a_name, a_ok) = fmt_operand_report(lhs, env);
            let (b_name, b_ok) = fmt_operand_report(rhs, env);
            let a = eval_operand(core, lhs, env);
            let b = eval_operand(core, rhs, env);
            let known = collect_known_facts(core, &[(&a, &a_name, a_ok), (&b, &b_name, b_ok)], env);
            let fixes = if a_ok && b_ok {
                vec![format!("if {a_name} != {b_name} {{ ... }}")]
            } else {
                Vec::new()
            };
            UnprovedReport {
                reason: format!("`{a_name}` and `{b_name}` could be equal"),
                known,
                missing: Some(format!("{a_name} != {b_name}")),
                fixes,
            }
        }
    }
}

fn report_overflow_check(
    core: &CoreState,
    fact: &CheckFact,
    env: &FnEnv<'_>,
) -> UnprovedReport {
    match fact {
        CheckFact::ArithNoOverflow { op, kind, lhs, rhs } => {
            let (a_name, a_ok) = fmt_operand_report(lhs, env);
            let (b_name, b_ok) = fmt_operand_report(rhs, env);
            let a = eval_operand(core, lhs, env);
            let b = eval_operand(core, rhs, env);
            let known = collect_known_facts(core, &[(&a, &a_name, a_ok), (&b, &b_name, b_ok)], env);
            let expr_str = format!("{a_name} {} {b_name}", op.as_str());
            UnprovedReport {
                reason: format!("`{expr_str}` could overflow `{}`", kind.name()),
                known,
                missing: Some(format!("{expr_str} in {} ({})", kind.name(), kind.range_desc())),
                fixes: Vec::new(),
            }
        }
        CheckFact::NegNoOverflow { kind, operand } => {
            let (x_name, x_ok) = fmt_operand_report(operand, env);
            let xc = expr_for_cmp(&x_name);
            let x = eval_operand(core, operand, env);
            let known = collect_known_facts(core, &[(&x, &x_name, x_ok)], env);
            let min_v = kind.min_value();
            let fixes = if x_ok {
                vec![format!("if {xc} > {min_v} {{")]
            } else {
                Vec::new()
            };
            UnprovedReport {
                reason: format!(
                    "`-{x_name}` could overflow `{}` if `{x_name}` is the minimum value",
                    kind.name()
                ),
                known,
                missing: Some(format!("{xc} > {min_v}")),
                fixes,
            }
        }
        CheckFact::DivNoOverflow { kind, lhs, rhs } => {
            let (a_name, a_ok) = fmt_operand_report(lhs, env);
            let (b_name, b_ok) = fmt_operand_report(rhs, env);
            let ac = expr_for_cmp(&a_name);
            let bc = expr_for_cmp(&b_name);
            let a = eval_operand(core, lhs, env);
            let b = eval_operand(core, rhs, env);
            let known = collect_known_facts(core, &[(&a, &a_name, a_ok), (&b, &b_name, b_ok)], env);
            let min_v = kind.min_value();
            UnprovedReport {
                reason: format!(
                    "`{a_name} / {b_name}` could overflow `{}` if `{a_name}` is minimum and `{b_name}` is `-1`",
                    kind.name()
                ),
                known,
                missing: Some(format!("{bc} != -1, or {ac} > {min_v}")),
                fixes: Vec::new(),
            }
        }
        CheckFact::ShlNoOverflow { kind, lhs, rhs } => {
            let (a_name, a_ok) = fmt_operand_report(lhs, env);
            let (b_name, b_ok) = fmt_operand_report(rhs, env);
            let a = eval_operand(core, lhs, env);
            let b = eval_operand(core, rhs, env);
            let known = collect_known_facts(core, &[(&a, &a_name, a_ok), (&b, &b_name, b_ok)], env);
            UnprovedReport {
                reason: format!("`{a_name} << {b_name}` could overflow `{}`", kind.name()),
                known,
                missing: Some(format!(
                    "{a_name} << {b_name} in {} ({})",
                    kind.name(),
                    kind.range_desc()
                )),
                fixes: Vec::new(),
            }
        }
        _ => unreachable!(),
    }
}

fn report_in_bounds(
    core: &CoreState,
    index: &Operand,
    len: &Operand,
    env: &FnEnv<'_>,
) -> UnprovedReport {
    let (i_name, i_ok) = fmt_operand_report(index, env);
    let (l_name, l_ok) = fmt_operand_report(len, env);
    let idx = eval_operand(core, index, env);
    let len_v = eval_operand(core, len, env);
    let non_neg = idx.iv.lo.is_some_and(|l| l >= 0);
    let diff = operand_diff_bound(core, &idx, &len_v, env);
    let lt_len = diff.is_some_and(|c| c <= -1);
    let le_len = diff == Some(0);
    let reason = match (non_neg, lt_len, le_len) {
        (false, false, true) => format!("`{i_name}` could be negative, or equal to `{l_name}`"),
        (false, false, false) => {
            format!("`{i_name}` could be negative, or past the end (`>= {l_name}`)")
        }
        (true, false, true) => format!("`{i_name}` could be equal to `{l_name}`"),
        (true, false, false) => format!("`{i_name}` could be past the end (`>= {l_name}`)"),
        (false, true, _) => format!("`{i_name}` could be negative"),
        (true, true, _) => format!("`{i_name}` may be out of bounds for `{l_name}`"),
    };
    let known = collect_known_facts(core, &[(&idx, &i_name, i_ok), (&len_v, &l_name, l_ok)], env);
    let ic = expr_for_cmp(&i_name);
    let lc = expr_for_cmp(&l_name);
    let missing = match (non_neg, lt_len) {
        (false, false) => Some(format!("{ic} >= 0, and {ic} < {lc}")),
        (false, true) => Some(format!("{ic} >= 0")),
        (true, false) => Some(format!("{ic} < {lc}")),
        (true, true) => None,
    };
    let fixes = if i_ok && l_ok {
        match (non_neg, lt_len) {
            (false, false) => vec![format!("if {ic} >= 0 && {ic} < {lc} {{")],
            (false, true) => vec![format!("if {ic} >= 0 {{")],
            (true, false) => vec![format!("if {ic} < {lc} {{")],
            (true, true) => Vec::new(),
        }
    } else {
        Vec::new()
    };
    UnprovedReport {
        reason,
        known,
        missing,
        fixes,
    }
}

fn report_slice_in_bounds(
    core: &CoreState,
    start: &Operand,
    end: &Operand,
    len: &Operand,
    inclusive: bool,
    env: &FnEnv<'_>,
) -> UnprovedReport {
    let (s_name, s_ok) = fmt_operand_report(start, env);
    let (e_name, e_ok) = fmt_operand_report(end, env);
    let (l_name, l_ok) = fmt_operand_report(len, env);
    let sc = expr_for_cmp(&s_name);
    let ec = expr_for_cmp(&e_name);
    let lc = expr_for_cmp(&l_name);
    let s = eval_operand(core, start, env);
    let e = eval_operand(core, end, env);
    let l = eval_operand(core, len, env);
    let mut parts = Vec::new();
    if !s.iv.lo.is_some_and(|v| v >= 0) {
        parts.push(format!("{sc} >= 0"));
    }
    if !operand_diff_bound(core, &s, &e, env).is_some_and(|c| c <= 0) {
        parts.push(format!("{sc} <= {ec}"));
    }
    if inclusive {
        if !operand_diff_bound(core, &e, &l, env).is_some_and(|c| c <= -1) {
            parts.push(format!("{ec} < {lc}"));
        }
    } else if !operand_diff_bound(core, &e, &l, env).is_some_and(|c| c <= 0) {
        parts.push(format!("{ec} <= {lc}"));
    }
    let known = collect_known_facts(
        core,
        &[(&s, &s_name, s_ok), (&e, &e_name, e_ok), (&l, &l_name, l_ok)],
        env,
    );
    let missing = (!parts.is_empty()).then(|| join_with_and(&parts));
    let fixes = if parts.is_empty() || !(s_ok && e_ok && l_ok) {
        Vec::new()
    } else {
        vec![format!("if {} {{", parts.join(" && "))]
    };
    UnprovedReport {
        reason: "slice bounds could be out of range".to_string(),
        known,
        missing,
        fixes,
    }
}

fn report_shift_in_range(
    core: &CoreState,
    kind: IntKind,
    shift: &Operand,
    env: &FnEnv<'_>,
) -> UnprovedReport {
    let (s_name, s_ok) = fmt_operand_report(shift, env);
    let sc = expr_for_cmp(&s_name);
    let s = eval_operand(core, shift, env);
    let w = i128::from(kind.bit_width());
    let ge0 = s.iv.lo.is_some_and(|l| l >= 0);
    let ltw = s.iv.hi.is_some_and(|h| h < w);
    let reason = match (ge0, ltw) {
        (false, false) => format!("shift count `{s_name}` could be negative or `>= {w}`"),
        (true, false) => format!("shift count `{s_name}` could be `>= {w}`"),
        (false, true) => format!("shift count `{s_name}` could be negative"),
        (true, true) => format!("shift count `{s_name}` could be outside `0..{w}`"),
    };
    let missing = match (ge0, ltw) {
        (false, false) => Some(format!("{sc} >= 0, and {sc} < {w}")),
        (false, true) => Some(format!("{sc} >= 0")),
        (true, false) => Some(format!("{sc} < {w}")),
        (true, true) => None,
    };
    let fixes = if s_ok {
        match (ge0, ltw) {
            (false, false) => vec![format!("if {sc} >= 0 && {sc} < {w} {{")],
            (false, true) => vec![format!("if {sc} >= 0 {{")],
            (true, false) => vec![format!("if {sc} < {w} {{")],
            (true, true) => Vec::new(),
        }
    } else {
        Vec::new()
    };
    let known = collect_known_facts(core, &[(&s, &s_name, s_ok)], env);
    UnprovedReport {
        reason,
        known,
        missing,
        fixes,
    }
}

fn report_in_int_range(
    core: &CoreState,
    value: &Operand,
    to: IntKind,
    env: &FnEnv<'_>,
) -> UnprovedReport {
    let (v_name, v_ok) = fmt_operand_report(value, env);
    let vc = expr_for_cmp(&v_name);
    let v = eval_operand(core, value, env);
    let min_v = to.min_value();
    let max_v = to.max_value();
    let ge_min = v.iv.lo.is_some_and(|l| l >= min_v);
    let le_max = v.iv.hi.is_some_and(|h| h <= max_v);
    let missing = match (ge_min, le_max) {
        (false, false) => Some(format!("{vc} >= {min_v}, and {vc} <= {max_v}")),
        (false, true) => Some(format!("{vc} >= {min_v}")),
        (true, false) => Some(format!("{vc} <= {max_v}")),
        (true, true) => None,
    };
    let fixes = if v_ok {
        match (ge_min, le_max) {
            (false, false) => vec![format!("if {vc} >= {min_v} && {vc} <= {max_v} {{")],
            (false, true) => vec![format!("if {vc} >= {min_v} {{")],
            (true, false) => vec![format!("if {vc} <= {max_v} {{")],
            (true, true) => Vec::new(),
        }
    } else {
        Vec::new()
    };
    let known = collect_known_facts(core, &[(&v, &v_name, v_ok)], env);
    UnprovedReport {
        reason: format!("`{v_name}` could be outside `{}` ({})", to.name(), to.range_desc()),
        known,
        missing,
        fixes,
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

fn fmt_sym_name(sym: &Sym, env: &FnEnv<'_>) -> String {
    match sym {
        Sym::Place(pk) => env.format_place_key(pk),
        Sym::Len(pk) => format!("{}.len", env.format_place_key(pk)),
        Sym::Tag(pk) => format!("{}.tag", env.format_place_key(pk)),
        Sym::Payload { .. } | Sym::EntryParam { .. } | Sym::CallPre { .. } => "_t0".to_string(),
    }
}

fn is_hidden_temp_name(name: &str) -> bool {
    name.starts_with("_t")
        && name[2..].bytes().next().is_some_and(|b| b.is_ascii_digit())
        && name[2..].bytes().all(|b| b.is_ascii_digit())
}

fn fmt_operand_report(op: &Operand, env: &FnEnv<'_>) -> (String, bool) {
    let raw = fmt_operand(op, env);
    if is_hidden_temp_name(&raw) || raw.contains("_t") && operand_has_unnamed_temp(op, env) {
        ("this value".to_string(), false)
    } else {
        (raw, true)
    }
}

fn operand_has_unnamed_temp(op: &Operand, env: &FnEnv<'_>) -> bool {
    match op {
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => place_has_unnamed_temp(p, env),
        _ => false,
    }
}

fn place_has_unnamed_temp(p: &Place, env: &FnEnv<'_>) -> bool {
    let base_id = match p.base {
        proto_mir::PlaceBase::Local(id) | proto_mir::PlaceBase::Deref(id) => id,
        proto_mir::PlaceBase::Global(_) => return false,
    };
    let loc = &env.func.locals[base_id.0];
    if loc.is_temp
        && loc.source_expr.is_none()
        && !env.temp_len_names.contains_key(&loc.id)
    {
        return true;
    }
    p.projections.iter().any(|proj| match proj {
        proto_mir::Projection::Index { index, .. } => operand_has_unnamed_temp(index, env),
        proto_mir::Projection::Field { .. } | proto_mir::Projection::RefDeref { .. } => false,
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

/// Collects real facts known by the prover (intervals, relations, disequalities) about the
/// operands of a check, attaching the 1-based source line where each fact came from.
fn collect_known_facts(
    core: &CoreState,
    operands: &[(&OperandVal, &String, bool)],
    env: &FnEnv<'_>,
) -> Vec<KnownFact> {
    let mut facts: Vec<KnownFact> = Vec::new();
    let mut seen: HashSet<String> = HashSet::new();

    for (idx_a, (va, name_a, ok_a)) in operands.iter().enumerate() {
        let Some(sa) = ok_a.then_some(va.sym.as_ref()).flatten() else {
            continue;
        };
        for (idx_b, (vb, name_b, ok_b)) in operands.iter().enumerate() {
            if idx_a == idx_b || !ok_b || name_a == name_b {
                continue;
            }
            let Some(sb) = &vb.sym else {
                continue;
            };
            if let Some(&c) = core.diffs.get(&(sa.clone(), sb.clone())) {
                let text = format_diff_relation(name_a, name_b, c);
                let line = core
                    .prov
                    .diff_line
                    .get(&(sa.clone(), sb.clone()))
                    .copied()
                    .filter(|&l| l != 0);
                if seen.insert(text.clone()) {
                    facts.push(KnownFact { text, line });
                }
            }
        }
    }

    for (v, name, ok) in operands {
        if *ok && let Some(sym) = &v.sym {
            collect_sym_known_facts(core, sym, name, env, &mut seen, &mut facts);
        }
    }

    if facts.is_empty() {
        for (v, name, ok) in operands {
            if *ok
                && v.sym.is_some()
                && let Some(text) = v.iv.display_for(name)
                && seen.insert(text.clone())
            {
                facts.push(KnownFact { text, line: None });
            }
        }
    }
    facts
}

fn collect_sym_known_facts(
    core: &CoreState,
    sym: &Sym,
    name: &str,
    env: &FnEnv<'_>,
    seen: &mut HashSet<String>,
    facts: &mut Vec<KnownFact>,
) {
    let type_b = env.sym_type_bounds(sym);
    let iv = core.interval_of(sym, env);
    let is_trivial_len_nonneg = name.ends_with(".len") && iv == Interval::at_least(0);
    if iv != type_b
        && !is_trivial_len_nonneg
        && let Some(text) = iv.display_for(name)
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
        if seen.insert(text.clone()) {
            facts.push(KnownFact { text, line });
        }
    }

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
                facts.push(KnownFact { text, line });
            }
        }
    }

    for ((u, w), &c) in &core.diffs {
        if u == sym && !env.is_temp_place_sym(w) {
            let w_name = fmt_sym_name(w, env);
            if w_name == name || is_hidden_temp_name(&w_name) {
                continue;
            }
            let text = format_diff_relation(name, &w_name, c);
            let line = core
                .prov
                .diff_line
                .get(&(u.clone(), w.clone()))
                .copied()
                .filter(|&l| l != 0);
            if line.is_some() && seen.insert(text.clone()) {
                facts.push(KnownFact { text, line });
            }
        }
    }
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

fn fmt_operand(op: &Operand, env: &FnEnv<'_>) -> String {
    match op {
        Operand::Copy(p) | Operand::Move(p) => fmt_place(p, env),
        Operand::ConstInt(v, _) => v.to_string(),
        Operand::ConstBool(b) => b.to_string(),
        Operand::ConstString(s) => format!("{s:?}"),
        Operand::ConstRef(cid) => env
            .module
            .consts
            .get(cid.0)
            .map_or_else(|| format!("const#{}", cid.0), |c| c.name.clone()),
        Operand::AddrOf(p) => format!("&{}", fmt_place(p, env)),
        Operand::FnRef(fid) => env.module.functions.get(fid.0).map_or_else(
            || format!("fn#{}", fid.0),
            |f| f.display_name(&env.module.structs, &env.module.enums),
        ),
    }
}

fn fmt_place(p: &Place, env: &FnEnv<'_>) -> String {
    if let Some(pk) = PlaceKey::from_place(p) {
        return env.format_place_key(&pk);
    }
    let mut s = match p.base {
        proto_mir::PlaceBase::Local(id) | proto_mir::PlaceBase::Deref(id) => {
            let loc = &env.func.locals[id.0];
            if loc.is_temp {
                loc.source_expr.clone().unwrap_or_else(|| loc.name.clone())
            } else {
                loc.name.clone()
            }
        }
        proto_mir::PlaceBase::Global(gid) => env
            .module
            .globals
            .get(gid.0)
            .map_or_else(|| format!("global#{}", gid.0), |g| g.name.clone()),
    };
    for proj in &p.projections {
        match proj {
            proto_mir::Projection::Field {
                struct_id,
                field_idx,
                ..
            } => {
                if let Some(st) = env.module.structs.get(struct_id.0)
                    && let Some(f) = st.fields.get(*field_idx)
                {
                    s.push('.');
                    s.push_str(&f.name);
                } else {
                    s.push_str(&format!(".{field_idx}"));
                }
            }
            proto_mir::Projection::Index { index, .. } => {
                s.push_str(&format!("[{}]", fmt_operand(index, env)));
            }
            proto_mir::Projection::RefDeref { .. } => {}
        }
    }
    s
}
