//! Exact Fourier–Motzkin recipe finder with provenance weights, rounding, and a cap.
//!
//! Handles general linear inequalities (coefficients other than `±1`, 3+ variable sums
//! such as `mid == lo + _t1` or `2 * _t1 <= hi - lo`, and `MININT + MAXINT == -1`).
//!
//! Works by exact integer refutation: adds the integer-tightened negation of `goal`,
//! eliminates variables one at a time while tracking the exact `i128` multiplier on each
//! input fact, and extracts an `Add` (plus optional `Round`) recipe from any derived
//! contradiction `0 <= d` (`d < 0`).
//!
//! Because `prove/` is untrusted, derived rows are capped per problem; past the cap we
//! give up cleanly (`None`) and the check stays at runtime. Never add caps to `certify/`.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use denim_certify::linear::{BaseVar, Ineq, LinExpr, Var};

use super::{AvailableFact, RawCombination};

/// Default cap on derived rows created during one Fourier–Motzkin call.
pub(crate) const DEFAULT_FM_CAP: usize = 256;

/// One row during Fourier–Motzkin elimination: `terms <= rhs` (or `==` if `is_eq`),
/// using dense integer variable IDs (`usize`) and sorted `(id, coeff)` vectors so inner
/// elimination loops do no `Var` / `BTreeMap` cloning.
#[derive(Debug, Clone)]
struct FmRow {
    /// Sorted by variable ID, zero coefficients omitted.
    terms: Vec<(usize, i128)>,
    rhs: i128,
    is_eq: bool,
    /// Sorted by `AvailableFact::id`, zero weights omitted.
    weights: Vec<(usize, i128)>,
    /// Non-negative weight on the synthetic negated-goal inequality.
    neg_goal_weight: i128,
}

impl FmRow {
    fn from_fact(fact: &AvailableFact<'_>, intern: &mut VarInterner) -> Self {
        let mut terms: Vec<(usize, i128)> = fact
            .ineq
            .lhs
            .terms
            .iter()
            .map(|(v, &c)| (intern.id(v), c))
            .collect();
        terms.sort_unstable_by_key(|&(id, _)| id);
        Self {
            terms,
            rhs: fact.ineq.rhs,
            is_eq: fact.is_eq,
            weights: vec![(fact.id, 1)],
            neg_goal_weight: 0,
        }
    }

    fn from_negated_goal(
        prim_lhs: &LinExpr,
        prim_rhs: i128,
        intern: &mut VarInterner,
    ) -> Option<Self> {
        let neg_lhs = prim_lhs.checked_neg()?;
        let neg_rhs = prim_rhs.checked_add(1)?.checked_neg()?;
        let mut terms: Vec<(usize, i128)> = neg_lhs
            .terms
            .iter()
            .map(|(v, &c)| (intern.id(v), c))
            .collect();
        terms.sort_unstable_by_key(|&(id, _)| id);
        Some(Self {
            terms,
            rhs: neg_rhs,
            is_eq: false,
            weights: Vec::new(),
            neg_goal_weight: 1,
        })
    }

    fn coeff(&self, var: usize) -> Option<i128> {
        self.terms
            .binary_search_by_key(&var, |&(id, _)| id)
            .ok()
            .map(|idx| self.terms[idx].1)
    }

    fn is_contradiction(&self) -> bool {
        self.terms.is_empty() && (self.rhs < 0 || (self.is_eq && self.rhs != 0))
    }

    fn is_tautology(&self) -> bool {
        self.terms.is_empty() && !self.is_eq && self.rhs >= 0
    }

    /// Divides all weights (and therefore `terms` and `rhs`) by the GCD of all weights.
    /// Exact because the row is an exact linear combination of the input facts.
    fn simplify_common_weight_gcd(&mut self) {
        let mut g = self.neg_goal_weight.unsigned_abs();
        for &(_, w) in &self.weights {
            g = gcd_u128(g, w.unsigned_abs());
            if g == 1 {
                return;
            }
        }
        if g <= 1 {
            return;
        }
        let Ok(d) = i128::try_from(g) else {
            return;
        };
        self.neg_goal_weight /= d;
        for (_, w) in &mut self.weights {
            *w /= d;
        }
        for (_, c) in &mut self.terms {
            *c /= d;
        }
        self.rhs /= d;
    }
}

#[derive(Default)]
struct VarInterner {
    map: BTreeMap<Var, usize>,
    next: usize,
}

impl VarInterner {
    fn id(&mut self, var: &Var) -> usize {
        if let Some(&id) = self.map.get(var) {
            return id;
        }
        let id = self.next;
        self.next += 1;
        self.map.insert(var.clone(), id);
        id
    }
}

/// Information about the primitive form of the goal (`goal_gcd * prim_lhs <= goal.rhs`).
struct GoalInfo {
    goal_rhs: i128,
    goal_gcd: i128,
    prim_rhs: i128,
}

/// Tries to prove `goal` from `available` using Fourier–Motzkin elimination up to `cap`
/// derived rows. Returns `None` if unprovable, if arithmetic overflows `i128`, or if `cap`
/// is exceeded.
pub(super) fn prove_with_cap(
    available: &[AvailableFact<'_>],
    goal: &Ineq,
    cap: usize,
) -> Option<RawCombination> {
    if goal.lhs.is_zero() {
        if goal.rhs >= 0 {
            return Some(RawCombination::empty());
        }
        return find_contradiction_with_cap(available, cap);
    }

    for fact in available {
        if let Some(combo) = direct_contradiction(fact) {
            return Some(combo);
        }
    }

    let (prim_lhs, info) = normalize_goal(goal)?;
    // Try a focused 3-hop neighborhood first so large functions don't waste the FM cap on
    // unrelated difference constraints; fall back to the full connected component if needed.
    let local_comp = collect_connected_facts(available, goal.lhs.terms.keys().cloned(), Some(3));
    if (!is_difference_ineq(goal) || local_comp.iter().any(|f| !is_difference_ineq(f.ineq)))
        && let Some(combo) = solve_component(&local_comp, &prim_lhs, &info, cap)
    {
        return Some(combo);
    }
    let full_comp = collect_connected_facts(available, goal.lhs.terms.keys().cloned(), None);
    if full_comp.len() == local_comp.len() {
        return None;
    }
    // Pure difference components are already solved completely by Bellman-Ford.
    if is_difference_ineq(goal) && full_comp.iter().all(|f| is_difference_ineq(f.ineq)) {
        return None;
    }
    solve_component(&full_comp, &prim_lhs, &info, cap)
}

fn solve_component(
    component: &[AvailableFact<'_>],
    prim_lhs: &LinExpr,
    info: &GoalInfo,
    cap: usize,
) -> Option<RawCombination> {
    let mut intern = VarInterner::default();
    let mut rows: Vec<FmRow> = component
        .iter()
        .map(|f| FmRow::from_fact(f, &mut intern))
        .collect();
    rows.push(FmRow::from_negated_goal(
        prim_lhs,
        info.prim_rhs,
        &mut intern,
    )?);
    run_elimination(rows, intern.next, Some(info), cap)
}

/// Tries to derive `0 <= -1` from `available`, testing each non-difference component separately.
pub(super) fn find_contradiction_with_cap(
    available: &[AvailableFact<'_>],
    cap: usize,
) -> Option<RawCombination> {
    for fact in available {
        if let Some(combo) = direct_contradiction(fact) {
            return Some(combo);
        }
    }
    for component in split_non_diff_components(available) {
        let mut intern = VarInterner::default();
        let rows: Vec<FmRow> = component
            .iter()
            .map(|f| FmRow::from_fact(f, &mut intern))
            .collect();
        if let Some(combo) = run_elimination(rows, intern.next, None, cap) {
            return Some(combo);
        }
    }
    None
}

fn is_hub_var(var: &Var) -> bool {
    matches!(var.base, BaseVar::MinInt | BaseVar::MaxInt)
}

fn is_hub_only_fact(ineq: &Ineq) -> bool {
    !ineq.lhs.terms.is_empty() && ineq.lhs.terms.keys().all(is_hub_var)
}

fn direct_contradiction(fact: &AvailableFact<'_>) -> Option<RawCombination> {
    if !fact.ineq.lhs.is_zero() {
        return None;
    }
    if fact.ineq.rhs < 0 {
        Some(RawCombination::from_weights(vec![(fact.id, 1)]))
    } else if fact.is_eq && fact.ineq.rhs > 0 {
        Some(RawCombination::from_weights(vec![(fact.id, -1)]))
    } else {
        None
    }
}

fn normalize_goal(goal: &Ineq) -> Option<(LinExpr, GoalInfo)> {
    let mut g: u128 = 0;
    for &coeff in goal.lhs.terms.values() {
        g = gcd_u128(g, coeff.unsigned_abs());
    }
    if g == 0 {
        return None;
    }
    let goal_gcd = i128::try_from(g).ok()?;
    let mut prim_lhs = LinExpr::zero();
    for (var, &coeff) in &goal.lhs.terms {
        prim_lhs.terms.insert(var.clone(), coeff / goal_gcd);
    }
    let prim_rhs = goal.rhs.checked_div_euclid(goal_gcd)?;
    Some((
        prim_lhs,
        GoalInfo {
            goal_rhs: goal.rhs,
            goal_gcd,
            prim_rhs,
        },
    ))
}

/// Collects facts reachable from `seed_vars` via shared non-hub variables, optionally
/// bounded to `max_hops` variable hops. `MinInt`/`MaxInt` only expand to axioms mentioning
/// `MinInt`/`MaxInt` alone so unrelated `int` variables never get merged into one component.
fn collect_connected_facts<'a>(
    available: &[AvailableFact<'a>],
    seed_vars: impl IntoIterator<Item = Var>,
    max_hops: Option<usize>,
) -> Vec<AvailableFact<'a>> {
    let mut var_to_facts: BTreeMap<&Var, Vec<usize>> = BTreeMap::new();
    for (idx, fact) in available.iter().enumerate() {
        for var in fact.ineq.lhs.terms.keys() {
            var_to_facts.entry(var).or_default().push(idx);
        }
    }
    let mut seen_vars: BTreeSet<Var> = BTreeSet::new();
    let mut queue: VecDeque<(Var, usize)> = VecDeque::new();
    for var in seed_vars {
        if seen_vars.insert(var.clone()) {
            queue.push_back((var, 0));
        }
    }
    let mut seen_facts = vec![false; available.len()];
    while let Some((var, depth)) = queue.pop_front() {
        if max_hops.is_some_and(|limit| depth >= limit) {
            continue;
        }
        let hub = is_hub_var(&var);
        let Some(fact_indices) = var_to_facts.get(&var) else {
            continue;
        };
        for &fi in fact_indices {
            if seen_facts[fi] {
                continue;
            }
            if hub && !is_hub_only_fact(available[fi].ineq) {
                continue;
            }
            seen_facts[fi] = true;
            for next_var in available[fi].ineq.lhs.terms.keys() {
                if seen_vars.insert(next_var.clone()) {
                    queue.push_back((next_var.clone(), depth + 1));
                }
            }
        }
    }
    available
        .iter()
        .enumerate()
        .filter_map(|(i, f)| seen_facts[i].then_some(*f))
        .collect()
}

/// Partitions `available` into connected components over non-hub variables that contain
/// at least one non-difference fact (pure difference components are handled by Bellman-Ford).
fn split_non_diff_components<'a>(available: &[AvailableFact<'a>]) -> Vec<Vec<AvailableFact<'a>>> {
    let mut var_to_facts: BTreeMap<&Var, Vec<usize>> = BTreeMap::new();
    let mut hub_facts: Vec<usize> = Vec::new();
    for (idx, fact) in available.iter().enumerate() {
        if is_hub_only_fact(fact.ineq) {
            hub_facts.push(idx);
            continue;
        }
        for var in fact.ineq.lhs.terms.keys() {
            if !is_hub_var(var) {
                var_to_facts.entry(var).or_default().push(idx);
            }
        }
    }
    let mut visited = vec![false; available.len()];
    let mut components = Vec::new();
    for start in 0..available.len() {
        if visited[start]
            || available[start].ineq.lhs.is_zero()
            || is_hub_only_fact(available[start].ineq)
        {
            continue;
        }
        let mut comp_indices = Vec::new();
        let mut queue = VecDeque::new();
        visited[start] = true;
        queue.push_back(start);
        let mut has_non_diff = false;
        let mut touches_hub = false;
        while let Some(fi) = queue.pop_front() {
            comp_indices.push(fi);
            if !is_difference_ineq(available[fi].ineq) {
                has_non_diff = true;
            }
            for var in available[fi].ineq.lhs.terms.keys() {
                if is_hub_var(var) {
                    touches_hub = true;
                    continue;
                }
                if let Some(neighbors) = var_to_facts.get(var) {
                    for &ni in neighbors {
                        if !visited[ni] {
                            visited[ni] = true;
                            queue.push_back(ni);
                        }
                    }
                }
            }
        }
        if has_non_diff {
            if touches_hub {
                comp_indices.extend(&hub_facts);
            }
            components.push(comp_indices.into_iter().map(|i| available[i]).collect());
        }
    }
    components
}

fn is_difference_ineq(ineq: &Ineq) -> bool {
    let mut iter = ineq.lhs.terms.values().copied();
    matches!(
        (iter.next(), iter.next(), iter.next()),
        (None, _, _)
            | (Some(1 | -1), None, _)
            | (Some(1), Some(-1), None)
            | (Some(-1), Some(1), None)
    )
}

/// Main elimination loop: eliminates equalities first, then pairs inequalities in least-fill-in
/// order, stopping immediately when a contradiction is derived or `cap` is exceeded.
fn run_elimination(
    mut rows: Vec<FmRow>,
    var_count: usize,
    goal_info: Option<&GoalInfo>,
    cap: usize,
) -> Option<RawCombination> {
    let mut derived_count: usize = 0;
    loop {
        for row in &rows {
            if row.is_contradiction() {
                return extract_solution(row, goal_info);
            }
        }
        rows = deduplicate_rows(rows);

        if let Some((eq_idx, var)) = pick_equality_pivot(&rows, var_count) {
            rows = eliminate_by_equality(rows, eq_idx, var, &mut derived_count, cap)?;
            continue;
        }
        let var = pick_inequality_pivot(&rows, var_count)?;
        rows = eliminate_by_pairing(rows, var, &mut derived_count, cap)?;
    }
}

/// Picks an equality row and one variable inside it, preferring `|coeff| == 1` and fewest uses.
fn pick_equality_pivot(rows: &[FmRow], var_count: usize) -> Option<(usize, usize)> {
    let mut var_uses = vec![0usize; var_count];
    for row in rows {
        for &(var, _) in &row.terms {
            var_uses[var] += 1;
        }
    }
    let mut best: Option<(usize, usize, u128, usize)> = None;
    for (idx, row) in rows.iter().enumerate() {
        if !row.is_eq {
            continue;
        }
        for &(var, coeff) in &row.terms {
            let abs_c = coeff.unsigned_abs();
            let uses = var_uses[var];
            let better = match best {
                None => true,
                Some((_, _, best_c, best_u)) => (abs_c, uses) < (best_c, best_u),
            };
            if better {
                best = Some((idx, var, abs_c, uses));
            }
        }
    }
    best.map(|(idx, var, _, _)| (idx, var))
}

/// Eliminates `var` using equality `rows[eq_idx]`. Keeps positive multipliers on inequalities.
fn eliminate_by_equality(
    rows: Vec<FmRow>,
    eq_idx: usize,
    var: usize,
    derived_count: &mut usize,
    cap: usize,
) -> Option<Vec<FmRow>> {
    let eq_row = rows[eq_idx].clone();
    let c = eq_row.coeff(var)?;
    let mut next_rows = Vec::with_capacity(rows.len());

    for (idx, row) in rows.into_iter().enumerate() {
        if idx == eq_idx {
            continue;
        }
        let Some(d) = row.coeff(var) else {
            next_rows.push(row);
            continue;
        };
        let g = i128::try_from(gcd_u128(c.unsigned_abs(), d.unsigned_abs())).ok()?;
        let w_row = c.checked_abs()?.checked_div(g)?;
        let w_eq = (d.checked_div(g)?).checked_mul(c.signum())?.checked_neg()?;
        let is_eq = row.is_eq && eq_row.is_eq;
        if let Some(combined) = combine_rows(&row, w_row, &eq_row, w_eq, is_eq) {
            *derived_count += 1;
            if *derived_count > cap {
                return None;
            }
            if combined.is_contradiction() {
                return Some(vec![combined]);
            }
            if !combined.is_tautology() {
                next_rows.push(combined);
            }
        }
    }
    Some(next_rows)
}

/// Picks the variable minimizing `pos_count * neg_count` (pure variables have score 0).
fn pick_inequality_pivot(rows: &[FmRow], var_count: usize) -> Option<usize> {
    let mut pos = vec![0usize; var_count];
    let mut neg = vec![0usize; var_count];
    for row in rows {
        for &(var, coeff) in &row.terms {
            if coeff > 0 {
                pos[var] += 1;
            } else if coeff < 0 {
                neg[var] += 1;
            }
        }
    }
    (0..var_count)
        .filter(|&v| pos[v] > 0 || neg[v] > 0)
        .min_by_key(|&v| pos[v].saturating_mul(neg[v]))
}

/// Eliminates `var` by pairing every positive occurrence with every negative occurrence.
fn eliminate_by_pairing(
    rows: Vec<FmRow>,
    var: usize,
    derived_count: &mut usize,
    cap: usize,
) -> Option<Vec<FmRow>> {
    let mut pos = Vec::new();
    let mut neg = Vec::new();
    let mut next_rows = Vec::new();

    for row in rows {
        match row.coeff(var) {
            Some(c) if c > 0 => pos.push((row, c)),
            Some(c) if c < 0 => neg.push((row, c)),
            _ => next_rows.push(row),
        }
    }

    for (p_row, p_coeff) in &pos {
        for (n_row, n_coeff) in &neg {
            let g =
                i128::try_from(gcd_u128(p_coeff.unsigned_abs(), n_coeff.unsigned_abs())).ok()?;
            let w_pos = n_coeff.checked_abs()?.checked_div(g)?;
            let w_neg = p_coeff.checked_abs()?.checked_div(g)?;
            if let Some(combined) = combine_rows(p_row, w_pos, n_row, w_neg, false) {
                *derived_count += 1;
                if *derived_count > cap {
                    return None;
                }
                if combined.is_contradiction() {
                    return Some(vec![combined]);
                }
                if !combined.is_tautology() {
                    next_rows.push(combined);
                }
            }
        }
    }
    Some(next_rows)
}

/// Computes `wa * a + wb * b` in exact checked `i128` arithmetic, tracking provenance weights.
fn combine_rows(a: &FmRow, wa: i128, b: &FmRow, wb: i128, is_eq: bool) -> Option<FmRow> {
    let terms = merge_scaled_pairs(&a.terms, wa, &b.terms, wb)?;
    let rhs = a.rhs.checked_mul(wa)?.checked_add(b.rhs.checked_mul(wb)?)?;
    let weights = merge_scaled_pairs(&a.weights, wa, &b.weights, wb)?;
    let neg_goal_weight = a
        .neg_goal_weight
        .checked_mul(wa)?
        .checked_add(b.neg_goal_weight.checked_mul(wb)?)?;

    let mut row = FmRow {
        terms,
        rhs,
        is_eq,
        weights,
        neg_goal_weight,
    };
    row.simplify_common_weight_gcd();
    Some(row)
}

/// Linear-time merge of two sorted `(key, value)` slices computing `wa * a + wb * b`.
fn merge_scaled_pairs(
    a: &[(usize, i128)],
    wa: i128,
    b: &[(usize, i128)],
    wb: i128,
) -> Option<Vec<(usize, i128)>> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        let (ka, va) = a[i];
        let (kb, vb) = b[j];
        match ka.cmp(&kb) {
            std::cmp::Ordering::Less => {
                let s = va.checked_mul(wa)?;
                if s != 0 {
                    out.push((ka, s));
                }
                i += 1;
            }
            std::cmp::Ordering::Greater => {
                let s = vb.checked_mul(wb)?;
                if s != 0 {
                    out.push((kb, s));
                }
                j += 1;
            }
            std::cmp::Ordering::Equal => {
                let sum = va.checked_mul(wa)?.checked_add(vb.checked_mul(wb)?)?;
                if sum != 0 {
                    out.push((ka, sum));
                }
                i += 1;
                j += 1;
            }
        }
    }
    while i < a.len() {
        let s = a[i].1.checked_mul(wa)?;
        if s != 0 {
            out.push((a[i].0, s));
        }
        i += 1;
    }
    while j < b.len() {
        let s = b[j].1.checked_mul(wb)?;
        if s != 0 {
            out.push((b[j].0, s));
        }
        j += 1;
    }
    Some(out)
}

/// Keeps the tightest inequality for each distinct `terms` vector (equalities are kept as-is).
fn deduplicate_rows(rows: Vec<FmRow>) -> Vec<FmRow> {
    let mut best_ineq: BTreeMap<Vec<(usize, i128)>, FmRow> = BTreeMap::new();
    let mut out = Vec::new();
    for row in rows {
        if row.is_tautology() {
            continue;
        }
        if row.is_eq {
            out.push(row);
            continue;
        }
        match best_ineq.get(&row.terms) {
            Some(prev) if prev.rhs <= row.rhs => {}
            _ => {
                best_ineq.insert(row.terms.clone(), row);
            }
        }
    }
    out.extend(best_ineq.into_values());
    out
}

/// Extracts an `Add` (plus optional `Round`) combination from a derived contradiction row.
fn extract_solution(row: &FmRow, goal_info: Option<&GoalInfo>) -> Option<RawCombination> {
    let mut weights: Vec<(usize, i128)> = Vec::with_capacity(row.weights.len());
    let flip = row.is_eq && row.rhs > 0;
    for &(id, w) in &row.weights {
        let w = if flip { w.checked_neg()? } else { w };
        if w != 0 {
            weights.push((id, w));
        }
    }
    let w_neg = row.neg_goal_weight;
    if w_neg <= 0 {
        return Some(RawCombination::from_weights(weights));
    }

    let info = goal_info?;
    let rhs_facts = row
        .rhs
        .checked_add(w_neg.checked_mul(info.prim_rhs.checked_add(1)?)?)?;

    let direct_ok = w_neg % info.goal_gcd == 0
        && (w_neg / info.goal_gcd)
            .checked_mul(info.goal_rhs)
            .is_some_and(|scaled_rhs| rhs_facts <= scaled_rhs);

    if direct_ok {
        Some(RawCombination::from_weights(weights))
    } else {
        Some(RawCombination {
            weights,
            needs_round: true,
            post_round_scale: info.goal_gcd,
        })
    }
}

const fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}
