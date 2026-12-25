//! Complete abstract state (`AbsState`), boolean branch facts (`BoolFacts`),
//! and per-variant payload facts (`VariantFacts`).

use std::collections::{BTreeMap, BTreeSet, HashSet};

use denim_certify::linear::ElemIndex;
use denim_mir::MirLocalId;

use super::core::ordered_pair;
use super::{CoreState, FnEnv, PayloadVariant, PlaceKey, Sym};

/// Facts guaranteed to hold when a boolean local is `true` vs `false`.
/// `None` means that truth value is unreachable on every path reaching this point.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoolFacts {
    pub if_true: Option<CoreState>,
    pub if_false: Option<CoreState>,
}

impl BoolFacts {
    #[must_use]
    pub fn from_const(b: bool, cur: &CoreState) -> Self {
        if b {
            Self {
                if_true: Some(cur.clone()),
                if_false: None,
            }
        } else {
            Self {
                if_true: None,
                if_false: Some(cur.clone()),
            }
        }
    }

    #[must_use]
    pub fn negated(&self) -> Self {
        Self {
            if_true: self.if_false.clone(),
            if_false: self.if_true.clone(),
        }
    }

    pub fn forget_matching(&mut self, pred: &impl Fn(&Sym) -> bool) {
        if let Some(st) = &mut self.if_true {
            st.forget_matching(pred);
        }
        if let Some(st) = &mut self.if_false {
            st.forget_matching(pred);
        }
    }

    #[must_use]
    pub fn join(&self, other: &Self, env: &FnEnv<'_>) -> Self {
        Self {
            if_true: combine_opt_core(&self.if_true, &other.if_true, |a, b| a.join(b, env)),
            if_false: combine_opt_core(&self.if_false, &other.if_false, |a, b| a.join(b, env)),
        }
    }

    #[must_use]
    pub fn widen(&self, next: &Self, env: &FnEnv<'_>) -> Self {
        Self {
            if_true: combine_opt_core(&self.if_true, &next.if_true, |a, b| a.widen(b, env)),
            if_false: combine_opt_core(&self.if_false, &next.if_false, |a, b| a.widen(b, env)),
        }
    }

    #[must_use]
    pub fn is_subset_of(&self, other: &Self, env: &FnEnv<'_>) -> bool {
        opt_core_subset(&self.if_true, &other.if_true, env)
            && opt_core_subset(&self.if_false, &other.if_false, env)
    }
}

fn combine_opt_core(
    a: &Option<CoreState>,
    b: &Option<CoreState>,
    combine: impl Fn(&CoreState, &CoreState) -> CoreState,
) -> Option<CoreState> {
    match (a, b) {
        (None, x) | (x, None) => x.clone(),
        (Some(sa), Some(sb)) => Some(combine(sa, sb)),
    }
}

fn opt_core_subset(a: &Option<CoreState>, b: &Option<CoreState>, env: &FnEnv<'_>) -> bool {
    match (a, b) {
        (None, _) => true,
        (Some(_), None) => false,
        (Some(sa), Some(sb)) => sa.is_subset_of(sb, env),
    }
}

/// Facts guaranteed to hold for one variant of a tagged place (`Option`, `Result`, `Enum`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VariantState {
    /// This variant is provably impossible for this place at this program point (Bottom).
    Unreachable,
    /// Whenever `Tag(place) == variant.tag_value()`, these payload-anchored facts hold.
    Reachable(Box<CoreState>),
}

/// Per-variant payload facts for a tagged place (`Option`, `Result`, `Enum`).
/// Absence of a `PayloadVariant` key means unconstrained (Top).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct VariantFacts {
    pub entries: BTreeMap<PayloadVariant, VariantState>,
}

impl VariantFacts {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn forget_matching(&mut self, pred: &impl Fn(&Sym) -> bool) {
        self.entries.retain(|_, vs| match vs {
            VariantState::Unreachable => true,
            VariantState::Reachable(core) => {
                core.forget_matching(pred);
                !core.is_empty()
            }
        });
    }

    /// Remaps payload symbols when copying a tagged value from `src_pk` to `dst_pk`.
    #[must_use]
    pub fn remap_place(&self, src_pk: &PlaceKey, dst_pk: &PlaceKey) -> Self {
        let mut out = Self::new();
        for (&variant, vs) in &self.entries {
            match vs {
                VariantState::Unreachable => {
                    out.entries.insert(variant, VariantState::Unreachable);
                }
                VariantState::Reachable(core) => {
                    let remapped = remap_core_payload_place(core, src_pk, dst_pk);
                    if !remapped.is_empty() {
                        out.entries
                            .insert(variant, VariantState::Reachable(Box::new(remapped)));
                    }
                }
            }
        }
        out
    }
}

fn remap_payload_sym(sym: &Sym, src_pk: &PlaceKey, dst_pk: &PlaceKey) -> Sym {
    match sym {
        Sym::Payload {
            place,
            variant,
            field_idx,
            subfields,
            leaf,
        } if place == src_pk => Sym::Payload {
            place: dst_pk.clone(),
            variant: *variant,
            field_idx: *field_idx,
            subfields: subfields.clone(),
            leaf: *leaf,
        },
        other => other.clone(),
    }
}

fn remap_core_payload_place(core: &CoreState, src_pk: &PlaceKey, dst_pk: &PlaceKey) -> CoreState {
    let mut out = CoreState::new();
    for (s, &iv) in &core.intervals {
        let ns = remap_payload_sym(s, src_pk, dst_pk);
        out.intervals.insert(ns.clone(), iv);
        if let Some(&l) = core.prov.lo_line.get(s) {
            out.prov.lo_line.insert(ns.clone(), l);
        }
        if let Some(&l) = core.prov.hi_line.get(s) {
            out.prov.hi_line.insert(ns, l);
        }
    }
    for ((u, v), &c) in &core.diffs {
        let nu = remap_payload_sym(u, src_pk, dst_pk);
        let nv = remap_payload_sym(v, src_pk, dst_pk);
        if nu != nv {
            if let Some(&l) = core.prov.diff_line.get(&(u.clone(), v.clone())) {
                out.prov.diff_line.insert((nu.clone(), nv.clone()), l);
            }
            out.diffs.insert((nu, nv), c);
        }
    }
    for (s, c) in &core.diseqs_const {
        let ns = remap_payload_sym(s, src_pk, dst_pk);
        if let Some(&l) = core.prov.diseq_const_line.get(&(s.clone(), *c)) {
            out.prov.diseq_const_line.insert((ns.clone(), *c), l);
        }
        out.diseqs_const.insert((ns, *c));
    }
    for (x, y) in &core.diseqs_sym {
        let nx = remap_payload_sym(x, src_pk, dst_pk);
        let ny = remap_payload_sym(y, src_pk, dst_pk);
        if nx != ny {
            let pair = ordered_pair(nx, ny);
            if let Some(&l) = core.prov.diseq_sym_line.get(&(x.clone(), y.clone())) {
                out.prov.diseq_sym_line.insert(pair.clone(), l);
            }
            out.diseqs_sym.insert(pair);
        }
    }
    out
}

fn effective_variant_state<'a>(
    pk: &PlaceKey,
    variant: PayloadVariant,
    vf: Option<&'a VariantFacts>,
    core: &CoreState,
    env: &FnEnv<'_>,
) -> Option<&'a VariantState> {
    if let Some(f) = vf
        && let Some(vs) = f.entries.get(&variant)
    {
        return Some(vs);
    }
    let tag_sym = Sym::Tag(pk.clone());
    let tv = variant.tag_value();
    if !core.interval_of(&tag_sym, env).contains(tv) || core.knows_neq_const(&tag_sym, tv, env) {
        static UNREACH: VariantState = VariantState::Unreachable;
        return Some(&UNREACH);
    }
    None
}

fn combine_variant_facts(
    pk: &PlaceKey,
    va: Option<&VariantFacts>,
    ca: &CoreState,
    vb: Option<&VariantFacts>,
    cb: &CoreState,
    env: &FnEnv<'_>,
    combine: impl Fn(&CoreState, &CoreState) -> CoreState,
) -> VariantFacts {
    let mut keys: BTreeSet<PayloadVariant> = BTreeSet::new();
    if let Some(a) = va {
        keys.extend(a.entries.keys().copied());
    }
    if let Some(b) = vb {
        keys.extend(b.entries.keys().copied());
    }
    let mut out = VariantFacts::new();
    for v in keys {
        let ea = effective_variant_state(pk, v, va, ca, env);
        let eb = effective_variant_state(pk, v, vb, cb, env);
        match (ea, eb) {
            (Some(VariantState::Unreachable), Some(x))
            | (Some(x), Some(VariantState::Unreachable)) => {
                out.entries.insert(v, x.clone());
            }
            (Some(VariantState::Reachable(fa)), Some(VariantState::Reachable(fb))) => {
                let merged = combine(fa, fb);
                if !merged.is_empty() {
                    out.entries
                        .insert(v, VariantState::Reachable(Box::new(merged)));
                }
            }
            // Either side is Top -> result is Top (omitted).
            _ => {}
        }
    }
    out
}

fn variant_facts_subset(
    pk: &PlaceKey,
    va: Option<&VariantFacts>,
    ca: &CoreState,
    vb: &VariantFacts,
    env: &FnEnv<'_>,
) -> bool {
    for (&v, eb) in &vb.entries {
        let ea = effective_variant_state(pk, v, va, ca, env);
        let ok = match (ea, eb) {
            (Some(VariantState::Unreachable), _) => true,
            (_, VariantState::Unreachable) => false,
            (Some(VariantState::Reachable(fa)), VariantState::Reachable(fb)) => {
                fa.is_subset_of(fb, env)
            }
            (None, VariantState::Reachable(fb)) => CoreState::new().is_subset_of(fb, env),
        };
        if !ok {
            return false;
        }
    }
    true
}

/// Complete abstract state at a program point.
#[derive(Debug, Clone, PartialEq, Eq)]
#[allow(clippy::large_enum_variant)]
pub enum AbsState {
    /// Provably unreachable program point (empty set of concrete states).
    Bottom,
    /// Reachable state with relational numeric facts, live boolean branch facts,
    /// and per-variant payload facts for tagged unions (`Option`, `Result`, `Enum`).
    Live {
        core: CoreState,
        bools: BTreeMap<MirLocalId, BoolFacts>,
        variants: BTreeMap<PlaceKey, VariantFacts>,
    },
}

impl AbsState {
    #[must_use]
    pub fn top() -> Self {
        Self::Live {
            core: CoreState::new(),
            bools: BTreeMap::new(),
            variants: BTreeMap::new(),
        }
    }

    #[must_use]
    pub const fn is_bottom(&self) -> bool {
        matches!(self, Self::Bottom)
    }

    /// Invalidates all facts (in `core`, `bools`, and `variants`) for symbols
    /// matching `pred`.
    pub fn forget_matching(&mut self, pred: impl Fn(&Sym) -> bool) {
        if let Self::Live {
            core,
            bools,
            variants,
        } = self
        {
            core.forget_matching(&pred);
            for bf in bools.values_mut() {
                bf.forget_matching(&pred);
            }
            variants.retain(|pk, vf| {
                // If `pk` itself is forgotten (tag/place overwritten), drop its entire `VariantFacts`.
                if pred(&Sym::Tag(pk.clone())) || pred(&Sym::Place(pk.clone())) {
                    return false;
                }
                vf.forget_matching(&pred);
                !vf.is_empty()
            });
        }
    }

    /// Projects out dead temporary locals before traversing a CFG edge to keep states compact.
    pub fn prune_dead_temps(
        &mut self,
        live_locals: &HashSet<MirLocalId>,
        live_bools: &HashSet<MirLocalId>,
        env: &FnEnv<'_>,
    ) {
        if let Self::Live {
            core,
            bools,
            variants,
        } = self
        {
            bools.retain(|id, _| live_bools.contains(id));
            let is_dead_temp = |s: &Sym| {
                if let Sym::ElemLen { root, steps } = s {
                    let is_live = |id: MirLocalId| live_locals.contains(&id);
                    return !is_live(root.base_local_id())
                        || !steps.iter().all(|step| match step.index {
                            ElemIndex::Local(id) => is_live(MirLocalId(id)),
                            ElemIndex::Const(_) => true,
                        });
                }
                let Some(lid) = s.base_local_id() else {
                    return false;
                };
                let loc = &env.func.locals[lid.0];
                loc.is_temp && !live_locals.contains(&lid) && !env.addr_taken_locals.contains(&lid)
            };
            core.forget_matching(is_dead_temp);
            for bf in bools.values_mut() {
                bf.forget_matching(&is_dead_temp);
            }
            variants.retain(|pk, vf| {
                let lid = pk.base_local_id();
                let loc = &env.func.locals[lid.0];
                if loc.is_temp
                    && !live_locals.contains(&lid)
                    && !env.addr_taken_locals.contains(&lid)
                {
                    return false;
                }
                vf.forget_matching(&is_dead_temp);
                !vf.is_empty()
            });
        }
    }

    #[must_use]
    pub fn join(&self, other: &Self, env: &FnEnv<'_>) -> Self {
        self.combine(other, env, |a, b| a.join(b, env), |a, b| a.join(b, env))
    }

    #[must_use]
    pub fn widen(&self, next: &Self, env: &FnEnv<'_>) -> Self {
        self.combine(next, env, |a, b| a.widen(b, env), |a, b| a.widen(b, env))
    }

    fn combine(
        &self,
        other: &Self,
        env: &FnEnv<'_>,
        combine_core: impl Fn(&CoreState, &CoreState) -> CoreState,
        combine_bool: impl Fn(&BoolFacts, &BoolFacts) -> BoolFacts,
    ) -> Self {
        match (self, other) {
            (Self::Bottom, x) | (x, Self::Bottom) => x.clone(),
            (
                Self::Live {
                    core: ca,
                    bools: ba,
                    variants: va,
                },
                Self::Live {
                    core: cb,
                    bools: bb,
                    variants: vb,
                },
            ) => {
                let core = combine_core(ca, cb);
                let mut bools = BTreeMap::new();
                for (id, bfa) in ba {
                    if let Some(bfb) = bb.get(id) {
                        bools.insert(*id, combine_bool(bfa, bfb));
                    }
                }
                let mut variants = BTreeMap::new();
                let mut vkeys: BTreeSet<&PlaceKey> = va.keys().collect();
                vkeys.extend(vb.keys());
                for pk in vkeys {
                    let merged = combine_variant_facts(
                        pk,
                        va.get(pk),
                        ca,
                        vb.get(pk),
                        cb,
                        env,
                        &combine_core,
                    );
                    if !merged.is_empty() {
                        variants.insert(pk.clone(), merged);
                    }
                }
                Self::Live {
                    core,
                    bools,
                    variants,
                }
            }
        }
    }

    #[must_use]
    pub fn is_subset_of(&self, other: &Self, env: &FnEnv<'_>) -> bool {
        match (self, other) {
            (Self::Bottom, _) => true,
            (Self::Live { .. }, Self::Bottom) => false,
            (
                Self::Live {
                    core: ca,
                    bools: ba,
                    variants: va,
                },
                Self::Live {
                    core: cb,
                    bools: bb,
                    variants: vb,
                },
            ) => {
                if !ca.is_subset_of(cb, env) {
                    return false;
                }
                for (id, bfb) in bb {
                    let Some(bfa) = ba.get(id) else {
                        return false;
                    };
                    if !bfa.is_subset_of(bfb, env) {
                        return false;
                    }
                }
                for (pk, vfb) in vb {
                    if !variant_facts_subset(pk, va.get(pk), ca, vfb, env) {
                        return false;
                    }
                }
                true
            }
        }
    }
}
