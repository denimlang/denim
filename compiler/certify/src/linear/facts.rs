//! Linear expressions, inequalities, guarded facts, and the per-block versioned fact bank.

use std::collections::{BTreeMap, BTreeSet};

use proto_mir::{MirModule, MirType};
use proto_sema::IntKind;

use super::vars::{BaseVar, MIN_MAXINT, PlacePath, Var, VarLeaf};

/// Linear combination `sum(coeff * var)` with zero coefficients omitted.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct LinExpr {
    pub terms: BTreeMap<Var, i128>,
}

impl LinExpr {
    /// Creates the zero expression (`0`).
    #[must_use]
    pub fn zero() -> Self {
        Self {
            terms: BTreeMap::new(),
        }
    }

    /// Creates `coeff * var`.
    #[must_use]
    pub fn term(var: Var, coeff: i128) -> Self {
        let mut expr = Self::zero();
        expr.add_term(var, coeff);
        expr
    }

    /// Creates `1 * var`.
    #[must_use]
    pub fn single(var: Var) -> Self {
        Self::term(var, 1)
    }

    /// Adds `coeff * var` in place, returning `None` on `i128` overflow.
    pub fn add_term(&mut self, var: Var, coeff: i128) -> Option<()> {
        if coeff == 0 {
            return Some(());
        }
        let next = self
            .terms
            .get(&var)
            .copied()
            .unwrap_or(0)
            .checked_add(coeff)?;
        if next == 0 {
            self.terms.remove(&var);
        } else {
            self.terms.insert(var, next);
        }
        Some(())
    }

    /// Adds `weight * other` in place, returning `None` on `i128` overflow.
    pub fn add_scaled(&mut self, other: &Self, weight: i128) -> Option<()> {
        if weight == 0 {
            return Some(());
        }
        for (var, &coeff) in &other.terms {
            let scaled = coeff.checked_mul(weight)?;
            self.add_term(var.clone(), scaled)?;
        }
        Some(())
    }

    /// Returns `-self`, or `None` on `i128` overflow.
    #[must_use]
    pub fn checked_neg(&self) -> Option<Self> {
        let mut out = Self::zero();
        for (var, &coeff) in &self.terms {
            out.terms.insert(var.clone(), coeff.checked_neg()?);
        }
        Some(out)
    }

    /// Returns `true` when every coefficient is zero.
    #[must_use]
    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }
}

/// Linear inequality `lhs <= rhs` (with integer coefficients and constant).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Ineq {
    pub lhs: LinExpr,
    pub rhs: i128,
}

impl Ineq {
    #[must_use]
    pub const fn new(lhs: LinExpr, rhs: i128) -> Self {
        Self { lhs, rhs }
    }

    /// Builds `0 <= rhs` (a contradiction when `rhs < 0`).
    #[must_use]
    pub fn constant(rhs: i128) -> Self {
        Self {
            lhs: LinExpr::zero(),
            rhs,
        }
    }

    /// Builds `var <= bound`.
    #[must_use]
    pub fn var_le(var: Var, bound: i128) -> Self {
        Self::new(LinExpr::single(var), bound)
    }

    /// Builds `var >= bound` as `-var <= -bound`.
    #[must_use]
    pub fn var_ge(var: Var, bound: i128) -> Option<Self> {
        Some(Self::new(LinExpr::term(var, -1), bound.checked_neg()?))
    }

    /// Builds `a - b <= c`.
    #[must_use]
    pub fn diff_le(a: Var, b: Var, c: i128) -> Self {
        let mut lhs = LinExpr::single(a);
        let _ = lhs.add_term(b, -1);
        Self::new(lhs, c)
    }

    /// Negates both sides (`-lhs <= -rhs`), returning `None` on overflow.
    #[must_use]
    pub fn checked_neg(&self) -> Option<Self> {
        Some(Self {
            lhs: self.lhs.checked_neg()?,
            rhs: self.rhs.checked_neg()?,
        })
    }
}

/// Unversioned inequality used in block-entry state certificates.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StateIneq {
    pub terms: BTreeMap<BaseVar, i128>,
    pub rhs: i128,
}

impl StateIneq {
    #[must_use]
    pub fn new(terms: impl IntoIterator<Item = (BaseVar, i128)>, rhs: i128) -> Self {
        let mut map = BTreeMap::new();
        for (v, c) in terms {
            if c != 0 {
                let next = map.get(&v).copied().unwrap_or(0) + c;
                if next == 0 {
                    map.remove(&v);
                } else {
                    map.insert(v, next);
                }
            }
        }
        Self { terms: map, rhs }
    }

    /// Resolves every `BaseVar` to its version in `resolve`.
    #[must_use]
    pub fn resolve(&self, mut resolve: impl FnMut(&BaseVar) -> Var) -> Ineq {
        let mut lhs = LinExpr::zero();
        for (base, &coeff) in &self.terms {
            let var = resolve(base);
            let _ = lhs.add_term(var, coeff);
        }
        Ineq::new(lhs, self.rhs)
    }
}

/// Unversioned guarded fact stored in a block-entry certificate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StateFact {
    pub guards: Vec<StateIneq>,
    pub body: StateIneq,
    pub is_eq: bool,
}

impl StateFact {
    #[must_use]
    pub const fn ineq(body: StateIneq) -> Self {
        Self {
            guards: Vec::new(),
            body,
            is_eq: false,
        }
    }

    #[must_use]
    pub const fn eq(body: StateIneq) -> Self {
        Self {
            guards: Vec::new(),
            body,
            is_eq: true,
        }
    }

    #[must_use]
    pub const fn guarded(guards: Vec<StateIneq>, body: StateIneq, is_eq: bool) -> Self {
        Self {
            guards,
            body,
            is_eq,
        }
    }

    /// Stamps every `BaseVar` using `resolve` to produce a concrete `Fact`.
    #[must_use]
    pub fn resolve(&self, mut resolve: impl FnMut(&BaseVar) -> Var) -> Fact {
        let guards = self
            .guards
            .iter()
            .map(|g| g.resolve(&mut resolve))
            .collect();
        let body = self.body.resolve(&mut resolve);
        Fact {
            guards,
            body,
            is_eq: self.is_eq,
        }
    }
}

/// Unversioned atom (`BaseVar` or integer constant) used in block-entry `StateNe` facts.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StateAtom {
    Var(BaseVar),
    Const(i128),
}

impl StateAtom {
    #[must_use]
    pub fn resolve(&self, mut resolve: impl FnMut(&BaseVar) -> Var) -> Affine {
        match self {
            Self::Var(base) => Affine::var(resolve(base)),
            Self::Const(c) => Affine::constant(*c),
        }
    }
}

/// Unversioned guarded disequality (`guards => lhs != rhs`) stored in a block-entry certificate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StateNe {
    pub guards: Vec<StateIneq>,
    pub lhs: StateAtom,
    pub rhs: StateAtom,
}

impl StateNe {
    #[must_use]
    pub const fn new(guards: Vec<StateIneq>, lhs: StateAtom, rhs: StateAtom) -> Self {
        Self { guards, lhs, rhs }
    }

    #[must_use]
    pub fn resolve(&self, mut resolve: impl FnMut(&BaseVar) -> Var) -> NeFact {
        let guards = self
            .guards
            .iter()
            .map(|g| g.resolve(&mut resolve))
            .collect();
        let lhs = self.lhs.resolve(&mut resolve);
        let rhs = self.rhs.resolve(&mut resolve);
        NeFact { guards, lhs, rhs }
    }
}

/// One versioned disequality (`guards => lhs != rhs`) known inside a basic block.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NeFact {
    pub guards: Vec<Ineq>,
    pub lhs: Affine,
    pub rhs: Affine,
}

/// One fact known to the checker inside a basic block.
///
/// When `guards` is non-empty, the fact may only be opened by `Step::Use` after every
/// guard inequality has been derived. When `is_eq` is true, `body` stands for `lhs == rhs`
/// and may be combined with any integer weight (positive or negative).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Fact {
    pub guards: Vec<Ineq>,
    pub body: Ineq,
    pub is_eq: bool,
}

/// An affine expression over versioned variables: `expr + constant`.
/// Used to build linear facts cleanly from MIR operands (constants or variables).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Affine {
    pub expr: LinExpr,
    pub constant: i128,
}

impl Affine {
    #[must_use]
    pub fn var(v: Var) -> Self {
        Self {
            expr: LinExpr::single(v),
            constant: 0,
        }
    }

    #[must_use]
    pub fn constant(c: i128) -> Self {
        Self {
            expr: LinExpr::zero(),
            constant: c,
        }
    }

    /// Returns `self + other`, or `None` on overflow.
    #[must_use]
    pub fn checked_add(&self, other: &Self) -> Option<Self> {
        let mut expr = self.expr.clone();
        expr.add_scaled(&other.expr, 1)?;
        Some(Self {
            expr,
            constant: self.constant.checked_add(other.constant)?,
        })
    }

    /// Returns `self - other`, or `None` on overflow.
    #[must_use]
    pub fn checked_sub(&self, other: &Self) -> Option<Self> {
        let mut expr = self.expr.clone();
        expr.add_scaled(&other.expr, -1)?;
        Some(Self {
            expr,
            constant: self.constant.checked_sub(other.constant)?,
        })
    }

    /// Returns `k * self`, or `None` on overflow.
    #[must_use]
    pub fn checked_scale(&self, k: i128) -> Option<Self> {
        let mut expr = LinExpr::zero();
        expr.add_scaled(&self.expr, k)?;
        Some(Self {
            expr,
            constant: self.constant.checked_mul(k)?,
        })
    }

    /// Builds `self <= other` (`self.expr - other.expr <= other.constant - self.constant`).
    #[must_use]
    pub fn le(&self, other: &Self) -> Option<Ineq> {
        let diff = self.checked_sub(other)?;
        Some(Ineq::new(diff.expr, diff.constant.checked_neg()?))
    }

    /// Builds `self >= other` (`other <= self`).
    #[must_use]
    pub fn ge(&self, other: &Self) -> Option<Ineq> {
        other.le(self)
    }

    /// Builds `self < other` (`self + 1 <= other`).
    #[must_use]
    pub fn lt(&self, other: &Self) -> Option<Ineq> {
        let diff = self.checked_sub(other)?;
        let rhs = diff.constant.checked_neg()?.checked_sub(1)?;
        Some(Ineq::new(diff.expr, rhs))
    }

    /// Builds `self == other` as an `Ineq` representing `self.expr - other.expr == other.constant - self.constant`.
    #[must_use]
    pub fn eq_ineq(&self, other: &Self) -> Option<Ineq> {
        self.le(other)
    }
}

/// Lightweight snapshot of variable versions at a single point in a basic block.
/// Used to bind `ParamPre` variables across a `Call` without cloning the block's fact list.
#[derive(Debug, Clone)]
pub struct VarSnapshot {
    current: BTreeMap<BaseVar, u32>,
}

impl VarSnapshot {
    #[must_use]
    pub fn var(&self, base: &BaseVar) -> Var {
        if base.is_immutable() {
            return Var::new(base.clone(), 0);
        }
        let ver = self.current.get(base).copied().unwrap_or(0);
        Var::new(base.clone(), ver)
    }
}

/// Per-block bank of versioned linear facts.
///
/// Every assignment bumps the version of every affected variable so earlier facts remain
/// sound. `MAXINT` and `MININT` axioms are loaded automatically on creation.
#[derive(Debug, Clone)]
pub struct FactBank {
    pub facts: Vec<Fact>,
    pub ne_facts: Vec<NeFact>,
    pub version_overflow: bool,
    current: BTreeMap<BaseVar, u32>,
    known_vars: BTreeSet<BaseVar>,
    next_version: u32,
}

impl FactBank {
    /// Captures only the current variable versions (never clones `facts`).
    #[must_use]
    pub fn snapshot_versions(&self) -> VarSnapshot {
        VarSnapshot {
            current: self.current.clone(),
        }
    }

    /// Creates a new bank seeded with the target-independent `MAXINT`/`MININT` axioms:
    /// - `MAXINT >= 2^31 - 1`
    /// - `MININT + MAXINT == -1`
    #[must_use]
    pub fn new() -> Self {
        let mut bank = Self {
            facts: Vec::new(),
            ne_facts: Vec::new(),
            version_overflow: false,
            current: BTreeMap::new(),
            known_vars: BTreeSet::new(),
            next_version: 1,
        };
        // -MAXINT <= -(2^31 - 1)
        if let Some(max_ge) = Ineq::var_ge(Var::max_int(), MIN_MAXINT) {
            bank.add_ineq(max_ge);
        }
        // MININT + MAXINT == -1
        let mut sum = LinExpr::single(Var::min_int());
        let _ = sum.add_term(Var::max_int(), 1);
        bank.add_eq(Ineq::new(sum, -1));
        bank
    }

    /// Allocates the next monotonic version number, or flags `version_overflow` on `u32` overflow.
    fn alloc_version(&mut self) -> Option<u32> {
        let ver = self.next_version;
        match self.next_version.checked_add(1) {
            Some(next) => {
                self.next_version = next;
                Some(ver)
            }
            None => {
                self.version_overflow = true;
                None
            }
        }
    }

    #[cfg(test)]
    pub(crate) fn set_next_version_for_test(&mut self, next: u32) {
        self.next_version = next;
    }

    /// Returns the current versioned `Var` for `base` (0 at block entry).
    #[must_use]
    pub fn current_var(&self, base: &BaseVar) -> Var {
        if base.is_immutable() {
            return Var::new(base.clone(), 0);
        }
        let ver = self.current.get(base).copied().unwrap_or(0);
        Var::new(base.clone(), ver)
    }

    /// Returns all currently known base variables (e.g. for copying payload variables).
    #[must_use]
    pub fn known_vars(&self) -> &BTreeSet<BaseVar> {
        &self.known_vars
    }

    /// Bumps the version of every tracked variable at or under `written`.
    pub fn forget_path(&mut self, written: &PlacePath) {
        let Some(ver) = self.alloc_version() else {
            return;
        };
        let affected: Vec<BaseVar> = self
            .known_vars
            .iter()
            .filter(|base| base.place_path().is_some_and(|p| p.is_at_or_under(written)))
            .cloned()
            .collect();
        for base in affected {
            self.current.insert(base, ver);
        }
        // Always bump `written` itself so a self-referencing assignment like `x = x + 1`
        // can never collide with an earlier unreferenced `x@0`.
        for leaf in [VarLeaf::Value, VarLeaf::Len, VarLeaf::Tag] {
            let base = BaseVar::Place {
                path: written.clone(),
                leaf,
            };
            self.known_vars.insert(base.clone());
            self.current.insert(base, ver);
        }
    }

    /// Bumps the version of every tracked variable at or under `written` AND every struct field
    /// leaf of `ty` under `written`, then re-adds static type bounds.
    pub fn reset_typed_path(&mut self, written: &PlacePath, ty: &MirType, mir: &MirModule) {
        let Some(ver) = self.alloc_version() else {
            return;
        };
        let affected: Vec<BaseVar> = self
            .known_vars
            .iter()
            .filter(|base| base.place_path().is_some_and(|p| p.is_at_or_under(written)))
            .cloned()
            .collect();
        for base in affected {
            self.current.insert(base, ver);
        }
        self.bump_typed_leaves(written, ty, mir, ver, 0);
        self.add_type_bounds(written, ty, mir);
    }

    fn bump_typed_leaves(
        &mut self,
        path: &PlacePath,
        ty: &MirType,
        mir: &MirModule,
        ver: u32,
        depth: usize,
    ) {
        if depth > 16 {
            return;
        }
        match ty {
            MirType::Int(_) | MirType::Bool => {
                let b = BaseVar::place_val(path.clone());
                self.known_vars.insert(b.clone());
                self.current.insert(b, ver);
            }
            MirType::View { .. }
            | MirType::List { .. }
            | MirType::String
            | MirType::Array { .. } => {
                let b = BaseVar::place_len(path.clone());
                self.known_vars.insert(b.clone());
                self.current.insert(b, ver);
            }
            MirType::Option(_) | MirType::Result { .. } | MirType::Enum(_) => {
                let b = BaseVar::place_tag(path.clone());
                self.known_vars.insert(b.clone());
                self.current.insert(b, ver);
            }
            MirType::Struct(sid) => {
                if let Some(sdef) = mir.structs.get(sid.0) {
                    for (f_idx, field) in sdef.fields.iter().enumerate() {
                        self.bump_typed_leaves(&path.field(f_idx), &field.ty, mir, ver, depth + 1);
                    }
                }
            }
            _ => {}
        }
    }

    /// Bumps the version of a single variable (e.g. `len(list)` on `ListPush`).
    pub fn bump_var(&mut self, base: &BaseVar) -> Var {
        if base.is_immutable() {
            return Var::new(base.clone(), 0);
        }
        let Some(ver) = self.alloc_version() else {
            return self.current_var(base);
        };
        self.known_vars.insert(base.clone());
        self.current.insert(base.clone(), ver);
        Var::new(base.clone(), ver)
    }

    /// Adds an unguarded inequality `ineq`.
    pub fn add_ineq(&mut self, ineq: Ineq) -> usize {
        self.add_fact(Fact {
            guards: Vec::new(),
            body: ineq,
            is_eq: false,
        })
    }

    /// Adds an unguarded equality `lhs == rhs`.
    pub fn add_eq(&mut self, eq: Ineq) -> usize {
        self.add_fact(Fact {
            guards: Vec::new(),
            body: eq,
            is_eq: true,
        })
    }

    /// Adds a guarded inequality or equality.
    pub fn add_guarded(&mut self, guards: Vec<Ineq>, body: Ineq, is_eq: bool) -> usize {
        self.add_fact(Fact {
            guards,
            body,
            is_eq,
        })
    }

    /// Adds a contradiction (`0 <= -1`), marking the current path dead.
    pub fn add_contradiction(&mut self) -> usize {
        self.add_ineq(Ineq::constant(-1))
    }

    /// Adds a versioned disequality (`guards => lhs != rhs`) and registers every `BaseVar` it mentions.
    pub fn add_ne(&mut self, ne: NeFact) -> usize {
        for g in &ne.guards {
            for var in g.lhs.terms.keys() {
                self.register_var(&var.base);
            }
        }
        for var in ne.lhs.expr.terms.keys() {
            self.register_var(&var.base);
        }
        for var in ne.rhs.expr.terms.keys() {
            self.register_var(&var.base);
        }
        let idx = self.ne_facts.len();
        self.ne_facts.push(ne);
        idx
    }

    /// Adds a `Fact` directly and registers every `BaseVar` it mentions.
    pub fn add_fact(&mut self, fact: Fact) -> usize {
        for g in &fact.guards {
            for var in g.lhs.terms.keys() {
                self.register_var(&var.base);
            }
        }
        for var in fact.body.lhs.terms.keys() {
            self.register_var(&var.base);
        }
        let idx = self.facts.len();
        self.facts.push(fact);
        idx
    }

    /// Adds static type-range facts for `path` of type `ty` (recursing into struct fields).
    pub fn add_type_bounds(&mut self, path: &PlacePath, ty: &MirType, mir: &MirModule) {
        self.add_type_bounds_depth(path, ty, mir, 0);
    }

    fn add_type_bounds_depth(
        &mut self,
        path: &PlacePath,
        ty: &MirType,
        mir: &MirModule,
        depth: usize,
    ) {
        if depth > 16 {
            return;
        }
        match ty {
            MirType::Int(kind) => {
                let var = self.current_var(&BaseVar::place_val(path.clone()));
                self.add_int_kind_bounds(var, *kind);
            }
            MirType::Bool => {
                let var = self.current_var(&BaseVar::place_val(path.clone()));
                if let Some(ge0) = Ineq::var_ge(var.clone(), 0) {
                    self.add_ineq(ge0);
                }
                self.add_ineq(Ineq::var_le(var, 1));
            }
            MirType::View { .. } | MirType::List { .. } | MirType::String => {
                let len = self.current_var(&BaseVar::place_len(path.clone()));
                if let Some(ge0) = Ineq::var_ge(len.clone(), 0) {
                    self.add_ineq(ge0);
                }
                self.add_ineq(Ineq::diff_le(len, Var::max_int(), 0));
            }
            MirType::Array { len, .. } => {
                if let Ok(n) = i128::try_from(*len) {
                    let v = self.current_var(&BaseVar::place_len(path.clone()));
                    self.add_eq(Ineq::var_le(v, n));
                }
            }
            MirType::Option(_) | MirType::Result { .. } => {
                let tag = self.current_var(&BaseVar::place_tag(path.clone()));
                if let Some(ge0) = Ineq::var_ge(tag.clone(), 0) {
                    self.add_ineq(ge0);
                }
                self.add_ineq(Ineq::var_le(tag, 1));
            }
            MirType::Enum(eid) => {
                if let Some(edef) = mir.enums.get(eid.0)
                    && !edef.variants.is_empty()
                    && let Ok(max_tag) = i128::try_from(edef.variants.len() - 1)
                {
                    let tag = self.current_var(&BaseVar::place_tag(path.clone()));
                    if let Some(ge0) = Ineq::var_ge(tag.clone(), 0) {
                        self.add_ineq(ge0);
                    }
                    self.add_ineq(Ineq::var_le(tag, max_tag));
                }
            }
            MirType::Struct(sid) => {
                if let Some(sdef) = mir.structs.get(sid.0) {
                    for (idx, field) in sdef.fields.iter().enumerate() {
                        let fpath = path.field(idx);
                        self.add_type_bounds_depth(&fpath, &field.ty, mir, depth + 1);
                    }
                }
            }
            _ => {}
        }
    }

    /// Adds the integer range bounds (`MININT <= v <= MAXINT` or `min <= v <= max`) for `kind`.
    pub fn add_int_kind_bounds(&mut self, var: Var, kind: IntKind) {
        for bound in int_kind_bounds_ineqs(&Affine::var(var), kind) {
            self.add_ineq(bound);
        }
    }

    /// Adds type bounds for a single variable `var` with leaf `leaf` and MIR type `ty`.
    pub fn add_var_leaf_bounds(&mut self, var: Var, leaf: VarLeaf, ty: &MirType, mir: &MirModule) {
        match leaf {
            VarLeaf::Value => match ty {
                MirType::Int(kind) => self.add_int_kind_bounds(var, *kind),
                MirType::Bool => {
                    if let Some(ge0) = Ineq::var_ge(var.clone(), 0) {
                        self.add_ineq(ge0);
                    }
                    self.add_ineq(Ineq::var_le(var, 1));
                }
                _ => {}
            },
            VarLeaf::Len => match ty {
                MirType::Array { len, .. } => {
                    if let Ok(n) = i128::try_from(*len) {
                        self.add_eq(Ineq::var_le(var, n));
                    }
                }
                MirType::View { .. } | MirType::List { .. } | MirType::String => {
                    if let Some(ge0) = Ineq::var_ge(var.clone(), 0) {
                        self.add_ineq(ge0);
                    }
                    self.add_ineq(Ineq::diff_le(var, Var::max_int(), 0));
                }
                _ => {}
            },
            VarLeaf::Tag => match ty {
                MirType::Option(_) | MirType::Result { .. } => {
                    if let Some(ge0) = Ineq::var_ge(var.clone(), 0) {
                        self.add_ineq(ge0);
                    }
                    self.add_ineq(Ineq::var_le(var, 1));
                }
                MirType::Enum(eid) => {
                    if let Some(edef) = mir.enums.get(eid.0)
                        && !edef.variants.is_empty()
                        && let Ok(max_tag) = i128::try_from(edef.variants.len() - 1)
                    {
                        if let Some(ge0) = Ineq::var_ge(var.clone(), 0) {
                            self.add_ineq(ge0);
                        }
                        self.add_ineq(Ineq::var_le(var, max_tag));
                    }
                }
                _ => {}
            },
        }
    }

    fn register_var(&mut self, base: &BaseVar) {
        if !base.is_immutable() {
            self.known_vars.insert(base.clone());
        }
    }
}

impl Default for FactBank {
    fn default() -> Self {
        Self::new()
    }
}

/// Returns the two linear inequalities expressing `expr in kind` (lower bound and upper bound).
#[must_use]
pub fn int_kind_bounds_ineqs(expr: &Affine, kind: IntKind) -> Vec<Ineq> {
    let mut out = Vec::with_capacity(2);
    if kind == IntKind::Int {
        if let Some(lo) = Affine::var(Var::min_int()).le(expr) {
            out.push(lo);
        }
        if let Some(hi) = expr.le(&Affine::var(Var::max_int())) {
            out.push(hi);
        }
    } else {
        if let Some(lo) = Affine::constant(kind.min_value()).le(expr) {
            out.push(lo);
        }
        if let Some(hi) = expr.le(&Affine::constant(kind.max_value())) {
            out.push(hi);
        }
    }
    out
}
