//! Target-independent integer intervals (`i128`, unbounded for `int`).

use proto_mir::MirType;
use proto_sema::IntKind;

/// Closed integer interval `[lo, hi]` over mathematical integers `Z`.
/// `None` for `lo` represents `-∞`; `None` for `hi` represents `+∞`.
/// A valid `Interval` always satisfies `lo <= hi` whenever both are finite.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Interval {
    pub lo: Option<i128>,
    pub hi: Option<i128>,
}

impl Interval {
    pub const TOP: Self = Self { lo: None, hi: None };

    #[must_use]
    pub const fn exact(v: i128) -> Self {
        Self {
            lo: Some(v),
            hi: Some(v),
        }
    }

    #[must_use]
    pub const fn range(lo: i128, hi: i128) -> Self {
        Self {
            lo: Some(lo),
            hi: Some(hi),
        }
    }

    #[must_use]
    pub const fn at_least(lo: i128) -> Self {
        Self {
            lo: Some(lo),
            hi: None,
        }
    }

    #[must_use]
    pub const fn at_most(hi: i128) -> Self {
        Self {
            lo: None,
            hi: Some(hi),
        }
    }

    /// Sound runtime value bounds for an integer type across **every** target with
    /// `int` >= 32 bits.
    ///
    /// CRITICAL SOUNDNESS INVARIANT:
    /// `IntKind::Int` is unbounded (`TOP`) because on 64-bit (or wider) targets an
    /// unconstrained `int` parameter can exceed `i32::MAX` or be below `i32::MIN`.
    /// Fixed-width types have exact target-independent bounds.
    #[must_use]
    pub const fn from_int_kind(k: IntKind) -> Self {
        match k {
            IntKind::Int => Self::TOP,
            other => Self::range(other.min_value(), other.max_value()),
        }
    }

    #[must_use]
    pub const fn from_mir_type(ty: &MirType) -> Self {
        match ty {
            MirType::Int(k) => Self::from_int_kind(*k),
            _ => Self::TOP,
        }
    }

    #[must_use]
    pub const fn as_exact(self) -> Option<i128> {
        match (self.lo, self.hi) {
            (Some(a), Some(b)) if a == b => Some(a),
            _ => None,
        }
    }

    #[must_use]
    pub const fn contains(self, v: i128) -> bool {
        let lo_ok = match self.lo {
            Some(a) => v >= a,
            None => true,
        };
        let hi_ok = match self.hi {
            Some(b) => v <= b,
            None => true,
        };
        lo_ok && hi_ok
    }

    /// Intersects two intervals; returns `None` if the intersection is empty.
    #[must_use]
    pub fn intersect(self, other: Self) -> Option<Self> {
        let lo = match (self.lo, other.lo) {
            (Some(a), Some(b)) => Some(a.max(b)),
            (Some(a), None) | (None, Some(a)) => Some(a),
            (None, None) => None,
        };
        let hi = match (self.hi, other.hi) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (Some(a), None) | (None, Some(a)) => Some(a),
            (None, None) => None,
        };
        if let (Some(a), Some(b)) = (lo, hi)
            && a > b
        {
            return None;
        }
        Some(Self { lo, hi })
    }

    /// Least upper bound (convex hull) of two intervals.
    #[must_use]
    pub fn join(self, other: Self) -> Self {
        let lo = match (self.lo, other.lo) {
            (Some(a), Some(b)) => Some(a.min(b)),
            _ => None,
        };
        let hi = match (self.hi, other.hi) {
            (Some(a), Some(b)) => Some(a.max(b)),
            _ => None,
        };
        Self { lo, hi }
    }

    /// Widening operator `self ∇ next` (assuming `self ⊑ next`), clamped by `bounds`.
    #[must_use]
    pub fn widen(self, next: Self, bounds: Self) -> Self {
        let lo = if lt_lo(next.lo, self.lo) {
            bounds.lo
        } else {
            self.lo
        };
        let hi = if gt_hi(next.hi, self.hi) {
            bounds.hi
        } else {
            self.hi
        };
        Self { lo, hi }
    }

    /// Returns true iff `self ⊆ other`.
    #[must_use]
    pub const fn is_subset_of(self, other: Self) -> bool {
        let lo_ok = match (self.lo, other.lo) {
            (_, None) => true,
            (None, Some(_)) => false,
            (Some(a), Some(b)) => a >= b,
        };
        let hi_ok = match (self.hi, other.hi) {
            (_, None) => true,
            (None, Some(_)) => false,
            (Some(a), Some(b)) => a <= b,
        };
        lo_ok && hi_ok
    }

    #[must_use]
    pub fn add(self, rhs: Self) -> Self {
        let lo = match (self.lo, rhs.lo) {
            (Some(a), Some(b)) => a.checked_add(b),
            _ => None,
        };
        let hi = match (self.hi, rhs.hi) {
            (Some(a), Some(b)) => a.checked_add(b),
            _ => None,
        };
        Self { lo, hi }
    }

    #[must_use]
    pub fn sub(self, rhs: Self) -> Self {
        let lo = match (self.lo, rhs.hi) {
            (Some(a), Some(b)) => a.checked_sub(b),
            _ => None,
        };
        let hi = match (self.hi, rhs.lo) {
            (Some(a), Some(b)) => a.checked_sub(b),
            _ => None,
        };
        Self { lo, hi }
    }

    #[must_use]
    pub fn neg(self) -> Self {
        let lo = self.hi.and_then(i128::checked_neg);
        let hi = self.lo.and_then(i128::checked_neg);
        Self { lo, hi }
    }

    #[must_use]
    pub fn mul(self, rhs: Self) -> Self {
        if self.as_exact() == Some(0) || rhs.as_exact() == Some(0) {
            return Self::exact(0);
        }
        if let Some(c) = rhs.as_exact() {
            return self.mul_const(c);
        }
        if let Some(c) = self.as_exact() {
            return rhs.mul_const(c);
        }
        match (self.lo, self.hi, rhs.lo, rhs.hi) {
            (Some(a0), Some(a1), Some(b0), Some(b1)) => {
                let p0 = a0.checked_mul(b0);
                let p1 = a0.checked_mul(b1);
                let p2 = a1.checked_mul(b0);
                let p3 = a1.checked_mul(b1);
                if let (Some(v0), Some(v1), Some(v2), Some(v3)) = (p0, p1, p2, p3) {
                    let lo = v0.min(v1).min(v2).min(v3);
                    let hi = v0.max(v1).max(v2).max(v3);
                    return Self::range(lo, hi);
                }
                Self::TOP
            }
            _ => {
                // Non-negative * non-negative is at least a_lo * b_lo >= 0.
                if self.lo.is_some_and(|a| a >= 0) && rhs.lo.is_some_and(|b| b >= 0) {
                    let lo = self
                        .lo
                        .zip(rhs.lo)
                        .and_then(|(a, b)| a.checked_mul(b))
                        .unwrap_or(0);
                    return Self::at_least(lo);
                }
                Self::TOP
            }
        }
    }

    #[must_use]
    pub fn mul_const(self, c: i128) -> Self {
        if c == 0 {
            return Self::exact(0);
        }
        if c > 0 {
            Self {
                lo: self.lo.and_then(|a| a.checked_mul(c)),
                hi: self.hi.and_then(|b| b.checked_mul(c)),
            }
        } else {
            Self {
                lo: self.hi.and_then(|b| b.checked_mul(c)),
                hi: self.lo.and_then(|a| a.checked_mul(c)),
            }
        }
    }

    /// Truncating integer division `self / rhs` (assuming `rhs != 0`).
    #[must_use]
    pub fn div_trunc(self, rhs: Self) -> Self {
        if let (Some(a), Some(b)) = (self.as_exact(), rhs.as_exact())
            && b != 0
            && let Some(q) = a.checked_div(b)
        {
            return Self::exact(q);
        }
        if let Some(b_lo) = rhs.lo
            && b_lo >= 1
        {
            let lo = match self.lo {
                Some(a_lo) if a_lo <= 0 => Some(a_lo / b_lo),
                Some(a_lo) => Some(rhs.hi.map_or(0, |b_hi| a_lo / b_hi)),
                None => None,
            };
            let hi = match self.hi {
                Some(a_hi) if a_hi >= 0 => Some(a_hi / b_lo),
                Some(a_hi) => Some(rhs.hi.map_or(0, |b_hi| a_hi / b_hi)),
                None => None,
            };
            return Self { lo, hi };
        }
        if let Some(b_hi) = rhs.hi
            && b_hi <= -1
        {
            let neg_rhs = rhs.neg();
            return self.div_trunc(neg_rhs).neg();
        }
        Self::TOP
    }

    /// Truncating remainder `self % rhs` (sign follows `self`, assuming `rhs != 0`).
    #[must_use]
    pub fn rem_trunc(self, rhs: Self) -> Self {
        if let (Some(a), Some(b)) = (self.as_exact(), rhs.as_exact())
            && b != 0
            && let Some(r) = a.checked_rem(b)
        {
            return Self::exact(r);
        }
        let max_mag = match (rhs.lo, rhs.hi) {
            (Some(b0), Some(b1)) => b0
                .checked_abs()
                .zip(b1.checked_abs())
                .map(|(m0, m1)| m0.max(m1))
                .and_then(|m| m.checked_sub(1)),
            _ => None,
        };
        if self.lo.is_some_and(|a| a >= 0) {
            let hi = match (max_mag, self.hi) {
                (Some(m), Some(a_hi)) => Some(m.min(a_hi)),
                (Some(m), None) | (None, Some(m)) => Some(m),
                (None, None) => None,
            };
            return Self { lo: Some(0), hi };
        }
        if let Some(m) = max_mag {
            if self.hi.is_some_and(|a| a <= 0) {
                return Self::range(-m, 0);
            }
            return Self::range(-m, m);
        }
        Self::TOP
    }

    /// Formats this interval in concise programmer notation (e.g. `0..=10`, `>= 0`, `<= 5`).
    #[must_use]
    pub fn display_for(self, name: &str) -> Option<String> {
        match (self.lo, self.hi) {
            (Some(a), Some(b)) if a == b => Some(format!("{name} == {a}")),
            (Some(a), Some(b)) => Some(format!("{name} in {a}..={b}")),
            (Some(a), None) => Some(format!("{name} >= {a}")),
            (None, Some(b)) => Some(format!("{name} <= {b}")),
            (None, None) => None,
        }
    }
}

/// Compares lower bounds where `None` is `-∞`.
const fn lt_lo(a: Option<i128>, b: Option<i128>) -> bool {
    match (a, b) {
        (None, Some(_)) => true,
        (Some(x), Some(y)) => x < y,
        _ => false,
    }
}

/// Compares upper bounds where `None` is `+∞`.
const fn gt_hi(a: Option<i128>, b: Option<i128>) -> bool {
    match (a, b) {
        (None, Some(_)) => true,
        (Some(x), Some(y)) => x > y,
        _ => false,
    }
}
