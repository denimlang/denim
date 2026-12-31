//! Human-readable formatting for MIR check facts, operands, and places.

use super::stmt::{CheckFact, Operand, Place, PlaceBase, Projection};
use super::types::MirFn;

impl CheckFact {
    /// Formats this fact in readable form (e.g. `0 <= i && i < len`, `b != 0`).
    #[must_use]
    pub fn describe(&self, f: &MirFn) -> String {
        match self {
            Self::ArithNoOverflow { op, kind, lhs, rhs } => format!(
                "{} {} {} in {}",
                fmt_operand(f, lhs),
                op.as_str(),
                fmt_operand(f, rhs),
                kind.name()
            ),
            Self::NegNoOverflow { kind, operand } => {
                format!("-{} in {}", fmt_operand(f, operand), kind.name())
            }
            Self::DivNoOverflow { kind, lhs, rhs } => format!(
                "{} / {} in {}",
                fmt_operand(f, lhs),
                fmt_operand(f, rhs),
                kind.name()
            ),
            Self::ShlNoOverflow { kind, lhs, rhs } => format!(
                "{} << {} in {}",
                fmt_operand(f, lhs),
                fmt_operand(f, rhs),
                kind.name()
            ),
            Self::NonZero { divisor, .. } => format!("{} != 0", fmt_operand(f, divisor)),
            Self::ShiftInRange { kind, shift } => {
                format!("0 <= {} < {}", fmt_operand(f, shift), kind.bit_width())
            }
            Self::InBounds { index, len } => {
                let i = fmt_operand(f, index);
                format!("0 <= {i} && {i} < {}", fmt_operand(f, len))
            }
            Self::SliceInBounds {
                start,
                end,
                len,
                inclusive,
            } => {
                let s = fmt_operand(f, start);
                let e = fmt_operand(f, end);
                let l = fmt_operand(f, len);
                if *inclusive {
                    format!("0 <= {s} && {s} <= {e} && {e} < {l}")
                } else {
                    format!("0 <= {s} && {s} <= {e} && {e} <= {l}")
                }
            }
            Self::InIntRange { value, to, .. } => {
                format!("{} in {}", fmt_operand(f, value), to.name())
            }
            Self::Panic { .. } => "unreachable (panic)".to_string(),
            Self::StackDepth { .. } => "stack depth".to_string(),
            Self::Assert { cond, is_test, .. } => {
                if *is_test {
                    format!("test assert({})", fmt_operand(f, cond))
                } else {
                    format!("assert({})", fmt_operand(f, cond))
                }
            }
            Self::DisjointRanges {
                a_start,
                a_end,
                a_incl,
                b_start,
                b_end,
                b_incl,
            } => {
                if let Some((lhs, rhs)) = self.as_point_pair() {
                    format!("{} != {}", fmt_operand(f, lhs), fmt_operand(f, rhs))
                } else {
                    let op_a = if *a_incl { "..=" } else { ".." };
                    let op_b = if *b_incl { "..=" } else { ".." };
                    format!(
                        "{}{op_a}{} disjoint from {}{op_b}{}",
                        fmt_operand(f, a_start),
                        fmt_operand(f, a_end),
                        fmt_operand(f, b_start),
                        fmt_operand(f, b_end)
                    )
                }
            }
        }
    }
}

fn fmt_operand(f: &MirFn, op: &Operand) -> String {
    match op {
        Operand::Copy(p) | Operand::Move(p) => fmt_place(f, p),
        Operand::ConstInt(v, _) => v.to_string(),
        Operand::ConstIntLimit { is_max, .. } => {
            if *is_max { "int.MAX" } else { "int.MIN" }.to_string()
        }
        Operand::ConstBool(b) => b.to_string(),
        Operand::ConstString(s) => format!("{s:?}"),
        Operand::ConstRef(cid) => format!("const#{}", cid.0),
        Operand::AddrOf(p) => format!("&{}", fmt_place(f, p)),
        Operand::FnRef(fid) => format!("fn#{}", fid.0),
    }
}

fn fmt_place(f: &MirFn, p: &Place) -> String {
    let mut s = match p.base {
        PlaceBase::Local(id) => f.locals[id.0].name.clone(),
        PlaceBase::Deref(id) => format!("*{}", f.locals[id.0].name),
        PlaceBase::Global(gid) => format!("global#{}", gid.0),
    };
    for proj in &p.projections {
        match proj {
            Projection::Field { field_idx, .. } => {
                s.push_str(&format!(".{field_idx}"));
            }
            Projection::Index { index, .. } => {
                s.push_str(&format!("[{}]", fmt_operand(f, index)));
            }
            Projection::RefDeref { .. } | Projection::PtrDeref { .. } => {
                s.push_str(".*");
            }
        }
    }
    s
}
