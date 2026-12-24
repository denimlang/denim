//! Shared MIR visitors for places, operands, rvalues, check facts, and terminators.

use super::stmt::{
    CheckFact, MirPrintPart, Operand, Place, PlaceBase, Projection, Rvalue, Terminator,
};
use super::types::MirLocalId;

impl Place {
    /// Visits every local referenced by this place (its base local/deref and any index operands).
    pub fn visit_locals(&self, f: &mut impl FnMut(MirLocalId)) {
        if let PlaceBase::Local(id) | PlaceBase::Deref(id) = self.base {
            f(id);
        }
        for proj in &self.projections {
            if let Projection::Index { index, .. } = proj {
                index.visit_locals(f);
            }
        }
    }
}

impl Operand {
    /// Visits every local referenced by this operand.
    pub fn visit_locals(&self, f: &mut impl FnMut(MirLocalId)) {
        if let Self::Copy(p) | Self::Move(p) | Self::AddrOf(p) = self {
            p.visit_locals(f);
        }
    }
}

impl Rvalue {
    /// Visits every `Place` directly referenced by this rvalue (outside `Operand` fields).
    pub fn visit_places(&self, mut f: impl FnMut(&Place)) {
        match self {
            Self::ArrayToView { place, .. }
            | Self::ListToView { place, .. }
            | Self::Len { place, .. }
            | Self::ReadTag(place)
            | Self::ReadPayload { place, .. }
            | Self::AddrOfPayload { place, .. }
            | Self::ViewAddrOf { place, .. }
            | Self::Slice { place, .. }
            | Self::ListPop { place, .. }
            | Self::ListTryPush { place, .. }
            | Self::ListTryInsert { place, .. }
            | Self::ListTryReserve { place, .. }
            | Self::ListClone { place, .. }
            | Self::ListTryClone { place, .. }
            | Self::ValueClone { place, .. }
            | Self::ValueTryClone { place, .. }
            | Self::CloneIn { place, .. }
            | Self::TryCloneIn { place, .. }
            | Self::RefClone { place, .. }
            | Self::RefGet { place, .. }
            | Self::RefMakeMut { place, .. }
            | Self::RefTryMakeMut { place, .. }
            | Self::WeakNew { place, .. }
            | Self::WeakUpgrade { place, .. }
            | Self::WeakClone { place, .. }
            | Self::AtomicLoad { place, .. }
            | Self::AtomicAdd { place, .. }
            | Self::AtomicCompareExchange { place, .. }
            | Self::LockGet { place, .. }
            | Self::LockReplace { place, .. }
            | Self::Replace { place, .. }
            | Self::ReadString(place) => f(place),
            Self::Use(_)
            | Self::Binary { .. }
            | Self::Unary { .. }
            | Self::Widen { .. }
            | Self::Convert { .. }
            | Self::IntFits { .. }
            | Self::ArrayZero { .. }
            | Self::ArrayLit { .. }
            | Self::ListZero { .. }
            | Self::ListLit { .. }
            | Self::StructLit { .. }
            | Self::EnumLit { .. }
            | Self::OptionNone
            | Self::OptionSome(_)
            | Self::ResultOk(_)
            | Self::ResultErr(_)
            | Self::RefNew { .. }
            | Self::RefTryNew { .. }
            | Self::RefSame { .. }
            | Self::PtrSame { .. }
            | Self::AtomicNew { .. }
            | Self::LockNew { .. }
            | Self::MakeClosure { .. }
            | Self::Format { .. }
            | Self::ConstFloat { .. }
            | Self::StdIntrinsic { .. }
            | Self::SizeOf(_)
            | Self::AlignOf(_)
            | Self::RawRead { .. }
            | Self::RawSlice { .. }
            | Self::PtrCast { .. } => {}
        }
    }

    /// Visits every local referenced by this rvalue (through both its places and operands).
    pub fn visit_locals(&self, f: &mut impl FnMut(MirLocalId)) {
        self.visit_operands(|op| op.visit_locals(f));
        self.visit_places(|p| p.visit_locals(f));
    }
}

impl CheckFact {
    /// Visits every local referenced by this check fact.
    /// When `include_assert_message` is true, also visits operands printed in `Assert` messages.
    pub fn visit_locals(&self, include_assert_message: bool, f: &mut impl FnMut(MirLocalId)) {
        for op in self.operands() {
            op.visit_locals(f);
        }
        match self {
            Self::Panic { parts } => {
                for p in parts {
                    if let MirPrintPart::Value { operand, .. } = p {
                        operand.visit_locals(f);
                    }
                }
            }
            Self::Assert { message, .. } if include_assert_message => {
                for p in message {
                    if let MirPrintPart::Value { operand, .. } = p {
                        operand.visit_locals(f);
                    }
                }
            }
            _ => {}
        }
    }
}

impl Terminator {
    /// Visits every local read by this block terminator.
    pub fn visit_locals(&self, f: &mut impl FnMut(MirLocalId)) {
        match self {
            Self::Branch { cond, .. } => cond.visit_locals(f),
            Self::Return(Some(op)) => op.visit_locals(f),
            Self::Goto(_) | Self::Return(None) | Self::Unreachable => {}
        }
    }
}
