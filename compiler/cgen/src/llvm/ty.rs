//! How a C type of the tree is written in IR when a value of it fits in a register.

use denim_sema::{FloatKind, IntKind};

use crate::c_ast::CType;

/// The type of an IR register.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum IrTy {
    I1,
    I8,
    I16,
    I32,
    I64,
    Float,
    Double,
    Ptr,
}

impl IrTy {
    pub(super) const fn text(self) -> &'static str {
        match self {
            Self::I1 => "i1",
            Self::I8 => "i8",
            Self::I16 => "i16",
            Self::I32 => "i32",
            Self::I64 => "i64",
            Self::Float => "float",
            Self::Double => "double",
            Self::Ptr => "ptr",
        }
    }

    /// The type a value has in memory: C stores a `bool` in a byte.
    pub(super) const fn stored(self) -> &'static str {
        match self {
            Self::I1 => "i8",
            _ => self.text(),
        }
    }

    pub(super) const fn bytes(self) -> u64 {
        match self {
            Self::I1 | Self::I8 => 1,
            Self::I16 => 2,
            Self::I32 | Self::Float => 4,
            Self::I64 | Self::Double | Self::Ptr => 8,
        }
    }

    pub(super) const fn bits(self) -> u32 {
        match self {
            Self::I1 => 1,
            Self::I8 => 8,
            Self::I16 => 16,
            Self::I32 | Self::Float => 32,
            Self::I64 | Self::Double | Self::Ptr => 64,
        }
    }

    pub(super) const fn is_int(self) -> bool {
        matches!(
            self,
            Self::I1 | Self::I8 | Self::I16 | Self::I32 | Self::I64
        )
    }

    pub(super) const fn is_float(self) -> bool {
        matches!(self, Self::Float | Self::Double)
    }

    pub(super) const fn int(bits: u32) -> Self {
        match bits {
            1 => Self::I1,
            8 => Self::I8,
            16 => Self::I16,
            32 => Self::I32,
            _ => Self::I64,
        }
    }
}

/// How wide `kind` is on the machine the compiler runs on, which is the only one this backend
/// builds for. The companion's `_Static_assert`s check what depends on it.
pub(super) fn int_bits(kind: IntKind) -> u32 {
    match kind {
        IntKind::Int | IntKind::CSize | IntKind::CSSize => 64,
        IntKind::CLong | IntKind::CULong => {
            if cfg!(windows) {
                32
            } else {
                64
            }
        }
        IntKind::CChar => 8,
        other => other.bit_width(),
    }
}

/// Whether C treats a value of `kind` as signed. `char` differs between targets.
pub(super) fn int_signed(kind: IntKind) -> bool {
    match kind {
        IntKind::CChar => !cfg!(all(target_arch = "aarch64", not(target_vendor = "apple"))),
        IntKind::CLong | IntKind::CSSize => true,
        IntKind::CULong | IntKind::CSize => false,
        other => other.is_signed(),
    }
}

/// The name of the runtime's typedef of a function pointer, the one named type that is not a
/// struct.
const FMT_CALLBACK: &str = "denim_rt_fmt_cb_fn";

/// The register type of `ty`, or `None` for a struct, union or array, which stays in memory.
pub(super) fn scalar(ty: &CType) -> Option<IrTy> {
    Some(match ty {
        CType::Bool => IrTy::I1,
        CType::CInt => IrTy::I32,
        CType::Int(kind) => IrTy::int(int_bits(*kind)),
        CType::Float(FloatKind::F32) => IrTy::Float,
        CType::Float(FloatKind::F64) => IrTy::Double,
        CType::Size | CType::UIntPtr => IrTy::I64,
        CType::Named(name) if name == "uintptr_t" => IrTy::I64,
        CType::ConstCharPtr
        | CType::CharPtrPtr
        | CType::VoidPtr
        | CType::DropFnPtr
        | CType::FnPtr { .. }
        | CType::Ptr(_)
        | CType::ConstPtr(_) => IrTy::Ptr,
        CType::Named(name) if name == FMT_CALLBACK => IrTy::Ptr,
        CType::Void | CType::Named(_) | CType::Unnamed(_) | CType::Array { .. } => return None,
    })
}

pub(super) fn signed(ty: &CType) -> bool {
    match ty {
        CType::CInt => true,
        CType::Int(kind) => int_signed(*kind),
        _ => false,
    }
}

/// The attribute that says who widens a small integer passed to or from C.
pub(super) fn extension(ty: &CType) -> &'static str {
    match scalar(ty) {
        Some(IrTy::I1 | IrTy::I8 | IrTy::I16) if signed(ty) => "signext ",
        Some(IrTy::I1 | IrTy::I8 | IrTy::I16) => "zeroext ",
        _ => "",
    }
}

/// The width and signedness that C compares `a` and `b` in: both are promoted to at least
/// `int`, then to the wider one, and to unsigned when that side is at least as wide.
pub(super) fn common_int(a: &CType, b: &CType) -> (u32, bool) {
    let promoted = |ty: &CType| {
        let bits = scalar(ty).map_or(32, IrTy::bits);
        if bits < 32 {
            (32, true)
        } else {
            (bits, signed(ty))
        }
    };
    let (a_bits, a_signed) = promoted(a);
    let (b_bits, b_signed) = promoted(b);
    if a_signed == b_signed {
        return (a_bits.max(b_bits), a_signed);
    }
    let (signed_bits, unsigned_bits) = if a_signed {
        (a_bits, b_bits)
    } else {
        (b_bits, a_bits)
    };
    if unsigned_bits >= signed_bits {
        (unsigned_bits, false)
    } else {
        (signed_bits, true)
    }
}
