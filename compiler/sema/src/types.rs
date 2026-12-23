//! Type representations and integer widening rules for M1.

use denim_syntax::ast::ParamMode;

/// Identifier of a user-defined struct within a module.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct StructId(pub usize);

/// Identifier of a user-defined enum within a module.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct EnumId(pub usize);

/// Identifier of a user-defined `distinct` type within a module.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct DistinctId(pub usize);

/// Identifier of a user-defined `concept` within a module.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ConceptId(pub usize);

/// Identifier of a generic type parameter within a module.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct TypeParamId(pub usize);

/// A single concept bound on a type parameter (`[T: Key]`, `[T: Ordered]`, `[T: Int]`, `[T: Stepper]`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ConceptBound {
    Key,
    Ordered,
    Int,
    User(ConceptId),
}

/// Owner of a method (`struct`, `enum`, `distinct` type, or core-defined built-in).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TypeOwner {
    Struct(StructId),
    Enum(EnumId),
    Distinct(DistinctId),
    BuiltinString,
    BuiltinBytes,
    BuiltinInt(IntKind),
}

/// Identifier of a function or method within a module.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct FnId(pub usize);

/// Identifier of a top-level constant within a module.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ConstId(pub usize);

/// Identifier of a top-level mutable global (`Atomic`/`Lock`) within a module.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct GlobalId(pub usize);

/// Identifier of a local variable or parameter within a function.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct LocalId(pub usize);

/// All integer types supported in M1.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IntKind {
    Int,
    I8,
    I16,
    I32,
    I64,
    U8,
    U16,
    U32,
    U64,
    W8,
    W16,
    W32,
    W64,
    // The C types whose size or sign differs between targets (`c_int` and `c_uint` are
    // `i32`/`u32`). `c_char` is one byte read as `0..=255` everywhere; for the others,
    // portable code is proved for the smallest size and a value may be as wide as the largest.
    CChar,
    CLong,
    CULong,
    CSize,
    CSSize,
}

/// Width mode for `int` in a package (`spec/types.md`, `spec/checks.md`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub enum IntWidth {
    /// Default portable mode: `int` is 32 or 64 bits (`2^31 - 1 <= MaxInt <= 2^63 - 1`).
    #[default]
    Portable32Or64,
    /// `targets = ["64-bit"]`: `int` is pinned at 64 bits (`MaxInt == 2^63 - 1`).
    Pin64,
}

impl IntKind {
    /// All trapping (non-wrapping) integer types in fixed order.
    pub const TRAPPING: [Self; 9] = [
        Self::Int,
        Self::I8,
        Self::I16,
        Self::I32,
        Self::I64,
        Self::U8,
        Self::U16,
        Self::U32,
        Self::U64,
    ];

    /// Parses a built-in integer type name.
    #[must_use]
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "int" => Some(Self::Int),
            "i8" => Some(Self::I8),
            "i16" => Some(Self::I16),
            "i32" | "c_int" => Some(Self::I32),
            "i64" => Some(Self::I64),
            "u8" => Some(Self::U8),
            "u16" => Some(Self::U16),
            "u32" | "c_uint" => Some(Self::U32),
            "u64" => Some(Self::U64),
            "w8" => Some(Self::W8),
            "w16" => Some(Self::W16),
            "w32" => Some(Self::W32),
            "w64" => Some(Self::W64),
            "c_char" => Some(Self::CChar),
            "c_long" => Some(Self::CLong),
            "c_ulong" => Some(Self::CULong),
            "c_size" => Some(Self::CSize),
            "c_ssize" => Some(Self::CSSize),
            _ => None,
        }
    }

    /// Returns the source name of this integer type.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Int => "int",
            Self::I8 => "i8",
            Self::I16 => "i16",
            Self::I32 => "i32",
            Self::I64 => "i64",
            Self::U8 => "u8",
            Self::U16 => "u16",
            Self::U32 => "u32",
            Self::U64 => "u64",
            Self::W8 => "w8",
            Self::W16 => "w16",
            Self::W32 => "w32",
            Self::W64 => "w64",
            Self::CChar => "c_char",
            Self::CLong => "c_long",
            Self::CULong => "c_ulong",
            Self::CSize => "c_size",
            Self::CSSize => "c_ssize",
        }
    }

    #[must_use]
    pub const fn to_tag(self) -> u8 {
        self as u8
    }

    #[must_use]
    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            0 => Some(Self::Int),
            1 => Some(Self::I8),
            2 => Some(Self::I16),
            3 => Some(Self::I32),
            4 => Some(Self::I64),
            5 => Some(Self::U8),
            6 => Some(Self::U16),
            7 => Some(Self::U32),
            8 => Some(Self::U64),
            9 => Some(Self::W8),
            10 => Some(Self::W16),
            11 => Some(Self::W32),
            12 => Some(Self::W64),
            13 => Some(Self::CChar),
            14 => Some(Self::CLong),
            15 => Some(Self::CULong),
            16 => Some(Self::CSize),
            17 => Some(Self::CSSize),
            _ => None,
        }
    }

    #[must_use]
    pub const fn is_signed(self) -> bool {
        matches!(
            self,
            Self::Int | Self::I8 | Self::I16 | Self::I32 | Self::I64 | Self::CLong | Self::CSSize
        )
    }

    #[must_use]
    pub const fn is_unsigned(self) -> bool {
        matches!(
            self,
            Self::U8 | Self::U16 | Self::U32 | Self::U64 | Self::CChar | Self::CULong | Self::CSize
        )
    }

    /// A C type whose size or sign differs between targets. They carry values to and
    /// from C and have no arithmetic of their own.
    #[must_use]
    pub const fn is_c_type(self) -> bool {
        matches!(
            self,
            Self::CChar | Self::CLong | Self::CULong | Self::CSize | Self::CSSize
        )
    }

    #[must_use]
    pub const fn is_wrapping(self) -> bool {
        matches!(self, Self::W8 | Self::W16 | Self::W32 | Self::W64)
    }

    /// Returns whether `self` automatically widens into `dst` without any value change
    /// (widening happens automatically only where no value can change;
    /// unsigned values of the same or smaller size mix into wrapping types automatically).
    #[must_use]
    pub const fn can_widen_to(self, dst: Self) -> bool {
        if matches!(
            (self, dst),
            (Self::Int, Self::Int)
                | (Self::I8, Self::I8)
                | (Self::I16, Self::I16)
                | (Self::I32, Self::I32)
                | (Self::I64, Self::I64)
                | (Self::U8, Self::U8)
                | (Self::U16, Self::U16)
                | (Self::U32, Self::U32)
                | (Self::U64, Self::U64)
                | (Self::W8, Self::W8)
                | (Self::W16, Self::W16)
                | (Self::W32, Self::W32)
                | (Self::W64, Self::W64)
                | (Self::CChar, Self::CChar)
                | (Self::CLong, Self::CLong)
                | (Self::CULong, Self::CULong)
                | (Self::CSize, Self::CSize)
                | (Self::CSSize, Self::CSSize)
        ) {
            return true;
        }

        matches!(
            (self, dst),
            // Signed -> larger signed (`int` is guaranteed >= 32 bits and <= 64 bits)
            (Self::I8, Self::I16 | Self::I32 | Self::I64 | Self::Int)
                | (Self::I16, Self::I32 | Self::I64 | Self::Int)
                | (Self::I32, Self::I64 | Self::Int)
                | (Self::Int, Self::I64)
                // Unsigned -> larger unsigned
                | (Self::U8, Self::U16 | Self::U32 | Self::U64)
                | (Self::U16, Self::U32 | Self::U64)
                | (Self::U32, Self::U64)
                // Unsigned -> signed that can hold every value on all >=32-bit targets
                | (Self::U8, Self::I16 | Self::I32 | Self::I64 | Self::Int)
                | (Self::U16, Self::I32 | Self::I64 | Self::Int)
                | (Self::U32, Self::I64)
                // Unsigned -> wrapping of same or larger width
                | (Self::U8, Self::W8 | Self::W16 | Self::W32 | Self::W64)
                | (Self::U16, Self::W16 | Self::W32 | Self::W64)
                | (Self::U32, Self::W32 | Self::W64)
                | (Self::U64, Self::W64)
                // C types whose size differs: only where no target can change a value.
                | (Self::I8 | Self::I16 | Self::I32 | Self::U8 | Self::U16, Self::CLong | Self::CSSize)
                | (Self::U8 | Self::U16 | Self::U32, Self::CULong | Self::CSize)
                // `c_char` widens as `u8` does, and into `u8`.
                | (
                    Self::CChar,
                    Self::U8
                        | Self::U16
                        | Self::U32
                        | Self::U64
                        | Self::I16
                        | Self::I32
                        | Self::I64
                        | Self::Int
                        | Self::W8
                        | Self::W16
                        | Self::W32
                        | Self::W64
                        | Self::CLong
                        | Self::CSSize
                        | Self::CULong
                        | Self::CSize
                )
                | (Self::CLong | Self::CSSize, Self::I64)
                | (Self::CULong | Self::CSize, Self::U64)
                // Wrapping -> larger wrapping
                | (Self::W8, Self::W16 | Self::W32 | Self::W64)
                | (Self::W16, Self::W32 | Self::W64)
                | (Self::W32, Self::W64)
        )
    }

    /// Returns the common integer type if one of `a` or `b` widens losslessly to the other.
    #[must_use]
    pub const fn common_widened(a: Self, b: Self) -> Option<Self> {
        if a.can_widen_to(b) {
            Some(b)
        } else if b.can_widen_to(a) {
            Some(a)
        } else {
            None
        }
    }

    /// Minimum guaranteed bit width of this integer type (`int` is guaranteed >= 32 bits).
    #[must_use]
    pub const fn bit_width(self) -> u32 {
        match self {
            Self::I8 | Self::U8 | Self::W8 | Self::CChar => 8,
            Self::I16 | Self::U16 | Self::W16 => 16,
            Self::I32
            | Self::U32
            | Self::W32
            | Self::Int
            | Self::CLong
            | Self::CULong
            | Self::CSize
            | Self::CSSize => 32,
            Self::I64 | Self::U64 | Self::W64 => 64,
        }
    }

    /// Minimum value representable on all supported targets (`int` assumes 32 bits).
    #[must_use]
    pub const fn min_value(self) -> i128 {
        match self {
            Self::I8 => i8::MIN as i128,
            Self::I16 => i16::MIN as i128,
            Self::I32 | Self::Int | Self::CLong | Self::CSSize => i32::MIN as i128,
            Self::I64 => i64::MIN as i128,
            Self::CChar
            | Self::CULong
            | Self::CSize
            | Self::U8
            | Self::U16
            | Self::U32
            | Self::U64
            | Self::W8
            | Self::W16
            | Self::W32
            | Self::W64 => 0,
        }
    }

    /// Maximum value representable on all supported targets (`int` assumes 32 bits).
    #[must_use]
    pub const fn max_value(self) -> i128 {
        match self {
            Self::I8 => i8::MAX as i128,
            Self::I16 => i16::MAX as i128,
            Self::I32 | Self::Int | Self::CLong | Self::CSSize => i32::MAX as i128,
            Self::I64 => i64::MAX as i128,
            Self::CULong | Self::CSize => u32::MAX as i128,
            Self::U8 | Self::W8 | Self::CChar => u8::MAX as i128,
            Self::U16 | Self::W16 => u16::MAX as i128,
            Self::U32 | Self::W32 => u32::MAX as i128,
            Self::U64 | Self::W64 => u64::MAX as i128,
        }
    }

    /// Widest minimum value this type may hold across 32-bit and 64-bit targets (`int` may be 64-bit).
    #[must_use]
    pub const fn possible_min_value(self) -> i128 {
        match self {
            Self::Int | Self::CLong | Self::CSSize => i64::MIN as i128,
            other => other.min_value(),
        }
    }

    /// Widest maximum value this type may hold across 32-bit and 64-bit targets (`int` may be 64-bit).
    #[must_use]
    pub const fn possible_max_value(self) -> i128 {
        match self {
            Self::Int | Self::CLong | Self::CSSize => i64::MAX as i128,
            Self::CULong | Self::CSize => u64::MAX as i128,
            other => other.max_value(),
        }
    }

    /// Whether converting `self` to `dst` requires a runtime range check on some 32-bit or 64-bit target.
    #[must_use]
    pub const fn needs_runtime_conv_check(self, dst: Self) -> bool {
        if matches!(
            (self, dst),
            (Self::Int, Self::Int)
                | (Self::I8, Self::I8)
                | (Self::I16, Self::I16)
                | (Self::I32, Self::I32)
                | (Self::I64, Self::I64)
                | (Self::U8, Self::U8)
                | (Self::U16, Self::U16)
                | (Self::U32, Self::U32)
                | (Self::U64, Self::U64)
                | (Self::W8, Self::W8)
                | (Self::W16, Self::W16)
                | (Self::W32, Self::W32)
                | (Self::W64, Self::W64)
                | (Self::CChar, Self::CChar)
                | (Self::CLong, Self::CLong)
                | (Self::CULong, Self::CULong)
                | (Self::CSize, Self::CSize)
                | (Self::CSSize, Self::CSSize)
        ) || dst.is_wrapping()
        {
            return false;
        }
        self.possible_min_value() < dst.min_value() || self.possible_max_value() > dst.max_value()
    }

    /// Returns whether `val` lies within this type's portable `[min_value, max_value]` range.
    #[must_use]
    pub const fn fits_i128(self, val: i128) -> bool {
        val >= self.min_value() && val <= self.max_value()
    }

    /// Wraps `val` modulo `2^bit_width` for wrapping types (`w8`..`w64`).
    #[must_use]
    pub const fn wrap_value(self, val: i128) -> i128 {
        match self.bit_width() {
            8 => (val as u8) as i128,
            16 => (val as u16) as i128,
            32 => (val as u32) as i128,
            _ => (val as u64) as i128,
        }
    }

    /// Returns whether a non-negative literal value fits in this integer type.
    /// `int` is only guaranteed to be 32 bits, so literals above `2^31 - 1` require `i64`.
    #[must_use]
    pub const fn fits_non_negative(self, value: u128) -> bool {
        match self {
            Self::I8 => value <= i8::MAX as u128,
            Self::I16 => value <= i16::MAX as u128,
            Self::I32 | Self::Int | Self::CLong | Self::CSSize => value <= i32::MAX as u128,
            Self::I64 => value <= i64::MAX as u128,
            Self::CULong | Self::CSize => value <= u32::MAX as u128,
            Self::U8 | Self::W8 | Self::CChar => value <= u8::MAX as u128,
            Self::U16 | Self::W16 => value <= u16::MAX as u128,
            Self::U32 | Self::W32 => value <= u32::MAX as u128,
            Self::U64 | Self::W64 => value <= u64::MAX as u128,
        }
    }

    /// Returns whether `-mag` (for `mag > 0`) fits in this integer type.
    #[must_use]
    pub const fn fits_negative(self, mag: u128) -> bool {
        match self {
            Self::I8 => mag <= (i8::MIN.unsigned_abs() as u128),
            Self::I16 => mag <= (i16::MIN.unsigned_abs() as u128),
            Self::I32 | Self::Int | Self::CLong | Self::CSSize => {
                mag <= (i32::MIN.unsigned_abs() as u128)
            }
            Self::I64 => mag <= (i64::MIN.unsigned_abs() as u128),
            Self::U8
            | Self::U16
            | Self::U32
            | Self::U64
            | Self::W8
            | Self::W16
            | Self::W32
            | Self::W64
            | Self::CChar
            | Self::CULong
            | Self::CSize => false,
        }
    }

    /// Human-readable range string for diagnostics.
    #[must_use]
    pub const fn range_desc(self) -> &'static str {
        match self {
            Self::I8 => "-128..=127",
            Self::I16 => "-32768..=32767",
            Self::I32 | Self::Int | Self::CLong | Self::CSSize => "-2147483648..=2147483647",
            Self::CULong | Self::CSize => "0..=4294967295",
            Self::I64 => "-9223372036854775808..=9223372036854775807",
            Self::U8 | Self::W8 | Self::CChar => "0..=255",
            Self::U16 | Self::W16 => "0..=65535",
            Self::U32 | Self::W32 => "0..=4294967295",
            Self::U64 | Self::W64 => "0..=18446744073709551615",
        }
    }

    /// Bit width of this integer type under `width` (`int` is 64 in `Pin64`, 32 otherwise).
    #[must_use]
    pub const fn bit_width_for(self, width: IntWidth) -> u32 {
        match (self, width) {
            (Self::Int, IntWidth::Pin64) => 64,
            _ => self.bit_width(),
        }
    }

    /// Minimum guaranteed representable value under `width`.
    #[must_use]
    pub const fn min_value_for(self, width: IntWidth) -> i128 {
        match (self, width) {
            (Self::Int, IntWidth::Pin64) => i64::MIN as i128,
            _ => self.min_value(),
        }
    }

    /// Maximum guaranteed representable value under `width`.
    #[must_use]
    pub const fn max_value_for(self, width: IntWidth) -> i128 {
        match (self, width) {
            (Self::Int, IntWidth::Pin64) => i64::MAX as i128,
            _ => self.max_value(),
        }
    }

    /// Returns whether `val` lies within `[min_value_for(width), max_value_for(width)]`.
    #[must_use]
    pub const fn fits_i128_for(self, val: i128, width: IntWidth) -> bool {
        val >= self.min_value_for(width) && val <= self.max_value_for(width)
    }

    /// Returns whether a non-negative literal fits under `width`.
    #[must_use]
    pub const fn fits_non_negative_for(self, value: u128, width: IntWidth) -> bool {
        match (self, width) {
            (Self::Int, IntWidth::Pin64) => value <= i64::MAX as u128,
            _ => self.fits_non_negative(value),
        }
    }

    /// Returns whether `-mag` (for `mag > 0`) fits under `width`.
    #[must_use]
    pub const fn fits_negative_for(self, mag: u128, width: IntWidth) -> bool {
        match (self, width) {
            (Self::Int, IntWidth::Pin64) => mag <= (i64::MIN.unsigned_abs() as u128),
            _ => self.fits_negative(mag),
        }
    }

    /// Human-readable range string for diagnostics under `width`.
    #[must_use]
    pub const fn range_desc_for(self, width: IntWidth) -> &'static str {
        match (self, width) {
            (Self::Int, IntWidth::Pin64) => "-9223372036854775808..=9223372036854775807",
            _ => self.range_desc(),
        }
    }
}

/// Floating-point scalar types (`f32`, `f64`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FloatKind {
    F32,
    F64,
}

impl FloatKind {
    /// Parses a built-in float type name.
    #[must_use]
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "f32" => Some(Self::F32),
            "f64" => Some(Self::F64),
            _ => None,
        }
    }

    /// Returns the source name of this float type.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::F32 => "f32",
            Self::F64 => "f64",
        }
    }

    /// Returns the matching unsigned integer type for `to_bits`/`from_bits`.
    #[must_use]
    pub const fn bits_int_kind(self) -> IntKind {
        match self {
            Self::F32 => IntKind::U32,
            Self::F64 => IntKind::U64,
        }
    }

    /// Canonical quiet NaN bit pattern.
    #[must_use]
    pub const fn nan_bits(self) -> u64 {
        match self {
            Self::F32 => 0x7fc0_0000,
            Self::F64 => 0x7ff8_0000_0000_0000,
        }
    }

    /// Positive infinity bit pattern.
    #[must_use]
    pub const fn inf_bits(self) -> u64 {
        match self {
            Self::F32 => 0x7f80_0000,
            Self::F64 => 0x7ff0_0000_0000_0000,
        }
    }

    /// Sign-bit mask for negating a float bit pattern.
    #[must_use]
    pub const fn sign_bit(self) -> u64 {
        match self {
            Self::F32 => 1u64 << 31,
            Self::F64 => 1u64 << 63,
        }
    }

    /// Parses a decimal float literal string directly into this type's IEEE bits.
    /// Returns `None` if the literal overflows this float type (becomes infinite).
    #[must_use]
    pub fn parse_literal(self, raw: &str, neg: bool) -> Option<u64> {
        let bits = match self {
            Self::F32 => {
                let v: f32 = raw.parse().ok()?;
                if !v.is_finite() {
                    return None;
                }
                u64::from(v.to_bits())
            }
            Self::F64 => {
                let v: f64 = raw.parse().ok()?;
                if !v.is_finite() {
                    return None;
                }
                v.to_bits()
            }
        };
        Some(if neg { bits ^ self.sign_bit() } else { bits })
    }
}

/// One parameter in a resolved `fn(...)` type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FnParamType {
    pub mode: ParamMode,
    pub ty: Type,
}

/// Built-in capability kinds (no `Out` kind).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CapKind {
    Fs,
    Net,
    Proc,
    Vars,
    Clock,
    Random,
    Alloc,
}

impl CapKind {
    #[must_use]
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "Fs" => Some(Self::Fs),
            "Net" => Some(Self::Net),
            "Proc" => Some(Self::Proc),
            "Vars" => Some(Self::Vars),
            "Clock" => Some(Self::Clock),
            "Random" => Some(Self::Random),
            "Alloc" => Some(Self::Alloc),
            _ => None,
        }
    }

    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Fs => "Fs",
            Self::Net => "Net",
            Self::Proc => "Proc",
            Self::Vars => "Vars",
            Self::Clock => "Clock",
            Self::Random => "Random",
            Self::Alloc => "Alloc",
        }
    }

    #[must_use]
    pub const fn field_name(self) -> &'static str {
        match self {
            Self::Fs => "fs",
            Self::Net => "net",
            Self::Proc => "proc",
            Self::Vars => "vars",
            Self::Clock => "clock",
            Self::Random => "random",
            Self::Alloc => "alloc",
        }
    }
}

/// Compiler-internal intrinsics callable only inside built-in `std/` packages.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum StdIntrinsic {
    IoStdout,
    IoStderr,
    IoStdin,
    StreamWrite,
    StreamRead,
    StreamClose,
    StreamIsTty,
    OsArgs,
    OsCwd,
    OsVar,
    OsVars,
    OsEuid,
    OsExit,
    TargetOs,
    FsExists,
    FsIsDir,
    FsStat,
    FsRead,
    FsWrite,
    FsOpen,
    FsCreate,
    FsOpenAppend,
    FsDir,
    FsDirNext,
    FsDirClose,
    FsMkdir,
    FsRemove,
    FsRename,
    FsLink,
    FsReadLink,
    FsSetMode,
    FsSetLen,
    FsRealPath,
    FsTempDir,
    FsMakeTempDir,
    ProcRun,
    ProcStatus,
    SimDiskNew,
    SimDiskAdd,
    SimDiskFs,
    MemHeap,
    MemArenaNew,
    MemArenaAlloc,
    MemArenaReset,
    MemFixedNew,
    MemFixedAlloc,
    MemFixedReset,
    MemLimitNew,
    MemLimitAlloc,
    MemLimitUsed,
    AllocNone,
    AllocFrom,
    AllocThrough,
    BytesToStr,
    ListCap,
    FmtWriterWriteStr,
    FmtWriterWriteBytes,
    FmtWriterWriteByte,
    BytesIntoStr,
    FloatSqrt,
    FloatAbs,
    FloatFloor,
    FloatCeil,
    FloatTrunc,
    FloatRound,
    FloatIsNan,
    FloatIsFinite,
    FloatToBits,
    FloatFromBits,
    FloatCheckedInt,
    FloatTotalLt,
    IntToFloat,
    FloatToFloat,
    FloatInIntRange,
    FloatToInt,
    ParseF64,
}

impl StdIntrinsic {
    #[must_use]
    pub const fn is_pure_int_op(self) -> bool {
        matches!(
            self,
            Self::FloatSqrt
                | Self::FloatAbs
                | Self::FloatFloor
                | Self::FloatCeil
                | Self::FloatTrunc
                | Self::FloatRound
                | Self::FloatIsNan
                | Self::FloatIsFinite
                | Self::FloatToBits
                | Self::FloatFromBits
                | Self::FloatCheckedInt
                | Self::FloatTotalLt
                | Self::IntToFloat
                | Self::FloatToFloat
                | Self::FloatInIntRange
                | Self::FloatToInt
                | Self::ParseF64
        )
    }

    #[must_use]
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "__rt_io_stdout" => Some(Self::IoStdout),
            "__rt_io_stderr" => Some(Self::IoStderr),
            "__rt_io_stdin" => Some(Self::IoStdin),
            "__rt_stream_write" => Some(Self::StreamWrite),
            "__rt_stream_read" => Some(Self::StreamRead),
            "__rt_stream_close" => Some(Self::StreamClose),
            "__rt_stream_is_tty" => Some(Self::StreamIsTty),
            "__rt_os_args" => Some(Self::OsArgs),
            "__rt_os_cwd" => Some(Self::OsCwd),
            "__rt_os_var" => Some(Self::OsVar),
            "__rt_os_vars" => Some(Self::OsVars),
            "__rt_os_euid" => Some(Self::OsEuid),
            "__rt_os_exit" => Some(Self::OsExit),
            "__rt_fs_exists" => Some(Self::FsExists),
            "__rt_fs_is_dir" => Some(Self::FsIsDir),
            "__rt_fs_stat" => Some(Self::FsStat),
            "__rt_fs_read" => Some(Self::FsRead),
            "__rt_fs_write" => Some(Self::FsWrite),
            "__rt_fs_open" => Some(Self::FsOpen),
            "__rt_fs_create" => Some(Self::FsCreate),
            "__rt_fs_open_append" => Some(Self::FsOpenAppend),
            "__rt_fs_dir" => Some(Self::FsDir),
            "__rt_fs_dir_next" => Some(Self::FsDirNext),
            "__rt_fs_dir_close" => Some(Self::FsDirClose),
            "__rt_fs_mkdir" => Some(Self::FsMkdir),
            "__rt_fs_remove" => Some(Self::FsRemove),
            "__rt_fs_rename" => Some(Self::FsRename),
            "__rt_fs_link" => Some(Self::FsLink),
            "__rt_fs_read_link" => Some(Self::FsReadLink),
            "__rt_fs_set_mode" => Some(Self::FsSetMode),
            "__rt_fs_set_len" => Some(Self::FsSetLen),
            "__rt_fs_real_path" => Some(Self::FsRealPath),
            "__rt_fs_temp_dir" => Some(Self::FsTempDir),
            "__rt_fs_make_temp_dir" => Some(Self::FsMakeTempDir),
            "__rt_proc_run" => Some(Self::ProcRun),
            "__rt_proc_status" => Some(Self::ProcStatus),
            "__rt_sim_disk_new" => Some(Self::SimDiskNew),
            "__rt_sim_disk_add" => Some(Self::SimDiskAdd),
            "__rt_sim_disk_fs" => Some(Self::SimDiskFs),
            "__rt_mem_heap" => Some(Self::MemHeap),
            "__rt_mem_arena_new" => Some(Self::MemArenaNew),
            "__rt_mem_arena_alloc" => Some(Self::MemArenaAlloc),
            "__rt_mem_arena_reset" => Some(Self::MemArenaReset),
            "__rt_mem_fixed_new" => Some(Self::MemFixedNew),
            "__rt_mem_fixed_alloc" => Some(Self::MemFixedAlloc),
            "__rt_mem_fixed_reset" => Some(Self::MemFixedReset),
            "__rt_mem_limit_new" => Some(Self::MemLimitNew),
            "__rt_mem_limit_alloc" => Some(Self::MemLimitAlloc),
            "__rt_mem_limit_used" => Some(Self::MemLimitUsed),
            "__rt_alloc_none" => Some(Self::AllocNone),
            "__rt_alloc_from" => Some(Self::AllocFrom),
            "__rt_alloc_through" => Some(Self::AllocThrough),
            "__rt_bytes_to_str" => Some(Self::BytesToStr),
            "__rt_list_cap" => Some(Self::ListCap),
            "__rt_fmt_writer_write_str" => Some(Self::FmtWriterWriteStr),
            "__rt_fmt_writer_write_bytes" => Some(Self::FmtWriterWriteBytes),
            "__rt_fmt_writer_write_byte" => Some(Self::FmtWriterWriteByte),
            "__rt_bytes_into_str" => Some(Self::BytesIntoStr),
            "__rt_parse_f64" => Some(Self::ParseF64),
            _ => None,
        }
    }
}

/// Resolved types in M1/M2/M3/M4/M5.
#[derive(Debug, Clone)]
pub enum Type {
    Int(IntKind),
    Float(FloatKind),
    Bool,
    String,
    Void,
    /// Diverging type produced by `panic(...)` and diverging blocks; coerces to any type.
    Never,
    Array {
        len: usize,
        elem: Box<Type>,
    },
    View(Box<Type>),
    /// Read-only borrowed pointer to one value (`Ptr[T]`).
    Ptr(Box<Type>),
    /// Exclusive mutable borrowed pointer to one value (`MutPtr[T]`).
    MutPtr(Box<Type>),
    /// Unchecked read-only raw pointer (`RawPtr[T]`, `const T*` in C).
    RawPtr(Box<Type>),
    /// Unchecked mutable raw pointer (`RawMutPtr[T]`, `T*` in C).
    RawMutPtr(Box<Type>),
    /// Growable owned heap list (`[..]T`).
    List(Box<Type>),
    /// ARC-managed shared reference (`ref T`).
    Ref(Box<Type>),
    /// Non-owning weak reference (`weak T`).
    Weak(Box<Type>),
    /// Thread-safe atomic cell (`Atomic[T]`).
    Atomic(Box<Type>),
    /// Thread-safe mutex cell (`Lock[T]`).
    Lock(Box<Type>),
    /// Function or closure type (`fn(T1, mut T2) -> R` or `mut fn(...) -> R`).
    Fn {
        is_mut: bool,
        params: Vec<FnParamType>,
        ret: Box<Type>,
    },
    Struct(StructId),
    Enum(EnumId),
    /// Distinct user type (`type Name = distinct T [rule]`).
    Distinct(DistinctId),
    /// Transparent type alias (`type Name = T [rule]`): equal to `target`,
    /// but keeps the source alias name for diagnostics.
    Alias {
        name: String,
        target: Box<Type>,
    },
    Option(Box<Type>),
    Result {
        ok: Box<Type>,
        err: Box<Type>,
    },
    /// Built-in capability handle (`Fs`, `Net`, `Proc`, `Vars`, `Clock`, `Random`, `Alloc`).
    Cap(CapKind),
    /// Generic type parameter (`T` inside a generic struct, enum, or function).
    TypeParam {
        id: TypeParamId,
        name: String,
        /// True only when bounded by `Int` (all trapping integers copy freely).
        is_copy: bool,
    },
    /// Poison type emitted after an error to prevent cascading diagnostics.
    Error,
}

impl PartialEq for Type {
    fn eq(&self, other: &Self) -> bool {
        let other = other.peel_alias();
        match self.peel_alias() {
            Self::Int(a) => matches!(other, Self::Int(b) if a == b),
            Self::Float(a) => matches!(other, Self::Float(b) if a == b),
            Self::Bool => matches!(other, Self::Bool),
            Self::String => matches!(other, Self::String),
            Self::Void => matches!(other, Self::Void),
            Self::Never => matches!(other, Self::Never),
            Self::Array { len: l1, elem: e1 } => {
                matches!(other, Self::Array { len: l2, elem: e2 } if l1 == l2 && e1 == e2)
            }
            Self::View(a) => matches!(other, Self::View(b) if a == b),
            Self::Ptr(a) => matches!(other, Self::Ptr(b) if a == b),
            Self::MutPtr(a) => matches!(other, Self::MutPtr(b) if a == b),
            Self::RawPtr(a) => matches!(other, Self::RawPtr(b) if a == b),
            Self::RawMutPtr(a) => matches!(other, Self::RawMutPtr(b) if a == b),
            Self::List(a) => matches!(other, Self::List(b) if a == b),
            Self::Ref(a) => matches!(other, Self::Ref(b) if a == b),
            Self::Weak(a) => matches!(other, Self::Weak(b) if a == b),
            Self::Atomic(a) => matches!(other, Self::Atomic(b) if a == b),
            Self::Lock(a) => matches!(other, Self::Lock(b) if a == b),
            Self::Fn {
                is_mut: m1,
                params: p1,
                ret: r1,
            } => matches!(
                other,
                Self::Fn {
                    is_mut: m2,
                    params: p2,
                    ret: r2,
                } if m1 == m2 && p1 == p2 && r1 == r2
            ),
            Self::Struct(a) => matches!(other, Self::Struct(b) if a == b),
            Self::Enum(a) => matches!(other, Self::Enum(b) if a == b),
            Self::Distinct(a) => matches!(other, Self::Distinct(b) if a == b),
            Self::Alias { .. } => unreachable!("peel_alias strips outer Alias"),
            Self::Option(a) => matches!(other, Self::Option(b) if a == b),
            Self::Result { ok: o1, err: e1 } => {
                matches!(other, Self::Result { ok: o2, err: e2 } if o1 == o2 && e1 == e2)
            }
            Self::Cap(a) => matches!(other, Self::Cap(b) if a == b),
            Self::TypeParam { id: a, .. } => {
                matches!(other, Self::TypeParam { id: b, .. } if a == b)
            }
            Self::Error => matches!(other, Self::Error),
        }
    }
}

impl Eq for Type {}

impl Type {
    /// Strips any outer transparent `Type::Alias` wrappers.
    #[must_use]
    pub fn peel_alias(&self) -> &Self {
        let mut cur = self;
        while let Self::Alias { target, .. } = cur {
            cur = target;
        }
        cur
    }

    #[must_use]
    pub fn is_error(&self) -> bool {
        matches!(self.peel_alias(), Self::Error)
    }

    #[must_use]
    pub fn is_never(&self) -> bool {
        matches!(self.peel_alias(), Self::Never)
    }

    #[must_use]
    pub fn is_capability(&self) -> bool {
        matches!(self.peel_alias(), Self::Cap(_))
    }

    #[must_use]
    pub fn is_printable(&self) -> bool {
        matches!(
            self.peel_alias(),
            Self::Int(_) | Self::Float(_) | Self::Bool | Self::String
        )
    }

    #[must_use]
    pub fn as_int(&self) -> Option<IntKind> {
        match self.peel_alias() {
            Self::Int(k) => Some(*k),
            _ => None,
        }
    }

    #[must_use]
    pub fn as_float(&self) -> Option<FloatKind> {
        match self.peel_alias() {
            Self::Float(k) => Some(*k),
            _ => None,
        }
    }

    #[must_use]
    pub fn is_float(&self) -> bool {
        self.as_float().is_some()
    }

    /// Returns `Some((inner, is_mut))` if `self` is `Ptr[T]` or `MutPtr[T]`.
    #[must_use]
    pub fn ptr_inner(&self) -> Option<(&Self, bool)> {
        match self.peel_alias() {
            Self::Ptr(inner) => Some((inner, false)),
            Self::MutPtr(inner) => Some((inner, true)),
            _ => None,
        }
    }

    #[must_use]
    pub fn is_ptr(&self) -> bool {
        self.ptr_inner().is_some()
    }

    #[must_use]
    pub fn is_mut_ptr(&self) -> bool {
        matches!(self.peel_alias(), Self::MutPtr(_))
    }

    /// Returns `Some((inner, is_mut))` if `self` is `RawPtr[T]` or `RawMutPtr[T]`.
    #[must_use]
    pub fn raw_ptr_inner(&self) -> Option<(&Self, bool)> {
        match self.peel_alias() {
            Self::RawPtr(inner) => Some((inner, false)),
            Self::RawMutPtr(inner) => Some((inner, true)),
            _ => None,
        }
    }

    #[must_use]
    pub fn is_raw_ptr(&self) -> bool {
        self.raw_ptr_inner().is_some()
    }

    #[must_use]
    pub fn is_raw_mut_ptr(&self) -> bool {
        matches!(self.peel_alias(), Self::RawMutPtr(_))
    }

    /// Returns `true` if `self` is or contains any `Type::TypeParam`.
    #[must_use]
    pub fn contains_type_param(&self) -> bool {
        match self.peel_alias() {
            Self::TypeParam { .. } => true,
            Self::Array { elem, .. }
            | Self::View(elem)
            | Self::Ptr(elem)
            | Self::MutPtr(elem)
            | Self::RawPtr(elem)
            | Self::RawMutPtr(elem)
            | Self::List(elem)
            | Self::Ref(elem)
            | Self::Weak(elem)
            | Self::Atomic(elem)
            | Self::Lock(elem)
            | Self::Option(elem) => elem.contains_type_param(),
            Self::Result { ok, err } => ok.contains_type_param() || err.contains_type_param(),
            Self::Fn { params, ret, .. } => {
                params.iter().any(|p| p.ty.contains_type_param()) || ret.contains_type_param()
            }
            _ => false,
        }
    }

    /// Formats this type using struct, enum, distinct, and alias names.
    #[must_use]
    pub fn display(
        &self,
        struct_names: &[String],
        enum_names: &[String],
        distinct_names: &[String],
    ) -> String {
        match self {
            Self::Int(k) => k.name().to_string(),
            Self::Float(k) => k.name().to_string(),
            Self::Bool => "bool".to_string(),
            Self::String => "string".to_string(),
            Self::Void => "void".to_string(),
            Self::Never => "never".to_string(),
            Self::Array { len, elem } => {
                format!(
                    "[{len}]{}",
                    elem.display(struct_names, enum_names, distinct_names)
                )
            }
            Self::View(elem) => format!(
                "[]{}",
                elem.display(struct_names, enum_names, distinct_names)
            ),
            Self::Ptr(inner) => format!(
                "Ptr[{}]",
                inner.display(struct_names, enum_names, distinct_names)
            ),
            Self::MutPtr(inner) => format!(
                "MutPtr[{}]",
                inner.display(struct_names, enum_names, distinct_names)
            ),
            Self::RawPtr(inner) => format!(
                "RawPtr[{}]",
                inner.display(struct_names, enum_names, distinct_names)
            ),
            Self::RawMutPtr(inner) => format!(
                "RawMutPtr[{}]",
                inner.display(struct_names, enum_names, distinct_names)
            ),
            Self::List(elem) => format!(
                "[..]{}",
                elem.display(struct_names, enum_names, distinct_names)
            ),
            Self::Ref(inner) => format!(
                "ref {}",
                inner.display(struct_names, enum_names, distinct_names)
            ),
            Self::Weak(inner) => format!(
                "weak {}",
                inner.display(struct_names, enum_names, distinct_names)
            ),
            Self::Atomic(inner) => format!(
                "Atomic[{}]",
                inner.display(struct_names, enum_names, distinct_names)
            ),
            Self::Lock(inner) => format!(
                "Lock[{}]",
                inner.display(struct_names, enum_names, distinct_names)
            ),
            Self::Fn {
                is_mut,
                params,
                ret,
            } => {
                let fn_prefix = if *is_mut { "mut fn" } else { "fn" };
                let ps: Vec<String> = params
                    .iter()
                    .map(|p| {
                        let prefix = match p.mode {
                            ParamMode::Read => "",
                            ParamMode::Mut => "mut ",
                            ParamMode::Own => "own ",
                        };
                        format!(
                            "{prefix}{}",
                            p.ty.display(struct_names, enum_names, distinct_names)
                        )
                    })
                    .collect();
                if matches!(ret.peel_alias(), Self::Void) {
                    format!("{fn_prefix}({})", ps.join(", "))
                } else {
                    format!(
                        "{fn_prefix}({}) -> {}",
                        ps.join(", "),
                        ret.display(struct_names, enum_names, distinct_names)
                    )
                }
            }
            Self::Struct(id) => struct_names
                .get(id.0)
                .cloned()
                .unwrap_or_else(|| format!("<struct #{}>", id.0)),
            Self::Enum(id) => enum_names
                .get(id.0)
                .cloned()
                .unwrap_or_else(|| format!("<enum #{}>", id.0)),
            Self::Distinct(id) => distinct_names
                .get(id.0)
                .cloned()
                .unwrap_or_else(|| format!("<distinct #{}>", id.0)),
            Self::Alias { name, .. } => name.clone(),
            Self::Option(inner) => format!(
                "Option[{}]",
                inner.display(struct_names, enum_names, distinct_names)
            ),
            Self::Result { ok, err } => format!(
                "Result[{}, {}]",
                ok.display(struct_names, enum_names, distinct_names),
                err.display(struct_names, enum_names, distinct_names)
            ),
            Self::Cap(kind) => kind.name().to_string(),
            Self::TypeParam { name, .. } => name.clone(),
            Self::Error => "<error>".to_string(),
        }
    }
}
