//! Type representations and integer widening rules for M1.

use proto_syntax::ast::ParamMode;

/// Identifier of a user-defined struct within a module.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct StructId(pub usize);

/// Identifier of a user-defined enum within a module.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct EnumId(pub usize);

/// Owner of an `impl` method (`struct` or `enum`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TypeOwner {
    Struct(StructId),
    Enum(EnumId),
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
}

impl IntKind {
    /// Parses a built-in integer type name.
    #[must_use]
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "int" => Some(Self::Int),
            "i8" => Some(Self::I8),
            "i16" => Some(Self::I16),
            "i32" => Some(Self::I32),
            "i64" => Some(Self::I64),
            "u8" => Some(Self::U8),
            "u16" => Some(Self::U16),
            "u32" => Some(Self::U32),
            "u64" => Some(Self::U64),
            "w8" => Some(Self::W8),
            "w16" => Some(Self::W16),
            "w32" => Some(Self::W32),
            "w64" => Some(Self::W64),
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
        }
    }

    #[must_use]
    pub const fn is_signed(self) -> bool {
        matches!(
            self,
            Self::Int | Self::I8 | Self::I16 | Self::I32 | Self::I64
        )
    }

    #[must_use]
    pub const fn is_unsigned(self) -> bool {
        matches!(self, Self::U8 | Self::U16 | Self::U32 | Self::U64)
    }

    #[must_use]
    pub const fn is_wrapping(self) -> bool {
        matches!(self, Self::W8 | Self::W16 | Self::W32 | Self::W64)
    }

    /// Returns whether `self` automatically widens into `dst` without any value change
    /// (principles.md §6: widening happens automatically only where no value can change;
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
            Self::I8 | Self::U8 | Self::W8 => 8,
            Self::I16 | Self::U16 | Self::W16 => 16,
            Self::I32 | Self::U32 | Self::W32 | Self::Int => 32,
            Self::I64 | Self::U64 | Self::W64 => 64,
        }
    }

    /// Minimum value representable on all supported targets (`int` assumes 32 bits).
    #[must_use]
    pub const fn min_value(self) -> i128 {
        match self {
            Self::I8 => i8::MIN as i128,
            Self::I16 => i16::MIN as i128,
            Self::I32 | Self::Int => i32::MIN as i128,
            Self::I64 => i64::MIN as i128,
            Self::U8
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
            Self::I32 | Self::Int => i32::MAX as i128,
            Self::I64 => i64::MAX as i128,
            Self::U8 | Self::W8 => u8::MAX as i128,
            Self::U16 | Self::W16 => u16::MAX as i128,
            Self::U32 | Self::W32 => u32::MAX as i128,
            Self::U64 | Self::W64 => u64::MAX as i128,
        }
    }

    /// Widest minimum value this type may hold across 32-bit and 64-bit targets (`int` may be 64-bit).
    #[must_use]
    pub const fn possible_min_value(self) -> i128 {
        match self {
            Self::Int => i64::MIN as i128,
            other => other.min_value(),
        }
    }

    /// Widest maximum value this type may hold across 32-bit and 64-bit targets (`int` may be 64-bit).
    #[must_use]
    pub const fn possible_max_value(self) -> i128 {
        match self {
            Self::Int => i64::MAX as i128,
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
            Self::I32 | Self::Int => value <= i32::MAX as u128,
            Self::I64 => value <= i64::MAX as u128,
            Self::U8 | Self::W8 => value <= u8::MAX as u128,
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
            Self::I32 | Self::Int => mag <= (i32::MIN.unsigned_abs() as u128),
            Self::I64 => mag <= (i64::MIN.unsigned_abs() as u128),
            Self::U8
            | Self::U16
            | Self::U32
            | Self::U64
            | Self::W8
            | Self::W16
            | Self::W32
            | Self::W64 => false,
        }
    }

    /// Human-readable range string for diagnostics.
    #[must_use]
    pub const fn range_desc(self) -> &'static str {
        match self {
            Self::I8 => "-128..=127",
            Self::I16 => "-32768..=32767",
            Self::I32 | Self::Int => "-2147483648..=2147483647",
            Self::I64 => "-9223372036854775808..=9223372036854775807",
            Self::U8 | Self::W8 => "0..=255",
            Self::U16 | Self::W16 => "0..=65535",
            Self::U32 | Self::W32 => "0..=4294967295",
            Self::U64 | Self::W64 => "0..=18446744073709551615",
        }
    }
}

/// One parameter in a resolved `fn(...)` type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FnParamType {
    pub mode: ParamMode,
    pub ty: Type,
}

/// Built-in capability kinds (`CAP-04`, `CAP-05`; no `Out` kind).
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
    OsArgs,
    OsVar,
    FsRead,
    FsWrite,
    FakeDiskAdd,
    FakeDiskFs,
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
}

impl StdIntrinsic {
    #[must_use]
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "__rt_io_stdout" => Some(Self::IoStdout),
            "__rt_io_stderr" => Some(Self::IoStderr),
            "__rt_io_stdin" => Some(Self::IoStdin),
            "__rt_stream_write" => Some(Self::StreamWrite),
            "__rt_stream_read" => Some(Self::StreamRead),
            "__rt_stream_close" => Some(Self::StreamClose),
            "__rt_os_args" => Some(Self::OsArgs),
            "__rt_os_var" => Some(Self::OsVar),
            "__rt_fs_read" => Some(Self::FsRead),
            "__rt_fs_write" => Some(Self::FsWrite),
            "__rt_fake_disk_add" => Some(Self::FakeDiskAdd),
            "__rt_fake_disk_fs" => Some(Self::FakeDiskFs),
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
            _ => None,
        }
    }
}

/// Resolved types in M1/M2/M3/M4.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Type {
    Int(IntKind),
    Bool,
    String,
    Void,
    /// Diverging type produced by `panic(...)` and diverging blocks; coerces to any type.
    Never,
    Array { len: usize, elem: Box<Type> },
    View(Box<Type>),
    /// Growable owned heap list (`[..]T`, `TYP-10`).
    List(Box<Type>),
    /// ARC-managed shared reference (`ref T`, `TYP-19`).
    Ref(Box<Type>),
    /// Non-owning weak reference (`weak T`, `TYP-19`).
    Weak(Box<Type>),
    /// Thread-safe atomic cell (`Atomic[T]`, `STM-13`).
    Atomic(Box<Type>),
    /// Thread-safe mutex cell (`Lock[T]`, `STM-13` / `TYP-19`).
    Lock(Box<Type>),
    /// Function or closure type (`fn(T1, mut T2) -> R` or `mut fn(...) -> R`, `EXP-14`).
    Fn {
        is_mut: bool,
        params: Vec<FnParamType>,
        ret: Box<Type>,
    },
    Struct(StructId),
    Enum(EnumId),
    Option(Box<Type>),
    Result { ok: Box<Type>, err: Box<Type> },
    /// Built-in capability handle (`Fs`, `Net`, `Proc`, `Vars`, `Clock`, `Random`, `Alloc`).
    Cap(CapKind),
    /// Poison type emitted after an error to prevent cascading diagnostics.
    Error,
}

impl Type {
    #[must_use]
    pub const fn is_error(&self) -> bool {
        matches!(self, Self::Error)
    }

    #[must_use]
    pub const fn is_never(&self) -> bool {
        matches!(self, Self::Never)
    }

    #[must_use]
    pub const fn is_capability(&self) -> bool {
        matches!(self, Self::Cap(_))
    }

    #[must_use]
    pub const fn is_printable(&self) -> bool {
        matches!(self, Self::Int(_) | Self::Bool | Self::String)
    }

    #[must_use]
    pub const fn as_int(&self) -> Option<IntKind> {
        match self {
            Self::Int(k) => Some(*k),
            _ => None,
        }
    }

    /// Formats this type using struct and enum names.
    #[must_use]
    pub fn display(&self, struct_names: &[String], enum_names: &[String]) -> String {
        match self {
            Self::Int(k) => k.name().to_string(),
            Self::Bool => "bool".to_string(),
            Self::String => "string".to_string(),
            Self::Void => "void".to_string(),
            Self::Never => "never".to_string(),
            Self::Array { len, elem } => {
                format!("[{len}]{}", elem.display(struct_names, enum_names))
            }
            Self::View(elem) => format!("[]{}", elem.display(struct_names, enum_names)),
            Self::List(elem) => format!("[..]{}", elem.display(struct_names, enum_names)),
            Self::Ref(inner) => format!("ref {}", inner.display(struct_names, enum_names)),
            Self::Weak(inner) => format!("weak {}", inner.display(struct_names, enum_names)),
            Self::Atomic(inner) => format!("Atomic[{}]", inner.display(struct_names, enum_names)),
            Self::Lock(inner) => format!("Lock[{}]", inner.display(struct_names, enum_names)),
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
                        format!("{prefix}{}", p.ty.display(struct_names, enum_names))
                    })
                    .collect();
                if matches!(ret.as_ref(), Self::Void) {
                    format!("{fn_prefix}({})", ps.join(", "))
                } else {
                    format!(
                        "{fn_prefix}({}) -> {}",
                        ps.join(", "),
                        ret.display(struct_names, enum_names)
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
            Self::Option(inner) => format!("Option[{}]", inner.display(struct_names, enum_names)),
            Self::Result { ok, err } => format!(
                "Result[{}, {}]",
                ok.display(struct_names, enum_names),
                err.display(struct_names, enum_names)
            ),
            Self::Cap(kind) => kind.name().to_string(),
            Self::Error => "<error>".to_string(),
        }
    }
}
