//! Embedded built-in standard library packages (`lang/std/<pkg>/`, M4a).

use crate::types::{CapKind, StdIntrinsic, Type};

/// A compiler-provided value member on a built-in `std.<pkg>` package
/// (such as `mem.heap` and `mem.none`), shared by sema, completion, hover
/// and go-to-definition.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StdValueIntrinsic {
    pub pkg: StdPkg,
    pub name: &'static str,
    pub kind: StdIntrinsic,
    pub cap: CapKind,
    pub doc: &'static str,
}

impl StdValueIntrinsic {
    /// All compiler-provided value members on built-in `std.<pkg>` packages.
    pub const ALL: &'static [Self] = &[
        Self {
            pkg: StdPkg::Mem,
            name: "heap",
            kind: StdIntrinsic::MemHeap,
            cap: CapKind::Alloc,
            doc: "The global heap allocator.",
        },
        Self {
            pkg: StdPkg::Mem,
            name: "none",
            kind: StdIntrinsic::AllocNone,
            cap: CapKind::Alloc,
            doc: "Disallows heap allocation inside a `with Alloc = mem.none` block.",
        },
    ];

    /// Looks up a std value intrinsic by its HIR intrinsic kind.
    #[must_use]
    pub fn from_kind(kind: StdIntrinsic) -> Option<&'static Self> {
        Self::ALL.iter().find(|intr| intr.kind == kind)
    }

    /// Semantic type of this value intrinsic.
    #[must_use]
    pub const fn ty(self) -> Type {
        Type::Cap(self.cap)
    }

    /// Display name of this value intrinsic's type.
    #[must_use]
    pub const fn type_name(self) -> &'static str {
        self.cap.name()
    }
}

/// A built-in `std.<pkg>` package bundled with the compiler.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum StdPkg {
    Core,
    Io,
    Os,
    Fs,
    Proc,
    Sim,
    Mem,
    Utf8,
    Strings,
    Path,
    Rand,
    Fmt,
    Math,
    Args,
}

impl StdPkg {
    /// All built-in standard library packages in fixed order.
    pub const ALL: [Self; 14] = [
        Self::Core,
        Self::Io,
        Self::Os,
        Self::Fs,
        Self::Proc,
        Self::Sim,
        Self::Mem,
        Self::Utf8,
        Self::Strings,
        Self::Path,
        Self::Rand,
        Self::Fmt,
        Self::Math,
        Self::Args,
    ];

    /// Looks up a built-in `std.<name>` package by its short name.
    #[must_use]
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "io" => Some(Self::Io),
            "os" => Some(Self::Os),
            "fs" => Some(Self::Fs),
            "proc" => Some(Self::Proc),
            "sim" => Some(Self::Sim),
            "mem" => Some(Self::Mem),
            "utf8" => Some(Self::Utf8),
            "strings" => Some(Self::Strings),
            "path" => Some(Self::Path),
            "rand" => Some(Self::Rand),
            "fmt" => Some(Self::Fmt),
            "math" => Some(Self::Math),
            "args" => Some(Self::Args),
            _ => None,
        }
    }

    /// Short package name used in qualified paths (`io`, `os`, `fs`, `sim`, `mem`, `utf8`, `strings`, `path`).
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Core => "core",
            Self::Io => "io",
            Self::Os => "os",
            Self::Fs => "fs",
            Self::Proc => "proc",
            Self::Sim => "sim",
            Self::Mem => "mem",
            Self::Utf8 => "utf8",
            Self::Strings => "strings",
            Self::Path => "path",
            Self::Rand => "rand",
            Self::Fmt => "fmt",
            Self::Math => "math",
            Self::Args => "args",
        }
    }

    /// C symbol namespace prefix (`std_core`, `std_io`, `std_os`, `std_fs`, `std_sim`, `std_mem`, ...).
    #[must_use]
    pub const fn c_prefix(self) -> &'static str {
        match self {
            Self::Core => "std_core",
            Self::Io => "std_io",
            Self::Os => "std_os",
            Self::Fs => "std_fs",
            Self::Proc => "std_proc",
            Self::Sim => "std_sim",
            Self::Mem => "std_mem",
            Self::Utf8 => "std_utf8",
            Self::Strings => "std_strings",
            Self::Path => "std_path",
            Self::Rand => "std_rand",
            Self::Fmt => "std_fmt",
            Self::Math => "std_math",
            Self::Args => "std_args",
        }
    }

    /// Display file path for diagnostics and traps (`std/<pkg>/<pkg>.den`).
    #[must_use]
    pub const fn file_name(self) -> &'static str {
        match self {
            Self::Core => "std/core/core.den",
            Self::Io => "std/io/io.den",
            Self::Os => "std/os/os.den",
            Self::Fs => "std/fs/fs.den",
            Self::Proc => "std/proc/proc.den",
            Self::Sim => "std/sim/sim.den",
            Self::Mem => "std/mem/mem.den",
            Self::Utf8 => "std/utf8/utf8.den",
            Self::Strings => "std/strings/strings.den",
            Self::Path => "std/path/path.den",
            Self::Rand => "std/rand/rand.den",
            Self::Fmt => "std/fmt/fmt.den",
            Self::Math => "std/math/math.den",
            Self::Args => "std/args/args.den",
        }
    }

    /// Embedded `.den` source from `lang/std/<pkg>/<pkg>.den`.
    #[must_use]
    pub const fn source(self) -> &'static str {
        match self {
            Self::Core => include_str!("../../../std/core/core.den"),
            Self::Io => include_str!("../../../std/io/io.den"),
            Self::Os => include_str!("../../../std/os/os.den"),
            Self::Fs => include_str!("../../../std/fs/fs.den"),
            Self::Proc => include_str!("../../../std/proc/proc.den"),
            Self::Sim => include_str!("../../../std/sim/sim.den"),
            Self::Mem => include_str!("../../../std/mem/mem.den"),
            Self::Utf8 => include_str!("../../../std/utf8/utf8.den"),
            Self::Strings => include_str!("../../../std/strings/strings.den"),
            Self::Path => include_str!("../../../std/path/path.den"),
            Self::Rand => include_str!("../../../std/rand/rand.den"),
            Self::Fmt => include_str!("../../../std/fmt/fmt.den"),
            Self::Math => include_str!("../../../std/math/math.den"),
            Self::Args => include_str!("../../../std/args/args.den"),
        }
    }

    /// Embedded `(file_name, source)` pairs for this package on the host target,
    /// including any per-target files (`_macos`, `_linux`, `_windows`).
    #[must_use]
    pub const fn sources(self) -> &'static [(&'static str, &'static str)] {
        match self {
            Self::Core => &[(
                "std/core/core.den",
                include_str!("../../../std/core/core.den"),
            )],
            Self::Io => &[("std/io/io.den", include_str!("../../../std/io/io.den"))],
            Self::Os => &[("std/os/os.den", include_str!("../../../std/os/os.den"))],
            Self::Fs => &[("std/fs/fs.den", include_str!("../../../std/fs/fs.den"))],
            Self::Proc => &[(
                "std/proc/proc.den",
                include_str!("../../../std/proc/proc.den"),
            )],
            Self::Sim => &[("std/sim/sim.den", include_str!("../../../std/sim/sim.den"))],
            Self::Mem => &[("std/mem/mem.den", include_str!("../../../std/mem/mem.den"))],
            Self::Utf8 => &[(
                "std/utf8/utf8.den",
                include_str!("../../../std/utf8/utf8.den"),
            )],
            Self::Strings => &[(
                "std/strings/strings.den",
                include_str!("../../../std/strings/strings.den"),
            )],
            Self::Path => &[(
                "std/path/path.den",
                include_str!("../../../std/path/path.den"),
            )],
            Self::Rand => &[(
                "std/rand/rand.den",
                include_str!("../../../std/rand/rand.den"),
            )],
            Self::Fmt => &[("std/fmt/fmt.den", include_str!("../../../std/fmt/fmt.den"))],
            Self::Math => &[(
                "std/math/math.den",
                include_str!("../../../std/math/math.den"),
            )],
            Self::Args => &[(
                "std/args/args.den",
                include_str!("../../../std/args/args.den"),
            )],
        }
    }

    /// Compiler-provided value intrinsics exposed on `std.<pkg>` (e.g. `mem.heap`, `mem.none`).
    pub fn value_intrinsics(self) -> impl Iterator<Item = &'static StdValueIntrinsic> {
        StdValueIntrinsic::ALL
            .iter()
            .filter(move |intr| intr.pkg == self)
    }

    /// Looks up a compiler-provided value intrinsic by member name on this package.
    #[must_use]
    pub fn find_value_intrinsic(self, name: &str) -> Option<&'static StdValueIntrinsic> {
        StdValueIntrinsic::ALL
            .iter()
            .find(|intr| intr.pkg == self && intr.name == name)
    }
}
