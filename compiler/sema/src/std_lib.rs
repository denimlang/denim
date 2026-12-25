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

/// C that the standard library binds for itself on one target: a facts file, and the
/// headers and libraries behind it. A program that calls none of it gets no shim.
#[derive(Debug, Clone, Copy)]
pub struct StdCLib {
    /// The std package whose code calls these functions.
    pub pkg: StdPkg,
    /// The C package name in shim symbols and file names.
    pub name: &'static str,
    pub headers: &'static [&'static str],
    pub libs: &'static [&'static str],
    pub file_name: &'static str,
    pub facts: &'static str,
    /// C written into the shim file before the shims, for what an `extern fn` cannot say.
    pub prelude: &'static str,
}

impl StdCLib {
    pub const ALL: &'static [Self] = &[
        Self {
            pkg: StdPkg::Os,
            name: "std_os_c",
            headers: &["stdlib.h"],
            libs: &[],
            file_name: "std/os/os_c.facts",
            facts: include_str!("../../../std/os/os_c.facts"),
            prelude: "",
        },
        Self {
            pkg: StdPkg::Os,
            name: "std_os_posix",
            headers: &["stdlib.h", "string.h", "unistd.h"],
            libs: &[],
            file_name: "std/os/os_posix.facts",
            facts: include_str!("../../../std/os/os_posix.facts"),
            prelude: "",
        },
        Self {
            pkg: StdPkg::Os,
            name: "std_os_macos",
            headers: &["errno.h", "crt_externs.h"],
            libs: &[],
            file_name: "std/os/os_macos.facts",
            facts: include_str!("../../../std/os/os_macos.facts"),
            prelude: "",
        },
        Self {
            pkg: StdPkg::Os,
            name: "std_os_linux",
            headers: &["errno.h"],
            libs: &[],
            file_name: "std/os/os_linux.facts",
            facts: include_str!("../../../std/os/os_linux.facts"),
            prelude: include_str!("../../../std/os/os_linux.h"),
        },
        Self {
            pkg: StdPkg::Os,
            name: "std_os_windows",
            headers: &["windows.h", "shellapi.h"],
            libs: &["shell32"],
            file_name: "std/os/os_windows.facts",
            facts: include_str!("../../../std/os/os_windows.facts"),
            prelude: "",
        },
        Self {
            pkg: StdPkg::Io,
            name: "std_io_posix",
            headers: &["unistd.h"],
            libs: &[],
            file_name: "std/io/io_posix.facts",
            facts: include_str!("../../../std/io/io_posix.facts"),
            prelude: "",
        },
        Self {
            pkg: StdPkg::Io,
            name: "std_io_macos",
            headers: &["errno.h"],
            libs: &[],
            file_name: "std/io/io_macos.facts",
            facts: include_str!("../../../std/io/io_macos.facts"),
            prelude: "",
        },
        Self {
            pkg: StdPkg::Io,
            name: "std_io_linux",
            headers: &["errno.h"],
            libs: &[],
            file_name: "std/io/io_linux.facts",
            facts: include_str!("../../../std/io/io_linux.facts"),
            prelude: "",
        },
        Self {
            pkg: StdPkg::Io,
            name: "std_io_windows",
            headers: &["windows.h", "io.h"],
            libs: &[],
            file_name: "std/io/io_windows.facts",
            facts: include_str!("../../../std/io/io_windows.facts"),
            // What `print` writes through, so a console shows both alike.
            prelude: include_str!("../../cgen/runtime/win_console.h"),
        },
        Self {
            pkg: StdPkg::Fs,
            name: "std_fs_c",
            headers: &["stdlib.h"],
            libs: &[],
            file_name: "std/fs/fs_c.facts",
            facts: include_str!("../../../std/fs/fs_c.facts"),
            prelude: "",
        },
        Self {
            pkg: StdPkg::Fs,
            name: "std_fs_posix",
            headers: &["stdlib.h", "stdio.h", "string.h", "unistd.h", "sys/stat.h"],
            libs: &[],
            file_name: "std/fs/fs_posix.facts",
            facts: include_str!("../../../std/fs/fs_posix.facts"),
            prelude: include_str!("../../../std/fs/fs_posix.h"),
        },
        Self {
            pkg: StdPkg::Fs,
            name: "std_fs_macos",
            headers: &["errno.h", "stdlib.h", "unistd.h"],
            libs: &[],
            file_name: "std/fs/fs_macos.facts",
            facts: include_str!("../../../std/fs/fs_macos.facts"),
            prelude: include_str!("../../../std/fs/fs_macos.h"),
        },
        Self {
            pkg: StdPkg::Fs,
            name: "std_fs_linux",
            headers: &["errno.h", "unistd.h"],
            libs: &[],
            file_name: "std/fs/fs_linux.facts",
            facts: include_str!("../../../std/fs/fs_linux.facts"),
            prelude: include_str!("../../../std/fs/fs_linux.h"),
        },
        Self {
            pkg: StdPkg::Fs,
            name: "std_fs_windows",
            headers: &["windows.h", "bcrypt.h"],
            libs: &["bcrypt"],
            file_name: "std/fs/fs_windows.facts",
            facts: include_str!("../../../std/fs/fs_windows.facts"),
            prelude: include_str!("../../../std/fs/fs_windows.h"),
        },
        Self {
            pkg: StdPkg::Proc,
            name: "std_proc_c",
            headers: &["stdlib.h"],
            libs: &[],
            file_name: "std/proc/proc_c.facts",
            facts: include_str!("../../../std/proc/proc_c.facts"),
            prelude: "",
        },
        Self {
            pkg: StdPkg::Proc,
            name: "std_proc_posix",
            headers: &["stdlib.h", "string.h", "unistd.h"],
            libs: &[],
            file_name: "std/proc/proc_posix.facts",
            facts: include_str!("../../../std/proc/proc_posix.facts"),
            prelude: include_str!("../../../std/proc/proc_posix.h"),
        },
        Self {
            pkg: StdPkg::Proc,
            name: "std_proc_macos",
            headers: &["errno.h"],
            libs: &[],
            file_name: "std/proc/proc_macos.facts",
            facts: include_str!("../../../std/proc/proc_macos.facts"),
            prelude: "",
        },
        Self {
            pkg: StdPkg::Proc,
            name: "std_proc_linux",
            headers: &["errno.h"],
            libs: &[],
            file_name: "std/proc/proc_linux.facts",
            facts: include_str!("../../../std/proc/proc_linux.facts"),
            prelude: "",
        },
        Self {
            pkg: StdPkg::Proc,
            name: "std_proc_windows",
            headers: &["windows.h"],
            libs: &[],
            file_name: "std/proc/proc_windows.facts",
            facts: include_str!("../../../std/proc/proc_windows.facts"),
            prelude: include_str!("../../../std/proc/proc_windows.h"),
        },
        Self {
            pkg: StdPkg::Core,
            name: "std_random_macos",
            headers: &["stdlib.h"],
            libs: &[],
            file_name: "std/core/random_macos.facts",
            facts: include_str!("../../../std/core/random_macos.facts"),
            prelude: "",
        },
        Self {
            pkg: StdPkg::Core,
            name: "std_random_linux",
            headers: &["errno.h", "sys/random.h"],
            libs: &[],
            file_name: "std/core/random_linux.facts",
            facts: include_str!("../../../std/core/random_linux.facts"),
            prelude: "",
        },
        Self {
            pkg: StdPkg::Core,
            name: "std_random_windows",
            headers: &["windows.h", "bcrypt.h"],
            libs: &["bcrypt"],
            file_name: "std/core/random_windows.facts",
            facts: include_str!("../../../std/core/random_windows.facts"),
            prelude: "",
        },
        Self {
            pkg: StdPkg::Core,
            name: "std_abort",
            headers: &["stdlib.h"],
            libs: &[],
            file_name: "std/core/abort.facts",
            facts: include_str!("../../../std/core/abort.facts"),
            prelude: "",
        },
        Self {
            pkg: StdPkg::Rand,
            name: "std_rand_macos",
            headers: &["stdlib.h"],
            libs: &[],
            file_name: "std/rand/random_macos.facts",
            facts: include_str!("../../../std/rand/random_macos.facts"),
            prelude: "",
        },
        Self {
            pkg: StdPkg::Rand,
            name: "std_rand_linux",
            headers: &["errno.h", "sys/random.h"],
            libs: &[],
            file_name: "std/rand/random_linux.facts",
            facts: include_str!("../../../std/rand/random_linux.facts"),
            prelude: "",
        },
        Self {
            pkg: StdPkg::Rand,
            name: "std_rand_windows",
            headers: &["windows.h", "bcrypt.h"],
            libs: &["bcrypt"],
            file_name: "std/rand/random_windows.facts",
            facts: include_str!("../../../std/rand/random_windows.facts"),
            prelude: "",
        },
        Self {
            pkg: StdPkg::Rand,
            name: "std_rand_abort",
            headers: &["stdlib.h"],
            libs: &[],
            file_name: "std/rand/abort.facts",
            facts: include_str!("../../../std/rand/abort.facts"),
            prelude: "",
        },
    ];

    /// The entry of a C package name, when it is one of std's.
    #[must_use]
    pub fn from_name(name: &str) -> Option<&'static Self> {
        Self::ALL.iter().find(|c| c.name == name)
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
    Cli,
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
        Self::Cli,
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
            "cli" => Some(Self::Cli),
            _ => None,
        }
    }

    /// The C this package binds, one entry per target.
    pub fn c_libs(self) -> impl Iterator<Item = &'static StdCLib> {
        StdCLib::ALL.iter().filter(move |c| c.pkg == self)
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
            Self::Cli => "cli",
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
            Self::Cli => "std_cli",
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
            Self::Cli => "std/cli/cli.den",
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
            Self::Cli => include_str!("../../../std/cli/cli.den"),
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
            Self::Os => &[
                ("std/os/os.den", include_str!("../../../std/os/os.den")),
                ("std/wtf8.den", include_str!("../../../std/wtf8.den")),
            ],
            Self::Fs => &[
                ("std/fs/fs.den", include_str!("../../../std/fs/fs.den")),
                (
                    "std/fs/posix.den",
                    include_str!("../../../std/fs/posix.den"),
                ),
                (
                    "std/fs/linux.den",
                    include_str!("../../../std/fs/linux.den"),
                ),
                (
                    "std/fs/win32.den",
                    include_str!("../../../std/fs/win32.den"),
                ),
                ("std/wtf8.den", include_str!("../../../std/wtf8.den")),
            ],
            Self::Proc => &[
                (
                    "std/proc/proc.den",
                    include_str!("../../../std/proc/proc.den"),
                ),
                (
                    "std/proc/posix.den",
                    include_str!("../../../std/proc/posix.den"),
                ),
                (
                    "std/proc/win32.den",
                    include_str!("../../../std/proc/win32.den"),
                ),
                ("std/wtf8.den", include_str!("../../../std/wtf8.den")),
            ],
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
            Self::Cli => &[("std/cli/cli.den", include_str!("../../../std/cli/cli.den"))],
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
