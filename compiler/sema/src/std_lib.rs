//! Embedded built-in standard library packages (`lang/std/<pkg>/`, M4a).

/// A built-in `std.<pkg>` package bundled with the compiler.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum StdPkg {
    Core,
    Io,
    Os,
    Fs,
    Proc,
    Fake,
    Mem,
    Utf8,
    Strings,
    Path,
}

impl StdPkg {
    /// All built-in standard library packages in fixed order.
    pub const ALL: [Self; 10] = [
        Self::Core,
        Self::Io,
        Self::Os,
        Self::Fs,
        Self::Proc,
        Self::Fake,
        Self::Mem,
        Self::Utf8,
        Self::Strings,
        Self::Path,
    ];

    /// Looks up a built-in `std.<name>` package by its short name.
    #[must_use]
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "io" => Some(Self::Io),
            "os" => Some(Self::Os),
            "fs" => Some(Self::Fs),
            "proc" => Some(Self::Proc),
            "fake" => Some(Self::Fake),
            "mem" => Some(Self::Mem),
            "utf8" => Some(Self::Utf8),
            "strings" => Some(Self::Strings),
            "path" => Some(Self::Path),
            _ => None,
        }
    }

    /// Short package name used in qualified paths (`io`, `os`, `fs`, `fake`, `mem`, `utf8`, `strings`, `path`).
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Core => "core",
            Self::Io => "io",
            Self::Os => "os",
            Self::Fs => "fs",
            Self::Proc => "proc",
            Self::Fake => "fake",
            Self::Mem => "mem",
            Self::Utf8 => "utf8",
            Self::Strings => "strings",
            Self::Path => "path",
        }
    }

    /// C symbol namespace prefix (`std_core`, `std_io`, `std_os`, `std_fs`, `std_fake`, `std_mem`, ...).
    #[must_use]
    pub const fn c_prefix(self) -> &'static str {
        match self {
            Self::Core => "std_core",
            Self::Io => "std_io",
            Self::Os => "std_os",
            Self::Fs => "std_fs",
            Self::Proc => "std_proc",
            Self::Fake => "std_fake",
            Self::Mem => "std_mem",
            Self::Utf8 => "std_utf8",
            Self::Strings => "std_strings",
            Self::Path => "std_path",
        }
    }

    /// Display file path for diagnostics and traps (`std/<pkg>/<pkg>.pk`).
    #[must_use]
    pub const fn file_name(self) -> &'static str {
        match self {
            Self::Core => "std/core/core.pk",
            Self::Io => "std/io/io.pk",
            Self::Os => "std/os/os.pk",
            Self::Fs => "std/fs/fs.pk",
            Self::Proc => "std/proc/proc.pk",
            Self::Fake => "std/fake/fake.pk",
            Self::Mem => "std/mem/mem.pk",
            Self::Utf8 => "std/utf8/utf8.pk",
            Self::Strings => "std/strings/strings.pk",
            Self::Path => "std/path/path.pk",
        }
    }

    /// Embedded `.pk` source from `lang/std/<pkg>/<pkg>.pk`.
    #[must_use]
    pub const fn source(self) -> &'static str {
        match self {
            Self::Core => include_str!("../../../std/core/core.pk"),
            Self::Io => include_str!("../../../std/io/io.pk"),
            Self::Os => include_str!("../../../std/os/os.pk"),
            Self::Fs => include_str!("../../../std/fs/fs.pk"),
            Self::Proc => include_str!("../../../std/proc/proc.pk"),
            Self::Fake => include_str!("../../../std/fake/fake.pk"),
            Self::Mem => include_str!("../../../std/mem/mem.pk"),
            Self::Utf8 => include_str!("../../../std/utf8/utf8.pk"),
            Self::Strings => include_str!("../../../std/strings/strings.pk"),
            Self::Path => include_str!("../../../std/path/path.pk"),
        }
    }
}
