//! Embedded built-in standard library packages (`lang/std/<pkg>/`, M4a).

/// A built-in `std.<pkg>` package bundled with the compiler.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum StdPkg {
    Io,
    Os,
    Fs,
    Proc,
    Fake,
    Mem,
}

impl StdPkg {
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
            _ => None,
        }
    }

    /// Short package name used in qualified paths (`io`, `os`, `fs`, `fake`, `mem`).
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Io => "io",
            Self::Os => "os",
            Self::Fs => "fs",
            Self::Proc => "proc",
            Self::Fake => "fake",
            Self::Mem => "mem",
        }
    }

    /// C symbol namespace prefix (`std_io`, `std_os`, `std_fs`, `std_fake`, `std_mem`).
    #[must_use]
    pub const fn c_prefix(self) -> &'static str {
        match self {
            Self::Io => "std_io",
            Self::Os => "std_os",
            Self::Fs => "std_fs",
            Self::Proc => "std_proc",
            Self::Fake => "std_fake",
            Self::Mem => "std_mem",
        }
    }

    /// Embedded `.pk` source from `lang/std/<pkg>/<pkg>.pk`.
    #[must_use]
    pub const fn source(self) -> &'static str {
        match self {
            Self::Io => include_str!("../../../std/io/io.pk"),
            Self::Os => include_str!("../../../std/os/os.pk"),
            Self::Fs => include_str!("../../../std/fs/fs.pk"),
            Self::Proc => include_str!("../../../std/proc/proc.pk"),
            Self::Fake => include_str!("../../../std/fake/fake.pk"),
            Self::Mem => include_str!("../../../std/mem/mem.pk"),
        }
    }
}
