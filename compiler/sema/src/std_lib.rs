//! Embedded built-in standard library packages (`lang/std/<pkg>/`, M4a).

/// A built-in `std.<pkg>` package bundled with the compiler.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum StdPkg {
    Io,
    Os,
    Fs,
    Sim,
}

impl StdPkg {
    /// Looks up a built-in `std.<name>` package by its short name.
    #[must_use]
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "io" => Some(Self::Io),
            "os" => Some(Self::Os),
            "fs" => Some(Self::Fs),
            "sim" => Some(Self::Sim),
            _ => None,
        }
    }

    /// Short package name used in qualified paths (`io`, `os`, `fs`, `sim`).
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Io => "io",
            Self::Os => "os",
            Self::Fs => "fs",
            Self::Sim => "sim",
        }
    }

    /// C symbol namespace prefix (`std_io`, `std_os`, `std_fs`, `std_sim`).
    #[must_use]
    pub const fn c_prefix(self) -> &'static str {
        match self {
            Self::Io => "std_io",
            Self::Os => "std_os",
            Self::Fs => "std_fs",
            Self::Sim => "std_sim",
        }
    }

    /// Embedded `.pk` source from `lang/std/<pkg>/<pkg>.pk`.
    #[must_use]
    pub const fn source(self) -> &'static str {
        match self {
            Self::Io => include_str!("../../../std/io/io.pk"),
            Self::Os => include_str!("../../../std/os/os.pk"),
            Self::Fs => include_str!("../../../std/fs/fs.pk"),
            Self::Sim => include_str!("../../../std/sim/sim.pk"),
        }
    }
}
