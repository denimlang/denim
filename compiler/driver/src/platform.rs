//! What a build is for: the machine Denim runs on, or a system named with `--target`.

use denim_lower::TargetOs;

/// The system and CPU of the program being built.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Platform {
    Host,
    WindowsX86_64,
    WindowsArm64,
}

/// What `--target` takes.
pub(crate) const TARGET_NAMES: &str = "`windows-x86_64` and `windows-arm64`";

impl Platform {
    pub(crate) fn from_target_name(name: &str) -> Option<Self> {
        [Self::WindowsX86_64, Self::WindowsArm64]
            .into_iter()
            .find(|p| p.target_name() == Some(name))
    }

    /// The name `--target` takes; none for the host.
    pub(crate) fn target_name(self) -> Option<&'static str> {
        match self {
            Self::Host => None,
            Self::WindowsX86_64 => Some("windows-x86_64"),
            Self::WindowsArm64 => Some("windows-arm64"),
        }
    }

    pub(crate) fn os(self) -> TargetOs {
        match self {
            Self::Host => TargetOs::host(),
            Self::WindowsX86_64 | Self::WindowsArm64 => TargetOs::Windows,
        }
    }

    /// What every `clang` command needs, compiling and linking alike.
    pub(crate) fn clang_flags(self) -> &'static [&'static str] {
        match self {
            Self::Host => &[],
            Self::WindowsX86_64 => &["--target=x86_64-w64-mingw32"],
            Self::WindowsArm64 => &["--target=aarch64-w64-mingw32"],
        }
    }

    /// The file name of a program called `stem`.
    pub(crate) fn program_name(self, stem: &str) -> String {
        if self.os() == TargetOs::Windows {
            format!("{stem}.exe")
        } else {
            stem.to_string()
        }
    }
}
