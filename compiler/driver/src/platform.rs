//! What a build is for: the machine Denim runs on, or a system named with `--target`.

use denim_lower::TargetOs;

/// The system and CPU of the program being built.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Platform {
    Host,
    LinuxX86_64,
    LinuxArm64,
    MacOsX86_64,
    MacOsArm64,
    WindowsX86_64,
    WindowsArm64,
}

/// What `--target` takes.
pub(crate) const TARGET_NAMES: &str = "`linux-x86_64`, `linux-arm64`, `macos-x86_64`, `macos-arm64`, `windows-x86_64` and `windows-arm64`";

impl Platform {
    pub(crate) fn from_target_name(name: &str) -> Option<Self> {
        [
            Self::LinuxX86_64,
            Self::LinuxArm64,
            Self::MacOsX86_64,
            Self::MacOsArm64,
            Self::WindowsX86_64,
            Self::WindowsArm64,
        ]
        .into_iter()
        .find(|p| p.target_name() == Some(name))
    }

    /// The name `--target` takes; none for the host.
    pub(crate) fn target_name(self) -> Option<&'static str> {
        match self {
            Self::Host => None,
            Self::LinuxX86_64 => Some("linux-x86_64"),
            Self::LinuxArm64 => Some("linux-arm64"),
            Self::MacOsX86_64 => Some("macos-x86_64"),
            Self::MacOsArm64 => Some("macos-arm64"),
            Self::WindowsX86_64 => Some("windows-x86_64"),
            Self::WindowsArm64 => Some("windows-arm64"),
        }
    }

    pub(crate) fn os(self) -> TargetOs {
        match self {
            Self::Host => TargetOs::host(),
            Self::LinuxX86_64 | Self::LinuxArm64 => TargetOs::Linux,
            Self::MacOsX86_64 | Self::MacOsArm64 => TargetOs::MacOs,
            Self::WindowsX86_64 | Self::WindowsArm64 => TargetOs::Windows,
        }
    }

    /// The system as `targets` in `package.toml` names it.
    pub(crate) fn os_name(self) -> &'static str {
        match self.os() {
            TargetOs::Windows => "windows",
            TargetOs::MacOs => "macos",
            TargetOs::Linux => "linux",
        }
    }

    /// The CPU as `targets` in `package.toml` names it.
    pub(crate) fn cpu_name(self) -> &'static str {
        match self.arch() {
            "aarch64" => "arm64",
            other => other,
        }
    }

    /// The CPU as a clang triple spells it.
    pub(crate) fn arch(self) -> &'static str {
        match self {
            Self::Host => std::env::consts::ARCH,
            Self::LinuxX86_64 | Self::MacOsX86_64 | Self::WindowsX86_64 => "x86_64",
            Self::LinuxArm64 | Self::MacOsArm64 | Self::WindowsArm64 => "aarch64",
        }
    }

    /// What every `clang` command needs, compiling and linking alike.
    ///
    /// On arm64 Windows finds the callers in a crash report by following frame pointers,
    /// which `clang` leaves out there. On x86_64 it reads the unwind tables instead.
    pub(crate) fn clang_flags(self) -> &'static [&'static str] {
        match self {
            Self::Host if cfg!(all(windows, target_arch = "aarch64")) => {
                &["-fno-omit-frame-pointer"]
            }
            Self::Host => &[],
            Self::LinuxX86_64 => &["--target=x86_64-unknown-linux-musl"],
            Self::LinuxArm64 => &["--target=aarch64-unknown-linux-musl"],
            Self::MacOsX86_64 => &["--target=x86_64-apple-macos11"],
            Self::MacOsArm64 => &["--target=arm64-apple-macos11"],
            Self::WindowsX86_64 => &["--target=x86_64-w64-mingw32"],
            Self::WindowsArm64 => &["--target=aarch64-w64-mingw32", "-fno-omit-frame-pointer"],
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
