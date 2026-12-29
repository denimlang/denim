//! Which C compiler, linker and debug-info tools a command runs.
//!
//! In order: `DENIM_CC`, then the toolchain that ships beside `denim`
//! (`libexec/denim-cc`), then `clang` on `PATH`. With the bundled toolchain no linker,
//! `dsymutil` or symbolizer is taken from `PATH`, so a build does not depend on what
//! is installed. For Linux it uses neither the machine's headers nor its libraries,
//! but the musl runtime it compiles itself (`rt_cache.rs`).

use std::cell::OnceCell;
use std::env;
use std::ffi::{OsStr, OsString};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use denim_lower::TargetOs;

use crate::BuildMode;
use crate::platform::Platform;
use crate::rt_cache::{self, LinuxRuntime, MacOsRuntime, WindowsRuntime};

/// The environment variable that names the C compiler to use.
const CC_ENV: &str = "DENIM_CC";

/// Where the Command Line Tools keep their SDK, for when `xcrun` cannot say.
const COMMAND_LINE_TOOLS_SDK: &str = "/Library/Developer/CommandLineTools/SDKs/MacOSX.sdk";

#[derive(Debug)]
enum Source {
    /// `clang` on `PATH`, with whatever else `PATH` has.
    Path,
    /// The compiler `DENIM_CC` names; everything else as with `Path`.
    Chosen(OsString),
    /// The `libexec` folder that ships beside `denim`.
    Bundled(PathBuf),
}

/// What kind of program is being linked, which chooses the minimal runtime/stub layer.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum LinkKind {
    /// Pure Denim program with no C sources or shims.
    PureDenim,
    /// Program with C shims or user C sources, using bundled C headers/stubs.
    WithC,
    /// macOS program linking Apple frameworks (uses `SDKROOT` / `xcrun`).
    WithFrameworks,
}

/// What a `clang` command does, which decides the flags the toolchain adds to it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Step {
    /// Compiles Denim's own freestanding C11 output (never reads host or libc headers).
    CompileDenim,
    /// Compiles user C sources or C shims (uses bundled/target C headers, never host).
    CompileC { frameworks: bool },
    /// Links, and may compile Denim's own C on the way.
    Link(LinkKind),
    /// `denim cc`: compiles C (with bundled C headers) and optionally links in one command.
    Cc { link: bool },
}

/// Where call stacks are read from.
pub(crate) enum Symbolizer {
    /// The tools of this system, found on `PATH`.
    System,
    /// The bundled `llvm-symbolizer`; none if the bundle lacks it.
    Bundled(Option<PathBuf>),
}

#[derive(Debug)]
pub(crate) struct Toolchain {
    source: Source,
    /// Looked up at the first build that needs it, since asking `xcrun` takes time.
    sdk: OnceCell<Result<String, String>>,
}

impl Toolchain {
    pub(crate) fn find() -> Self {
        Self::locate(env::var_os(CC_ENV), env::current_exe().ok().as_deref())
    }

    fn locate(chosen: Option<OsString>, exe: Option<&Path>) -> Self {
        let source = match chosen.filter(|cc| !cc.is_empty()) {
            Some(cc) => Source::Chosen(cc),
            None => exe
                .and_then(bundled_libexec)
                .map_or(Source::Path, Source::Bundled),
        };
        Self {
            source,
            sdk: OnceCell::new(),
        }
    }

    /// The program to start as the C compiler.
    pub(crate) fn cc(&self) -> OsString {
        match &self.source {
            Source::Path => "clang".into(),
            Source::Chosen(cc) => cc.clone(),
            Source::Bundled(libexec) => tool_in(libexec, "denim-cc").into(),
        }
    }

    /// A command that starts the C compiler.
    pub(crate) fn cc_command(&self) -> Command {
        match &self.source {
            Source::Bundled(_) => rt_cache::hermetic_command(&self.cc()),
            Source::Path | Source::Chosen(_) => Command::new(self.cc()),
        }
    }

    /// Whether the toolchain comes from the bundled `libexec/` beside `denim`.
    pub(crate) fn is_bundled(&self) -> bool {
        matches!(self.source, Source::Bundled(_))
    }

    /// The compiler as `-v` and error messages name it.
    pub(crate) fn cc_name(&self) -> String {
        self.cc().to_string_lossy().into_owned()
    }

    /// The flags to put before a command's own. Only the bundled toolchain has any:
    /// it has to be told where the headers are and which linker to use.
    pub(crate) fn clang_args(
        &self,
        mode: BuildMode,
        platform: Platform,
        step: Step,
    ) -> Result<Vec<String>, String> {
        let Source::Bundled(libexec) = &self.source else {
            // Only the bundle has the headers and libraries of cross-built targets.
            if matches!(step, Step::Cc { .. }) && platform != Platform::Host {
                return Err(
                    "cross-building for this target needs the toolchain that ships with denim"
                        .to_string(),
                );
            }
            return match platform {
                Platform::LinuxX86_64
                | Platform::LinuxArm64
                | Platform::MacOsX86_64
                | Platform::MacOsArm64 => Err(
                    "cross-building for this target needs the toolchain that ships with denim"
                        .to_string(),
                ),
                _ => Ok(Vec::new()),
            };
        };
        let mut args = Vec::new();
        let root = libexec.parent().unwrap_or(libexec);
        let resource_dir = find_clang_resource_dir(root);
        if let Some(ref dir) = resource_dir {
            args.push("-resource-dir".to_string());
            args.push(dir.display().to_string());
        }
        let linux = self.linux_runtime(platform, mode)?;
        if let Some(runtime) = &linux {
            match step {
                Step::CompileDenim | Step::Link(_) => args.extend(runtime.compile_denim_args()),
                Step::CompileC { .. } | Step::Cc { .. } => args.extend(runtime.compile_c_args()),
            }
        }
        let macos = self.macos_runtime(platform, mode, resource_dir.clone())?;
        if let Some(runtime) = &macos {
            match step {
                Step::CompileDenim => args.extend(runtime.compile_denim_args()),
                Step::CompileC { frameworks: false } | Step::Cc { link: false } => {
                    args.extend(runtime.compile_c_args()?)
                }
                Step::Cc { link: true } => {
                    args.extend(runtime.compile_c_args()?);
                    args.push("-Qunused-arguments".to_string());
                    args.extend(runtime.link_start(true));
                }
                Step::CompileC { frameworks: true } => {
                    args.push("-isysroot".to_string());
                    args.push(self.sdk.get_or_init(find_sdk).clone()?);
                }
                Step::Link(LinkKind::WithFrameworks) => {
                    args.push("-isysroot".to_string());
                    args.push(self.sdk.get_or_init(find_sdk).clone()?);
                }
                Step::Link(kind) => {
                    args.extend(runtime.link_start(kind == LinkKind::WithC));
                }
            }
        }
        if platform == Platform::Host && cfg!(windows) {
            // Only the mingw headers ship, so do not rely on clang's default.
            args.push(format!("--target={}-w64-mingw32", env::consts::ARCH));
        }
        if platform.os() == TargetOs::Windows {
            match step {
                Step::CompileDenim => {
                    // Pure Denim C uses only clang's freestanding headers; never consult host/libc headers.
                    // Avoid `-ffreestanding`, which implies `-fno-builtin` and loses memcpy/malloc builtins.
                    args.push("-nostdlibinc".to_string());
                }
                Step::CompileC { .. } => {
                    args.push("-nostdlibinc".to_string());
                    args.push("-isystem".to_string());
                    args.push(
                        root.join("lib/targets/windows/include")
                            .display()
                            .to_string(),
                    );
                }
                Step::Link(kind) => {
                    args.push("-nostdlibinc".to_string());
                    if let Some(runtime) = self.windows_runtime(
                        platform,
                        mode,
                        resource_dir.clone(),
                        kind == LinkKind::WithC,
                    )? {
                        args.extend(runtime.link_start(kind == LinkKind::WithC));
                    }
                }
                Step::Cc { link } => {
                    if !(platform == Platform::Host && cfg!(windows)) {
                        args.push(format!("--target={}-w64-mingw32", platform.arch()));
                    }
                    args.push("-nostdlibinc".to_string());
                    args.push("-isystem".to_string());
                    args.push(
                        root.join("lib/targets/windows/include")
                            .display()
                            .to_string(),
                    );
                    if link {
                        args.push("-Qunused-arguments".to_string());
                        if let Some(runtime) =
                            self.windows_runtime(platform, mode, resource_dir.clone(), true)?
                        {
                            args.extend(runtime.link_start(true));
                        }
                    }
                }
            }
        }
        if matches!(step, Step::Link(_) | Step::Cc { link: true }) {
            let linker = tool_in(libexec, linker_name(platform));
            if !linker.is_file() {
                return Err(format!(
                    "the bundled linker `{}` is missing",
                    linker.display()
                ));
            }
            args.push("-fuse-ld=lld".to_string());
            // A path, so that clang never looks for a linker on `PATH`.
            args.push(format!("--ld-path={}", linker.display()));
            if let Some(runtime) = &linux {
                args.extend(runtime.link_start());
            }
        }
        Ok(args)
    }

    /// The flags to put after a linking command's own and after its libraries.
    pub(crate) fn link_end_args(
        &self,
        mode: BuildMode,
        platform: Platform,
        kind: LinkKind,
    ) -> Result<Vec<String>, String> {
        if let Some(runtime) = self.linux_runtime(platform, mode)? {
            return Ok(runtime.link_end());
        }
        if kind != LinkKind::WithFrameworks
            && let Some(runtime) = self.macos_runtime(platform, mode, self.resource_dir())?
        {
            return runtime.link_end(kind == LinkKind::WithC);
        }
        if let Some(runtime) =
            self.windows_runtime(platform, mode, self.resource_dir(), kind == LinkKind::WithC)?
        {
            return Ok(runtime.link_end(kind == LinkKind::WithC));
        }
        Ok(Vec::new())
    }

    fn resource_dir(&self) -> Option<PathBuf> {
        let Source::Bundled(libexec) = &self.source else {
            return None;
        };
        find_clang_resource_dir(libexec.parent().unwrap_or(libexec))
    }

    /// The bundle's runtime for `platform`, built if this is the first use; none for
    /// other systems or without the bundle.
    fn linux_runtime(
        &self,
        platform: Platform,
        mode: BuildMode,
    ) -> Result<Option<LinuxRuntime>, String> {
        let Source::Bundled(libexec) = &self.source else {
            return Ok(None);
        };
        if platform.os() != TargetOs::Linux {
            return Ok(None);
        }
        let root = libexec.parent().unwrap_or(libexec);
        let cc = PathBuf::from(self.cc());
        let ar = tool_in(libexec, "llvm-ar");
        LinuxRuntime::ensure(root, &cc, &ar, platform.arch(), mode).map(Some)
    }

    fn macos_runtime(
        &self,
        platform: Platform,
        mode: BuildMode,
        resource_dir: Option<PathBuf>,
    ) -> Result<Option<MacOsRuntime>, String> {
        let Source::Bundled(libexec) = &self.source else {
            return Ok(None);
        };
        if platform.os() != TargetOs::MacOs {
            return Ok(None);
        }
        let root = libexec.parent().unwrap_or(libexec);
        let cc = PathBuf::from(self.cc());
        let ar = tool_in(libexec, "llvm-ar");
        MacOsRuntime::ensure(root, &cc, &ar, resource_dir, platform.arch(), mode).map(Some)
    }

    fn windows_runtime(
        &self,
        platform: Platform,
        mode: BuildMode,
        resource_dir: Option<PathBuf>,
        needs_c: bool,
    ) -> Result<Option<WindowsRuntime>, String> {
        let Source::Bundled(libexec) = &self.source else {
            return Ok(None);
        };
        if platform.os() != TargetOs::Windows {
            return Ok(None);
        }
        let root = libexec.parent().unwrap_or(libexec);
        let cc = PathBuf::from(self.cc());
        let ar = tool_in(libexec, "llvm-ar");
        let dlltool = tool_in(libexec, "llvm-dlltool");
        WindowsRuntime::ensure(
            root,
            &cc,
            &ar,
            &dlltool,
            resource_dir,
            platform.arch(),
            mode,
            needs_c,
        )
        .map(Some)
    }

    /// What collects the debug info of a macOS program; none if the bundle has none.
    pub(crate) fn dsymutil(&self) -> Option<PathBuf> {
        match &self.source {
            Source::Bundled(libexec) => {
                Some(tool_in(libexec, "dsymutil")).filter(|tool| tool.is_file())
            }
            Source::Path | Source::Chosen(_) => Some("dsymutil".into()),
        }
    }

    pub(crate) fn symbolizer(&self) -> Symbolizer {
        match &self.source {
            Source::Bundled(libexec) => Symbolizer::Bundled(
                Some(tool_in(libexec, "llvm-symbolizer")).filter(|tool| tool.is_file()),
            ),
            Source::Path | Source::Chosen(_) => Symbolizer::System,
        }
    }

    /// What `denim run` adds to its cache key, so that a changed toolchain rebuilds.
    /// Nothing for `clang` on `PATH`.
    pub(crate) fn cache_stamp(&self) -> String {
        match &self.source {
            Source::Path => String::new(),
            Source::Chosen(cc) => format!("\ncc {} {}", cc.to_string_lossy(), file_stamp(cc)),
            Source::Bundled(libexec) => format!(
                "\nbundle {}\n{}\n{:?}",
                file_stamp(&self.cc()),
                // Lists what the toolchain was made from. Its files all have one fixed
                // time, so their stamps alone can miss an upgrade.
                libexec
                    .parent()
                    .and_then(|root| fs::read_to_string(root.join("toolchain.txt")).ok())
                    .unwrap_or_default(),
                env::var_os("SDKROOT"),
            ),
        }
    }

    /// Which compiler and `lld` a test link would use: the answer of one holds until
    /// either changes.
    pub(crate) fn linker_stamp(&self, platform: Platform) -> String {
        match &self.source {
            Source::Path | Source::Chosen(_) => format!(
                "{}\n{}",
                file_stamp(&self.cc()),
                file_stamp(OsStr::new("ld.lld"))
            ),
            Source::Bundled(libexec) => format!(
                "{}\n{}{}",
                file_stamp(&self.cc()),
                file_stamp(tool_in(libexec, linker_name(platform)).as_os_str()),
                self.cache_stamp()
            ),
        }
    }
}

/// The `libexec` folder beside the real `denim` program, if it has a compiler.
fn bundled_libexec(exe: &Path) -> Option<PathBuf> {
    // `denim` may be run through a link from a folder that has no toolchain.
    let real = fs::canonicalize(exe).ok()?;
    let libexec = without_verbatim_prefix(real.parent()?).join("libexec");
    tool_in(&libexec, "denim-cc").is_file().then_some(libexec)
}

/// Windows spells a canonical path `\\?\C:\...`, which not every tool reads.
pub(crate) fn without_verbatim_prefix(path: &Path) -> PathBuf {
    match path.to_str().and_then(|p| p.strip_prefix(r"\\?\")) {
        Some(rest) if cfg!(windows) && !rest.starts_with("UNC") => PathBuf::from(rest),
        _ => path.to_path_buf(),
    }
}

fn tool_in(libexec: &Path, name: &str) -> PathBuf {
    libexec.join(format!("{name}{}", env::consts::EXE_SUFFIX))
}

/// Finds `<root>/lib/clang/<version>` at run time so the driver does not hardcode a clang version.
fn find_clang_resource_dir(root: &Path) -> Option<PathBuf> {
    let clang_dir = root.join("lib/clang");
    let mut entries: Vec<PathBuf> = fs::read_dir(&clang_dir)
        .ok()?
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .filter(|path| path.join("include").is_dir())
        .collect();
    entries.sort();
    entries.into_iter().next()
}

/// `lld` picks what it links for from the name it is started by.
fn linker_name(platform: Platform) -> &'static str {
    if platform.os() == TargetOs::MacOs {
        "ld64.lld"
    } else {
        "ld.lld"
    }
}

/// The file a program name stands for, with its size and time.
fn file_stamp(program: &OsStr) -> String {
    let path = Path::new(program);
    let found = if path.components().count() > 1 {
        Some(path.to_path_buf())
    } else {
        env::var_os("PATH").and_then(|dirs| {
            env::split_paths(&dirs)
                .map(|dir| dir.join(path))
                .find(|file| file.is_file())
        })
    };
    let Some(file) = found else {
        return String::new();
    };
    let (len, changed) = fs::metadata(&file)
        .map(|meta| (meta.len(), meta.modified().ok()))
        .unwrap_or_default();
    format!("{}:{len}:{changed:?}", file.display())
}

/// The macOS SDK with the C headers and `libSystem`, which the toolchain does not ship.
fn find_sdk() -> Result<String, String> {
    if let Some(root) = env::var_os("SDKROOT").filter(|root| !root.is_empty()) {
        return existing_sdk(Path::new(&root)).ok_or_else(|| {
            format!(
                "`SDKROOT` is `{}`, which is not a macOS SDK; unset it or point it at one",
                Path::new(&root).display()
            )
        });
    }
    // By its full path: `PATH` need not have the system's folders.
    let asked = Command::new("/usr/bin/xcrun")
        .args(["--sdk", "macosx", "--show-sdk-path"])
        .output()
        .ok()
        .filter(|out| out.status.success())
        .and_then(|out| String::from_utf8(out.stdout).ok())
        .and_then(|out| existing_sdk(Path::new(out.trim())));
    asked
        .or_else(|| existing_sdk(Path::new(COMMAND_LINE_TOOLS_SDK)))
        .ok_or_else(|| {
            "no macOS SDK found; install Apple's Command Line Tools with \
             `xcode-select --install`, or set `SDKROOT` to an SDK"
                .to_string()
        })
}

fn existing_sdk(path: &Path) -> Option<String> {
    path.join("usr/include")
        .is_dir()
        .then(|| path.display().to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Folder(PathBuf);

    impl Folder {
        /// A folder with `denim` in it, and the named tools in `libexec/`.
        fn new(tag: &str, tools: &[&str]) -> Self {
            let root = env::temp_dir().join(format!("denim-tools-{tag}-{}", std::process::id()));
            let _ = fs::remove_dir_all(&root);
            fs::create_dir_all(root.join("libexec")).unwrap();
            fs::write(root.join("denim"), "").unwrap();
            for tool in tools {
                fs::write(tool_in(&root.join("libexec"), tool), "").unwrap();
            }
            Self(fs::canonicalize(root).unwrap())
        }

        fn denim(&self) -> PathBuf {
            self.0.join("denim")
        }
    }

    impl Drop for Folder {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn cc_of(tools: &Toolchain) -> PathBuf {
        PathBuf::from(tools.cc())
    }

    #[test]
    fn the_order_is_denim_cc_then_the_bundle_then_path() {
        let bundle = Folder::new("order", &["denim-cc"]);
        let plain = Folder::new("plain", &[]);
        let denim = bundle.denim();

        let chosen = Toolchain::locate(Some("gcc".into()), Some(&denim));
        assert_eq!(chosen.cc_name(), "gcc");
        let bundled = Toolchain::locate(None, Some(&denim));
        assert_eq!(
            cc_of(&bundled),
            tool_in(&bundle.0.join("libexec"), "denim-cc")
        );
        // An empty variable chooses nothing.
        let empty = Toolchain::locate(Some(OsString::new()), Some(&denim));
        assert_eq!(cc_of(&empty), cc_of(&bundled));
        for exe in [Some(plain.denim()), None] {
            let tools = Toolchain::locate(None, exe.as_deref());
            assert_eq!(tools.cc_name(), "clang");
        }
    }

    #[cfg(unix)]
    #[test]
    fn a_link_to_denim_still_finds_the_bundle() {
        let bundle = Folder::new("linked", &["denim-cc"]);
        let elsewhere = Folder::new("link", &[]);
        let link = elsewhere.0.join("denim-link");
        std::os::unix::fs::symlink(bundle.denim(), &link).unwrap();
        let tools = Toolchain::locate(None, Some(&link));
        assert_eq!(
            cc_of(&tools),
            tool_in(&bundle.0.join("libexec"), "denim-cc")
        );
    }

    #[test]
    fn without_a_bundle_nothing_is_added_to_a_command() {
        for chosen in [None, Some("gcc".into())] {
            let tools = Toolchain::locate(chosen, None);
            let args = tools
                .clang_args(
                    BuildMode::Debug,
                    Platform::Host,
                    Step::Link(LinkKind::PureDenim),
                )
                .unwrap();
            assert!(args.is_empty(), "{args:?}");
            assert_eq!(tools.dsymutil(), Some("dsymutil".into()));
            assert!(matches!(tools.symbolizer(), Symbolizer::System));
        }
        assert_eq!(Toolchain::locate(None, None).cache_stamp(), "");
    }

    #[test]
    fn linux_as_a_target_needs_a_bundle_with_its_runtime() {
        let plain = Toolchain::locate(None, None);
        let error = plain
            .clang_args(BuildMode::Debug, Platform::LinuxArm64, Step::CompileDenim)
            .unwrap_err();
        assert!(error.contains("ships with denim"), "{error}");
        let bundle = Folder::new("no-runtime", &["denim-cc", "ld.lld"]);
        let tools = Toolchain::locate(None, Some(&bundle.denim()));
        let error = tools
            .clang_args(BuildMode::Debug, Platform::LinuxX86_64, Step::CompileDenim)
            .unwrap_err();
        assert!(error.contains("sources-x86_64.txt"), "{error}");
    }

    #[test]
    fn a_bundle_never_takes_a_missing_tool_from_path() {
        let bundle = Folder::new("missing", &["denim-cc"]);
        let tools = Toolchain::locate(None, Some(&bundle.denim()));
        assert_eq!(tools.dsymutil(), None);
        assert!(matches!(tools.symbolizer(), Symbolizer::Bundled(None)));
        let windows = Platform::WindowsX86_64;
        let error = tools
            .clang_args(BuildMode::Debug, windows, Step::Link(LinkKind::PureDenim))
            .unwrap_err();
        assert!(error.contains("sources-x86_64.txt"), "{error}");
        assert_eq!(
            tools
                .clang_args(BuildMode::Debug, windows, Step::CompileDenim)
                .unwrap(),
            ["-nostdlibinc".to_string()]
        );
        assert_eq!(
            tools
                .clang_args(
                    BuildMode::Debug,
                    windows,
                    Step::CompileC { frameworks: false }
                )
                .unwrap(),
            [
                "-nostdlibinc".to_string(),
                "-isystem".to_string(),
                bundle
                    .0
                    .join("lib/targets/windows/include")
                    .display()
                    .to_string(),
            ]
        );
    }

    #[test]
    fn a_bundle_links_with_its_own_lld_and_finds_resource_dir() {
        let bundle = Folder::new("lld", &["denim-cc", "ld.lld", "dsymutil"]);
        let resource = bundle.0.join("lib/clang/99");
        fs::create_dir_all(resource.join("include")).unwrap();
        let tools = Toolchain::locate(None, Some(&bundle.denim()));
        let libexec = bundle.0.join("libexec");
        assert_eq!(
            tools
                .clang_args(BuildMode::Debug, Platform::WindowsArm64, Step::CompileDenim)
                .unwrap(),
            [
                "-resource-dir".to_string(),
                resource.display().to_string(),
                "-nostdlibinc".to_string(),
            ]
        );
        // User C compilation gets `-resource-dir` and bundled mingw headers, never host headers.
        let c_args = tools
            .clang_args(
                BuildMode::Debug,
                Platform::WindowsArm64,
                Step::CompileC { frameworks: false },
            )
            .unwrap();
        assert_eq!(
            c_args,
            [
                "-resource-dir".to_string(),
                resource.display().to_string(),
                "-nostdlibinc".to_string(),
                "-isystem".to_string(),
                bundle
                    .0
                    .join("lib/targets/windows/include")
                    .display()
                    .to_string(),
            ]
        );
        assert_eq!(tools.dsymutil(), Some(tool_in(&libexec, "dsymutil")));
    }

    #[test]
    fn chosen_denim_cc_changes_cache_stamp() {
        let a = Toolchain::locate(Some("my-cc-a".into()), None);
        let b = Toolchain::locate(Some("my-cc-b".into()), None);
        assert_ne!(a.cache_stamp(), b.cache_stamp());
        assert!(a.cache_stamp().contains("my-cc-a"));
    }
}
