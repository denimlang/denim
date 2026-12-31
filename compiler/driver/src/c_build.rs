//! Compiles what a program takes from C: one shim file per C package and the packages'
//! own `c/**/*.c`, and turns a C error on a shim into a message about the facts line.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Duration;

use denim_cgen::{
    SHIM_RESULT_DROPPED, SHIM_VOID_POINTER, SHIM_WRONG_RESULT, ShimFile, ShimHeaders,
};
use denim_lower::TargetOs;
use denim_mir::{MirExtern, MirModule, MirType};
use denim_sema::StdCLib;
use denim_syntax::SyntaxError;

use crate::BuildMode;
use crate::platform::Platform;
use crate::target::{self, LoadedTarget};
use crate::toolchain::{LinkKind, Step, Toolchain};
use crate::{help, panel, run_cache, verbose};

/// The C parts of one build, made while the module is at hand.
#[derive(Debug, Clone, Default)]
pub(crate) struct NativeBuild {
    pub shims: Vec<ShimFile>,
    /// The declarations behind the shims, for error messages.
    externs: Vec<(MirExtern, MirType, u32)>,
}

/// What `clang` has to be given to link the program.
#[derive(Debug, Default)]
pub(crate) struct NativeLink {
    pub objects: Vec<PathBuf>,
    pub libs: Vec<String>,
    /// Shims are inlined at link time, so release builds with C want LTO.
    pub lto: Lto,
    pub commands: Vec<(String, Duration)>,
}

/// How a release build with C gets link-time optimization.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Lto {
    /// Not wanted, or no linker here can do it. The build is only slower without it.
    #[default]
    Off,
    /// The system linker reads LTO objects itself (macOS).
    SystemLinker,
    /// Elsewhere it takes `lld`, used only after it has linked a test program.
    Lld,
}

impl Lto {
    /// What `-c` needs, so that an object can take part in LTO.
    pub(crate) fn compile_flags(self) -> &'static [&'static str] {
        match self {
            Self::Off => &[],
            Self::SystemLinker | Self::Lld => &["-flto"],
        }
    }

    /// What the link needs where the C is compiled and linked by one command.
    pub(crate) fn link_flags(self) -> &'static [&'static str] {
        match self {
            Self::Off => &[],
            Self::SystemLinker => &["-flto"],
            Self::Lld => &["-flto", "-fuse-ld=lld"],
        }
    }
}

/// `lld_links` is asked only where the answer matters.
fn choose_lto(wanted: bool, os: TargetOs, lld_links: impl FnOnce() -> bool) -> Lto {
    if !wanted {
        Lto::Off
    } else if os == TargetOs::MacOs {
        Lto::SystemLinker
    } else if lld_links() {
        Lto::Lld
    } else {
        Lto::Off
    }
}

/// Whether this `clang` can do LTO with `lld`: an `lld` that is installed but too old
/// for the `clang` fails here too. The probe compiles and links a program, so its
/// answer is remembered per compiler and linker.
fn lld_links_with_lto(tools: &Toolchain, c_path: &Path, platform: Platform) -> bool {
    let probe = || probe_lld(tools, c_path, platform);
    let Ok(dir) = run_cache::resolve_cache_dir(BuildMode::Release) else {
        return probe() == Some(true);
    };
    let mut key = tools.linker_stamp(platform);
    for flag in platform.clang_flags() {
        key.push('\n');
        key.push_str(flag);
    }
    let name = format!("lld-probe-{}", run_cache::fnv1a_128_hex(&[key.as_bytes()]));
    remembered(&dir.join(name), probe)
}

/// The answer stored in `file`, or else `probe`'s, which is stored if there is one.
fn remembered(file: &Path, probe: impl FnOnce() -> Option<bool>) -> bool {
    match fs::read_to_string(file).as_deref() {
        Ok("yes") => return true,
        Ok("no") => return false,
        _ => {}
    }
    let Some(answer) = probe() else {
        return false;
    };
    let tmp = file.with_extension(format!("tmp-{}", std::process::id()));
    if fs::write(&tmp, if answer { "yes" } else { "no" }).is_ok() {
        let _ = fs::rename(&tmp, file);
    }
    answer
}

/// `None` when the probe could not be run at all.
fn probe_lld(tools: &Toolchain, c_path: &Path, platform: Platform) -> Option<bool> {
    let tool_args = tools
        .clang_args(
            BuildMode::Release,
            platform,
            Step::Link(LinkKind::PureDenim),
        )
        .ok()?;
    let source = c_path.with_extension("lto_probe.c");
    let binary = c_path.with_extension(platform.program_name("lto_probe"));
    fs::write(&source, "int main(void) { return 0; }\n").ok()?;
    let end_args = tools
        .link_end_args(BuildMode::Release, platform, LinkKind::PureDenim)
        .ok()?;
    let linked = tools
        .cc_command()
        .args(tool_args)
        .args(platform.clang_flags())
        .args(Lto::Lld.link_flags())
        .arg(&source)
        .arg("-o")
        .arg(&binary)
        .args(end_args)
        .output()
        .map(|out| out.status.success());
    let _ = fs::remove_file(&source);
    let _ = fs::remove_file(&binary);
    linked.ok()
}

pub(crate) fn plan(mir: &MirModule, target: &LoadedTarget) -> NativeBuild {
    let packages: Vec<ShimHeaders> = target
        .c
        .packages
        .iter()
        .map(|p| ShimHeaders {
            pkg: p.name.clone(),
            headers: p.headers.clone(),
            facts_file: p.facts_label.clone(),
            prelude: "",
        })
        .collect();
    NativeBuild {
        shims: denim_cgen::build_shim_files(mir, &packages),
        externs: mir
            .c_bindings
            .externs
            .iter()
            .map(|e| {
                let ret = mir.functions[e.fn_id.0].return_type.clone();
                (e.clone(), ret, mir.extern_line(e))
            })
            .collect(),
    }
}

/// The path of a shim's C file, next to the program's.
pub(crate) fn shim_path(c_path: &Path, pkg: &str) -> PathBuf {
    c_path.with_extension(format!("ext_{pkg}.c"))
}

/// Compiles the shims and the hand-written files into objects beside `c_path`.
pub(crate) fn compile(
    tools: &Toolchain,
    cmd_name: &str,
    mode: BuildMode,
    platform: Platform,
    c_path: &Path,
    native: &NativeBuild,
    target: &LoadedTarget,
) -> Result<NativeLink, ExitCode> {
    // std's shim is called once a run, so it is no reason to optimize at link time.
    let user_shims = native
        .shims
        .iter()
        .any(|s| StdCLib::from_name(&s.pkg).is_none());
    let has_c = user_shims || !target.c.sources.is_empty();
    let mut link = NativeLink {
        lto: choose_lto(mode == BuildMode::Release && has_c, platform.os(), || {
            lld_links_with_lto(tools, c_path, platform)
        }),
        ..NativeLink::default()
    };
    // Asked for only when there is C to compile, so a program without any needs no SDK here.
    let uses_frameworks = target.c.packages.iter().any(|p| {
        p.libs
            .iter()
            .any(|l| l == "-framework" || l.starts_with("-framework "))
    });
    let tool_args = if native.shims.is_empty() && target.c.sources.is_empty() {
        Vec::new()
    } else {
        crate::toolchain_args(
            tools,
            cmd_name,
            mode,
            platform,
            Step::CompileC {
                frameworks: uses_frameworks,
            },
        )?
    };
    // Every mode flag, the warnings included, applies to the shims.
    let mut shim_flags: Vec<String> = platform
        .clang_flags()
        .iter()
        .chain(mode.clang_c_flags())
        .map(|s| (*s).to_string())
        .collect();
    // Hand-written C gets the flags that change the code, and none that judge it.
    let mut own_flags: Vec<String> = shim_flags
        .iter()
        .filter(|f| !matches!(f.as_str(), "-Wall" | "-Wextra" | "-Werror" | "-pedantic"))
        .cloned()
        .collect();
    shim_flags.extend(
        [
            "-Wconversion",
            // A macro may have side effects inside the unevaluated result check.
            "-Wno-unevaluated-expression",
            "-fno-color-diagnostics",
            "-fno-caret-diagnostics",
        ]
        .map(ToString::to_string),
    );
    shim_flags.splice(0..0, tool_args.iter().cloned());
    own_flags.splice(0..0, tool_args);
    for flag in link.lto.compile_flags() {
        shim_flags.push((*flag).to_string());
        own_flags.push((*flag).to_string());
    }

    for (i, source) in target.c.sources.iter().enumerate() {
        let obj = c_path.with_extension(format!("c{i}.o"));
        let mut args = own_flags.clone();
        args.push("-I".to_string());
        args.push(source.include_dir.display().to_string());
        args.extend([
            "-c".to_string(),
            target::normalize_display_path(&source.path),
            "-o".to_string(),
            obj.display().to_string(),
        ]);
        let (cmd, out, dur) = run_clang(tools, cmd_name, &args)?;
        if !out.status.success() {
            panel::stop();
            eprint!("{}", String::from_utf8_lossy(&out.stderr));
            eprintln!(
                "{cmd_name}: `{}` did not compile",
                target::normalize_display_path(&source.path)
            );
            return Err(ExitCode::from(1));
        }
        link.commands.push((cmd, dur));
        link.objects.push(obj);
    }

    for shim in &native.shims {
        let Some((include_dir, libs)) = shim_needs(target, &shim.pkg) else {
            continue;
        };
        let path = shim_path(c_path, &shim.pkg);
        if let Err(e) = fs::write(&path, &shim.source) {
            panel::stop();
            eprintln!("{cmd_name}: cannot write `{}`: {e}", path.display());
            return Err(ExitCode::from(1));
        }
        let obj = path.with_extension("o");
        let mut args = shim_flags.clone();
        if let Some(dir) = include_dir {
            // As a system folder, so these flags do not judge the package's headers.
            args.push("-isystem".to_string());
            args.push(dir.display().to_string());
        }
        args.extend([
            "-c".to_string(),
            path.display().to_string(),
            "-o".to_string(),
            obj.display().to_string(),
        ]);
        let (cmd, out, dur) = run_clang(tools, cmd_name, &args)?;
        if !out.status.success() {
            panel::stop();
            report_shim_error(native, target, shim, &String::from_utf8_lossy(&out.stderr));
            return Err(ExitCode::from(1));
        }
        link.commands.push((cmd, dur));
        link.objects.push(obj);
        for lib in &libs {
            let flag = format!("-l{lib}");
            if !link.libs.contains(&flag) {
                link.libs.push(flag);
            }
        }
    }
    Ok(link)
}

/// Compiles the IR of `--backend=llvm` into an object for the link, next to its companion C.
pub(crate) fn compile_ll(
    tools: &Toolchain,
    cmd_name: &str,
    mode: BuildMode,
    platform: Platform,
    c_path: &Path,
    ll: &str,
    link: &mut NativeLink,
) -> Result<(), ExitCode> {
    let path = c_path.with_extension("ll");
    if let Err(e) = fs::write(&path, ll) {
        panel::stop();
        eprintln!("{cmd_name}: cannot write `{}`: {e}", path.display());
        return Err(ExitCode::from(1));
    }
    let object = c_path.with_extension("ll.o");
    let mut args = crate::toolchain_args(
        tools,
        cmd_name,
        mode,
        platform,
        Step::CompileC { frameworks: false },
    )?;
    args.push(mode.opt_flag().to_string());
    // The IR names no target, so clang gives it this machine's.
    args.push("-Wno-override-module".to_string());
    args.extend([
        "-c".to_string(),
        path.display().to_string(),
        "-o".to_string(),
        object.display().to_string(),
    ]);
    let (cmd, out, dur) = run_clang(tools, cmd_name, &args)?;
    if !out.status.success() {
        panel::stop();
        eprint!("{}", String::from_utf8_lossy(&out.stderr));
        eprintln!("{cmd_name}: internal error: clang rejected the LLVM IR");
        return Err(ExitCode::from(1));
    }
    link.commands.push((cmd, dur));
    link.objects.push(object);
    Ok(())
}

/// Where a shim finds its package's own headers, and what it links with.
fn shim_needs<'a>(target: &'a LoadedTarget, pkg: &str) -> Option<(Option<&'a Path>, Vec<&'a str>)> {
    if let Some(lib) = StdCLib::from_name(pkg) {
        return Some((None, lib.libs.to_vec()));
    }
    let package = target.c.packages.iter().find(|p| p.name == pkg)?;
    let libs = package.libs.iter().map(String::as_str).collect();
    Some((package.include_dir.as_deref(), libs))
}

fn run_clang(
    tools: &Toolchain,
    cmd_name: &str,
    args: &[String],
) -> Result<(String, std::process::Output, Duration), ExitCode> {
    let cmd = verbose::format_shell_cmd(&tools.cc_name(), args);
    let (out, dur) = verbose::measure(|| tools.cc_command().args(args).output());
    match out {
        Ok(out) => Ok((cmd, out, dur)),
        Err(e) => {
            panel::stop();
            eprintln!("{cmd_name}: failed to invoke `{}`: {e}", tools.cc_name());
            Err(ExitCode::from(1))
        }
    }
}

/// The first C error: its file, line and message.
fn first_c_error(stderr: &str) -> Option<(&str, u32, &str)> {
    stderr.lines().find_map(|line| {
        let (place, message) = line
            .split_once(": fatal error: ")
            .or_else(|| line.split_once(": error: "))?;
        let mut parts = place.rsplitn(3, ':');
        let _column = parts.next()?;
        let number = parts.next()?.parse().ok()?;
        Some((parts.next()?, number, message))
    })
}

fn report_shim_error(native: &NativeBuild, target: &LoadedTarget, shim: &ShimFile, stderr: &str) {
    let package = target.c.packages.iter().find(|p| p.name == shim.pkg);
    let found = first_c_error(stderr).and_then(|(file, line, message)| {
        let package = package?;
        if message.ends_with("file not found") {
            eprintln!(
                "{}: {message}; it is named in `headers` of `[c.{}]` in `package.toml`",
                target.display_name, package.shown
            );
            return Some(None);
        }
        let ext = native
            .externs
            .iter()
            .find(|(e, _, at)| e.pkg == shim.pkg && *at == line)?;
        (file == package.facts_label).then_some(Some((ext, message)))
    });
    match found {
        Some(Some(((ext, ret, _), message))) => {
            let error = explain(ext, ret, message);
            let color = help::stderr_color();
            let rendered = target
                .source_map
                .render_errors_colored(&[error], false, color);
            eprint!("{}", help::wrap_message_output(&rendered, false, None));
        }
        Some(None) => {}
        None => {
            eprint!("{stderr}");
            eprintln!(
                "{}: the shims of the C package `{}` did not compile",
                target.display_name,
                package.map_or(shim.pkg.as_str(), |p| p.shown.as_str())
            );
        }
    }
}

/// Says in Denim's words why C refused an `extern fn` line.
fn explain(ext: &MirExtern, ret: &MirType, message: &str) -> SyntaxError {
    let name = &ext.c_name;
    if message.contains(SHIM_VOID_POINTER) {
        return SyntaxError::new(format!("C `{name}` returns `void *`"), ext.span)
            .with_hint("declare it `RawMutPtr[void]` (`RawPtr[void]` for a `const` one) and `.cast[T]()` in `unsafe`");
    }
    if message.contains(SHIM_RESULT_DROPPED) {
        return SyntaxError::new(
            format!("C `{name}` returns a value, but its `extern fn` declares none"),
            ext.span,
        )
        .with_hint("declare the result, and discard it at the call with `_ := ...`");
    }
    if message.contains(SHIM_WRONG_RESULT) {
        return SyntaxError::new(
            format!(
                "C `{name}` does not return `{}`",
                denim_type_name(ret)
            ),
            ext.span,
        )
        .with_hint(
            "declare the exact C type; a macro may surprise (a comparison gives `c_int`, not `bool`), and an enum is best returned through a wrapper in `c/`",
        );
    }
    SyntaxError::new(
        format!("the `extern fn` line for C `{name}` does not match its header"),
        ext.span,
    )
    .with_hint(format!("C says: {message}"))
}

/// A type that can cross into C, as a facts file writes it.
fn denim_type_name(ty: &MirType) -> String {
    match ty {
        MirType::Void => "void".to_string(),
        MirType::Bool => "bool".to_string(),
        MirType::Int(k) => k.name().to_string(),
        MirType::Float(k) => k.name().to_string(),
        MirType::Option(inner) => format!("Option[{}]", denim_type_name(inner)),
        MirType::RawPtr(to) => format!("RawPtr[{}]", denim_type_name(to)),
        MirType::RawMutPtr(to) => format!("RawMutPtr[{}]", denim_type_name(to)),
        _ => "this type".to_string(),
    }
}

#[cfg(test)]
mod tests {
    use super::{Lto, TargetOs, choose_lto, remembered};

    #[test]
    fn the_lld_probe_runs_once_and_is_remembered() {
        let dir = std::env::temp_dir().join(format!("denim-lld-probe-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        for (name, answer) in [("yes", true), ("no", false)] {
            let file = dir.join(name);
            assert_eq!(remembered(&file, || Some(answer)), answer);
            assert_eq!(remembered(&file, || panic!("asked twice")), answer);
        }
        // A probe that could not run is asked again.
        let file = dir.join("unrun");
        assert!(!remembered(&file, || None));
        assert!(remembered(&file, || Some(true)));
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn linux_uses_lto_only_with_a_working_lld() {
        assert_eq!(choose_lto(true, TargetOs::Linux, || true), Lto::Lld);
        assert_eq!(choose_lto(true, TargetOs::Linux, || false), Lto::Off);
        assert!(Lto::Off.compile_flags().is_empty());
        assert!(Lto::Off.link_flags().is_empty());
        assert_eq!(Lto::Lld.link_flags(), ["-flto", "-fuse-ld=lld"]);
    }

    #[test]
    fn macos_uses_its_own_linker_without_looking_for_lld() {
        let no_probe = || panic!("lld is not looked for");
        assert_eq!(
            choose_lto(true, TargetOs::MacOs, no_probe),
            Lto::SystemLinker
        );
        assert_eq!(Lto::SystemLinker.link_flags(), ["-flto"]);
    }

    #[test]
    fn a_build_that_does_not_want_lto_looks_for_nothing() {
        let no_probe = || panic!("lld is not looked for");
        assert_eq!(choose_lto(false, TargetOs::Linux, no_probe), Lto::Off);
    }
}
