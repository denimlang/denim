//! Compiles what a program takes from C: one shim file per C package and the packages'
//! own `c/**/*.c`, and turns a C error on a shim into a message about the facts line.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::Duration;

use denim_cgen::{
    SHIM_RESULT_DROPPED, SHIM_VOID_POINTER, SHIM_WRONG_RESULT, ShimFile, ShimHeaders,
};
use denim_mir::{MirExtern, MirModule, MirType};
use denim_syntax::SyntaxError;

use crate::BuildMode;
use crate::target::{self, LoadedTarget};
use crate::{help, verbose};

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
    /// Shims are inlined at link time, so release builds with C need LTO.
    pub lto: bool,
    pub commands: Vec<(String, Duration)>,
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
    cmd_name: &str,
    mode: BuildMode,
    c_path: &Path,
    native: &NativeBuild,
    target: &LoadedTarget,
) -> Result<NativeLink, ExitCode> {
    let mut link = NativeLink {
        lto: mode == BuildMode::Release
            && (!native.shims.is_empty() || !target.c.sources.is_empty()),
        ..NativeLink::default()
    };
    // Every mode flag, the warnings included, applies to the shims.
    let mut shim_flags: Vec<String> = mode
        .clang_c_flags()
        .iter()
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
    if link.lto {
        shim_flags.push("-flto".to_string());
        own_flags.push("-flto".to_string());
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
        let (cmd, out, dur) = run_clang(cmd_name, &args)?;
        if !out.status.success() {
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
        let Some(package) = target.c.packages.iter().find(|p| p.name == shim.pkg) else {
            continue;
        };
        let path = shim_path(c_path, &shim.pkg);
        if let Err(e) = fs::write(&path, &shim.source) {
            eprintln!("{cmd_name}: cannot write `{}`: {e}", path.display());
            return Err(ExitCode::from(1));
        }
        let obj = path.with_extension("o");
        let mut args = shim_flags.clone();
        if let Some(dir) = &package.include_dir {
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
        let (cmd, out, dur) = run_clang(cmd_name, &args)?;
        if !out.status.success() {
            report_shim_error(native, target, shim, &String::from_utf8_lossy(&out.stderr));
            return Err(ExitCode::from(1));
        }
        link.commands.push((cmd, dur));
        link.objects.push(obj);
        for lib in &package.libs {
            let flag = format!("-l{lib}");
            if !link.libs.contains(&flag) {
                link.libs.push(flag);
            }
        }
    }
    Ok(link)
}

fn run_clang(
    cmd_name: &str,
    args: &[String],
) -> Result<(String, std::process::Output, Duration), ExitCode> {
    let cmd = verbose::format_shell_cmd("clang", args);
    let (out, dur) = verbose::measure(|| Command::new("clang").args(args).output());
    match out {
        Ok(out) => Ok((cmd, out, dur)),
        Err(e) => {
            eprintln!("{cmd_name}: failed to invoke `clang`: {e}");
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
