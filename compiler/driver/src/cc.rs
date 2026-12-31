//! `denim cc`: runs the bundled clang as a C compiler with Denim's headers and linker.

use std::ffi::OsString;
use std::fs;
use std::path::Path;
use std::process::ExitCode;

use crate::BuildMode;
use crate::platform::{self, Platform};
use crate::toolchain::{LinkKind, Step, Toolchain};

struct ParsedCcArgs {
    platform: Platform,
    pass_through: Vec<OsString>,
    will_link: bool,
    unsupported: Option<String>,
}

pub(crate) fn cmd_cc(raw_args: &[OsString]) -> ExitCode {
    let tools = Toolchain::find();
    let parsed = match parse_cc_args(raw_args) {
        Ok(p) => p,
        Err(code) => return code,
    };

    if !tools.is_bundled() && parsed.platform == Platform::Host {
        return run_cc(&tools, &[], &parsed.pass_through, &[]);
    }

    if tools.is_bundled()
        && let Some(flag) = parsed.unsupported
    {
        eprintln!("denim cc: `{flag}` is not supported by the bundled runtime");
        return ExitCode::from(2);
    }

    let step = Step::Cc {
        link: parsed.will_link,
    };
    let prefix = match tools.clang_args(BuildMode::Release, parsed.platform, step) {
        Ok(args) => args,
        Err(err) => {
            eprintln!("denim cc: {err}");
            return ExitCode::from(1);
        }
    };
    let suffix = if parsed.will_link {
        match tools.link_end_args(BuildMode::Release, parsed.platform, LinkKind::WithC) {
            Ok(args) => args,
            Err(err) => {
                eprintln!("denim cc: {err}");
                return ExitCode::from(1);
            }
        }
    } else {
        Vec::new()
    };

    run_cc(&tools, &prefix, &parsed.pass_through, &suffix)
}

fn run_cc(
    tools: &Toolchain,
    prefix: &[String],
    user_args: &[OsString],
    suffix: &[String],
) -> ExitCode {
    let mut cmd = tools.cc_command();
    cmd.args(prefix);
    cmd.args(user_args);
    cmd.args(suffix);
    match cmd.status() {
        Ok(status) => match status.code() {
            Some(code) => ExitCode::from(u8::try_from(code).unwrap_or(1)),
            None => ExitCode::from(1),
        },
        Err(err) => {
            eprintln!("denim cc: failed to run `{}`: {err}", tools.cc_name());
            ExitCode::from(1)
        }
    }
}

fn parse_cc_args(raw_args: &[OsString]) -> Result<ParsedCcArgs, ExitCode> {
    let mut platform = Platform::Host;
    let mut pass_through = Vec::with_capacity(raw_args.len());
    let mut i = 0;
    while i < raw_args.len() {
        let arg = &raw_args[i];
        let text = arg.to_string_lossy();
        if text == "--target" {
            let Some(next) = raw_args.get(i + 1) else {
                eprintln!(
                    "denim cc: missing target after `--target`\n\n  hint: run `denim help cc`"
                );
                return Err(ExitCode::from(2));
            };
            platform = parse_target_name(&next.to_string_lossy())?;
            i += 2;
            continue;
        }
        if let Some(name) = text.strip_prefix("--target=") {
            platform = parse_target_name(name)?;
            i += 1;
            continue;
        }
        pass_through.push(arg.clone());
        i += 1;
    }

    let expanded = expand_response_files(&pass_through);
    let (will_link, unsupported) = inspect_flags(&expanded);
    Ok(ParsedCcArgs {
        platform,
        pass_through,
        will_link,
        unsupported,
    })
}

fn parse_target_name(name: &str) -> Result<Platform, ExitCode> {
    Platform::from_target_name(name).ok_or_else(|| {
        eprintln!(
            "denim cc: unknown target `{name}`\n\n  hint: the targets are {}; leave out `--target` to build for this machine",
            platform::TARGET_NAMES
        );
        ExitCode::from(2)
    })
}

/// Expands `@file` arguments purely for flag inspection; the original `@file` stays in `pass_through`.
fn expand_response_files(args: &[OsString]) -> Vec<String> {
    let mut out = Vec::with_capacity(args.len());
    for arg in args {
        let text = arg.to_string_lossy();
        if let Some(path) = text.strip_prefix('@')
            && !path.is_empty()
            && let Ok(contents) = fs::read_to_string(Path::new(path))
        {
            out.extend(split_response_file(&contents));
        } else {
            out.push(text.into_owned());
        }
    }
    out
}

fn split_response_file(contents: &str) -> Vec<String> {
    let mut tokens = Vec::new();
    let mut current = String::new();
    let mut quote: Option<char> = None;
    let mut chars = contents.chars().peekable();
    while let Some(c) = chars.next() {
        match quote {
            Some(q) => {
                if c == q {
                    quote = None;
                } else if c == '\\'
                    && q == '"'
                    && let Some(&next) = chars.peek()
                {
                    current.push(next);
                    chars.next();
                } else {
                    current.push(c);
                }
            }
            None => {
                if c.is_whitespace() {
                    if !current.is_empty() {
                        tokens.push(std::mem::take(&mut current));
                    }
                } else if c == '"' || c == '\'' {
                    quote = Some(c);
                } else if c == '\\'
                    && let Some(&next) = chars.peek()
                {
                    current.push(next);
                    chars.next();
                } else {
                    current.push(c);
                }
            }
        }
    }
    if !current.is_empty() {
        tokens.push(current);
    }
    tokens
}

fn inspect_flags(args: &[String]) -> (bool, Option<String>) {
    if args.is_empty() {
        return (false, None);
    }
    let mut no_link = false;
    let mut has_input = false;
    let mut unsupported: Option<String> = None;
    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        if let Some(bad) = check_unsupported_flag(arg, args.get(i + 1).map(String::as_str))
            && unsupported.is_none()
        {
            unsupported = Some(bad);
        }
        if is_non_linking_flag(arg) {
            no_link = true;
        }
        if arg == "-x" {
            if let Some(lang) = args.get(i + 1)
                && is_cpp_lang(lang)
                && unsupported.is_none()
            {
                unsupported = Some(format!("-x {lang}"));
            }
            i += 2;
            continue;
        }
        // A program's `main` may come out of a library, as in `-o app -L. -lapp`.
        if arg.starts_with("-l") {
            has_input = true;
        }
        if takes_separate_value(arg) {
            i += 2;
            continue;
        }
        if arg == "-" || !arg.starts_with('-') {
            has_input = true;
        }
        i += 1;
    }
    let will_link = !no_link && has_input;
    (will_link, unsupported)
}

fn is_non_linking_flag(arg: &str) -> bool {
    matches!(
        arg,
        "-c" | "-S"
            | "-E"
            | "-fsyntax-only"
            | "-M"
            | "-MM"
            | "--version"
            | "--help"
            | "-help"
            | "-###"
            | "-dumpmachine"
            | "-dumpversion"
            | "-emit-ast"
    ) || arg.starts_with("-print-")
        || arg.starts_with("--print-")
}

fn check_unsupported_flag(arg: &str, _next: Option<&str>) -> Option<String> {
    if matches!(
        arg,
        "-shared"
            | "-dynamiclib"
            | "-bundle"
            | "-static-pie"
            | "-pie"
            | "-r"
            | "-relocatable"
            | "-framework"
    ) {
        return Some(arg.to_string());
    }
    if let Some(lang) = arg.strip_prefix("-x")
        && !lang.is_empty()
        && is_cpp_lang(lang)
    {
        return Some(arg.to_string());
    }
    if let Some(wl) = arg.strip_prefix("-Wl,") {
        for part in wl.split(',') {
            if matches!(
                part,
                "-shared" | "-dylib" | "-bundle" | "-pie" | "-r" | "-relocatable"
            ) {
                return Some(arg.to_string());
            }
        }
    }
    None
}

fn is_cpp_lang(lang: &str) -> bool {
    matches!(
        lang,
        "c++" | "c++-header" | "c++-cpp-output" | "objective-c++"
    )
}

fn takes_separate_value(arg: &str) -> bool {
    matches!(
        arg,
        "-o" | "-I"
            | "-isystem"
            | "-iquote"
            | "-idirafter"
            | "-L"
            | "-l"
            | "-D"
            | "-U"
            | "-include"
            | "-imacros"
            | "-MF"
            | "-MT"
            | "-MQ"
            | "-arch"
            | "-target"
            | "-isysroot"
            | "-Xclang"
            | "-Xlinker"
            | "-Xpreprocessor"
            | "-u"
            | "-e"
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn os(items: &[&str]) -> Vec<OsString> {
        items.iter().map(OsString::from).collect()
    }

    #[test]
    fn non_linking_flags_skip_link() {
        for args in [
            vec!["-c", "a.c", "-o", "a.o"],
            vec!["-S", "a.c"],
            vec!["-E", "a.c"],
            vec!["-fsyntax-only", "a.c"],
            vec!["-M", "a.c"],
            vec!["-MM", "a.c"],
            vec!["--version"],
            vec!["--help"],
            vec!["-v"],
            vec!["-print-search-dirs"],
            vec!["-print-target-triple"],
            vec![],
        ] {
            let parsed = parse_cc_args(&os(&args)).expect("parse");
            assert!(!parsed.will_link, "expected no link for {args:?}");
        }
    }

    #[test]
    fn linking_invocations_enable_link() {
        for args in [
            vec!["a.c", "-o", "app"],
            vec!["a.o", "b.o", "-o", "app"],
            vec!["-x", "c", "-", "-o", "app"],
            vec!["-v", "a.c", "-o", "app"],
            vec!["-MMD", "-MF", "a.d", "a.c", "-o", "app"],
            vec!["-o", "app", "-L.", "-lapp"],
            vec!["-o", "app", "-L", ".", "-l", "app"],
        ] {
            let parsed = parse_cc_args(&os(&args)).expect("parse");
            assert!(parsed.will_link, "expected link for {args:?}");
        }
    }

    #[test]
    fn target_flag_is_extracted_in_both_forms() {
        let a = parse_cc_args(&os(&["--target", "windows-x86_64", "a.c", "-o", "a.exe"]))
            .expect("parse space form");
        assert_eq!(a.platform, Platform::WindowsX86_64);
        assert_eq!(a.pass_through, os(&["a.c", "-o", "a.exe"]));

        let b =
            parse_cc_args(&os(&["--target=linux-arm64", "-c", "a.c"])).expect("parse equals form");
        assert_eq!(b.platform, Platform::LinuxArm64);
        assert_eq!(b.pass_through, os(&["-c", "a.c"]));
        assert!(!b.will_link);

        assert!(parse_cc_args(&os(&["--target", "plan9-x86_64", "a.c"])).is_err());
        assert!(parse_cc_args(&os(&["--target"])).is_err());
    }

    #[test]
    fn unsupported_flags_are_detected() {
        for flag in ["-shared", "-dynamiclib", "-framework", "-Wl,-shared"] {
            let parsed = parse_cc_args(&os(&[flag, "a.c", "-o", "a.out"])).expect("parse");
            assert_eq!(parsed.unsupported.as_deref(), Some(flag));
        }
        let cpp = parse_cc_args(&os(&["-x", "c++", "a.c"])).expect("parse");
        assert_eq!(cpp.unsupported.as_deref(), Some("-x c++"));
    }

    #[test]
    fn response_file_is_inspected_for_compile_only_flag() {
        let path = std::env::temp_dir().join(format!("denim-cc-rsp-{}.rsp", std::process::id()));
        fs::write(&path, "-c \"a.c\" -o a.o\n").unwrap();
        let arg = format!("@{}", path.display());
        let parsed = parse_cc_args(&os(&[&arg])).expect("parse");
        let _ = fs::remove_file(&path);
        assert!(!parsed.will_link);
        assert_eq!(parsed.pass_through, os(&[&arg]));
    }
}
