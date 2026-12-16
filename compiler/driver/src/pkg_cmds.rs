//! Package scaffolding (`denim new <dir>`) and lockfile updates (`denim update [path]`).

use std::fs;
use std::path::{Component, Path, PathBuf};
use std::process::ExitCode;

use denim_syntax::ansi;

use crate::help;
use crate::lock;
use crate::target::{find_current_package_root, load_target_for_tests, normalize_display_path};
use crate::{has_help_flag, run_check_pipeline};

/// `denim new <dir>`: reads the target directory path, writes `<dir>/package.toml` and
/// `<dir>/src/main.den` and prints created files plus next commands, and refuses invalid
/// package names, non-directory paths, or directories already containing `package.toml`
/// or `src/`.
pub(crate) fn cmd_new(args: &[String]) -> ExitCode {
    if has_help_flag(args) {
        help::print_command_help("new");
        return ExitCode::SUCCESS;
    }
    let dir_arg = match parse_new_args(args) {
        Ok(d) => d,
        Err(code) => return code,
    };
    if dir_arg.trim().is_empty() {
        print_new_name_error("package path cannot be empty", "<name>");
        return ExitCode::from(1);
    }
    let dir = Path::new(dir_arg);
    let Some(pkg_name) = extract_dir_pkg_name(dir) else {
        eprintln!("denim new: cannot determine package name from `{dir_arg}`");
        return ExitCode::from(1);
    };
    if let Err(err) = denim_pkg::check_pkg_name(&pkg_name) {
        let suggested = suggest_dir_path(dir, &err.suggestion);
        print_new_name_error(&err.reason, &suggested);
        return ExitCode::from(1);
    }

    if dir.exists() {
        if !dir.is_dir() {
            eprintln!("denim new: `{dir_arg}` already exists and is not a directory");
            return ExitCode::from(1);
        }
        match fs::read_dir(dir) {
            Ok(mut entries) => {
                if entries.next().is_some() {
                    eprintln!("denim new: directory `{dir_arg}` already exists and is not empty");
                    return ExitCode::from(1);
                }
            }
            Err(e) => {
                eprintln!("denim new: cannot read `{dir_arg}`: {e}");
                return ExitCode::from(1);
            }
        }
    }

    let src_dir = dir.join("src");
    if let Err(e) = fs::create_dir_all(&src_dir) {
        eprintln!("denim new: cannot create `{}`: {e}", src_dir.display());
        return ExitCode::from(1);
    }
    let manifest_path = dir.join("package.toml");
    let manifest_body = format!("[package]\nname = \"{pkg_name}\"\nversion = \"0.1.0\"\n");
    if let Err(e) = fs::write(&manifest_path, manifest_body) {
        eprintln!("denim new: cannot write `{}`: {e}", manifest_path.display());
        return ExitCode::from(1);
    }
    let main_path = src_dir.join("main.den");
    let main_body = "fn main() {\n    print(\"hello, world\")\n}\n";
    if let Err(e) = fs::write(&main_path, main_body) {
        eprintln!("denim new: cannot write `{}`: {e}", main_path.display());
        return ExitCode::from(1);
    }

    print!("{}", format_new_output(dir_arg, help::stdout_color()));
    ExitCode::SUCCESS
}

pub(crate) fn format_new_output(dir_arg: &str, color: bool) -> String {
    let trimmed = trim_dir_display(dir_arg);
    let is_dot = trimmed == ".";
    let toml_disp = if is_dot {
        "package.toml".to_string()
    } else {
        format!("{trimmed}/package.toml")
    };
    let main_disp = if is_dot {
        "src/main.den".to_string()
    } else {
        format!("{trimmed}/src/main.den")
    };
    let mut out = format!("created  {toml_disp}\ncreated  {main_disp}\n\n");
    let green_cmd = |cmd: &str| {
        if color {
            format!("  {}{cmd}{}\n", ansi::GREEN, ansi::RESET)
        } else {
            format!("  {cmd}\n")
        }
    };
    if !is_dot {
        out.push_str(&green_cmd(&format!("cd {trimmed}")));
    }
    out.push_str(&green_cmd("denim run"));
    out
}

fn trim_dir_display(dir_arg: &str) -> &str {
    let trimmed = dir_arg.trim_end_matches(['/', '\\']);
    if trimmed.is_empty() { dir_arg } else { trimmed }
}

fn print_new_name_error(reason: &str, suggested: &str) {
    let color = help::stderr_color();
    if color {
        eprintln!(
            "\ndenim new: {}{reason}{}\n  {}fix{} {}│{} {}denim new {suggested}{}\n",
            ansi::BOLD,
            ansi::RESET,
            ansi::GREEN,
            ansi::RESET,
            ansi::GREY,
            ansi::RESET,
            ansi::GREEN,
            ansi::RESET
        );
    } else {
        eprintln!("\ndenim new: {reason}\n  fix │ denim new {suggested}\n");
    }
}

/// `denim update [--short] [path]`: reads a package (defaulting to the nearest enclosing
/// package) including `[test-deps]`, rewrites `package.lock` from `package.toml` and
/// prints any added dependency capabilities, and refuses single files without a manifest
/// or compile errors.
pub(crate) fn cmd_update(args: &[String]) -> ExitCode {
    if has_help_flag(args) {
        help::print_command_help("update");
        return ExitCode::SUCCESS;
    }
    let (raw_path, short_mode) = match parse_update_args(args) {
        Ok(v) => v,
        Err(code) => return code,
    };
    let resolved_path = match raw_path {
        Some(p) => PathBuf::from(p),
        None => match find_current_package_root("update") {
            Ok(root) => root,
            Err(e) => {
                e.print("denim update");
                return ExitCode::from(1);
            }
        },
    };
    let target = match load_target_for_tests(&resolved_path, short_mode) {
        Ok(t) => t,
        Err(e) => {
            e.print("denim update");
            return ExitCode::from(1);
        }
    };
    if target.manifest.is_none() || target.root_dir.is_none() {
        eprintln!(
            "denim update: `{}` is not a package with `package.toml`",
            normalize_display_path(&resolved_path)
        );
        return ExitCode::from(1);
    }
    let mut stages = crate::verbose::StageLog::disabled();
    let outcome = match run_check_pipeline(
        &target,
        false,
        lock::LockMode::Skip,
        false,
        true,
        &mut stages,
    ) {
        Ok(o) => o,
        Err(err) => {
            eprint!("{}", err.render_text());
            return ExitCode::from(1);
        }
    };
    if !outcome.errors.is_empty() {
        let color = help::stderr_color();
        let rendered = target
            .source_map
            .render_errors_colored(&outcome.errors, short_mode, color);
        let closing = help::format_closing_line(&target.display_name, outcome.errors.len(), false);
        eprint!(
            "{}",
            help::wrap_message_output(&rendered, short_mode, Some(&closing))
        );
        return ExitCode::from(1);
    }
    let changed = match lock::rewrite_lockfile(&target, &outcome.pkg_reports) {
        Ok(c) => c,
        Err(err) => {
            eprint!("denim update: {err}");
            return ExitCode::from(1);
        }
    };
    let lock_label = normalize_display_path(&target.root_dir.unwrap().join("package.lock"));
    if changed {
        println!("updated {lock_label}");
    } else {
        println!("{lock_label} is up to date");
    }
    ExitCode::SUCCESS
}

fn parse_new_args(args: &[String]) -> Result<&str, ExitCode> {
    let mut dir: Option<&str> = None;
    for arg in args {
        if crate::is_mode_flag(arg) {
            return Err(crate::reject_mode_flag("denim new", arg));
        }
        if arg.starts_with('-') {
            eprintln!("denim new: unknown flag `{arg}`\n\n  hint: run `denim help new`");
            return Err(ExitCode::from(2));
        }
        if dir.is_none() {
            dir = Some(arg.as_str());
        } else {
            eprintln!("denim new: unexpected argument `{arg}`\n\n  hint: run `denim help new`");
            return Err(ExitCode::from(2));
        }
    }
    dir.ok_or_else(|| {
        eprintln!("denim new: missing directory\n\n  hint: run `denim help new`");
        ExitCode::from(2)
    })
}

fn parse_update_args(args: &[String]) -> Result<(Option<&str>, bool), ExitCode> {
    let mut short_mode = false;
    let mut path: Option<&str> = None;
    for arg in args {
        match arg.as_str() {
            "--short" => short_mode = true,
            a if crate::is_mode_flag(a) => {
                return Err(crate::reject_mode_flag("denim update", a));
            }
            a if a.starts_with('-') => {
                eprintln!("denim update: unknown flag `{a}`\n\n  hint: run `denim help update`");
                return Err(ExitCode::from(2));
            }
            a if path.is_none() => path = Some(a),
            other => {
                eprintln!(
                    "denim update: unexpected argument `{other}`\n\n  hint: run `denim help update`"
                );
                return Err(ExitCode::from(2));
            }
        }
    }
    Ok((path, short_mode))
}

fn extract_dir_pkg_name(dir: &Path) -> Option<String> {
    let resolved = resolve_lexical_abs(dir)?;
    resolved
        .file_name()
        .and_then(|s| s.to_str())
        .map(ToString::to_string)
}

fn resolve_lexical_abs(path: &Path) -> Option<PathBuf> {
    let base = if path.is_absolute() {
        path.to_path_buf()
    } else {
        std::env::current_dir().ok()?.join(path)
    };
    let mut out: Vec<Component<'_>> = Vec::new();
    for comp in base.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => match out.last() {
                Some(Component::Normal(_)) => {
                    out.pop();
                }
                Some(Component::RootDir | Component::Prefix(_)) => {}
                _ => out.push(Component::ParentDir),
            },
            other => out.push(other),
        }
    }
    Some(out.into_iter().collect())
}

fn suggest_dir_path(dir: &Path, suggested_name: &str) -> String {
    if dir.file_name().is_some() {
        let replaced = dir.with_file_name(suggested_name);
        return replaced.to_string_lossy().into_owned();
    }
    suggested_name.to_string()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn format_new_output_handles_named_dir_dot_and_color() {
        let plain = format_new_output("my_app", false);
        assert_eq!(
            plain,
            "created  my_app/package.toml\ncreated  my_app/src/main.den\n\n  cd my_app\n  denim run\n"
        );

        let dot = format_new_output(".", false);
        assert_eq!(
            dot,
            "created  package.toml\ncreated  src/main.den\n\n  denim run\n"
        );

        let colored = format_new_output("my_app/", true);
        assert!(colored.contains(&format!("  {}cd my_app{}\n", ansi::GREEN, ansi::RESET)));
        assert!(colored.contains(&format!("  {}denim run{}\n", ansi::GREEN, ansi::RESET)));
        assert!(!colored.contains("\x1b[31m"));
    }
}
