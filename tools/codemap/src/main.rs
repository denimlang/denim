//! CLI entry point for `codemap`: prints compiler structure directly from Rust source.

mod extract;
mod format;
mod workspace;

#[cfg(test)]
mod tests;

use std::env;
use std::process::ExitCode;

use crate::format::{check_workspace, format_find, format_items, format_overview};
use crate::workspace::{discover_crates, find_workspace_root, resolve_target};

const USAGE: &str = "\
usage:
  codemap                     whole workspace overview grouped by crate
  codemap <file|dir|crate>    items without bodies for matching file(s)
  codemap --find <name>       find item definitions by exact name
  codemap --check             fail if any .rs file has no //! doc line";

enum Mode {
    Overview,
    Items(String),
    Find(String),
    Check,
    Help,
}

fn parse_args(args: &[String]) -> Result<Mode, String> {
    match args {
        [] => Ok(Mode::Overview),
        [flag] if flag == "-h" || flag == "--help" => Ok(Mode::Help),
        [flag] if flag == "--check" => Ok(Mode::Check),
        [flag, name] if flag == "--find" => Ok(Mode::Find(name.clone())),
        [flag] if flag == "--find" => Err("--find requires an item name".to_string()),
        [target] if !target.starts_with('-') => Ok(Mode::Items(target.clone())),
        _ => Err(format!(
            "unrecognized arguments: {}\n{USAGE}",
            args.join(" ")
        )),
    }
}

fn run(args: &[String]) -> Result<ExitCode, String> {
    let mode = parse_args(args)?;
    if matches!(mode, Mode::Help) {
        println!("{USAGE}");
        return Ok(ExitCode::SUCCESS);
    }

    let cwd = env::current_dir().map_err(|e| format!("failed to read cwd: {e}"))?;
    let root = find_workspace_root(&cwd)?;
    let crates = discover_crates(&root)?;

    match mode {
        Mode::Overview => {
            print!("{}", format_overview(&crates)?);
            Ok(ExitCode::SUCCESS)
        }
        Mode::Items(target) => {
            let files = resolve_target(&target, &cwd, &root, &crates)?;
            print!("{}", format_items(&files, &root)?);
            Ok(ExitCode::SUCCESS)
        }
        Mode::Find(name) => {
            let out = format_find(&name, &crates, &root)?;
            if out.is_empty() {
                eprintln!("codemap: no item named '{name}'");
                return Ok(ExitCode::FAILURE);
            }
            print!("{out}");
            Ok(ExitCode::SUCCESS)
        }
        Mode::Check => {
            let res = check_workspace(&crates, &root)?;
            if res.missing.is_empty() {
                println!("codemap: ok ({} files checked)", res.checked);
                return Ok(ExitCode::SUCCESS);
            }
            for path in &res.missing {
                eprintln!("missing //! doc line: {path}");
            }
            eprintln!(
                "codemap: {} of {} file(s) missing a //! doc line",
                res.missing.len(),
                res.checked
            );
            Ok(ExitCode::FAILURE)
        }
        Mode::Help => unreachable!(),
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    match run(&args) {
        Ok(code) => code,
        Err(err) => {
            eprintln!("codemap: {err}");
            ExitCode::FAILURE
        }
    }
}
