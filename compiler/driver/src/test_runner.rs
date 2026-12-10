//! Implementation of `proto test [path] [filter]`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use proto_syntax::SyntaxError;

use crate::help;
use crate::lock;
use crate::target::{LoadedTarget, find_current_package_root, load_target_for_tests};
use crate::{
    ProvedModule, compile_c_with_clang, create_temp_dir, has_help_flag, line_col_of, trap,
};

/// `proto test [--short] [path] [filter]`: reads a file or package (defaulting to the
/// nearest enclosing package) including `[test-deps]`, verifies `package.lock`, creates
/// `package.lock` if missing, builds and runs matching `test` blocks in a temp directory,
/// and refuses stale lockfiles, compile errors, or failing tests.
pub(crate) fn cmd_test(args: &[String]) -> ExitCode {
    if has_help_flag(args) {
        help::print_command_help("test");
        return ExitCode::SUCCESS;
    }
    let (target_arg, filter, short_mode) = match parse_test_args(args) {
        Ok(v) => v,
        Err(code) => return code,
    };
    let path = match target_arg {
        Some(p) => PathBuf::from(p),
        None => match find_current_package_root("test") {
            Ok(root) => root,
            Err(e) => {
                e.print("proto test");
                return ExitCode::from(1);
            }
        },
    };
    let target = match load_target_for_tests(&path, short_mode) {
        Ok(t) => t,
        Err(e) => {
            e.print("proto test");
            return ExitCode::from(1);
        }
    };
    if let Err(err) = lock::verify_existing_lockfile(&target) {
        eprint!("{}", err.render_text());
        return ExitCode::from(1);
    }

    let (c_source, test_names, proved) = match compile_tests_to_c(&target, short_mode) {
        Ok(v) => v,
        Err(diag) => {
            eprint!("{diag}");
            return ExitCode::from(1);
        }
    };

    let selected: Vec<(usize, &str)> = test_names
        .iter()
        .enumerate()
        .filter(|(_, name)| filter.as_deref().is_none_or(|f| name.contains(f)))
        .map(|(i, n)| (i, n.as_str()))
        .collect();

    if selected.is_empty() {
        if let Some(ref f) = filter {
            println!("0 tests matched `{f}`");
            return ExitCode::from(1);
        }
        println!("0 tests found");
        return ExitCode::SUCCESS;
    }

    let tmp_dir = match create_temp_dir("proto-test") {
        Ok(d) => d,
        Err(e) => {
            eprintln!("proto test: cannot create temporary directory: {e}");
            return ExitCode::from(1);
        }
    };
    let c_path = tmp_dir.join("tests.c");
    let bin_path = tmp_dir.join("tests_bin");

    let exit = (|| -> ExitCode {
        if let Err(e) = fs::write(&c_path, &c_source) {
            eprintln!("proto test: cannot write `{}`: {e}", c_path.display());
            return ExitCode::from(1);
        }
        if let Err(code) = compile_c_with_clang("proto test", &c_path, &bin_path) {
            return code;
        }
        run_selected_tests(&bin_path, &target, &proved, &selected)
    })();

    let _ = fs::remove_dir_all(&tmp_dir);
    exit
}

fn parse_test_args(args: &[String]) -> Result<(Option<String>, Option<String>, bool), ExitCode> {
    let mut short_mode = false;
    let mut positionals: Vec<&str> = Vec::new();
    for arg in args {
        match arg.as_str() {
            "--short" => short_mode = true,
            a if a.starts_with('-') => {
                eprintln!("proto test: unknown flag `{a}`\n\n  hint: run `proto help test`");
                return Err(ExitCode::from(2));
            }
            a => positionals.push(a),
        }
    }
    match positionals.as_slice() {
        [] => Ok((None, None, short_mode)),
        [only] => {
            if Path::new(only).exists() {
                Ok((Some((*only).to_string()), None, short_mode))
            } else {
                Ok((None, Some((*only).to_string()), short_mode))
            }
        }
        [path, filter] => Ok((
            Some((*path).to_string()),
            Some((*filter).to_string()),
            short_mode,
        )),
        _ => {
            eprintln!("proto test: too many arguments\n\n  hint: run `proto help test`");
            Err(ExitCode::from(2))
        }
    }
}

fn render_test_errors(target: &LoadedTarget, errs: &[SyntaxError], short_mode: bool) -> String {
    let color = help::stderr_color();
    let rendered = target
        .source_map
        .render_errors_colored(errs, short_mode, color);
    let closing = help::format_closing_line(&target.display_name, errs.len(), true);
    help::wrap_message_output(&rendered, short_mode, Some(&closing))
}

fn compile_tests_to_c(
    target: &LoadedTarget,
    short_mode: bool,
) -> Result<(String, Vec<String>, ProvedModule), String> {
    if !target.parse_errors.is_empty() {
        let mut errs = target.parse_errors.clone();
        errs.sort_by_key(|e| (e.span.start, e.span.end));
        return Err(render_test_errors(target, &errs, short_mode));
    }
    let source = target.source_map.combined();
    let oom_error = target
        .manifest
        .as_ref()
        .is_some_and(|m| m.checks.oom == proto_pkg::OomMode::Error);
    let checked = proto_sema::check_workspace_with_options(
        source,
        &target.packages,
        proto_sema::WorkspaceOptions {
            oom_error,
            is_test_build: true,
            std_offsets: target.std_offsets.clone(),
        },
    );
    if !checked.errors.is_empty() {
        let errs: Vec<SyntaxError> = checked
            .errors
            .iter()
            .map(proto_sema::SemaError::to_syntax_error)
            .collect();
        return Err(render_test_errors(target, &errs, short_mode));
    }
    if !checked.hints.is_empty() {
        let hints: Vec<SyntaxError> = checked
            .hints
            .iter()
            .map(proto_sema::SemaError::to_syntax_error)
            .collect();
        let color = help::stderr_color();
        let rendered = target
            .source_map
            .render_errors_colored(&hints, short_mode, color);
        eprint!("{}", help::wrap_message_output(&rendered, short_mode, None));
    }
    let unproved_is_error = target
        .manifest
        .as_ref()
        .is_some_and(|m| m.checks.unproved == proto_pkg::UnprovedMode::Error);
    let mut mir = proto_mir::lower_with_options(
        &target.display_name,
        source,
        &checked.module,
        proto_mir::LowerOptions {
            check_termination: unproved_is_error,
        },
    );
    mir.test_harness = true;
    mir.source_files = crate::mir_source_files(&target.source_map);
    let check_errors = proto_check::check_module(source, &mut mir);
    if !check_errors.is_empty() {
        let errs = crate::report::check_errors_to_syntax_errors(source, &mir, &check_errors);
        return Err(render_test_errors(target, &errs, short_mode));
    }
    let summary = crate::prove_and_certify(&mut mir, true)?;
    let mut contract_errors = crate::report::collect_contract_error_diags(&summary, &mir);
    if contract_errors.is_empty() && unproved_is_error {
        contract_errors = crate::report::collect_unproved_error_diags(source, &summary, &mir);
    }
    if !contract_errors.is_empty() {
        return Err(render_test_errors(target, &contract_errors, short_mode));
    }
    let counts = summary.reachable_counts(&mir);
    let test_opts = proto_lower::LowerOptions {
        is_test_build: true,
    };
    let ghost_errors = proto_lower::check_alloc_none_ghosts(&mir, test_opts);
    if !ghost_errors.is_empty() {
        return Err(render_test_errors(target, &ghost_errors, short_mode));
    }
    lock::create_lockfile_if_missing(target, &checked.pkg_reports, true, short_mode);
    if crate::safety_net_enabled() {
        proto_lower::lower_module_safety_net(&mut mir, test_opts);
    } else {
        proto_lower::lower_module(&mut mir, test_opts);
    }
    mir.test_harness = true;
    let test_names = mir.tests.iter().map(|t| t.name.clone()).collect();
    let c_source = proto_cgen::emit_c(&mir);
    Ok((
        c_source,
        test_names,
        ProvedModule {
            mir,
            summary,
            counts,
        },
    ))
}

fn run_selected_tests(
    bin_path: &Path,
    target: &LoadedTarget,
    proved: &ProvedModule,
    selected: &[(usize, &str)],
) -> ExitCode {
    let mut passed = 0usize;
    let mut failed = 0usize;
    let mut trapped = 0usize;
    let trap_code = i32::from(proto_cgen::TRAP_EXIT_CODE);
    for &(idx, name) in selected {
        let out = match Command::new(bin_path)
            .arg(idx.to_string())
            .env(trap::TRAP_FRAMES_ENV, "1")
            .output()
        {
            Ok(o) => o,
            Err(e) => {
                println!("FAIL {name}");
                eprintln!("  failed to execute test runner: {e}");
                failed += 1;
                continue;
            }
        };
        if out.status.success() {
            println!("ok   {name}");
            passed += 1;
        } else if out.status.code() == Some(trap_code) {
            println!("TRAP {name}");
            print_failed_test_output(bin_path, target, proved, &out.stdout, &out.stderr);
            trapped += 1;
        } else {
            println!("FAIL {name}");
            print_failed_test_output(bin_path, target, proved, &out.stdout, &out.stderr);
            failed += 1;
        }
    }
    if trapped > 0 {
        println!("\n{passed} passed, {failed} failed, {trapped} trapped");
    } else {
        println!("\n{passed} passed, {failed} failed");
    }
    if failed == 0 && trapped == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

fn print_failed_test_output(
    bin_path: &Path,
    target: &LoadedTarget,
    proved: &ProvedModule,
    stdout: &[u8],
    stderr: &[u8],
) {
    let stderr_str = String::from_utf8_lossy(stderr);
    let mut err_offset: Option<usize> = None;
    let mut filtered_stderr = String::new();
    for line in stderr_str.lines() {
        if let Some(rest) = line.strip_prefix("proto-test-err-offset:") {
            err_offset = rest.trim().parse::<usize>().ok();
        } else {
            filtered_stderr.push_str(line);
            filtered_stderr.push('\n');
        }
    }
    let formatted_stderr = if filtered_stderr.contains("proto-trap-frames: ") {
        trap::format_trap_stderr(bin_path, target, Some(proved), &filtered_stderr)
    } else {
        filtered_stderr
    };
    if let Some(off) = err_offset {
        let entry = target.source_map.file_for_offset(off);
        let local_off = off.saturating_sub(entry.start);
        let (line, _) = line_col_of(target.source_map.slice_entry(entry), local_off);
        println!("  failed at {}:{line}", entry.name);
    }
    let stdout_str = String::from_utf8_lossy(stdout);
    if !stdout_str.is_empty() {
        println!("  stdout:");
        for line in stdout_str.lines() {
            println!("    {line}");
        }
    }
    if !formatted_stderr.is_empty() {
        println!("  stderr:");
        for line in formatted_stderr.lines() {
            println!("    {line}");
        }
    }
}
