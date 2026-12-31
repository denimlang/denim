//! Implementation of `denim test [path] [filter]`.

use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Output};

use denim_syntax::SyntaxError;

use crate::c_build::NativeBuild;
use crate::help;
use crate::lock;
use crate::platform::Platform;
use crate::target::{LoadedTarget, find_current_package_root, load_target_for_tests};
use crate::toolchain::Toolchain;
use crate::verbose::{self, StageLog};
use crate::{
    Backend, BuildMode, CFiles, ProvedModule, apply_mode_flag, check_llvm_flags,
    compile_c_with_clang, has_help_flag, line_col_of, prepare_out_dir, reject_quiet_with_output,
    trap,
};

struct TestArgs {
    target_arg: Option<String>,
    filter: Option<String>,
    short_mode: bool,
    verbose: bool,
    profile: bool,
    quiet: bool,
    mode: BuildMode,
    backend: Backend,
}

struct TestBuildPaths {
    c_path: PathBuf,
    obj_path: PathBuf,
    bin_path: PathBuf,
}

fn prepare_test_build_paths(
    path: &Path,
    target: &LoadedTarget,
    mode: BuildMode,
) -> Result<TestBuildPaths, String> {
    if let Some(ref root_dir) = target.root_dir {
        let stem = target.display_name.as_str();
        let out_dir = root_dir.join("out");
        let build_dir = out_dir.join(mode.dir_name()).join("build");
        prepare_out_dir(&out_dir)
            .map_err(|e| format!("cannot prepare `{}`: {e}", out_dir.display()))?;
        fs::create_dir_all(&build_dir)
            .map_err(|e| format!("cannot prepare `{}`: {e}", build_dir.display()))?;
        let bin_name = if cfg!(windows) {
            format!("{stem}-tests.exe")
        } else {
            format!("{stem}-tests")
        };
        return Ok(TestBuildPaths {
            c_path: build_dir.join(format!("{stem}-tests.c")),
            obj_path: build_dir.join(format!("{stem}-tests.o")),
            bin_path: build_dir.join(bin_name),
        });
    }
    let cache = crate::run_cache::RunCacheEntry::for_source(
        path,
        &format!("{}-tests", target.display_name),
        &target.cache_fingerprint,
        mode,
    )
    .map_err(|e| format!("cannot prepare build directory: {e}"))?;
    Ok(TestBuildPaths {
        c_path: cache.c_path(),
        obj_path: cache.obj_path(),
        bin_path: cache.bin_path,
    })
}

/// `denim test [--short] [-v|--verbose] [path] [filter]`: reads a file or package (defaulting to
/// the nearest enclosing package) including `[test-deps]`, verifies `package.lock`, creates
/// `package.lock` if missing, builds and runs matching `test` blocks under `out/build/`,
/// and refuses stale lockfiles, compile errors, or failing tests.
pub(crate) fn cmd_test(args: &[String]) -> ExitCode {
    if has_help_flag(args) {
        help::print_command_help("test");
        return ExitCode::SUCCESS;
    }
    let parsed = match parse_test_args(args) {
        Ok(v) => v,
        Err(code) => return code,
    };
    let path = match &parsed.target_arg {
        Some(p) => PathBuf::from(p),
        None => match find_current_package_root("test") {
            Ok(root) => root,
            Err(e) => {
                e.print("denim test");
                return ExitCode::from(1);
            }
        },
    };
    let (loaded, read_dur) = verbose::measure(|| load_target_for_tests(&path, parsed.short_mode));
    let target = match loaded {
        Ok(t) => t,
        Err(e) => {
            e.print("denim test");
            return ExitCode::from(1);
        }
    };
    let mut stages = StageLog::new(parsed.verbose, parsed.profile);
    stages.record_read(target.user_file_count, target.packages.len(), read_dur);
    if let Err(err) = lock::verify_existing_lockfile(&target) {
        stages.print_only();
        eprint!("{}", err.render_text());
        return ExitCode::from(1);
    }

    let host = crate::platform::Platform::Host;
    if let Err(diag) = crate::target::check_platform_listed(&target, host, parsed.short_mode) {
        stages.print_only();
        eprint!("{diag}");
        return ExitCode::from(1);
    }

    let CompiledTests {
        c_source,
        ll_source,
        test_names,
        proved,
        lower_dur,
    } = match compile_tests_to_c(&target, &parsed, &mut stages) {
        Ok(v) => v,
        Err(diag) => {
            stages.print_only();
            eprint!("{diag}");
            return ExitCode::from(1);
        }
    };

    let selected: Vec<(usize, &str)> = test_names
        .iter()
        .enumerate()
        .filter(|(_, name)| parsed.filter.as_deref().is_none_or(|f| name.contains(f)))
        .map(|(i, n)| (i, n.as_str()))
        .collect();

    if selected.is_empty() {
        stages.print_before_closing();
        if let Some(ref f) = parsed.filter {
            verbose::print_closing_stdout(&format!("0 tests matched `{f}`"), parsed.verbose);
            return ExitCode::from(1);
        }
        if !parsed.quiet {
            verbose::print_closing_stdout("0 tests found", parsed.verbose);
        }
        return ExitCode::SUCCESS;
    }

    let build = match prepare_test_build_paths(&path, &target, parsed.mode) {
        Ok(b) => b,
        Err(msg) => {
            stages.print_only();
            eprintln!("denim test: {msg}");
            return ExitCode::from(1);
        }
    };
    let (write_res, write_dur) = verbose::measure(|| fs::write(&build.c_path, &c_source));
    if let Err(e) = write_res {
        stages.print_only();
        eprintln!("denim test: cannot write `{}`: {e}", build.c_path.display());
        return ExitCode::from(1);
    }
    stages.record_wrote(&build.c_path, lower_dur + write_dur);
    let native = crate::c_build::plan(&proved.mir, &target);
    let tools = Toolchain::find();
    if let Err(code) = link_tests(
        &tools,
        &build,
        parsed.mode,
        &native,
        ll_source.as_deref(),
        &target,
        &mut stages,
    ) {
        stages.print_only();
        return code;
    }
    run_selected_tests(
        &tools,
        &build.bin_path,
        &target,
        &proved,
        &selected,
        &mut stages,
        &parsed,
    )
}

/// Compiles the C, and the IR beside it under `--backend=llvm`, and links the test binary.
fn link_tests(
    tools: &Toolchain,
    build: &TestBuildPaths,
    mode: BuildMode,
    native: &NativeBuild,
    ll_source: Option<&str>,
    target: &LoadedTarget,
    stages: &mut StageLog,
) -> Result<(), ExitCode> {
    let mut link = crate::c_build::compile(
        tools,
        "denim test",
        mode,
        Platform::Host,
        &build.c_path,
        native,
        target,
    )?;
    if let Some(ll) = ll_source {
        crate::c_build::compile_ll(
            tools,
            "denim test",
            mode,
            Platform::Host,
            &build.c_path,
            ll,
            &mut link,
        )?;
    }
    let files = CFiles {
        c: &build.c_path,
        obj: &build.obj_path,
        bin: &build.bin_path,
    };
    let cmds = compile_c_with_clang(tools, "denim test", mode, Platform::Host, &files, &link)?;
    stages.record_compiled_all(cmds);
    Ok(())
}

fn parse_test_args(args: &[String]) -> Result<TestArgs, ExitCode> {
    let mut short_mode = false;
    let mut verbose = false;
    let mut profile = false;
    let mut quiet = false;
    let mut mode_opt: Option<BuildMode> = None;
    let mut backend = Backend::C;
    let mut positionals: Vec<&str> = Vec::new();
    for arg in args {
        match arg.as_str() {
            "--short" => short_mode = true,
            "-v" | "--verbose" => verbose = true,
            "--profile" => profile = true,
            "--backend=llvm" => backend = Backend::Llvm,
            "-q" | "--quiet" => quiet = true,
            "--debug" => {
                apply_mode_flag("denim test", "test", &mut mode_opt, BuildMode::Debug)?;
            }
            "--release" => {
                apply_mode_flag("denim test", "test", &mut mode_opt, BuildMode::Release)?;
            }
            a if a.starts_with('-') => {
                eprintln!("denim test: unknown flag `{a}`\n\n  hint: run `denim help test`");
                return Err(ExitCode::from(2));
            }
            a => positionals.push(a),
        }
    }
    let (target_arg, filter) = match positionals.as_slice() {
        [] => (None, None),
        [only] => {
            if Path::new(only).exists() {
                (Some((*only).to_string()), None)
            } else {
                (None, Some((*only).to_string()))
            }
        }
        [path, filter] => (Some((*path).to_string()), Some((*filter).to_string())),
        _ => {
            eprintln!("denim test: too many arguments\n\n  hint: run `denim help test`");
            return Err(ExitCode::from(2));
        }
    };
    reject_quiet_with_output("denim test", "test", quiet, verbose, profile)?;
    let mode = mode_opt.unwrap_or(BuildMode::Debug);
    if backend == Backend::Llvm {
        check_llvm_flags("denim test", "test", Some(mode), Platform::Host, false)?;
    }
    Ok(TestArgs {
        backend,
        quiet,
        target_arg,
        filter,
        short_mode,
        verbose,
        profile,
        mode,
    })
}

fn render_test_errors(target: &LoadedTarget, errs: &[SyntaxError], short_mode: bool) -> String {
    let color = help::stderr_color();
    let rendered = target
        .source_map
        .render_errors_colored(errs, short_mode, color);
    let closing = help::format_closing_line(&target.display_name, errs.len(), true);
    help::wrap_message_output(&rendered, short_mode, Some(&closing))
}

struct CompiledTests {
    c_source: String,
    /// With `--backend=llvm`, the IR beside `c_source`, which is then its companion.
    ll_source: Option<String>,
    test_names: Vec<String>,
    proved: ProvedModule,
    lower_dur: std::time::Duration,
}

fn compile_tests_to_c(
    target: &LoadedTarget,
    args: &TestArgs,
    stages: &mut StageLog,
) -> Result<CompiledTests, String> {
    let (short_mode, quiet) = (args.short_mode, args.quiet);
    if !target.parse_errors.is_empty() {
        let mut errs = target.parse_errors.clone();
        errs.extend(crate::partial_check::errors_in_the_rest(
            target, true, true, stages,
        ));
        errs.sort_by_key(|e| (e.span.start, e.span.end));
        return Err(render_test_errors(target, &errs, short_mode));
    }
    let source = target.source_map.combined();
    let checked = crate::run_sema_checked(target, true, stages);
    if !checked.errors.is_empty() {
        let errs: Vec<SyntaxError> = checked
            .errors
            .iter()
            .map(denim_sema::SemaError::to_syntax_error)
            .collect();
        return Err(render_test_errors(target, &errs, short_mode));
    }
    let unproved_is_error = target
        .manifest
        .as_ref()
        .is_some_and(|m| m.checks.unproved == denim_pkg::UnprovedMode::Error);
    let (mut mir, mir_dur) = verbose::measure(|| {
        let mut mir = denim_mir::lower_with_options(
            &target.display_name,
            source,
            &checked.module,
            denim_mir::LowerOptions {
                check_termination: unproved_is_error,
                check_std_termination: false,
            },
        );
        mir.test_harness = true;
        mir.source_files = crate::mir_source_files(&target.source_map);
        mir
    });
    stages.record_lowered_mir(mir.functions.len(), mir_dur);
    denim_lower::insert_drops(&mut mir);
    mir.clear_unused_std_bodies();
    let (check_errors, lend_dur) = verbose::measure(|| denim_check::check_module(source, &mut mir));
    stages.record_verified(mir.functions.len(), lend_dur);
    if !check_errors.is_empty() {
        let errs = crate::report::check_errors_to_syntax_errors(source, &mir, &check_errors);
        return Err(render_test_errors(target, &errs, short_mode));
    }
    let (prove_res, prove_dur) = verbose::measure(|| crate::prove_and_certify(&mut mir, true));
    let summary = prove_res?;
    let counts = summary.reachable_counts(&mir);
    stages.record_proved(
        counts,
        summary.fn_times.clone(),
        summary.cached_fns,
        summary.total_fns,
        prove_dur,
    );
    let post_errors =
        crate::collect_post_prove_errors(source, &summary, &mir, true, true, unproved_is_error);
    if !post_errors.is_empty() {
        return Err(render_test_errors(target, &post_errors, short_mode));
    }
    if !quiet && !checked.hints.is_empty() {
        let hints: Vec<SyntaxError> = checked
            .hints
            .iter()
            .map(denim_sema::SemaError::to_syntax_error)
            .collect();
        let rendered =
            target
                .source_map
                .render_errors_colored(&hints, short_mode, help::stderr_color());
        eprint!("{}", help::wrap_message_output(&rendered, short_mode, None));
    }
    let test_opts = denim_lower::LowerOptions {
        is_test_build: true,
        ..denim_lower::LowerOptions::default()
    };
    lock::create_lockfile_if_missing(target, &checked.pkg_reports, true, short_mode);
    let (emitted, lower_dur) = verbose::measure(|| {
        if crate::safety_net_enabled() {
            denim_lower::lower_module_safety_net(&mut mir, test_opts);
        } else {
            denim_lower::lower_module(&mut mir, test_opts);
        }
        mir.test_harness = true;
        match args.backend {
            Backend::C => Ok((denim_cgen::emit_c(&mir), None)),
            Backend::Llvm => {
                denim_cgen::emit_llvm(&mir).map(|program| (program.companion_c, Some(program.ll)))
            }
        }
    });
    let (c_source, ll_source) =
        emitted.map_err(|unsupported| crate::llvm_unsupported(target, &unsupported))?;
    let test_names = mir.tests.iter().map(|t| t.name.clone()).collect();
    Ok(CompiledTests {
        c_source,
        ll_source,
        test_names,
        proved: ProvedModule {
            mir,
            summary,
            counts,
        },
        lower_dur,
    })
}

fn run_selected_tests(
    tools: &Toolchain,
    bin_path: &Path,
    target: &LoadedTarget,
    proved: &ProvedModule,
    selected: &[(usize, &str)],
    stages: &mut StageLog,
    args: &TestArgs,
) -> ExitCode {
    let ((passed, failed, trapped), test_dur) = verbose::measure(|| {
        let mut passed = 0usize;
        let mut failed = 0usize;
        let mut trapped = 0usize;
        let trap_code = i32::from(denim_cgen::TRAP_EXIT_CODE);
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
                if !args.quiet {
                    println!("ok   {name}");
                }
                passed += 1;
            } else if out.status.code() == Some(trap_code) {
                println!("TRAP {name}");
                print_failed_test_output(tools, bin_path, target, proved, &out);
                trapped += 1;
            } else {
                println!("FAIL {name}");
                print_failed_test_output(tools, bin_path, target, proved, &out);
                failed += 1;
            }
        }
        (passed, failed, trapped)
    });
    let _ = std::io::stdout().flush();
    stages.record_ran_tests(selected.len(), passed, failed, trapped, test_dur);
    stages.print_only();
    let summary = if trapped > 0 {
        format!("{passed} passed, {failed} failed, {trapped} trapped")
    } else {
        format!("{passed} passed, {failed} failed")
    };
    if !args.quiet {
        println!(
            "\n{}",
            verbose::format_closing_line_stdout(&summary, args.verbose, help::stdout_color())
        );
    }
    if failed == 0 && trapped == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

fn print_failed_test_output(
    tools: &Toolchain,
    bin_path: &Path,
    target: &LoadedTarget,
    proved: &ProvedModule,
    out: &Output,
) {
    let stderr_str = String::from_utf8_lossy(&out.stderr);
    let mut err_offset: Option<usize> = None;
    let mut filtered_stderr = String::new();
    for line in stderr_str.lines() {
        if let Some(rest) = line.strip_prefix("denim-test-err-offset:") {
            err_offset = rest.trim().parse::<usize>().ok();
        } else {
            filtered_stderr.push_str(line);
            filtered_stderr.push('\n');
        }
    }
    let formatted_stderr = if filtered_stderr.contains("denim-trap-frames: ") {
        trap::format_trap_stderr(tools, bin_path, target, Some(proved), &filtered_stderr)
    } else {
        filtered_stderr
    };
    if let Some(off) = err_offset {
        let entry = target.source_map.file_for_offset(off);
        let local_off = off.saturating_sub(entry.start);
        let (line, _) = line_col_of(target.source_map.slice_entry(entry), local_off);
        println!("  failed at {}:{line}", entry.name);
    }
    let stdout_str = String::from_utf8_lossy(&out.stdout);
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
