//! The `denim` command: checks, builds, runs, and reports proofs for Denim source files.

mod actions;
mod c_build;
mod c_pkg;
mod cc;
mod complete;
mod cursor;
mod definition;
mod guard_action;
mod help;
mod hover;
mod json_out;
mod lock;
mod package_file;
mod panel;
mod partial_check;
mod pkg_cmds;
mod platform;
mod profile;
mod report;
mod review;
mod rt_cache;
mod run_cache;
mod target;
mod test_runner;
mod toolchain;
mod trap;
mod type_names;
mod verbose;

use crate::platform::Platform;
use crate::toolchain::{Step, Toolchain};
use std::fs;
use std::io::{IsTerminal as _, Read as _, Write as _};

use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::Instant;

use denim_mir::MirModule;
use denim_prove::{CheckReportEntry, ProofCounts, ProofSummary};
use denim_syntax::SyntaxError;

use self::target::{
    LoadedTarget, collect_pkg_src_pk_paths, find_current_package_root, load_target,
    load_target_with_stdin,
};

pub(crate) fn has_help_flag(args: &[String]) -> bool {
    args.iter().any(|a| a == "--help" || a == "-h")
}

fn main() -> ExitCode {
    let raw_args: Vec<std::ffi::OsString> = std::env::args_os().skip(1).collect();
    let Some(first) = raw_args.first() else {
        help::print_overview();
        return ExitCode::SUCCESS;
    };
    let cmd = first.to_string_lossy();
    if cmd == "run" {
        return cmd_run(&raw_args[1..]);
    }
    if cmd == "cc" {
        return cc::cmd_cc(&raw_args[1..]);
    }
    let args: Vec<String> = raw_args
        .iter()
        .skip(1)
        .map(|a| a.to_string_lossy().into_owned())
        .collect();
    match cmd.as_ref() {
        "--help" | "-h" => {
            help::print_overview();
            ExitCode::SUCCESS
        }
        "help" => cmd_help(&args),
        "version" if has_help_flag(&args) => {
            help::print_command_help("version");
            ExitCode::SUCCESS
        }
        "version" | "--version" | "-V" => cmd_version(&args),
        "new" => pkg_cmds::cmd_new(&args),
        "build" => cmd_build(&args),
        "test" => test_runner::cmd_test(&args),
        "update" => pkg_cmds::cmd_update(&args),
        "check" => cmd_check(&args),
        "report" => cmd_report(&args),
        "review" => review::cmd_review(&args),
        "fmt" => cmd_fmt(&args),
        "fix" => cmd_fix(&args),
        other => {
            help::print_unknown_command(other, &args);
            ExitCode::from(2)
        }
    }
}

fn cmd_version(args: &[String]) -> ExitCode {
    for arg in args {
        if is_mode_flag(arg) {
            return reject_mode_flag("denim version", arg);
        }
    }
    help::print_version();
    ExitCode::SUCCESS
}

/// `denim help [command]`: shows help, argument and details of that particular command
fn cmd_help(args: &[String]) -> ExitCode {
    for arg in args {
        if is_mode_flag(arg) {
            return reject_mode_flag("denim help", arg);
        }
    }
    match args {
        [] => {
            help::print_overview();
            ExitCode::SUCCESS
        }
        [cmd] => {
            if help::print_command_help(cmd) {
                ExitCode::SUCCESS
            } else {
                help::print_unknown_command(cmd, &[]);
                ExitCode::from(2)
            }
        }
        _ => {
            eprintln!("denim help: too many arguments\n\n  hint: run `denim help`");
            ExitCode::from(2)
        }
    }
}

pub(crate) struct ProvedModule {
    pub(crate) mir: MirModule,
    pub(crate) summary: ProofSummary,
    pub(crate) counts: ProofCounts,
}

pub(crate) struct CheckOutcome {
    pub(crate) errors: Vec<SyntaxError>,
    pub(crate) hints: Vec<SyntaxError>,
    pub(crate) proved: Option<ProvedModule>,
    /// The typed module, when the source parsed.
    pub(crate) module: Option<denim_sema::hir::HirModule>,
    pub(crate) pkg_reports: std::collections::HashMap<String, denim_sema::PackageReport>,
}

pub(crate) enum PipelineError {
    Lock(lock::LockError),
    Internal(String),
}

impl PipelineError {
    pub(crate) fn render_text(&self) -> String {
        match self {
            Self::Lock(err) => err.render_text(),
            Self::Internal(msg) => msg.clone(),
        }
    }
}

pub(crate) fn collect_post_prove_errors(
    source: &str,
    summary: &ProofSummary,
    mir: &MirModule,
    is_test_build: bool,
    enforce_unproved: bool,
    unproved_is_error: bool,
) -> Vec<SyntaxError> {
    let mut errors = report::collect_contract_error_diags(summary, mir);
    if errors.is_empty() {
        errors = denim_lower::check_alloc_none_ghosts(
            mir,
            denim_lower::LowerOptions {
                is_test_build,
                ..denim_lower::LowerOptions::default()
            },
        );
    }
    if errors.is_empty() && enforce_unproved && unproved_is_error {
        errors = report::collect_unproved_error_diags(source, summary, mir);
    }
    errors
}

pub(crate) fn run_sema_checked(
    target: &LoadedTarget,
    is_test_build: bool,
    stages: &mut verbose::StageLog,
) -> denim_sema::CheckResult {
    let source = target.source_map.combined();
    let oom_error = target
        .manifest
        .as_ref()
        .is_some_and(|m| m.checks.oom == denim_pkg::OomMode::Error);
    let (checked, check_dur) = verbose::measure(|| {
        denim_sema::check_workspace_with_options(
            source,
            &target.packages,
            denim_sema::WorkspaceOptions {
                oom_error,
                is_test_build,
                std_offsets: target.std_offsets.clone(),
                std_sources: Vec::new(),
            },
        )
    });
    let type_count =
        checked.module.structs.len() + checked.module.enums.len() + checked.module.distincts.len();
    stages.record_checked(checked.module.functions.len(), type_count, check_dur);
    panel::checked(checked.module.functions.len());
    checked
}

pub(crate) fn run_check_pipeline(
    target: &LoadedTarget,
    enforce_unproved: bool,
    lock_mode: lock::LockMode,
    force_evidence: bool,
    is_test_build: bool,
    stages: &mut verbose::StageLog,
) -> Result<CheckOutcome, PipelineError> {
    if lock_mode == lock::LockMode::VerifyOrCreate {
        lock::verify_existing_lockfile(target).map_err(PipelineError::Lock)?;
    }
    if !target.parse_errors.is_empty() {
        let mut errors = target.parse_errors.clone();
        errors.extend(partial_check::errors_in_the_rest(
            target,
            enforce_unproved,
            is_test_build,
            stages,
        ));
        errors.sort_by_key(|e| (e.span.start, e.span.end));
        return Ok(CheckOutcome {
            errors,
            hints: Vec::new(),
            proved: None,
            module: None,
            pkg_reports: std::collections::HashMap::new(),
        });
    }
    let source = target.source_map.combined();
    let checked = run_sema_checked(target, is_test_build, stages);
    let hints: Vec<SyntaxError> = checked
        .hints
        .iter()
        .map(denim_sema::SemaError::to_syntax_error)
        .collect();
    if !checked.errors.is_empty() {
        let errors: Vec<SyntaxError> = checked
            .errors
            .iter()
            .map(denim_sema::SemaError::to_syntax_error)
            .collect();
        return Ok(CheckOutcome {
            errors,
            hints: Vec::new(),
            proved: None,
            module: Some(checked.module),
            pkg_reports: checked.pkg_reports,
        });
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
        mir.source_files = mir_source_files(&target.source_map);
        mir
    });
    stages.record_lowered_mir(mir.functions.len(), mir_dur);
    denim_lower::insert_drops(&mut mir);
    mir.clear_unused_std_bodies();
    let (check_errors, lend_dur) = verbose::measure(|| denim_check::check_module(source, &mut mir));
    stages.record_verified(mir.functions.len(), lend_dur);
    if !check_errors.is_empty() {
        let errors = report::check_errors_to_syntax_errors(source, &mir, &check_errors);
        return Ok(CheckOutcome {
            errors,
            hints,
            proved: None,
            module: Some(checked.module),
            pkg_reports: checked.pkg_reports,
        });
    }
    let need_evidence = force_evidence || !enforce_unproved || unproved_is_error;
    let (prove_res, prove_dur) = verbose::measure(|| prove_and_certify(&mut mir, need_evidence));
    let summary = prove_res.map_err(PipelineError::Internal)?;
    let counts = summary.reachable_counts(&mir);
    stages.record_proved(
        counts,
        summary.fn_times.clone(),
        summary.cached_fns,
        summary.total_fns,
        prove_dur,
    );
    let errors = collect_post_prove_errors(
        source,
        &summary,
        &mir,
        is_test_build,
        enforce_unproved,
        unproved_is_error,
    );
    if errors.is_empty() && lock_mode == lock::LockMode::VerifyOrCreate {
        lock::create_lockfile_if_missing(target, &checked.pkg_reports, is_test_build, false);
    }
    Ok(CheckOutcome {
        errors,
        hints,
        proved: Some(ProvedModule {
            mir,
            summary,
            counts,
        }),
        module: Some(checked.module),
        pkg_reports: checked.pkg_reports,
    })
}

fn render_stderr_outcome(
    target: &LoadedTarget,
    hints: &[SyntaxError],
    errors: &[SyntaxError],
    short_mode: bool,
    not_built: bool,
) -> (Option<String>, Option<String>) {
    let color = help::stderr_color();
    if errors.is_empty() {
        if hints.is_empty() {
            return (None, None);
        }
        let rendered = target
            .source_map
            .render_errors_colored(hints, short_mode, color);
        return (
            Some(help::wrap_message_output(&rendered, short_mode, None)),
            None,
        );
    }
    let mut body = String::new();
    if !hints.is_empty() {
        body.push_str(
            &target
                .source_map
                .render_errors_colored(hints, short_mode, color),
        );
        body.push_str(if short_mode { "\n" } else { "\n\n" });
    }
    body.push_str(
        &target
            .source_map
            .render_errors_colored(errors, short_mode, color),
    );
    let closing = help::format_closing_line(&target.display_name, errors.len(), not_built);
    (
        None,
        Some(help::wrap_message_output(&body, short_mode, Some(&closing))),
    )
}

fn check_and_prove_target_with_hints(
    target: &LoadedTarget,
    short_mode: bool,
    enforce_unproved: bool,
    not_built: bool,
    quiet: bool,
    stages: &mut verbose::StageLog,
) -> Result<(ProvedModule, Option<String>), String> {
    let outcome = run_check_pipeline(
        target,
        enforce_unproved,
        lock::LockMode::VerifyOrCreate,
        false,
        false,
        stages,
    )
    .map_err(|e| e.render_text())?;
    // `-q` leaves hints out of an error report. Without errors they are still rendered,
    // unprinted, so that `run` can cache them for a later run that is not quiet.
    let hints = if quiet && !outcome.errors.is_empty() {
        &[][..]
    } else {
        &outcome.hints
    };
    let (hints_out, errors_out) =
        render_stderr_outcome(target, hints, &outcome.errors, short_mode, not_built);
    if let Some(ref h) = hints_out
        && !quiet
    {
        panel::print_above(|| eprint!("{h}"));
    }
    if let Some(e) = errors_out {
        return Err(e);
    }
    Ok((
        outcome
            .proved
            .expect("check pipeline with no errors always produces a proved module"),
        hints_out,
    ))
}

fn check_and_prove_target(
    target: &LoadedTarget,
    short_mode: bool,
    enforce_unproved: bool,
    not_built: bool,
    quiet: bool,
) -> Result<ProvedModule, String> {
    let mut stages = verbose::StageLog::disabled();
    check_and_prove_target_opts(
        target,
        short_mode,
        enforce_unproved,
        lock::LockMode::VerifyOrCreate,
        not_built,
        quiet,
        &mut stages,
    )
}

fn check_and_prove_target_opts(
    target: &LoadedTarget,
    short_mode: bool,
    enforce_unproved: bool,
    lock_mode: lock::LockMode,
    not_built: bool,
    quiet: bool,
    stages: &mut verbose::StageLog,
) -> Result<ProvedModule, String> {
    let outcome = run_check_pipeline(target, enforce_unproved, lock_mode, false, false, stages)
        .map_err(|e| e.render_text())?;
    let hints = if quiet { &[][..] } else { &outcome.hints };
    let (hints_out, errors_out) =
        render_stderr_outcome(target, hints, &outcome.errors, short_mode, not_built);
    if let Some(h) = hints_out {
        panel::print_above(|| eprint!("{h}"));
    }
    if let Some(e) = errors_out {
        return Err(e);
    }
    Ok(outcome
        .proved
        .expect("check pipeline with no errors always produces a proved module"))
}

pub(crate) fn mir_source_files(
    source_map: &denim_syntax::SourceMap,
) -> Vec<denim_mir::MirSourceFile> {
    let combined = source_map.combined().as_bytes();
    source_map
        .entries()
        .iter()
        .map(|entry| {
            let start_line = combined[..entry.start]
                .iter()
                .filter(|&&b| b == b'\n')
                .count() as u32
                + 1;
            denim_mir::MirSourceFile {
                name: entry.name.clone(),
                start: entry.start,
                end: entry.end,
                start_line,
            }
        })
        .collect()
}

pub(crate) fn prove_and_certify(
    mir: &mut denim_mir::MirModule,
    need_evidence: bool,
) -> Result<denim_prove::ProofSummary, String> {
    let mut store = denim_prove::ProofStore::open_default();
    let (mut summary, mut cert) = denim_prove::prove_module_with_progress(
        mir,
        &mut store,
        need_evidence,
        &mut panel::prove_step,
    );
    if std::env::var_os("DENIM_TEST_CORRUPT_CERT").is_some() {
        denim_certify::corrupt_first_fact(&mut cert);
    }
    let cert_report = denim_certify::certify_module(mir, &cert);
    summary.sync_certified(mir);
    summary.assign_check_ids(mir);
    if cert_report.rejected_checks > 0 && std::env::var_os("DENIM_STRICT_CERTIFY").is_some() {
        let details: Vec<String> = cert_report
            .rejections
            .iter()
            .map(|r| format!("{}: {}", r.fn_name, r.reason))
            .collect();
        return Err(format!(
            "internal error: certificate verifier rejected {} check(s): {}\n",
            cert_report.rejected_checks,
            details.join("; ")
        ));
    }
    Ok(summary)
}

pub(crate) fn safety_net_enabled() -> bool {
    std::env::var_os("DENIM_SAFETY_NET").is_some()
}

struct CompiledC {
    c_source: String,
    /// With `--backend=llvm`, the IR beside `c_source`, which is then its companion.
    ll_source: Option<String>,
    counts: ProofCounts,
    unsafe_count: usize,
    c_call_count: usize,
    native: c_build::NativeBuild,
    hints: Option<String>,
    lower_dur: std::time::Duration,
}

pub(crate) fn llvm_unsupported(target: &LoadedTarget, unsupported: &str) -> String {
    format!(
        "{}: the llvm backend does not support {unsupported} yet\n  hint: leave out `--backend=llvm`\n",
        target.display_name
    )
}

fn compile_target_to_c(
    target: &LoadedTarget,
    platform: Platform,
    backend: Backend,
    short_mode: bool,
    quiet: bool,
    stages: &mut verbose::StageLog,
) -> Result<CompiledC, String> {
    target::check_platform_listed(target, platform, short_mode)?;
    let (mut proved, hints) =
        check_and_prove_target_with_hints(target, short_mode, true, true, quiet, stages)?;
    if proved.mir.entry_fn.is_none() {
        return Err(format!(
            "{}:1:1: no `main` function\n  hint: add `fn main() {{ ... }}`\n",
            target.display_name
        ));
    }
    let opts = denim_lower::LowerOptions {
        is_test_build: false,
        os: platform.os(),
    };
    panel::compiling();
    let (emitted, lower_dur) = verbose::measure(|| {
        if safety_net_enabled() {
            denim_lower::lower_module_safety_net(&mut proved.mir, opts);
        } else {
            denim_lower::lower_module(&mut proved.mir, opts);
        }
        match backend {
            Backend::C => Ok((denim_cgen::emit_c(&proved.mir), None)),
            Backend::Llvm => denim_cgen::emit_llvm(&proved.mir)
                .map(|program| (program.companion_c, Some(program.ll))),
        }
    });
    let (c_source, ll_source) =
        emitted.map_err(|unsupported| llvm_unsupported(target, &unsupported))?;
    Ok(CompiledC {
        c_source,
        ll_source,
        counts: proved.counts,
        unsafe_count: proved.mir.own_unsafe_sites().count(),
        c_call_count: proved.mir.c_bindings.calls.len(),
        native: c_build::plan(&proved.mir, target),
        hints,
        lower_dur,
    })
}

fn display_target(path: &Path) -> String {
    path.file_name()
        .and_then(|s| s.to_str())
        .map_or_else(|| path.display().to_string(), ToString::to_string)
}

pub(crate) fn line_col_of(source: &str, byte_offset: usize) -> (u32, u32) {
    let clamped = byte_offset.min(source.len());
    let prefix = &source.as_bytes()[..clamped];
    let line = prefix.iter().filter(|&&b| b == b'\n').count() + 1;
    let line_start = prefix
        .iter()
        .rposition(|&b| b == b'\n')
        .map_or(0, |pos| pos + 1);
    let col = source[line_start..clamped].chars().count() + 1;
    (
        u32::try_from(line).unwrap_or(u32::MAX),
        u32::try_from(col).unwrap_or(u32::MAX),
    )
}

fn parse_report_target(raw: &str) -> (&str, Option<(u32, Option<u32>)>) {
    if let Some((prefix, last_str)) = raw.rsplit_once(':')
        && let Ok(last_num) = last_str.parse::<u32>()
        && !prefix.is_empty()
    {
        if let Some((file_part, line_str)) = prefix.rsplit_once(':')
            && let Ok(line) = line_str.parse::<u32>()
            && !file_part.is_empty()
        {
            return (file_part, Some((line, Some(last_num))));
        }
        if !Path::new(raw).exists() {
            return (prefix, Some((last_num, None)));
        }
    }
    (raw, None)
}

struct OptionalFileArgs<'a> {
    raw_path: Option<&'a str>,
    short_mode: bool,
    verbose: bool,
    profile: bool,
    quiet: bool,
    mode: BuildMode,
    backend: Backend,
}

fn parse_optional_file_args<'a>(
    cmd: &str,
    help_cmd: &str,
    args: &'a [String],
    extra_arg_hint: Option<&str>,
    default_mode: Option<BuildMode>,
) -> Result<OptionalFileArgs<'a>, ExitCode> {
    let mut short_mode = false;
    let mut verbose = false;
    let mut profile = false;
    let mut quiet = false;
    let mut mode_opt: Option<BuildMode> = None;
    let mut file_arg: Option<&'a str> = None;
    let mut backend = Backend::C;
    for arg in args {
        match arg.as_str() {
            "--backend=llvm" if default_mode.is_some() => backend = Backend::Llvm,
            "--short" => short_mode = true,
            "-v" | "--verbose" => verbose = true,
            "--profile" => profile = true,
            // `report` shares this parser and has no quiet form; only `run` sets a mode.
            "-q" | "--quiet" if default_mode.is_some() => quiet = true,
            "--debug" | "--release" => {
                if default_mode.is_none() {
                    return Err(reject_mode_flag(cmd, arg));
                }
                let next = if arg == "--debug" {
                    BuildMode::Debug
                } else {
                    BuildMode::Release
                };
                apply_mode_flag(cmd, help_cmd, &mut mode_opt, next)?;
            }
            a if a.starts_with('-') => {
                eprintln!("{cmd}: unknown flag `{a}`\n\n  hint: run `denim help {help_cmd}`");
                return Err(ExitCode::from(2));
            }
            a if file_arg.is_none() => file_arg = Some(a),
            other => {
                if let Some(hint) = extra_arg_hint {
                    eprintln!("{cmd}: unexpected argument `{other}`\n\n  hint: {hint}");
                } else {
                    eprintln!(
                        "{cmd}: unexpected argument `{other}`\n\n  hint: run `denim help {help_cmd}`"
                    );
                }
                return Err(ExitCode::from(2));
            }
        }
    }
    reject_quiet_with_output(cmd, help_cmd, quiet, verbose, profile)?;
    let mode = mode_opt.or(default_mode).unwrap_or(BuildMode::Debug);
    if backend == Backend::Llvm {
        check_llvm_flags(cmd, help_cmd, Some(mode), Platform::Host, false)?;
    }
    Ok(OptionalFileArgs {
        backend,
        quiet,
        raw_path: file_arg,
        short_mode,
        verbose,
        profile,
        mode,
    })
}

struct CheckArgs<'a> {
    raw_path: Option<&'a str>,
    short_mode: bool,
    json_mode: bool,
    meta_mode: bool,
    from_stdin: bool,
    verbose: bool,
    profile: bool,
    quiet: bool,
    complete_pos: Option<(usize, usize)>,
    definition_pos: Option<(usize, usize)>,
    hover_pos: Option<(usize, usize)>,
    actions_pos: Option<(usize, usize)>,
}

fn parse_line_col_pos(raw: &str) -> Option<(usize, usize)> {
    let (line_s, col_s) = raw.split_once(':')?;
    let line: usize = line_s.parse().ok()?;
    let col: usize = col_s.parse().ok()?;
    (line > 0 && col > 0).then_some((line, col))
}

fn parse_check_args<'a>(args: &'a [String]) -> Result<CheckArgs<'a>, ExitCode> {
    let mut short_mode = false;
    let mut json_mode = false;
    let mut meta_mode = false;
    let mut from_stdin = false;
    let mut verbose = false;
    let mut profile = false;
    let mut quiet = false;
    let mut complete_pos: Option<(usize, usize)> = None;
    let mut definition_pos: Option<(usize, usize)> = None;
    let mut hover_pos: Option<(usize, usize)> = None;
    let mut actions_pos: Option<(usize, usize)> = None;
    let mut file_arg: Option<&'a str> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--short" => short_mode = true,
            "--json" => json_mode = true,
            "--meta" => meta_mode = true,
            "--stdin" => from_stdin = true,
            "-v" | "--verbose" => verbose = true,
            "--profile" => profile = true,
            "-q" | "--quiet" => quiet = true,
            "--complete" => {
                i += 1;
                let Some(pos_raw) = args.get(i) else {
                    eprintln!("denim check: `--complete` requires `<line>:<col>`");
                    return Err(ExitCode::from(2));
                };
                let Some(pos) = parse_line_col_pos(pos_raw) else {
                    eprintln!("denim check: invalid `--complete` position `{pos_raw}`");
                    return Err(ExitCode::from(2));
                };
                complete_pos = Some(pos);
            }
            "--definition" => {
                i += 1;
                let Some(pos_raw) = args.get(i) else {
                    eprintln!("denim check: `--definition` requires `<line>:<col>`");
                    return Err(ExitCode::from(2));
                };
                let Some(pos) = parse_line_col_pos(pos_raw) else {
                    eprintln!("denim check: invalid `--definition` position `{pos_raw}`");
                    return Err(ExitCode::from(2));
                };
                definition_pos = Some(pos);
            }
            "--hover" => {
                i += 1;
                let Some(pos_raw) = args.get(i) else {
                    eprintln!("denim check: `--hover` requires `<line>:<col>`");
                    return Err(ExitCode::from(2));
                };
                let Some(pos) = parse_line_col_pos(pos_raw) else {
                    eprintln!("denim check: invalid `--hover` position `{pos_raw}`");
                    return Err(ExitCode::from(2));
                };
                hover_pos = Some(pos);
            }
            "--actions" => {
                i += 1;
                let Some(pos_raw) = args.get(i) else {
                    eprintln!("denim check: `--actions` requires `<line>:<col>`");
                    return Err(ExitCode::from(2));
                };
                let Some(pos) = parse_line_col_pos(pos_raw) else {
                    eprintln!("denim check: invalid `--actions` position `{pos_raw}`");
                    return Err(ExitCode::from(2));
                };
                actions_pos = Some(pos);
            }
            a if is_mode_flag(a) => {
                return Err(reject_mode_flag("denim check", a));
            }
            a if a.starts_with('-') => {
                eprintln!("denim check: unknown flag `{a}`\n\n  hint: run `denim help check`");
                return Err(ExitCode::from(2));
            }
            a if file_arg.is_none() => file_arg = Some(a),
            other => {
                eprintln!(
                    "denim check: unexpected argument `{other}`\n\n  hint: run `denim help check`"
                );
                return Err(ExitCode::from(2));
            }
        }
        i += 1;
    }
    reject_quiet_with_output("denim check", "check", quiet, verbose, profile)?;
    Ok(CheckArgs {
        quiet,
        raw_path: file_arg,
        short_mode,
        json_mode,
        meta_mode,
        from_stdin,
        verbose,
        profile,
        complete_pos,
        definition_pos,
        hover_pos,
        actions_pos,
    })
}

fn read_stdin_string(cmd: &str) -> Result<String, ExitCode> {
    let mut buf = String::new();
    if let Err(e) = std::io::stdin().read_to_string(&mut buf) {
        eprintln!("{cmd}: cannot read stdin: {e}");
        return Err(ExitCode::from(1));
    }
    Ok(buf)
}

fn resolve_target_path(cmd: &str, raw_path: Option<&str>) -> Result<PathBuf, ExitCode> {
    match raw_path {
        Some(p) => Ok(PathBuf::from(p)),
        None => match find_current_package_root(cmd.strip_prefix("denim ").unwrap_or(cmd)) {
            Ok(root) => Ok(root),
            Err(e) => {
                e.print(cmd);
                Err(ExitCode::from(1))
            }
        },
    }
}

fn run_check_complete(parsed: &CheckArgs<'_>, line: usize, col: usize) -> ExitCode {
    let path = if parsed.from_stdin && parsed.raw_path.is_none() {
        PathBuf::from("<stdin>")
    } else {
        match resolve_target_path("denim check", parsed.raw_path) {
            Ok(p) => p,
            Err(code) => return code,
        }
    };
    let stdin_src = if parsed.from_stdin {
        match read_stdin_string("denim check") {
            Ok(s) => Some(s),
            Err(code) => return code,
        }
    } else {
        None
    };
    print!(
        "{}",
        complete::run_complete_json(&path, stdin_src, parsed.short_mode, line, col)
    );
    ExitCode::SUCCESS
}

fn run_check_definition(parsed: &CheckArgs<'_>, line: usize, col: usize) -> ExitCode {
    let path = if parsed.from_stdin && parsed.raw_path.is_none() {
        PathBuf::from("<stdin>")
    } else {
        match resolve_target_path("denim check", parsed.raw_path) {
            Ok(p) => p,
            Err(code) => return code,
        }
    };
    let stdin_src = if parsed.from_stdin {
        match read_stdin_string("denim check") {
            Ok(s) => Some(s),
            Err(code) => return code,
        }
    } else {
        None
    };
    print!(
        "{}",
        definition::run_definition_json(&path, stdin_src, parsed.short_mode, line, col)
    );
    ExitCode::SUCCESS
}

fn run_check_hover(parsed: &CheckArgs<'_>, line: usize, col: usize) -> ExitCode {
    let path = if parsed.from_stdin && parsed.raw_path.is_none() {
        PathBuf::from("<stdin>")
    } else {
        match resolve_target_path("denim check", parsed.raw_path) {
            Ok(p) => p,
            Err(code) => return code,
        }
    };
    let stdin_src = if parsed.from_stdin {
        match read_stdin_string("denim check") {
            Ok(s) => Some(s),
            Err(code) => return code,
        }
    } else {
        None
    };
    let mut stages = verbose::StageLog::new(parsed.verbose, parsed.profile);
    print!(
        "{}",
        hover::run_hover_json(&path, stdin_src, parsed.short_mode, line, col, &mut stages,)
    );
    stages.print_only();
    ExitCode::SUCCESS
}

fn run_check_actions(parsed: &CheckArgs<'_>, line: usize, col: usize) -> ExitCode {
    let path = if parsed.from_stdin && parsed.raw_path.is_none() {
        PathBuf::from("<stdin>")
    } else {
        match resolve_target_path("denim check", parsed.raw_path) {
            Ok(p) => p,
            Err(code) => return code,
        }
    };
    let stdin_src = if parsed.from_stdin {
        match read_stdin_string("denim check") {
            Ok(s) => Some(s),
            Err(code) => return code,
        }
    } else {
        None
    };
    print!(
        "{}",
        actions::run_actions_json(&path, stdin_src, parsed.short_mode, line, col)
    );
    ExitCode::SUCCESS
}

/// `denim check [--short] [--json] [--stdin] [path]`: reads a file, package, or stdin,
/// verifies any existing `package.lock`, creates `package.lock` when missing (not for stdin),
/// prints proof counts or JSON diagnostics, and refuses stale lockfiles, invalid flags, or compile errors.
fn cmd_check(args: &[String]) -> ExitCode {
    if has_help_flag(args) {
        help::print_command_help("check");
        return ExitCode::SUCCESS;
    }
    let parsed = match parse_check_args(args) {
        Ok(v) => v,
        Err(code) => return code,
    };
    if parsed.meta_mode {
        print!("{}", complete::run_meta_json());
        return ExitCode::SUCCESS;
    }
    if let Some((line, col)) = parsed.complete_pos {
        return run_check_complete(&parsed, line, col);
    }
    if let Some((line, col)) = parsed.definition_pos {
        return run_check_definition(&parsed, line, col);
    }
    if let Some((line, col)) = parsed.hover_pos {
        return run_check_hover(&parsed, line, col);
    }
    if let Some((line, col)) = parsed.actions_pos {
        return run_check_actions(&parsed, line, col);
    }
    let started = Instant::now();
    let (loaded, read_dur) = if parsed.from_stdin {
        let mut stdin_src = String::new();
        if let Err(e) = std::io::stdin().read_to_string(&mut stdin_src) {
            if parsed.json_mode {
                let top_file = parsed.raw_path.unwrap_or("<stdin>");
                print!(
                    "{}",
                    json_out::render_plain_error_json(
                        top_file,
                        top_file,
                        None,
                        &format!("cannot read stdin: {e}"),
                        None
                    )
                );
            } else {
                eprintln!("denim check: cannot read stdin: {e}");
            }
            return ExitCode::from(1);
        }
        verbose::measure(|| match parsed.raw_path {
            Some(raw) => load_target_with_stdin(Path::new(raw), stdin_src, parsed.short_mode),
            None => Ok(target::load_stdin_only(stdin_src)),
        })
    } else {
        verbose::measure(|| match parsed.raw_path {
            Some(raw) => load_target(Path::new(raw), parsed.short_mode),
            None => find_current_package_root("check")
                .and_then(|root| load_target(&root, parsed.short_mode)),
        })
    };
    let target = match loaded {
        Ok(t) => t,
        Err(e) => {
            if parsed.json_mode {
                let top_hint = parsed
                    .raw_path
                    .map(|p| target::normalize_display_path(Path::new(p)));
                print!(
                    "{}",
                    json_out::render_load_error_json(top_hint.as_deref(), &e)
                );
            } else {
                e.print("denim check");
            }
            return ExitCode::from(1);
        }
    };
    let mut stages = verbose::StageLog::new(parsed.verbose, parsed.profile);
    stages.record_read(target.user_file_count, target.packages.len(), read_dur);
    let lock_mode = if parsed.from_stdin {
        lock::LockMode::Skip
    } else {
        lock::LockMode::VerifyOrCreate
    };
    if parsed.json_mode {
        return emit_check_json_result(&target, lock_mode, &mut stages);
    }
    let wants_panel = !(parsed.quiet || parsed.verbose || parsed.profile);
    let _panel = panel::start(
        wants_panel,
        panel::Action::Check,
        &target.display_name,
        started,
    );
    let proved = match check_and_prove_target_opts(
        &target,
        parsed.short_mode,
        true,
        lock_mode,
        false,
        parsed.quiet,
        &mut stages,
    ) {
        Ok(p) => p,
        Err(diag) => {
            panel::stop();
            stages.print_only();
            eprint!("{diag}");
            return ExitCode::from(1);
        }
    };
    stages.print_before_closing();
    let closing = format!(
        "checked {}: {}",
        target.display_name,
        report::with_c_calls(
            report::format_counts_with_unsafe(proved.counts, proved.mir.own_unsafe_sites().count()),
            proved.mir.c_bindings.calls.len(),
        )
    );
    print_closing(
        &target.display_name,
        &closing,
        (
            proved.counts,
            proved.mir.own_unsafe_sites().count(),
            proved.mir.c_bindings.calls.len(),
        ),
        parsed.quiet,
        parsed.verbose,
    );
    ExitCode::SUCCESS
}

/// Ends a `build` or `check` that worked: the record when the panel was on the screen,
/// else the one closing line.
fn print_closing(
    name: &str,
    closing: &str,
    (counts, unsafe_count, c_call_count): (ProofCounts, usize, usize),
    quiet: bool,
    verbose: bool,
) {
    let finished = panel::stop();
    if quiet {
        return;
    }
    let Some(done) = finished else {
        verbose::print_closing_stdout(closing, verbose);
        return;
    };
    let record = |color| panel::record_text(name, &done, counts, unsafe_count, c_call_count, color);
    if std::io::stdout().is_terminal() {
        print!("{}", record(help::stdout_color()));
    } else {
        // A script reads stdout, so it keeps its line and the record goes to the person.
        eprint!("{}", record(help::stderr_color()));
        println!("{closing}");
    }
}

fn emit_check_json_result(
    target: &LoadedTarget,
    lock_mode: lock::LockMode,
    stages: &mut verbose::StageLog,
) -> ExitCode {
    let outcome = match run_check_pipeline(target, true, lock_mode, true, false, stages) {
        Ok(o) => o,
        Err(err) => {
            stages.print_only();
            let top_file = target
                .target_file_label
                .as_deref()
                .unwrap_or(&target.display_name);
            let rendered = match err {
                PipelineError::Lock(lock_err) => json_out::render_plain_error_json(
                    top_file,
                    &lock_err.file,
                    lock_err.line,
                    &lock_err.message,
                    lock_err.fix.as_deref(),
                ),
                PipelineError::Internal(msg) => json_out::render_plain_error_json(
                    top_file,
                    top_file,
                    None,
                    msg.trim_end(),
                    None,
                ),
            };
            print!("{rendered}");
            return ExitCode::from(1);
        }
    };
    let mut all_diags = outcome.errors;
    all_diags.extend(outcome.hints);
    let proved_ref = outcome.proved.as_ref().map(|p| (&p.mir, &p.summary));
    print!(
        "{}",
        json_out::render_check_json(target, &all_diags, proved_ref, outcome.module.as_ref())
    );
    stages.print_only();
    if all_diags.iter().any(SyntaxError::is_error) {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}

fn source_map_line_col(source_map: &denim_syntax::SourceMap, byte_offset: usize) -> (u32, u32) {
    let entry = source_map.file_for_offset(byte_offset);
    line_col_of(
        source_map.slice_entry(entry),
        byte_offset.saturating_sub(entry.start),
    )
}

fn render_report_diags(target: &LoadedTarget, diags: &[SyntaxError]) -> String {
    let first_override = (target.user_file_count == 1).then_some(target.display_name.as_str());
    target.source_map.render_errors_with_override_colored(
        diags,
        first_override,
        false,
        help::stdout_color(),
    )
}

fn emit_filtered_report(
    target: &LoadedTarget,
    proved: &ProvedModule,
    hints: Vec<SyntaxError>,
    unproved: &[(&CheckReportEntry, u32, u32)],
    (want_line, want_col): (u32, Option<u32>),
    collect_dur: std::time::Duration,
    stages: &mut verbose::StageLog,
) -> ExitCode {
    let ((matched, listed_runtime, rendered), fmt_dur) = verbose::measure(|| {
        let source = target.source_map.combined();
        let matches_loc =
            |line: u32, col: u32| line == want_line && want_col.is_none_or(|c| col == c);
        let mut matched: Vec<SyntaxError> = hints
            .into_iter()
            .filter(|h| {
                let (l, c) = source_map_line_col(&target.source_map, h.span.start);
                matches_loc(l, c)
            })
            .collect();
        let matched_unproved: Vec<SyntaxError> = unproved
            .iter()
            .filter(|(_, line, col)| matches_loc(*line, *col))
            .map(|(e, _, _)| report::entry_to_check_diagnostic(source, &proved.mir, e))
            .collect();
        let listed_runtime = matched_unproved.len();
        matched.extend(matched_unproved);
        let rendered = if matched.is_empty() {
            String::new()
        } else {
            help::wrap_message_output(&render_report_diags(target, &matched), false, None)
        };
        (matched, listed_runtime, rendered)
    });
    if matched.is_empty() {
        stages.print_only();
        match want_col {
            Some(c) => eprintln!(
                "denim report: no unproved check at `{}:{want_line}:{c}`",
                target.display_name
            ),
            None => eprintln!(
                "denim report: no unproved check at `{}:{want_line}`",
                target.display_name
            ),
        }
        return ExitCode::from(1);
    }
    stages.record_listed(listed_runtime, collect_dur + fmt_dur);
    stages.print_only();
    print!("{rendered}");
    ExitCode::SUCCESS
}

struct ReportTarget {
    path: PathBuf,
    filter_loc: Option<(u32, Option<u32>)>,
}

fn resolve_report_target(raw_target: Option<&str>) -> Result<ReportTarget, ExitCode> {
    match raw_target {
        Some(raw) => {
            let (file_str, filter_loc) = parse_report_target(raw);
            Ok(ReportTarget {
                path: PathBuf::from(file_str),
                filter_loc,
            })
        }
        None => match find_current_package_root("report") {
            Ok(path) => Ok(ReportTarget {
                path,
                filter_loc: None,
            }),
            Err(e) => {
                e.print("denim report");
                Err(ExitCode::from(1))
            }
        },
    }
}

/// `denim report [--short] [-v|--verbose] [--profile] [path[:line[:col]]]`: reads a file or
/// package without reading or writing `package.lock`, prints all unproved checks and hints to
/// stdout, and refuses compile errors or unknown flags.
fn cmd_report(args: &[String]) -> ExitCode {
    if has_help_flag(args) {
        help::print_command_help("report");
        return ExitCode::SUCCESS;
    }
    let show_effects = args.iter().any(|a| a == "--effects");
    let args: Vec<String> = args.iter().filter(|a| *a != "--effects").cloned().collect();
    let parsed = match parse_optional_file_args("denim report", "report", &args, None, None) {
        Ok(v) => v,
        Err(code) => return code,
    };
    let resolved = match resolve_report_target(parsed.raw_path) {
        Ok(v) => v,
        Err(code) => return code,
    };
    if show_effects && (parsed.short_mode || resolved.filter_loc.is_some()) {
        eprintln!("denim report: `--effects` takes no `--short` and no line number");
        eprintln!("see: denim report --help");
        return ExitCode::from(2);
    }
    let (loaded, read_dur) = verbose::measure(|| load_target(&resolved.path, parsed.short_mode));
    let target = match loaded {
        Ok(t) => t,
        Err(e) => {
            e.print("denim report");
            return ExitCode::from(1);
        }
    };
    let mut stages = verbose::StageLog::new(parsed.verbose, parsed.profile);
    stages.record_read(target.user_file_count, target.packages.len(), read_dur);
    let outcome = match run_check_pipeline(
        &target,
        false,
        lock::LockMode::Skip,
        false,
        false,
        &mut stages,
    ) {
        Ok(o) => o,
        Err(err) => {
            stages.print_only();
            eprint!("{}", err.render_text());
            return ExitCode::from(1);
        }
    };
    if !outcome.errors.is_empty() {
        stages.print_only();
        let (_, errors_out) =
            render_stderr_outcome(&target, &outcome.hints, &outcome.errors, false, false);
        if let Some(e) = errors_out {
            eprint!("{e}");
        }
        return ExitCode::from(1);
    }
    let proved = outcome
        .proved
        .expect("check pipeline with no errors always produces a proved module");
    if show_effects {
        emit_effects_report(&target, &proved, &mut stages, parsed.verbose);
        return ExitCode::SUCCESS;
    }
    let (unproved, collect_dur) = verbose::measure(|| collect_unproved_entries(&target, &proved));

    if let Some(loc) = resolved.filter_loc {
        return emit_filtered_report(
            &target,
            &proved,
            outcome.hints,
            &unproved,
            loc,
            collect_dur,
            &mut stages,
        );
    }
    if parsed.short_mode {
        let (out, fmt_dur) = verbose::measure(|| {
            report::format_short_report(
                &target.display_name,
                &target.source_map,
                target.user_file_count > 1,
                &proved.mir,
                proved.counts,
                &unproved,
                &outcome.hints,
                parsed.verbose,
                &target.c.sources,
            )
        });
        stages.record_listed(unproved.len(), collect_dur + fmt_dur);
        stages.print_before_closing();
        print!("{out}");
        return ExitCode::SUCCESS;
    }

    emit_full_report(
        &target,
        &proved,
        outcome.hints,
        &unproved,
        collect_dur,
        &mut stages,
        parsed.verbose,
    );
    ExitCode::SUCCESS
}

fn emit_effects_report(
    target: &LoadedTarget,
    proved: &ProvedModule,
    stages: &mut verbose::StageLog,
    verbose: bool,
) {
    let summary_line = format!(
        "{}: {}",
        target.display_name,
        report::with_c_calls(
            report::summary_counts(&proved.mir, proved.counts),
            proved.mir.c_bindings.calls.len(),
        )
    );
    let std_start = target.std_offsets.iter().map(|(_, at)| *at).min();
    let body = report::effects_section(
        &proved.mir,
        &target.source_map,
        std_start.unwrap_or(usize::MAX),
    );
    stages.print_before_closing();
    println!(
        "{}",
        verbose::format_closing_line_stdout(&summary_line, verbose, help::stdout_color())
    );
    print!("{body}");
}

fn collect_unproved_entries<'a>(
    target: &LoadedTarget,
    proved: &'a ProvedModule,
) -> Vec<(&'a CheckReportEntry, u32, u32)> {
    let mut unproved: Vec<(&CheckReportEntry, u32, u32)> = proved
        .summary
        .reachable_entries(&proved.mir)
        .into_iter()
        .filter(|e| !e.proved)
        .map(|e| {
            let (line, col) = source_map_line_col(&target.source_map, e.span.start);
            (e, line, col)
        })
        .collect();
    unproved.sort_by_key(|(e, _, _)| (e.span.start, e.span.end));
    unproved
}

fn emit_full_report(
    target: &LoadedTarget,
    proved: &ProvedModule,
    hints: Vec<SyntaxError>,
    unproved: &[(&CheckReportEntry, u32, u32)],
    collect_dur: std::time::Duration,
    stages: &mut verbose::StageLog,
    verbose: bool,
) {
    let ((has_diags, body, summary_line), fmt_dur) = verbose::measure(|| {
        let source = target.source_map.combined();
        let mut diags: Vec<SyntaxError> = hints;
        diags.extend(
            unproved
                .iter()
                .map(|(e, _, _)| report::entry_to_check_diagnostic(source, &proved.mir, e)),
        );
        diags.extend(
            proved
                .mir
                .own_unsafe_sites()
                .map(report::unsafe_site_to_diagnostic),
        );
        diags.extend(report::c_call_diagnostics(&proved.mir));
        let summary_line = format!(
            "{}: {}",
            target.display_name,
            report::with_c_calls(
                report::summary_counts(&proved.mir, proved.counts),
                proved.mir.c_bindings.calls.len(),
            )
        );
        let assumed = report::assumed_section(&proved.mir, &target.source_map, &target.c.sources);
        if !diags.is_empty() || !assumed.is_empty() {
            let mut rendered = if diags.is_empty() {
                String::new()
            } else {
                render_report_diags(target, &diags)
            };
            rendered.push_str(&assumed);
            let closing =
                verbose::format_closing_line_stdout(&summary_line, verbose, help::stdout_color());
            let wrapped = help::wrap_message_output(&rendered, false, Some(&closing));
            (true, wrapped, summary_line)
        } else {
            (false, String::new(), summary_line)
        }
    });
    stages.record_listed(unproved.len(), collect_dur + fmt_dur);
    if has_diags {
        stages.print_only();
        print!("{body}");
    } else {
        stages.print_before_closing();
        verbose::print_closing_stdout(&summary_line, verbose);
    }
}

struct BuildArgs<'a> {
    platform: Platform,
    short_mode: bool,
    verbose: bool,
    profile: bool,
    quiet: bool,
    mode: BuildMode,
    src_arg: Option<&'a str>,
    out_arg: Option<PathBuf>,
    emit_c_arg: Option<PathBuf>,
    backend: Backend,
}

fn parse_build_args<'a>(args: &'a [String]) -> Result<BuildArgs<'a>, ExitCode> {
    let mut short_mode = false;
    let mut verbose = false;
    let mut profile = false;
    let mut quiet = false;
    let mut mode_opt: Option<BuildMode> = None;
    let mut src_arg: Option<&'a str> = None;
    let mut out_arg: Option<PathBuf> = None;
    let mut emit_c_arg: Option<PathBuf> = None;
    let mut platform = Platform::Host;
    let mut backend = Backend::C;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--backend=llvm" => {
                backend = Backend::Llvm;
                i += 1;
            }
            "--short" => {
                short_mode = true;
                i += 1;
            }
            "-v" | "--verbose" => {
                verbose = true;
                i += 1;
            }
            "--profile" => {
                profile = true;
                i += 1;
            }
            "-q" | "--quiet" => {
                quiet = true;
                i += 1;
            }
            "--debug" => {
                apply_mode_flag("denim build", "build", &mut mode_opt, BuildMode::Debug)?;
                i += 1;
            }
            "--release" => {
                apply_mode_flag("denim build", "build", &mut mode_opt, BuildMode::Release)?;
                i += 1;
            }
            "--target" => {
                platform = parse_target_flag(args.get(i + 1))?;
                i += 2;
            }
            "-o" => {
                let Some(out) = args.get(i + 1) else {
                    eprintln!(
                        "denim build: missing output path after `-o`\n\n  hint: run `denim help build`"
                    );
                    return Err(ExitCode::from(2));
                };
                out_arg = Some(PathBuf::from(out));
                i += 2;
            }
            "--emit-c" => {
                let Some(c_out) = args.get(i + 1) else {
                    eprintln!(
                        "denim build: missing output path after `--emit-c`\n\n  hint: run `denim help build`"
                    );
                    return Err(ExitCode::from(2));
                };
                emit_c_arg = Some(PathBuf::from(c_out));
                i += 2;
            }
            a if a.starts_with('-') => {
                eprintln!("denim build: unknown flag `{a}`\n\n  hint: run `denim help build`");
                return Err(ExitCode::from(2));
            }
            arg if src_arg.is_none() => {
                src_arg = Some(arg);
                i += 1;
            }
            other => {
                eprintln!(
                    "denim build: unexpected argument `{other}`\n\n  hint: run `denim help build`"
                );
                return Err(ExitCode::from(2));
            }
        }
    }
    reject_quiet_with_output("denim build", "build", quiet, verbose, profile)?;
    if backend == Backend::Llvm {
        check_llvm_flags(
            "denim build",
            "build",
            mode_opt,
            platform,
            emit_c_arg.is_some(),
        )?;
    }
    Ok(BuildArgs {
        backend,
        quiet,
        short_mode,
        verbose,
        profile,
        mode: mode_opt.unwrap_or(BuildMode::Release),
        src_arg,
        out_arg,
        emit_c_arg,
        platform,
    })
}

/// The LLVM backend is for debug builds on a 64-bit host so far, and writes no C to export.
pub(crate) fn check_llvm_flags(
    cmd: &str,
    help_cmd: &str,
    mode: Option<BuildMode>,
    platform: Platform,
    emit_c: bool,
) -> Result<(), ExitCode> {
    let reason = if mode != Some(BuildMode::Debug) {
        "needs `--debug`"
    } else if platform != Platform::Host || cfg!(not(target_pointer_width = "64")) {
        "builds only for a 64-bit machine it runs on"
    } else if emit_c {
        "cannot be used with `--emit-c`"
    } else {
        return Ok(());
    };
    eprintln!("{cmd}: `--backend=llvm` {reason}\n\n  hint: run `denim help {help_cmd}`");
    Err(ExitCode::from(2))
}

fn parse_target_flag(value: Option<&String>) -> Result<Platform, ExitCode> {
    let Some(name) = value else {
        eprintln!("denim build: missing target after `--target`\n\n  hint: run `denim help build`");
        return Err(ExitCode::from(2));
    };
    Platform::from_target_name(name).ok_or_else(|| {
        eprintln!(
            "denim build: unknown target `{name}`\n\n  hint: the targets are {}; leave out `--target` to build for this machine",
            platform::TARGET_NAMES
        );
        ExitCode::from(2)
    })
}

/// `denim build [--short] [-v|--verbose] [--profile] [--target <os>-<arch>] [-o <path>]
/// [--emit-c <path>] [path]`:
/// reads a file or package, verifies `package.lock`, writes `package.lock` if missing plus the
/// native binary (`out/<pkg>` with `out/.gitignore`, or `-o <path>`) and optional `--emit-c` file,
/// and refuses stale lockfiles or errors.
fn cmd_build(args: &[String]) -> ExitCode {
    if has_help_flag(args) {
        help::print_command_help("build");
        return ExitCode::SUCCESS;
    }
    let parsed = match parse_build_args(args) {
        Ok(p) => p,
        Err(code) => return code,
    };
    let started = Instant::now();
    let path = match resolve_target_path("denim build", parsed.src_arg) {
        Ok(p) => p,
        Err(code) => return code,
    };
    let (loaded, read_dur) = verbose::measure(|| load_target(&path, parsed.short_mode));
    let target = match loaded {
        Ok(t) => t,
        Err(e) => {
            e.print("denim build");
            return ExitCode::from(1);
        }
    };
    let mut stages = verbose::StageLog::new(parsed.verbose, parsed.profile);
    stages.built_for(parsed.platform);
    stages.record_read(target.user_file_count, target.packages.len(), read_dur);
    let build_paths =
        resolve_build_paths(&path, &target, parsed.mode, parsed.platform, parsed.out_arg);
    let file_name = target.display_name.clone();
    let wants_panel = !(parsed.quiet || parsed.verbose || parsed.profile);
    let _panel = panel::start(wants_panel, panel::Action::Build, &file_name, started);
    let compiled = match compile_target_to_c(
        &target,
        parsed.platform,
        parsed.backend,
        parsed.short_mode,
        parsed.quiet,
        &mut stages,
    ) {
        Ok(res) => res,
        Err(diag) => {
            panel::stop();
            stages.print_only();
            eprint!("{diag}");
            return ExitCode::from(1);
        }
    };
    if let Some(ref dir) = build_paths.out_dir
        && let Err(e) = prepare_out_dir(dir)
    {
        panel::stop();
        stages.print_only();
        eprintln!("denim build: cannot prepare `{}`: {e}", dir.display());
        return ExitCode::from(1);
    }
    if let Some(ref dir) = build_paths.build_dir
        && let Err(e) = fs::create_dir_all(dir)
    {
        panel::stop();
        stages.print_only();
        eprintln!("denim build: cannot prepare `{}`: {e}", dir.display());
        return ExitCode::from(1);
    }

    if let Some(ref emit_c) = parsed.emit_c_arg {
        let mut marked =
            String::with_capacity(target::EMIT_C_MARKER.len() + compiled.c_source.len());
        marked.push_str(target::EMIT_C_MARKER);
        marked.push_str(&compiled.c_source);
        if let Err(e) = fs::write(emit_c, &marked) {
            panel::stop();
            stages.print_only();
            eprintln!("denim build: cannot write `{}`: {e}", emit_c.display());
            return ExitCode::from(1);
        }
        for shim in &compiled.native.shims {
            let path = c_build::shim_path(emit_c, &shim.pkg);
            let source = format!("{}{}", target::EMIT_C_MARKER, shim.source);
            if let Err(e) = fs::write(&path, source) {
                panel::stop();
                stages.print_only();
                eprintln!("denim build: cannot write `{}`: {e}", path.display());
                return ExitCode::from(1);
            }
        }
        stages.record_wrote_extra(emit_c);
    }
    let (write_res, write_dur) =
        verbose::measure(|| fs::write(&build_paths.c_path, &compiled.c_source));
    if let Err(e) = write_res {
        panel::stop();
        stages.print_only();
        eprintln!(
            "denim build: cannot write `{}`: {e}",
            build_paths.c_path.display()
        );
        return ExitCode::from(1);
    }
    stages.record_wrote(&build_paths.c_path, compiled.lower_dur + write_dur);
    let tools = Toolchain::find();
    let mut link = match c_build::compile(
        &tools,
        "denim build",
        parsed.mode,
        parsed.platform,
        &build_paths.c_path,
        &compiled.native,
        &target,
    ) {
        Ok(link) => link,
        Err(code) => {
            stages.print_only();
            return code;
        }
    };
    if let Some(ref ll) = compiled.ll_source
        && let Err(code) = c_build::compile_ll(
            &tools,
            "denim build",
            parsed.mode,
            parsed.platform,
            &build_paths.c_path,
            ll,
            &mut link,
        )
    {
        stages.print_only();
        return code;
    }
    let files = CFiles {
        c: &build_paths.c_path,
        obj: &build_paths.obj_path,
        bin: &build_paths.out_path,
    };
    match compile_c_with_clang(
        &tools,
        "denim build",
        parsed.mode,
        parsed.platform,
        &files,
        &link,
    ) {
        Ok(cmds) => stages.record_compiled_all(cmds),
        Err(code) => {
            stages.print_only();
            return code;
        }
    }
    stages.print_before_closing();
    let closing = format!(
        "built {file_name}: {}",
        report::with_c_calls(
            report::format_counts_with_unsafe(compiled.counts, compiled.unsafe_count),
            compiled.c_call_count,
        )
    );
    print_closing(
        &file_name,
        &closing,
        (
            compiled.counts,
            compiled.unsafe_count,
            compiled.c_call_count,
        ),
        parsed.quiet,
        parsed.verbose,
    );
    ExitCode::SUCCESS
}

/// `denim run [--short] [-v|--verbose] [path] [-- args...]`: reads a file or package (defaulting
/// to the nearest enclosing package), verifies `package.lock`, writes `package.lock` if missing
/// and caches the compiled binary under `out/.cache/` (or a temp dir for single files), runs it
/// with args after `--`, and refuses stale lockfiles, extra args before `--`, or errors.
fn cmd_run(args: &[std::ffi::OsString]) -> ExitCode {
    let (cli_os_args, prog_args) = match args.iter().position(|a| a == "--") {
        Some(idx) => (&args[..idx], &args[idx + 1..]),
        None => (args, &[][..]),
    };
    let cli_args: Vec<String> = cli_os_args
        .iter()
        .map(|a| a.to_string_lossy().into_owned())
        .collect();
    if has_help_flag(&cli_args) {
        help::print_command_help("run");
        return ExitCode::SUCCESS;
    }
    let parsed = match parse_optional_file_args(
        "denim run",
        "run",
        &cli_args,
        Some("put program arguments after `--`"),
        Some(BuildMode::Debug),
    ) {
        Ok(v) => v,
        Err(code) => return code,
    };
    let started = Instant::now();
    let path = match resolve_target_path("denim run", parsed.raw_path) {
        Ok(p) => p,
        Err(code) => return code,
    };
    let (loaded, read_dur) = verbose::measure(|| load_target(&path, parsed.short_mode));
    let target = match loaded {
        Ok(t) => t,
        Err(e) => {
            e.print("denim run");
            return ExitCode::from(1);
        }
    };
    let mut stages = verbose::StageLog::new(parsed.verbose, parsed.profile);
    stages.record_read(target.user_file_count, target.packages.len(), read_dur);
    if !parsed.quiet
        && parsed.raw_path.is_some()
        && path.is_file()
        && target.root_dir.is_some()
        && path.file_name().and_then(|s| s.to_str()) != Some("main.den")
    {
        eprintln!(
            "note: `{}` belongs to package `{}`; running package `{}`",
            target::normalize_display_path(&path),
            target.display_name,
            target.display_name
        );
    }
    if let Err(err) = lock::verify_existing_lockfile(&target) {
        stages.print_only();
        eprint!("{}", err.render_text());
        return ExitCode::from(1);
    }
    let tools = Toolchain::find();
    let mut cache_fp = target.cache_fingerprint.clone();
    if safety_net_enabled() {
        cache_fp.push_str("-safety-net");
    }
    if parsed.backend == Backend::Llvm {
        cache_fp.push_str("-llvm");
    }
    let cache = match run_cache::RunCacheEntry::for_source(
        &path,
        &target.display_name,
        &cache_fp,
        parsed.mode,
    ) {
        Ok(entry) => entry,
        Err(e) => {
            stages.print_only();
            eprintln!("denim run: cannot prepare cache directory: {e}");
            return ExitCode::from(1);
        }
    };

    if !cache.is_fresh() || lock::is_lockfile_missing(&target) {
        let wants_panel = !(parsed.quiet || parsed.verbose || parsed.profile);
        let _panel = panel::start(
            wants_panel,
            panel::Action::Build,
            &target.display_name,
            started,
        );
        let compiled = match compile_target_to_c(
            &target,
            Platform::Host,
            parsed.backend,
            parsed.short_mode,
            parsed.quiet,
            &mut stages,
        ) {
            Ok(res) => res,
            Err(diag) => {
                panel::stop();
                stages.print_only();
                eprint!("{diag}");
                return ExitCode::from(1);
            }
        };
        if let Err(code) =
            build_into_run_cache(&tools, &cache, parsed.mode, &compiled, &target, &mut stages)
        {
            panel::stop();
            stages.print_only();
            return code;
        }
        if let Some(done) = panel::stop() {
            let color = help::stderr_color();
            eprint!(
                "{}",
                panel::run_record_text(&target.display_name, done.total, color)
            );
        }
    } else {
        stages.record_reused();
        if let Some(hints) = cache.read_cached_hints()
            && !parsed.quiet
        {
            eprint!("{hints}");
        }
    }

    execute_cached_binary(&tools, &cache, &target, &parsed, prog_args, &mut stages)
}

fn execute_cached_binary(
    tools: &Toolchain,
    cache: &run_cache::RunCacheEntry,
    target: &LoadedTarget,
    args: &OptionalFileArgs<'_>,
    prog_args: &[std::ffi::OsString],
    stages: &mut verbose::StageLog,
) -> ExitCode {
    let mut cmd = Command::new(&cache.bin_path);
    // The runtime puts this in `args[0]` (see `denim_rt_argv_init`). Rust's std
    // can set argv[0] directly only on Unix, so we pass it this way everywhere.
    let argv0 = match args.raw_path {
        Some(p) => run_argv0(p),
        None => Path::new(".").join(&target.display_name),
    };
    cmd.env("DENIM_RUN_ARGV0", argv0);
    let trap_path = {
        use std::sync::atomic::{AtomicU64, Ordering};
        static COUNTER: AtomicU64 = AtomicU64::new(0);
        let seq = COUNTER.fetch_add(1, Ordering::Relaxed);
        std::env::temp_dir().join(format!("denim-trap-{}-{seq}.tmp", std::process::id()))
    };
    let _ = fs::remove_file(&trap_path);
    let _ = std::io::stdout().flush();
    let _ = std::io::stderr().flush();
    let (run_res, run_dur) = verbose::measure(|| {
        cmd.args(prog_args)
            .env(trap::TRAP_FILE_ENV, &trap_path)
            .env_remove(trap::TRAP_FRAMES_ENV)
            .stdin(std::process::Stdio::inherit())
            .stdout(std::process::Stdio::inherit())
            .stderr(std::process::Stdio::inherit())
            .status()
    });
    let raw_trap = fs::read_to_string(&trap_path).ok();
    let _ = fs::remove_file(&trap_path);
    match run_res {
        Ok(status) => {
            if let Some(raw) = raw_trap
                && raw.contains("denim-trap-frames: ")
            {
                let proved =
                    check_and_prove_target(target, args.short_mode, false, false, args.quiet).ok();
                let suffix =
                    trap::format_trap_suffix(tools, &cache.bin_path, target, proved.as_ref(), &raw);
                eprint!("{suffix}");
            }
            let _ = std::io::stdout().flush();
            let (code, exit_summary) = exit_outcome_from_status(status);
            stages.record_ran_program(
                &target.display_name,
                &cache.bin_path,
                &exit_summary,
                run_dur,
            );
            stages.print_only();
            code
        }
        Err(e) => {
            stages.print_only();
            eprintln!("denim run: failed to execute compiled binary: {e}");
            ExitCode::from(1)
        }
    }
}

struct BuildPaths {
    out_path: PathBuf,
    out_dir: Option<PathBuf>,
    build_dir: Option<PathBuf>,
    c_path: PathBuf,
    obj_path: PathBuf,
}

fn resolve_build_paths(
    path: &Path,
    target: &LoadedTarget,
    mode: BuildMode,
    platform: Platform,
    out_arg: Option<PathBuf>,
) -> BuildPaths {
    let (root, stem) = if let Some(ref root_dir) = target.root_dir {
        (root_dir.as_path(), target.display_name.as_str())
    } else {
        let parent = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        let stem = path.file_stem().and_then(|s| s.to_str()).unwrap_or("a.out");
        (parent, stem)
    };
    let create_out = target.root_dir.is_some() || out_arg.is_none();
    let out_dir = create_out.then(|| root.join("out"));
    // Another target has its own folder, so its files are never taken for this machine's.
    let under_out = match platform.target_name() {
        Some(name) => Path::new(name).join(mode.dir_name()),
        None => PathBuf::from(mode.dir_name()),
    };
    let mode_dir = out_dir.as_ref().map(|d| d.join(&under_out));
    let build_dir = mode_dir.as_ref().map(|d| d.join("build"));
    let out_path = if let Some(explicit) = out_arg {
        explicit
    } else {
        root.join("out")
            .join(&under_out)
            .join(platform.program_name(stem))
    };
    let (c_path, obj_path) = if let Some(ref bd) = build_dir {
        (bd.join(format!("{stem}.c")), bd.join(format!("{stem}.o")))
    } else if let Ok(cache) = run_cache::RunCacheEntry::for_source(
        path,
        &target.display_name,
        &target.cache_fingerprint,
        mode,
    ) {
        match platform.target_name() {
            Some(name) => (
                cache.bin_path.with_extension(format!("{name}.c")),
                cache.bin_path.with_extension(format!("{name}.o")),
            ),
            None => (cache.c_path(), cache.obj_path()),
        }
    } else {
        (out_path.with_extension("c"), out_path.with_extension("o"))
    };
    BuildPaths {
        out_path,
        out_dir,
        build_dir,
        c_path,
        obj_path,
    }
}

pub(crate) fn prepare_out_dir(out_dir: &Path) -> std::io::Result<()> {
    fs::create_dir_all(out_dir)?;
    let gitignore = out_dir.join(".gitignore");
    if !gitignore.exists() {
        fs::write(gitignore, "*\n")?;
    }
    Ok(())
}

/// What a `denim run` program sees as `args[0]`: the name `denim build` gives
/// the binary, written the way you would type it in a shell.
/// `args0.den` -> `./args0`, `dir/args0.den` -> `dir/args0`.
fn run_argv0(raw_path: &str) -> PathBuf {
    let bin = Path::new(raw_path).with_extension("");
    if bin.parent() == Some(Path::new("")) {
        Path::new(".").join(bin)
    } else {
        bin
    }
}

fn exit_outcome_from_status(status: std::process::ExitStatus) -> (ExitCode, String) {
    #[cfg(windows)]
    if let Some(name) = status.code().and_then(windows_crash_name) {
        eprintln!("program crashed: {name}");
        return (ExitCode::from(1), name);
    }
    if let Some(code) = status.code() {
        return (
            ExitCode::from(u8::try_from(code).unwrap_or(1)),
            format!("exit {code}"),
        );
    }
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        if let Some(sig) = status.signal() {
            let name = signal_name(sig);
            eprintln!("program crashed: {name} (signal {sig})");
            return (
                ExitCode::from(u8::try_from(128 + sig).unwrap_or(128)),
                format!("signal {sig}"),
            );
        }
    }
    (ExitCode::from(1), "exit 1".to_string())
}

/// What a Windows exit code says when the system ended the program: such codes are
/// errors of the system, `0xC0000000` to `0xCFFFFFFF`. `exit(-1)` in C is above them.
#[cfg(any(windows, test))]
fn windows_crash_name(code: i32) -> Option<String> {
    let status = code.cast_unsigned();
    let name = match status {
        0xC000_0005 => "access violation",
        0xC000_001D => "illegal instruction",
        0xC000_0094 => "integer division by zero",
        0xC000_00FD => "stack overflow",
        0xC000_0374 => "heap corruption",
        0xC000_0409 => "aborted",
        0xC000_013A => "interrupted",
        0xC000_0000..=0xCFFF_FFFF => "stopped by the system",
        _ => return None,
    };
    Some(format!("{name} (0x{status:08X})"))
}

#[cfg(unix)]
fn signal_name(sig: i32) -> &'static str {
    match sig {
        4 => "illegal instruction",
        6 => "aborted",
        8 => "floating point exception",
        9 => "killed",
        10 => "bus error",
        11 => "segmentation fault",
        13 => "broken pipe",
        15 => "terminated",
        _ => "terminated by signal",
    }
}

fn build_into_run_cache(
    tools: &Toolchain,
    cache: &run_cache::RunCacheEntry,
    mode: BuildMode,
    compiled: &CompiledC,
    target: &LoadedTarget,
    stages: &mut verbose::StageLog,
) -> Result<(), ExitCode> {
    let c_path = cache.c_path();
    let obj_path = cache.obj_path();
    let (write_res, write_dur) = verbose::measure(|| fs::write(&c_path, &compiled.c_source));
    if let Err(e) = write_res {
        panel::stop();
        eprintln!("denim run: cannot write `{}`: {e}", c_path.display());
        return Err(ExitCode::from(1));
    }
    stages.record_wrote(&c_path, compiled.lower_dur + write_dur);
    let mut link = c_build::compile(
        tools,
        "denim run",
        mode,
        Platform::Host,
        &c_path,
        &compiled.native,
        target,
    )?;
    if let Some(ref ll) = compiled.ll_source {
        c_build::compile_ll(
            tools,
            "denim run",
            mode,
            Platform::Host,
            &c_path,
            ll,
            &mut link,
        )?;
    }
    let files = CFiles {
        c: &c_path,
        obj: &obj_path,
        bin: &cache.bin_path,
    };
    let cmds = compile_c_with_clang(tools, "denim run", mode, Platform::Host, &files, &link)?;
    stages.record_compiled_all(cmds);
    if let Err(e) = cache.write_stamp(compiled.hints.as_deref()) {
        panel::stop();
        eprintln!("denim run: cannot update cached binary: {e}");
        return Err(ExitCode::from(1));
    }
    Ok(())
}

/// `denim fmt [--check | --stdin] [paths...]`: reads `.den` files, packages (defaulting to
/// the nearest enclosing package), directories of `.den` files, or stdin. Rewrites changed
/// `.den` files in place (or lists them and exits 1 under `--check`, or writes to stdout under
/// `--stdin`) without touching `package.lock`.
fn cmd_fmt(args: &[String]) -> ExitCode {
    if has_help_flag(args) {
        help::print_command_help("fmt");
        return ExitCode::SUCCESS;
    }
    let mut check_mode = false;
    let mut stdin_mode = false;
    let mut path_args: Vec<String> = Vec::new();
    for arg in args {
        match arg.as_str() {
            "--check" => check_mode = true,
            "--stdin" => stdin_mode = true,
            a if is_mode_flag(a) => {
                return reject_mode_flag("denim fmt", a);
            }
            a if a.starts_with('-') => {
                eprintln!("denim fmt: unknown flag `{a}`\n\n  hint: run `denim help fmt`");
                return ExitCode::from(2);
            }
            _ => path_args.push(arg.clone()),
        }
    }
    if stdin_mode {
        if check_mode || !path_args.is_empty() {
            eprintln!(
                "denim fmt: `--stdin` does not accept `--check` or file arguments\n\n  hint: run `denim help fmt`"
            );
            return ExitCode::from(2);
        }
        return run_fmt_stdin();
    }
    let files = match collect_fmt_or_fix_paths("denim fmt", &path_args) {
        Ok(f) => f,
        Err(code) => return code,
    };
    let mut had_error = false;
    let mut would_change = false;
    for path in &files {
        let source = match fs::read_to_string(path) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("denim fmt: cannot read `{}`: {e}", path.display());
                had_error = true;
                continue;
            }
        };
        match denim_syntax::format_source(&source) {
            Ok(formatted) => {
                if formatted != source {
                    if check_mode {
                        println!("{}", target::normalize_display_path(path));
                        would_change = true;
                    } else if let Err(e) = fs::write(path, formatted) {
                        eprintln!("denim fmt: cannot write `{}`: {e}", path.display());
                        had_error = true;
                    }
                }
            }
            Err(errors) => {
                let file_name = target::normalize_display_path(path);
                let rendered = denim_syntax::render_errors_colored(
                    &file_name,
                    &source,
                    &errors,
                    help::stderr_color(),
                );
                let closing = help::format_closing_line(&file_name, errors.len(), false);
                eprint!(
                    "{}",
                    help::wrap_message_output(&rendered, false, Some(&closing))
                );
                had_error = true;
            }
        }
    }
    if had_error || would_change {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}

fn run_fmt_stdin() -> ExitCode {
    let source = match read_stdin_string("denim fmt") {
        Ok(s) => s,
        Err(code) => return code,
    };
    match denim_syntax::format_source(&source) {
        Ok(formatted) => {
            print!("{formatted}");
            ExitCode::SUCCESS
        }
        Err(errors) => {
            let rendered = denim_syntax::render_errors_colored(
                "<stdin>",
                &source,
                &errors,
                help::stderr_color(),
            );
            let closing = help::format_closing_line("<stdin>", errors.len(), false);
            eprint!(
                "{}",
                help::wrap_message_output(&rendered, false, Some(&closing))
            );
            ExitCode::from(1)
        }
    }
}

fn collect_fmt_or_fix_paths(cmd: &str, args: &[String]) -> Result<Vec<PathBuf>, ExitCode> {
    if args.is_empty() {
        let root = match find_current_package_root(cmd.strip_prefix("denim ").unwrap_or(cmd)) {
            Ok(r) => r,
            Err(e) => {
                e.print(cmd);
                return Err(ExitCode::from(1));
            }
        };
        return match collect_pkg_src_pk_paths(&root) {
            Ok(paths) => Ok(paths),
            Err(e) => {
                e.print(cmd);
                Err(ExitCode::from(1))
            }
        };
    }
    let mut out = Vec::new();
    for raw in args {
        let path = Path::new(raw);
        if path.is_dir() {
            if path.join("package.toml").is_file() {
                match collect_pkg_src_pk_paths(path) {
                    Ok(paths) => out.extend(paths),
                    Err(e) => {
                        e.print(cmd);
                        return Err(ExitCode::from(1));
                    }
                }
            } else {
                collect_dir_pk_paths(path, &mut out);
            }
        } else {
            out.push(path.to_path_buf());
        }
    }
    Ok(out)
}

fn collect_dir_pk_paths(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.filter_map(|e| e.ok().map(|d| d.path())).collect();
    paths.sort();
    for path in paths {
        let name = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
        if matches!(name, ".git" | "target" | "out") {
            continue;
        }
        if path.is_dir() {
            collect_dir_pk_paths(&path, out);
        } else if path.extension().and_then(|s| s.to_str()) == Some("den") {
            out.push(path);
        }
    }
}

/// `denim fix [paths...]`: reads `.den` files or packages (defaulting to the nearest
/// enclosing package), applies safe single-line fixes in place and reports edited lines
/// without touching `package.lock`, and refuses unknown flags or unreadable files.
fn cmd_fix(args: &[String]) -> ExitCode {
    if has_help_flag(args) {
        help::print_command_help("fix");
        return ExitCode::SUCCESS;
    }
    for arg in args {
        if is_mode_flag(arg) {
            return reject_mode_flag("denim fix", arg);
        }
        if arg.starts_with('-') {
            eprintln!("denim fix: unknown flag `{arg}`\n\n  hint: run `denim help fix`");
            return ExitCode::from(2);
        }
    }
    if args.is_empty() {
        let root = match find_current_package_root("fix") {
            Ok(r) => r,
            Err(e) => {
                e.print("denim fix");
                return ExitCode::from(1);
            }
        };
        return if fix_package_dir(&root) {
            ExitCode::SUCCESS
        } else {
            ExitCode::from(1)
        };
    }
    let mut had_error = false;
    for raw in args {
        let path = Path::new(raw);
        let ok = if path.is_dir() {
            fix_package_dir(path)
        } else {
            fix_single_file(path)
        };
        if !ok {
            had_error = true;
        }
    }
    if had_error {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}

fn apply_pkg_syntax_fixes(
    pk_paths: &[PathBuf],
    applied_log: &mut Vec<(String, u32, String)>,
) -> Result<bool, ()> {
    let mut syntax_changed = false;
    for disk_path in pk_paths {
        let Ok(original) = fs::read_to_string(disk_path) else {
            continue;
        };
        let parsed = denim_syntax::parse(&original);
        let mut fixes: Vec<(denim_syntax::Span, String, String)> = parsed
            .errors
            .into_iter()
            .filter_map(|e| {
                let f = e.fix.filter(|f| f.safe)?;
                let sp = f.span()?;
                let desc = f.description.unwrap_or_else(|| "applied fix".to_string());
                Some((sp, f.code, desc))
            })
            .collect();
        if fixes.is_empty() {
            continue;
        }
        let (updated, lines) = apply_non_overlapping_fixes(&original, &mut fixes);
        if updated != original {
            if let Err(e) = fs::write(disk_path, &updated) {
                eprintln!("denim fix: cannot write `{}`: {e}", disk_path.display());
                return Err(());
            }
            let label = target::normalize_display_path(disk_path);
            for (line, desc) in lines {
                applied_log.push((label.clone(), line, desc));
            }
            syntax_changed = true;
        }
    }
    Ok(syntax_changed)
}

/// The rewrites for old code, which work on tokens: moves old `impl` blocks into their
/// types across `paths`, which form one package, and renames `std.args` to `std.cli`.
/// Returns `false` when a file cannot be read or written.
fn rewrite_old_code(paths: &[PathBuf], applied_log: &mut Vec<(String, u32, String)>) -> bool {
    let mut sources = Vec::with_capacity(paths.len());
    for path in paths {
        match fs::read_to_string(path) {
            Ok(s) => sources.push(s),
            Err(e) => {
                eprintln!("denim fix: cannot read `{}`: {e}", path.display());
                return false;
            }
        }
    }
    let (updated, moved) = denim_syntax::impl_fix::move_impl_blocks_into_types(&sources);
    for ((path, old), moved_source) in paths.iter().zip(&sources).zip(&updated) {
        let (new, renamed_lines) = denim_syntax::std_cli_fix::rename_std_args(moved_source);
        for line in renamed_lines {
            let label = target::normalize_display_path(path);
            let desc = "renamed `std.args` to `std.cli`".to_string();
            applied_log.push((label, line, desc));
        }
        if *old != new
            && let Err(e) = fs::write(path, new)
        {
            eprintln!("denim fix: cannot write `{}`: {e}", path.display());
            return false;
        }
    }
    for block in moved {
        applied_log.push((
            target::normalize_display_path(&paths[block.file]),
            block.line,
            format!("moved `impl {}` into the type", block.type_name),
        ));
    }
    true
}

fn collect_safe_fixes_for_checked(
    display_name: &str,
    source: &str,
    source_files: Option<Vec<denim_mir::MirSourceFile>>,
    checked: &denim_sema::CheckResult,
) -> Vec<denim_syntax::Fix> {
    let mut raw_fixes: Vec<denim_syntax::Fix> = checked
        .errors
        .iter()
        .chain(checked.hints.iter())
        .filter_map(|e| e.fix.clone().filter(|f| f.safe))
        .collect();
    if checked.errors.is_empty() {
        let mut mir = denim_mir::lower(display_name, source, &checked.module);
        if let Some(files) = source_files {
            mir.source_files = files;
        }
        denim_lower::insert_drops(&mut mir);
        mir.clear_unused_std_bodies();
        let check_errors = denim_check::check_module(source, &mut mir);
        if !check_errors.is_empty() {
            for err in report::check_errors_to_syntax_errors(source, &mir, &check_errors) {
                if let Some(f) = err.fix.filter(|f| f.safe) {
                    raw_fixes.push(f);
                }
            }
        }
    }
    raw_fixes
}

fn group_pkg_fixes_by_file(
    raw_fixes: Vec<denim_syntax::Fix>,
    source_map: &denim_syntax::SourceMap,
    root_entry_start: usize,
    user_file_count: usize,
) -> std::collections::BTreeMap<usize, Vec<(denim_syntax::Span, String, String)>> {
    let mut by_file: std::collections::BTreeMap<usize, Vec<(denim_syntax::Span, String, String)>> =
        std::collections::BTreeMap::new();
    for f in raw_fixes {
        let Some(sp) = f.span() else {
            continue;
        };
        let Some(idx) = source_map
            .entries()
            .iter()
            .position(|e| sp.start >= e.start && sp.end <= e.end)
        else {
            continue;
        };
        if idx < root_entry_start || idx >= user_file_count {
            continue;
        }
        let entry = &source_map.entries()[idx];
        let local_span = denim_syntax::Span::new(sp.start - entry.start, sp.end - entry.start);
        let desc = f.description.unwrap_or_else(|| "applied fix".to_string());
        by_file
            .entry(idx - root_entry_start)
            .or_default()
            .push((local_span, f.code, desc));
    }
    by_file
}

fn fix_package_dir(dir: &Path) -> bool {
    let pk_paths = match collect_pkg_src_pk_paths(dir) {
        Ok(p) => p,
        Err(e) => {
            e.print("denim fix");
            return false;
        }
    };
    let mut applied_log: Vec<(String, u32, String)> = Vec::new();
    if !rewrite_old_code(&pk_paths, &mut applied_log) {
        return false;
    }
    let mut had_syntax_error = false;
    for _pass in 0..8 {
        match apply_pkg_syntax_fixes(&pk_paths, &mut applied_log) {
            Ok(true) => continue,
            Ok(false) => {}
            Err(()) => return false,
        }
        let target = match target::load_target_for_tests(dir, false) {
            Ok(t) => t,
            Err(e) => {
                e.print("denim fix");
                return false;
            }
        };
        // The parser fills in for text it could not read, so a later fix could delete that text.
        if !target.parse_errors.is_empty() {
            eprint!(
                "{}",
                target.source_map.render_errors(&target.parse_errors, false)
            );
            eprintln!("denim fix: correct the syntax errors above, then run it again");
            had_syntax_error = true;
            break;
        }
        let oom_error = target
            .manifest
            .as_ref()
            .is_some_and(|m| m.checks.oom == denim_pkg::OomMode::Error);
        let checked = denim_sema::check_workspace_with_options(
            target.source_map.combined(),
            &target.packages,
            denim_sema::WorkspaceOptions {
                oom_error,
                is_test_build: true,
                std_offsets: target.std_offsets.clone(),
                std_sources: Vec::new(),
            },
        );
        let root_file_count = target.packages.last().map_or(0, |p| p.files.len());
        let root_entry_start = target.user_file_count.saturating_sub(root_file_count);
        let raw_fixes = collect_safe_fixes_for_checked(
            &target.display_name,
            target.source_map.combined(),
            Some(mir_source_files(&target.source_map)),
            &checked,
        );
        let by_file = group_pkg_fixes_by_file(
            raw_fixes,
            &target.source_map,
            root_entry_start,
            target.user_file_count,
        );
        if by_file.is_empty() {
            break;
        }
        let mut any_changed = false;
        for (rel_idx, mut fixes) in by_file {
            let Some(disk_path) = pk_paths.get(rel_idx) else {
                continue;
            };
            let Ok(original) = fs::read_to_string(disk_path) else {
                continue;
            };
            let (updated, lines) = apply_non_overlapping_fixes(&original, &mut fixes);
            if updated != original {
                if let Err(e) = fs::write(disk_path, &updated) {
                    eprintln!("denim fix: cannot write `{}`: {e}", disk_path.display());
                    return false;
                }
                let label = target::normalize_display_path(disk_path);
                for (line, desc) in lines {
                    applied_log.push((label.clone(), line, desc));
                }
                any_changed = true;
            }
        }
        if !any_changed {
            break;
        }
    }
    applied_log.sort_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)));
    for (label, line, desc) in applied_log {
        println!("{label}:{line}: {desc}");
    }
    !had_syntax_error
}

fn fix_single_file(path: &Path) -> bool {
    let mut moved_log = Vec::new();
    if !rewrite_old_code(&[path.to_path_buf()], &mut moved_log) {
        return false;
    }
    for (label, line, desc) in moved_log {
        println!("{label}:{line}: {desc}");
    }
    let original = match fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("denim fix: cannot read `{}`: {e}", path.display());
            return false;
        }
    };
    let label = display_target(path);
    let mut current = original.clone();
    let mut applied_lines: Vec<(u32, String)> = Vec::new();
    for _pass in 0..8 {
        let checked = denim_sema::check_with_options(
            &current,
            denim_sema::WorkspaceOptions {
                is_test_build: true,
                ..denim_sema::WorkspaceOptions::default()
            },
        );
        let raw_fixes = collect_safe_fixes_for_checked(&label, &current, None, &checked);
        let mut fixes: Vec<(denim_syntax::Span, String, String)> = raw_fixes
            .into_iter()
            .filter_map(|f| {
                let sp = f.span()?;
                let desc = f.description.unwrap_or_else(|| "applied fix".to_string());
                Some((sp, f.code, desc))
            })
            .collect();
        if fixes.is_empty() {
            break;
        }
        let (next, lines) = apply_non_overlapping_fixes(&current, &mut fixes);
        if next == current {
            break;
        }
        current = next;
        applied_lines.extend(lines);
    }
    if current != original {
        if let Err(e) = fs::write(path, &current) {
            eprintln!("denim fix: cannot write `{}`: {e}", path.display());
            return false;
        }
        applied_lines.sort_by_key(|(line, _)| *line);
        for (line, desc) in applied_lines {
            println!("{label}:{line}: {desc}");
        }
    }
    true
}

fn apply_non_overlapping_fixes(
    source: &str,
    fixes: &mut [(denim_syntax::Span, String, String)],
) -> (String, Vec<(u32, String)>) {
    fixes.sort_by_key(|(sp, _, _)| (sp.start, sp.end));
    let mut selected: Vec<(denim_syntax::Span, String, String)> = Vec::new();
    let mut last_span: Option<denim_syntax::Span> = None;
    for (sp, code, desc) in fixes.iter() {
        let overlaps =
            last_span.is_some_and(|p| sp.start < p.end || (sp.start == p.start && sp.end == p.end));
        if sp.start <= sp.end && sp.end <= source.len() && !overlaps {
            last_span = Some(*sp);
            selected.push((*sp, code.clone(), desc.clone()));
        }
    }
    let mut applied_lines = Vec::with_capacity(selected.len());
    for (sp, _, desc) in &selected {
        let (line, _) = line_col_of(source, sp.start);
        applied_lines.push((line, desc.clone()));
    }
    let mut updated = source.to_string();
    for (sp, code, _) in selected.into_iter().rev() {
        updated.replace_range(sp.start..sp.end, &code);
    }
    (updated, applied_lines)
}

/// Which of the two printers writes the program.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Backend {
    C,
    /// `--backend=llvm`, on `build`, `run` and `test`.
    Llvm,
}

/// Build mode for `denim build` (default `Release`), `denim run` (default `Debug`),
/// and `denim test` (default `Debug`), per `spec/checks.md`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BuildMode {
    Debug,
    Release,
}

impl BuildMode {
    pub(crate) fn dir_name(self) -> &'static str {
        match self {
            Self::Debug => "debug",
            Self::Release => "release",
        }
    }

    pub(crate) fn opt_flag(self) -> &'static str {
        match self {
            Self::Debug => "-O0",
            Self::Release => "-O2",
        }
    }

    pub(crate) fn clang_c_flags(self) -> &'static [&'static str] {
        match self {
            Self::Debug => CLANG_DEBUG_FLAGS,
            Self::Release => CLANG_RELEASE_FLAGS,
        }
    }
}

pub(crate) fn is_mode_flag(arg: &str) -> bool {
    matches!(arg, "--debug" | "--release")
}

pub(crate) fn reject_mode_flag(cmd: &str, flag: &str) -> ExitCode {
    eprintln!(
        "{cmd}: `{flag}` is only valid on `build`, `run` and `test`; checks do not depend on the mode"
    );
    ExitCode::from(2)
}

/// `-q` asks for no output and `-v` and `--profile` ask for more, so they cannot be combined.
pub(crate) fn reject_quiet_with_output(
    cmd: &str,
    help_cmd: &str,
    quiet: bool,
    verbose: bool,
    profile: bool,
) -> Result<(), ExitCode> {
    let other = if verbose { "--verbose" } else { "--profile" };
    if quiet && (verbose || profile) {
        eprintln!(
            "{cmd}: cannot pass both `--quiet` and `{other}`\n\n  hint: run `denim help {help_cmd}`"
        );
        return Err(ExitCode::from(2));
    }
    Ok(())
}

pub(crate) fn apply_mode_flag(
    cmd: &str,
    help_cmd: &str,
    slot: &mut Option<BuildMode>,
    next: BuildMode,
) -> Result<(), ExitCode> {
    if let Some(prev) = *slot
        && prev != next
    {
        eprintln!(
            "{cmd}: cannot pass both `--debug` and `--release`\n\n  hint: run `denim help {help_cmd}`"
        );
        return Err(ExitCode::from(2));
    }
    *slot = Some(next);
    Ok(())
}

pub(crate) const CLANG_DEBUG_FLAGS: &[&str] = &[
    "-std=c11",
    "-O0",
    "-g",
    "-Wall",
    "-Wextra",
    "-Werror",
    "-pedantic",
    "-fno-strict-aliasing",
    "-ffp-contract=off",
    "-fno-math-errno",
    "-fsanitize=undefined",
    "-fsanitize-trap=undefined",
];

pub(crate) const CLANG_RELEASE_FLAGS: &[&str] = &[
    "-std=c11",
    "-O2",
    "-g",
    "-Wall",
    "-Wextra",
    "-Werror",
    "-pedantic",
    "-fno-strict-aliasing",
    "-ffp-contract=off",
    "-fno-math-errno",
];

/// The files of one `clang` build.
pub(crate) struct CFiles<'a> {
    pub c: &'a Path,
    pub obj: &'a Path,
    pub bin: &'a Path,
}

pub(crate) fn compile_c_with_clang(
    tools: &Toolchain,
    cmd_name: &str,
    mode: BuildMode,
    platform: Platform,
    files: &CFiles<'_>,
    link: &c_build::NativeLink,
) -> Result<Vec<(String, std::time::Duration)>, ExitCode> {
    let link_kind = link_kind_for(link);
    if platform.os() == denim_lower::TargetOs::MacOs {
        return compile_c_with_clang_macos_repro(
            tools, cmd_name, mode, platform, files, link, link_kind,
        );
    }
    let c_arg = target::normalize_display_path(files.c);
    let bin_arg = target::normalize_display_path(files.bin);
    let mut args = toolchain_args(tools, cmd_name, mode, platform, Step::Link(link_kind))?;
    args.extend(
        platform
            .clang_flags()
            .iter()
            .chain(mode.clang_c_flags())
            .map(|s| (*s).to_string()),
    );
    args.extend(link.lto.link_flags().iter().map(|f| (*f).to_string()));
    args.push(c_arg);
    args.extend(link.objects.iter().map(|o| o.display().to_string()));
    args.push("-o".to_string());
    args.push(bin_arg);
    args.extend(link.libs.iter().cloned());
    args.extend(link_end_args(tools, cmd_name, mode, platform, link_kind)?);
    let cmd_str = verbose::format_shell_cmd(&tools.cc_name(), &args);

    let (compile_out, dur) = verbose::measure(|| tools.cc_command().args(&args).output());
    check_clang_output(tools, cmd_name, files.c, compile_out)?;
    let mut commands = link.commands.clone();
    commands.push((cmd_str, dur));
    Ok(commands)
}

fn link_kind_for(link: &c_build::NativeLink) -> toolchain::LinkKind {
    if link
        .libs
        .iter()
        .any(|l| l == "-framework" || l.starts_with("-framework "))
    {
        toolchain::LinkKind::WithFrameworks
    } else if !link.objects.is_empty() || !link.libs.is_empty() {
        toolchain::LinkKind::WithC
    } else {
        toolchain::LinkKind::PureDenim
    }
}

/// The toolchain's own flags, or the reason it cannot build, printed.
pub(crate) fn toolchain_args(
    tools: &Toolchain,
    cmd_name: &str,
    mode: BuildMode,
    platform: Platform,
    step: Step,
) -> Result<Vec<String>, ExitCode> {
    tools.clang_args(mode, platform, step).map_err(|reason| {
        panel::stop();
        eprintln!("{cmd_name}: {reason}");
        ExitCode::from(1)
    })
}

/// The same for what goes after a link's libraries.
fn link_end_args(
    tools: &Toolchain,
    cmd_name: &str,
    mode: BuildMode,
    platform: Platform,
    kind: toolchain::LinkKind,
) -> Result<Vec<String>, ExitCode> {
    tools.link_end_args(mode, platform, kind).map_err(|reason| {
        panel::stop();
        eprintln!("{cmd_name}: {reason}");
        ExitCode::from(1)
    })
}

fn push_unique_prefix_map(args: &mut Vec<String>, dir: &Path) {
    let flag = format!("-fdebug-prefix-map={}=.", dir.display());
    if !args.contains(&flag) {
        args.push(flag);
    }
}

fn compile_c_with_clang_macos_repro(
    tools: &Toolchain,
    cmd_name: &str,
    mode: BuildMode,
    platform: Platform,
    files: &CFiles<'_>,
    link: &c_build::NativeLink,
    link_kind: toolchain::LinkKind,
) -> Result<Vec<(String, std::time::Duration)>, ExitCode> {
    let &CFiles {
        c: c_path,
        obj: obj_path,
        bin: bin_path,
    } = files;
    let c_arg = target::normalize_display_path(c_path);
    let obj_arg = target::normalize_display_path(obj_path);
    let bin_arg = target::normalize_display_path(bin_path);
    let obj_dir = obj_path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let canon_obj_dir = toolchain::without_verbatim_prefix(
        &fs::canonicalize(obj_dir).unwrap_or_else(|_| obj_dir.to_path_buf()),
    );
    let c_dir = c_path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let canon_c_dir = toolchain::without_verbatim_prefix(
        &fs::canonicalize(c_dir).unwrap_or_else(|_| c_dir.to_path_buf()),
    );

    let mut cc_args = toolchain_args(tools, cmd_name, mode, platform, Step::CompileDenim)?;
    cc_args.extend(
        platform
            .clang_flags()
            .iter()
            .chain(mode.clang_c_flags())
            .map(|s| (*s).to_string()),
    );
    if let Ok(cwd) = std::env::current_dir() {
        let canon_cwd = toolchain::without_verbatim_prefix(
            &fs::canonicalize(&cwd).unwrap_or_else(|_| cwd.clone()),
        );
        push_unique_prefix_map(&mut cc_args, &cwd);
        push_unique_prefix_map(&mut cc_args, &canon_cwd);
    }
    push_unique_prefix_map(&mut cc_args, &canon_c_dir);
    push_unique_prefix_map(&mut cc_args, &canon_obj_dir);
    cc_args.extend(link.lto.compile_flags().iter().map(|f| (*f).to_string()));
    cc_args.extend(["-c".to_string(), c_arg, "-o".to_string(), obj_arg.clone()]);

    let (cc_out, cc_dur) = verbose::measure(|| tools.cc_command().args(&cc_args).output());
    check_clang_output(tools, cmd_name, c_path, cc_out)?;

    let mut link_args = toolchain_args(tools, cmd_name, mode, platform, Step::Link(link_kind))?;
    link_args.extend(platform.clang_flags().iter().map(|s| (*s).to_string()));
    link_args.extend([
        mode.opt_flag().to_string(),
        "-g".to_string(),
        "-Wl,-reproducible".to_string(),
        format!("-Wl,-oso_prefix,{}/", canon_obj_dir.display()),
        obj_arg,
    ]);
    link_args.extend(link.objects.iter().map(|o| o.display().to_string()));
    link_args.extend(["-o".to_string(), bin_arg]);
    link_args.extend(link.libs.iter().cloned());
    link_args.extend(link_end_args(tools, cmd_name, mode, platform, link_kind)?);
    if link.lto != c_build::Lto::Off {
        link_args.push("-flto".to_string());
        if tools.dsymutil().is_some() {
            // Keeps the object LTO makes, which `dsymutil` reads the debug info from.
            link_args.push(format!(
                "-Wl,-object_path_lto,{}",
                canon_obj_dir.join("lto.o").display()
            ));
        }
    }
    let (link_out, link_dur) = verbose::measure(|| {
        let output = tools.cc_command().args(&link_args).output();
        if output.as_ref().is_ok_and(|o| o.status.success()) {
            let mut dsym_os = bin_path.as_os_str().to_os_string();
            dsym_os.push(".dSYM");
            let dsym_path = PathBuf::from(dsym_os);
            let _ = fs::remove_dir_all(&dsym_path);
            if let Some(dsymutil) = tools.dsymutil() {
                let _ = Command::new(dsymutil)
                    .arg("--oso-prepend-path")
                    .arg(&canon_obj_dir)
                    .arg(bin_path)
                    .arg("-o")
                    .arg(&dsym_path)
                    .output();
            }
        }
        output
    });
    check_clang_output(tools, cmd_name, c_path, link_out)?;

    let name = tools.cc_name();
    let mut commands = link.commands.clone();
    commands.push((verbose::format_shell_cmd(&name, &cc_args), cc_dur));
    commands.push((verbose::format_shell_cmd(&name, &link_args), link_dur));
    Ok(commands)
}

fn format_clang_output_error(
    cc_name: &str,
    cmd_name: &str,
    c_path: &Path,
    output: std::io::Result<std::process::Output>,
) -> Result<(), String> {
    match output {
        Ok(out) if out.status.success() => Ok(()),
        Ok(out) if let Some(library) = missing_library(&out.stderr) => Err(format!(
            "{cmd_name}: cannot link: there is no library for `{library}`, which `libs` in a `[c.*]` section asks for"
        )),
        Ok(_) => Err(format!(
            "{cmd_name}: the generated C did not compile (this is a compiler bug): {}",
            target::normalize_display_path(c_path)
        )),
        Err(e) => Err(format!("{cmd_name}: failed to invoke `{cc_name}`: {e}")),
    }
}

/// The `-l` flag `lld` could not satisfy. The bundled toolchain has few libraries of
/// its own and reads none of the machine's, so this is not the compiler's fault.
fn missing_library(stderr: &[u8]) -> Option<String> {
    String::from_utf8_lossy(stderr)
        .lines()
        .find_map(|line| line.split_once("unable to find library "))
        .map(|(_, library)| library.trim().to_string())
}

fn check_clang_output(
    tools: &Toolchain,
    cmd_name: &str,
    c_path: &Path,
    output: std::io::Result<std::process::Output>,
) -> Result<(), ExitCode> {
    match format_clang_output_error(&tools.cc_name(), cmd_name, c_path, output) {
        Ok(()) => Ok(()),
        Err(msg) => {
            panel::stop();
            eprintln!("{msg}");
            Err(ExitCode::from(1))
        }
    }
}

#[cfg(test)]
mod clang_failure_tests {
    use super::*;

    #[test]
    fn clang_failure_reports_compiler_bug_with_c_path_and_no_pk_location() {
        let dir = std::env::temp_dir().join(format!("denim_clang_bug_test_{}", std::process::id()));
        let _ = fs::create_dir_all(&dir);
        let c_path = dir.join("broken.c");
        let obj_path = dir.join("broken.o");
        fs::write(
            &c_path,
            "#line 13 \"r2.den\"\nint main(void) { return missing_sym; }\n",
        )
        .unwrap();
        let out = Command::new("clang")
            .args(CLANG_RELEASE_FLAGS)
            .arg("-c")
            .arg(&c_path)
            .arg("-o")
            .arg(&obj_path)
            .output();
        let err = format_clang_output_error("clang", "denim build", &c_path, out)
            .expect_err("expected clang compilation failure");
        let _ = fs::remove_dir_all(&dir);
        assert!(err.contains("generated C did not compile"), "{err}");
        assert!(err.contains("compiler bug"), "{err}");
        assert!(err.contains("broken.c"), "{err}");
        assert!(
            !err.contains("r2.den"),
            "must not leak .den location: {err}"
        );
    }
}

#[cfg(test)]
mod windows_exit_tests {
    use super::windows_crash_name;

    #[test]
    fn only_the_systems_error_codes_are_crashes() {
        let crash = |status: u32| windows_crash_name(status.cast_signed());
        assert_eq!(
            crash(0xC000_0005).as_deref(),
            Some("access violation (0xC0000005)")
        );
        assert_eq!(
            crash(0xC000_00FD).as_deref(),
            Some("stack overflow (0xC00000FD)")
        );
        for exit in [0, 1, 70, 255, u32::MAX] {
            assert_eq!(crash(exit), None);
        }
    }
}
