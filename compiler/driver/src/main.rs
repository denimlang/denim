//! The `proto` command: checks, builds, runs, and reports proofs for proto-lang source files.

mod run_cache;
mod target;
mod test_runner;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::sync::atomic::{AtomicUsize, Ordering};

use proto_mir::MirModule;
use proto_prove::{CheckReportEntry, ProofCounts, ProofSummary};
use proto_syntax::SyntaxError;

use self::target::{LoadedTarget, load_target};

const USAGE: &str = "\
usage: proto <command> [args]

commands:
  new     create a package
  build   compile a source file (`proto build [--short] file.pk [-o out]`)
  run     build and run a source file (`proto run [--short] file.pk`)
  test    run tests (--sim runs under the simulator)
  check   type-check and prove a source file (`proto check [--short] file.pk`)
  report  list unproved runtime checks (`proto report [--short] file.pk[:line:col]`)
  fmt     format source files (`proto fmt file.pk ...`)
  fix     apply safe single-option fixes (`proto fix file.pk ...`)
  add     add a dependency";

const UNIMPLEMENTED: [&str; 2] = ["new", "add"];

static TEMP_COUNTER: AtomicUsize = AtomicUsize::new(0);

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        None | Some("help" | "--help" | "-h") => {
            println!("{USAGE}");
            ExitCode::SUCCESS
        }
        Some("build") => cmd_build(&args[1..]),
        Some("run") => cmd_run(&args[1..]),
        Some("test") => test_runner::cmd_test(&args[1..]),
        Some("check") => cmd_check(&args[1..]),
        Some("report") => cmd_report(&args[1..]),
        Some("fmt") => cmd_fmt(&args[1..]),
        Some("fix") => cmd_fix(&args[1..]),
        Some(c) if UNIMPLEMENTED.contains(&c) => {
            eprintln!("proto: `{c}` is not implemented yet");
            ExitCode::from(2)
        }
        Some(c) => {
            eprintln!("proto: unknown command `{c}`\n\n{USAGE}");
            ExitCode::from(2)
        }
    }
}

struct ProvedModule {
    mir: MirModule,
    summary: ProofSummary,
    counts: ProofCounts,
}

fn check_and_prove_target(
    target: &LoadedTarget,
    short_mode: bool,
    enforce_unproved: bool,
) -> Result<ProvedModule, String> {
    if !target.parse_errors.is_empty() {
        let mut errs = target.parse_errors.clone();
        errs.sort_by_key(|e| (e.span.start, e.span.end));
        return Err(target.source_map.render_errors(&errs, short_mode));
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
            is_test_build: false,
        },
    );
    if !checked.errors.is_empty() {
        let errs: Vec<SyntaxError> = checked
            .errors
            .iter()
            .map(proto_sema::SemaError::to_syntax_error)
            .collect();
        return Err(target.source_map.render_errors(&errs, short_mode));
    }
    if !checked.hints.is_empty() {
        let hints: Vec<SyntaxError> = checked
            .hints
            .iter()
            .map(proto_sema::SemaError::to_syntax_error)
            .collect();
        eprint!("{}", target.source_map.render_errors(&hints, short_mode));
    }
    let mut mir = proto_mir::lower(&target.display_name, source, &checked.module);
    let check_errors = proto_check::check_module(source, &mut mir);
    if !check_errors.is_empty() {
        let errs: Vec<SyntaxError> = check_errors
            .iter()
            .map(proto_check::CheckError::to_syntax_error)
            .collect();
        return Err(target.source_map.render_errors(&errs, short_mode));
    }
    let summary = proto_prove::prove_module(&mut mir);
    let ghost_errors = proto_lower::check_alloc_none_ghosts(
        &mir,
        proto_lower::LowerOptions {
            is_test_build: false,
        },
    );
    if !ghost_errors.is_empty() {
        return Err(target.source_map.render_errors(&ghost_errors, short_mode));
    }
    if enforce_unproved
        && target
            .manifest
            .as_ref()
            .is_some_and(|m| m.checks.unproved == proto_pkg::UnprovedMode::Error)
    {
        let unproved_diags = collect_unproved_error_diags(source, &summary, &mir);
        if !unproved_diags.is_empty() {
            return Err(target.source_map.render_errors(&unproved_diags, short_mode));
        }
    }
    let counts = summary.reachable_counts(&mir);
    sync_lockfile(target, &checked.pkg_reports);
    Ok(ProvedModule {
        mir,
        summary,
        counts,
    })
}

fn collect_unproved_error_diags(
    source: &str,
    summary: &ProofSummary,
    mir: &MirModule,
) -> Vec<SyntaxError> {
    let mut entries: Vec<&CheckReportEntry> = summary
        .reachable_entries(mir)
        .into_iter()
        .filter(|e| !e.proved)
        .collect();
    entries.sort_by_key(|e| (e.span.start, e.span.end));
    entries
        .into_iter()
        .map(|entry| {
            let mut diag = entry_to_check_diagnostic(source, entry);
            diag.kind = proto_syntax::DiagnosticKind::Error;
            diag.message = format!(
                "`{}` runs at runtime (`[checks] unproved = \"error\"`)",
                check_snippet(source, entry)
            );
            diag
        })
        .collect()
}

fn sync_lockfile(
    target: &LoadedTarget,
    pkg_reports: &std::collections::HashMap<String, proto_sema::PackageReport>,
) {
    if target.manifest.is_none() {
        return;
    }
    let Some(ref root_dir) = target.root_dir else {
        return;
    };
    let lock_path = root_dir.join("package.lock");
    let prev = proto_pkg::read_lockfile(&lock_path);

    let mut packages = Vec::with_capacity(target.lock_meta.len());
    for meta in &target.lock_meta {
        let report = pkg_reports.get(&meta.name);
        let caps = report
            .map(|r| {
                r.caps
                    .to_lockfile_list()
                    .into_iter()
                    .map(ToString::to_string)
                    .collect()
            })
            .unwrap_or_default();
        let pub_fn_allocs = report
            .map(|r| r.pub_fn_allocs.clone())
            .unwrap_or_default();
        packages.push(proto_pkg::LockedPackage {
            name: meta.name.clone(),
            version: meta.version.clone(),
            path: meta.path.clone(),
            hash: meta.content_hash.clone(),
            caps,
            pub_fn_allocs,
        });
    }

    let lock = proto_pkg::Lockfile {
        toolchain: format!("proto {}", env!("CARGO_PKG_VERSION")),
        packages,
    };

    if let Some(ref old) = prev {
        for notice in proto_pkg::diff_dependency_caps(old, &lock) {
            eprintln!("note: {notice}");
        }
    }

    let text = proto_pkg::format_lockfile(&lock);
    let unchanged = fs::read_to_string(&lock_path)
        .ok()
        .is_some_and(|existing| existing == text);
    if !unchanged {
        let _ = fs::write(&lock_path, text);
    }
}

fn compile_target_to_c(
    target: &LoadedTarget,
    short_mode: bool,
) -> Result<(String, ProofCounts), String> {
    let mut proved = check_and_prove_target(target, short_mode, true)?;
    if proved.mir.entry_fn.is_none() {
        return Err(format!(
            "{}:1:1: no `main` function\n  hint: add `fn main() {{ ... }}`\n",
            target.display_name
        ));
    }
    proto_lower::lower_module(
        &mut proved.mir,
        proto_lower::LowerOptions {
            is_test_build: false,
        },
    );
    Ok((proto_cgen::emit_c(&proved.mir), proved.counts))
}

fn format_counts(counts: ProofCounts) -> String {
    let checks_word = if counts.total_checks == 1 {
        "check"
    } else {
        "checks"
    };
    let runs_word = if counts.runtime_checks == 1 {
        "runs"
    } else {
        "run"
    };
    format!(
        "{} {checks_word}, {} proved, {} {runs_word} at runtime",
        counts.total_checks, counts.proved_checks, counts.runtime_checks
    )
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

fn check_snippet<'a>(source: &'a str, entry: &'a CheckReportEntry) -> &'a str {
    source
        .get(entry.span.start..entry.span.end)
        .map(str::trim)
        .filter(|s| !s.is_empty() && !s.contains('\n') && s.len() <= 60)
        .unwrap_or(&entry.fact_desc)
}

fn parse_report_target(raw: &str) -> (&str, Option<(u32, u32)>) {
    if let Some((prefix, col_str)) = raw.rsplit_once(':')
        && let Ok(col) = col_str.parse::<u32>()
        && let Some((file_part, line_str)) = prefix.rsplit_once(':')
        && let Ok(line) = line_str.parse::<u32>()
        && !file_part.is_empty()
    {
        return (file_part, Some((line, col)));
    }
    (raw, None)
}

fn entry_to_check_diagnostic(source: &str, entry: &CheckReportEntry) -> SyntaxError {
    let snippet = check_snippet(source, entry);
    let mut diag = SyntaxError::check(format!("`{snippet}` runs at runtime"), entry.span);
    if let Some(reason) = &entry.reason {
        diag = diag.with_label(reason.clone());
    }
    if !entry.known.is_empty() {
        let formatted: Vec<String> = entry
            .known
            .iter()
            .map(|k| match k.line {
                Some(line) => format!("{} (line {line})", k.text),
                None => k.text.clone(),
            })
            .collect();
        diag = diag.with_known(formatted.join(", "));
    }
    if let Some(missing) = &entry.missing {
        diag = diag.with_missing(missing.clone());
    }
    if !entry.fixes.is_empty() {
        diag = diag.with_fix(entry.fixes.join("\n"));
    }
    diag
}

fn parse_single_file_args<'a>(
    cmd: &str,
    usage: &str,
    args: &'a [String],
) -> Result<(&'a str, bool), ExitCode> {
    let mut short_mode = false;
    let mut file_arg: Option<&'a str> = None;
    for arg in args {
        match arg.as_str() {
            "--short" => short_mode = true,
            a if a.starts_with('-') => {
                eprintln!("{cmd}: unknown flag `{a}`\n\nusage: {usage}");
                return Err(ExitCode::from(2));
            }
            a if file_arg.is_none() => file_arg = Some(a),
            other => {
                eprintln!("{cmd}: unexpected argument `{other}`\n\nusage: {usage}");
                return Err(ExitCode::from(2));
            }
        }
    }
    match file_arg {
        Some(f) => Ok((f, short_mode)),
        None => {
            eprintln!("{cmd}: missing source file\n\nusage: {usage}");
            Err(ExitCode::from(2))
        }
    }
}

fn cmd_check(args: &[String]) -> ExitCode {
    let (raw_path, short_mode) =
        match parse_single_file_args("proto check", "proto check [--short] <file.pk|dir>", args) {
            Ok(v) => v,
            Err(code) => return code,
        };
    let path = Path::new(raw_path);
    let target = match load_target(path, short_mode) {
        Ok(t) => t,
        Err(e) => {
            e.print("proto check");
            return ExitCode::from(1);
        }
    };
    let proved = match check_and_prove_target(&target, short_mode, true) {
        Ok(p) => p,
        Err(diag) => {
            eprint!("{diag}");
            return ExitCode::from(1);
        }
    };
    println!(
        "checked {}: {}",
        target.display_name,
        format_counts(proved.counts)
    );
    ExitCode::SUCCESS
}

fn cmd_report(args: &[String]) -> ExitCode {
    let mut short_mode = false;
    let mut target_arg: Option<&str> = None;
    for arg in args {
        match arg.as_str() {
            "--short" => short_mode = true,
            a if a.starts_with('-') => {
                eprintln!(
                    "proto report: unknown flag `{a}`\n\nusage: proto report [--short] <file.pk[:line:col]>"
                );
                return ExitCode::from(2);
            }
            a if target_arg.is_none() => target_arg = Some(a),
            other => {
                eprintln!(
                    "proto report: unexpected argument `{other}`\n\nusage: proto report [--short] <file.pk[:line:col]>"
                );
                return ExitCode::from(2);
            }
        }
    }

    let Some(raw_target) = target_arg else {
        eprintln!(
            "proto report: missing source file\n\nusage: proto report [--short] <file.pk[:line:col]>"
        );
        return ExitCode::from(2);
    };

    let (file_str, filter_loc) = parse_report_target(raw_target);
    let path = Path::new(file_str);
    let target = match load_target(path, short_mode) {
        Ok(t) => t,
        Err(e) => {
            e.print("proto report");
            return ExitCode::from(1);
        }
    };
    let display_name = target.display_name.clone();
    let source = target.source_map.combined().to_string();
    let proved = match check_and_prove_target(&target, false, false) {
        Ok(p) => p,
        Err(diag) => {
            eprint!("{diag}");
            return ExitCode::from(1);
        }
    };

    let mut unproved: Vec<(&CheckReportEntry, u32, u32)> = proved
        .summary
        .reachable_entries(&proved.mir)
        .into_iter()
        .filter(|e| !e.proved)
        .map(|e| {
            let (line, col) = line_col_of(&source, e.span.start);
            (e, line, col)
        })
        .collect();
    unproved.sort_by_key(|(e, line, col)| (*line, *col, e.span.end));

    if let Some((want_line, want_col)) = filter_loc {
        let matched: Vec<SyntaxError> = unproved
            .iter()
            .filter(|(_, line, col)| *line == want_line && *col == want_col)
            .map(|(e, _, _)| entry_to_check_diagnostic(&source, e))
            .collect();
        if matched.is_empty() {
            eprintln!("proto report: no unproved check at `{display_name}:{want_line}:{want_col}`");
            return ExitCode::from(1);
        }
        print!("{}", proto_syntax::render_errors(&display_name, &source, &matched));
        return ExitCode::SUCCESS;
    }

    if short_mode {
        print_short_report(&display_name, &source, proved.counts, &unproved);
        return ExitCode::SUCCESS;
    }

    if !unproved.is_empty() {
        let diags: Vec<SyntaxError> = unproved
            .iter()
            .map(|(e, _, _)| entry_to_check_diagnostic(&source, e))
            .collect();
        if target.source_map.entries().len() == 1 {
            print!("{}", proto_syntax::render_errors(&display_name, &source, &diags));
        } else {
            print!("{}", target.source_map.render_errors(&diags, false));
        }
        println!();
    }
    println!("{display_name}: {}", format_counts(proved.counts));
    ExitCode::SUCCESS
}

fn print_short_report(
    display_name: &str,
    source: &str,
    counts: proto_prove::ProofCounts,
    unproved: &[(&CheckReportEntry, u32, u32)],
) {
    println!("{display_name}: {}", format_counts(counts));
    if unproved.is_empty() {
        return;
    }
    type LocatedCheck<'a> = (&'a CheckReportEntry, u32, u32);
    let mut groups: Vec<(&str, Vec<LocatedCheck<'_>>)> = Vec::new();
    for item in unproved {
        if let Some((_, list)) = groups.iter_mut().find(|(name, _)| *name == item.0.fn_name) {
            list.push(*item);
        } else {
            groups.push((item.0.fn_name.as_str(), vec![*item]));
        }
    }
    for (fn_name, items) in &groups {
        if fn_name.starts_with("the closure on line ") || fn_name.starts_with("global ") {
            println!("\n  {fn_name}");
        } else {
            println!("\n  fn {fn_name}");
        }
        let max_loc = items
            .iter()
            .map(|(_, l, c)| format!("{l}:{c}").len())
            .max()
            .unwrap_or(0);
        let max_snip = items
            .iter()
            .map(|(e, _, _)| check_snippet(source, e).len())
            .max()
            .unwrap_or(0);
        for (entry, line, col) in items {
            let loc = format!("{line}:{col}");
            let snip = check_snippet(source, entry);
            let reason = entry.reason.as_deref().unwrap_or("");
            println!("    {loc:<max_loc$}  {snip:<max_snip$}   {reason}");
        }
    }
    let (_, first_line, first_col) = unproved[0];
    println!("\ndetails: proto report {display_name}:{first_line}:{first_col}");
}

fn cmd_build(args: &[String]) -> ExitCode {
    let mut short_mode = false;
    let mut src_arg: Option<&str> = None;
    let mut out_arg: Option<PathBuf> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--short" => {
                short_mode = true;
                i += 1;
            }
            "-o" => {
                let Some(out) = args.get(i + 1) else {
                    eprintln!("proto build: missing output path after `-o`\n\nusage: proto build [--short] <file.pk> [-o <out>]");
                    return ExitCode::from(2);
                };
                out_arg = Some(PathBuf::from(out));
                i += 2;
            }
            a if a.starts_with('-') => {
                eprintln!("proto build: unknown flag `{a}`\n\nusage: proto build [--short] <file.pk> [-o <out>]");
                return ExitCode::from(2);
            }
            arg if src_arg.is_none() => {
                src_arg = Some(arg);
                i += 1;
            }
            other => {
                eprintln!("proto build: unexpected argument `{other}`\n\nusage: proto build [--short] <file.pk> [-o <out>]");
                return ExitCode::from(2);
            }
        }
    }

    let Some(src_str) = src_arg else {
        eprintln!("proto build: missing source file\n\nusage: proto build [--short] <file.pk> [-o <out>]");
        return ExitCode::from(2);
    };
    let path = Path::new(src_str);
    let target = match load_target(path, short_mode) {
        Ok(t) => t,
        Err(e) => {
            e.print("proto build");
            return ExitCode::from(1);
        }
    };
    let out_path = out_arg.unwrap_or_else(|| {
        if path.is_dir() {
            path.join(&target.display_name)
        } else {
            let stem = path.file_stem().and_then(|s| s.to_str()).unwrap_or("a.out");
            path.with_file_name(stem)
        }
    });
    let file_name = target.display_name.clone();
    let (c_source, counts) = match compile_target_to_c(&target, short_mode) {
        Ok(res) => res,
        Err(diag) => {
            eprint!("{diag}");
            return ExitCode::from(1);
        }
    };

    let tmp_dir = match create_temp_dir("proto-build") {
        Ok(d) => d,
        Err(e) => {
            eprintln!("proto build: cannot create temporary directory: {e}");
            return ExitCode::from(1);
        }
    };
    let c_path = tmp_dir.join("main.c");

    let exit = (|| -> ExitCode {
        if let Err(e) = fs::write(&c_path, &c_source) {
            eprintln!("proto build: cannot write `{}`: {e}", c_path.display());
            return ExitCode::from(1);
        }
        if let Err(code) = compile_c_with_clang("proto build", &c_path, &out_path) {
            return code;
        }
        println!("built {file_name}: {}", format_counts(counts));
        ExitCode::SUCCESS
    })();

    let _ = fs::remove_dir_all(&tmp_dir);
    exit
}

fn cmd_run(args: &[String]) -> ExitCode {
    let (raw_path, short_mode) =
        match parse_single_file_args("proto run", "proto run [--short] <file.pk|dir>", args) {
            Ok(v) => v,
            Err(code) => return code,
        };
    let path = Path::new(raw_path);
    let target = match load_target(path, short_mode) {
        Ok(t) => t,
        Err(e) => {
            e.print("proto run");
            return ExitCode::from(1);
        }
    };
    let cache = match run_cache::RunCacheEntry::for_source(
        path,
        &target.display_name,
        &target.cache_fingerprint,
    ) {
        Ok(entry) => entry,
        Err(e) => {
            eprintln!("proto run: cannot prepare cache directory: {e}");
            return ExitCode::from(1);
        }
    };

    if !cache.is_fresh() {
        let (c_source, _) = match compile_target_to_c(&target, short_mode) {
            Ok(res) => res,
            Err(diag) => {
                eprint!("{diag}");
                return ExitCode::from(1);
            }
        };
        if let Err(code) = build_into_run_cache(&cache, &c_source) {
            return code;
        }
    }

    match Command::new(&cache.bin_path).status() {
        Ok(status) => exit_code_from_status(status),
        Err(e) => {
            eprintln!("proto run: failed to execute compiled binary: {e}");
            ExitCode::from(1)
        }
    }
}

fn exit_code_from_status(status: std::process::ExitStatus) -> ExitCode {
    if let Some(code) = status.code() {
        return ExitCode::from(u8::try_from(code).unwrap_or(1));
    }
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        if let Some(sig) = status.signal() {
            let name = signal_name(sig);
            eprintln!("program crashed: {name} (signal {sig})");
            return ExitCode::from(u8::try_from(128 + sig).unwrap_or(128));
        }
    }
    ExitCode::from(1)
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

fn build_into_run_cache(cache: &run_cache::RunCacheEntry, c_source: &str) -> Result<(), ExitCode> {
    let pid = std::process::id();
    let seq = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let c_path = cache.dir.join(format!("tmp-{pid}-{seq}.c"));
    let tmp_bin = cache.dir.join(format!("tmp-{pid}-{seq}.bin"));

    let result = (|| -> Result<(), ExitCode> {
        if let Err(e) = fs::write(&c_path, c_source) {
            eprintln!("proto run: cannot write `{}`: {e}", c_path.display());
            return Err(ExitCode::from(1));
        }
        compile_c_with_clang("proto run", &c_path, &tmp_bin)?;
        if let Err(e) = cache.commit(&tmp_bin) {
            eprintln!("proto run: cannot update cached binary: {e}");
            return Err(ExitCode::from(1));
        }
        Ok(())
    })();

    let _ = fs::remove_file(&c_path);
    if result.is_err() {
        let _ = fs::remove_file(&tmp_bin);
    }
    result
}

fn cmd_fmt(args: &[String]) -> ExitCode {
    if args.is_empty() {
        eprintln!("proto fmt: missing source file\n\nusage: proto fmt <file.pk> ...");
        return ExitCode::from(2);
    }
    let mut had_error = false;
    for raw in args {
        let path = Path::new(raw);
        let source = match fs::read_to_string(path) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("proto fmt: cannot read `{}`: {e}", path.display());
                had_error = true;
                continue;
            }
        };
        match proto_syntax::format_source(&source) {
            Ok(formatted) => {
                if formatted != source
                    && let Err(e) = fs::write(path, formatted)
                {
                    eprintln!("proto fmt: cannot write `{}`: {e}", path.display());
                    had_error = true;
                }
            }
            Err(errors) => {
                let file_name = target::normalize_display_path(path);
                eprint!("{}", proto_syntax::render_errors(&file_name, &source, &errors));
                had_error = true;
            }
        }
    }
    if had_error {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}

fn cmd_fix(args: &[String]) -> ExitCode {
    if args.is_empty() {
        eprintln!("proto fix: missing source file\n\nusage: proto fix <file.pk> ...");
        return ExitCode::from(2);
    }
    let mut had_error = false;
    for raw in args {
        let path = Path::new(raw);
        let original = match fs::read_to_string(path) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("proto fix: cannot read `{}`: {e}", path.display());
                had_error = true;
                continue;
            }
        };
        let label = display_target(path);
        let mut current = original.clone();
        let mut applied_lines: Vec<(u32, String)> = Vec::new();

        for _pass in 0..4 {
            let checked = proto_sema::check(&current);
            let mut fixes: Vec<proto_syntax::SafeFix> = checked
                .errors
                .into_iter()
                .filter_map(|e| e.safe_fix)
                .collect();
            if fixes.is_empty() {
                break;
            }
            fixes.sort_by_key(|f| (f.span.start, f.span.end));

            // Keep only non-overlapping edits within bounds of `current`.
            let mut selected: Vec<proto_syntax::SafeFix> = Vec::new();
            let mut last_end = 0usize;
            for f in fixes {
                if f.span.start <= f.span.end
                    && f.span.end <= current.len()
                    && (selected.is_empty() || f.span.start >= last_end)
                {
                    last_end = f.span.end;
                    selected.push(f);
                }
            }
            if selected.is_empty() {
                break;
            }

            for f in &selected {
                let (line, _) = line_col_of(&current, f.span.start);
                applied_lines.push((line, f.description.clone()));
            }
            for f in selected.into_iter().rev() {
                current.replace_range(f.span.start..f.span.end, &f.replacement);
            }
        }

        if current != original {
            if let Err(e) = fs::write(path, &current) {
                eprintln!("proto fix: cannot write `{}`: {e}", path.display());
                had_error = true;
                continue;
            }
            for (line, desc) in applied_lines {
                println!("{label}:{line}: {desc}");
            }
        }
    }
    if had_error {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}

pub(crate) fn compile_c_with_clang(cmd_name: &str, c_path: &Path, bin_path: &Path) -> Result<(), ExitCode> {
    let compile_status = Command::new("clang")
        .args([
            "-std=c11",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-pedantic",
            "-fno-strict-aliasing",
        ])
        .arg(c_path)
        .arg("-o")
        .arg(bin_path)
        .status();

    match compile_status {
        Ok(status) if status.success() => Ok(()),
        Ok(status) => {
            eprintln!(
                "{cmd_name}: clang failed with status {}",
                status.code().unwrap_or(1)
            );
            Err(ExitCode::from(1))
        }
        Err(e) => {
            eprintln!("{cmd_name}: failed to invoke `clang`: {e}");
            Err(ExitCode::from(1))
        }
    }
}

pub(crate) fn create_temp_dir(prefix: &str) -> std::io::Result<PathBuf> {
    let pid = std::process::id();
    let seq = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("{prefix}-{pid}-{seq}"));
    fs::create_dir_all(&dir)?;
    Ok(dir)
}
