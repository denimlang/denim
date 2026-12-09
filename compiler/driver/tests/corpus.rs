//! File-based test corpus harness for `proto-lang/tests/run/*.pk` and `proto-lang/tests/reject/*.pk`.
//!
//! Directive conventions:
//! - `tests/run/*.pk`:
//!   - `// expect: <line>` (one per expected stdout line; exit code must be 0)
//!   - `// expect-empty` (expects empty stdout and exit code 0)
//!   - `// trap: <filename.pk>:<line>` (expects non-zero exit, stderr contains `<filename.pk>:<line>`,
//!     and stderr has no ASan/UBSan findings)
//!   - `// trap-contains: <substring>` (optional extra substring check on trap stderr)
//! - `tests/reject/*.pk`:
//!   - `// error-line: <1-based line>` (line of the first diagnostic, lowest `span.start`)
//!   - `// error-contains: <substring>` (substring expected in the rendered first diagnostic)
//! - Set `PROTO_CORPUS=<text>` to run only corpus files whose filename contains `<text>`.

mod common;

use common::clang_runs as clang_available;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

const MIN_RUN_TESTS: usize = 60;
const MIN_REJECT_TESTS: usize = 40;

const CLANG_FLAGS: &[&str] = &[
    "-std=c11",
    "-Wall",
    "-Wextra",
    "-Werror",
    "-pedantic",
    "-fno-strict-aliasing",
    "-fsanitize=undefined,address",
    "-fno-omit-frame-pointer",
    "-DPROTO_CHECK_LEAKS",
];

const SANITIZER_MARKERS: &[&str] = &[
    "AddressSanitizer",
    "UndefinedBehaviorSanitizer",
    "runtime error:",
];

static TEMP_COUNTER: AtomicUsize = AtomicUsize::new(0);

#[derive(Debug, Clone)]
enum RunExpectation {
    Output(String),
    Trap {
        location: String,
        contains: Vec<String>,
    },
}

#[derive(Debug, Clone)]
struct RunCase {
    path: PathBuf,
    file_name: String,
    source: String,
    spec_tags: Vec<String>,
    expectation: RunExpectation,
}

#[derive(Debug, Clone)]
struct RejectCase {
    path: PathBuf,
    file_name: String,
    source: String,
    spec_tags: Vec<String>,
    error_line: usize,
    error_contains: Vec<String>,
}

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(tag: &str) -> Result<Self, String> {
        let pid = std::process::id();
        let seq = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let sanitized: String = tag
            .chars()
            .map(|c| {
                if c.is_ascii_alphanumeric() || c == '-' || c == '_' {
                    c
                } else {
                    '_'
                }
            })
            .collect();
        let path = std::env::temp_dir().join(format!("proto-corpus-{sanitized}-{pid}-{seq}"));
        fs::create_dir_all(&path)
            .map_err(|e| format!("failed to create temp dir `{}`: {e}", path.display()))?;
        Ok(Self { path })
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn corpus_dir(subdir: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests")
        .join(subdir)
}

fn collect_pk_files(dir: &Path) -> Result<Vec<PathBuf>, String> {
    let entries = fs::read_dir(dir)
        .map_err(|e| format!("failed to read corpus directory `{}`: {e}", dir.display()))?;
    let mut files = Vec::new();
    for entry in entries {
        let entry = entry.map_err(|e| format!("failed to read dir entry: {e}"))?;
        let path = entry.path();
        if path.extension().and_then(|s| s.to_str()) == Some("pk") {
            files.push(path);
        }
    }
    files.sort();
    Ok(files)
}

fn corpus_filter() -> Option<String> {
    std::env::var("PROTO_CORPUS")
        .ok()
        .filter(|value| !value.is_empty())
}

fn filter_pk_files(files: Vec<PathBuf>, filter: Option<&str>) -> Vec<PathBuf> {
    let Some(needle) = filter else {
        return files;
    };
    files
        .into_iter()
        .filter(|path| {
            path.file_name()
                .and_then(|name| name.to_str())
                .is_some_and(|name| name.contains(needle))
        })
        .collect()
}

fn collect_filtered_pk_files(subdir: &str, filter: Option<&str>) -> Result<Vec<PathBuf>, String> {
    let dir = corpus_dir(subdir);
    Ok(filter_pk_files(collect_pk_files(&dir)?, filter))
}

fn byte_offset_to_line(source: &str, byte_offset: usize) -> usize {
    let clamped = byte_offset.min(source.len());
    source.as_bytes()[..clamped]
        .iter()
        .filter(|&&b| b == b'\n')
        .count()
        + 1
}

fn parse_spec_tags(source: &str) -> Vec<String> {
    let Some(first_line) = source.lines().next() else {
        return Vec::new();
    };
    let Some(rest) = first_line.trim_start().strip_prefix("// spec:") else {
        return Vec::new();
    };
    rest.split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(ToString::to_string)
        .collect()
}

fn format_failure_with_spec_tags(spec_tags: &[String], err: String) -> String {
    if spec_tags.is_empty() {
        return err;
    }
    let tag_text = format!("fails {}", spec_tags.join(", "));
    match err.split_once('\n') {
        Some((first, rest)) => format!("{first} ({tag_text})\n{rest}"),
        None => format!("{err} ({tag_text})"),
    }
}

fn parse_run_case(path: PathBuf) -> Result<RunCase, String> {
    let file_name = path
        .file_name()
        .and_then(|s| s.to_str())
        .ok_or_else(|| format!("invalid UTF-8 file name: `{}`", path.display()))?
        .to_string();
    let source = fs::read_to_string(&path)
        .map_err(|e| format!("failed to read `{}`: {e}", path.display()))?;

    let mut expect_lines: Vec<String> = Vec::new();
    let mut expect_empty = false;
    let mut trap_location: Option<String> = None;
    let mut trap_contains: Vec<String> = Vec::new();

    for line in source.lines() {
        let trimmed = line.trim_start();
        if !trimmed.starts_with("//") {
            break;
        }
        if let Some(rest) = trimmed.strip_prefix("// expect:") {
            let val = rest.strip_prefix(' ').unwrap_or(rest);
            expect_lines.push(val.to_string());
        } else if trimmed == "// expect-empty" || trimmed.starts_with("// expect-empty ") {
            expect_empty = true;
        } else if let Some(rest) = trimmed.strip_prefix("// trap:") {
            if trap_location.is_some() {
                return Err(format!("{file_name}: duplicate `// trap:` directive"));
            }
            let loc = rest.trim();
            if loc.is_empty() {
                return Err(format!("{file_name}: empty `// trap:` directive"));
            }
            trap_location = Some(loc.to_string());
        } else if let Some(rest) = trimmed.strip_prefix("// trap-contains:") {
            let sub = rest.strip_prefix(' ').unwrap_or(rest);
            trap_contains.push(sub.to_string());
        }
    }

    let has_expect = !expect_lines.is_empty() || expect_empty;
    let expectation = match (has_expect, trap_location) {
        (true, Some(_)) => {
            return Err(format!(
                "{file_name}: cannot combine `// expect` and `// trap` directives"
            ));
        }
        (false, None) => {
            return Err(format!(
                "{file_name}: missing `// expect:`, `// expect-empty`, or `// trap:` directive"
            ));
        }
        (true, None) => {
            if expect_empty && !expect_lines.is_empty() {
                return Err(format!(
                    "{file_name}: cannot combine `// expect-empty` with `// expect:`"
                ));
            }
            if !trap_contains.is_empty() {
                return Err(format!(
                    "{file_name}: `// trap-contains:` requires `// trap:`"
                ));
            }
            let expected = if expect_empty {
                String::new()
            } else {
                let mut out = expect_lines.join("\n");
                out.push('\n');
                out
            };
            RunExpectation::Output(expected)
        }
        (false, Some(location)) => RunExpectation::Trap {
            location,
            contains: trap_contains,
        },
    };

    let spec_tags = parse_spec_tags(&source);

    Ok(RunCase {
        path,
        file_name,
        source,
        spec_tags,
        expectation,
    })
}

fn parse_reject_case(path: PathBuf) -> Result<RejectCase, String> {
    let file_name = path
        .file_name()
        .and_then(|s| s.to_str())
        .ok_or_else(|| format!("invalid UTF-8 file name: `{}`", path.display()))?
        .to_string();
    let source = fs::read_to_string(&path)
        .map_err(|e| format!("failed to read `{}`: {e}", path.display()))?;

    let mut error_line: Option<usize> = None;
    let mut error_contains: Vec<String> = Vec::new();

    for line in source.lines() {
        let trimmed = line.trim_start();
        if !trimmed.starts_with("//") {
            break;
        }
        if let Some(rest) = trimmed.strip_prefix("// error-line:") {
            let parsed = rest.trim().parse::<usize>().map_err(|e| {
                format!(
                    "{file_name}: invalid `// error-line:` value `{}`: {e}",
                    rest.trim()
                )
            })?;
            if parsed == 0 {
                return Err(format!("{file_name}: `// error-line:` must be >= 1"));
            }
            error_line = Some(parsed);
        } else if let Some(rest) = trimmed.strip_prefix("// error-contains:") {
            let sub = rest.strip_prefix(' ').unwrap_or(rest);
            if sub.is_empty() {
                return Err(format!("{file_name}: empty `// error-contains:` directive"));
            }
            error_contains.push(sub.to_string());
        }
    }

    let error_line =
        error_line.ok_or_else(|| format!("{file_name}: missing `// error-line:` directive"))?;
    if error_contains.is_empty() {
        return Err(format!(
            "{file_name}: missing `// error-contains:` directive"
        ));
    }

    let spec_tags = parse_spec_tags(&source);

    Ok(RejectCase {
        path,
        file_name,
        source,
        spec_tags,
        error_line,
        error_contains,
    })
}

/// Compiles a `.pk` source through sema -> MIR -> check -> prove -> certify -> lower -> C11,
/// returning `(safety_net_c, proved_c, reachable_proof_counts)`.
/// `safety_net_c` keeps all proved checks AND all `EntryAssume` checks (`elems.rs`, `forall.rs`,
/// `structs.rs`, parameter/requirement entries) as runtime asserts (`C9`).
fn compile_to_c_pair(
    file_name: &str,
    source: &str,
) -> Result<(String, String, proto_prove::ProofCounts), String> {
    let checked = proto_sema::check(source);
    if !checked.errors.is_empty() {
        return Err(format!(
            "sema failed for `{file_name}`:\n{}",
            proto_sema::render_errors(file_name, source, &checked.errors)
        ));
    }
    let mut mir = proto_mir::lower(file_name, source, &checked.module);
    let check_errors = proto_check::check_module(source, &mut mir);
    if !check_errors.is_empty() {
        return Err(format!(
            "check failed for `{file_name}`:\n{}",
            proto_check::render_errors(file_name, source, &check_errors)
        ));
    }
    let (mut summary, cert) = proto_prove::prove_module_with_cert(&mut mir);
    let cert_report = proto_certify::certify_module(&mut mir, &cert);
    if cert_report.rejected_checks > 0 {
        return Err(format!(
            "certify rejected {} check(s) in `{file_name}`: {:?}",
            cert_report.rejected_checks, cert_report.rejections
        ));
    }
    summary.sync_certified(&mir);
    let opts = proto_lower::LowerOptions {
        is_test_build: false,
    };
    let ghost_errors = proto_lower::check_alloc_none_ghosts(&mir, opts);
    if !ghost_errors.is_empty() {
        return Err(format!(
            "post-prove check failed for `{file_name}`:\n{}",
            proto_syntax::render_errors(file_name, source, &ghost_errors)
        ));
    }
    let counts = summary.reachable_counts(&mir);
    let mut mir_safety_net = mir.clone();
    proto_lower::lower_module_safety_net(&mut mir_safety_net, opts);
    let c_safety_net = proto_cgen::emit_c(&mir_safety_net);
    proto_lower::lower_module(&mut mir, opts);
    let c_proved = proto_cgen::emit_c(&mir);
    Ok((c_safety_net, c_proved, counts))
}

/// Compiles emitted C11 source with clang + ASan/UBSan in an isolated temp dir and executes it.
fn compile_and_run_c(tag: &str, c_source: &str) -> Result<Output, String> {
    let tmp = TempDir::new(tag)?;
    let c_path = tmp.path().join("prog.c");
    let bin_path = tmp.path().join("prog");

    fs::write(&c_path, c_source)
        .map_err(|e| format!("failed to write C file `{}`: {e}", c_path.display()))?;

    let compile = Command::new("clang")
        .args(CLANG_FLAGS)
        .arg(&c_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .map_err(|e| format!("failed to invoke clang: {e}"))?;

    if !compile.status.success() {
        return Err(format!(
            "clang failed with status {:?}:\nstderr:\n{}\n--- emitted C ---\n{c_source}",
            compile.status.code(),
            String::from_utf8_lossy(&compile.stderr)
        ));
    }

    let mut cmd = Command::new(&bin_path);
    if !cfg!(target_os = "macos") {
        cmd.env("ASAN_OPTIONS", "detect_leaks=1");
    }
    cmd.output().map_err(|e| {
        format!(
            "failed to run compiled binary `{}`: {e}",
            bin_path.display()
        )
    })
}

fn check_no_sanitizer_errors(file_name: &str, stderr: &str) -> Result<(), String> {
    for marker in SANITIZER_MARKERS {
        if stderr.contains(marker) {
            return Err(format!(
                "{file_name}: sanitizer alarm (`{marker}`) detected in stderr:\n{stderr}"
            ));
        }
    }
    Ok(())
}

/// Compiles and runs a single `tests/run/*.pk` case against the provided C source and checks its expectation.
fn run_single_case(case: &RunCase, tag_suffix: &str, c_source: &str) -> Result<Output, String> {
    let tag = format!("{}-{tag_suffix}", case.file_name);
    let output = compile_and_run_c(&tag, c_source).map_err(|e| {
        format!(
            "{} [{tag_suffix}] ({}): {e}",
            case.file_name,
            case.path.display()
        )
    })?;
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);

    check_no_sanitizer_errors(&case.file_name, &stderr)?;

    match &case.expectation {
        RunExpectation::Output(expected) => {
            if !output.status.success() {
                return Err(format!(
                    "{} [{tag_suffix}]: expected exit 0, got {:?}\nstdout:\n{stdout}\nstderr:\n{stderr}",
                    case.file_name,
                    output.status.code()
                ));
            }
            if stdout != *expected {
                return Err(format!(
                    "{} [{tag_suffix}]: stdout mismatch\nexpected:\n{expected:?}\nactual:\n{stdout:?}\nstderr:\n{stderr}",
                    case.file_name
                ));
            }
            Ok(output)
        }
        RunExpectation::Trap { location, contains } => {
            if output.status.success() {
                return Err(format!(
                    "{} [{tag_suffix}]: expected non-zero trap exit (`{location}`), but exited 0\nstdout:\n{stdout}\nstderr:\n{stderr}",
                    case.file_name
                ));
            }
            if !stderr.contains(location.as_str()) {
                return Err(format!(
                    "{} [{tag_suffix}]: expected trap stderr to contain `{location}`\nactual stderr:\n{stderr}",
                    case.file_name
                ));
            }
            for needle in contains {
                if !stderr.contains(needle.as_str()) {
                    return Err(format!(
                        "{} [{tag_suffix}]: expected trap stderr to contain `{needle}`\nactual stderr:\n{stderr}",
                        case.file_name
                    ));
                }
            }
            Ok(output)
        }
    }
}

/// Soundness gate + safety net: runs a test case with proved checks and `EntryAssume` checks kept
/// as runtime asserts (`safety-net`) and with certified checks deleted (`prover-on`), verifying
/// identical behavior and zero firing asserts.
fn run_soundness_gate(case: &RunCase) -> Result<proto_prove::ProofCounts, String> {
    let (c_safety_net, c_proved, counts) = compile_to_c_pair(&case.file_name, &case.source)?;
    let out_off = run_single_case(case, "safety-net", &c_safety_net)?;
    if c_proved != c_safety_net {
        let out_on = run_single_case(case, "prover-on", &c_proved)?;
        if out_off.status.success() != out_on.status.success() {
            return Err(format!(
                "{}: SOUNDNESS VIOLATION: safety-net exit {:?} != prover-on exit {:?}",
                case.file_name,
                out_off.status.code(),
                out_on.status.code()
            ));
        }
        if out_off.stdout != out_on.stdout {
            return Err(format!(
                "{}: SOUNDNESS VIOLATION: safety-net stdout != prover-on stdout\nsafety-net: {:?}\nprover-on:  {:?}",
                case.file_name,
                String::from_utf8_lossy(&out_off.stdout),
                String::from_utf8_lossy(&out_on.stdout)
            ));
        }
        if !out_off.status.success() && out_off.stderr != out_on.stderr {
            return Err(format!(
                "{}: SOUNDNESS VIOLATION: trap stderr differed between safety-net and prover-on\nsafety-net: {}\nprover-on:  {}",
                case.file_name,
                String::from_utf8_lossy(&out_off.stderr),
                String::from_utf8_lossy(&out_on.stderr)
            ));
        }
    }
    Ok(counts)
}

fn find_post_check_reject_error(
    case: &RejectCase,
    mir: &mut proto_mir::MirModule,
) -> Result<(usize, String), String> {
    let (mut summary, cert) = proto_prove::prove_module_with_cert(mir);
    let cert_report = proto_certify::certify_module(mir, &cert);
    if cert_report.rejected_checks != 0 {
        return Err(format!(
            "{}: certify rejected {} check(s): {:?}",
            case.file_name, cert_report.rejected_checks, cert_report.rejections
        ));
    }
    summary.sync_certified(mir);
    if let Some(first_contract) = summary
        .entries
        .iter()
        .filter(|e| e.statically_refuted || e.pub_missing_req.is_some())
        .min_by_key(|e| e.span.start)
    {
        let out = Command::new(env!("CARGO_BIN_EXE_proto"))
            .env("PROTO_PROOF_STORE_DIR", "off")
            .args(["check", case.path.to_str().expect("utf8 path")])
            .output()
            .expect("run proto check on contract reject test");
        if out.status.success() {
            return Err(format!(
                "{}: expected proto check to fail on contract error",
                case.file_name
            ));
        }
        return Ok((
            byte_offset_to_line(&case.source, first_contract.span.start),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        ));
    }
    let ghost_errors = proto_lower::check_alloc_none_ghosts(
        mir,
        proto_lower::LowerOptions {
            is_test_build: false,
        },
    );
    if ghost_errors.is_empty() {
        return Err(format!(
            "{} ({}): expected compilation error on line {}, but succeeded",
            case.file_name,
            case.path.display(),
            case.error_line
        ));
    }
    let first_err = ghost_errors
        .iter()
        .min_by_key(|e| e.span.start)
        .expect("ghost_errors is non-empty");
    Ok((
        byte_offset_to_line(&case.source, first_err.span.start),
        proto_syntax::render_errors(
            &case.file_name,
            &case.source,
            std::slice::from_ref(first_err),
        ),
    ))
}

/// Verifies a single `tests/reject/*.pk` case fails compilation at the expected first-error line and phrase.
fn check_single_reject_case(case: &RejectCase) -> Result<(), String> {
    let checked = proto_sema::check(&case.source);
    let (actual_line, rendered_first) = if !checked.errors.is_empty() {
        let first_err = checked
            .errors
            .iter()
            .min_by_key(|e| e.span.start)
            .expect("errors is non-empty");
        (
            byte_offset_to_line(&case.source, first_err.span.start),
            proto_sema::render_error(&case.file_name, &case.source, first_err),
        )
    } else {
        let mut mir = proto_mir::lower(&case.file_name, &case.source, &checked.module);
        let check_errors = proto_check::check_module(&case.source, &mut mir);
        if !check_errors.is_empty() {
            let first_err = check_errors
                .iter()
                .min_by_key(|e| e.span.start)
                .expect("check_errors is non-empty");
            let rendered = if first_err.check_fix.is_some() {
                let out = Command::new(env!("CARGO_BIN_EXE_proto"))
                    .env("PROTO_PROOF_STORE_DIR", "off")
                    .args(["check", case.path.to_str().expect("utf8 path")])
                    .output()
                    .expect("run proto check on arena reject test");
                if out.status.success() {
                    return Err(format!(
                        "{}: expected proto check to fail on arena error",
                        case.file_name
                    ));
                }
                String::from_utf8_lossy(&out.stderr).into_owned()
            } else {
                proto_check::render_errors(
                    &case.file_name,
                    &case.source,
                    std::slice::from_ref(first_err),
                )
            };
            (
                byte_offset_to_line(&case.source, first_err.span.start),
                rendered,
            )
        } else {
            find_post_check_reject_error(case, &mut mir)?
        }
    };

    if actual_line != case.error_line {
        return Err(format!(
            "{}: expected first error on line {}, got line {}\nfirst error:\n{rendered_first}",
            case.file_name, case.error_line, actual_line
        ));
    }

    for needle in &case.error_contains {
        if !rendered_first.contains(needle.as_str()) {
            return Err(format!(
                "{}: first error did not contain `{needle}`\nfirst error:\n{rendered_first}",
                case.file_name
            ));
        }
    }

    Ok(())
}

#[test]
fn corpus_run_tests() {
    let dir = corpus_dir("run");
    let filter = corpus_filter();
    let files = filter_pk_files(
        collect_pk_files(&dir).expect("collect tests/run/*.pk"),
        filter.as_deref(),
    );
    if filter.is_none() {
        assert!(
            files.len() >= MIN_RUN_TESTS,
            "expected at least {MIN_RUN_TESTS} run tests in `{}`, found {}",
            dir.display(),
            files.len()
        );
    }

    let cases: Vec<RunCase> = files
        .into_iter()
        .map(|p| parse_run_case(p).expect("parse run test directives"))
        .collect();

    if !clang_available() {
        eprintln!("skipping corpus_run_tests execution: clang not found");
        return;
    }

    let worker_count = std::thread::available_parallelism()
        .map(std::num::NonZeroUsize::get)
        .unwrap_or(4)
        .min(cases.len().max(1));
    let next_idx = AtomicUsize::new(0);
    let total_checks = AtomicUsize::new(0);
    let proved_checks = AtomicUsize::new(0);
    let failures: Mutex<Vec<String>> = Mutex::new(Vec::new());

    std::thread::scope(|s| {
        for _ in 0..worker_count {
            s.spawn(|| {
                loop {
                    let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                    let Some(case) = cases.get(idx) else {
                        break;
                    };
                    match run_soundness_gate(case) {
                        Ok(counts) => {
                            total_checks.fetch_add(counts.total_checks, Ordering::Relaxed);
                            proved_checks.fetch_add(counts.proved_checks, Ordering::Relaxed);
                        }
                        Err(err) => {
                            let formatted = format_failure_with_spec_tags(&case.spec_tags, err);
                            failures.lock().expect("lock failures").push(formatted);
                        }
                    }
                }
            });
        }
    });

    let mut failures = failures.into_inner().expect("unwrap failures");
    failures.sort();
    assert!(
        failures.is_empty(),
        "{} of {} run corpus tests failed:\n\n{}",
        failures.len(),
        cases.len(),
        failures.join("\n\n")
    );
    let tot = total_checks.load(Ordering::Relaxed);
    let prv = proved_checks.load(Ordering::Relaxed);
    let pct = if tot == 0 {
        100.0
    } else {
        (prv as f64) * 100.0 / (tot as f64)
    };
    eprintln!(
        "corpus soundness gate passed: {} run tests, {tot} checks, {prv} proved ({pct:.1}%), {} runtime",
        cases.len(),
        tot - prv
    );
}

#[test]
fn corpus_reject_tests() {
    let dir = corpus_dir("reject");
    let filter = corpus_filter();
    let files = filter_pk_files(
        collect_pk_files(&dir).expect("collect tests/reject/*.pk"),
        filter.as_deref(),
    );
    if filter.is_none() {
        assert!(
            files.len() >= MIN_REJECT_TESTS,
            "expected at least {MIN_REJECT_TESTS} reject tests in `{}`, found {}",
            dir.display(),
            files.len()
        );
    }

    let mut failures = Vec::new();
    for path in &files {
        let case = match parse_reject_case(path.clone()) {
            Ok(c) => c,
            Err(e) => {
                failures.push(e);
                continue;
            }
        };
        if let Err(e) = check_single_reject_case(&case) {
            failures.push(format_failure_with_spec_tags(&case.spec_tags, e));
        }
    }

    assert!(
        failures.is_empty(),
        "{} of {} reject corpus tests failed:\n\n{}",
        failures.len(),
        files.len(),
        failures.join("\n\n")
    );
}

fn contains_compiler_made_name(text: &str) -> Option<&'static str> {
    let bytes = text.as_bytes();
    for i in 0..bytes.len() {
        let prev_ident = i > 0 && (bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_');
        if !prev_ident
            && bytes[i] == b'_'
            && bytes.get(i + 1) == Some(&b't')
            && bytes.get(i + 2).is_some_and(u8::is_ascii_digit)
        {
            return Some("_t<N>");
        }
        if !prev_ident
            && bytes[i..].starts_with(b"_lt")
            && bytes.get(i + 3).is_some_and(u8::is_ascii_digit)
        {
            return Some("_lt<N>");
        }
    }
    for i in 0..bytes.len() {
        if bytes[i..].starts_with(b".tag")
            && !bytes
                .get(i + 4)
                .is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_')
        {
            return Some(".tag");
        }
    }
    [
        "const#",
        "global#",
        "__closure_",
        "__global_init_",
        "proto_fn_",
        "proto_rt_",
        "proto_ty_",
        "proto_c_",
        "proto_g_",
    ]
    .into_iter()
    .find(|&marker| text.contains(marker))
}

#[test]
fn corpus_diagnostics_and_reports_have_no_compiler_made_names() {
    let filter = corpus_filter();
    let mut violations = Vec::new();

    // 1. Check every `proto report` and `proto report --short` output across `tests/run/*.pk`.
    let run_files =
        collect_filtered_pk_files("run", filter.as_deref()).expect("collect tests/run/*.pk");
    for path in &run_files {
        for report_args in [&["report"][..], &["report", "--short"][..]] {
            let out = Command::new(env!("CARGO_BIN_EXE_proto"))
                .env("PROTO_PROOF_STORE_DIR", "off")
                .args(report_args)
                .arg(path)
                .output()
                .expect("invoke proto report");
            let combined = format!(
                "{}{}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
            if let Some(marker) = contains_compiler_made_name(&combined) {
                violations.push(format!(
                    "{}: `proto {}` leaked compiler-made name `{marker}`:\n{combined}",
                    path.display(),
                    report_args.join(" ")
                ));
            }
        }
    }

    // 2. Check every error message across `tests/reject/*.pk`.
    let reject_files =
        collect_filtered_pk_files("reject", filter.as_deref()).expect("collect tests/reject/*.pk");
    for path in &reject_files {
        let source = fs::read_to_string(path).expect("read reject file");
        let file_name = path
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("test.pk");
        let checked = proto_sema::check(&source);
        let (is_check_err, rendered) = if !checked.errors.is_empty() {
            (
                false,
                proto_sema::render_errors(file_name, &source, &checked.errors),
            )
        } else {
            let mut mir = proto_mir::lower(file_name, &source, &checked.module);
            let check_errors = proto_check::check_module(&source, &mut mir);
            if !check_errors.is_empty() {
                (
                    true,
                    proto_check::render_errors(file_name, &source, &check_errors),
                )
            } else {
                let (_, cert) = proto_prove::prove_module_with_cert(&mut mir);
                let cert_report = proto_certify::certify_module(&mut mir, &cert);
                assert_eq!(
                    cert_report.rejected_checks, 0,
                    "{file_name}: certify rejected checks: {:?}",
                    cert_report.rejections
                );
                let ghost_errors = proto_lower::check_alloc_none_ghosts(
                    &mir,
                    proto_lower::LowerOptions {
                        is_test_build: false,
                    },
                );
                (
                    false,
                    proto_syntax::render_errors(file_name, &source, &ghost_errors),
                )
            }
        };
        if let Some(marker) = contains_compiler_made_name(&rendered) {
            violations.push(format!(
                "{}: error diagnostic leaked compiler-made name `{marker}`:\n{rendered}",
                path.display()
            ));
        }
        if is_check_err {
            if !rendered.contains(" │ ")
                || rendered.contains("┌─")
                || rendered.contains("--> ")
                || rendered.contains("::: ")
            {
                violations.push(format!(
                    "{}: check diagnostic did not use CNT-10 `│` frame:\n{rendered}",
                    path.display()
                ));
            }
            if rendered.contains("wait until") {
                violations.push(format!(
                    "{}: check diagnostic still contains vague `wait until` fix:\n{rendered}",
                    path.display()
                ));
            }
        }
    }

    assert!(
        violations.is_empty(),
        "found {} compiler-made name leak(s):\n\n{}",
        violations.len(),
        violations.join("\n\n")
    );
}

#[test]
fn corpus_spec_tags_parse_and_format_failure_output() {
    let src = concat!(
        "// spec: CNT-06, CHK-09\n",
        "// expect: ok\n",
        "fn main() {}\n",
    );
    let tags = parse_spec_tags(src);
    assert_eq!(tags, vec!["CNT-06", "CHK-09"]);

    // Only the first line is parsed as a corpus spec tag.
    let second_line_only = concat!("// expect: ok\n", "// spec: CNT-06\n", "fn main() {}\n",);
    assert!(parse_spec_tags(second_line_only).is_empty());

    let multi = format_failure_with_spec_tags(
        &tags,
        "10_demo.pk [prover-off]: stdout mismatch\nexpected: \"ok\"".to_string(),
    );
    assert_eq!(
        multi,
        "10_demo.pk [prover-off]: stdout mismatch (fails CNT-06, CHK-09)\nexpected: \"ok\""
    );

    let single = format_failure_with_spec_tags(&tags, "10_demo.pk: failed".to_string());
    assert_eq!(single, "10_demo.pk: failed (fails CNT-06, CHK-09)");

    let untagged = format_failure_with_spec_tags(&[], "10_demo.pk: failed".to_string());
    assert_eq!(untagged, "10_demo.pk: failed");
}

#[test]
fn corpus_filter_matches_file_names_only() {
    let paths = vec![
        PathBuf::from("tests/run/220_const_args.pk"),
        PathBuf::from("tests/run/221_k3b_convert.pk"),
        PathBuf::from("tests/reject/332_const_table.pk"),
    ];

    assert_eq!(filter_pk_files(paths.clone(), None), paths);
    assert_eq!(
        filter_pk_files(paths.clone(), Some("k3b")),
        vec![PathBuf::from("tests/run/221_k3b_convert.pk")]
    );
    assert_eq!(
        filter_pk_files(paths.clone(), Some("const")),
        vec![
            PathBuf::from("tests/run/220_const_args.pk"),
            PathBuf::from("tests/reject/332_const_table.pk"),
        ]
    );
    // Parent directory names must not match.
    assert!(filter_pk_files(paths, Some("tests/run")).is_empty());
}
