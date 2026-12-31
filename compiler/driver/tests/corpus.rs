//! File-based test corpus harness for `Denim/tests/run/*.den` and `Denim/tests/reject/*.den`.
//!
//! Directive conventions:
//! - `tests/run/*.den`:
//!   - `// expect: <line>` (one per expected stdout line; exit code must be 0)
//!   - `// expect-empty` (expects empty stdout and exit code 0)
//!   - `// trap: <filename.den>:<line>` (expects non-zero exit, stderr contains `<filename.den>:<line>`,
//!     and stderr has no ASan/UBSan findings)
//!   - `// trap-contains: <substring>` (optional extra substring check on trap stderr)
//! - `tests/reject/*.den`:
//!   - `// error-line: <1-based line>` (line of the first diagnostic, lowest `span.start`)
//!   - `// error-contains: <substring>` (substring expected in the rendered first diagnostic)
//! - Set `DENIM_CORPUS=<text>` to run only corpus files whose filename contains `<text>`.
//! - Set `DENIM_BACKEND=llvm` to also build each `tests/run` program through LLVM IR and
//!   require the exit code and output of the C build. A program that backend does not support
//!   fails the run.

mod common;

use common::clang_runs as clang_available;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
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
    "-ffp-contract=off",
    "-fno-math-errno",
    "-fsanitize=undefined,address",
    "-fno-omit-frame-pointer",
    "-DDENIM_CHECK_LEAKS",
];

const SANITIZER_MARKERS: &[&str] = &[
    "AddressSanitizer",
    "UndefinedBehaviorSanitizer",
    "runtime error:",
];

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
    expectation: RunExpectation,
}

#[derive(Debug, Clone)]
struct RejectCase {
    path: PathBuf,
    file_name: String,
    source: String,
    error_line: usize,
    error_contains: Vec<String>,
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
        if path.extension().and_then(|s| s.to_str()) == Some("den") {
            files.push(path);
        }
    }
    files.sort();
    Ok(files)
}

fn corpus_filter() -> Option<String> {
    std::env::var("DENIM_CORPUS")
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

    Ok(RunCase {
        path,
        file_name,
        source,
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

    Ok(RejectCase {
        path,
        file_name,
        source,
        error_line,
        error_contains,
    })
}

/// Compiles a `.den` source through sema -> MIR -> check -> prove -> certify -> lower -> C11,
/// returning `(safety_net_c, proved_c, reachable_proof_counts)`.
/// `safety_net_c` keeps all proved checks AND all `EntryAssume` checks (`elems.rs`, `forall.rs`,
/// `structs.rs`, parameter/requirement entries) as runtime asserts.
struct CPair {
    c_safety_net: String,
    c_proved: String,
    shims: Vec<denim_cgen::ShimFile>,
    /// With `DENIM_BACKEND=llvm`: the proved program as IR, or what that backend lacks for it.
    llvm: Option<Result<denim_cgen::LlvmProgram, String>>,
    counts: denim_prove::ProofCounts,
}

fn compile_to_c_pair(file_name: &str, source: &str) -> Result<CPair, String> {
    let checked = denim_sema::check(source);
    if !checked.errors.is_empty() {
        return Err(format!(
            "sema failed for `{file_name}`:\n{}",
            denim_sema::render_errors(file_name, source, &checked.errors)
        ));
    }
    let mut mir = denim_mir::lower(file_name, source, &checked.module);
    denim_lower::insert_drops(&mut mir);
    let check_errors = denim_check::check_module(source, &mut mir);
    if !check_errors.is_empty() {
        return Err(format!(
            "check failed for `{file_name}`:\n{}",
            denim_check::render_errors(file_name, source, &check_errors)
        ));
    }
    let (mut summary, cert) =
        denim_prove::prove_module_with_store(&mut mir, &mut common::proof_store(), true);
    let cert_report = denim_certify::certify_module(&mut mir, &cert);
    if cert_report.rejected_checks > 0 {
        return Err(format!(
            "certify rejected {} check(s) in `{file_name}`: {:?}",
            cert_report.rejected_checks, cert_report.rejections
        ));
    }
    summary.sync_certified(&mir);
    let opts = denim_lower::LowerOptions {
        is_test_build: false,
        ..denim_lower::LowerOptions::default()
    };
    let ghost_errors = denim_lower::check_alloc_none_ghosts(&mir, opts);
    if !ghost_errors.is_empty() {
        return Err(format!(
            "post-prove check failed for `{file_name}`:\n{}",
            denim_syntax::render_errors(file_name, source, &ghost_errors)
        ));
    }
    let counts = summary.reachable_counts(&mir);
    let mut mir_safety_net = mir.clone();
    denim_lower::lower_module_safety_net(&mut mir_safety_net, opts);
    let c_safety_net = denim_cgen::emit_c(&mir_safety_net);
    denim_lower::lower_module(&mut mir, opts);
    let c_proved = denim_cgen::emit_c(&mir);
    let llvm = std::env::var("DENIM_BACKEND")
        .is_ok_and(|backend| backend == "llvm")
        .then(|| denim_cgen::emit_llvm(&mir));
    // The same for both: deleting checks changes no call into C.
    let shims = denim_cgen::build_shim_files(&mir, &[]);
    Ok(CPair {
        c_safety_net,
        c_proved,
        shims,
        llvm,
        counts,
    })
}

/// Compiles emitted C11 source with clang + ASan/UBSan in `dir` and executes it.
fn compile_and_run_c(
    dir: &Path,
    c_source: &str,
    shims: &[denim_cgen::ShimFile],
) -> Result<Output, String> {
    let c_path = dir.join("prog.c");
    let bin_path = dir.join("prog");

    fs::write(&c_path, c_source)
        .map_err(|e| format!("failed to write C file `{}`: {e}", c_path.display()))?;

    let compile = Command::new("clang")
        .args(CLANG_FLAGS)
        .arg(&c_path)
        .args(common::write_std_shims(dir, shims))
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

/// Compiles and runs a single `tests/run/*.den` case against the provided C source and checks its expectation.
/// Returns the output alongside its per-test directory so the caller keeps it on failure and removes it on pass.
fn run_single_case(
    case: &RunCase,
    tag_suffix: &str,
    c_source: &str,
    shims: &[denim_cgen::ShimFile],
) -> Result<(Output, common::TestDir), String> {
    let tag = format!("{}-{tag_suffix}", case.file_name);
    let mut dir = common::TestDir::new("corpus", &tag);
    let keep_err = |dir: &mut common::TestDir, msg: String| -> String {
        dir.keep();
        format!("{msg}\ntest dir kept: {}", dir.path().display())
    };
    let output = compile_and_run_c(dir.path(), c_source, shims).map_err(|e| {
        keep_err(
            &mut dir,
            format!(
                "{} [{tag_suffix}] ({}): {e}",
                case.file_name,
                case.path.display()
            ),
        )
    })?;
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);

    if let Err(e) = check_no_sanitizer_errors(&case.file_name, &stderr) {
        return Err(keep_err(&mut dir, e));
    }

    match &case.expectation {
        RunExpectation::Output(expected) => {
            if !output.status.success() {
                return Err(keep_err(
                    &mut dir,
                    format!(
                        "{} [{tag_suffix}]: expected exit 0, got {:?}\nstdout:\n{stdout}\nstderr:\n{stderr}",
                        case.file_name,
                        output.status.code()
                    ),
                ));
            }
            if stdout != *expected {
                return Err(keep_err(
                    &mut dir,
                    format!(
                        "{} [{tag_suffix}]: stdout mismatch\nexpected:\n{expected:?}\nactual:\n{stdout:?}\nstderr:\n{stderr}",
                        case.file_name
                    ),
                ));
            }
            Ok((output, dir))
        }
        RunExpectation::Trap { location, contains } => {
            if output.status.code() != Some(i32::from(denim_cgen::TRAP_EXIT_CODE)) {
                return Err(keep_err(
                    &mut dir,
                    format!(
                        "{} [{tag_suffix}]: expected trap exit {} (`{location}`), got {:?}\nstdout:\n{stdout}\nstderr:\n{stderr}",
                        case.file_name,
                        denim_cgen::TRAP_EXIT_CODE,
                        output.status.code()
                    ),
                ));
            }
            if !stderr.contains(location.as_str()) {
                return Err(keep_err(
                    &mut dir,
                    format!(
                        "{} [{tag_suffix}]: expected trap stderr to contain `{location}`\nactual stderr:\n{stderr}",
                        case.file_name
                    ),
                ));
            }
            for needle in contains {
                if !stderr.contains(needle.as_str()) {
                    return Err(keep_err(
                        &mut dir,
                        format!(
                            "{} [{tag_suffix}]: expected trap stderr to contain `{needle}`\nactual stderr:\n{stderr}",
                            case.file_name
                        ),
                    ));
                }
            }
            Ok((output, dir))
        }
    }
}

/// Runs the proved program through both backends and requires the same behaviour.
fn compare_llvm(
    case: &RunCase,
    c_source: &str,
    program: &denim_cgen::LlvmProgram,
    shims: &[denim_cgen::ShimFile],
) -> Result<(), String> {
    let (from_c, _dir_c) = run_single_case(case, "c-backend", c_source, shims)?;
    let mut dir = common::TestDir::new("corpus", &format!("{}-llvm", case.file_name));
    let from_llvm = compile_and_run_llvm(dir.path(), program, shims);
    let same = from_llvm.as_ref().is_ok_and(|out| {
        out.status.code() == from_c.status.code()
            && out.stdout == from_c.stdout
            && out.stderr == from_c.stderr
    });
    if same {
        return Ok(());
    }
    dir.keep();
    Err(format!(
        "{}: the llvm backend differs from the C backend\nC:    {from_c:?}\nllvm: {from_llvm:?}\ntest dir kept: {}",
        case.file_name,
        dir.path().display()
    ))
}

fn compile_and_run_llvm(
    dir: &Path,
    program: &denim_cgen::LlvmProgram,
    shims: &[denim_cgen::ShimFile],
) -> Result<Output, String> {
    let c_path = dir.join("prog.c");
    let ll_path = dir.join("prog.ll");
    let bin_path = dir.join("prog");
    fs::write(&c_path, &program.companion_c).map_err(|e| format!("cannot write the C: {e}"))?;
    fs::write(&ll_path, &program.ll).map_err(|e| format!("cannot write the IR: {e}"))?;
    let compile = Command::new("clang")
        .args(CLANG_FLAGS)
        // Flags for C mean nothing to the IR, which names no target.
        .args(["-Wno-override-module", "-Wno-unused-command-line-argument"])
        .arg(&c_path)
        .arg(&ll_path)
        .args(common::write_std_shims(dir, shims))
        .arg("-o")
        .arg(&bin_path)
        .output()
        .map_err(|e| format!("failed to invoke clang: {e}"))?;
    if !compile.status.success() {
        return Err(String::from_utf8_lossy(&compile.stderr).into_owned());
    }
    let mut cmd = Command::new(&bin_path);
    if !cfg!(target_os = "macos") {
        cmd.env("ASAN_OPTIONS", "detect_leaks=1");
    }
    cmd.output()
        .map_err(|e| format!("failed to run `{}`: {e}", bin_path.display()))
}

/// Soundness gate + safety net: runs a test case with proved checks and `EntryAssume` checks kept
/// as runtime asserts (`safety-net`) and with certified checks deleted (`prover-on`), verifying
/// identical behavior and zero firing asserts.
fn run_soundness_gate(case: &RunCase) -> Result<denim_prove::ProofCounts, String> {
    let CPair {
        c_safety_net,
        c_proved,
        shims,
        llvm,
        counts,
    } = compile_to_c_pair(&case.file_name, &case.source)?;
    let (out_off, mut dir_off) = run_single_case(case, "safety-net", &c_safety_net, &shims)?;
    if let Some(llvm) = llvm {
        let program = llvm.map_err(|unsupported| {
            format!(
                "{}: the llvm backend does not support {unsupported}",
                case.file_name
            )
        })?;
        compare_llvm(case, &c_proved, &program, &shims)?;
        eprintln!("llvm matches C: {}", case.file_name);
    }
    if c_proved != c_safety_net {
        let (out_on, mut dir_on) = run_single_case(case, "prover-on", &c_proved, &shims)?;
        let mut keep_both = |msg: String| -> String {
            dir_off.keep();
            dir_on.keep();
            format!(
                "{msg}\ntest dirs kept:\n  safety-net: {}\n  prover-on:  {}",
                dir_off.path().display(),
                dir_on.path().display()
            )
        };
        if out_off.status.success() != out_on.status.success() {
            return Err(keep_both(format!(
                "{}: SOUNDNESS VIOLATION: safety-net exit {:?} != prover-on exit {:?}",
                case.file_name,
                out_off.status.code(),
                out_on.status.code()
            )));
        }
        if out_off.stdout != out_on.stdout {
            return Err(keep_both(format!(
                "{}: SOUNDNESS VIOLATION: safety-net stdout != prover-on stdout\nsafety-net: {:?}\nprover-on:  {:?}",
                case.file_name,
                String::from_utf8_lossy(&out_off.stdout),
                String::from_utf8_lossy(&out_on.stdout)
            )));
        }
        if !out_off.status.success() && out_off.stderr != out_on.stderr {
            return Err(keep_both(format!(
                "{}: SOUNDNESS VIOLATION: trap stderr differed between safety-net and prover-on\nsafety-net: {}\nprover-on:  {}",
                case.file_name,
                String::from_utf8_lossy(&out_off.stderr),
                String::from_utf8_lossy(&out_on.stderr)
            )));
        }
    }
    Ok(counts)
}

/// What the compiler says of one `tests/reject/*.den` file.
struct Rejection {
    /// The line of the first error.
    line: usize,
    /// The first error, with its fix when it has one.
    first: String,
    /// Every error.
    all: String,
    /// Whether the ownership and borrow checks made the errors.
    from_check: bool,
}

/// The output of `denim check` on `case`, which must fail.
fn failing_check_output(case: &RejectCase) -> Result<String, String> {
    let out = common::share_proofs(&mut Command::new(env!("CARGO_BIN_EXE_denim")))
        .args(["check", case.path.to_str().expect("utf8 path")])
        .output()
        .expect("run denim check on reject test");
    if out.status.success() {
        return Err(format!("{}: expected denim check to fail", case.file_name));
    }
    Ok(String::from_utf8_lossy(&out.stderr).into_owned())
}

fn find_post_check_rejection(
    case: &RejectCase,
    mir: &mut denim_mir::MirModule,
) -> Result<Rejection, String> {
    let (mut summary, cert) =
        denim_prove::prove_module_with_store(mir, &mut common::proof_store(), true);
    let cert_report = denim_certify::certify_module(mir, &cert);
    if cert_report.rejected_checks != 0 {
        return Err(format!(
            "{}: certify rejected {} check(s): {:?}",
            case.file_name, cert_report.rejected_checks, cert_report.rejections
        ));
    }
    summary.sync_certified(mir);
    let ghost_errors = denim_lower::check_alloc_none_ghosts(
        mir,
        denim_lower::LowerOptions {
            is_test_build: false,
            ..denim_lower::LowerOptions::default()
        },
    );
    let ghosts = denim_syntax::render_errors(&case.file_name, &case.source, &ghost_errors);
    let broken_contracts = summary
        .entries
        .iter()
        .filter(|e| e.statically_refuted || e.pub_missing_req.is_some())
        .map(|e| e.span);
    let impossible_reqs = summary
        .impossible_reqs
        .iter()
        .filter_map(|(_, spans)| spans.last().copied());
    if let Some(first_contract) = broken_contracts
        .chain(impossible_reqs)
        .min_by_key(|span| span.start)
    {
        let first = failing_check_output(case)?;
        return Ok(Rejection {
            line: byte_offset_to_line(&case.source, first_contract.start),
            all: format!("{first}{ghosts}"),
            first,
            from_check: false,
        });
    }
    let Some(first_err) = ghost_errors.iter().min_by_key(|e| e.span.start) else {
        return Err(format!(
            "{} ({}): expected compilation error on line {}, but succeeded",
            case.file_name,
            case.path.display(),
            case.error_line
        ));
    };
    Ok(Rejection {
        line: byte_offset_to_line(&case.source, first_err.span.start),
        first: denim_syntax::render_errors(
            &case.file_name,
            &case.source,
            std::slice::from_ref(first_err),
        ),
        all: ghosts,
        from_check: false,
    })
}

fn reject(case: &RejectCase) -> Result<Rejection, String> {
    let checked = denim_sema::check(&case.source);
    if let Some(first_err) = checked.errors.iter().min_by_key(|e| e.span.start) {
        return Ok(Rejection {
            line: byte_offset_to_line(&case.source, first_err.span.start),
            first: denim_sema::render_error(&case.file_name, &case.source, first_err),
            all: denim_sema::render_errors(&case.file_name, &case.source, &checked.errors),
            from_check: false,
        });
    }
    let mut mir = denim_mir::lower(&case.file_name, &case.source, &checked.module);
    denim_lower::insert_drops(&mut mir);
    let check_errors = denim_check::check_module(&case.source, &mut mir);
    let Some(first_err) = check_errors.iter().min_by_key(|e| e.span.start) else {
        return find_post_check_rejection(case, &mut mir);
    };
    let first = if first_err.check_fix.is_some() {
        failing_check_output(case)?
    } else {
        denim_check::render_errors(
            &case.file_name,
            &case.source,
            std::slice::from_ref(first_err),
        )
    };
    Ok(Rejection {
        line: byte_offset_to_line(&case.source, first_err.span.start),
        first,
        all: denim_check::render_errors(&case.file_name, &case.source, &check_errors),
        from_check: true,
    })
}

/// Verifies that a `tests/reject/*.den` file fails at the expected line with the expected phrase.
fn check_expected_error(case: &RejectCase, got: &Rejection) -> Result<(), String> {
    let first = &got.first;
    if got.line != case.error_line {
        return Err(format!(
            "{}: expected first error on line {}, got line {}\nfirst error:\n{first}",
            case.file_name, case.error_line, got.line
        ));
    }
    for needle in &case.error_contains {
        if !first.contains(needle.as_str()) {
            return Err(format!(
                "{}: first error did not contain `{needle}`\nfirst error:\n{first}",
                case.file_name
            ));
        }
    }
    Ok(())
}

/// Checks the wording and frame of every error of a `tests/reject/*.den` file.
fn check_error_style(case: &RejectCase, got: &Rejection, failures: &mut Vec<String>) {
    let all = &got.all;
    let path = case.path.display();
    if let Some(marker) = contains_compiler_made_name(all) {
        failures.push(format!(
            "{path}: error diagnostic leaked compiler-made name `{marker}`:\n{all}"
        ));
    }
    if !got.from_check {
        return;
    }
    if !all.contains(" │ ") || all.contains("┌─") || all.contains("--> ") || all.contains("::: ")
    {
        failures.push(format!(
            "{path}: check diagnostic did not use standard `│` frame:\n{all}"
        ));
    }
    if all.contains("wait until") {
        failures.push(format!(
            "{path}: check diagnostic still contains vague `wait until` fix:\n{all}"
        ));
    }
}

#[test]
fn corpus_run_tests() {
    let dir = corpus_dir("run");
    let filter = corpus_filter();
    let files = filter_pk_files(
        collect_pk_files(&dir).expect("collect tests/run/*.den"),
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

    let total_checks = AtomicUsize::new(0);
    let proved_checks = AtomicUsize::new(0);

    let failures =
        common::run_in_parallel(&cases, |case, failures| match run_soundness_gate(case) {
            Ok(counts) => {
                total_checks.fetch_add(counts.total_checks, Ordering::Relaxed);
                proved_checks.fetch_add(counts.proved_checks, Ordering::Relaxed);
            }
            Err(err) => failures.push(err),
        });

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
        collect_pk_files(&dir).expect("collect tests/reject/*.den"),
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

    let failures = common::run_in_parallel(&files, |path, failures| {
        let case = match parse_reject_case(path.clone()) {
            Ok(c) => c,
            Err(e) => {
                failures.push(e);
                return;
            }
        };
        let got = match reject(&case) {
            Ok(got) => got,
            Err(e) => {
                failures.push(e);
                return;
            }
        };
        if let Err(e) = check_expected_error(&case, &got) {
            failures.push(e);
        }
        check_error_style(&case, &got, failures);
    });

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
        "denim_fn_",
        "denim_rt_",
        "denim_ty_",
        "denim_c_",
        "denim_g_",
    ]
    .into_iter()
    .find(|&marker| text.contains(marker))
}

#[test]
fn corpus_reports_have_no_compiler_made_names() {
    let filter = corpus_filter();
    let mut violations = Vec::new();

    // Check every `denim report` and `denim report --short` output across `tests/run/*.den`.
    let run_files =
        collect_filtered_pk_files("run", filter.as_deref()).expect("collect tests/run/*.den");
    violations.extend(common::run_in_parallel(&run_files, |path, failures| {
        for report_args in [&["report"][..], &["report", "--short"][..]] {
            let out = common::share_proofs(&mut Command::new(env!("CARGO_BIN_EXE_denim")))
                .args(report_args)
                .arg(path)
                .output()
                .expect("invoke denim report");
            let combined = format!(
                "{}{}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
            if let Some(marker) = contains_compiler_made_name(&combined) {
                failures.push(format!(
                    "{}: `denim {}` leaked compiler-made name `{marker}`:\n{combined}",
                    path.display(),
                    report_args.join(" ")
                ));
            }
        }
    }));

    violations.sort();
    assert!(
        violations.is_empty(),
        "found {} compiler-made name leak(s):\n\n{}",
        violations.len(),
        violations.join("\n\n")
    );
}

#[test]
fn corpus_filter_matches_file_names_only() {
    let paths = vec![
        PathBuf::from("tests/run/220_const_args.den"),
        PathBuf::from("tests/run/221_k3b_convert.den"),
        PathBuf::from("tests/reject/332_const_table.den"),
    ];

    assert_eq!(filter_pk_files(paths.clone(), None), paths);
    assert_eq!(
        filter_pk_files(paths.clone(), Some("k3b")),
        vec![PathBuf::from("tests/run/221_k3b_convert.den")]
    );
    assert_eq!(
        filter_pk_files(paths.clone(), Some("const")),
        vec![
            PathBuf::from("tests/run/220_const_args.den"),
            PathBuf::from("tests/reject/332_const_table.den"),
        ]
    );
    // Parent directory names must not match.
    assert!(filter_pk_files(paths, Some("tests/run")).is_empty());
}
