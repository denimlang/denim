//! The `proto` command: checks, builds, runs, and reports proofs for proto-lang source files.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::sync::atomic::{AtomicUsize, Ordering};

use proto_mir::MirModule;
use proto_prove::{ProofCounts, ProofSummary};

const USAGE: &str = "\
usage: proto <command> [args]

commands:
  new     create a package
  build   compile a source file (`proto build file.pk [-o out]`)
  run     build and run a source file (`proto run file.pk`)
  test    run tests (--sim runs under the simulator)
  check   type-check and prove a source file (`proto check file.pk`)
  report  list unproved runtime checks (`proto report file.pk`)
  fmt     format source files
  add     add a dependency";

const UNIMPLEMENTED: [&str; 4] = ["new", "test", "fmt", "add"];

static TEMP_COUNTER: AtomicUsize = AtomicUsize::new(0);

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        None | Some("help" | "--help" | "-h") => {
            println!("{USAGE}");
            ExitCode::SUCCESS
        }
        Some("build") => cmd_build(&args[1..]),
        Some("run") => {
            let Some(path) = args.get(1) else {
                eprintln!("proto run: missing source file\n\nusage: proto run <file.pk>");
                return ExitCode::from(2);
            };
            cmd_run(Path::new(path))
        }
        Some("check") => {
            let Some(path) = args.get(1) else {
                eprintln!("proto check: missing source file\n\nusage: proto check <file.pk>");
                return ExitCode::from(2);
            };
            cmd_check(Path::new(path))
        }
        Some("report") => {
            let Some(path) = args.get(1) else {
                eprintln!("proto report: missing source file\n\nusage: proto report <file.pk>");
                return ExitCode::from(2);
            };
            cmd_report(Path::new(path))
        }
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

fn check_and_prove(file_name: &str, source: &str) -> Result<ProvedModule, String> {
    let checked = proto_sema::check(source);
    if !checked.errors.is_empty() {
        return Err(proto_sema::render_errors(
            file_name,
            source,
            &checked.errors,
        ));
    }
    let mut mir = proto_mir::lower(file_name, source, &checked.module);
    let summary = proto_prove::prove_module(&mut mir);
    let counts = summary.reachable_counts(&mir);
    Ok(ProvedModule {
        mir,
        summary,
        counts,
    })
}

fn compile_source_to_c(file_name: &str, source: &str) -> Result<(String, ProofCounts), String> {
    let proved = check_and_prove(file_name, source)?;
    if proved.mir.entry_fn.is_none() {
        return Err(format!(
            "error: `{file_name}` has no `main` function\n  = fix: add `fn main(env: Env) {{ ... }}`\n"
        ));
    }
    Ok((proto_cgen::emit_c(&proved.mir), proved.counts))
}

fn format_counts(counts: ProofCounts) -> String {
    format!(
        "{} checks, {} proved, {} run at runtime",
        counts.total_checks, counts.proved_checks, counts.runtime_checks
    )
}

fn display_target(path: &Path) -> String {
    path.file_name()
        .and_then(|s| s.to_str())
        .map_or_else(|| path.display().to_string(), ToString::to_string)
}

fn cmd_check(path: &Path) -> ExitCode {
    let source = match fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("proto check: cannot read `{}`: {e}", path.display());
            return ExitCode::from(1);
        }
    };
    let file_name = path.display().to_string();
    let proved = match check_and_prove(&file_name, &source) {
        Ok(p) => p,
        Err(diag) => {
            eprint!("{diag}");
            return ExitCode::from(1);
        }
    };
    println!(
        "checked {}: {}",
        display_target(path),
        format_counts(proved.counts)
    );
    ExitCode::SUCCESS
}

fn cmd_report(path: &Path) -> ExitCode {
    let source = match fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("proto report: cannot read `{}`: {e}", path.display());
            return ExitCode::from(1);
        }
    };
    let display_name = display_target(path);
    let proved = match check_and_prove(&display_name, &source) {
        Ok(p) => p,
        Err(diag) => {
            eprint!("{diag}");
            return ExitCode::from(1);
        }
    };

    let mut unproved: Vec<_> = proved
        .summary
        .reachable_entries(&proved.mir)
        .into_iter()
        .filter(|e| !e.proved)
        .collect();
    unproved.sort_by_key(|e| (e.line, e.span.start, e.span.end));

    for entry in &unproved {
        let snippet = source
            .get(entry.span.start..entry.span.end)
            .map(str::trim)
            .filter(|s| !s.is_empty() && !s.contains('\n') && s.len() <= 60)
            .unwrap_or(&entry.fact_desc);
        println!("{display_name}:{}  {snippet}  checked, not proved", entry.line);
        if let Some(reason) = &entry.reason {
            println!("  because {reason}");
        }
    }

    println!(
        "{display_name}: {}",
        format_counts(proved.counts)
    );
    ExitCode::SUCCESS
}

fn cmd_build(args: &[String]) -> ExitCode {
    let mut src_arg: Option<&str> = None;
    let mut out_arg: Option<PathBuf> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-o" => {
                let Some(out) = args.get(i + 1) else {
                    eprintln!("proto build: missing output path after `-o`\n\nusage: proto build <file.pk> [-o <out>]");
                    return ExitCode::from(2);
                };
                out_arg = Some(PathBuf::from(out));
                i += 2;
            }
            arg if src_arg.is_none() => {
                src_arg = Some(arg);
                i += 1;
            }
            other => {
                eprintln!("proto build: unexpected argument `{other}`\n\nusage: proto build <file.pk> [-o <out>]");
                return ExitCode::from(2);
            }
        }
    }

    let Some(src_str) = src_arg else {
        eprintln!("proto build: missing source file\n\nusage: proto build <file.pk> [-o <out>]");
        return ExitCode::from(2);
    };
    let path = Path::new(src_str);
    let out_path = out_arg.unwrap_or_else(|| {
        let stem = path.file_stem().and_then(|s| s.to_str()).unwrap_or("a.out");
        path.with_file_name(stem)
    });

    let source = match fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("proto build: cannot read `{}`: {e}", path.display());
            return ExitCode::from(1);
        }
    };
    let file_name = display_target(path);
    let (c_source, counts) = match compile_source_to_c(&file_name, &source) {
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

fn cmd_run(path: &Path) -> ExitCode {
    let source = match fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("proto run: cannot read `{}`: {e}", path.display());
            return ExitCode::from(1);
        }
    };
    let file_name = path.display().to_string();
    let (c_source, _) = match compile_source_to_c(&file_name, &source) {
        Ok(res) => res,
        Err(diag) => {
            eprint!("{diag}");
            return ExitCode::from(1);
        }
    };

    let tmp_dir = match create_temp_dir("proto-run") {
        Ok(d) => d,
        Err(e) => {
            eprintln!("proto run: cannot create temporary directory: {e}");
            return ExitCode::from(1);
        }
    };

    let c_path = tmp_dir.join("main.c");
    let bin_path = tmp_dir.join("main");

    let exit = (|| -> ExitCode {
        if let Err(e) = fs::write(&c_path, &c_source) {
            eprintln!("proto run: cannot write `{}`: {e}", c_path.display());
            return ExitCode::from(1);
        }

        if let Err(code) = compile_c_with_clang("proto run", &c_path, &bin_path) {
            return code;
        }

        match Command::new(&bin_path).status() {
            Ok(status) => {
                let code = status.code().unwrap_or(1);
                let byte = u8::try_from(code).unwrap_or(1);
                ExitCode::from(byte)
            }
            Err(e) => {
                eprintln!("proto run: failed to execute compiled binary: {e}");
                ExitCode::from(1)
            }
        }
    })();

    let _ = fs::remove_dir_all(&tmp_dir);
    exit
}

fn compile_c_with_clang(cmd_name: &str, c_path: &Path, bin_path: &Path) -> Result<(), ExitCode> {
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

fn create_temp_dir(prefix: &str) -> std::io::Result<PathBuf> {
    let pid = std::process::id();
    let seq = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("{prefix}-{pid}-{seq}"));
    fs::create_dir_all(&dir)?;
    Ok(dir)
}
