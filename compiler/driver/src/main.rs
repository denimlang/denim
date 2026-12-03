//! The `proto` command: compiles and runs proto-lang source files.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::sync::atomic::{AtomicUsize, Ordering};

const USAGE: &str = "\
usage: proto <command> [args]

commands:
  new     create a package
  build   compile a package
  run     build and run a source file (`proto run file.pk`)
  test    run tests (--sim runs under the simulator)
  check   type-check a source file (`proto check file.pk`)
  fmt     format source files
  add     add a dependency";

const UNIMPLEMENTED: [&str; 5] = ["new", "build", "test", "fmt", "add"];

static TEMP_COUNTER: AtomicUsize = AtomicUsize::new(0);

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        None | Some("help" | "--help" | "-h") => {
            println!("{USAGE}");
            ExitCode::SUCCESS
        }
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

fn compile_source_to_c(file_name: &str, source: &str) -> Result<String, String> {
    let checked = proto_sema::check(source);
    if !checked.errors.is_empty() {
        return Err(proto_sema::render_errors(
            file_name,
            source,
            &checked.errors,
        ));
    }
    let mir = proto_mir::lower(file_name, source, &checked.module);
    if mir.entry_fn.is_none() {
        return Err(format!(
            "error: `{file_name}` has no `main` function\n  = fix: add `fn main(env: Env) {{ ... }}`\n"
        ));
    }
    Ok(proto_cgen::emit_c(&mir))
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
    let checked = proto_sema::check(&source);
    if !checked.errors.is_empty() {
        eprint!(
            "{}",
            proto_sema::render_errors(&file_name, &source, &checked.errors)
        );
        return ExitCode::from(1);
    }
    ExitCode::SUCCESS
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
    let c_source = match compile_source_to_c(&file_name, &source) {
        Ok(c) => c,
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

        let compile_status = Command::new("clang")
            .args([
                "-std=c11",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-fno-strict-aliasing",
            ])
            .arg(&c_path)
            .arg("-o")
            .arg(&bin_path)
            .status();

        match compile_status {
            Ok(status) if status.success() => {}
            Ok(status) => {
                eprintln!(
                    "proto run: clang failed with status {}",
                    status.code().unwrap_or(1)
                );
                return ExitCode::from(1);
            }
            Err(e) => {
                eprintln!("proto run: failed to invoke `clang`: {e}");
                return ExitCode::from(1);
            }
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

fn create_temp_dir(prefix: &str) -> std::io::Result<PathBuf> {
    let pid = std::process::id();
    let seq = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("{prefix}-{pid}-{seq}"));
    fs::create_dir_all(&dir)?;
    Ok(dir)
}
