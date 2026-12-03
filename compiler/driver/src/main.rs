//! The `proto` command.

use std::process::ExitCode;

const USAGE: &str = "\
usage: proto <command>

commands:
  new     create a package
  build   compile a package
  run     build and run
  test    run tests (--sim runs under the simulator)
  check   type-check only
  fmt     format source files
  add     add a dependency";

const COMMANDS: [&str; 7] = ["new", "build", "run", "test", "check", "fmt", "add"];

fn main() -> ExitCode {
    let command = std::env::args().nth(1);
    match command.as_deref() {
        None | Some("help" | "--help" | "-h") => {
            println!("{USAGE}");
            ExitCode::SUCCESS
        }
        Some(c) if COMMANDS.contains(&c) => {
            eprintln!("proto: `{c}` is not implemented yet");
            ExitCode::from(2)
        }
        Some(c) => {
            eprintln!("proto: unknown command `{c}`\n\n{USAGE}");
            ExitCode::from(2)
        }
    }
}
