//! The `denim` command help pages, `denim version`, unknown-command fixes, and terminal colour.

use std::fmt::Write as _;
use std::io::IsTerminal as _;
use std::time::{SystemTime, UNIX_EPOCH};

use denim_syntax::ansi;

/// All built top-level commands recognised by `denim`.
pub(crate) const KNOWN_COMMANDS: &[&str] = &[
    "new", "run", "build", "test", "cc", "check", "report", "review", "fix", "fmt", "update",
    "help", "version",
];

/// Returns `true` when `NO_COLOR` is set to a non-empty value (`spec/messages.md`).
pub(crate) fn no_color_env() -> bool {
    std::env::var_os("NO_COLOR").is_some_and(|v| !v.is_empty())
}

/// Returns `true` when stdout is an interactive terminal and `NO_COLOR` is unset.
pub(crate) fn stdout_color() -> bool {
    std::io::stdout().is_terminal() && !no_color_env()
}

/// Returns `true` when stderr is an interactive terminal and `NO_COLOR` is unset.
pub(crate) fn stderr_color() -> bool {
    std::io::stderr().is_terminal() && !no_color_env()
}

/// Prints the top-level `denim` overview (`denim`, `denim help`, `-h`, `--help`).
/// Every line fits within 80 columns.
pub(crate) fn print_overview() {
    let color = stdout_color();
    print!("{}", format_overview(color));
}

pub(crate) fn format_overview(color: bool) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "denim builds, runs and proves programs.");
    out.push('\n');
    write_heading(&mut out, "Write and run", color);
    write_cmd_row(&mut out, "new", "create a new package", color);
    write_cmd_row(&mut out, "run", "build and run a program", color);
    write_cmd_row(&mut out, "build", "build a program", color);
    write_cmd_row(&mut out, "test", "run the tests", color);
    write_cmd_row(&mut out, "cc", "compile C with the bundled clang", color);
    out.push('\n');
    write_heading(&mut out, "Check and prove", color);
    write_cmd_row(&mut out, "check", "find errors and prove the rules", color);
    write_cmd_row(
        &mut out,
        "report",
        "show the checks that still run at runtime",
        color,
    );
    write_cmd_row(
        &mut out,
        "review",
        "list what to read before trusting",
        color,
    );
    write_cmd_row(
        &mut out,
        "fix",
        "apply fixes that have one safe answer",
        color,
    );
    write_cmd_row(&mut out, "fmt", "format source files", color);
    out.push('\n');
    write_footer_row(
        &mut out,
        "denim update",
        "update package.lock from package.toml",
        color,
    );
    write_footer_row(
        &mut out,
        "denim help <command>",
        "flags and examples for one command",
        color,
    );
    write_footer_row(&mut out, "denim version", "which compiler this is", color);
    write_footer_row(&mut out, "-q, --quiet", "print errors only", color);
    write_footer_row(
        &mut out,
        "-v, --verbose",
        "print each compiler stage to stderr",
        color,
    );
    write_footer_row(
        &mut out,
        "--profile",
        "print time per compiler stage to stderr",
        color,
    );
    out
}

fn write_heading(out: &mut String, title: &str, color: bool) {
    if color {
        let _ = writeln!(out, "{}{title}{}", ansi::BOLD, ansi::RESET);
    } else {
        let _ = writeln!(out, "{title}");
    }
}

fn write_cmd_row(out: &mut String, name: &str, desc: &str, color: bool) {
    if color {
        let _ = writeln!(out, "  {}{name:<10}{}{desc}", ansi::GREEN, ansi::RESET);
    } else {
        let _ = writeln!(out, "  {name:<10}{desc}");
    }
}

fn write_footer_row(out: &mut String, cmd: &str, desc: &str, color: bool) {
    if color {
        let _ = writeln!(out, "  {}{cmd:<24}{}{desc}", ansi::GREY, ansi::RESET);
    } else {
        let _ = writeln!(out, "  {cmd:<24}{desc}");
    }
}

/// Prints the help page for one command (`denim help <cmd>` and `denim <cmd> --help`).
/// Returns `false` if `cmd` is not a known command.
pub(crate) fn print_command_help(cmd: &str) -> bool {
    let Some(page) = command_help_page(cmd) else {
        return false;
    };
    let color = stdout_color();
    print!("{}", format_command_page(&page, color));
    true
}

struct HelpPage {
    summary: &'static str,
    usage: &'static [&'static str],
    flags: &'static [(&'static str, &'static str)],
    example: &'static str,
}

fn command_help_page(cmd: &str) -> Option<HelpPage> {
    Some(match cmd {
        "new" => HelpPage {
            summary: "Create a new package with package.toml and src/main.den.",
            usage: &["denim new <dir>"],
            flags: &[],
            example: "denim new hello",
        },
        "run" => HelpPage {
            summary: "Build and run a package or source file.",
            usage: &["denim run [flags] [path] [-- <args...>]"],
            flags: &[
                (
                    "--debug",
                    "build in debug mode with -O0 and UBSan traps (default)",
                ),
                ("--release", "build in release mode with -O2"),
                (
                    "--backend=llvm",
                    "with --debug: compile through LLVM IR, not C",
                ),
                ("--short", "print compact one-line diagnostics"),
                ("-q, --quiet", "print errors only"),
                ("-v, --verbose", "print each compiler stage to stderr"),
                ("--profile", "print time per compiler stage to stderr"),
            ],
            example: "denim run -- --flag value",
        },
        "build" => HelpPage {
            summary: "Compile a package or source file into out/.",
            usage: &["denim build [flags] [path]"],
            flags: &[
                ("--release", "build in release mode with -O2 (default)"),
                ("--debug", "build in debug mode with -O0 and UBSan traps"),
                ("-o <path>", "write the binary to <path> instead of out/"),
                (
                    "--target <name>",
                    "build for linux or windows, x86_64 or arm64",
                ),
                ("--emit-c <path>", "also write the emitted C file to <path>"),
                (
                    "--backend=llvm",
                    "with --debug: compile through LLVM IR, not C",
                ),
                ("--short", "print compact one-line diagnostics"),
                ("-q, --quiet", "print errors only"),
                ("-v, --verbose", "print each compiler stage to stderr"),
                ("--profile", "print time per compiler stage to stderr"),
            ],
            example: "denim build",
        },
        "test" => HelpPage {
            summary: "Compile and run test blocks.",
            usage: &["denim test [flags] [path] [filter]"],
            flags: &[
                (
                    "--debug",
                    "build in debug mode with -O0 and UBSan traps (default)",
                ),
                ("--release", "build in release mode with -O2"),
                (
                    "--backend=llvm",
                    "with --debug: compile through LLVM IR, not C",
                ),
                ("--short", "print compact one-line diagnostics"),
                ("-q, --quiet", "print errors only"),
                ("-v, --verbose", "print each compiler stage to stderr"),
                ("--profile", "print time per compiler stage to stderr"),
            ],
            example: "denim test parser",
        },
        "cc" => HelpPage {
            summary: "Run the bundled clang as a C compiler with Denim's headers and linker.",
            usage: &["denim cc [--target <name>] [clang flags and files...]"],
            flags: &[
                (
                    "--target <name>",
                    "build for linux, windows or macos, x86_64 or arm64",
                ),
                (
                    "--help",
                    "passed through to clang (use `denim help cc` here)",
                ),
            ],
            example: "denim cc hello.c -o hello",
        },
        "check" => HelpPage {
            summary: "Type-check and prove a package or source file.",
            usage: &["denim check [flags] [path]"],
            flags: &[
                ("--short", "print compact one-line diagnostics"),
                ("--json", "emit structured JSON diagnostics and checks"),
                ("--stdin", "read the file's contents from stdin"),
                ("-q, --quiet", "print errors only"),
                ("-v, --verbose", "print each compiler stage to stderr"),
                ("--profile", "print time per compiler stage to stderr"),
            ],
            example: "denim check",
        },
        "report" => HelpPage {
            summary: "Show the checks that still run at runtime.",
            usage: &["denim report [flags] [path[:line:col]]"],
            flags: &[
                (
                    "--effects",
                    "list what each function allocates, touches, may trap on",
                ),
                ("--short", "print one summary line per check"),
                ("-v, --verbose", "print each compiler stage to stderr"),
                ("--profile", "print time per compiler stage to stderr"),
            ],
            example: "denim report --short",
        },
        "review" => HelpPage {
            summary: "List unsafe code, facts assumed about C and authority grants.",
            usage: &["denim review [flags] [path]"],
            flags: &[
                ("-v, --verbose", "print each compiler stage to stderr"),
                ("--profile", "print time per compiler stage to stderr"),
            ],
            example: "denim review",
        },
        "fix" => HelpPage {
            summary: "Apply fixes that have one safe answer.",
            usage: &["denim fix [path ...]"],
            flags: &[],
            example: "denim fix",
        },
        "fmt" => HelpPage {
            summary: "Format source files in place.",
            usage: &["denim fmt [flags] [path ...]"],
            flags: &[
                ("--check", "exit 1 and list files that would change"),
                ("--stdin", "read from stdin and write formatted code"),
            ],
            example: "denim fmt",
        },
        "update" => HelpPage {
            summary: "Update package.lock from package.toml.",
            usage: &["denim update [flags] [path]"],
            flags: &[("--short", "print compact one-line diagnostics")],
            example: "denim update",
        },
        "version" => HelpPage {
            summary: "Print the compiler version and build commit.",
            usage: &["denim version"],
            flags: &[],
            example: "denim version",
        },
        "help" => HelpPage {
            summary: "Show the overview or help for one command.",
            usage: &["denim help [command]"],
            flags: &[],
            example: "denim help build",
        },
        _ => return None,
    })
}

fn format_command_page(page: &HelpPage, color: bool) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "{}", page.summary);
    out.push('\n');
    write_heading(&mut out, "Usage", color);
    for line in page.usage {
        let _ = writeln!(out, "  {line}");
    }
    if !page.flags.is_empty() {
        out.push('\n');
        write_heading(&mut out, "Flags", color);
        for (flag, desc) in page.flags {
            if color {
                let _ = writeln!(out, "  {}{flag:<18}{}{desc}", ansi::GREEN, ansi::RESET);
            } else {
                let _ = writeln!(out, "  {flag:<18}{desc}");
            }
        }
    }
    out.push('\n');
    write_heading(&mut out, "Example", color);
    if color {
        let _ = writeln!(out, "  {}{}{}", ansi::GREEN, page.example, ansi::RESET);
    } else {
        let _ = writeln!(out, "  {}", page.example);
    }
    out
}

/// `+dirty` means uncommitted changes under compiler/ or std/ when the binary was built (build.rs watches only those).
pub(crate) fn print_version() {
    let built = current_exe_built_time();
    println!(
        "{}",
        format_version(
            env!("CARGO_PKG_VERSION"),
            env!("DENIM_GIT_COMMIT"),
            built.as_deref()
        )
    );
}

pub(crate) fn format_version(version: &str, commit: &str, built: Option<&str>) -> String {
    match built {
        Some(ts) => format!("denim {version} ({commit}, built {ts})"),
        None => format!("denim {version} ({commit})"),
    }
}

fn current_exe_built_time() -> Option<String> {
    let exe = std::env::current_exe().ok()?;
    let modified = exe.metadata().ok()?.modified().ok()?;
    format_built_time(modified)
}

fn format_built_time(time: SystemTime) -> Option<String> {
    let secs = time.duration_since(UNIX_EPOCH).ok()?.as_secs();
    Some(format_utc_timestamp(secs))
}

fn format_utc_timestamp(secs: u64) -> String {
    let days = (secs / 86_400) as i64;
    let time_of_day = secs % 86_400;
    let hour = time_of_day / 3600;
    let minute = (time_of_day % 3600) / 60;

    // Civil date from days since 1970-01-01 (Howard Hinnant's algorithm).
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097) as u64;
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let y = yoe as i64 + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = if month <= 2 { y + 1 } else { y };
    format!("{year:04}-{month:02}-{day:02} {hour:02}:{minute:02} UTC")
}

/// Prints an unknown-command diagnostic with the nearest command as its `fix │` line.
pub(crate) fn print_unknown_command(unknown: &str, rest: &[String]) {
    eprint!("{}", format_unknown_command(unknown, rest, stderr_color()));
}

pub(crate) fn format_unknown_command(unknown: &str, rest: &[String], color: bool) -> String {
    let mut out = String::from("\n");
    if color {
        let _ = writeln!(
            out,
            "denim: {}unknown command `{unknown}`{}",
            ansi::BOLD,
            ansi::RESET
        );
    } else {
        let _ = writeln!(out, "denim: unknown command `{unknown}`");
    }
    if let Some(nearest) = nearest_command(unknown) {
        let mut cmd_line = format!("denim {nearest}");
        for arg in rest {
            cmd_line.push(' ');
            cmd_line.push_str(arg);
        }
        if color {
            let _ = writeln!(
                out,
                "  {}fix{} {}│{} {}{cmd_line}{}",
                ansi::GREEN,
                ansi::RESET,
                ansi::GREY,
                ansi::RESET,
                ansi::GREEN,
                ansi::RESET
            );
        } else {
            let _ = writeln!(out, "  fix │ {cmd_line}");
        }
    } else {
        out.push('\n');
        if color {
            let _ = writeln!(
                out,
                "  {}hint:{} run `denim help` to list commands",
                ansi::BLUE,
                ansi::RESET
            );
        } else {
            let _ = writeln!(out, "  hint: run `denim help` to list commands");
        }
    }
    out.push('\n');
    out
}

/// Finds the closest built command within edit distance <= 2.
pub(crate) fn nearest_command(input: &str) -> Option<&'static str> {
    let mut best: Option<(&'static str, usize)> = None;
    for &cmd in KNOWN_COMMANDS {
        let d = edit_distance(input, cmd);
        if d <= 2 && best.is_none_or(|(_, bd)| d < bd) {
            best = Some((cmd, d));
        }
    }
    best.map(|(cmd, _)| cmd)
}

fn edit_distance(a: &str, b: &str) -> usize {
    let a: Vec<char> = a.chars().collect();
    let b: Vec<char> = b.chars().collect();
    let mut prev: Vec<usize> = (0..=b.len()).collect();
    let mut curr = vec![0; b.len() + 1];
    for (i, &ac) in a.iter().enumerate() {
        curr[0] = i + 1;
        for (j, &bc) in b.iter().enumerate() {
            let cost = usize::from(ac != bc);
            curr[j + 1] = (prev[j + 1] + 1).min(curr[j] + 1).min(prev[j] + cost);
        }
        std::mem::swap(&mut prev, &mut curr);
    }
    prev[b.len()]
}

/// Formats a closing error summary line (`spec/messages.md`):
/// `test.den: 2 errors, not built` (when `not_built` is true) or `test.den: 2 errors`.
pub(crate) fn format_closing_line(target: &str, error_count: usize, not_built: bool) -> String {
    let noun = if error_count == 1 { "error" } else { "errors" };
    if not_built {
        format!("{target}: {error_count} {noun}, not built")
    } else {
        format!("{target}: {error_count} {noun}")
    }
}

/// Wraps a rendered diagnostic block in full mode with leading/trailing blank lines and an
/// optional closing line (`spec/messages.md`). Compact `--short` output is returned as-is.
pub(crate) fn wrap_message_output(
    rendered: &str,
    short_mode: bool,
    closing_line: Option<&str>,
) -> String {
    if rendered.is_empty() {
        return String::new();
    }
    if short_mode {
        return rendered.to_string();
    }
    let mut out = String::with_capacity(rendered.len() + 64);
    out.push('\n');
    out.push_str(rendered);
    if !rendered.ends_with('\n') {
        out.push('\n');
    }
    if let Some(closing) = closing_line {
        out.push('\n');
        out.push_str(closing);
        out.push('\n');
    }
    out.push('\n');
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn overview_and_all_command_help_pages_fit_in_80_columns() {
        let overview = format_overview(false);
        for line in overview.lines() {
            assert!(
                line.chars().count() <= 80,
                "overview line > 80 cols ({}): {line}",
                line.chars().count()
            );
        }
        for &cmd in KNOWN_COMMANDS {
            let page = command_help_page(cmd).expect("help page");
            let text = format_command_page(&page, false);
            for line in text.lines() {
                assert!(
                    line.chars().count() <= 80,
                    "help page `{cmd}` line > 80 cols ({}): {line}",
                    line.chars().count()
                );
            }
        }
    }

    #[test]
    fn nearest_command_matches_typos_and_rejects_distant_words() {
        assert_eq!(nearest_command("buld"), Some("build"));
        assert_eq!(nearest_command("chek"), Some("check"));
        assert_eq!(nearest_command("rnu"), Some("run"));
        assert_eq!(nearest_command("tset"), Some("test"));
        assert_eq!(nearest_command("xyzzy"), None);

        let msg = format_unknown_command("buld", &["test.den".to_string()], false);
        assert!(msg.contains("denim: unknown command `buld`"));
        assert!(msg.contains("  fix │ denim build test.den"));
    }

    #[test]
    fn version_formatting_includes_dirty_and_build_time() {
        assert_eq!(
            format_version("0.0.0", "56fe34a+dirty", Some("2026-12-10 11:49 UTC")),
            "denim 0.0.0 (56fe34a+dirty, built 2026-12-10 11:49 UTC)"
        );
        assert_eq!(
            format_version("0.0.0", "56fe34a", Some("2026-12-10 11:49 UTC")),
            "denim 0.0.0 (56fe34a, built 2026-12-10 11:49 UTC)"
        );
        assert_eq!(
            format_version("0.0.0", "56fe34a", None),
            "denim 0.0.0 (56fe34a)"
        );
        assert_eq!(format_utc_timestamp(0), "1970-01-01 00:00 UTC");
        // 2024-02-29 23:59 UTC (leap day)
        assert_eq!(format_utc_timestamp(1_709_251_140), "2024-02-29 23:59 UTC");
    }
}
