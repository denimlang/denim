//! Verbose (`-v` / `--verbose`) stage recording, shared timing helper, and stderr output.

use crate::platform::Platform;
use std::fmt::Write as _;
use std::io::Write as _;
use std::path::Path;
use std::time::{Duration, Instant};

use denim_prove::ProofCounts;
use denim_syntax::ansi;

use crate::help;
use crate::profile::{self, ProfileStage};
use crate::target;

/// One completed compiler or command stage recorded for `-v` and `--profile`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct StageRecord {
    pub(crate) verb: &'static str,
    pub(crate) text: String,
    pub(crate) is_new_file: bool,
    pub(crate) profile_stage: Option<ProfileStage>,
    pub(crate) duration: Duration,
}

/// Measures the wall time of one compiler or command stage.
pub(crate) fn measure<T>(f: impl FnOnce() -> T) -> (T, Duration) {
    let start = Instant::now();
    let value = f();
    (value, start.elapsed())
}

/// Collects completed pipeline stages as a command runs and prints them once.
pub(crate) struct StageLog {
    verbose: bool,
    profile: bool,
    reused: bool,
    records: Vec<StageRecord>,
    prove_fn_times: Vec<(String, Duration)>,
    prove_cache: Option<(usize, usize)>,
    program_run: Option<(String, Duration)>,
    platform: Platform,
}

impl StageLog {
    pub(crate) fn new(verbose: bool, profile: bool) -> Self {
        Self {
            verbose,
            profile,
            reused: false,
            records: Vec::new(),
            prove_fn_times: Vec::new(),
            prove_cache: None,
            program_run: None,
            platform: Platform::Host,
        }
    }

    /// For `build --target`, so that `-v` names the right system.
    pub(crate) fn built_for(&mut self, platform: Platform) {
        self.platform = platform;
    }

    pub(crate) fn disabled() -> Self {
        Self::new(false, false)
    }

    fn active(&self) -> bool {
        self.verbose || self.profile
    }

    fn push(
        &mut self,
        verb: &'static str,
        text: String,
        is_new_file: bool,
        profile_stage: Option<ProfileStage>,
        duration: Duration,
    ) {
        if self.active() {
            self.records.push(StageRecord {
                verb,
                text,
                is_new_file,
                profile_stage,
                duration,
            });
        }
    }

    pub(crate) fn record_read(&mut self, files: usize, packages: usize, duration: Duration) {
        if !self.active() {
            return;
        }
        let text = if self.verbose {
            let file_word = noun(files, "file", "files");
            let pkg_word = noun(packages, "package", "packages");
            let built_for = self
                .platform
                .target_name()
                .map_or_else(host_target, ToString::to_string);
            format!("{files} {file_word} in {packages} {pkg_word}, {built_for}")
        } else {
            String::new()
        };
        self.push("read", text, false, Some(ProfileStage::Parse), duration);
    }

    pub(crate) fn record_checked(&mut self, functions: usize, types: usize, duration: Duration) {
        if !self.active() {
            return;
        }
        let text = if self.verbose {
            let fn_word = noun(functions, "function", "functions");
            let type_word = noun(types, "type", "types");
            format!("{functions} {fn_word}, {types} {type_word}")
        } else {
            String::new()
        };
        self.push("checked", text, false, Some(ProfileStage::Check), duration);
    }

    pub(crate) fn record_lowered_mir(&mut self, functions: usize, duration: Duration) {
        if !self.active() {
            return;
        }
        let text = if self.verbose {
            let fn_word = noun(functions, "function", "functions");
            format!("{functions} {fn_word}")
        } else {
            String::new()
        };
        self.push("lowered", text, false, Some(ProfileStage::Lower), duration);
    }

    pub(crate) fn record_verified(&mut self, functions: usize, duration: Duration) {
        if !self.active() {
            return;
        }
        let text = if self.verbose {
            let fn_word = noun(functions, "function", "functions");
            format!("lending in {functions} {fn_word}")
        } else {
            String::new()
        };
        self.push("verified", text, false, Some(ProfileStage::Lend), duration);
    }

    pub(crate) fn record_proved(
        &mut self,
        counts: ProofCounts,
        fn_times: Vec<(String, Duration)>,
        cached_fns: usize,
        total_fns: usize,
        duration: Duration,
    ) {
        if !self.active() {
            return;
        }
        if self.profile {
            self.prove_fn_times = fn_times;
            self.prove_cache = (cached_fns > 0).then_some((cached_fns, total_fns));
        }
        let text = if self.verbose {
            let check_word = noun(counts.total_checks, "check", "checks");
            format!(
                "{} {check_word}: {} proved, {} kept at runtime",
                counts.total_checks, counts.proved_checks, counts.runtime_checks
            )
        } else {
            String::new()
        };
        self.push("proved", text, false, Some(ProfileStage::Prove), duration);
    }

    pub(crate) fn record_reused(&mut self) {
        if !self.active() {
            return;
        }
        self.reused = true;
        self.push(
            "reused",
            "cached build, sources unchanged".to_string(),
            false,
            None,
            Duration::ZERO,
        );
    }

    pub(crate) fn record_wrote(&mut self, path: &Path, duration: Duration) {
        if !self.active() {
            return;
        }
        let text = if self.verbose {
            target::normalize_display_path(path)
        } else {
            String::new()
        };
        self.push("wrote", text, true, Some(ProfileStage::Lower), duration);
    }

    pub(crate) fn record_wrote_extra(&mut self, path: &Path) {
        if !self.verbose {
            return;
        }
        self.push(
            "wrote",
            target::normalize_display_path(path),
            true,
            None,
            Duration::ZERO,
        );
    }

    pub(crate) fn record_compiled_all(&mut self, commands: Vec<(String, Duration)>) {
        if !self.active() {
            return;
        }
        for (cmd, dur) in commands {
            self.push("compiled", cmd, false, Some(ProfileStage::Clang), dur);
        }
    }

    pub(crate) fn record_listed(&mut self, runtime_checks: usize, duration: Duration) {
        if !self.active() {
            return;
        }
        let text = if self.verbose {
            let check_word = noun(runtime_checks, "check", "checks");
            let run_word = if runtime_checks == 1 { "runs" } else { "run" };
            format!("{runtime_checks} {check_word} that {run_word} at runtime")
        } else {
            String::new()
        };
        self.push("listed", text, false, Some(ProfileStage::Report), duration);
    }

    pub(crate) fn record_hover(&mut self, duration: Duration) {
        if !self.active() {
            return;
        }
        self.push(
            "hovered",
            String::new(),
            false,
            Some(ProfileStage::Hover),
            duration,
        );
    }

    pub(crate) fn record_ran_program(
        &mut self,
        program_name: &str,
        bin_path: &Path,
        exit_summary: &str,
        duration: Duration,
    ) {
        if !self.active() {
            return;
        }
        let display = target::normalize_display_path(bin_path);
        if self.profile {
            self.program_run = Some((format!("running {program_name}"), duration));
        }
        self.push(
            "ran",
            format!("{display}, {exit_summary}"),
            false,
            None,
            duration,
        );
    }

    pub(crate) fn record_ran_tests(
        &mut self,
        total: usize,
        passed: usize,
        failed: usize,
        trapped: usize,
        duration: Duration,
    ) {
        if !self.active() {
            return;
        }
        let test_word = noun(total, "test", "tests");
        if self.profile {
            self.program_run = Some((format!("running {total} {test_word}"), duration));
        }
        let text = if self.verbose {
            let summary = if failed == 0 && trapped == 0 {
                format!("{passed} passed")
            } else if trapped == 0 {
                format!("{passed} passed, {failed} failed")
            } else {
                format!("{passed} passed, {failed} failed, {trapped} trapped")
            };
            format!("{total} {test_word}, {summary}")
        } else {
            String::new()
        };
        self.push("ran", text, false, None, duration);
    }

    /// Prints `-v` stages and/or `--profile` plus a trailing blank line before a stdout closing line.
    pub(crate) fn print_before_closing(&self) {
        self.print_stderr(true);
    }

    /// Prints `-v` stages and/or `--profile` to stderr without a trailing blank line.
    pub(crate) fn print_only(&self) {
        self.print_stderr(false);
    }

    fn print_stderr(&self, trailing_blank: bool) {
        if !self.active() {
            return;
        }
        let rendered = self.format_stderr(trailing_blank, help::stderr_color());
        if !rendered.is_empty() {
            eprint!("{rendered}");
            let _ = std::io::stderr().flush();
        }
    }

    pub(crate) fn format_stderr(&self, trailing_blank: bool, color: bool) -> String {
        let mut out = String::new();
        if self.verbose {
            out.push_str(&format_stages(&self.records, false, color));
        }
        if self.profile {
            let prof = profile::format_profile(
                &self.records,
                self.reused,
                &self.prove_fn_times,
                self.prove_cache,
                self.program_run.as_ref(),
                color,
            );
            if !prof.is_empty() {
                if !out.is_empty() {
                    out.push('\n');
                }
                out.push_str(&prof);
            }
        }
        if trailing_blank && !out.is_empty() {
            out.push('\n');
        }
        out
    }
}

/// Formats recorded `-v` stages into stderr text.
pub(crate) fn format_stages(stages: &[StageRecord], trailing_blank: bool, color: bool) -> String {
    let mut out = String::new();
    for stage in stages {
        let verb = stage.verb;
        out.push_str("  ");
        if color {
            let _ = write!(out, "{}{verb:<10}{}", ansi::GREY, ansi::RESET);
        } else {
            let _ = write!(out, "{verb:<10}");
        }
        if color && stage.is_new_file {
            let _ = writeln!(out, "{}{}{}", ansi::GREEN, stage.text, ansi::RESET);
        } else {
            let _ = writeln!(out, "{}", stage.text);
        }
    }
    if trailing_blank && !stages.is_empty() {
        out.push('\n');
    }
    out
}

/// Formats an existing command closing line (bold under `-v` when `color` is true).
pub(crate) fn format_closing_line_stdout(line: &str, verbose: bool, color: bool) -> String {
    if verbose && color {
        format!("{}{line}{}", ansi::BOLD, ansi::RESET)
    } else {
        line.to_string()
    }
}

/// Prints an existing command closing line to stdout (bold under `-v` on a terminal).
pub(crate) fn print_closing_stdout(line: &str, verbose: bool) {
    println!(
        "{}",
        format_closing_line_stdout(line, verbose, help::stdout_color())
    );
}

/// Formats a command and its arguments so a user can copy and rerun it in a shell.
pub(crate) fn format_shell_cmd(program: &str, args: &[String]) -> String {
    let mut parts = Vec::with_capacity(args.len() + 1);
    parts.push(quote_shell_arg(program));
    for arg in args {
        parts.push(quote_shell_arg(arg));
    }
    parts.join(" ")
}

fn quote_shell_arg(arg: &str) -> String {
    let plain = !arg.is_empty()
        && arg.bytes().all(|b| {
            b.is_ascii_alphanumeric()
                || matches!(
                    b,
                    b'_' | b'.' | b'/' | b'-' | b'=' | b',' | b':' | b'+' | b'@'
                )
        });
    if plain {
        arg.to_string()
    } else {
        let escaped = arg.replace('\'', "'\\''");
        format!("'{escaped}'")
    }
}

fn host_target() -> String {
    let arch = match std::env::consts::ARCH {
        "aarch64" => "arm64",
        other => other,
    };
    format!("{}-{arch}", std::env::consts::OS)
}

fn noun<'a>(count: usize, singular: &'a str, plural: &'a str) -> &'a str {
    if count == 1 { singular } else { plural }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn stage(verb: &'static str, text: &str, is_new_file: bool) -> StageRecord {
        StageRecord {
            verb,
            text: text.to_string(),
            is_new_file,
            profile_stage: None,
            duration: Duration::ZERO,
        }
    }

    #[test]
    fn format_stages_plain_matches_exact_columns() {
        let stages = vec![
            stage("read", "14 files in 3 packages, macos-arm64", false),
            stage("checked", "218 functions, 31 types", false),
            stage("verified", "lending in 218 functions", false),
            stage(
                "proved",
                "412 checks: 398 proved, 14 kept at runtime",
                false,
            ),
            stage("wrote", "out/build/hello.c", true),
            stage(
                "compiled",
                "clang -std=c11 -O2 -c out/build/hello.c -o out/build/hello.o",
                false,
            ),
        ];
        let plain = format_stages(&stages, true, false);
        assert!(!plain.contains('\x1b'));
        let expected = concat!(
            "  read      14 files in 3 packages, macos-arm64\n",
            "  checked   218 functions, 31 types\n",
            "  verified  lending in 218 functions\n",
            "  proved    412 checks: 398 proved, 14 kept at runtime\n",
            "  wrote     out/build/hello.c\n",
            "  compiled  clang -std=c11 -O2 -c out/build/hello.c -o out/build/hello.o\n",
            "\n",
        );
        assert_eq!(plain, expected);
    }

    #[test]
    fn format_stages_colored_and_bold_closing_line() {
        let stages = vec![
            stage("read", "1 file in 1 package, macos-arm64", false),
            stage("reused", "cached build, sources unchanged", false),
            stage("wrote", "out/build/hello.c", true),
        ];
        let colored = format_stages(&stages, true, true);
        let expected = format!(
            "  {}read      {}1 file in 1 package, macos-arm64\n  {}reused    {}cached build, sources unchanged\n  {}wrote     {}{}out/build/hello.c{}\n\n",
            ansi::GREY,
            ansi::RESET,
            ansi::GREY,
            ansi::RESET,
            ansi::GREY,
            ansi::RESET,
            ansi::GREEN,
            ansi::RESET,
        );
        assert_eq!(colored, expected);
        assert_eq!(
            format_closing_line_stdout("built hello: 0 checks", true, true),
            format!("{}built hello: 0 checks{}", ansi::BOLD, ansi::RESET)
        );
        assert_eq!(
            format_closing_line_stdout("built hello: 0 checks", true, false),
            "built hello: 0 checks"
        );
        assert_eq!(
            format_closing_line_stdout("built hello: 0 checks", false, true),
            "built hello: 0 checks"
        );
    }

    #[test]
    fn format_shell_cmd_quotes_only_args_with_spaces() {
        let args = vec![
            "-std=c11".to_string(),
            "-O2".to_string(),
            "dir with space/main.c".to_string(),
            "-o".to_string(),
            "out/hello".to_string(),
        ];
        assert_eq!(
            format_shell_cmd("clang", &args),
            "clang -std=c11 -O2 'dir with space/main.c' -o out/hello"
        );
    }
}
