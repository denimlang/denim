//! Profile (`--profile`) stage timing aggregation and stderr chart formatting.

use std::fmt::Write as _;
use std::time::Duration;

use proto_syntax::ansi;

use crate::verbose::StageRecord;

/// Canonical compiler stages shown in `--profile` output.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum ProfileStage {
    Parse,
    Check,
    Lend,
    Prove,
    Lower,
    Clang,
    Report,
    Hover,
}

impl ProfileStage {
    pub(crate) const fn name(self) -> &'static str {
        match self {
            Self::Parse => "parse",
            Self::Check => "check",
            Self::Lend => "lend",
            Self::Prove => "prove",
            Self::Lower => "lower",
            Self::Clang => "clang",
            Self::Report => "report",
            Self::Hover => "hover",
        }
    }
}

struct ProfileRow {
    stage: ProfileStage,
    duration: Duration,
}

/// Formats `--profile` output from recorded stages, prove function timings, and optional program run.
pub(crate) fn format_profile(
    stages: &[StageRecord],
    reused: bool,
    prove_fn_times: &[(String, Duration)],
    prove_cache: Option<(usize, usize)>,
    program_run: Option<&(String, Duration)>,
    color: bool,
) -> String {
    let mut out = String::new();
    if reused {
        write_bold_line(&mut out, "cached build, 0 ms compiling", color);
    } else {
        let rows = aggregate_rows(stages);
        if rows.is_empty() && program_run.is_none() {
            return out;
        }
        if !rows.is_empty() {
            write_compile_table(&mut out, &rows, prove_fn_times, prove_cache, color);
        }
    }
    if let Some((label, dur)) = program_run {
        if !out.is_empty() {
            out.push('\n');
        }
        let line = format!("{} {label}", format_ms(*dur));
        write_bold_line(&mut out, &line, color);
    }
    out
}

fn aggregate_rows(stages: &[StageRecord]) -> Vec<ProfileRow> {
    let mut totals: Vec<ProfileRow> = Vec::new();
    for rec in stages {
        let Some(stage) = rec.profile_stage else {
            continue;
        };
        if let Some(existing) = totals.iter_mut().find(|r| r.stage == stage) {
            existing.duration += rec.duration;
        } else {
            totals.push(ProfileRow {
                stage,
                duration: rec.duration,
            });
        }
    }
    totals.sort_by(|a, b| {
        b.duration
            .cmp(&a.duration)
            .then_with(|| a.stage.cmp(&b.stage))
    });
    totals
}

fn write_compile_table(
    out: &mut String,
    rows: &[ProfileRow],
    prove_fn_times: &[(String, Duration)],
    prove_cache: Option<(usize, usize)>,
    color: bool,
) {
    let total: Duration = rows.iter().map(|r| r.duration).sum();
    let header = format!("{} compiling", format_ms(total));
    write_bold_line(out, &header, color);
    out.push('\n');

    let max_dur = rows[0].duration;
    let time_texts: Vec<String> = rows.iter().map(|r| format_ms(r.duration)).collect();
    let share_texts: Vec<String> = rows
        .iter()
        .map(|r| format_share(r.duration, total))
        .collect();
    let time_w = time_texts.iter().map(String::len).max().unwrap_or(5).max(5);
    let share_w = share_texts
        .iter()
        .map(String::len)
        .max()
        .unwrap_or(3)
        .max(3);

    for (idx, row) in rows.iter().enumerate() {
        let bar = format_bar(row.duration, max_dur);
        let suffix = if row.stage == ProfileStage::Prove {
            prove_cache
                .filter(|(cached, _)| *cached > 0)
                .map(|(cached, total_fns)| format!("cached {cached} of {total_fns}"))
        } else {
            None
        };
        write_stage_row(
            out,
            row.stage.name(),
            &time_texts[idx],
            &share_texts[idx],
            &bar,
            suffix.as_deref(),
            time_w,
            share_w,
            idx == 0,
            color,
        );
        if row.stage == ProfileStage::Prove && !prove_fn_times.is_empty() {
            write_top_prove_fns(out, prove_fn_times, color);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn write_stage_row(
    out: &mut String,
    name: &str,
    time_text: &str,
    share_text: &str,
    bar: &str,
    suffix: Option<&str>,
    time_w: usize,
    share_w: usize,
    slowest: bool,
    color: bool,
) {
    out.push_str("  ");
    if color && slowest {
        let _ = write!(
            out,
            "{}{name:<8}  {time_text:>time_w$}{}  {}{share_text:>share_w$}{}",
            ansi::YELLOW,
            ansi::RESET,
            ansi::GREY,
            ansi::RESET
        );
        if !bar.is_empty() {
            let _ = write!(out, "  {}{bar}{}", ansi::YELLOW, ansi::RESET);
        }
        if let Some(sfx) = suffix {
            let _ = write!(out, "  {}{sfx}{}", ansi::GREY, ansi::RESET);
        }
    } else if color {
        let _ = write!(
            out,
            "{name:<8}  {time_text:>time_w$}  {}{share_text:>share_w$}",
            ansi::GREY
        );
        if !bar.is_empty() {
            let _ = write!(out, "  {bar}");
        }
        if let Some(sfx) = suffix {
            let _ = write!(out, "  {sfx}");
        }
        out.push_str(ansi::RESET);
    } else {
        let _ = write!(
            out,
            "{name:<8}  {time_text:>time_w$}  {share_text:>share_w$}"
        );
        if !bar.is_empty() {
            let _ = write!(out, "  {bar}");
        }
        if let Some(sfx) = suffix {
            let _ = write!(out, "  {sfx}");
        }
    }
    out.push('\n');
}

fn write_top_prove_fns(out: &mut String, fn_times: &[(String, Duration)], color: bool) {
    let mut sorted: Vec<&(String, Duration)> = fn_times.iter().collect();
    sorted.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    let parts: Vec<String> = sorted
        .into_iter()
        .take(3)
        .map(|(name, dur)| format!("{name} {}", format_ms(*dur)))
        .collect();
    let joined = parts.join(", ");
    if color {
        let _ = writeln!(out, "            {}{joined}{}", ansi::GREY, ansi::RESET);
    } else {
        let _ = writeln!(out, "            {joined}");
    }
}

fn write_bold_line(out: &mut String, text: &str, color: bool) {
    if color {
        let _ = writeln!(out, "  {}{text}{}", ansi::BOLD, ansi::RESET);
    } else {
        let _ = writeln!(out, "  {text}");
    }
}

pub(crate) fn format_ms(dur: Duration) -> String {
    if dur < Duration::from_millis(1) {
        "<1 ms".to_string()
    } else {
        let rounded = (dur.as_nanos() + 500_000) / 1_000_000;
        format!("{rounded} ms")
    }
}

fn format_share(dur: Duration, total: Duration) -> String {
    if total.is_zero() {
        return "0%".to_string();
    }
    let pct = (dur.as_nanos() * 100 + total.as_nanos() / 2) / total.as_nanos();
    format!("{pct}%")
}

fn format_bar(dur: Duration, max_dur: Duration) -> String {
    if dur < Duration::from_millis(1) || max_dur.is_zero() {
        return String::new();
    }
    const EIGHTHS: [char; 7] = ['▏', '▎', '▍', '▌', '▋', '▊', '▉'];
    let total_eighths = ((dur.as_nanos() * 160) / max_dur.as_nanos()).min(160) as usize;
    let full = total_eighths / 8;
    let rem = total_eighths % 8;
    let mut bar = String::with_capacity(full * 3 + 3);
    for _ in 0..full {
        bar.push('█');
    }
    if rem > 0 {
        bar.push(EIGHTHS[rem - 1]);
    }
    bar
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rec(stage: ProfileStage, ms: u64) -> StageRecord {
        StageRecord {
            verb: "stage",
            text: String::new(),
            is_new_file: false,
            profile_stage: Some(stage),
            duration: Duration::from_millis(ms),
        }
    }

    #[test]
    fn format_profile_plain_matches_exact_sample_layout() {
        let stages = vec![
            rec(ProfileStage::Parse, 6),
            rec(ProfileStage::Check, 11),
            rec(ProfileStage::Lower, 2),
            rec(ProfileStage::Lend, 3),
            rec(ProfileStage::Prove, 27),
            rec(ProfileStage::Lower, 4),
            rec(ProfileStage::Clang, 120),
            rec(ProfileStage::Clang, 60),
        ];
        let prove_fns = vec![
            ("path.join".to_string(), Duration::from_millis(2)),
            ("parse_header".to_string(), Duration::from_millis(9)),
            ("tiny".to_string(), Duration::from_micros(200)),
            ("utf8.decode".to_string(), Duration::from_millis(4)),
        ];
        let prog = ("running hello".to_string(), Duration::from_millis(412));
        let plain = format_profile(&stages, false, &prove_fns, None, Some(&prog), false);
        assert!(!plain.contains('\x1b'));
        let expected = concat!(
            "  233 ms compiling\n",
            "\n",
            "  clang     180 ms  77%  ████████████████████\n",
            "  prove      27 ms  12%  ███\n",
            "            parse_header 9 ms, utf8.decode 4 ms, path.join 2 ms\n",
            "  check      11 ms   5%  █▏\n",
            "  parse       6 ms   3%  ▋\n",
            "  lower       6 ms   3%  ▋\n",
            "  lend        3 ms   1%  ▎\n",
            "\n",
            "  412 ms running hello\n",
        );
        assert_eq!(plain, expected);
    }

    #[test]
    fn format_profile_colored_highlights_slowest_yellow_and_sub_ms_empty_bar() {
        let stages = vec![
            rec(ProfileStage::Parse, 10),
            rec(ProfileStage::Prove, 5),
            StageRecord {
                verb: "verified",
                text: String::new(),
                is_new_file: false,
                profile_stage: Some(ProfileStage::Lend),
                duration: Duration::from_micros(400),
            },
        ];
        let fns = vec![("main".to_string(), Duration::from_millis(4))];
        let colored = format_profile(&stages, false, &fns, None, None, true);
        let expected = format!(
            concat!(
                "  {b}15 ms compiling{r}\n\n",
                "  {y}parse     10 ms{r}  {g}65%{r}  {y}████████████████████{r}\n",
                "  prove      5 ms  {g}32%  ██████████{r}\n",
                "            {g}main 4 ms{r}\n",
                "  lend      <1 ms  {g} 3%{r}\n",
            ),
            b = ansi::BOLD,
            y = ansi::YELLOW,
            g = ansi::GREY,
            r = ansi::RESET,
        );
        assert_eq!(colored, expected);
    }

    #[test]
    fn format_profile_proof_cache_suffix_and_empty_fn_list() {
        let stages = vec![rec(ProfileStage::Prove, 10), rec(ProfileStage::Parse, 5)];
        let plain = format_profile(&stages, false, &[], Some((4, 4)), None, false);
        assert_eq!(
            plain,
            concat!(
                "  15 ms compiling\n\n",
                "  prove     10 ms  67%  ████████████████████  cached 4 of 4\n",
                "  parse      5 ms  33%  ██████████\n",
            )
        );
        let colored = format_profile(&stages, false, &[], Some((4, 4)), None, true);
        assert_eq!(
            colored,
            format!(
                concat!(
                    "  {b}15 ms compiling{r}\n\n",
                    "  {y}prove     10 ms{r}  {g}67%{r}  {y}████████████████████{r}  {g}cached 4 of 4{r}\n",
                    "  parse      5 ms  {g}33%  ██████████{r}\n",
                ),
                b = ansi::BOLD,
                y = ansi::YELLOW,
                g = ansi::GREY,
                r = ansi::RESET,
            )
        );
    }

    #[test]
    fn format_profile_cache_hit_prints_bold_zero_compile_and_program_line() {
        let prog = ("running hello".to_string(), Duration::from_millis(42));
        let plain = format_profile(&[], true, &[], None, Some(&prog), false);
        assert_eq!(
            plain,
            "  cached build, 0 ms compiling\n\n  42 ms running hello\n"
        );
        let colored = format_profile(&[], true, &[], None, Some(&prog), true);
        assert_eq!(
            colored,
            format!(
                "  {}cached build, 0 ms compiling{}\n\n  {}42 ms running hello{}\n",
                ansi::BOLD,
                ansi::RESET,
                ansi::BOLD,
                ansi::RESET,
            )
        );
    }
}
