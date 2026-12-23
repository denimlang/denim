//! The live progress panel of `build`, `run` and `check`, and the record left when it is gone.
//!
//! The panel is drawn on stderr by a ticker thread. There is one per process, so every place
//! that prints can take it off the screen with [`stop`] or [`print_above`].

use std::fmt::Write as _;
use std::io::{IsTerminal as _, Write as _};
use std::sync::mpsc::{self, RecvTimeoutError};
use std::sync::{Mutex, MutexGuard, Once, PoisonError};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use denim_prove::{ProofCounts, ProveStep};
use denim_syntax::ansi;

use crate::{help, report};

const SHOW_AFTER: Duration = Duration::from_millis(300);
const REDRAW_EVERY: Duration = Duration::from_millis(100);
const DEFAULT_COLUMNS: usize = 80;
const BAR_CELLS: usize = 24;
/// Width of `  prove    `, where the text of every row starts.
const LABEL_WIDTH: usize = 11;
const TICKER_NAME: &str = "denim-panel";

static ACTIVE: Mutex<Option<Active>> = Mutex::new(None);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Action {
    Build,
    Check,
}

/// How long each part took, for the record that replaces the panel.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Finished {
    pub(crate) functions: usize,
    pub(crate) check: Duration,
    pub(crate) prove: Duration,
    /// `None` for `denim check`, which has no C step.
    pub(crate) compile: Option<Duration>,
    pub(crate) total: Duration,
}

struct Active {
    action: Action,
    name: String,
    started: Instant,
    functions_checked: usize,
    proving_since: Option<Instant>,
    compiling_since: Option<Instant>,
    done: usize,
    total: Option<usize>,
    current: Option<(String, Instant)>,
    slowest: Option<(String, Duration)>,
    /// Lines of the panel now on the screen.
    drawn: usize,
    shown: bool,
    color: bool,
    columns: usize,
    ticker: Option<(mpsc::Sender<()>, JoinHandle<()>)>,
}

/// Takes the panel down when a command returns by a path that did not call [`stop`].
#[must_use]
pub(crate) struct Guard;

impl Drop for Guard {
    fn drop(&mut self) {
        stop();
    }
}

/// Starts the panel if the command wants one (`wanted`) and stderr can redraw.
pub(crate) fn start(wanted: bool, action: Action, name: &str, started: Instant) -> Guard {
    let dumb = std::env::var_os("TERM").is_some_and(|t| t == "dumb");
    if !wanted || dumb || !std::io::stderr().is_terminal() {
        return Guard;
    }
    erase_before_panic_messages();
    let (sender, receiver) = mpsc::channel::<()>();
    let mut active = lock();
    let spawned = thread::Builder::new()
        .name(TICKER_NAME.to_string())
        .spawn(move || {
            let mut wait = SHOW_AFTER.saturating_sub(started.elapsed());
            while receiver.recv_timeout(wait) == Err(RecvTimeoutError::Timeout) {
                if let Some(panel) = lock().as_mut() {
                    panel.draw();
                }
                wait = REDRAW_EVERY;
            }
        });
    // Without a thread there is no panel, and the command goes on as before.
    let Ok(handle) = spawned else {
        return Guard;
    };
    *active = Some(Active {
        action,
        name: name.to_string(),
        started,
        functions_checked: 0,
        proving_since: None,
        compiling_since: None,
        done: 0,
        total: None,
        current: None,
        slowest: None,
        drawn: 0,
        shown: false,
        color: !help::no_color_env(),
        columns: columns_from_env(std::env::var("COLUMNS").ok().as_deref()),
        ticker: Some((sender, handle)),
    });
    Guard
}

/// Erases the panel for good. Returns the timings if it was ever on the screen.
pub(crate) fn stop() -> Option<Finished> {
    // Taken in its own statement so the lock is free while the ticker is joined.
    let taken = lock().take();
    let mut panel = taken?;
    if let Some((sender, handle)) = panel.ticker.take() {
        drop(sender);
        let _ = handle.join();
    }
    panel.erase();
    panel.shown.then(|| panel.finished(Instant::now()))
}

/// Prints something while the build goes on: the panel is erased first and redrawn below.
pub(crate) fn print_above(print: impl FnOnce()) {
    let mut active = lock();
    if let Some(panel) = active.as_mut() {
        panel.erase();
    }
    print();
}

pub(crate) fn checked(functions: usize) {
    if let Some(panel) = lock().as_mut() {
        panel.functions_checked = functions;
    }
}

/// Takes the prover's report of what it is about to work on.
pub(crate) fn prove_step(step: &ProveStep<'_>) {
    if let Some(panel) = lock().as_mut() {
        panel.prove_step(step, Instant::now());
    }
}

pub(crate) fn compiling() {
    if let Some(panel) = lock().as_mut() {
        panel.compiling_since = Some(Instant::now());
    }
}

fn lock() -> MutexGuard<'static, Option<Active>> {
    ACTIVE.lock().unwrap_or_else(PoisonError::into_inner)
}

/// A compiler panic must not print into the panel, or be painted over by it.
fn erase_before_panic_messages() {
    static HOOK: Once = Once::new();
    HOOK.call_once(|| {
        let previous = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            if thread::current().name() != Some(TICKER_NAME) {
                // `try_lock`: this thread may be the one that holds the lock.
                for _ in 0..100 {
                    if let Ok(mut active) = ACTIVE.try_lock() {
                        if let Some(mut panel) = active.take() {
                            panel.erase();
                        }
                        break;
                    }
                    thread::sleep(Duration::from_millis(1));
                }
            }
            previous(info);
        }));
    });
}

impl Active {
    fn prove_step(&mut self, step: &ProveStep<'_>, now: Instant) {
        self.proving_since.get_or_insert(now);
        if let Some((name, since)) = self.current.take() {
            let took = now.duration_since(since);
            if self.slowest.as_ref().is_none_or(|(_, most)| took > *most) {
                self.slowest = Some((name, took));
            }
        }
        self.done = step.done;
        self.total = Some(step.total);
        self.current = step.name.map(|name| {
            let label = if step.others == 0 {
                name.to_string()
            } else {
                format!("{name} +{}", step.others)
            };
            (label, now)
        });
    }

    fn view(&self, now: Instant) -> View<'_> {
        let running = self
            .current
            .as_ref()
            .map(|(name, since)| (name.as_str(), now.duration_since(*since)));
        let finished = self.slowest.as_ref().map(|(name, t)| (name.as_str(), *t));
        // The function still running counts as soon as it is the longest.
        let slowest = match (finished, running) {
            (Some(done), Some(live)) if live.1 > done.1 => Some(live),
            (done, live) => done.or(live),
        };
        View {
            action: self.action,
            name: &self.name,
            elapsed: now.duration_since(self.started),
            done: self.done,
            total: self.total,
            now: running.map(|(name, _)| name),
            slowest,
            compiling: self.compiling_since.is_some(),
        }
    }

    fn draw(&mut self) {
        let lines = panel_lines(&self.view(Instant::now()), self.columns, self.color);
        let mut frame = move_up(self.drawn);
        // No wrapping while drawing: `COLUMNS` is often unset, and in a narrow terminal a
        // wrapped line would throw off how far the next redraw moves up.
        frame.push_str("\x1b[?7l");
        for line in &lines {
            frame.push_str(line);
            frame.push_str("\x1b[K\n");
        }
        frame.push_str("\x1b[J\x1b[?7h");
        write_stderr(&frame);
        self.drawn = lines.len();
        self.shown = true;
    }

    fn erase(&mut self) {
        if self.drawn == 0 {
            return;
        }
        let mut frame = move_up(self.drawn);
        frame.push_str("\x1b[J");
        write_stderr(&frame);
        self.drawn = 0;
    }

    fn finished(&self, end: Instant) -> Finished {
        let proving = self.proving_since.unwrap_or(end);
        let proved = self.compiling_since.unwrap_or(end);
        Finished {
            functions: self.functions_checked,
            check: proving.duration_since(self.started),
            prove: proved.duration_since(proving),
            compile: self.compiling_since.map(|since| end.duration_since(since)),
            total: end.duration_since(self.started),
        }
    }
}

/// Puts the cursor at the start of the first of the `lines` above it.
fn move_up(lines: usize) -> String {
    if lines == 0 {
        "\r".to_string()
    } else {
        format!("\r\x1b[{lines}A")
    }
}

fn write_stderr(text: &str) {
    let mut err = std::io::stderr().lock();
    let _ = err.write_all(text.as_bytes());
    let _ = err.flush();
}

fn columns_from_env(columns: Option<&str>) -> usize {
    columns
        .and_then(|c| c.trim().parse().ok())
        .filter(|&c| c > 0)
        .unwrap_or(DEFAULT_COLUMNS)
}

/// What one redraw of the panel shows.
struct View<'a> {
    action: Action,
    name: &'a str,
    elapsed: Duration,
    done: usize,
    /// `None` until the prover starts.
    total: Option<usize>,
    now: Option<&'a str>,
    slowest: Option<(&'a str, Duration)>,
    compiling: bool,
}

/// A piece of a line and the colour it has.
type Part = (String, Option<&'static str>);

fn panel_lines(view: &View<'_>, columns: usize, color: bool) -> Vec<String> {
    // One column short of the edge, and never wider than a standard terminal.
    let width = columns.min(DEFAULT_COLUMNS).saturating_sub(1);
    let text = width.saturating_sub(LABEL_WIDTH);
    let mut rows: Vec<Vec<Part>> = Vec::new();

    let verb = match view.action {
        Action::Build => "building",
        Action::Check => "checking",
    };
    let clock = format!("{}s", view.elapsed.as_secs());
    let name_width = width.saturating_sub(verb.len() + clock.len() + 3);
    rows.push(vec![
        plain(format!("{verb} {}  ", cut(view.name, name_width))),
        (clock, Some(ansi::GREY)),
    ]);

    let proving = view.total.is_some_and(|total| view.done < total);
    let mut prove = vec![
        plain("  "),
        ("prove".to_string(), proving.then_some(ansi::BLUE)),
        plain("    "),
    ];
    match view.total {
        None => prove.push(plain("waiting")),
        Some(total) => prove.extend(progress_parts(view.done, total, text)),
    }
    rows.push(prove);

    if let Some(now) = view.now {
        rows.push(vec![plain("  now      "), plain(cut(now, text))]);
    }
    if let Some((name, took)) = view.slowest {
        let time = seconds(took);
        rows.push(vec![
            plain("  slowest  "),
            plain(format!(
                "{}  ",
                cut(name, text.saturating_sub(time.len() + 2))
            )),
            (time, Some(ansi::GREY)),
        ]);
    }
    if view.action == Action::Build {
        let state = if view.compiling {
            ("compiling".to_string(), Some(ansi::BLUE))
        } else {
            plain("waiting")
        };
        rows.push(vec![plain("  C        "), state]);
    }
    rows.iter().map(|parts| fit(parts, width, color)).collect()
}

/// The bar and the function count, leaving out what a narrow terminal has no room for.
fn progress_parts(done: usize, total: usize, width: usize) -> Vec<Part> {
    let noun = if total == 1 { "function" } else { "functions" };
    let mut count = format!("{done} of {total} {noun}");
    if count.len() > width {
        count = format!("{done} of {total}");
    }
    let cells = width.saturating_sub(count.len() + 1).min(BAR_CELLS);
    if cells < 4 {
        return vec![plain(count)];
    }
    let filled = (done * cells).checked_div(total).unwrap_or(cells);
    let bar = "█".repeat(filled) + &"░".repeat(cells - filled);
    vec![(bar, Some(ansi::BLUE)), plain(format!(" {count}"))]
}

fn plain(text: impl Into<String>) -> Part {
    (text.into(), None)
}

/// Joins the parts of a line, cut to `width` so that it can never wrap.
fn fit(parts: &[Part], width: usize, color: bool) -> String {
    let mut line = String::new();
    let mut left = width;
    for (text, colour) in parts {
        let shown = cut(text, left);
        left = left.saturating_sub(columns_of(&shown));
        match colour {
            Some(colour) if color && !shown.is_empty() => {
                let _ = write!(line, "{colour}{shown}{}", ansi::RESET);
            }
            _ => line.push_str(&shown),
        }
    }
    line
}

/// How many columns a character may take. Anything unusual counts double, to be safe.
fn char_columns(c: char) -> usize {
    if c.is_ascii() || matches!(c, '█' | '░') {
        1
    } else {
        2
    }
}

fn columns_of(text: &str) -> usize {
    text.chars().map(char_columns).sum()
}

/// `text` in at most `width` columns, ending in `...` when something was cut off.
fn cut(text: &str, width: usize) -> String {
    // A file name may hold a newline or an escape, which would break the redraw.
    let text: String = text
        .chars()
        .map(|c| if c.is_control() { '?' } else { c })
        .collect();
    if columns_of(&text) <= width {
        return text;
    }
    let dots = width.min(3);
    let mut left = width - dots;
    let mut out = String::new();
    for c in text.chars() {
        let Some(rest) = left.checked_sub(char_columns(c)) else {
            break;
        };
        left = rest;
        out.push(c);
    }
    out.push_str(&"..."[..dots]);
    out
}

fn seconds(time: Duration) -> String {
    format!("{:.1}s", time.as_secs_f64())
}

/// The lines left on the screen after a panel: what was done and how long it took.
pub(crate) fn record_text(
    name: &str,
    done: &Finished,
    counts: ProofCounts,
    unsafe_count: usize,
    c_call_count: usize,
    color: bool,
) -> String {
    let noun = if done.functions == 1 {
        "function"
    } else {
        "functions"
    };
    let proved = report::with_c_calls(
        report::format_proved_with_unsafe(counts, unsafe_count),
        c_call_count,
    );
    let mut rows = vec![
        ("checked", format!("{} {noun}", done.functions), done.check),
        ("proved", proved, done.prove),
    ];
    match done.compile {
        Some(compile) => {
            rows.push(("compiled", "C".to_string(), compile));
            rows.push(("built", name.to_string(), done.total));
        }
        None => rows.push(("total", name.to_string(), done.total)),
    }
    let mut out = String::new();
    for (verb, text, time) in rows {
        let time = grey(&seconds(time), color);
        let _ = writeln!(out, "  {verb:<10}{text}  {time}");
    }
    out
}

/// The single line `denim run` leaves before the program's own output.
pub(crate) fn run_record_text(name: &str, total: Duration, color: bool) -> String {
    format!(
        "{}\n",
        grey(&format!("built {name}  {}", seconds(total)), color)
    )
}

fn grey(text: &str, color: bool) -> String {
    if color {
        format!("{}{text}{}", ansi::GREY, ansi::RESET)
    } else {
        text.to_string()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn view<'a>() -> View<'a> {
        View {
            action: Action::Build,
            name: "puff.den",
            elapsed: Duration::from_millis(3400),
            done: 95,
            total: Some(201),
            now: Some("codes"),
            slowest: Some(("BitReader.bits", Duration::from_millis(900))),
            compiling: false,
        }
    }

    #[test]
    fn panel_plain_matches_the_design() {
        assert_eq!(
            panel_lines(&view(), 80, false),
            [
                "building puff.den  3s",
                "  prove    ███████████░░░░░░░░░░░░░ 95 of 201 functions",
                "  now      codes",
                "  slowest  BitReader.bits  0.9s",
                "  C        waiting",
            ]
        );
    }

    #[test]
    fn panel_colours_bar_and_active_word_blue_and_times_grey() {
        let lines = panel_lines(&view(), 80, true);
        let (b, g, r) = (ansi::BLUE, ansi::GREY, ansi::RESET);
        assert_eq!(lines[0], format!("building puff.den  {g}3s{r}"));
        assert!(
            lines[1].starts_with(&format!("  {b}prove{r}    {b}█")),
            "{lines:?}"
        );
        assert_eq!(lines[3], format!("  slowest  BitReader.bits  {g}0.9s{r}"));

        let compiling = View {
            done: 201,
            now: None,
            compiling: true,
            ..view()
        };
        let lines = panel_lines(&compiling, 80, true);
        assert!(lines[1].starts_with("  prove    "), "{lines:?}");
        assert_eq!(lines.len(), 4);
        assert_eq!(lines[3], format!("  C        {b}compiling{r}"));
    }

    #[test]
    fn panel_cuts_long_names_and_never_reaches_the_last_column() {
        let long = "Very".repeat(40);
        let wide = View {
            name: &long,
            now: Some(&long),
            slowest: Some((&long, Duration::from_secs(12))),
            ..view()
        };
        for columns in [1, 8, 11, 20, 30, 40, 80, 300] {
            let lines = panel_lines(&wide, columns, false);
            for line in &lines {
                assert!(
                    columns_of(line) < columns.min(DEFAULT_COLUMNS),
                    "{columns}: {line:?}"
                );
            }
        }
        let lines = panel_lines(&wide, 40, false);
        assert!(lines[0].ends_with("...  3s"), "{lines:?}");
        assert!(lines[2].ends_with("..."), "{lines:?}");
        assert!(lines[3].ends_with("...  12.0s"), "{lines:?}");
        assert_eq!(cut("abcdef", 5), "ab...");
        assert_eq!(cut("abc", 3), "abc");
        assert_eq!(cut("a\nb\x1b", 9), "a?b?");
    }

    #[test]
    fn panel_before_proving_for_check_and_with_no_functions() {
        let waiting = View {
            action: Action::Check,
            done: 0,
            total: None,
            now: None,
            slowest: None,
            ..view()
        };
        assert_eq!(
            panel_lines(&waiting, 80, false),
            ["checking puff.den  3s", "  prove    waiting"]
        );
        let empty = View {
            total: Some(0),
            ..waiting
        };
        assert_eq!(
            panel_lines(&empty, 80, false)[1],
            "  prove    ████████████████████████ 0 of 0 functions"
        );
    }

    #[test]
    fn columns_default_to_80() {
        assert_eq!(columns_from_env(None), 80);
        assert_eq!(columns_from_env(Some("x")), 80);
        assert_eq!(columns_from_env(Some("0")), 80);
        assert_eq!(columns_from_env(Some("50")), 50);
    }

    #[test]
    fn slowest_is_true_of_finished_and_running_functions() {
        let start = Instant::now();
        let at = |ms| start + Duration::from_millis(ms);
        let mut panel = Active {
            action: Action::Build,
            name: "a.den".to_string(),
            started: start,
            functions_checked: 2,
            proving_since: None,
            compiling_since: None,
            done: 0,
            total: None,
            current: None,
            slowest: None,
            drawn: 0,
            shown: false,
            color: false,
            columns: 80,
            ticker: None,
        };
        let step = |name, others, done| ProveStep {
            name,
            others,
            done,
            total: 4,
        };
        panel.prove_step(&step(Some("first"), 0, 0), at(100));
        assert_eq!(
            panel.view(at(150)).slowest,
            Some(("first", Duration::from_millis(50)))
        );
        panel.prove_step(&step(Some("even"), 1, 1), at(400));
        let view = panel.view(at(500));
        assert_eq!(view.now, Some("even +1"));
        assert_eq!(view.slowest, Some(("first", Duration::from_millis(300))));
        assert_eq!(
            panel.view(at(900)).slowest,
            Some(("even +1", Duration::from_millis(500)))
        );
        // A cached function counts as finished and takes no time.
        panel.prove_step(&step(Some("cached"), 0, 3), at(900));
        panel.prove_step(&step(None, 0, 4), at(900));
        let view = panel.view(at(1000));
        assert_eq!((view.done, view.now), (4, None));
        assert_eq!(view.slowest, Some(("even +1", Duration::from_millis(500))));
        panel.compiling_since = Some(at(1000));
        let done = panel.finished(at(1700));
        assert_eq!(done.check, Duration::from_millis(100));
        assert_eq!(done.prove, Duration::from_millis(900));
        assert_eq!(done.compile, Some(Duration::from_millis(700)));
        assert_eq!(done.total, Duration::from_millis(1700));
    }

    #[test]
    fn record_for_build_check_and_run() {
        let counts = ProofCounts {
            total_checks: 201,
            proved_checks: 197,
            runtime_checks: 4,
            runtime_walks_list: 0,
        };
        let done = Finished {
            functions: 164,
            check: Duration::from_millis(100),
            prove: Duration::from_millis(8800),
            compile: Some(Duration::from_millis(700)),
            total: Duration::from_millis(9600),
        };
        assert_eq!(
            record_text("puff.den", &done, counts, 0, 0, false),
            concat!(
                "  checked   164 functions  0.1s\n",
                "  proved    197 of 201 checks, 4 run at runtime  8.8s\n",
                "  compiled  C  0.7s\n",
                "  built     puff.den  9.6s\n",
            )
        );
        let check = Finished {
            functions: 1,
            compile: None,
            ..done
        };
        let none = ProofCounts {
            total_checks: 0,
            proved_checks: 0,
            runtime_checks: 0,
            runtime_walks_list: 0,
        };
        assert_eq!(
            record_text("a.den", &check, none, 1, 2, false),
            concat!(
                "  checked   1 function  0.1s\n",
                "  proved    0 of 0 checks, 0 run at runtime, 1 unsafe, 2 C calls  8.8s\n",
                "  total     a.den  9.6s\n",
            )
        );
        assert!(
            record_text("a.den", &done, counts, 0, 0, true).contains(&format!(
                "{}0.7s{}",
                ansi::GREY,
                ansi::RESET
            ))
        );
        assert_eq!(
            run_record_text("puff.den", done.total, false),
            "built puff.den  9.6s\n"
        );
        assert_eq!(
            run_record_text("puff.den", done.total, true),
            format!("{}built puff.den  9.6s{}\n", ansi::GREY, ansi::RESET)
        );
    }
}
