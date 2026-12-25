//! What the prover must prove in full, and the nearest unsafe programs it must not.

use crate::common::{build_emit_and_run_san, denim_cmd, temp_dir};
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

fn corpus_file(file: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/run")
        .join(file)
}

/// `denim report --short` for `tests/run/<file>`, which also runs the same under the sanitizers.
fn report_of(file: &str) -> String {
    let path = corpus_file(file);
    let report = denim_cmd()
        .args(["report", "--short", path.to_str().unwrap()])
        .output()
        .expect("denim report");
    let out = String::from_utf8_lossy(&report.stdout).into_owned();
    assert!(
        report.status.success(),
        "{out}\n{}",
        String::from_utf8_lossy(&report.stderr)
    );
    let stem = file.trim_end_matches(".den");
    let dir = temp_dir(stem);
    let (_c, run, san) = build_emit_and_run_san(&path, &dir, stem);
    assert!(
        run.status.success() && san.status.success(),
        "{file} failed:\n{}\n{}",
        String::from_utf8_lossy(&run.stderr),
        String::from_utf8_lossy(&san.stderr)
    );
    assert_eq!(run.stdout, san.stdout);
    out
}

fn proves_every_check(file: &str) {
    let report = report_of(file);
    assert!(report.contains("0 run at runtime"), "{file}:\n{report}");
}

/// In a library with `unproved = "error"`, exactly the lines of `src` that end in
/// `// unproved` are refused.
fn refuses_marked_lines(name: &str, src: &str) {
    let dir = temp_dir(name);
    fs::create_dir_all(dir.join("src")).expect("create src");
    fs::write(
        dir.join("package.toml"),
        format!(
            "[package]\nname = \"{name}\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n"
        ),
    )
    .expect("write package.toml");
    fs::write(dir.join("src/lib.den"), src).expect("write lib.den");
    let check = denim_cmd()
        .args(["check", "--short", dir.path().to_str().unwrap()])
        .output()
        .expect("denim check");
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&check.stdout),
        String::from_utf8_lossy(&check.stderr)
    );
    assert!(!text.contains("internal error"), "{text}");
    let refused: BTreeSet<usize> = text
        .lines()
        .filter(|line| !line.contains(": hint: "))
        .filter_map(|line| {
            line.split_once("src/lib.den:")?
                .1
                .split(':')
                .next()?
                .parse()
                .ok()
        })
        .collect();
    let marked: BTreeSet<usize> = src
        .lines()
        .enumerate()
        .filter(|(_, line)| line.ends_with("// unproved"))
        .map(|(idx, _)| idx + 1)
        .collect();
    assert_eq!(refused, marked, "{name}:\n{text}");
}

#[test]
fn length_through_an_index_is_known() {
    proves_every_check("prove_len_through_index.den");
}

#[test]
fn length_through_an_index_is_forgotten_after_a_write() {
    refuses_marked_lines(
        "len_through_index",
        r#"struct Seg {
    a: int
}

struct Key {
    segs: [..]Seg
}

struct Book {
    keys: [..]Key
}

fn wipe(mut k: Key) {
    k.segs.clear()
}

fn apply(cb: mut fn()) {
    cb()
}

pub fn other_index(ks: []Key, i: int, j: int) -> int {
    assert(i >= 0 && i < ks.len && j >= 0 && j < ks.len)
    mut oi := i
    n := ks[oi].segs.len
    oi = j
    if n > 0 {
        return ks[oi].segs[0].a // unproved
    }
    return 0
}

pub fn stepped_index(ks: []Key) -> int {
    mut oi := 0
    for oi < ks.len {
        n := ks[oi].segs.len
        oi += 1
        if n > 0 && oi < ks.len {
            return ks[oi].segs[0].a // unproved
        }
    }
    return 0
}

pub fn new_element(mut ks: [..]Key, i: int, own k: Key) -> int {
    if i >= 0 && i < ks.len && ks[i].segs.len > 0 {
        ks[i] = own k
        return ks[i].segs[0].a // unproved
    }
    return 0
}

pub fn new_field(mut ks: [..]Key, i: int, own s: [..]Seg) -> int {
    if i >= 0 && i < ks.len && ks[i].segs.len > 0 {
        ks[i].segs = own s
        return ks[i].segs[0].a // unproved
    }
    return 0
}

pub fn new_list(mut b: Book, i: int, own o: Book) -> int {
    if i >= 0 && i < b.keys.len && i < o.keys.len && b.keys[i].segs.len > 0 {
        b = own o
        return b.keys[i].segs[0].a // unproved
    }
    return 0
}

pub fn index_behind_pointer(ks: []Key, i: int) -> int {
    mut oi := i
    if oi >= 0 && oi < ks.len && ks[oi].segs.len > 0 {
        p := MutPtr(oi)
        *p = 0
        if ks.len > 0 && oi == 0 {
            return ks[oi].segs[0].a // unproved
        }
    }
    return 0
}

pub fn popped(mut ks: [..]Key, i: int) -> int {
    if i >= 0 && i < ks.len && ks[i].segs.len > 0 {
        _ := ks[i].segs.pop()
        return ks[i].segs[0].a // unproved
    }
    return 0
}

pub fn moved_along(mut ks: [..]Key, i: int, own k: Key) -> int {
    if i >= 0 && i < ks.len && ks[i].segs.len > 0 {
        ks.insert(0, own k)
        return ks[i].segs[0].a // unproved
    }
    return 0
}

pub fn swapped(mut ks: [..]Key) -> int {
    if ks.len > 1 && ks[0].segs.len > 0 {
        ks.swap(0, 1)
        return ks[0].segs[0].a // unproved
    }
    return 0
}

pub fn wiped_by_call(mut ks: [..]Key, i: int) -> int {
    if i >= 0 && i < ks.len && ks[i].segs.len > 0 {
        wipe(mut ks[i])
        return ks[i].segs[0].a // unproved
    }
    return 0
}

pub fn wiped_by_loop(mut ks: [..]Key) -> int {
    if ks.len > 0 && ks[0].segs.len > 0 {
        for mut k in ks {
            k.segs.clear()
        }
        return ks[0].segs[0].a // unproved
    }
    return 0
}

pub fn wiped_through_pointer(mut ks: [..]Key) -> int {
    if ks.len > 0 && ks[0].segs.len > 0 {
        p := MutPtr(ks[0])
        p.segs.clear()
        return ks[0].segs[0].a // unproved
    }
    return 0
}

pub fn wiped_by_closure(mut ks: [..]Key) -> int {
    if ks.len > 0 && ks[0].segs.len > 0 {
        apply(() => {
            for mut k in ks {
                k.segs.clear()
            }
        })
        return ks[0].segs[0].a // unproved
    }
    return 0
}
"#,
    );
}

#[test]
fn lengths_of_new_and_converted_values_are_known() {
    proves_every_check("prove_known_lengths.den");
}

#[test]
fn length_is_forgotten_when_the_list_itself_is_behind_a_pointer() {
    refuses_marked_lines(
        "len_behind_pointer",
        r#"struct Bytes {
    xs: [..]u8
}

unsafe fn wipe(p: RawMutPtr[[..]u8]) {
    p.write([..]u8{})
}

unsafe fn wipe_field(p: RawMutPtr[Bytes]) {
    p.write(Bytes{xs: [..]u8{}})
}

pub fn list(n: int) -> u8 {
    assert(n >= 0)
    mut ys := [..]u8{1, 2, 3}
    if n < ys.len {
        unsafe { wipe(RawMutPtr(ys)) }
        return ys[n] // unproved
    }
    return 0
}

pub fn field(n: int) -> u8 {
    assert(n >= 0)
    mut ys := Bytes{xs: [..]u8{1, 2, 3}}
    if n < ys.xs.len {
        unsafe { wipe_field(RawMutPtr(ys)) }
        return ys.xs[n] // unproved
    }
    return 0
}

pub fn elements(own xs: [..]u8, n: int) -> u8 {
    assert(n >= 0 && n < xs.len)
    _ := unsafe { xs.as_ptr().read() }
    return xs[n]
}
"#,
    );
}

#[test]
fn different_lengths_are_not_taken_as_equal() {
    refuses_marked_lines(
        "different_lengths",
        r#"pub fn same_start(a: string, b: string) -> bool {
    if a.len < b.len {
        return false
    }
    ab := []u8(a)
    bb := []u8(b)
    mut i := 0
    for i < ab.len {
        if ab[i] != bb[i] { // unproved
            return false
        }
        i += 1
    }
    return true
}

pub fn popped(x: int) -> int {
    mut ks := [..]int{}
    ks.push(x)
    _ := ks.pop()
    return ks[0] // unproved
}
"#,
    );
}

#[test]
fn guarded_sums_need_one_check() {
    let report = report_of("prove_sums_and_guards.den");
    assert!(
        report.contains("1 runs at runtime") && report.contains("entries += 1"),
        "{report}"
    );
}

#[test]
fn sums_past_their_guard_are_not_proved() {
    refuses_marked_lines(
        "sums_past_guard",
        r#"pub fn negative_quotient(xs: []int, acc: int, d: int) -> int {
    assert(acc >= 0 && d >= 0 && d <= 5 && xs.len > 0)
    if acc <= (xs.len - 1 - d) / 10 {
        return xs[acc * 10 + d] // unproved
    }
    return 0
}

pub fn other_factor(xs: []int, acc: int) -> int {
    assert(acc >= 0)
    if acc < xs.len / 10 {
        return xs[acc * 11] // unproved
    }
    return 0
}

pub fn one_too_many(xs: []int, acc: int) -> int {
    assert(acc >= 0)
    if acc <= xs.len / 10 {
        return xs[acc * 10] // unproved
    }
    return 0
}

pub fn changed_after(xs: []int, start: int) -> int {
    assert(start >= 0)
    mut acc := start
    if acc < xs.len / 10 {
        acc += 1
        return xs[acc * 10] // unproved
    }
    return 0
}

pub fn too_large(n: int) -> int {
    assert(n >= 0 && n <= 2147000000)
    return n + n / 4096 + n / 16384 // unproved
}

pub fn ahead(n: int, by: int) -> int {
    assert(n >= 0 && n <= 1000 && by >= 0)
    mut b := by
    for a in 0..n {
        if a > 2 {
            b += 1 // unproved
        }
    }
    return b
}
"#,
    );
}

#[test]
fn unguarded_jumps_and_loops_that_may_stall_are_refused() {
    refuses_marked_lines(
        "jumps",
        r#"pub fn short_guard(raw: []u8) -> int {
    mut i := 0
    mut run_start := 0
    for i < raw.len {
        if raw[i] == 92 {
            if raw.len - i < 5 {
                return 0
            }
            i += 6 // unproved
            run_start = i
        } else {
            i += 1
        }
    }
    return raw[run_start..i].len // unproved
}

pub fn past_the_jump(raw: []u8) -> int {
    mut i := 0
    mut run_start := 0
    for i < raw.len {
        if raw[i] == 92 {
            if raw.len - i < 6 {
                return 0
            }
            i += 6
            run_start = i + 1 // unproved
        } else {
            i += 1
        }
    }
    return raw[run_start..i].len // unproved
}

pub fn other_step(raw: []u8, a: int, b: int) -> int {
    assert(a >= 1 && a <= 3 && b >= 1 && b <= 3)
    mut i := 0
    for i < raw.len {
        if raw.len - i < a {
            return 0
        }
        i += b // unproved
    }
    return raw[0..i].len // unproved
}

pub fn stays(data: []u8) -> int {
    mut off := 0
    mut n := 0
    for data.len - off >= 4 { // unproved
        n = int(data[off + 3])
        if n > 3 {
            off += 4
        }
    }
    return n
}

pub fn grows(own xs: [..]u8) -> int {
    mut off := 0
    mut ys := own xs
    for ys.len - off >= 4 { // unproved
        off += 1
        ys.push(1)
    }
    return off
}
"#,
    );
}

/// Writing one field keeps the facts about the others; writing the field itself, or a struct
/// that holds it, does not.
#[test]
fn writing_a_field_forgets_that_field_only() {
    proves_every_check("prove_other_fields_kept.den");
    refuses_marked_lines(
        "same_field",
        r#"
struct Stack {
    items: [..]int
    depth: int
}

struct Reader {
    pos: int
    seen: [..]int
    grid: [..][..]int
    stack: Stack

    fn pop(mut self) {
        self.pos += 1 // unproved
        self.stack.depth = self.pos
    }

    pub fn callee_writes_it(mut self) -> int {
        assert(self.stack.depth > 0 && self.stack.items.len > 0)
        self.pop()
        a := self.stack.items[0]
        return 10 / self.stack.depth // unproved
    }

    pub fn direct(mut self, w: int, v: int) -> int {
        assert(self.stack.depth > 0)
        assert(w >= 0 && w < self.seen.len)
        self.seen[w] = 3
        self.stack.depth = v
        return 10 / self.stack.depth // unproved
    }

    pub fn whole_struct(mut self, own s: Stack) -> int {
        assert(self.stack.depth > 0)
        self.stack = own s
        return 10 / self.stack.depth // unproved
    }

    pub fn element(mut self, w: int) -> int {
        assert(w >= 0 && w < self.seen.len && self.seen[w] > 0)
        self.seen[0] = 0
        return 10 / self.seen[w] // unproved
    }

    pub fn row(mut self, own r: [..]int) -> int {
        assert(self.grid.len > 0 && self.grid[0].len > 0)
        self.grid[0] = own r
        return self.grid[0][0] // unproved
    }

    pub fn list_cleared(mut self) -> int {
        assert(self.stack.items.len > 0 && self.stack.depth > 0)
        self.stack.items.clear()
        a := 10 / self.stack.depth
        return a + self.stack.items[0] // unproved
    }

    pub fn whole_self(mut self, own r: Reader) -> int {
        assert(self.stack.depth > 0)
        self = own r
        return 10 / self.stack.depth // unproved
    }
}

fn stack_of(mut r: Reader) -> MutPtr[Stack] {
    return MutPtr(r.stack)
}

pub fn through_a_pointer(mut r: Reader) -> int {
    assert(r.stack.depth > 0)
    p := stack_of(mut r)
    p.depth = r.pos
    return 10 / r.stack.depth // unproved
}
"#,
    );
}
