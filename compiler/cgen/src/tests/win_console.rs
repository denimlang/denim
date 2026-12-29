//! `runtime/win_console.h` run on this machine, over stand-ins for the Win32 calls.

use std::fs;
use std::process::Command;

use super::{CgenTestDir, clang_available};

/// A `windows.h` with only what `win_console.h` uses. Handle 1 is standard output and 2
/// standard error; both are consoles unless `is_console` is 0.
const FAKE_WINDOWS_H: &str = r"
#define DENIM_FAKE_WINDOWS_H 1
#include <stdint.h>
#include <string.h>
typedef void *HANDLE;
typedef unsigned long DWORD;
typedef int BOOL;
typedef unsigned short WCHAR;
#define STD_OUTPUT_HANDLE ((DWORD)-11)
#define STD_ERROR_HANDLE ((DWORD)-12)

static int is_console = 1;
static WCHAR shown[4096];
static DWORD shown_len = 0;
static unsigned char written[4096];
static DWORD written_len = 0;

static inline HANDLE GetStdHandle(DWORD which) {
    return (HANDLE)(uintptr_t)(which == STD_ERROR_HANDLE ? 2 : 1);
}
static inline BOOL GetConsoleMode(HANDLE h, DWORD *mode) {
    (void)h;
    *mode = 0;
    return is_console;
}
/* Takes a few units at a time, as a console may. */
static inline BOOL WriteConsoleW(HANDLE h, const WCHAR *units, DWORD n, DWORD *now, void *reserved) {
    (void)h;
    (void)reserved;
    *now = n < 3 ? n : 3;
    memcpy(shown + shown_len, units, *now * sizeof(WCHAR));
    shown_len += *now;
    return 1;
}
static inline BOOL WriteFile(HANDLE h, const void *data, DWORD n, DWORD *wrote, void *overlapped) {
    (void)h;
    (void)overlapped;
    memcpy(written + written_len, data, n);
    written_len += n;
    *wrote = n;
    return 1;
}
";

const PROGRAM: &str = r#"
#include "windows.h"
#include "win_console.h"
#include <stdio.h>
#include <stdlib.h>

static int failures = 0;

static void expect(const char *what, const WCHAR *units, DWORD n) {
    if (shown_len != n || memcmp(shown, units, n * sizeof(WCHAR)) != 0) {
        printf("%s:", what);
        for (DWORD i = 0; i < shown_len; i++) { printf(" %04x", (unsigned)shown[i]); }
        printf("\n");
        failures++;
    }
    shown_len = 0;
}

static void put(const char *bytes, DWORD n) {
    DWORD wrote = 0;
    if (!dwin_write(GetStdHandle(STD_OUTPUT_HANDLE), bytes, n, &wrote) || wrote != n) {
        printf("write failed\n");
        failures++;
    }
}

/* Runs after `denim_rt_console_end`, since it is registered first. */
static void after_end(void) {
    const WCHAR broken[] = {0xFFFD};
    expect("unfinished at exit", broken, 1);
    printf("%s\n", failures == 0 ? "ok" : "bad");
}

int main(void) {
    if (atexit(after_end) != 0) { return 1; }

    /* One, two, three and four bytes, cut at every place and then byte by byte. */
    const char *text = "a\xC3\xA9\xE0\xA4\xB9\xF0\x9F\x8E\x89z";
    const WCHAR units[] = {'a', 0x00E9, 0x0939, 0xD83C, 0xDF89, 'z'};
    DWORD len = (DWORD)strlen(text);
    for (DWORD cut = 0; cut <= len; cut++) {
        put(text, cut);
        put(text + cut, len - cut);
        expect("split", units, 6);
    }
    for (DWORD i = 0; i < len; i++) { put(text + i, 1); }
    expect("byte by byte", units, 6);

    /* What is not UTF-8 shows as U+FFFD and the rest still comes out. */
    const WCHAR lone[] = {'a', 0xFFFD, 'b'};
    put("a\xFF" "b", 3);
    expect("stray byte", lone, 3);
    put("a\x80" "b", 3);
    expect("stray continuation", lone, 3);
    put("a\xE2\x82" "b", 4);
    expect("cut off", lone, 3);
    const WCHAR two[] = {0xFFFD, 0xFFFD};
    put("\xC0\xAF", 2);
    expect("overlong", two, 2);
    const WCHAR three[] = {0xFFFD, 0xFFFD, 0xFFFD};
    put("\xED\xA0\x80", 3);
    expect("surrogate", three, 3);
    const WCHAR restart[] = {0xFFFD, 0x00E9};
    put("\xE2\xC3\xA9", 3);
    expect("a character right after a broken one", restart, 2);

    /* Longer than the buffer, with surrogate pairs across its end. */
    static char many[1201];
    static WCHAR many_units[601];
    many[0] = 'x';
    many_units[0] = 'x';
    for (int i = 0; i < 300; i++) {
        memcpy(many + 1 + 4 * i, "\xF0\x9F\x8E\x89", 4);
        many_units[1 + 2 * i] = 0xD83C;
        many_units[2 + 2 * i] = 0xDF89;
    }
    put(many, 1201);
    expect("long", many_units, 601);

    /* A file or a pipe gets the bytes as they are. */
    is_console = 0;
    put("a\n\xC3\xFF", 4);
    if (written_len != 4 || memcmp(written, "a\n\xC3\xFF", 4) != 0 || shown_len != 0) {
        printf("file bytes changed\n");
        failures++;
    }
    is_console = 1;

    put("\xF0\x9F", 2);
    expect("held back", units, 0);
    return 0;
}
"#;

#[test]
fn windows_console_output_is_utf16_and_files_get_bytes() {
    if !clang_available() {
        eprintln!("skipping the Windows console test: clang not found");
        return;
    }
    let dir = CgenTestDir::new("win_console");
    fs::write(dir.path.join("windows.h"), FAKE_WINDOWS_H).expect("write windows.h");
    fs::write(dir.path.join("main.c"), PROGRAM).expect("write main.c");
    let binary = dir.path.join("prog");
    let compile = Command::new("clang")
        .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic"])
        .args(["-Wconversion", "-fsanitize=undefined,address"])
        .arg("-I")
        .arg(&dir.path)
        .arg("-I")
        .arg(concat!(env!("CARGO_MANIFEST_DIR"), "/runtime"))
        .arg(dir.path.join("main.c"))
        .arg("-o")
        .arg(&binary)
        .output()
        .expect("run clang");
    assert!(
        compile.status.success(),
        "clang failed:\n{}",
        String::from_utf8_lossy(&compile.stderr)
    );
    let run = Command::new(&binary).output().expect("run binary");
    assert!(run.status.success(), "{run:?}");
    assert_eq!(String::from_utf8_lossy(&run.stdout), "ok\n");
}

/// `std.io`'s shim file starts with the header's own text, and may call none of it.
#[test]
fn windows_console_code_left_uncalled_compiles() {
    if !clang_available() {
        eprintln!("skipping the Windows console test: clang not found");
        return;
    }
    let dir = CgenTestDir::new("win_console_uncalled");
    fs::write(dir.path.join("windows.h"), FAKE_WINDOWS_H).expect("write windows.h");
    let header = include_str!("../../runtime/win_console.h");
    let source = format!("#include \"windows.h\"\n{header}\nint main(void) {{ return 0; }}\n");
    fs::write(dir.path.join("main.c"), source).expect("write main.c");
    let compile = Command::new("clang")
        .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic"])
        .args(["-Wconversion", "-fsyntax-only", "-I"])
        .arg(&dir.path)
        .arg(dir.path.join("main.c"))
        .output()
        .expect("run clang");
    assert!(
        compile.status.success(),
        "clang failed:\n{}",
        String::from_utf8_lossy(&compile.stderr)
    );
}
