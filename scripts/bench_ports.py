#!/usr/bin/env python3
"""Benchmark the proto ports (tests/ports/) against their original C.

For each port this builds four programs from the same inputs:

    C      the original C (jsmn.h, puff.c), compiled with clang
    proto  the proto port, through `proto build --emit-c`, compiled with clang

each at every optimisation level asked for (default -O0 and -O2). `proto build`
itself compiles with `-O2 -g`, so its binaries match the -O2 rows.

Inputs are generated deterministically: about 1 MiB of JSON for jsmn, and about
1 MiB of text compressed as raw deflate for puff. Every program reads a 4-byte
repetition count and then the input from stdin, runs the work that many times,
and prints a checksum; C and proto must print the same line.

Time per iteration is (time at R reps - time at 1 rep) / (R - 1), the median of
several runs, so process start and reading the input are not counted.

Usage:
    python3 scripts/bench_ports.py                      # all ports, -O0 and -O2
    python3 scripts/bench_ports.py --port puff --opt -O2 -O3 --runs 7
    python3 scripts/bench_ports.py --proto ~/proto/lang/target/debug/proto
"""

from __future__ import annotations

import argparse
import json
import os
import random
import shutil
import statistics
import struct
import subprocess
import sys
import time
import zlib
from pathlib import Path

LANG = Path(__file__).resolve().parent.parent
PORTS = LANG / "tests" / "ports"
CFLAGS = ["-std=c11", "-fno-strict-aliasing"]

# ---------------------------------------------------------------- inputs


def make_json(size: int, seed: int = 1) -> bytes:
    """A JSON document of about `size` bytes: an array of mixed records."""
    rng = random.Random(seed)
    words = ["alpha", "beta", "gamma", "delta", "ünïcødé", "tab\there", "quote\"d",
             "back\\slash", "line\nbreak", "ok", "proto", "jsmn"]

    def record(i: int) -> dict:
        return {
            "id": i,
            "name": " ".join(rng.choice(words) for _ in range(rng.randint(1, 4))),
            "score": round(rng.uniform(-1e6, 1e6), 3),
            "ok": rng.random() < 0.5,
            "tags": [rng.choice(words) for _ in range(rng.randint(0, 5))],
            "pos": {"x": rng.randint(-999, 999), "y": rng.randint(-999, 999)},
            "none": None,
        }

    out, i, total = [], 0, 2
    while total < size:
        text = json.dumps(record(i), ensure_ascii=True)
        out.append(text)
        total += len(text) + 2
        i += 1
    return ("[" + ", ".join(out) + "]").encode()


def make_text(size: int, seed: int = 2) -> bytes:
    """Text with repeated words (LZ77 matches) and some noise (literals)."""
    rng = random.Random(seed)
    vocab = [bytes(rng.choice(b"abcdefghijklmnopqrstuvwxyz") for _ in range(rng.randint(2, 9)))
             for _ in range(400)]
    parts, total = [], 0
    while total < size:
        if rng.random() < 0.05:
            w = bytes(rng.randrange(256) for _ in range(rng.randint(1, 12)))
        else:
            w = rng.choice(vocab) + rng.choice([b" ", b" ", b", ", b".\n"])
        parts.append(w)
        total += len(w)
    return b"".join(parts)[:size]


def make_deflate(size: int) -> tuple[bytes, int]:
    raw = make_text(size)
    c = zlib.compressobj(6, zlib.DEFLATED, -15)
    return c.compress(raw) + c.flush(), len(raw)


# ------------------------------------------------------------ programs

C_READ = r"""
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static unsigned char *read_input(size_t *len, unsigned *reps) {
    unsigned char hdr[4];
    if (fread(hdr, 1, 4, stdin) != 4) { fprintf(stderr, "no header\n"); exit(2); }
    *reps = hdr[0] | (hdr[1] << 8) | (hdr[2] << 16) | ((unsigned)hdr[3] << 24);
    size_t cap = 1 << 20, n = 0;
    unsigned char *buf = malloc(cap);
    for (;;) {
        if (n == cap) { cap *= 2; buf = realloc(buf, cap); }
        size_t got = fread(buf + n, 1, cap - n, stdin);
        if (got == 0) break;
        n += got;
    }
    *len = n;
    return buf;
}
"""

C_JSMN = C_READ + r"""
#define JSMN_PARENT_LINKS
#define JSMN_STATIC
#define JSMN_STRICT
#include "jsmn.h"

int main(void) {
    size_t len; unsigned reps;
    unsigned char *js = read_input(&len, &reps);
    jsmn_parser p;
    jsmn_init(&p);
    int ntok = jsmn_parse(&p, (const char *)js, len, NULL, 0);
    if (ntok < 0) { fprintf(stderr, "count failed %d\n", ntok); return 1; }
    jsmntok_t *toks = malloc(sizeof(jsmntok_t) * (size_t)ntok);
    long sum = 0;
    for (unsigned r = 0; r < reps; r++) {
        jsmn_init(&p);
        int n = jsmn_parse(&p, (const char *)js, len, toks, (unsigned)ntok);
        if (n < 0) { fprintf(stderr, "parse failed %d\n", n); return 1; }
        sum = (sum * 31 + n + toks[n - 1].end + toks[n / 2].parent) % 1000003;
    }
    printf("%d %ld\n", ntok, sum);
    return 0;
}
"""

C_PUFF = C_READ + r"""
#include "puff.h"

int main(void) {
    size_t len; unsigned reps;
    unsigned char *in = read_input(&len, &reps);
    unsigned long cap = OUT_LEN;
    unsigned char *out = malloc(cap);
    long sum = 0;
    for (unsigned r = 0; r < reps; r++) {
        unsigned long outlen = cap, inlen = len;
        int e = puff(out, &outlen, in, &inlen);
        if (e != 0) { fprintf(stderr, "puff failed %d\n", e); return 1; }
        sum = (sum * 31 + (long)outlen + out[outlen - 1] + out[outlen / 2]) % 1000003;
    }
    printf("%lu %ld\n", cap, sum);
    return 0;
}
"""

PK_READ = """
use std.io

fn read_input() -> [..]u8 {
    mut buf := [..]u8{}
    mut chunk := [65536]u8{}
    for {
        mut view := chunk[0..chunk.len]
        n := io.stdin().read(mut view) or {
            panic("read failed")
        }
        if n <= 0 {
            break
        }
        for i in 0..n {
            buf.push(view[i])
        }
    }
    return buf
}

fn reps_of(buf: []u8) -> int {
    if buf.len < 4 {
        panic("no header")
    }
    return int(buf[0]) + int(buf[1]) * 256 + int(buf[2]) * 65536 + int(buf[3]) * 16777216
}
"""

PK_JSMN = PK_READ + """
fn main() {
    buf := read_input()
    reps := reps_of(buf)
    js := buf[4..buf.len]
    mut p0 := Parser.new(true)
    ntok := p0.count(js) or {
        panic("count failed")
    }
    mut toks := [..]Token{}
    for _ in 0..ntok {
        toks.push(Token{ kind: None, start: -1, end: -1, size: 0, parent: -1 })
    }
    mut sum := 0
    for _ in 0..reps {
        mut p := Parser.new(true)
        mut view := toks[0..toks.len]
        n := p.parse(js, mut view) or {
            panic("parse failed")
        }
        if n == 0 {
            panic("no tokens")
        }
        sum = (sum * 31 + n + view[n - 1].end + view[n / 2].parent) % 1000003
    }
    print("{ntok} {sum}")
}
"""

PK_PUFF = PK_READ + """
fn main() {
    buf := read_input()
    reps := reps_of(buf)
    input := buf[4..buf.len]
    mut out := [..]u8{}
    for _ in 0..OUT_LEN {
        out.push(u8(0))
    }
    mut sum := 0
    for _ in 0..reps {
        mut view := out[0..out.len]
        n := puff(mut view, input) or {
            panic("puff failed")
        }
        if n == 0 {
            panic("empty output")
        }
        sum = (sum * 31 + n + int(view[n - 1]) + int(view[n / 2])) % 1000003
    }
    print("{out.len} {sum}")
}
"""

# ---------------------------------------------------------------- build


def run(cmd: list[str], **kw) -> subprocess.CompletedProcess:
    return subprocess.run(cmd, capture_output=True, text=True, **kw)


def die(msg: str) -> None:
    print(f"bench_ports: {msg}", file=sys.stderr)
    sys.exit(1)


def find_proto(arg: str | None) -> str:
    if arg:
        return str(Path(arg).expanduser())
    for build in ("release", "debug"):
        p = LANG / "target" / build / "proto"
        if p.exists():
            return str(p)
    found = shutil.which("proto")
    if not found:
        die("no proto compiler found; run `cargo build --release` in ~/proto/lang or pass --proto")
    return found


def build_c(src: str, include: Path, out: Path, opt: str) -> None:
    c = out.with_suffix(".c")
    c.write_text(src)
    extra = [str(include / "puff.c")] if (include / "puff.c").exists() else []
    # puff.c has a fast decode (several bits per step) and, under SLOW, the bit-by-bit
    # decode the proto port implements; build the same algorithm on both sides.
    same_algo = ["-DSLOW"] if extra else []
    r = run(["clang", *CFLAGS, *same_algo, opt, f"-I{include}", str(c), *extra, "-o", str(out)])
    if r.returncode:
        die(f"clang failed on {c}:\n{r.stderr}")


def emit_proto_c(proto: str, port_file: Path, main_src: str, work: Path, name: str) -> tuple[Path, str]:
    pkg = work / f"{name}_pkg"
    shutil.rmtree(pkg, ignore_errors=True)
    pkg.mkdir(parents=True)
    (pkg / "package.toml").write_text(f'[package]\nname = "{name}_bench"\nversion = "0.1.0"\n')
    shutil.copy(port_file, pkg / port_file.name)
    (pkg / "main.pk").write_text(main_src)
    c = work / f"{name}_proto.c"
    r = run([proto, "build", str(pkg), "--emit-c", str(c), "-o", str(work / f"{name}_proto_build")])
    if r.returncode:
        die(f"proto build failed for {name}:\n{r.stdout}{r.stderr}")
    summary = next((ln for ln in (r.stdout + r.stderr).splitlines() if ln.startswith("built")), "")
    return c, summary.strip()


def build_proto(c: Path, out: Path, opt: str) -> None:
    r = run(["clang", *CFLAGS, opt, str(c), "-o", str(out)])
    if r.returncode:
        die(f"clang failed on proto output {c}:\n{r.stderr}")


# ---------------------------------------------------------------- timing


def feed(data: bytes, reps: int) -> bytes:
    return struct.pack("<I", reps) + data


def time_once(binary: Path, stdin: bytes) -> tuple[float, str]:
    t0 = time.perf_counter()
    r = subprocess.run([str(binary)], input=stdin, capture_output=True)
    dt = time.perf_counter() - t0
    if r.returncode:
        die(f"{binary.name} failed ({r.returncode}):\n{r.stderr.decode(errors='replace')}")
    return dt, r.stdout.decode().strip()


def per_iter(binary: Path, data: bytes, reps: int, runs: int) -> tuple[float, str]:
    one = statistics.median(time_once(binary, feed(data, 1))[0] for _ in range(runs))
    times, out = [], ""
    for _ in range(runs):
        dt, out = time_once(binary, feed(data, reps))
        times.append(dt)
    return max(statistics.median(times) - one, 0.0) / (reps - 1), out


def calibrate(binary: Path, data: bytes, target: float) -> int:
    """Pick reps so the work itself (not start-up) takes about `target` seconds."""
    base = statistics.median(time_once(binary, feed(data, 1))[0] for _ in range(3))
    reps = 4
    while True:
        dt = time_once(binary, feed(data, reps))[0] - base
        if dt >= target / 8 or reps >= 1 << 22:
            return max(2, int(reps * target / max(dt, 1e-6)))
        reps *= 4


# ---------------------------------------------------------------- main


def bench_port(name: str, args, proto: str, work: Path) -> None:
    src = PORTS / name
    if name == "jsmn":
        data = make_json(args.size)
        c_src, pk_src, port_file = C_JSMN, PK_JSMN, src / "jsmn.pk"
        what = f"{len(data):,} bytes of JSON"
    else:
        data, out_len = make_deflate(args.size)
        c_src = C_PUFF.replace("OUT_LEN", str(out_len))
        pk_src = PK_PUFF.replace("OUT_LEN", str(out_len))
        port_file = src / "puff.pk"
        what = f"{len(data):,} deflate bytes -> {out_len:,} bytes"

    proto_c, summary = emit_proto_c(proto, port_file, pk_src, work, name)
    bins = {}
    for opt in args.opt:
        tag = opt.lstrip("-")
        bins[("C", opt)] = work / f"{name}_c_{tag}"
        build_c(c_src, src, bins[("C", opt)], opt)
        bins[("proto", opt)] = work / f"{name}_proto_{tag}"
        build_proto(proto_c, bins[("proto", opt)], opt)

    fastest = bins[("C", args.opt[-1])]
    reps = args.reps or calibrate(fastest, data, args.target)

    print(f"\n{name}: {what}, {reps} reps, median of {args.runs} runs")
    print(f"  proto: {summary or '(no build summary)'}")
    print(f"  {'program':<14}{'per iteration':>15}{'MB/s':>10}{'vs C':>9}")
    results, outputs = {}, {}
    for (lang, opt), binary in bins.items():
        t, out = per_iter(binary, data, reps, args.runs)
        results[(lang, opt)], outputs[(lang, opt)] = t, out
    for opt in args.opt:
        base = results[("C", opt)]
        for lang in ("C", "proto"):
            t = results[(lang, opt)]
            mbs = len(data) / t / 1e6 if t else float("inf")
            ratio = f"{t / base:.2f}x" if base else "-"
            print(f"  {lang + ' ' + opt:<14}{t * 1e3:>12.3f} ms{mbs:>10.1f}{ratio:>9}")
    if len(set(outputs.values())) != 1:
        for k, v in outputs.items():
            print(f"  output {k[0]} {k[1]}: {v}")
        die(f"{name}: C and proto outputs differ")
    print(f"  outputs match: {next(iter(outputs.values()))}")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--port", choices=["jsmn", "puff"], action="append",
                    help="port to run (repeatable; default: all)")
    ap.add_argument("--opt", nargs="+", default=["-O0", "-O2"], help="clang -O levels (default: -O0 -O2)")
    ap.add_argument("--proto", help="proto compiler (default: target/release, then target/debug, then PATH)")
    ap.add_argument("--size", type=int, default=1 << 20, help="input size in bytes (default: 1 MiB)")
    ap.add_argument("--reps", type=int, help="repetitions per run (default: calibrated)")
    ap.add_argument("--target", type=float, default=0.5,
                    help="seconds the fastest program should run when calibrating (default: 0.5)")
    ap.add_argument("--runs", type=int, default=5, help="runs per program; the median is used (default: 5)")
    ap.add_argument("--work", default=str(LANG / "target" / "bench-ports"), help="build directory")
    args = ap.parse_args()
    if not shutil.which("clang"):
        die("clang not found")

    proto = find_proto(args.proto)
    work = Path(args.work)
    work.mkdir(parents=True, exist_ok=True)
    print(f"proto compiler: {proto}")
    print(f"clang flags: {' '.join(CFLAGS)} <opt>   (proto build uses -O2 -g)")
    for name in args.port or ["jsmn", "puff"]:
        bench_port(name, args, proto, work)


if __name__ == "__main__":
    main()
