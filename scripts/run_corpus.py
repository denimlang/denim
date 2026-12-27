#!/usr/bin/env python3
"""Runs the programs in `tests/run` with a given `denim`, as a user would.

    python3 scripts/run_corpus.py --denim path/to/denim/denim
    python3 scripts/run_corpus.py --denim ... --release --only path --json out.json

`cargo test --test corpus` checks the emitted C with sanitizers. This checks a
packed `denim` on the machine it runs on: each program goes through `denim run`
with only the system's own folders on `PATH`, so an installed clang is not found.
A program that `denim check` refuses is counted apart, not as a failure.
"""

import argparse
import concurrent.futures
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
WINDOWS = os.name == "nt"
TRAP_EXIT_CODE = 70
KEPT = ("SystemRoot", "SystemDrive", "ComSpec", "PATHEXT", "TEMP", "TMP", "TMPDIR",
        "USERPROFILE", "LOCALAPPDATA", "APPDATA", "HOME", "NUMBER_OF_PROCESSORS",
        "PROCESSOR_ARCHITECTURE")


def bare_env():
    env = {name: os.environ[name] for name in KEPT if name in os.environ}
    if WINDOWS:
        root = os.environ["SystemRoot"]
        env["PATH"] = f"{root}\\System32;{root}"
    else:
        env["PATH"] = "/usr/bin:/bin"
    return env


def directives(source):
    lines, empty, trap, contains = [], False, None, []
    for line in source.splitlines():
        line = line.lstrip()
        if not line.startswith("//"):
            break
        if line.startswith("// expect:"):
            lines.append(line[len("// expect:"):].removeprefix(" "))
        elif line == "// expect-empty" or line.startswith("// expect-empty "):
            empty = True
        elif line.startswith("// trap:"):
            trap = line[len("// trap:"):].strip()
        elif line.startswith("// trap-contains:"):
            contains.append(line[len("// trap-contains:"):].removeprefix(" "))
    if trap is None and not lines and not empty:
        raise ValueError("no `// expect:`, `// expect-empty` or `// trap:` line")
    return "".join(f"{line}\n" for line in lines), trap, contains


def run(denim, args, cwd, limit):
    return subprocess.run([str(denim), *args], cwd=cwd, env=bare_env(), timeout=limit,
                          stdin=subprocess.DEVNULL, capture_output=True)


def text(data):
    # Kept as bytes until here, so `\r\n` where `\n` is due shows as a failure.
    return data.decode("utf-8", "backslashreplace")


def problem(expected, trap, contains, out, err, code):
    if trap is None:
        if code != 0:
            return f"exit code {code}, expected 0"
        return None if out == expected else "wrong output"
    # A compile error may name the same line, so the exit code tells the two apart.
    if code != TRAP_EXIT_CODE:
        return f"exit code {code}, expected a trap ({TRAP_EXIT_CODE})"
    missing = [part for part in (trap, *contains) if part not in err]
    return f"the trap report lacks {missing}" if missing else None


def check(denim, path, release, limit):
    result = {"name": path.name, "status": "pass"}
    try:
        expected, trap, contains = directives(path.read_text(encoding="utf-8"))
        with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as cwd:
            args = ["run", *(["--release"] if release else []), str(path)]
            done = run(denim, args, cwd, limit)
            out, err = text(done.stdout), text(done.stderr)
            why = problem(expected, trap, contains, out, err, done.returncode)
            if why is None:
                return result
            refused = run(denim, ["check", str(path)], cwd, limit).returncode != 0
        result.update(status="refused" if refused else "fail", why=why, code=done.returncode,
                      expected=expected, stdout=out[-4000:], stderr=err[-4000:])
    except subprocess.TimeoutExpired:
        result.update(status="fail", why=f"still running after {limit} s")
    except (OSError, ValueError) as error:
        result.update(status="fail", why=f"{type(error).__name__}: {error}")
    return result


def main():
    sys.stdout.reconfigure(encoding="utf-8", errors="backslashreplace")
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--denim", type=Path, required=True)
    parser.add_argument("--release", action="store_true")
    parser.add_argument("--only", default="", help="run files whose name contains this")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--timeout", type=int, default=120, help="seconds per program")
    parser.add_argument("--json", type=Path, help="write every result here")
    args = parser.parse_args()

    denim = args.denim.resolve(strict=True)
    paths = [p for p in sorted((ROOT / "tests/run").glob("*.den")) if args.only in p.name]
    if not paths:
        sys.exit("run_corpus: no program matches")
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        results = list(pool.map(lambda p: check(denim, p, args.release, args.timeout), paths))
    if args.json:
        args.json.write_text(json.dumps(results, indent=1), encoding="utf-8")

    failed = [r for r in results if r["status"] == "fail"]
    for r in failed:
        print(f"FAIL {r['name']}: {r['why']}")
        for line in (r.get("stderr") or r.get("stdout") or "").splitlines()[:6]:
            print(f"    {line[:300]}")
    refused = sum(r["status"] == "refused" for r in results)
    passed = len(results) - len(failed) - refused
    print(f"{passed} passed, {len(failed)} failed, {refused} refused by `denim check`")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
