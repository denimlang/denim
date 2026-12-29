"""Lays out `lib/targets/windows/` for build_toolchain.py: mingw-w64 `.def`/`.def.in`
files and CRT/runtime/winpthreads sources from our pinned Zig source archive, plus
our small pure-Denim entry object (`denim_entry.c`).

`denim` compiles these into the user's cache on first use (`rt_cache.rs`), so zero
prebuilt `.a`, `.lib`, or `.o` files ship in the release archive.
"""

import re

ARCHES = ("x86_64", "aarch64")

# Core DLLs needed by pure Denim programs (and C programs).
CORE_DEFS = (
    "ucrtbase",
    "kernel32",
    "ntdll",
    "bcrypt",
    "shell32",
    "advapi32",
    "user32",
)

# Extra system DLLs commonly linked by C packages on Windows.
EXTRA_DEFS = (
    "comctl32",
    "comdlg32",
    "crypt32",
    "dbghelp",
    "dwmapi",
    "gdi32",
    "imm32",
    "iphlpapi",
    "ole32",
    "oleaut32",
    "opengl32",
    "secur32",
    "setupapi",
    "shlwapi",
    "userenv",
    "version",
    "winmm",
    "ws2_32",
)

ALL_DEFS = set(CORE_DEFS + EXTRA_DEFS)

# Helper `.def.in` files `#include`d by the `.def.in` files above.
DEF_INCLUDES = {"ucrtbase-common.def.in"}

# Minimal crtbegin.c for clang/lld builds linked with -nostdlib.
CRTBEGIN_C = b"/* Placeholder crtbegin object for clang/lld Windows links. */\n"


def parse_zig_string_array(text, name):
    """Extracts a `const <name> = [_][]const u8{ ... };` array from `src/libs/mingw.zig`."""
    found = re.search(
        rf"const\s+{re.escape(name)}\s*=\s*\[_\]\[\]const\s+u8\s*\{{(.*?)\n\}};",
        text,
        re.DOTALL,
    )
    if not found:
        raise ValueError(f"mingw.zig has no {name}")
    items = []
    for raw_line in found[1].splitlines():
        line = raw_line.split("//", 1)[0].strip().rstrip(",")
        if not line:
            continue
        parts = re.findall(r'"([^"]+)"', line)
        if parts:
            items.append("/".join(parts))
    return items


def mingw_member(name):
    """Returns the path inside our cached mingw tar if `name` from Zig's archive is needed."""
    if name == "src/libs/mingw.zig":
        return "mingw.zig"
    inc_rel = name.removeprefix("lib/libc/include/any-windows-any/")
    if inc_rel != name and inc_rel.startswith(("pthread", "sched.h", "semaphore.h")):
        return f"include/{inc_rel}"
    rel = name.removeprefix("lib/libc/mingw/")
    if rel == name:
        return None
    if rel.startswith(("lib32/", "lib64/", "libarm32/")):
        return None
    if rel.startswith("lib-common/"):
        stem = rel.removeprefix("lib-common/")
        if stem in DEF_INCLUDES:
            return f"mingw/{rel}"
        for ext in (".def.in", ".def"):
            if stem.endswith(ext) and stem.removesuffix(ext) in ALL_DEFS:
                return f"mingw/{rel}"
        return None
    if rel.startswith("def-include/"):
        return f"mingw/{rel}"
    # Keep CRT/mingw32/mingwex/winpthreads sources and their private headers.
    if rel.endswith((".c", ".h", ".inl", ".S", ".s", ".inc")):
        return f"mingw/{rel}"
    return None


def def_entries(mingw_files):
    """Returns [(kind, lib_name, relative_path)] for all core and extra `.def`/`.def.in` files."""
    out = []
    for kind, names in (("def_core", CORE_DEFS), ("def_extra", EXTRA_DEFS)):
        for lib in names:
            for ext in (".def.in", ".def"):
                rel = f"lib-common/{lib}{ext}"
                if f"mingw/{rel}" in mingw_files:
                    out.append((kind, lib, f"src/{rel}"))
                    break
            else:
                raise ValueError(f"mingw sources lack .def for {lib}")
    return out


def files_for_toolchain(unpacked, denim_entry_bytes):
    """Returns {path under `lib/targets/windows/`: bytes}."""
    mingw_zig = unpacked["mingw.zig"].decode()
    generic = parse_zig_string_array(mingw_zig, "mingw32_generic_src")
    x86_src = parse_zig_string_array(mingw_zig, "mingw32_x86_src")
    arm_src = parse_zig_string_array(mingw_zig, "mingw32_arm_src")
    pthreads = parse_zig_string_array(mingw_zig, "mingw32_winpthreads_src")

    files = {
        "denim_entry.c": denim_entry_bytes,
        "crtbegin.c": CRTBEGIN_C,
    }
    for name, data in unpacked.items():
        if name.startswith("include/"):
            files[name] = data
        elif name.startswith("mingw/"):
            rel = name.removeprefix("mingw/")
            files[f"src/{rel}"] = data

    defs = def_entries(unpacked)
    for arch in ARCHES:
        lines = []
        for kind, lib, path in defs:
            lines.append(f"{kind} {lib} {path}")
        lines.append("crt2 src/crt/crtexe.c")
        lines.append("crtbegin crtbegin.c")
        arch_extra = x86_src if arch == "x86_64" else arm_src
        for src in generic + arch_extra:
            kind = "mingw32" if src.startswith("crt/") else "mingwex"
            lines.append(f"{kind} src/{src}")
        for src in pthreads:
            lines.append(f"winpthread src/{src}")
        files[f"sources-{arch}.txt"] = ("\n".join(lines) + "\n").encode()
    return files
