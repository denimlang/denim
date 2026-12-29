"""Lays out `lib/targets/linux/` for build_toolchain.py: the musl and compiler-rt
sources, their generated headers, and the list of files to compile for each CPU.

`denim` compiles the listed files into the user's cache the first time it links a
Linux program, so only text ships (compiler/driver/src/rt_cache.rs).
"""

import hashlib
import io
import re
import tarfile
from pathlib import PurePosixPath

ARCHES = ("aarch64", "x86_64")

# Upstream's own `make install` would not ship these, and nothing here reads them.
MUSL_TOP = ("arch/generic/", "arch/aarch64/", "arch/x86_64/", "src/", "include/", "crt/")

# Builtins that other systems need, or that upstream leaves out by default.
BUILTINS_SKIPPED = {
    "apple_versioning.c",
    "emutls.c",
    "enable_execute_stack.c",
    "eprintf.c",
    "os_version_check.c",
}


def musl_member(name):
    """Whether a file of the musl release is kept."""
    return name in ("COPYRIGHT", "VERSION") or name.startswith(MUSL_TOP)


def builtins_member(name):
    """The path under `builtins/` of a file of the LLVM source release, if it is kept."""
    path = name.removeprefix("compiler-rt/lib/builtins/")
    if path == name:
        return None
    top = PurePosixPath(path).parts[0]
    if "/" in path and top not in ("aarch64", "x86_64", "i386", "cpu_model"):
        return None
    return path


def read_tree(archive, keep):
    """Returns {name: bytes} for the files of a source release that `keep` names."""
    files = {}
    with tarfile.open(archive, "r|*") as tar:
        for member in tar:
            if not member.isreg() or ".." in member.name.split("/"):
                continue
            name = keep(member.name.split("/", 1)[-1])
            if name:
                files[name] = tar.extractfile(member).read()
    return files


def pack(files, to):
    """Keeps the few files wanted from a huge archive, so it is unpacked only once."""
    part = to.with_name(to.name + ".part")
    with tarfile.open(part, "w") as tar:
        for name in sorted(files):
            info = tarfile.TarInfo(f"top/{name}")
            info.size = len(files[name])
            tar.addfile(info, io.BytesIO(files[name]))
    part.rename(to)


def alltypes(arch_text, common_text):
    """What musl's `tools/mkalltypes.sed` does, so that no `sed` is needed."""
    rules = (
        (r"^TYPEDEF (.*) ([^ ]*);$", "{1}", "typedef {0} {1};"),
        (r"^STRUCT +([^ ]*) (.*);$", "struct_{0}", "struct {0} {1};"),
        (r"^UNION +([^ ]*) (.*);$", "union_{0}", "union {0} {1};"),
    )
    out = []
    for line in (arch_text + common_text).splitlines():
        for pattern, guard, body in rules:
            found = re.match(pattern, line)
            if found:
                name = guard.format(*found.groups())
                line = (
                    f"#if defined(__NEED_{name}) && !defined(__DEFINED_{name})\n"
                    f"{body.format(*found.groups())}\n"
                    f"#define __DEFINED_{name}\n"
                    "#endif\n"
                )
                break
        out.append(line)
    return ("\n".join(out) + "\n").encode()


def public_headers(musl, arch):
    """The `bits/` headers of one CPU: musl's generic ones, the CPU's own over them,
    and the two it generates."""
    headers = {}
    for folder in ("arch/generic/bits/", f"arch/{arch}/bits/"):
        for name, data in musl.items():
            if name.startswith(folder) and name.endswith(".h"):
                headers[name.removeprefix(folder)] = data
    headers["alltypes.h"] = alltypes(
        musl[f"arch/{arch}/bits/alltypes.h.in"].decode(), musl["include/alltypes.h.in"].decode()
    )
    syscalls = musl[f"arch/{arch}/bits/syscall.h.in"].decode()
    names = [line.replace("__NR_", "SYS_") for line in syscalls.splitlines() if "__NR_" in line]
    headers["syscall.h"] = (syscalls + "\n".join(names) + "\n").encode()
    return headers


def musl_sources(musl, arch):
    """The files upstream's Makefile compiles into `libc.a` and the start files: every
    `.c` of `src/`, except where the CPU has its own `.c`, `.s` or `.S`."""
    generic, own = {}, {}
    for name in musl:
        parts = name.split("/")
        if parts[0] not in ("src", "crt") or not name.endswith((".c", ".s", ".S")):
            continue
        stem = parts[-1].rsplit(".", 1)[0]
        # `src/<folder>/`, the allocator one level further down, and `crt/`.
        depth = 3 if parts[:2] == ["src", "malloc"] and parts[2:3] == ["mallocng"] else 2
        if parts[0] == "crt":
            depth = 1
        if len(parts) == depth + 1 and name.endswith(".c"):
            generic[("/".join(parts[:depth]), stem)] = name
        elif len(parts) == depth + 2 and parts[depth] == arch:
            own[("/".join(parts[:depth]), stem)] = name
    chosen = {**generic, **own}
    lines = []
    for (folder, stem), name in sorted(chosen.items()):
        if folder.startswith("src/malloc/") and folder != "src/malloc/mallocng":
            continue
        if folder == "crt":
            if stem in ("crt1", "crti", "crtn"):
                lines.append(f"{stem} musl/{name}")
        else:
            lines.append(f"libc musl/{name}")
    return lines


def cmake_list(cmake, variable):
    found = re.search(rf"^set\({variable}\n(.*?)^\s*\)", cmake, re.MULTILINE | re.DOTALL)
    if not found:
        raise ValueError(f"compiler-rt's CMakeLists.txt has no {variable}")
    return [line.strip() for line in found[1].splitlines() if line.strip().endswith(".c")]


def builtins_sources(builtins, arch):
    """compiler-rt's own list of builtins for one CPU. 128-bit floats are what AArch64
    calls `long double`, and `printf` needs them."""
    cmake = builtins["CMakeLists.txt"].decode()
    names = cmake_list(cmake, "GENERIC_SOURCES") + cmake_list(cmake, "GENERIC_TF_SOURCES")
    names.append("clear_cache.c")
    if arch == "x86_64":
        names += cmake_list(cmake, "x86_80_BIT_SOURCES")
        own = ["cpu_model/x86.c", "i386/fp_mode.c"]
        own += [f"x86_64/{name}" for name in ("floatdidf.c", "floatdisf.c", "floatdixf.c")]
        own += [f"x86_64/{name}" for name in ("floatundidf.S", "floatundisf.S", "floatundixf.S")]
    else:
        own = ["aarch64/fp_mode.c"]
    replaced = {PurePosixPath(name).stem for name in own}
    names = [n for n in names if n not in BUILTINS_SKIPPED and PurePosixPath(n).stem not in replaced]
    missing = [name for name in names + own if name not in builtins]
    if missing:
        raise ValueError(f"compiler-rt has no {', '.join(missing)}")
    return [f"builtins builtins/{name}" for name in sorted(names + own)]


def builtins_files_for_toolchain(builtins):
    """Returns {path under `lib/compiler_rt/`: bytes} shared across Linux, macOS and Windows."""
    files = dict(builtins)
    for arch in ARCHES:
        names = [line.removeprefix("builtins builtins/") for line in builtins_sources(builtins, arch)]
        files[f"sources-{arch}.txt"] = ("\n".join(names) + "\n").encode()
        win_names = sorted(names + [f"{arch}/chkstk.S"])
        files[f"sources-windows-{arch}.txt"] = ("\n".join(win_names) + "\n").encode()
    return files


def files_for_toolchain(musl, builtins, own_files):
    """Returns {path under `lib/targets/linux/`: bytes}. `own_files` are Denim's."""
    version = musl["VERSION"].decode().strip()
    files = {f"musl/{name}": data for name, data in musl.items() if name != "COPYRIGHT"}
    files.update({f"denim/{name}": data for name, data in own_files.items()})
    files["generated/version.h"] = f'#define VERSION "{version}"\n'.encode()
    for arch in ARCHES:
        for name, data in public_headers(musl, arch).items():
            files[f"include/{arch}/bits/{name}"] = data
        lines = musl_sources(musl, arch) + builtins_sources(builtins, arch)
        lines.append("libc denim/execinfo.c")
        if "linux_syscalls.c" in own_files:
            lines.append("builtins denim/linux_syscalls.c")
        files[f"sources-{arch}.txt"] = ("\n".join(lines) + "\n").encode()
    return files


def digest(files):
    """Changes when any shipped file does; `denim` keys its cache by it."""
    total = hashlib.sha256()
    for name in sorted(files):
        total.update(f"{name}\0{len(files[name])}\0".encode())
        total.update(files[name])
    return total.hexdigest()
