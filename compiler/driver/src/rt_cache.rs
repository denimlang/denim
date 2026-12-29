//! On-demand target runtimes and import libraries of the bundled toolchain.
//!
//! No prebuilt `.a`, `.lib`, or `.o` ships in the release archive. On the first
//! build for `(denim_version, toolchain_stamp, target, build_mode)`, each target
//! builds its runtime into `<user_cache>/denim/rt/<key>/` via a per-process
//! staging folder and atomic rename, then reuses it on subsequent builds.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;
use std::time::UNIX_EPOCH;

use crate::BuildMode;
use crate::run_cache::{self, fnv1a_128_hex};

/// Monotonic counter so even two threads in the same process never share a staging dir.
static STAGING_SEQ: AtomicUsize = AtomicUsize::new(0);

/// Sentinel file written as the last step before renaming a staging dir into place.
const READY_FILE: &str = ".ready";

/// What musl is compiled with: the flags of its own Makefile.
const MUSL_FLAGS: &[&str] = &[
    "-std=c99",
    "-nostdinc",
    "-ffreestanding",
    "-fno-builtin",
    "-fexcess-precision=standard",
    "-frounding-math",
    "-Os",
    "-D_XOPEN_SOURCE=700",
];

/// Both Linux libraries keep frame pointers, so that a crash report can walk through them.
const COMMON_FLAGS: &[&str] = &[
    "-fno-omit-frame-pointer",
    "-fno-stack-protector",
    "-ffunction-sections",
    "-fdata-sections",
    "-fno-pie",
    "-w",
];

/// musl ships these as parts of `libc.a`, and C packages still ask for them by name.
const EMPTY_LIBS: &[&str] = &[
    "libm.a",
    "libpthread.a",
    "libdl.a",
    "librt.a",
    "libutil.a",
    "libresolv.a",
    "libcrypt.a",
    "libxnet.a",
];

/// Computes the cache directory key from `(denim_version, toolchain_stamp, target, build_mode)`.
fn cache_key(root: &Path, cc: &Path, target: &str, mode: BuildMode, extra: &[&[u8]]) -> String {
    let made_from = fs::read_to_string(root.join("toolchain.txt")).unwrap_or_default();
    let cc_stamp = file_stamp(cc);
    let mut chunks: Vec<&[u8]> = vec![
        env!("CARGO_PKG_VERSION").as_bytes(),
        made_from.as_bytes(),
        cc_stamp.as_bytes(),
        target.as_bytes(),
        mode.dir_name().as_bytes(),
    ];
    chunks.extend_from_slice(extra);
    fnv1a_128_hex(&chunks)
}

fn file_stamp(path: &Path) -> String {
    let Ok(meta) = fs::metadata(path) else {
        return String::new();
    };
    let len = meta.len();
    let mtime = meta
        .modified()
        .ok()
        .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
        .map_or(0, |d| d.as_nanos());
    format!("{len}:{mtime}")
}

/// Ensures `built` is populated via a private staging folder and atomic rename.
/// Two concurrent builds targeting the same cold key never corrupt each other.
fn ensure_cached_dir(
    built: &Path,
    on_cold: impl FnOnce(),
    build_into: impl FnOnce(&Path) -> Result<(), String>,
) -> Result<(), String> {
    if is_ready(built) {
        return Ok(());
    }
    on_cold();
    let seq = STAGING_SEQ.fetch_add(1, Ordering::Relaxed);
    let staging = built.with_extension(format!("tmp-{}-{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&staging);
    let made = build_into(&staging)
        .and_then(|()| {
            fs::write(staging.join(READY_FILE), b"ok\n")
                .map_err(|e| format!("cannot finalize the runtime cache: {e}"))
        })
        .and_then(|()| {
            fs::rename(&staging, built)
                .or_else(|e| {
                    // Another process or thread finished first.
                    if is_ready(built) { Ok(()) } else { Err(e) }
                })
                .map_err(|e| format!("cannot store the runtime: {e}"))
        });
    let _ = fs::remove_dir_all(&staging);
    made
}

fn is_ready(dir: &Path) -> bool {
    dir.join(READY_FILE).is_file()
}

/// One CPU's Linux runtime: the sources that ship and the folder they are built into.
#[derive(Debug)]
pub(crate) struct LinuxRuntime {
    /// `lib/targets/linux` of the bundled toolchain.
    sources: PathBuf,
    /// `lib/compiler_rt` of the bundled toolchain (shared across OSes).
    compiler_rt: PathBuf,
    /// Where the objects and libraries are.
    built: PathBuf,
    arch: &'static str,
}

impl LinuxRuntime {
    /// The runtime for `arch`, built now if the cache does not have it. `root` is the
    /// folder of the bundled toolchain and `cc` and `ar` are its programs.
    pub(crate) fn ensure(
        root: &Path,
        cc: &Path,
        ar: &Path,
        arch: &'static str,
        mode: BuildMode,
    ) -> Result<Self, String> {
        let sources = root.join("lib/targets/linux");
        let list = sources.join(format!("sources-{arch}.txt"));
        let list = fs::read_to_string(&list).map_err(|_| {
            format!(
                "the bundled Linux runtime is missing: there is no `{}`",
                list.display()
            )
        })?;
        let compiler_rt = root.join("lib/compiler_rt");
        let key = cache_key(
            root,
            cc,
            &format!("linux-{arch}"),
            mode,
            &[
                MUSL_FLAGS.concat().as_bytes(),
                COMMON_FLAGS.concat().as_bytes(),
            ],
        );
        let cache = run_cache::runtime_cache_dir()
            .map_err(|e| format!("cannot make the runtime cache folder: {e}"))?;
        let runtime = Self {
            sources,
            compiler_rt,
            built: cache.join(key),
            arch,
        };
        ensure_cached_dir(
            &runtime.built,
            || eprintln!("denim: building the C runtime for {arch} Linux (first build only)"),
            |staging| runtime.build_into(cc, ar, &list, staging),
        )?;
        Ok(runtime)
    }

    fn build_into(&self, cc: &Path, ar: &Path, list: &str, out: &Path) -> Result<(), String> {
        fs::create_dir_all(out.join("o")).map_err(|e| format!("cannot write the runtime: {e}"))?;
        // (what the object is for, the source file, the object's name)
        let units: Vec<(&str, &str, String)> = list
            .lines()
            .filter_map(|line| line.split_once(' '))
            .enumerate()
            .map(|(i, (kind, path))| {
                let object = match kind {
                    "libc" | "builtins" => format!("o/{i}.o"),
                    start_file => format!("{start_file}.o"),
                };
                (kind, path, object)
            })
            .collect();
        self.compile_all(cc, &units, out)?;
        for (kind, library) in [("libc", "libc.a"), ("builtins", "libbuiltins.a")] {
            let mut command = Command::new(ar);
            // Run in the folder, so that the names stay short: Windows limits a command.
            command.current_dir(out).arg("rcsD").arg(library);
            command.args(units.iter().filter(|u| u.0 == kind).map(|u| &u.2));
            run("Linux C runtime", command)?;
        }
        for library in EMPTY_LIBS {
            let mut command = Command::new(ar);
            command.current_dir(out).arg("rcsD").arg(library);
            run("Linux C runtime", command)?;
        }
        let _ = fs::remove_dir_all(out.join("o"));
        Ok(())
    }

    fn compile_all(
        &self,
        cc: &Path,
        units: &[(&str, &str, String)],
        out: &Path,
    ) -> Result<(), String> {
        let next = AtomicUsize::new(0);
        let jobs = thread::available_parallelism().map_or(1, std::num::NonZeroUsize::get);
        thread::scope(|scope| {
            let workers: Vec<_> = (0..jobs)
                .map(|_| {
                    scope.spawn(|| {
                        while let Some((kind, source, object)) =
                            units.get(next.fetch_add(1, Ordering::Relaxed))
                        {
                            run(
                                "Linux C runtime",
                                self.compile_command(cc, kind, source, &out.join(object)),
                            )?;
                        }
                        Ok(())
                    })
                })
                .collect();
            workers.into_iter().try_for_each(|worker| {
                worker
                    .join()
                    .unwrap_or_else(|_| Err("a runtime build thread failed".to_string()))
            })
        })
    }

    fn compile_command(&self, cc: &Path, kind: &str, source: &str, object: &Path) -> Command {
        let mut command = hermetic_command(cc.as_os_str());
        command.args(self.target_flags()).args(COMMON_FLAGS);
        let source_path = if let Some(rel) = source.strip_prefix("builtins/") {
            if self.compiler_rt.join(rel).is_file() {
                self.compiler_rt.join(rel)
            } else {
                self.sources.join(source)
            }
        } else {
            self.sources.join(source)
        };
        if kind == "builtins" {
            command.args(["-std=c11", "-O2", "-fno-builtin"]);
            command.args(self.include_flags());
            let builtins_inc = if self.compiler_rt.is_dir() {
                self.compiler_rt.clone()
            } else {
                self.sources.join("builtins")
            };
            command.arg("-I").arg(builtins_inc);
        } else {
            command.args(MUSL_FLAGS);
            if kind != "libc" {
                command.arg("-DCRT");
            }
            let musl = self.sources.join("musl");
            let folders = [
                musl.join(format!("arch/{}", self.arch)),
                musl.join("arch/generic"),
                self.sources.join("generated"),
                musl.join("src/include"),
                musl.join("src/internal"),
                self.sources.join(format!("include/{}", self.arch)),
                musl.join("include"),
                self.sources.join("denim"),
            ];
            for folder in folders {
                command.arg("-I").arg(folder);
            }
        }
        command.arg("-c").arg(source_path).arg("-o").arg(object);
        command
    }

    /// The target, for every compile and link.
    fn target_flags(&self) -> Vec<String> {
        let mut flags = vec![format!("--target={}-unknown-linux-musl", self.arch)];
        // Otherwise AArch64 atomics call helpers that only a configured compiler-rt has.
        if self.arch == "aarch64" {
            flags.push("-mno-outline-atomics".to_string());
        }
        flags
    }

    /// The headers a program sees: musl's, and clang's own. None of the machine's.
    fn include_flags(&self) -> Vec<String> {
        let mut flags = vec!["-nostdlibinc".to_string()];
        for folder in [
            format!("include/{}", self.arch),
            "musl/include".to_string(),
            "denim".to_string(),
        ] {
            flags.push("-isystem".to_string());
            flags.push(self.sources.join(folder).display().to_string());
        }
        flags
    }

    /// What compiling Denim's own freestanding C needs: no musl or host headers.
    pub(crate) fn compile_denim_args(&self) -> Vec<String> {
        let mut args = self.target_flags();
        args.push("-nostdlibinc".to_string());
        // A crash report follows frame pointers, and programs are linked at a fixed
        // address. A command that only links has no use for the headers.
        args.extend(
            [
                "-DDENIM_LINUX_SYSCALLS=1",
                "-fno-omit-frame-pointer",
                "-fno-pie",
                "-Qunused-arguments",
            ]
            .map(String::from),
        );
        args
    }

    /// What compiling user C packages and std shims needs: bundled musl headers, never host.
    pub(crate) fn compile_c_args(&self) -> Vec<String> {
        let mut args = self.target_flags();
        args.extend(self.include_flags());
        args.extend(
            ["-fno-omit-frame-pointer", "-fno-pie", "-Qunused-arguments"].map(String::from),
        );
        args
    }

    /// What a link needs before the program's objects.
    pub(crate) fn link_start(&self) -> Vec<String> {
        let mut args: Vec<String> = ["-nostdlib", "-static", "-no-pie"].map(String::from).into();
        args.push(format!("-L{}", self.built.display()));
        args.push(self.file("crt1.o"));
        args.push(self.file("crti.o"));
        args
    }

    /// What a link needs after them and after the libraries they ask for.
    pub(crate) fn link_end(&self) -> Vec<String> {
        ["libc.a", "libbuiltins.a", "crtn.o"]
            .map(|name| self.file(name))
            .into()
    }

    fn file(&self, name: &str) -> String {
        self.built.join(name).display().to_string()
    }
}

/// One CPU's macOS runtime: our own `libSystem.tbd` for pure Denim, Zig's headers
/// and `.tbd` for C code, and `compiler-rt` builtins compiled on first use.
#[derive(Debug)]
pub(crate) struct MacOsRuntime {
    /// `lib/targets/macos` of the bundled toolchain.
    sources: PathBuf,
    /// `lib/compiler_rt` of the bundled toolchain.
    compiler_rt: PathBuf,
    /// `<root>/lib/clang/<ver>` resource dir for freestanding headers.
    resource_dir: Option<PathBuf>,
    /// Where `libbuiltins.a` is built.
    built: PathBuf,
    arch: &'static str,
}

impl MacOsRuntime {
    pub(crate) fn ensure(
        root: &Path,
        cc: &Path,
        ar: &Path,
        resource_dir: Option<PathBuf>,
        arch: &'static str,
        mode: BuildMode,
    ) -> Result<Self, String> {
        let sources = root.join("lib/targets/macos");
        let pure_tbd = sources.join("libSystem.tbd");
        if !pure_tbd.is_file() {
            return Err(format!(
                "the bundled macOS runtime is missing: there is no `{}`",
                pure_tbd.display()
            ));
        }
        let compiler_rt = root.join("lib/compiler_rt");
        let list_path = compiler_rt.join(format!("sources-{arch}.txt"));
        let list = fs::read_to_string(&list_path).map_err(|_| {
            format!(
                "the bundled compiler-rt sources are missing: there is no `{}`",
                list_path.display()
            )
        })?;
        let key = cache_key(root, cc, &format!("macos-{arch}"), mode, &[]);
        let cache = run_cache::runtime_cache_dir()
            .map_err(|e| format!("cannot make the runtime cache folder: {e}"))?;
        let runtime = Self {
            sources,
            compiler_rt,
            resource_dir,
            built: cache.join(key),
            arch,
        };
        ensure_cached_dir(
            &runtime.built,
            || eprintln!("denim: building compiler-rt for {arch} macOS (first build only)"),
            |staging| runtime.build_into(cc, ar, &list, staging),
        )?;
        Ok(runtime)
    }

    fn triple(&self) -> &'static str {
        if self.arch == "aarch64" {
            "arm64-apple-macos11"
        } else {
            "x86_64-apple-macos11"
        }
    }

    fn build_into(&self, cc: &Path, ar: &Path, list: &str, out: &Path) -> Result<(), String> {
        fs::create_dir_all(out.join("o")).map_err(|e| format!("cannot write the runtime: {e}"))?;
        let units: Vec<(&str, String)> = list
            .lines()
            .map(str::trim)
            .filter(|line| !line.is_empty())
            .enumerate()
            .map(|(i, path)| (path, format!("o/{i}.o")))
            .collect();
        let next = AtomicUsize::new(0);
        let jobs = thread::available_parallelism().map_or(1, std::num::NonZeroUsize::get);
        thread::scope(|scope| {
            let workers: Vec<_> = (0..jobs)
                .map(|_| {
                    scope.spawn(|| {
                        while let Some((source, object)) =
                            units.get(next.fetch_add(1, Ordering::Relaxed))
                        {
                            run(
                                "macOS compiler-rt",
                                self.compile_builtin(cc, source, &out.join(object)),
                            )?;
                        }
                        Ok(())
                    })
                })
                .collect();
            workers.into_iter().try_for_each(|worker| {
                worker
                    .join()
                    .unwrap_or_else(|_| Err("a runtime build thread failed".to_string()))
            })
        })?;
        let mut command = Command::new(ar);
        command.current_dir(out).arg("rcsD").arg("libbuiltins.a");
        command.args(units.iter().map(|u| &u.1));
        run("macOS compiler-rt", command)?;
        let _ = fs::remove_dir_all(out.join("o"));
        Ok(())
    }

    fn compile_builtin(&self, cc: &Path, source: &str, object: &Path) -> Command {
        let mut command = hermetic_command(cc.as_os_str());
        command.arg(format!("--target={}", self.triple()));
        if let Some(res) = &self.resource_dir {
            command.arg("-resource-dir").arg(res);
        }
        command.args([
            "-std=c11",
            "-O2",
            "-fno-builtin",
            "-fno-omit-frame-pointer",
            "-fno-stack-protector",
            "-nostdlibinc",
            "-w",
        ]);
        if self.arch == "aarch64" {
            command.arg("-mno-outline-atomics");
        }
        let c_inc = self.sources.join("include");
        if c_inc.is_dir() {
            command.arg("-isystem").arg(c_inc);
        }
        command
            .arg("-I")
            .arg(&self.compiler_rt)
            .arg("-c")
            .arg(self.compiler_rt.join(source))
            .arg("-o")
            .arg(object);
        command
    }

    pub(crate) fn compile_denim_args(&self) -> Vec<String> {
        vec![
            format!("--target={}", self.triple()),
            "-nostdlibinc".to_string(),
        ]
    }

    pub(crate) fn compile_c_args(&self) -> Result<Vec<String>, String> {
        let inc = self.sources.join("include");
        if !inc.is_dir() {
            return Err(format!(
                "the bundled macOS C headers are missing: there is no `{}`",
                inc.display()
            ));
        }
        Ok(vec![
            format!("--target={}", self.triple()),
            "-nostdlibinc".to_string(),
            "-isystem".to_string(),
            inc.display().to_string(),
        ])
    }

    pub(crate) fn link_start(&self, has_c: bool) -> Vec<String> {
        let sdk_ver = if has_c { "26.3" } else { "11.0" };
        vec![
            format!("--target={}", self.triple()),
            "-nostdlib".to_string(),
            format!("-Wl,-platform_version,macos,11.0,{sdk_ver}"),
        ]
    }

    pub(crate) fn link_end(&self, has_c: bool) -> Result<Vec<String>, String> {
        let tbd = if has_c {
            self.sources.join("c/libSystem.tbd")
        } else {
            self.sources.join("libSystem.tbd")
        };
        if !tbd.is_file() {
            return Err(format!(
                "the bundled macOS stub is missing: there is no `{}`",
                tbd.display()
            ));
        }
        Ok(vec![
            tbd.display().to_string(),
            self.built.join("libbuiltins.a").display().to_string(),
        ])
    }
}

/// The variables that make clang or lld look in folders of the machine's own.
const HOST_SEARCH_VARIABLES: &[&str] = &[
    "CPATH",
    "C_INCLUDE_PATH",
    "LIBRARY_PATH",
    "COMPILER_PATH",
    "GCC_EXEC_PREFIX",
    "CCC_OVERRIDE_OPTIONS",
];

/// A command for a bundled tool, which the machine's search variables do not reach.
pub(crate) fn hermetic_command(program: &std::ffi::OsStr) -> Command {
    let mut command = Command::new(program);
    for variable in HOST_SEARCH_VARIABLES {
        command.env_remove(variable);
    }
    command
}

fn run(label: &str, mut command: Command) -> Result<(), String> {
    let program = PathBuf::from(command.get_program());
    let output = command
        .output()
        .map_err(|e| format!("cannot start `{}`: {e}", program.display()))?;
    if output.status.success() {
        return Ok(());
    }
    let args: Vec<_> = command.get_args().map(|a| a.to_string_lossy()).collect();
    let errors = String::from_utf8_lossy(&output.stderr);
    let first: Vec<&str> = errors.lines().take(10).collect();
    Err(format!(
        "building the {label} failed:\n{} {}\n{}",
        program.display(),
        args.join(" "),
        first.join("\n")
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::{Arc, Barrier};

    #[test]
    fn concurrent_cold_cache_builds_do_not_race_or_corrupt() {
        let dir = std::env::temp_dir().join(format!("denim-rt-race-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let target = dir.join("entry");
        let barrier = Arc::new(Barrier::new(2));

        let mut handles = Vec::new();
        for id in 0..2 {
            let b = Arc::clone(&barrier);
            let t = target.clone();
            handles.push(thread::spawn(move || {
                b.wait();
                ensure_cached_dir(
                    &t,
                    || {},
                    |staging| {
                        fs::create_dir_all(staging).map_err(|e| e.to_string())?;
                        fs::write(staging.join("libbuiltins.a"), format!("built-by-{id}"))
                            .map_err(|e| e.to_string())?;
                        Ok(())
                    },
                )
            }));
        }
        for h in handles {
            h.join().unwrap().unwrap();
        }
        assert!(is_ready(&target));
        let data = fs::read_to_string(target.join("libbuiltins.a")).unwrap();
        assert!(data == "built-by-0" || data == "built-by-1", "{data}");
        let leftover: Vec<_> = fs::read_dir(&dir)
            .unwrap()
            .filter_map(Result::ok)
            .filter(|e| e.file_name().to_string_lossy().contains(".tmp-"))
            .collect();
        assert!(leftover.is_empty(), "leftover temp dirs: {leftover:?}");
        let _ = fs::remove_dir_all(&dir);
    }
}
