//! The C runtime is plain C in `cgen/runtime/*.h`. A program gets only the parts it uses:
//! each part is one `#ifdef DENIM_USE_<NAME>` block of a header.

pub(super) const BASE_H: &str = include_str!("../../runtime/base.h");
pub(super) const PREAMBLE_H: &str = include_str!("../../runtime/preamble.h");
pub(super) const TRAP_H: &str = include_str!("../../runtime/trap.h");
pub(super) const STACK_H: &str = include_str!("../../runtime/stack.h");
pub(super) const ALLOC_H: &str = include_str!("../../runtime/alloc.h");
pub(super) const CAP_H: &str = include_str!("../../runtime/cap.h");
pub(super) const MEM_H: &str = include_str!("../../runtime/mem.h");
pub(super) const STD_H: &str = include_str!("../../runtime/std.h");
pub(super) const FLOAT_H: &str = include_str!("../../runtime/float.h");
pub(super) const RYU_H: &str = include_str!("../../runtime/ryu.h");
pub(super) const WUFFS_H: &str = include_str!("../../runtime/wuffs.h");
pub(super) const FMT_H: &str = include_str!("../../runtime/fmt.h");

const PART: &str = "#ifdef DENIM_USE_";

/// Copies to `out` the parts of `header` named in `used` with `true`, in the header's order.
/// Text outside every part (the header's own comment) is not copied.
pub(super) fn push_parts(out: &mut String, header: &str, used: &[(&str, bool)]) {
    // One entry per open `#if`: whether it selects a part, and whether its lines are kept.
    let mut open: Vec<(bool, bool)> = Vec::new();
    for line in header.lines() {
        let directive = line.trim_start();
        if let Some(name) = directive.strip_prefix(PART) {
            let wanted = used.iter().any(|&(n, on)| on && n == name);
            open.push((true, wanted));
            continue;
        }
        if directive.starts_with("#if") {
            open.push((false, true));
        }
        let selects_part = open.last().is_some_and(|&(part, _)| part);
        if selects_part && directive == "#else" {
            if let Some(top) = open.last_mut() {
                top.1 = !top.1;
            }
            continue;
        }
        let closes = directive.starts_with("#endif");
        if closes && selects_part {
            open.pop();
            continue;
        }
        if !open.is_empty() && open.iter().all(|&(_, kept)| kept) {
            out.push_str(line);
            out.push('\n');
        }
        if closes {
            open.pop();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{ALLOC_H, STD_H, TRAP_H, push_parts};

    #[test]
    fn only_the_named_parts_are_copied_and_c_conditionals_stay() {
        let header = "/* about */\n\
                      #ifdef DENIM_USE_A\n\
                      a\n\
                      #if defined(_WIN32)\n\
                      win\n\
                      #else\n\
                      posix\n\
                      #endif\n\
                      #ifdef DENIM_USE_B\n\
                      b\n\
                      #else\n\
                      not b\n\
                      #endif\n\
                      #endif\n\
                      #ifdef DENIM_USE_C\n\
                      c\n\
                      #endif\n";
        let mut out = String::new();
        push_parts(&mut out, header, &[("A", true), ("B", false), ("C", false)]);
        assert_eq!(
            out,
            "a\n#if defined(_WIN32)\nwin\n#else\nposix\n#endif\nnot b\n"
        );
    }

    #[test]
    fn a_crash_report_ends_with_the_trap_exit_code() {
        let exit = format!("exit({});", crate::TRAP_EXIT_CODE);
        assert!(TRAP_H.contains(&exit));
    }

    #[test]
    fn every_runtime_vtable_is_read_only() {
        for header in [ALLOC_H, STD_H] {
            for line in header.lines() {
                let defines_vtable = line.contains("_vt = {");
                assert!(
                    !defines_vtable || line.starts_with("static const "),
                    "{line}"
                );
            }
        }
    }
}
