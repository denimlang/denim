//! End-to-end C11 codegen tests for M1 constructs, shifts, dead-code omission, and symbol mangling.

use super::{M1_SUM_PROGRAM, build_and_run_c, compile_to_c};

#[test]
fn end_to_end_m1_sum_program_outputs_sum_is_45() {
    let c = compile_to_c("sum.den", M1_SUM_PROGRAM);
    let Some(out) = build_and_run_c("sum", &c) else {
        return;
    };
    assert!(
        out.status.success(),
        "program exited with {:?}\nstderr: {}",
        out.status.code(),
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout), "sum is 45\n");
}

#[test]
fn end_to_end_m1_features_structs_views_wrapping_widening_and_loops() {
    let src = "\
const BASE = 10

struct Reader {
    hold: u32
    pos: int
}

impl Reader {
    fn new() -> Reader {
        return Reader{}
    }

    fn feed(mut self, input: []u8, count: int) {
        self.hold |= input[self.pos] << count
        self.pos += 1
    }

    fn get(self) -> u32 {
        return self.hold
    }
}

fn double_all(mut xs: []int) {
    for mut x in xs {
        x *= 2
    }
}

fn sum_view(xs: []int) -> int {
    mut s := 0
    for x in xs {
        s += x
    }
    return s
}

fn inc(mut n: int) {
    n += 1
}

fn fnv1a(bytes: []u8) -> u32 {
    mut h := w32(2166136261)
    for b in bytes {
        h = (h ^ b) * 16777619
    }
    return u32(h)
}

fn main() {
    mut r := Reader.new()
    bytes := [u8(0x34), u8(0x12)]
    r.feed(bytes, 0)
    r.feed(bytes, 8)

    mut arr := [1, 2, 3, 4]
    double_all(mut arr)
    mid := sum_view(arr[1..3])

    mut n := BASE
    inc(mut n)

    mut w := w16(65535)
    w = w * w16(65535)

    mut inc_sum := 0
    for i in 1..=5 {
        inc_sum += i
    }

    h := fnv1a([u8(97), u8(98)])
    ok := (r.get() == u32(0x1234)) && (mid == 10)
    print(\"hold={r.get()} mid={mid} n={n} w={w} inc={inc_sum} hash={h} ok={ok} 100%\")
}
";
    let c = compile_to_c("features.den", src);
    let Some(out) = build_and_run_c("features", &c) else {
        return;
    };
    assert!(
        out.status.success(),
        "program failed:\nstderr: {}\nC:\n{c}",
        String::from_utf8_lossy(&out.stderr)
    );
    // 0x1234 = 4660; arr doubled = [2, 4, 6, 8], arr[1..3] sum = 10; n = 11;
    // (65535 * 65535) mod 65536 = 1; 1+2+3+4+5 = 15; fnv1a("ab") = 1294271946
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "hold=4660 mid=10 n=11 w=1 inc=15 hash=1294271946 ok=true 100%\n"
    );
}

#[test]
fn end_to_end_runtime_shl_wrapping_and_valid_boundaries() {
    let src = "\
fn shift_w8(a: w8, n: int) -> w8 {
    return a << n
}

fn shift_w32(a: w32, n: int) -> w32 {
    return a << n
}

fn shift_u8(a: u8, n: int) -> u8 {
    return a << n
}

fn shift_int(a: int, n: int) -> int {
    return a << n
}

fn main() {
    a := shift_w8(w8(200), 1)
    b := shift_w32(w32(1), 31)
    c := shift_u8(u8(127), 1)
    d := shift_int(-1, 31)
    e := shift_int(1, 30)
    print(\"a={a} b={b} c={c} d={d} e={e}\")
}
";
    let c = compile_to_c("shl_ok.den", src);
    let Some(out) = build_and_run_c("shl-ok", &c) else {
        return;
    };
    assert!(
        out.status.success(),
        "program failed:\nstderr: {}\nC:\n{c}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "a=144 b=2147483648 c=254 d=-2147483648 e=1073741824\n"
    );
}

#[test]
fn end_to_end_user_functions_do_not_collide_with_runtime_helpers() {
    let src = "\
fn add_int(a: int, b: int) -> int {
    return a + b
}

fn shl_int(a: int, n: int) -> int {
    return a << n
}

fn trap(x: int) -> int {
    return x + 1
}

fn main() {
    a := add_int(20, 22)
    b := shl_int(3, 4)
    c := trap(99)
    print(\"a={a} b={b} c={c}\")
}
";
    let c = compile_to_c("no_collision.den", src);
    let Some(out) = build_and_run_c("no-collision", &c) else {
        return;
    };
    assert!(
        out.status.success(),
        "program failed:\nstderr: {}\nC:\n{c}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout), "a=42 b=48 c=100\n");
}

#[test]
fn end_to_end_unused_functions_and_consts_are_omitted_from_c() {
    let src = "\
const UNUSED_CONST = 999
const USED_CONST = 40

struct Boxed {
    v: int
}

impl Boxed {
    fn unused_method(self) -> int {
        return self.v + UNUSED_CONST
    }

    fn value(self) -> int {
        return self.v
    }
}

fn never_called(x: int) -> int {
    return x + UNUSED_CONST
}

fn helper(x: int) -> int {
    return x + USED_CONST
}

fn main() {
    b := Boxed{ v: 2 }
    res := helper(b.value())
    print(\"res={res}\")
}
";
    let c = compile_to_c("unused_fn.den", src);
    assert!(
        !c.contains("denim_fn_never_called"),
        "unused function should not be emitted:\n{c}"
    );
    assert!(
        !c.contains("unused_method"),
        "unused method should not be emitted:\n{c}"
    );
    assert!(
        !c.contains("denim_c_UNUSED_CONST"),
        "unused const should not be emitted:\n{c}"
    );
    let Some(out) = build_and_run_c("unused-fn", &c) else {
        return;
    };
    assert!(
        out.status.success(),
        "program failed:\nstderr: {}\nC:\n{c}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout), "res=42\n");
}

#[test]
fn end_to_end_length_prefixed_method_names_coexist_without_collision() {
    let src = "\
struct A {
    v: int
}

struct A_B {
    v: int
}

impl A {
    fn b(self) -> int {
        return self.v + 1
    }

    fn B_c(self) -> int {
        return self.v + 3
    }
}

impl A_B {
    fn c(self) -> int {
        return self.v + 2
    }
}

fn A_b(x: int) -> int {
    return x + 10
}

fn main() {
    a := A{ v: 100 }
    ab := A_B{ v: 200 }
    r1 := a.b()
    r2 := A_b(20)
    r3 := ab.c()
    r4 := a.B_c()
    print(\"{r1} {r2} {r3} {r4}\")
}
";
    let c = compile_to_c("method_names.den", src);
    assert!(
        c.contains("denim_fn_1A_1b("),
        "expected length-prefixed A.b:\n{c}"
    );
    assert!(c.contains("denim_fn_A_b("), "expected plain fn A_b:\n{c}");
    assert!(
        c.contains("denim_fn_3A_B_1c("),
        "expected length-prefixed A_B.c:\n{c}"
    );
    assert!(
        c.contains("denim_fn_1A_3B_c("),
        "expected length-prefixed A.B_c:\n{c}"
    );
    assert!(
        !c.contains("denim_m_"),
        "legacy denim_m_ prefix must be removed:\n{c}"
    );

    let Some(out) = build_and_run_c("method-names-coexist", &c) else {
        return;
    };
    assert!(
        out.status.success(),
        "program failed:\nstderr: {}\nC:\n{c}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout), "101 30 202 103\n");
}

#[test]
fn const_struct_table_is_static_const_without_stack_copy() {
    let src = "\
struct Pair {
    cp: u32
    to: string
}

const TABLE: [2]Pair = [
    Pair{cp: 192, to: \"A\"},
    Pair{cp: 193, to: \"B\"},
]

fn lookup(cp: u32) -> string {
    for p in TABLE {
        if p.cp == cp {
            return p.to
        }
    }
    return \"\"
}

fn main() {
    print(\"{lookup(192)} {lookup(193)}\")
}
";
    let c = compile_to_c("const_table.den", src);
    assert!(
        c.contains("static const ") && c.contains("denim_c_TABLE ="),
        "expected static const denim_c_TABLE:\n{c}"
    );
    assert!(
        c.contains("denim_c_TABLE.data["),
        "expected direct read from denim_c_TABLE.data:\n{c}"
    );
    assert!(
        !c.contains("= denim_c_TABLE;"),
        "const table must not be copied onto the stack:\n{c}"
    );
    let Some(out) = build_and_run_c("const-table-static", &c) else {
        return;
    };
    assert!(
        out.status.success(),
        "program failed:\nstderr: {}\nC:\n{c}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout), "A B\n");
}
