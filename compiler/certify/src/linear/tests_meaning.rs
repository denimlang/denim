//! One unit test per row of the MIR linear meaning rules.

use std::collections::{BTreeMap, BTreeSet};

use denim_mir::{
    AssertOrigin, BasicBlock, BlockId, CheckFact, CheckKind, IndexContainer, LenContainer,
    LoanKind, MirConst, MirConstInit, MirEnum, MirEnumVariant, MirField, MirFn, MirLocal,
    MirLocalId, MirModule, MirStmt, MirStruct, MirType, Operand, PayloadKind, Place, Projection,
    Rvalue, Span, Terminator,
};
use denim_sema::{BinaryOp, ConstId, EnumId, FnId, IntKind, ParamMode, StructId, UnaryOp};

use super::facts::{Affine, FactBank, Ineq};
use super::goals::{CheckCert, verify_check_cert};
use super::meaning::{collect_addr_taken_locals, step_stmt, step_terminator_edges};
use super::recipe::{FactRef, NeProof, Recipe, Step, check_recipe};
use super::summary::{
    LinearSummary, SummaryFact, SummaryIneq, SummaryLookup, SummaryVar, WriteEffect,
};
use super::vars::{BaseVar, PlacePath, Var, VarLeaf};

fn empty_mir() -> MirModule {
    MirModule {
        file_name: "test.den".to_string(),
        source: String::new(),
        source_files: Vec::new(),
        structs: Vec::new(),
        enums: Vec::new(),
        distincts: Vec::new(),
        consts: Vec::new(),
        globals: Vec::new(),
        functions: Vec::new(),
        tests: Vec::new(),
        entry_fn: None,
        test_harness: false,
        pin_64_bit: false,
    }
}

fn block(id: usize, stmts: Vec<MirStmt>, terminator: Terminator) -> BasicBlock {
    BasicBlock {
        id: BlockId(id),
        stmts,
        terminator,
        term_line: 1,
        term_span: Span::new(0, 0),
        alloc_holder: None,
        in_alloc_none: false,
    }
}

fn empty_fn(locals: Vec<MirLocal>, param_count: usize) -> MirFn {
    MirFn {
        id: FnId(0),
        vis_pub: false,
        pkg: None,
        name: "f".to_string(),
        owner: None,
        type_params: Vec::new(),
        is_generic_template: false,
        c_name: None,
        instantiated_from: None,
        params: (0..param_count).map(MirLocalId).collect(),
        param_modes: vec![ParamMode::Read; param_count],
        param_enters_type_param: vec![false; param_count],
        return_type: MirType::Void,
        returns_type_param: false,
        has_declared_return_rule: false,
        return_elem_rule: None,
        is_std: false,
        int_width: denim_sema::IntWidth::Portable32Or64,
        is_test: false,
        locals,
        blocks: vec![block(0, Vec::new(), Terminator::Return(None))],
        is_closure: false,
        is_own_closure: false,
        closure_captures: Vec::new(),
        is_global_init: false,
        is_custom_eq: false,
        rule_check_struct: None,
        rule_check_elem: None,
        rule_check_coll: None,
        test_assert_regions: Vec::new(),
        entry_assume_regions: Vec::new(),
        span: Span::new(0, 0),
        decl_line: 1,
    }
}

fn local_decl(id: usize, name: &str, ty: MirType) -> MirLocal {
    MirLocal {
        id: MirLocalId(id),
        name: name.to_string(),
        ty,
        is_param: false,
        is_temp: false,
        is_mut: false,
        mode: ParamMode::Read,
        is_ghost: false,
        is_with_loan: false,
        is_borrowed: false,
        decl_depth: 0,
        source_expr: None,
        elem_rule: None,
        decl_span: Span::new(0, 0),
        decl_line: 1,
    }
}

fn int_place(id: usize) -> Place {
    Place::local(MirLocalId(id), MirType::Int(IntKind::Int))
}

fn bool_place(id: usize) -> Place {
    Place::local(MirLocalId(id), MirType::Bool)
}

fn assign(place: Place, rvalue: Rvalue) -> MirStmt {
    MirStmt::Assign {
        place,
        rvalue: Box::new(rvalue),
        span: Span::new(0, 0),
        line: 1,
    }
}

fn step_one(bank: &mut FactBank, stmt: &MirStmt, mir: &MirModule) {
    let func = empty_fn(Vec::new(), 0);
    let empty_g = BTreeMap::new();
    let empty_c = BTreeMap::new();
    let sums = SummaryLookup {
        group: &empty_g,
        certified: &empty_c,
    };
    let addr_taken = BTreeSet::new();
    step_stmt(bank, stmt, &func, &sums, &addr_taken, mir);
}

/// Helper: finds the bank index of an unguarded fact that directly meets `goal`.
fn find_bank_fact(bank: &FactBank, goal: &Ineq) -> Option<usize> {
    (0..bank.facts.len()).find(|&i| check_recipe(bank, &Recipe::bank(i), goal))
}

/// Helper: finds a guarded bank fact whose body matches `goal` once every guard is met by `guard_refs`.
fn find_and_use_guarded(bank: &FactBank, guard_refs: &[FactRef], goal: &Ineq) -> bool {
    for (idx, f) in bank.facts.iter().enumerate() {
        if f.guards.len() != guard_refs.len() {
            continue;
        }
        let recipe = Recipe::from_steps(vec![Step::Use {
            fact: idx,
            guard_proofs: guard_refs.to_vec(),
        }]);
        if check_recipe(bank, &recipe, goal) {
            return true;
        }
    }
    false
}

fn val(bank: &FactBank, local: usize) -> Var {
    bank.current_var(&BaseVar::place_val(PlacePath::local(local)))
}

fn len(bank: &FactBank, local: usize) -> Var {
    bank.current_var(&BaseVar::place_len(PlacePath::local(local)))
}

fn tag(bank: &FactBank, local: usize) -> Var {
    bank.current_var(&BaseVar::place_tag(PlacePath::local(local)))
}

// Row 1: `Use(q)`, `Widen`, copy of a struct (`p = q`, path by path, including `len`, `tag`, `payload`)
#[test]
fn row_01_use_widen_and_struct_copy() {
    let mut mir = empty_mir();
    mir.structs.push(MirStruct {
        id: StructId(0),
        pkg: None,
        name: "Pair".to_string(),
        is_generic_template: false,
        c_name: None,
        fields: vec![
            MirField {
                name: "x".to_string(),
                ty: MirType::Int(IntKind::Int),
                elem_rule: None,
                enters_type_param: false,
            },
            MirField {
                name: "xs".to_string(),
                ty: MirType::View {
                    elem: Box::new(MirType::Int(IntKind::Int)),
                },
                elem_rule: None,
                enters_type_param: false,
            },
        ],
        is_resource: false,
        is_copy: true,
        needs_drop: false,
        rule_check_fn: None,
        rules: Vec::new(),
        ruled_fields: Vec::new(),
        cross_ruled_fields: Vec::new(),
    });
    let st_ty = MirType::Struct(StructId(0));
    let mut bank = FactBank::new();

    // Widen u8 -> int: p = q
    let u8_p = Place::local(MirLocalId(0), MirType::Int(IntKind::U8));
    let dst = int_place(1);
    step_one(
        &mut bank,
        &assign(
            dst,
            Rvalue::Widen {
                operand: Operand::Copy(u8_p),
                from: IntKind::U8,
                to: IntKind::Int,
            },
        ),
        &mir,
    );
    let eq_goal = Ineq::diff_le(val(&bank, 1), val(&bank, 0), 0);
    assert!(find_bank_fact(&bank, &eq_goal).is_some());

    // Struct copy: p2 = p3 copies both `.x` and `len(.xs)`
    let src_s = Place::local(MirLocalId(2), st_ty.clone());
    let dst_s = Place::local(MirLocalId(3), st_ty);
    step_one(
        &mut bank,
        &assign(dst_s, Rvalue::Use(Operand::Copy(src_s))),
        &mir,
    );
    let f0_dst = bank.current_var(&BaseVar::place_val(PlacePath::local(3).field(0)));
    let f0_src = bank.current_var(&BaseVar::place_val(PlacePath::local(2).field(0)));
    assert!(find_bank_fact(&bank, &Ineq::diff_le(f0_dst, f0_src, 0)).is_some());
    let f1_dst = bank.current_var(&BaseVar::place_len(PlacePath::local(3).field(1)));
    let f1_src = bank.current_var(&BaseVar::place_len(PlacePath::local(2).field(1)));
    assert!(find_bank_fact(&bank, &Ineq::diff_le(f1_dst, f1_src, 0)).is_some());
}

// Row 2: constant `c`, `true`/`false`, string `s`, `ConstRef`
#[test]
fn row_02_constants_and_strings() {
    let mut mir = empty_mir();
    mir.consts.push(MirConst {
        id: ConstId(0),
        pkg: None,
        name: "LIMIT".to_string(),
        ty: MirType::Int(IntKind::Int),
        elem_rule: None,
        init: MirConstInit::Int(42, IntKind::Int),
    });
    let mut bank = FactBank::new();

    step_one(
        &mut bank,
        &assign(
            int_place(0),
            Rvalue::Use(Operand::ConstInt(7, IntKind::Int)),
        ),
        &mir,
    );
    assert!(find_bank_fact(&bank, &Ineq::var_le(val(&bank, 0), 7)).is_some());
    assert!(find_bank_fact(&bank, &Ineq::var_ge(val(&bank, 0), 7).unwrap()).is_some());

    step_one(
        &mut bank,
        &assign(bool_place(1), Rvalue::Use(Operand::ConstBool(true))),
        &mir,
    );
    assert!(find_bank_fact(&bank, &Ineq::var_ge(val(&bank, 1), 1).unwrap()).is_some());

    step_one(
        &mut bank,
        &assign(
            Place::local(MirLocalId(2), MirType::String),
            Rvalue::Use(Operand::ConstString("hello".to_string())),
        ),
        &mir,
    );
    assert!(find_bank_fact(&bank, &Ineq::var_le(len(&bank, 2), 5)).is_some());
    assert!(find_bank_fact(&bank, &Ineq::var_ge(len(&bank, 2), 5).unwrap()).is_some());

    step_one(
        &mut bank,
        &assign(int_place(3), Rvalue::Use(Operand::ConstRef(ConstId(0)))),
        &mir,
    );
    assert!(find_bank_fact(&bank, &Ineq::var_le(val(&bank, 3), 42)).is_some());
}

// Row 3: `a + b`, `a - b`, `-a`, `k * a` (exact for signed/unsigned; guarded no-wrap for `wN`)
#[test]
fn row_03_linear_arithmetic_and_wrapping_guard() {
    let mir = empty_mir();
    let mut bank = FactBank::new();

    // Non-wrapping: p2 = p0 + p1
    step_one(
        &mut bank,
        &assign(
            int_place(2),
            Rvalue::Binary {
                op: BinaryOp::Add,
                lhs: Operand::Copy(int_place(0)),
                rhs: Operand::Copy(int_place(1)),
                operand_ty: MirType::Int(IntKind::Int),
                result_ty: MirType::Int(IntKind::Int),
            },
        ),
        &mir,
    );
    let eq_add = Affine::var(val(&bank, 2))
        .eq_ineq(
            &Affine::var(val(&bank, 0))
                .checked_add(&Affine::var(val(&bank, 1)))
                .unwrap(),
        )
        .unwrap();
    assert!(find_bank_fact(&bank, &eq_add).is_some());

    // Non-wrapping: p3 = 3 * p0
    step_one(
        &mut bank,
        &assign(
            int_place(3),
            Rvalue::Binary {
                op: BinaryOp::Mul,
                lhs: Operand::ConstInt(3, IntKind::Int),
                rhs: Operand::Copy(int_place(0)),
                operand_ty: MirType::Int(IntKind::Int),
                result_ty: MirType::Int(IntKind::Int),
            },
        ),
        &mir,
    );
    let eq_mul = Affine::var(val(&bank, 3))
        .eq_ineq(&Affine::var(val(&bank, 0)).checked_scale(3).unwrap())
        .unwrap();
    assert!(find_bank_fact(&bank, &eq_mul).is_some());

    // Non-wrapping: p4 = -p0
    step_one(
        &mut bank,
        &assign(
            int_place(4),
            Rvalue::Unary {
                op: UnaryOp::Neg,
                operand: Operand::Copy(int_place(0)),
                ty: MirType::Int(IntKind::Int),
            },
        ),
        &mir,
    );
    let eq_neg = Affine::var(val(&bank, 4))
        .eq_ineq(&Affine::var(val(&bank, 0)).checked_scale(-1).unwrap())
        .unwrap();
    assert!(find_bank_fact(&bank, &eq_neg).is_some());

    // Wrapping `w8`: p6 = p5 + 10 is GUARDED by `0 <= p5 + 10 <= 255`.
    let w5 = Place::local(MirLocalId(5), MirType::Int(IntKind::W8));
    let w6 = Place::local(MirLocalId(6), MirType::Int(IntKind::W8));
    bank.add_ineq(Ineq::var_ge(val(&bank, 5), 0).unwrap());
    let g_lo = bank.add_ineq(Ineq::var_ge(val(&bank, 5), -10).unwrap());
    let g_hi = bank.add_ineq(Ineq::var_le(val(&bank, 5), 245));
    step_one(
        &mut bank,
        &assign(
            w6,
            Rvalue::Binary {
                op: BinaryOp::Add,
                lhs: Operand::Copy(w5),
                rhs: Operand::ConstInt(10, IntKind::W8),
                operand_ty: MirType::Int(IntKind::W8),
                result_ty: MirType::Int(IntKind::W8),
            },
        ),
        &mir,
    );
    let eq_w = Affine::var(val(&bank, 6))
        .eq_ineq(
            &Affine::var(val(&bank, 5))
                .checked_add(&Affine::constant(10))
                .unwrap(),
        )
        .unwrap();
    // Not unguarded:
    assert!(find_bank_fact(&bank, &eq_w).is_none());
    // Opens once both no-wrap guards are proved:
    assert!(find_and_use_guarded(
        &bank,
        &[FactRef::Bank(g_lo), FactRef::Bank(g_hi)],
        &eq_w
    ));
}

// Row 4: `a * b`, both non-constant (type range plus product-term equality `p == a * b`)
#[test]
fn row_04_nonlinear_mul_emits_product_term_equality_and_type_range() {
    let mir = empty_mir();
    let mut bank = FactBank::new();
    let p0 = Place::local(MirLocalId(0), MirType::Int(IntKind::U8));
    let p1 = Place::local(MirLocalId(1), MirType::Int(IntKind::U8));
    let p2 = Place::local(MirLocalId(2), MirType::Int(IntKind::U8));
    let v0 = val(&bank, 0);
    let v1 = val(&bank, 1);
    step_one(
        &mut bank,
        &assign(
            p2,
            Rvalue::Binary {
                op: BinaryOp::Mul,
                lhs: Operand::Copy(p0),
                rhs: Operand::Copy(p1),
                operand_ty: MirType::Int(IntKind::U8),
                result_ty: MirType::Int(IntKind::U8),
            },
        ),
        &mir,
    );
    assert!(find_bank_fact(&bank, &Ineq::var_le(val(&bank, 2), 255)).is_some());
    assert!(find_bank_fact(&bank, &Ineq::var_ge(val(&bank, 2), 0).unwrap()).is_some());
    let prod = super::vars::Var::prod(&v0, &v1).unwrap();
    let eq_prod = Affine::var(val(&bank, 2))
        .eq_ineq(&Affine::var(prod))
        .unwrap();
    assert!(find_bank_fact(&bank, &eq_prod).is_some());
    assert!(find_bank_fact(&bank, &Ineq::diff_le(val(&bank, 2), val(&bank, 0), 0)).is_none());
}

// Row 5: `a / k`, constant `k > 0` (guard `a >= 0` and mirror `a <= 0`)
#[test]
fn row_05_div_const_positive_and_negative_guards() {
    let mir = empty_mir();
    let mut bank = FactBank::new();
    let g_pos = bank.add_ineq(Ineq::var_ge(val(&bank, 0), 0).unwrap());
    let g_neg = bank.add_ineq(Ineq::var_le(val(&bank, 0), 0));
    step_one(
        &mut bank,
        &assign(
            int_place(1),
            Rvalue::Binary {
                op: BinaryOp::Div,
                lhs: Operand::Copy(int_place(0)),
                rhs: Operand::ConstInt(4, IntKind::Int),
                operand_ty: MirType::Int(IntKind::Int),
                result_ty: MirType::Int(IntKind::Int),
            },
        ),
        &mir,
    );
    let p = Affine::var(val(&bank, 1));
    let a = Affine::var(val(&bank, 0));
    let four_p = p.checked_scale(4).unwrap();
    // guard `a >= 0`: `4*p <= a` and `a <= 4*p + 3`
    assert!(find_and_use_guarded(
        &bank,
        &[FactRef::Bank(g_pos)],
        &four_p.le(&a).unwrap()
    ));
    assert!(find_and_use_guarded(
        &bank,
        &[FactRef::Bank(g_pos)],
        &a.le(&four_p.checked_add(&Affine::constant(3)).unwrap())
            .unwrap()
    ));
    // guard `a <= 0`: `a <= 4*p` and `4*p - 3 <= a`
    assert!(find_and_use_guarded(
        &bank,
        &[FactRef::Bank(g_neg)],
        &a.le(&four_p).unwrap()
    ));
    assert!(find_and_use_guarded(
        &bank,
        &[FactRef::Bank(g_neg)],
        &four_p
            .checked_sub(&Affine::constant(3))
            .unwrap()
            .le(&a)
            .unwrap()
    ));
}

// Row 6: `a / b` general (guard `a >= 0, b >= 1`: `0 <= p <= a`; guard `a >= 1, b >= 2`: `p <= a - 1`)
#[test]
fn row_06_div_general_guards() {
    let mir = empty_mir();
    let mut bank = FactBank::new();
    let a_ge0 = bank.add_ineq(Ineq::var_ge(val(&bank, 0), 0).unwrap());
    let b_ge1 = bank.add_ineq(Ineq::var_ge(val(&bank, 1), 1).unwrap());
    let a_ge1 = bank.add_ineq(Ineq::var_ge(val(&bank, 0), 1).unwrap());
    let b_ge2 = bank.add_ineq(Ineq::var_ge(val(&bank, 1), 2).unwrap());
    step_one(
        &mut bank,
        &assign(
            int_place(2),
            Rvalue::Binary {
                op: BinaryOp::Div,
                lhs: Operand::Copy(int_place(0)),
                rhs: Operand::Copy(int_place(1)),
                operand_ty: MirType::Int(IntKind::Int),
                result_ty: MirType::Int(IntKind::Int),
            },
        ),
        &mir,
    );
    assert!(find_and_use_guarded(
        &bank,
        &[FactRef::Bank(a_ge0), FactRef::Bank(b_ge1)],
        &Ineq::var_ge(val(&bank, 2), 0).unwrap()
    ));
    assert!(find_and_use_guarded(
        &bank,
        &[FactRef::Bank(a_ge0), FactRef::Bank(b_ge1)],
        &Ineq::diff_le(val(&bank, 2), val(&bank, 0), 0)
    ));
    assert!(find_and_use_guarded(
        &bank,
        &[FactRef::Bank(a_ge1), FactRef::Bank(b_ge2)],
        &Ineq::diff_le(val(&bank, 2), val(&bank, 0), -1)
    ));
}

// Row 7: `a % b` (guard `a >= 0, b >= 1`: `0 <= p <= b - 1`, `p <= a`)
#[test]
fn row_07_rem_guards() {
    let mir = empty_mir();
    let mut bank = FactBank::new();
    let a_ge0 = bank.add_ineq(Ineq::var_ge(val(&bank, 0), 0).unwrap());
    let b_ge1 = bank.add_ineq(Ineq::var_ge(val(&bank, 1), 1).unwrap());
    step_one(
        &mut bank,
        &assign(
            int_place(2),
            Rvalue::Binary {
                op: BinaryOp::Rem,
                lhs: Operand::Copy(int_place(0)),
                rhs: Operand::Copy(int_place(1)),
                operand_ty: MirType::Int(IntKind::Int),
                result_ty: MirType::Int(IntKind::Int),
            },
        ),
        &mir,
    );
    let gs = [FactRef::Bank(a_ge0), FactRef::Bank(b_ge1)];
    assert!(find_and_use_guarded(
        &bank,
        &gs,
        &Ineq::var_ge(val(&bank, 2), 0).unwrap()
    ));
    assert!(find_and_use_guarded(
        &bank,
        &[FactRef::Bank(b_ge1)],
        &Ineq::diff_le(val(&bank, 2), val(&bank, 1), -1)
    ));
    assert!(find_and_use_guarded(
        &bank,
        &gs,
        &Ineq::diff_le(val(&bank, 2), val(&bank, 0), 0)
    ));

    let mut bank2 = FactBank::new();
    let b_le_neg1 = bank2.add_ineq(Ineq::var_le(val(&bank2, 1), -1));
    let b_ge_neg1 = bank2.add_ineq(Ineq::var_ge(val(&bank2, 1), -1).unwrap());
    step_one(
        &mut bank2,
        &assign(
            int_place(2),
            Rvalue::Binary {
                op: BinaryOp::Rem,
                lhs: Operand::Copy(int_place(0)),
                rhs: Operand::Copy(int_place(1)),
                operand_ty: MirType::Int(IntKind::Int),
                result_ty: MirType::Int(IntKind::Int),
            },
        ),
        &mir,
    );
    let neg1_gs = [FactRef::Bank(b_le_neg1), FactRef::Bank(b_ge_neg1)];
    assert!(find_and_use_guarded(
        &bank2,
        &neg1_gs,
        &Ineq::var_le(val(&bank2, 2), 0)
    ));
    assert!(find_and_use_guarded(
        &bank2,
        &neg1_gs,
        &Ineq::var_ge(val(&bank2, 2), 0).unwrap()
    ));
}

// Row 7b: `a % c` with unknown sign of `a` and `c > 0` gives `-(c - 1) <= p <= c - 1`,
// and rejects tighter bounds, `p >= 0` with unknown sign, or divisors that may be <= 0.
#[test]
fn row_07b_rem_signed_bounds_accept_and_reject() {
    let mir = empty_mir();
    let mut bank = FactBank::new();
    step_one(
        &mut bank,
        &assign(
            int_place(2),
            Rvalue::Binary {
                op: BinaryOp::Rem,
                lhs: Operand::Copy(int_place(0)),
                rhs: Operand::ConstInt(10, IntKind::Int),
                operand_ty: MirType::Int(IntKind::Int),
                result_ty: MirType::Int(IntKind::Int),
            },
        ),
        &mir,
    );
    let trivial_1_le_10 = bank.add_ineq(Affine::constant(1).le(&Affine::constant(10)).unwrap());
    let p = val(&bank, 2);

    // Accept: `-9 <= a % 10 <= 9`.
    assert!(find_and_use_guarded(
        &bank,
        &[FactRef::Bank(trivial_1_le_10)],
        &Ineq::var_ge(p.clone(), -9).unwrap()
    ));
    assert!(find_and_use_guarded(
        &bank,
        &[FactRef::Bank(trivial_1_le_10)],
        &Ineq::var_le(p.clone(), 9)
    ));

    // Reject: one too tight (`a % 10 <= 8` and `a % 10 >= -8`).
    assert!(
        !find_and_use_guarded(
            &bank,
            &[FactRef::Bank(trivial_1_le_10)],
            &Ineq::var_le(p.clone(), 8)
        ),
        "a % 10 <= 8 is one too tight and must be rejected"
    );
    assert!(
        !find_and_use_guarded(
            &bank,
            &[FactRef::Bank(trivial_1_le_10)],
            &Ineq::var_ge(p.clone(), -8).unwrap()
        ),
        "a % 10 >= -8 is one too tight and must be rejected"
    );

    // Reject: `a % 10 >= 0` with the sign of `a` unknown.
    assert!(
        !find_and_use_guarded(
            &bank,
            &[FactRef::Bank(trivial_1_le_10)],
            &Ineq::var_ge(p, 0).unwrap()
        ),
        "a % 10 >= 0 must be rejected when sign of a is unknown"
    );

    // Reject: divisor `b` may be 0 or negative (`b >= 0` or `b >= -5` does not satisfy `b >= 1`).
    for lo_bound in [0i128, -5i128] {
        let mut bank_bad = FactBank::new();
        let b_lo = bank_bad.add_ineq(Ineq::var_ge(val(&bank_bad, 1), lo_bound).unwrap());
        step_one(
            &mut bank_bad,
            &assign(
                int_place(2),
                Rvalue::Binary {
                    op: BinaryOp::Rem,
                    lhs: Operand::Copy(int_place(0)),
                    rhs: Operand::Copy(int_place(1)),
                    operand_ty: MirType::Int(IntKind::Int),
                    result_ty: MirType::Int(IntKind::Int),
                },
            ),
            &mir,
        );
        let pb = val(&bank_bad, 2);
        let b_var = val(&bank_bad, 1);
        assert!(
            !find_and_use_guarded(
                &bank_bad,
                &[FactRef::Bank(b_lo)],
                &Ineq::diff_le(pb.clone(), b_var.clone(), -1)
            ),
            "rem upper bound must be rejected when divisor only satisfies b >= {lo_bound}"
        );
        // Also ensure no direct check recipe proves `p <= b - 1` when `b >= lo_bound`.
        let goal_hi = Ineq::diff_le(pb, b_var, -1);
        for idx in 0..bank_bad.facts.len() {
            let f = &bank_bad.facts[idx];
            if f.guards.len() == 1 {
                let recipe = Recipe::from_steps(vec![Step::Use {
                    fact: idx,
                    guard_proofs: vec![FactRef::Bank(b_lo)],
                }]);
                assert!(
                    !check_recipe(&bank_bad, &recipe, &goal_hi),
                    "guard b >= 1 must not be satisfied by b >= {lo_bound}"
                );
            }
        }
    }
}

// Row 8: `a & b` (guard `b >= 0`: `0 <= p <= b`; guard `a >= 0`: `0 <= p <= a`)
#[test]
fn row_08_bitand_guards() {
    let mir = empty_mir();
    let mut bank = FactBank::new();
    let a_ge0 = bank.add_ineq(Ineq::var_ge(val(&bank, 0), 0).unwrap());
    let b_ge0 = bank.add_ineq(Ineq::var_ge(val(&bank, 1), 0).unwrap());
    step_one(
        &mut bank,
        &assign(
            int_place(2),
            Rvalue::Binary {
                op: BinaryOp::BitAnd,
                lhs: Operand::Copy(int_place(0)),
                rhs: Operand::Copy(int_place(1)),
                operand_ty: MirType::Int(IntKind::Int),
                result_ty: MirType::Int(IntKind::Int),
            },
        ),
        &mir,
    );
    assert!(find_and_use_guarded(
        &bank,
        &[FactRef::Bank(b_ge0)],
        &Ineq::diff_le(val(&bank, 2), val(&bank, 1), 0)
    ));
    assert!(find_and_use_guarded(
        &bank,
        &[FactRef::Bank(a_ge0)],
        &Ineq::diff_le(val(&bank, 2), val(&bank, 0), 0)
    ));
}

// Row 9: `a >> k`, constant (guard `a >= 0`: `2^k*p <= a <= 2^k*p + 2^k - 1`)
#[test]
fn row_09_shr_const_guard() {
    let mir = empty_mir();
    let mut bank = FactBank::new();
    let a_ge0 = bank.add_ineq(Ineq::var_ge(val(&bank, 0), 0).unwrap());
    step_one(
        &mut bank,
        &assign(
            int_place(1),
            Rvalue::Binary {
                op: BinaryOp::Shr,
                lhs: Operand::Copy(int_place(0)),
                rhs: Operand::ConstInt(3, IntKind::Int),
                operand_ty: MirType::Int(IntKind::Int),
                result_ty: MirType::Int(IntKind::Int),
            },
        ),
        &mir,
    );
    let eight_p = Affine::var(val(&bank, 1)).checked_scale(8).unwrap();
    let a = Affine::var(val(&bank, 0));
    assert!(find_and_use_guarded(
        &bank,
        &[FactRef::Bank(a_ge0)],
        &eight_p.le(&a).unwrap()
    ));
    assert!(find_and_use_guarded(
        &bank,
        &[FactRef::Bank(a_ge0)],
        &a.le(&eight_p.checked_add(&Affine::constant(7)).unwrap())
            .unwrap()
    ));
}

// Row 10: `a << k`, constant (`p = 2^k * a`)
#[test]
fn row_10_shl_const() {
    let mir = empty_mir();
    let mut bank = FactBank::new();
    step_one(
        &mut bank,
        &assign(
            int_place(1),
            Rvalue::Binary {
                op: BinaryOp::Shl,
                lhs: Operand::Copy(int_place(0)),
                rhs: Operand::ConstInt(2, IntKind::Int),
                operand_ty: MirType::Int(IntKind::Int),
                result_ty: MirType::Int(IntKind::Int),
            },
        ),
        &mir,
    );
    let eq = Affine::var(val(&bank, 1))
        .eq_ineq(&Affine::var(val(&bank, 0)).checked_scale(4).unwrap())
        .unwrap();
    assert!(find_bank_fact(&bank, &eq).is_some());
}

// Row 11: `a >> b`, `a | b`, `a ^ b`
#[test]
fn row_11_shr_bitor_bitxor_var() {
    let mir = empty_mir();
    let mut bank = FactBank::new();
    let a_ge0 = bank.add_ineq(Ineq::var_ge(val(&bank, 0), 0).unwrap());
    let b_ge0 = bank.add_ineq(Ineq::var_ge(val(&bank, 1), 0).unwrap());
    let gs = [FactRef::Bank(a_ge0), FactRef::Bank(b_ge0)];

    for (dst_id, op) in [
        (2, BinaryOp::Shr),
        (3, BinaryOp::BitOr),
        (4, BinaryOp::BitXor),
    ] {
        step_one(
            &mut bank,
            &assign(
                int_place(dst_id),
                Rvalue::Binary {
                    op,
                    lhs: Operand::Copy(int_place(0)),
                    rhs: Operand::Copy(int_place(1)),
                    operand_ty: MirType::Int(IntKind::Int),
                    result_ty: MirType::Int(IntKind::Int),
                },
            ),
            &mir,
        );
        assert!(find_and_use_guarded(
            &bank,
            &gs,
            &Ineq::var_ge(val(&bank, dst_id), 0).unwrap()
        ));
    }
    assert!(find_and_use_guarded(
        &bank,
        &gs,
        &Ineq::diff_le(val(&bank, 2), val(&bank, 0), 0)
    ));
}

// Row 12: comparisons (`<`, `<=`, `>`, `>=`, `==`, `!=`) into bool `p`
#[test]
fn row_12_comparisons_four_guarded_facts_and_eq() {
    let mir = empty_mir();
    let mut bank = FactBank::new();
    step_one(
        &mut bank,
        &assign(
            bool_place(2),
            Rvalue::Binary {
                op: BinaryOp::Lt,
                lhs: Operand::Copy(int_place(0)),
                rhs: Operand::Copy(int_place(1)),
                operand_ty: MirType::Int(IntKind::Int),
                result_ty: MirType::Bool,
            },
        ),
        &mir,
    );
    let p_is_1 = bank.add_ineq(Ineq::var_ge(val(&bank, 2), 1).unwrap());
    assert!(find_and_use_guarded(
        &bank,
        &[FactRef::Bank(p_is_1)],
        &Ineq::diff_le(val(&bank, 0), val(&bank, 1), -1)
    ));

    // `==`: p = 1 gives a == b; false `==` gives nothing
    step_one(
        &mut bank,
        &assign(
            bool_place(3),
            Rvalue::Binary {
                op: BinaryOp::Eq,
                lhs: Operand::Copy(int_place(0)),
                rhs: Operand::Copy(int_place(1)),
                operand_ty: MirType::Int(IntKind::Int),
                result_ty: MirType::Bool,
            },
        ),
        &mir,
    );
    let eq_is_1 = bank.add_ineq(Ineq::var_ge(val(&bank, 3), 1).unwrap());
    assert!(find_and_use_guarded(
        &bank,
        &[FactRef::Bank(eq_is_1)],
        &Ineq::diff_le(val(&bank, 0), val(&bank, 1), 0)
    ));
    assert!(find_and_use_guarded(
        &bank,
        &[FactRef::Bank(eq_is_1)],
        &Ineq::diff_le(val(&bank, 1), val(&bank, 0), 0)
    ));
}

// Row 13: `!a`, `a && b`, `a || b` on bools
#[test]
fn row_13_bool_not_and_or() {
    let mir = empty_mir();
    let mut bank = FactBank::new();
    step_one(
        &mut bank,
        &assign(
            bool_place(2),
            Rvalue::Unary {
                op: UnaryOp::Not,
                operand: Operand::Copy(bool_place(0)),
                ty: MirType::Bool,
            },
        ),
        &mir,
    );
    let eq_not = Affine::var(val(&bank, 2))
        .eq_ineq(
            &Affine::constant(1)
                .checked_sub(&Affine::var(val(&bank, 0)))
                .unwrap(),
        )
        .unwrap();
    assert!(find_bank_fact(&bank, &eq_not).is_some());

    step_one(
        &mut bank,
        &assign(
            bool_place(3),
            Rvalue::Binary {
                op: BinaryOp::And,
                lhs: Operand::Copy(bool_place(0)),
                rhs: Operand::Copy(bool_place(1)),
                operand_ty: MirType::Bool,
                result_ty: MirType::Bool,
            },
        ),
        &mir,
    );
    assert!(find_bank_fact(&bank, &Ineq::diff_le(val(&bank, 3), val(&bank, 0), 0)).is_some());
    assert!(find_bank_fact(&bank, &Ineq::diff_le(val(&bank, 3), val(&bank, 1), 0)).is_some());

    step_one(
        &mut bank,
        &assign(
            bool_place(4),
            Rvalue::Binary {
                op: BinaryOp::Or,
                lhs: Operand::Copy(bool_place(0)),
                rhs: Operand::Copy(bool_place(1)),
                operand_ty: MirType::Bool,
                result_ty: MirType::Bool,
            },
        ),
        &mir,
    );
    assert!(find_bank_fact(&bank, &Ineq::diff_le(val(&bank, 0), val(&bank, 4), 0)).is_some());
    assert!(find_bank_fact(&bank, &Ineq::diff_le(val(&bank, 1), val(&bank, 4), 0)).is_some());
}

// Row 14: `Convert` (guard in target range: `p = a`)
#[test]
fn row_14_convert_guarded_by_target_range() {
    let mir = empty_mir();
    let mut bank = FactBank::new();
    let g_lo = bank.add_ineq(Ineq::var_ge(val(&bank, 0), 0).unwrap());
    let g_hi = bank.add_ineq(Ineq::var_le(val(&bank, 0), 255));
    let dst = Place::local(MirLocalId(1), MirType::Int(IntKind::U8));
    step_one(
        &mut bank,
        &assign(
            dst,
            Rvalue::Convert {
                operand: Operand::Copy(int_place(0)),
                from: IntKind::Int,
                to: IntKind::U8,
            },
        ),
        &mir,
    );
    let goal = Ineq::diff_le(val(&bank, 1), val(&bank, 0), 0);
    assert!(find_bank_fact(&bank, &goal).is_none());
    assert!(find_and_use_guarded(
        &bank,
        &[FactRef::Bank(g_lo), FactRef::Bank(g_hi)],
        &goal
    ));
}

// Row 15: `len(q)`, `tag(q)`, `payload_k(q).j`
#[test]
fn row_15_len_tag_and_payload_reads() {
    let mir = empty_mir();
    let mut bank = FactBank::new();
    let view_p = Place::local(
        MirLocalId(0),
        MirType::View {
            elem: Box::new(MirType::Int(IntKind::Int)),
        },
    );
    let opt_p = Place::local(
        MirLocalId(1),
        MirType::Option(Box::new(MirType::Int(IntKind::Int))),
    );

    step_one(
        &mut bank,
        &assign(
            int_place(2),
            Rvalue::Len {
                place: view_p,
                container: LenContainer::View,
            },
        ),
        &mir,
    );
    assert!(find_bank_fact(&bank, &Ineq::diff_le(val(&bank, 2), len(&bank, 0), 0)).is_some());

    step_one(
        &mut bank,
        &assign(int_place(3), Rvalue::ReadTag(opt_p.clone())),
        &mir,
    );
    assert!(find_bank_fact(&bank, &Ineq::diff_le(val(&bank, 3), tag(&bank, 1), 0)).is_some());

    step_one(
        &mut bank,
        &assign(
            int_place(4),
            Rvalue::ReadPayload {
                place: opt_p,
                kind: PayloadKind::OptionSome,
                field_idx: 0,
                move_out: false,
            },
        ),
        &mir,
    );
    let pay = bank.current_var(&BaseVar::Payload {
        path: PlacePath::local(1),
        tag: 1,
        field_idx: 0,
        subfields: Vec::new(),
        leaf: VarLeaf::Value,
    });
    assert!(find_bank_fact(&bank, &Ineq::diff_le(val(&bank, 4), pay, 0)).is_some());
}

// Row 16: `ArrayLit`, `ArrayZero{N}`, `ArrayToView{N}`, `ListZero`
#[test]
fn row_16_fixed_len_constructors() {
    let mir = empty_mir();
    let mut bank = FactBank::new();
    let i_ty = MirType::Int(IntKind::Int);

    step_one(
        &mut bank,
        &assign(
            Place::local(
                MirLocalId(0),
                MirType::Array {
                    elem: Box::new(i_ty.clone()),
                    len: 3,
                },
            ),
            Rvalue::ArrayLit {
                elem_ty: i_ty.clone(),
                elems: vec![
                    Operand::ConstInt(1, IntKind::Int),
                    Operand::ConstInt(2, IntKind::Int),
                    Operand::ConstInt(3, IntKind::Int),
                ],
            },
        ),
        &mir,
    );
    assert!(find_bank_fact(&bank, &Ineq::var_le(len(&bank, 0), 3)).is_some());

    step_one(
        &mut bank,
        &assign(
            Place::local(
                MirLocalId(1),
                MirType::Array {
                    elem: Box::new(i_ty.clone()),
                    len: 8,
                },
            ),
            Rvalue::ArrayZero {
                len: 8,
                elem_ty: i_ty.clone(),
            },
        ),
        &mir,
    );
    assert!(find_bank_fact(&bank, &Ineq::var_le(len(&bank, 1), 8)).is_some());

    step_one(
        &mut bank,
        &assign(
            Place::local(
                MirLocalId(2),
                MirType::View {
                    elem: Box::new(i_ty.clone()),
                },
            ),
            Rvalue::ArrayToView {
                place: Place::local(
                    MirLocalId(1),
                    MirType::Array {
                        elem: Box::new(i_ty.clone()),
                        len: 8,
                    },
                ),
                len: 8,
                elem_ty: i_ty.clone(),
            },
        ),
        &mir,
    );
    assert!(find_bank_fact(&bank, &Ineq::var_le(len(&bank, 2), 8)).is_some());

    step_one(
        &mut bank,
        &assign(
            Place::local(
                MirLocalId(3),
                MirType::List {
                    elem: Box::new(i_ty.clone()),
                },
            ),
            Rvalue::ListZero { elem_ty: i_ty },
        ),
        &mir,
    );
    assert!(find_bank_fact(&bank, &Ineq::var_le(len(&bank, 3), 0)).is_some());
}

// Row 16b: `ListLit` (`list(e0, ...)`) sets exact `.len == k`
#[test]
fn row_16b_list_lit_sets_exact_len() {
    let mir = empty_mir();
    let mut bank = FactBank::new();
    let i_ty = MirType::Int(IntKind::Int);
    step_one(
        &mut bank,
        &assign(
            Place::local(
                MirLocalId(0),
                MirType::List {
                    elem: Box::new(i_ty.clone()),
                },
            ),
            Rvalue::ListLit {
                elem_ty: i_ty,
                elems: vec![
                    Operand::ConstInt(1, IntKind::Int),
                    Operand::ConstInt(2, IntKind::Int),
                    Operand::ConstInt(3, IntKind::Int),
                ],
            },
        ),
        &mir,
    );
    assert!(find_bank_fact(&bank, &Ineq::var_le(len(&bank, 0), 3)).is_some());
    assert!(find_bank_fact(&bank, &Ineq::var_ge(len(&bank, 0), 3).unwrap()).is_some());
}

// Row 17: `ListToView(q)`, `ListClone(q)`, `ValueClone(q)`
#[test]
fn row_17_list_view_and_clone_preserve_len() {
    let mir = empty_mir();
    let mut bank = FactBank::new();
    let i_ty = MirType::Int(IntKind::Int);
    let src = Place::local(
        MirLocalId(0),
        MirType::List {
            elem: Box::new(i_ty.clone()),
        },
    );

    step_one(
        &mut bank,
        &assign(
            Place::local(
                MirLocalId(1),
                MirType::View {
                    elem: Box::new(i_ty.clone()),
                },
            ),
            Rvalue::ListToView {
                place: src.clone(),
                elem_ty: i_ty.clone(),
            },
        ),
        &mir,
    );
    assert!(find_bank_fact(&bank, &Ineq::diff_le(len(&bank, 1), len(&bank, 0), 0)).is_some());

    step_one(
        &mut bank,
        &assign(
            Place::local(
                MirLocalId(2),
                MirType::List {
                    elem: Box::new(i_ty.clone()),
                },
            ),
            Rvalue::ListClone {
                place: src.clone(),
                elem_ty: i_ty.clone(),
            },
        ),
        &mir,
    );
    assert!(find_bank_fact(&bank, &Ineq::diff_le(len(&bank, 2), len(&bank, 0), 0)).is_some());

    step_one(
        &mut bank,
        &assign(
            Place::local(
                MirLocalId(3),
                MirType::List {
                    elem: Box::new(i_ty.clone()),
                },
            ),
            Rvalue::ValueClone {
                place: src,
                ty: MirType::List {
                    elem: Box::new(i_ty.clone()),
                },
            },
        ),
        &mir,
    );
    assert!(find_bank_fact(&bank, &Ineq::diff_le(len(&bank, 3), len(&bank, 0), 0)).is_some());

    // View `.clone()` -> `[..]T` preserves `.len`.
    let view_src = Place::local(
        MirLocalId(1),
        MirType::View {
            elem: Box::new(i_ty.clone()),
        },
    );
    step_one(
        &mut bank,
        &assign(
            Place::local(
                MirLocalId(4),
                MirType::List {
                    elem: Box::new(i_ty.clone()),
                },
            ),
            Rvalue::ValueClone {
                place: view_src,
                ty: MirType::View {
                    elem: Box::new(i_ty),
                },
            },
        ),
        &mir,
    );
    assert!(find_bank_fact(&bank, &Ineq::diff_le(len(&bank, 4), len(&bank, 1), 0)).is_some());
}

// Row 18: `Slice(q, s, e)` (`len(p) = e - s`, `+ 1` if inclusive)
#[test]
fn row_18_slice_exclusive_and_inclusive_len() {
    let mir = empty_mir();
    let mut bank = FactBank::new();
    let i_ty = MirType::Int(IntKind::Int);
    let src = Place::local(
        MirLocalId(0),
        MirType::View {
            elem: Box::new(i_ty.clone()),
        },
    );

    step_one(
        &mut bank,
        &assign(
            Place::local(
                MirLocalId(3),
                MirType::View {
                    elem: Box::new(i_ty.clone()),
                },
            ),
            Rvalue::Slice {
                place: src.clone(),
                container: IndexContainer::View,
                elem_ty: i_ty.clone(),
                start: Operand::Copy(int_place(1)),
                end: Operand::Copy(int_place(2)),
                inclusive: false,
            },
        ),
        &mir,
    );
    let eq_excl = Affine::var(len(&bank, 3))
        .eq_ineq(
            &Affine::var(val(&bank, 2))
                .checked_sub(&Affine::var(val(&bank, 1)))
                .unwrap(),
        )
        .unwrap();
    assert!(find_bank_fact(&bank, &eq_excl).is_some());

    step_one(
        &mut bank,
        &assign(
            Place::local(
                MirLocalId(4),
                MirType::View {
                    elem: Box::new(i_ty.clone()),
                },
            ),
            Rvalue::Slice {
                place: src,
                container: IndexContainer::View,
                elem_ty: i_ty,
                start: Operand::Copy(int_place(1)),
                end: Operand::Copy(int_place(2)),
                inclusive: true,
            },
        ),
        &mir,
    );
    let eq_incl = Affine::var(len(&bank, 4))
        .eq_ineq(
            &Affine::var(val(&bank, 2))
                .checked_sub(&Affine::var(val(&bank, 1)))
                .unwrap()
                .checked_add(&Affine::constant(1))
                .unwrap(),
        )
        .unwrap();
    assert!(find_bank_fact(&bank, &eq_incl).is_some());
}

// Row 19: `StructLit` (`p.f = operand`, field by field)
#[test]
fn row_19_struct_lit_sets_each_field() {
    let mut mir = empty_mir();
    mir.structs.push(MirStruct {
        id: StructId(0),
        pkg: None,
        name: "R".to_string(),
        is_generic_template: false,
        c_name: None,
        fields: vec![
            MirField {
                name: "lo".to_string(),
                ty: MirType::Int(IntKind::Int),
                elem_rule: None,
                enters_type_param: false,
            },
            MirField {
                name: "hi".to_string(),
                ty: MirType::Int(IntKind::Int),
                elem_rule: None,
                enters_type_param: false,
            },
        ],
        is_resource: false,
        is_copy: true,
        needs_drop: false,
        rule_check_fn: None,
        rules: Vec::new(),
        ruled_fields: Vec::new(),
        cross_ruled_fields: Vec::new(),
    });
    let mut bank = FactBank::new();
    step_one(
        &mut bank,
        &assign(
            Place::local(MirLocalId(2), MirType::Struct(StructId(0))),
            Rvalue::StructLit {
                struct_id: StructId(0),
                fields: vec![
                    (0, Operand::Copy(int_place(0))),
                    (1, Operand::ConstInt(10, IntKind::Int)),
                ],
            },
        ),
        &mir,
    );
    let f0 = bank.current_var(&BaseVar::place_val(PlacePath::local(2).field(0)));
    let f1 = bank.current_var(&BaseVar::place_val(PlacePath::local(2).field(1)));
    assert!(find_bank_fact(&bank, &Ineq::diff_le(f0, val(&bank, 0), 0)).is_some());
    assert!(find_bank_fact(&bank, &Ineq::var_le(f1, 10)).is_some());
}

// Row 20: `Some(x)`, `None`, `Ok`, `Err`, `EnumLit`
#[test]
fn row_20_tagged_constructors() {
    let mut mir = empty_mir();
    mir.enums.push(MirEnum {
        id: EnumId(0),
        pkg: None,
        name: "E".to_string(),
        is_generic_template: false,
        c_name: None,
        variants: vec![
            MirEnumVariant {
                name: "A".to_string(),
                fields: Vec::new(),
            },
            MirEnumVariant {
                name: "B".to_string(),
                fields: vec![MirField {
                    name: "v".to_string(),
                    ty: MirType::Int(IntKind::Int),
                    elem_rule: None,
                    enters_type_param: false,
                }],
            },
        ],
        is_error_set: false,
        is_copy: true,
        needs_drop: false,
    });
    let mut bank = FactBank::new();
    let opt_ty = MirType::Option(Box::new(MirType::Int(IntKind::Int)));

    step_one(
        &mut bank,
        &assign(
            Place::local(MirLocalId(1), opt_ty.clone()),
            Rvalue::OptionSome(Operand::Copy(int_place(0))),
        ),
        &mir,
    );
    assert!(find_bank_fact(&bank, &Ineq::var_ge(tag(&bank, 1), 1).unwrap()).is_some());
    let pay1 = bank.current_var(&BaseVar::Payload {
        path: PlacePath::local(1),
        tag: 1,
        field_idx: 0,
        subfields: Vec::new(),
        leaf: VarLeaf::Value,
    });
    assert!(find_bank_fact(&bank, &Ineq::diff_le(pay1, val(&bank, 0), 0)).is_some());

    step_one(
        &mut bank,
        &assign(Place::local(MirLocalId(2), opt_ty), Rvalue::OptionNone),
        &mir,
    );
    assert!(find_bank_fact(&bank, &Ineq::var_le(tag(&bank, 2), 0)).is_some());

    step_one(
        &mut bank,
        &assign(
            Place::local(MirLocalId(3), MirType::Enum(EnumId(0))),
            Rvalue::EnumLit {
                enum_id: EnumId(0),
                variant_idx: 1,
                args: vec![Operand::ConstInt(9, IntKind::Int)],
            },
        ),
        &mir,
    );
    assert!(find_bank_fact(&bank, &Ineq::var_ge(tag(&bank, 3), 1).unwrap()).is_some());
    let epay = bank.current_var(&BaseVar::Payload {
        path: PlacePath::local(3),
        tag: 1,
        field_idx: 0,
        subfields: Vec::new(),
        leaf: VarLeaf::Value,
    });
    assert!(find_bank_fact(&bank, &Ineq::var_le(epay, 9)).is_some());
}

// Row 21: everything else (`RefNew`, `AddrOf` forgets addressed place)
#[test]
fn row_21_opaque_rvalue_and_addr_of_forgets_target() {
    let mir = empty_mir();
    let mut bank = FactBank::new();
    step_one(
        &mut bank,
        &assign(
            int_place(0),
            Rvalue::Use(Operand::ConstInt(5, IntKind::Int)),
        ),
        &mir,
    );
    assert!(find_bank_fact(&bank, &Ineq::var_le(val(&bank, 0), 5)).is_some());

    // Taking address of local 0 forgets its tracked value `5` (new version has only type bounds).
    step_one(
        &mut bank,
        &assign(
            Place::local(
                MirLocalId(1),
                MirType::Ptr(Box::new(MirType::Int(IntKind::Int))),
            ),
            Rvalue::Use(Operand::AddrOf(int_place(0))),
        ),
        &mir,
    );
    assert!(find_bank_fact(&bank, &Ineq::var_le(val(&bank, 0), 5)).is_none());
}

// Row 22: `Check` assumes its goal; `test assert` adds nothing
#[test]
fn row_22_check_assumes_goal_but_test_assert_adds_nothing() {
    let mir = empty_mir();
    let mut bank = FactBank::new();

    // `test assert(b)` adds nothing
    let test_stmt = MirStmt::Check {
        kind: CheckKind::TestAssert,
        span: Span::new(0, 0),
        line: 1,
        fact: Box::new(CheckFact::Assert {
            cond: Operand::Copy(bool_place(0)),
            is_test: true,
            message: Vec::new(),
            walks_list: false,
            origin: AssertOrigin::Body,
        }),
        proved: false,
        certified: false,
        check_id: 0,
        template_check_idx: None,
    };
    step_one(&mut bank, &test_stmt, &mir);
    assert!(find_bank_fact(&bank, &Ineq::var_ge(val(&bank, 0), 1).unwrap()).is_none());

    // Regular `InBounds(i, n)` adds `0 <= i` and `i < n`
    let bounds_stmt = MirStmt::Check {
        kind: CheckKind::Bounds,
        span: Span::new(0, 0),
        line: 2,
        fact: Box::new(CheckFact::InBounds {
            index: Operand::Copy(int_place(1)),
            len: Operand::Copy(int_place(2)),
        }),
        proved: false,
        certified: false,
        check_id: 0,
        template_check_idx: None,
    };
    step_one(&mut bank, &bounds_stmt, &mir);
    assert!(find_bank_fact(&bank, &Ineq::var_ge(val(&bank, 1), 0).unwrap()).is_some());
    assert!(find_bank_fact(&bank, &Ineq::diff_le(val(&bank, 1), val(&bank, 2), -1)).is_some());
}

// Row 23: `ListPush`, `ListClear`
#[test]
fn row_23_list_push_and_clear() {
    let mir = empty_mir();
    let mut bank = FactBank::new();
    let i_ty = MirType::Int(IntKind::Int);
    let xs = Place::local(
        MirLocalId(0),
        MirType::List {
            elem: Box::new(i_ty.clone()),
        },
    );
    let old_len = len(&bank, 0);

    step_one(
        &mut bank,
        &MirStmt::ListPush {
            place: xs.clone(),
            elem_ty: i_ty.clone(),
            value: Operand::ConstInt(1, IntKind::Int),
            span: Span::new(0, 0),
            line: 1,
        },
        &mir,
    );
    let after_push = len(&bank, 0);
    assert_ne!(old_len, after_push);
    let eq = Affine::var(after_push)
        .eq_ineq(
            &Affine::var(old_len)
                .checked_add(&Affine::constant(1))
                .unwrap(),
        )
        .unwrap();
    assert!(find_bank_fact(&bank, &eq).is_some());

    step_one(
        &mut bank,
        &MirStmt::ListClear {
            place: xs,
            elem_ty: i_ty,
            span: Span::new(0, 0),
            line: 2,
        },
        &mir,
    );
    assert!(find_bank_fact(&bank, &Ineq::var_le(len(&bank, 0), 0)).is_some());
}

// Row 24: `ListTruncate(n)` (guarded `n <= len` and `n >= len`)
#[test]
fn row_24_list_truncate_guarded() {
    let mir = empty_mir();
    let mut bank = FactBank::new();
    let i_ty = MirType::Int(IntKind::Int);
    let xs = Place::local(
        MirLocalId(0),
        MirType::List {
            elem: Box::new(i_ty.clone()),
        },
    );
    let old_len = len(&bank, 0);
    let g_le = bank.add_ineq(Ineq::diff_le(val(&bank, 1), old_len.clone(), 0));
    let g_ge = bank.add_ineq(Ineq::diff_le(old_len.clone(), val(&bank, 1), 0));

    step_one(
        &mut bank,
        &MirStmt::ListTruncate {
            place: xs,
            elem_ty: i_ty,
            new_len: Operand::Copy(int_place(1)),
            span: Span::new(0, 0),
            line: 1,
        },
        &mir,
    );
    let new_len = len(&bank, 0);
    assert!(find_and_use_guarded(
        &bank,
        &[FactRef::Bank(g_le)],
        &Ineq::diff_le(new_len.clone(), val(&bank, 1), 0)
    ));
    assert!(find_and_use_guarded(
        &bank,
        &[FactRef::Bank(g_ge)],
        &Ineq::diff_le(new_len, old_len, 0)
    ));
}

// Row 25: `Call` with certified summary vs without summary
#[test]
fn row_25_call_with_and_without_summary() {
    let mir = empty_mir();
    let func = empty_fn(Vec::new(), 0);
    let addr_taken = BTreeSet::new();

    // Summary: callee(0) returns `ret == param0 + 1` and writes nothing.
    let sum = LinearSummary::Live {
        writes: vec![WriteEffect::default()],
        post: vec![SummaryFact {
            guards: Vec::new(),
            body: SummaryIneq::new(
                [
                    (
                        SummaryVar::Ret {
                            fields: Vec::new(),
                            leaf: VarLeaf::Value,
                        },
                        1,
                    ),
                    (
                        SummaryVar::ParamPre {
                            param_idx: 0,
                            fields: Vec::new(),
                            leaf: VarLeaf::Value,
                        },
                        -1,
                    ),
                ],
                1,
            ),
            is_eq: true,
        }],
    };
    let empty_g = BTreeMap::new();
    let mut cert_sums = BTreeMap::new();
    cert_sums.insert(0usize, &sum);
    let sums = SummaryLookup {
        group: &empty_g,
        certified: &cert_sums,
    };

    let mut bank = FactBank::new();
    let call_with_sum = MirStmt::Call {
        dest: Some(int_place(1)),
        callee: FnId(0),
        args: vec![Operand::Copy(int_place(0))],
        arg_spans: vec![Span::new(0, 0)],
        span: Span::new(0, 0),
        line: 1,
    };
    step_stmt(&mut bank, &call_with_sum, &func, &sums, &addr_taken, &mir);
    let goal = Ineq::diff_le(val(&bank, 1), val(&bank, 0), 1);
    assert!(find_bank_fact(&bank, &goal).is_some());

    // Without summary (callee 99): forgets `mut` arg local 2.
    step_one(
        &mut bank,
        &assign(
            int_place(2),
            Rvalue::Use(Operand::ConstInt(10, IntKind::Int)),
        ),
        &mir,
    );
    let call_no_sum = MirStmt::Call {
        dest: None,
        callee: FnId(99),
        args: vec![Operand::AddrOf(int_place(2))],
        arg_spans: vec![Span::new(0, 0)],
        span: Span::new(0, 0),
        line: 2,
    };
    step_stmt(&mut bank, &call_no_sum, &func, &sums, &addr_taken, &mir);
    assert!(find_bank_fact(&bank, &Ineq::var_le(val(&bank, 2), 10)).is_none());
}

// Row 26: `CallIndirect` (`mut fn` forgets `*param` and addr-taken locals)
#[test]
fn row_26_call_indirect_mut_fn_forgets_deref_and_addr_taken() {
    let mir = empty_mir();
    let mut func = empty_fn(
        vec![
            local_decl(0, "p", MirType::Ptr(Box::new(MirType::Int(IntKind::Int)))),
            local_decl(1, "x", MirType::Int(IntKind::Int)),
            local_decl(2, "y", MirType::Int(IntKind::Int)),
            local_decl(
                3,
                "f",
                MirType::Fn {
                    is_mut: true,
                    params: Vec::new(),
                    ret: Box::new(MirType::Void),
                },
            ),
        ],
        1,
    );
    // Mark local 1 as address-taken inside the function.
    func.blocks[0].stmts.push(assign(
        Place::local(
            MirLocalId(4),
            MirType::Ptr(Box::new(MirType::Int(IntKind::Int))),
        ),
        Rvalue::Use(Operand::AddrOf(int_place(1))),
    ));
    let addr_taken = collect_addr_taken_locals(&func);
    assert!(addr_taken.contains(&1));
    assert!(!addr_taken.contains(&2));

    let empty_g = BTreeMap::new();
    let empty_c = BTreeMap::new();
    let sums = SummaryLookup {
        group: &empty_g,
        certified: &empty_c,
    };

    let mut bank = FactBank::new();
    let dp0 = Place::deref(MirLocalId(0), MirType::Int(IntKind::Int));
    step_stmt(
        &mut bank,
        &assign(dp0, Rvalue::Use(Operand::ConstInt(1, IntKind::Int))),
        &func,
        &sums,
        &addr_taken,
        &mir,
    );
    step_stmt(
        &mut bank,
        &assign(
            int_place(1),
            Rvalue::Use(Operand::ConstInt(2, IntKind::Int)),
        ),
        &func,
        &sums,
        &addr_taken,
        &mir,
    );
    step_stmt(
        &mut bank,
        &assign(
            int_place(2),
            Rvalue::Use(Operand::ConstInt(3, IntKind::Int)),
        ),
        &func,
        &sums,
        &addr_taken,
        &mir,
    );

    let call = MirStmt::CallIndirect {
        dest: None,
        callee: Operand::Copy(Place::local(
            MirLocalId(3),
            MirType::Fn {
                is_mut: true,
                params: Vec::new(),
                ret: Box::new(MirType::Void),
            },
        )),
        args: Vec::new(),
        arg_spans: Vec::new(),
        arg_modes: Vec::new(),
        ret_ty: MirType::Void,
        span: Span::new(0, 0),
        line: 5,
    };
    step_stmt(&mut bank, &call, &func, &sums, &addr_taken, &mir);

    // `*p` and address-taken `x` are forgotten; unaddressed `y == 3` survives!
    let p_var = bank.current_var(&BaseVar::place_val(PlacePath::deref(0)));
    assert!(find_bank_fact(&bank, &Ineq::var_le(p_var, 1)).is_none());
    assert!(find_bank_fact(&bank, &Ineq::var_le(val(&bank, 1), 2)).is_none());
    assert!(find_bank_fact(&bank, &Ineq::var_le(val(&bank, 2), 3)).is_some());
}

// Row 27: writes into `a[i]...` keep `len(a)` and all tracked vars
#[test]
fn row_27_indexed_write_keeps_len() {
    let mir = empty_mir();
    let mut bank = FactBank::new();
    let i_ty = MirType::Int(IntKind::Int);
    let xs = Place::local(
        MirLocalId(0),
        MirType::List {
            elem: Box::new(i_ty.clone()),
        },
    );
    let len_v = len(&bank, 0);
    bank.add_eq(Ineq::var_le(len_v.clone(), 10));

    let elem_place = Place {
        base: xs.base,
        projections: vec![Projection::Index {
            index: Operand::ConstInt(0, IntKind::Int),
            container: IndexContainer::List,
            elem_ty: i_ty,
        }],
        ty: MirType::Int(IntKind::Int),
    };
    step_one(
        &mut bank,
        &assign(elem_place, Rvalue::Use(Operand::ConstInt(99, IntKind::Int))),
        &mir,
    );
    assert_eq!(len(&bank, 0), len_v);
    assert!(find_bank_fact(&bank, &Ineq::var_le(len(&bank, 0), 10)).is_some());
}

// Row 28: loans, drops, prints, context change nothing
#[test]
fn row_28_non_value_stmts_are_noops() {
    let mir = empty_mir();
    let mut bank = FactBank::new();
    step_one(
        &mut bank,
        &assign(
            int_place(0),
            Rvalue::Use(Operand::ConstInt(7, IntKind::Int)),
        ),
        &mir,
    );
    let before = bank.facts.len();
    for stmt in [
        MirStmt::LoanStart {
            loan_id: 0,
            holder: MirLocalId(1),
            target: int_place(0),
            mutable: false,
            kind: LoanKind::With,
            span: Span::new(0, 0),
            line: 1,
        },
        MirStmt::LoanEnd(0),
        MirStmt::LiveEnd {
            local: MirLocalId(1),
        },
        MirStmt::Drop {
            place: int_place(1),
            ty: MirType::Int(IntKind::Int),
        },
        MirStmt::Print {
            parts: Vec::new(),
            to_stderr: false,
            span: Span::new(0, 0),
            line: 0,
        },
    ] {
        step_one(&mut bank, &stmt, &mir);
    }
    assert_eq!(bank.facts.len(), before);
    assert!(find_bank_fact(&bank, &Ineq::var_le(val(&bank, 0), 7)).is_some());
}

// Row 29: `Branch` adds `b = 1` on then-edge and `b = 0` on else-edge; self-assignment bumps version
#[test]
fn row_29_branch_edges_and_self_assignment_versioning() {
    let mir = empty_mir();
    let mut bank = FactBank::new();
    let v0 = val(&bank, 0);
    // `x = x + 1` keeps old `x@0` intact and binds `x@1 = x@0 + 1`.
    step_one(
        &mut bank,
        &assign(
            int_place(0),
            Rvalue::Binary {
                op: BinaryOp::Add,
                lhs: Operand::Copy(int_place(0)),
                rhs: Operand::ConstInt(1, IntKind::Int),
                operand_ty: MirType::Int(IntKind::Int),
                result_ty: MirType::Int(IntKind::Int),
            },
        ),
        &mir,
    );
    let v1 = val(&bank, 0);
    assert_ne!(v0, v1);
    let eq = Affine::var(v1)
        .eq_ineq(&Affine::var(v0).checked_add(&Affine::constant(1)).unwrap())
        .unwrap();
    assert!(find_bank_fact(&bank, &eq).is_some());

    let edges = step_terminator_edges(
        bank,
        &Terminator::Branch {
            cond: Operand::Copy(bool_place(1)),
            then_bb: BlockId(1),
            else_bb: BlockId(2),
            line: 1,
        },
        &mir,
    );
    assert_eq!(edges.len(), 2);
    assert_eq!(edges[0].0, 1);
    assert_eq!(edges[1].0, 2);
    assert!(find_bank_fact(&edges[0].1, &Ineq::var_ge(val(&edges[0].1, 1), 1).unwrap()).is_some());
    assert!(find_bank_fact(&edges[1].1, &Ineq::var_le(val(&edges[1].1, 1), 0)).is_some());
}

// Row 12b: `(p == 0, a <= b) => a <= b - 1` from `emit_eq_comparison`
#[test]
fn row_12b_eq_false_with_a_le_b_gives_a_lt_b() {
    let mir = empty_mir();
    let mut bank = FactBank::new();
    step_one(
        &mut bank,
        &assign(
            bool_place(2),
            Rvalue::Binary {
                op: BinaryOp::Eq,
                lhs: Operand::Copy(int_place(0)),
                rhs: Operand::Copy(int_place(1)),
                operand_ty: MirType::Int(IntKind::Int),
                result_ty: MirType::Bool,
            },
        ),
        &mir,
    );
    let p_is_0 = bank.add_ineq(Ineq::var_le(val(&bank, 2), 0));
    let a_le_b = bank.add_ineq(Ineq::diff_le(val(&bank, 0), val(&bank, 1), 0));
    assert!(find_and_use_guarded(
        &bank,
        &[FactRef::Bank(p_is_0), FactRef::Bank(a_le_b)],
        &Ineq::diff_le(val(&bank, 0), val(&bank, 1), -1),
    ));
}

// Row 12c: `(p == 0, b <= a) => b <= a - 1` from `emit_eq_comparison`
#[test]
fn row_12c_eq_false_with_b_le_a_gives_b_lt_a() {
    let mir = empty_mir();
    let mut bank = FactBank::new();
    step_one(
        &mut bank,
        &assign(
            bool_place(2),
            Rvalue::Binary {
                op: BinaryOp::Eq,
                lhs: Operand::Copy(int_place(0)),
                rhs: Operand::Copy(int_place(1)),
                operand_ty: MirType::Int(IntKind::Int),
                result_ty: MirType::Bool,
            },
        ),
        &mir,
    );
    let p_is_0 = bank.add_ineq(Ineq::var_le(val(&bank, 2), 0));
    let b_le_a = bank.add_ineq(Ineq::diff_le(val(&bank, 1), val(&bank, 0), 0));
    assert!(find_and_use_guarded(
        &bank,
        &[FactRef::Bank(p_is_0), FactRef::Bank(b_le_a)],
        &Ineq::diff_le(val(&bank, 1), val(&bank, 0), -1),
    ));
}

// Row 12d: false edge of `==` records `Ne(a, b)` on current versions; meets `NonZero` and `NotEqual`
#[test]
fn row_12d_eq_false_records_ne_and_meets_nonzero_and_notequal() {
    let mir = empty_mir();
    let mut bank = FactBank::new();
    step_one(
        &mut bank,
        &assign(
            bool_place(2),
            Rvalue::Binary {
                op: BinaryOp::Eq,
                lhs: Operand::Copy(int_place(0)),
                rhs: Operand::ConstInt(0, IntKind::Int),
                operand_ty: MirType::Int(IntKind::Int),
                result_ty: MirType::Bool,
            },
        ),
        &mir,
    );
    step_one(
        &mut bank,
        &assign(
            bool_place(3),
            Rvalue::Binary {
                op: BinaryOp::Eq,
                lhs: Operand::Copy(int_place(0)),
                rhs: Operand::Copy(int_place(1)),
                operand_ty: MirType::Int(IntKind::Int),
                result_ty: MirType::Bool,
            },
        ),
        &mir,
    );
    let p2_is_0 = bank.add_ineq(Ineq::var_le(val(&bank, 2), 0));
    let p3_is_0 = bank.add_ineq(Ineq::var_le(val(&bank, 3), 0));

    let nz_cert = CheckCert::ne(NeProof::FromBank {
        ne_idx: 0,
        guard_proofs: vec![Recipe::bank(p2_is_0)],
        negated: false,
        eq_proof: None,
    });
    assert!(verify_check_cert(
        &bank,
        &CheckFact::NonZero {
            kind: IntKind::Int,
            divisor: Operand::Copy(int_place(0)),
            is_rem: false,
        },
        &nz_cert,
        &mir,
    ));

    let ne_cert = CheckCert::ne(NeProof::FromBank {
        ne_idx: 1,
        guard_proofs: vec![Recipe::bank(p3_is_0)],
        negated: false,
        eq_proof: None,
    });
    assert!(verify_check_cert(
        &bank,
        &CheckFact::point_not_equal(Operand::Copy(int_place(0)), Operand::Copy(int_place(1))),
        &ne_cert,
        &mir,
    ));
}

// Row 12e: writing to `a` or `b` bumps its version and drops `Ne(a, b)`
#[test]
fn row_12e_ne_dropped_on_write_version_bump() {
    let mir = empty_mir();
    let mut bank = FactBank::new();
    step_one(
        &mut bank,
        &assign(
            bool_place(2),
            Rvalue::Binary {
                op: BinaryOp::Eq,
                lhs: Operand::Copy(int_place(0)),
                rhs: Operand::ConstInt(0, IntKind::Int),
                operand_ty: MirType::Int(IntKind::Int),
                result_ty: MirType::Bool,
            },
        ),
        &mir,
    );
    let p_is_0 = bank.add_ineq(Ineq::var_le(val(&bank, 2), 0));
    // Overwrite local 0: version bumps from 0 to a fresh version, invalidating `Ne(x@0, 0)`.
    step_one(
        &mut bank,
        &assign(int_place(0), Rvalue::Use(Operand::Copy(int_place(1)))),
        &mir,
    );
    let stale_cert = CheckCert::ne(NeProof::FromBank {
        ne_idx: 0,
        guard_proofs: vec![Recipe::bank(p_is_0)],
        negated: false,
        eq_proof: None,
    });
    assert!(
        !verify_check_cert(
            &bank,
            &CheckFact::NonZero {
                kind: IntKind::Int,
                divisor: Operand::Copy(int_place(0)),
                is_rem: false,
            },
            &stale_cert,
            &mir,
        ),
        "writing to a variable must invalidate earlier Ne facts via version bump"
    );
}

// Row 12f: `ne_bools` certifies `assert(a != b)` from a matching `Ne` fact and rejects stale operand versions
#[test]
fn row_12f_ne_bools_assert_accept_and_reject_changed_operand() {
    let mir = empty_mir();

    // Accept: `p2 = (a != b)` assumed true proves a subsequent `p3 = (a != b)` assert.
    let mut bank = FactBank::new();
    step_one(
        &mut bank,
        &assign(
            bool_place(2),
            Rvalue::Binary {
                op: BinaryOp::NotEq,
                lhs: Operand::Copy(int_place(0)),
                rhs: Operand::Copy(int_place(1)),
                operand_ty: MirType::Int(IntKind::Int),
                result_ty: MirType::Bool,
            },
        ),
        &mir,
    );
    let p2_is_1 = bank.add_ineq(Ineq::var_ge(val(&bank, 2), 1).unwrap());
    step_one(
        &mut bank,
        &assign(
            bool_place(3),
            Rvalue::Binary {
                op: BinaryOp::NotEq,
                lhs: Operand::Copy(int_place(0)),
                rhs: Operand::Copy(int_place(1)),
                operand_ty: MirType::Int(IntKind::Int),
                result_ty: MirType::Bool,
            },
        ),
        &mir,
    );
    let ok_cert = CheckCert::ne(NeProof::FromBank {
        ne_idx: 0,
        guard_proofs: vec![Recipe::bank(p2_is_1)],
        negated: false,
        eq_proof: None,
    });
    assert!(
        verify_check_cert(
            &bank,
            &CheckFact::Assert {
                cond: Operand::Copy(bool_place(3)),
                message: Vec::new(),
                is_test: false,
                walks_list: false,
                origin: denim_mir::AssertOrigin::Body,
            },
            &ok_cert,
            &mir,
        ),
        "ne_bools must accept assert(a != b) when a != b holds on the same versions"
    );

    // Reject 1: `p2 = (a != b)` is computed, then `a` changes, then `p3 = (a != b)` is assumed true;
    // proving the earlier `assert(p2)` from the post-change `Ne(a@new, b)` must be rejected.
    let mut bank_after = FactBank::new();
    step_one(
        &mut bank_after,
        &assign(
            bool_place(2),
            Rvalue::Binary {
                op: BinaryOp::NotEq,
                lhs: Operand::Copy(int_place(0)),
                rhs: Operand::Copy(int_place(1)),
                operand_ty: MirType::Int(IntKind::Int),
                result_ty: MirType::Bool,
            },
        ),
        &mir,
    );
    step_one(
        &mut bank_after,
        &assign(int_place(0), Rvalue::Use(Operand::Copy(int_place(4)))),
        &mir,
    );
    step_one(
        &mut bank_after,
        &assign(
            bool_place(3),
            Rvalue::Binary {
                op: BinaryOp::NotEq,
                lhs: Operand::Copy(int_place(0)),
                rhs: Operand::Copy(int_place(1)),
                operand_ty: MirType::Int(IntKind::Int),
                result_ty: MirType::Bool,
            },
        ),
        &mir,
    );
    let p3_is_1 = bank_after.add_ineq(Ineq::var_ge(val(&bank_after, 3), 1).unwrap());
    let wrong_new_cert = CheckCert::ne(NeProof::FromBank {
        ne_idx: 1,
        guard_proofs: vec![Recipe::bank(p3_is_1)],
        negated: false,
        eq_proof: None,
    });
    assert!(
        !verify_check_cert(
            &bank_after,
            &CheckFact::Assert {
                cond: Operand::Copy(bool_place(2)),
                message: Vec::new(),
                is_test: false,
                walks_list: false,
                origin: denim_mir::AssertOrigin::Body,
            },
            &wrong_new_cert,
            &mir,
        ),
        "ne_bools must reject assert(p2) when operand a changed after p2 = (a != b)"
    );

    // Reject 2: `p2 = (a != b)` assumed true, then `a` changes, then `p3 = (a != b)`;
    // proving `assert(p3)` from the stale pre-change `Ne(a@old, b)` must be rejected.
    let mut bank_stale = FactBank::new();
    step_one(
        &mut bank_stale,
        &assign(
            bool_place(2),
            Rvalue::Binary {
                op: BinaryOp::NotEq,
                lhs: Operand::Copy(int_place(0)),
                rhs: Operand::Copy(int_place(1)),
                operand_ty: MirType::Int(IntKind::Int),
                result_ty: MirType::Bool,
            },
        ),
        &mir,
    );
    let stale_p2_is_1 = bank_stale.add_ineq(Ineq::var_ge(val(&bank_stale, 2), 1).unwrap());
    step_one(
        &mut bank_stale,
        &assign(int_place(0), Rvalue::Use(Operand::Copy(int_place(4)))),
        &mir,
    );
    step_one(
        &mut bank_stale,
        &assign(
            bool_place(3),
            Rvalue::Binary {
                op: BinaryOp::NotEq,
                lhs: Operand::Copy(int_place(0)),
                rhs: Operand::Copy(int_place(1)),
                operand_ty: MirType::Int(IntKind::Int),
                result_ty: MirType::Bool,
            },
        ),
        &mir,
    );
    let stale_old_cert = CheckCert::ne(NeProof::FromBank {
        ne_idx: 0,
        guard_proofs: vec![Recipe::bank(stale_p2_is_1)],
        negated: false,
        eq_proof: None,
    });
    assert!(
        !verify_check_cert(
            &bank_stale,
            &CheckFact::Assert {
                cond: Operand::Copy(bool_place(3)),
                message: Vec::new(),
                is_test: false,
                walks_list: false,
                origin: denim_mir::AssertOrigin::Body,
            },
            &stale_old_cert,
            &mir,
        ),
        "ne_bools must reject assert(p3) from a stale Ne fact after operand a changed"
    );
}

// Row 10b: `a << b` with non-constant `b` in `0..=B` yields `a <= p <= (1 << B) * a`
#[test]
fn row_10b_shl_var_range_bounds_int_and_w32() {
    let mir = empty_mir();

    // Non-wrapping `int`: `a >= 0`, `0 <= b <= 16` => `a <= p <= 65536 * a`.
    let mut bank = FactBank::new();
    let a = val(&bank, 0);
    let b = val(&bank, 1);
    let g_a = bank.add_ineq(Ineq::var_ge(a.clone(), 0).unwrap());
    let g_b0 = bank.add_ineq(Ineq::var_ge(b.clone(), 0).unwrap());
    let g_b16 = bank.add_ineq(Ineq::var_le(b, 16));
    step_one(
        &mut bank,
        &assign(
            int_place(2),
            Rvalue::Binary {
                op: BinaryOp::Shl,
                lhs: Operand::Copy(int_place(0)),
                rhs: Operand::Copy(int_place(1)),
                operand_ty: MirType::Int(IntKind::Int),
                result_ty: MirType::Int(IntKind::Int),
            },
        ),
        &mir,
    );
    let p = val(&bank, 2);
    let guards = [
        FactRef::Bank(g_a),
        FactRef::Bank(g_b0),
        FactRef::Bank(g_b16),
    ];
    let goal_lo = Affine::var(a.clone()).le(&Affine::var(p.clone())).unwrap();
    assert!(find_and_use_guarded(&bank, &guards, &goal_lo));
    let goal_hi = Affine::var(p)
        .le(&Affine::var(a).checked_scale(65536).unwrap())
        .unwrap();
    assert!(find_and_use_guarded(&bank, &guards, &goal_hi));

    // Wrapping `w32`: `w32(1) << need` with `0 <= need <= 16` => `1 <= p <= 65536`.
    let mut wbank = FactBank::new();
    let need = val(&wbank, 1);
    let g_1 = wbank.add_ineq(Affine::constant(0).le(&Affine::constant(1)).unwrap());
    let g_n0 = wbank.add_ineq(Ineq::var_ge(need.clone(), 0).unwrap());
    let g_n16 = wbank.add_ineq(Ineq::var_le(need, 16));
    let g_nowrap = wbank.add_ineq(
        Affine::constant(65536)
            .le(&Affine::constant(IntKind::W32.max_value()))
            .unwrap(),
    );
    let w32_dst = Place::local(MirLocalId(2), MirType::Int(IntKind::W32));
    step_one(
        &mut wbank,
        &assign(
            w32_dst,
            Rvalue::Binary {
                op: BinaryOp::Shl,
                lhs: Operand::ConstInt(1, IntKind::W32),
                rhs: Operand::Copy(int_place(1)),
                operand_ty: MirType::Int(IntKind::W32),
                result_ty: MirType::Int(IntKind::W32),
            },
        ),
        &mir,
    );
    let wp = val(&wbank, 2);
    let wguards = [
        FactRef::Bank(g_1),
        FactRef::Bank(g_n0),
        FactRef::Bank(g_n16),
        FactRef::Bank(g_nowrap),
    ];
    assert!(find_and_use_guarded(
        &wbank,
        &wguards,
        &Ineq::var_ge(wp.clone(), 1).unwrap(),
    ));
    assert!(find_and_use_guarded(
        &wbank,
        &wguards,
        &Ineq::var_le(wp, 65536),
    ));
}

// Negative twin for Row 10b: missing `b <= B` or wrapping overflow must not unlock `p <= (1 << B) * a`.
#[test]
fn row_10c_shl_var_range_rejects_unbounded_and_wrapping_overflow() {
    let mir = empty_mir();

    // 1. Only `0 <= b <= 20` is known, so `p <= 65536 * a` (`B = 16`) must NOT be derivable.
    let mut bank = FactBank::new();
    let a = val(&bank, 0);
    let b = val(&bank, 1);
    let g_a = bank.add_ineq(Ineq::var_ge(a.clone(), 0).unwrap());
    let g_b0 = bank.add_ineq(Ineq::var_ge(b.clone(), 0).unwrap());
    let g_b20 = bank.add_ineq(Ineq::var_le(b, 20));
    step_one(
        &mut bank,
        &assign(
            int_place(2),
            Rvalue::Binary {
                op: BinaryOp::Shl,
                lhs: Operand::Copy(int_place(0)),
                rhs: Operand::Copy(int_place(1)),
                operand_ty: MirType::Int(IntKind::Int),
                result_ty: MirType::Int(IntKind::Int),
            },
        ),
        &mir,
    );
    let p = val(&bank, 2);
    let goal_hi16 = Affine::var(p)
        .le(&Affine::var(a).checked_scale(65536).unwrap())
        .unwrap();
    assert!(!find_and_use_guarded(
        &bank,
        &[
            FactRef::Bank(g_a),
            FactRef::Bank(g_b0),
            FactRef::Bank(g_b20)
        ],
        &goal_hi16,
    ));

    // 2. Wrapping `w32` with `a = 100_000`, `0 <= b <= 16`: `100_000 * 65536 > u32::MAX`,
    //    so the no-wrap guard cannot be met and `p <= 100_000 * 65536` must NOT be derivable.
    let mut wbank = FactBank::new();
    let need = val(&wbank, 1);
    let g_a = wbank.add_ineq(Affine::constant(0).le(&Affine::constant(100_000)).unwrap());
    let g_n0 = wbank.add_ineq(Ineq::var_ge(need.clone(), 0).unwrap());
    let g_n16 = wbank.add_ineq(Ineq::var_le(need, 16));
    let w32_dst = Place::local(MirLocalId(2), MirType::Int(IntKind::W32));
    step_one(
        &mut wbank,
        &assign(
            w32_dst,
            Rvalue::Binary {
                op: BinaryOp::Shl,
                lhs: Operand::ConstInt(100_000, IntKind::W32),
                rhs: Operand::Copy(int_place(1)),
                operand_ty: MirType::Int(IntKind::W32),
                result_ty: MirType::Int(IntKind::W32),
            },
        ),
        &mir,
    );
    let wp = val(&wbank, 2);
    assert!(!find_and_use_guarded(
        &wbank,
        &[
            FactRef::Bank(g_a),
            FactRef::Bank(g_n0),
            FactRef::Bank(g_n16),
            FactRef::Bank(g_a),
        ],
        &Ineq::var_le(wp, 100_000 * 65536),
    ));
}

// Row 27b: slice element writes (`out[i] = b`, both local view and `mut` param view) keep `len(out)`.
#[test]
fn row_27b_slice_elem_write_keeps_len() {
    let mir = empty_mir();
    let mut bank = FactBank::new();
    let u8_ty = MirType::Int(IntKind::U8);

    let local_len = len(&bank, 0);
    bank.add_eq(Ineq::var_le(local_len.clone(), 16));
    let deref_base = BaseVar::place_len(PlacePath::deref(1));
    let deref_len = bank.current_var(&deref_base);
    bank.add_eq(Ineq::var_le(deref_len.clone(), 32));

    for base in [
        denim_mir::PlaceBase::Local(MirLocalId(0)),
        denim_mir::PlaceBase::Deref(MirLocalId(1)),
    ] {
        let elem_place = Place {
            base,
            projections: vec![Projection::Index {
                index: Operand::Copy(int_place(2)),
                container: IndexContainer::View,
                elem_ty: u8_ty.clone(),
            }],
            ty: u8_ty.clone(),
        };
        step_one(
            &mut bank,
            &assign(elem_place, Rvalue::Use(Operand::ConstInt(7, IntKind::U8))),
            &mir,
        );
    }

    assert_eq!(len(&bank, 0), local_len);
    assert!(find_bank_fact(&bank, &Ineq::var_le(len(&bank, 0), 16)).is_some());
    assert_eq!(bank.current_var(&deref_base), deref_len);
    assert!(find_bank_fact(&bank, &Ineq::var_le(bank.current_var(&deref_base), 32)).is_some());
}

// Negative twin for Row 27b: whole-slice rebinding (`out = other`) MUST reset `len(out)`.
#[test]
fn row_27c_slice_rebind_resets_len() {
    let mir = empty_mir();
    let mut bank = FactBank::new();
    let view_ty = MirType::View {
        elem: Box::new(MirType::Int(IntKind::U8)),
    };
    let old_len = len(&bank, 0);
    bank.add_eq(Ineq::var_le(old_len.clone(), 16));

    let out_place = Place::local(MirLocalId(0), view_ty.clone());
    let other_place = Place::local(MirLocalId(1), view_ty);
    step_one(
        &mut bank,
        &assign(out_place, Rvalue::Use(Operand::Copy(other_place))),
        &mir,
    );

    assert_ne!(
        len(&bank, 0),
        old_len,
        "rebinding a slice must bump its `.len` version"
    );
    assert!(
        find_bank_fact(&bank, &Ineq::var_le(len(&bank, 0), 16)).is_none(),
        "stale `.len <= 16` bound must not survive whole-slice rebinding"
    );
}
