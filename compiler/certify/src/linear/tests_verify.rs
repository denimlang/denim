//! Unit tests for recipes, goals, hand-checked linear examples, SCC soundness,
//! corruption hook, and the `#[ignore]` growth scaling test.

use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

use denim_mir::{
    AssertOrigin, BasicBlock, BlockId, CheckFact, CheckKind, MirField, MirFn, MirLocal, MirLocalId,
    MirModule, MirStmt, MirStruct, MirType, Operand, PayloadKind, Place, Rvalue, Span, Terminator,
};
use denim_sema::{BinaryOp, FnId, IntKind, ParamMode, StructId};

use super::facts::{FactBank, Ineq, LinExpr, StateFact, StateIneq, StateTerm};
use super::goals::{CheckCert, verify_check_cert};
use super::recipe::{FactProof, FactRef, Recipe, Step, check_dead, check_recipe};
use super::summary::{
    LinearSummary, ReturnCert, SummaryFact, SummaryIneq, SummaryVar, WriteEffect,
};
use super::vars::{BaseVar, PlacePath, Var, VarLeaf};
use super::verify::{
    EdgeCert, LinearBlockCert, LinearFnCert, LinearModuleCert, certify_linear_module,
    corrupt_first_linear_fact,
};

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
        unsafe_sites: Vec::new(),
        c_bindings: Default::default(),
        exposure: Default::default(),
    }
}

fn mk_local(id: usize, name: &str, ty: MirType, is_param: bool) -> MirLocal {
    MirLocal {
        id: MirLocalId(id),
        name: name.to_string(),
        ty,
        is_param,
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

fn mk_block(id: usize, stmts: Vec<MirStmt>, terminator: Terminator) -> BasicBlock {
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

fn mk_fn(
    id: usize,
    name: impl Into<String>,
    param_count: usize,
    locals: Vec<MirLocal>,
    return_type: MirType,
    blocks: Vec<BasicBlock>,
) -> MirFn {
    MirFn {
        id: FnId(id),
        vis_pub: false,
        pkg: None,
        name: name.into(),
        owner: None,
        type_params: Vec::new(),
        is_generic_template: false,
        c_name: None,
        instantiated_from: None,
        params: (0..param_count).map(MirLocalId).collect(),
        param_modes: vec![ParamMode::Read; param_count],
        param_enters_type_param: vec![false; param_count],
        return_type,
        returns_type_param: false,
        has_declared_return_rule: false,
        return_elem_rule: None,
        is_std: false,
        int_width: denim_sema::IntWidth::Portable32Or64,
        is_test: false,
        locals,
        blocks,
        is_closure: false,
        is_own_closure: false,
        closure_captures: Vec::new(),
        is_global_init: false,
        rule_check_struct: None,
        rule_check_elem: None,
        rule_check_coll: None,
        test_assert_regions: Vec::new(),
        entry_assume_regions: Vec::new(),
        entry_facts: Vec::new(),
        written_reqs: Vec::new(),
        span: Span::new(0, 0),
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

fn check_stmt(kind: CheckKind, fact: CheckFact) -> MirStmt {
    MirStmt::Check {
        kind,
        span: Span::new(0, 0),
        line: 1,
        fact: Box::new(fact),
        proved: true,
        certified: false,
        check_id: 0,
        template_check_idx: None,
    }
}

fn bval(local: usize) -> BaseVar {
    BaseVar::place_val(PlacePath::local(local))
}

fn blen(local: usize) -> BaseVar {
    BaseVar::place_len(PlacePath::local(local))
}

fn var0(base: BaseVar) -> Var {
    Var::new(base, 0)
}

// ===========================================================================
// Recipe arithmetic tests (`Add`, `Round`, `Use`, overflow, negative weights)
// ===========================================================================

#[test]
fn recipe_add_round_use_and_rejections() {
    let mut bank = FactBank::new();
    let x = var0(bval(0));
    let y = var0(bval(1));

    // f2: 2*x - 2*y <= -1
    let mut lhs = LinExpr::term(x.clone(), 2);
    let _ = lhs.add_term(y.clone(), -2);
    let f_two = bank.add_ineq(Ineq::new(lhs, -1));

    // Round(f_two) -> x - y <= -1
    let round_recipe = Recipe::from_steps(vec![Step::Round(FactRef::Bank(f_two))]);
    assert!(check_recipe(
        &bank,
        &round_recipe,
        &Ineq::diff_le(x.clone(), y.clone(), -1)
    ));

    // Negative weight on an inequality MUST be rejected (even against its exact negation `-2x + 2y <= 1`).
    let neg_goal = Ineq::new(
        {
            let mut e = LinExpr::term(x.clone(), -2);
            let _ = e.add_term(y.clone(), 2);
            e
        },
        1,
    );
    let neg_weight = Recipe::from_steps(vec![Step::Add(vec![(FactRef::Bank(f_two), -1)])]);
    assert!(!check_recipe(&bank, &neg_weight, &neg_goal));

    // Negative weight on an EQUALITY is allowed: x == y -> y - x <= 0
    let f_eq = bank.add_eq(Ineq::diff_le(x.clone(), y.clone(), 0));
    let neg_eq = Recipe::from_steps(vec![Step::Add(vec![(FactRef::Bank(f_eq), -1)])]);
    assert!(check_recipe(
        &bank,
        &neg_eq,
        &Ineq::diff_le(y.clone(), x.clone(), 0)
    ));

    // Guarded fact cannot be cited in `Add` directly; must use `Step::Use`.
    let g = Ineq::var_ge(x.clone(), 0).unwrap();
    let f_guarded = bank.add_guarded(vec![g.clone()], Ineq::var_le(y.clone(), 5), false);
    let bad_direct = Recipe::bank(f_guarded);
    assert!(!check_recipe(
        &bank,
        &bad_direct,
        &Ineq::var_le(y.clone(), 5)
    ));
    let bad_use_wrong_guard = Recipe::from_steps(vec![Step::Use {
        fact: f_guarded,
        guard_proofs: vec![FactRef::Bank(f_two)],
    }]);
    assert!(!check_recipe(
        &bank,
        &bad_use_wrong_guard,
        &Ineq::var_le(y.clone(), 5)
    ));
    let f_g = bank.add_ineq(g);
    let good_use = Recipe::from_steps(vec![Step::Use {
        fact: f_guarded,
        guard_proofs: vec![FactRef::Bank(f_g)],
    }]);
    assert!(check_recipe(&bank, &good_use, &Ineq::var_le(y.clone(), 5)));

    // Checked `i128` overflow rejects cleanly (never panics).
    let f_big = bank.add_ineq(Ineq::var_le(x, i128::MAX));
    let overflow_recipe = Recipe::from_steps(vec![Step::Add(vec![(FactRef::Bank(f_big), 2)])]);
    assert!(!check_recipe(&bank, &overflow_recipe, &Ineq::constant(0)));
}

#[test]
fn recipe_mul_step_and_rejections() {
    let mir = empty_mir();
    let mut bank = FactBank::new();
    let n = var0(bval(0));
    let stride = var0(bval(1));
    let i = var0(bval(2));
    let len = var0(bval(3));

    let f_n_ge0 = bank.add_ineq(Ineq::var_ge(n.clone(), 0).unwrap());
    let f_n_le1024 = bank.add_ineq(Ineq::var_le(n.clone(), 1024));
    let f_s_ge1 = bank.add_ineq(Ineq::var_ge(stride.clone(), 1).unwrap());
    let f_s_le16 = bank.add_ineq(Ineq::var_le(stride.clone(), 16));
    let f_i_lt_n = bank.add_ineq(Ineq::diff_le(i.clone(), n.clone(), -1));

    let ns = Var::prod(&n, &stride).unwrap();
    let is = Var::prod(&i, &stride).unwrap();
    let f_ns_le_len = bank.add_ineq(Ineq::diff_le(ns.clone(), len.clone(), 0));

    // (n >= 0) * (stride - 1 >= 0) => -(n * stride) + n <= 0; add -(n) <= 0 => -(n * stride) <= 0.
    let ns_ge0 = Recipe::from_steps(vec![
        Step::Mul(FactRef::Bank(f_n_ge0), FactRef::Bank(f_s_ge1)),
        Step::Add(vec![(FactRef::Step(0), 1), (FactRef::Bank(f_n_ge0), 1)]),
    ]);
    assert!(check_recipe(
        &bank,
        &ns_ge0,
        &Ineq::var_ge(ns.clone(), 0).unwrap()
    ));

    // (1024 - n >= 0) * (stride - 1 >= 0) => ns - n - 1024*s <= -1024;
    // add (n <= 1024) and 1024*(s <= 16) => ns <= 16384.
    let ns_le16384 = Recipe::from_steps(vec![
        Step::Mul(FactRef::Bank(f_n_le1024), FactRef::Bank(f_s_ge1)),
        Step::Add(vec![
            (FactRef::Step(0), 1),
            (FactRef::Bank(f_n_le1024), 1),
            (FactRef::Bank(f_s_le16), 1024),
        ]),
    ]);
    assert!(check_recipe(
        &bank,
        &ns_le16384,
        &Ineq::var_le(ns.clone(), 16_384)
    ));

    // ArithNoOverflow for `n * stride` on `int` verifies directly via `Step::Mul`.
    let f_max_ge = 0; // bank[0]: -MaxInt <= -2^31 + 1
    let f_sum_eq = 1; // bank[1]: MinInt + MaxInt == -1
    let lo_recipe = Recipe::from_steps(vec![
        Step::Mul(FactRef::Bank(f_n_ge0), FactRef::Bank(f_s_ge1)),
        Step::Add(vec![
            (FactRef::Step(0), 1),
            (FactRef::Bank(f_n_ge0), 1),
            (FactRef::Bank(f_sum_eq), 1),
            (FactRef::Bank(f_max_ge), 1),
        ]),
    ]);
    let hi_recipe = Recipe::from_steps(vec![
        Step::Mul(FactRef::Bank(f_n_le1024), FactRef::Bank(f_s_ge1)),
        Step::Add(vec![
            (FactRef::Step(0), 1),
            (FactRef::Bank(f_n_le1024), 1),
            (FactRef::Bank(f_s_le16), 1024),
            (FactRef::Bank(f_max_ge), 1),
        ]),
    ]);
    assert!(verify_check_cert(
        &bank,
        &CheckFact::ArithNoOverflow {
            op: BinaryOp::Mul,
            kind: IntKind::Int,
            lhs: Operand::Copy(int_place(0)),
            rhs: Operand::Copy(int_place(1)),
        },
        &CheckCert::all(vec![lo_recipe, hi_recipe]),
        &mir,
    ));

    // (n - 1 - i >= 0) * (stride - 1 >= 0):
    // Step 0: Mul(i - n <= -1, -s <= -1) => (i*s) - (n*s) + s - i + n <= 1
    // Step 1: Add(Step 0, i - n <= -1, ns - len <= 0) => is + s - len <= 0
    // Step 2: Add(Step 1, -s <= -1) => is - len <= -1
    let is_lt_len = Recipe::from_steps(vec![
        Step::Mul(FactRef::Bank(f_i_lt_n), FactRef::Bank(f_s_ge1)),
        Step::Add(vec![
            (FactRef::Step(0), 1),
            (FactRef::Bank(f_i_lt_n), 1),
            (FactRef::Bank(f_ns_le_len), 1),
        ]),
        Step::Add(vec![(FactRef::Step(1), 1), (FactRef::Bank(f_s_ge1), 1)]),
    ]);
    assert!(check_recipe(
        &bank,
        &is_lt_len,
        &Ineq::diff_le(is.clone(), len.clone(), -1)
    ));

    // Rejection 1: multiplying a fact that already contains a product term (degree >= 3) must fail.
    let bad_cubic = Recipe::from_steps(vec![Step::Mul(
        FactRef::Bank(f_ns_le_len),
        FactRef::Bank(f_s_ge1),
    )]);
    assert!(!check_recipe(&bank, &bad_cubic, &Ineq::constant(0)));

    // Rejection 2: multiplying a guarded bank fact directly must fail.
    let f_guarded = bank.add_guarded(
        vec![Ineq::var_ge(i.clone(), 0).unwrap()],
        Ineq::var_le(i.clone(), 5),
        false,
    );
    let bad_guarded = Recipe::from_steps(vec![Step::Mul(
        FactRef::Bank(f_guarded),
        FactRef::Bank(f_s_ge1),
    )]);
    assert!(!check_recipe(&bank, &bad_guarded, &Ineq::constant(0)));

    // Rejection 3: checked i128 overflow in `Step::Mul` must reject cleanly without panicking.
    let f_huge = bank.add_ineq(Ineq::var_le(n.clone(), i128::MAX));
    let bad_overflow = Recipe::from_steps(vec![Step::Mul(
        FactRef::Bank(f_huge),
        FactRef::Bank(f_huge),
    )]);
    assert!(!check_recipe(&bank, &bad_overflow, &Ineq::constant(0)));

    // Soundness: mutating `n` bumps its version so `StateTerm::prod(n, stride)` resolves to a fresh product var.
    let st = StateIneq::new([(StateTerm::prod(bval(0), bval(1)), 1)], 16_384);
    bank.forget_path(&PlacePath::local(0));
    let after_write = st.resolve(|b| bank.current_var(b));
    assert!(!check_recipe(&bank, &ns_le16384, &after_write));
}

// ===========================================================================
// Goal tests (every CheckFact kind)
// ===========================================================================

#[test]
fn goals_cover_every_check_fact_kind() {
    let mir = empty_mir();
    let mut bank = FactBank::new();
    let x = var0(bval(0));
    let y = var0(bval(1));
    let n = var0(bval(2));

    let f_x_ge0 = bank.add_ineq(Ineq::var_ge(x.clone(), 0).unwrap());
    let f_x_lt_n = bank.add_ineq(Ineq::diff_le(x.clone(), n.clone(), -1));
    let f_x_le_y = bank.add_ineq(Ineq::diff_le(x.clone(), y.clone(), 0));
    let f_y_le_n = bank.add_ineq(Ineq::diff_le(y.clone(), n.clone(), 0));
    let f_y_ge1 = bank.add_ineq(Ineq::var_ge(y.clone(), 1).unwrap());
    let f_x_le10 = bank.add_ineq(Ineq::var_le(x.clone(), 10));
    let f_x_ge1 = bank.add_ineq(Ineq::var_ge(x.clone(), 1).unwrap());
    let f_y_le20 = bank.add_ineq(Ineq::var_le(y.clone(), 20));
    let f_x_lt_y = bank.add_ineq(Ineq::diff_le(x.clone(), y.clone(), -1));

    // InBounds
    assert!(verify_check_cert(
        &bank,
        &CheckFact::InBounds {
            index: Operand::Copy(int_place(0)),
            len: Operand::Copy(int_place(2))
        },
        &CheckCert::all(vec![Recipe::bank(f_x_ge0), Recipe::bank(f_x_lt_n)]),
        &mir
    ));
    // SliceInBounds (exclusive)
    assert!(verify_check_cert(
        &bank,
        &CheckFact::SliceInBounds {
            start: Operand::Copy(int_place(0)),
            end: Operand::Copy(int_place(1)),
            len: Operand::Copy(int_place(2)),
            inclusive: false,
        },
        &CheckCert::all(vec![
            Recipe::bank(f_x_ge0),
            Recipe::bank(f_x_le_y),
            Recipe::bank(f_y_le_n)
        ]),
        &mir
    ));
    // NonZero (branch 1: y >= 1)
    assert!(verify_check_cert(
        &bank,
        &CheckFact::NonZero {
            kind: IntKind::Int,
            divisor: Operand::Copy(int_place(1)),
            is_rem: false
        },
        &CheckCert::choice(1, Recipe::bank(f_y_ge1)),
        &mir
    ));
    // DisjointRanges point pair (branch 0: x < y)
    assert!(verify_check_cert(
        &bank,
        &CheckFact::point_not_equal(Operand::Copy(int_place(0)), Operand::Copy(int_place(1))),
        &CheckCert::choice(0, Recipe::bank(f_x_lt_y)),
        &mir
    ));
    // DisjointRanges slice pair (branch 0: 0..x disjoint from y..10 since x < y => x <= y)
    assert!(verify_check_cert(
        &bank,
        &CheckFact::DisjointRanges {
            a_start: Operand::ConstInt(0, IntKind::Int),
            a_end: Operand::Copy(int_place(0)),
            a_incl: false,
            b_start: Operand::Copy(int_place(1)),
            b_end: Operand::ConstInt(10, IntKind::Int),
            b_incl: false,
        },
        &CheckCert::choice(0, Recipe::bank(f_x_lt_y)),
        &mir
    ));
    // DivNoOverflow (branch 2: y >= 0, proved from y >= 1)
    assert!(verify_check_cert(
        &bank,
        &CheckFact::DivNoOverflow {
            kind: IntKind::Int,
            lhs: Operand::Copy(int_place(0)),
            rhs: Operand::Copy(int_place(1)),
        },
        &CheckCert::choice(2, Recipe::bank(f_y_ge1)),
        &mir
    ));
    // ShiftInRange (0 <= x <= 31 from 0 <= x <= 10)
    assert!(verify_check_cert(
        &bank,
        &CheckFact::ShiftInRange {
            kind: IntKind::I32,
            shift: Operand::Copy(int_place(0))
        },
        &CheckCert::all(vec![Recipe::bank(f_x_ge0), Recipe::bank(f_x_le10)]),
        &mir
    ));
    // ShlNoOverflow (x << 2 in i8: 4*x in -128..=127 from 0 <= x <= 10)
    assert!(verify_check_cert(
        &bank,
        &CheckFact::ShlNoOverflow {
            kind: IntKind::I8,
            lhs: Operand::Copy(int_place(0)),
            rhs: Operand::ConstInt(2, IntKind::I8),
        },
        &CheckCert::all(vec![
            Recipe::from_steps(vec![Step::Add(vec![(FactRef::Bank(f_x_ge0), 4)])]),
            Recipe::from_steps(vec![Step::Add(vec![(FactRef::Bank(f_x_le10), 4)])]),
        ]),
        &mir
    ));
    // InIntRange (x in u8: 0 <= x <= 255 from 0 <= x <= 10)
    assert!(verify_check_cert(
        &bank,
        &CheckFact::InIntRange {
            value: Operand::Copy(int_place(0)),
            from: IntKind::Int,
            to: IntKind::U8
        },
        &CheckCert::all(vec![Recipe::bank(f_x_ge0), Recipe::bank(f_x_le10)]),
        &mir
    ));
    // NegNoOverflow (x >= -127 in i8 from x >= 0)
    assert!(verify_check_cert(
        &bank,
        &CheckFact::NegNoOverflow {
            kind: IntKind::I8,
            operand: Operand::Copy(int_place(0))
        },
        &CheckCert::all(vec![Recipe::bank(f_x_ge0)]),
        &mir
    ));
    // ArithNoOverflow (x + y in i8: 0 <= x + y <= 30)
    let sum_lo = Recipe::from_steps(vec![Step::Add(vec![
        (FactRef::Bank(f_x_ge0), 1),
        (FactRef::Bank(f_y_ge1), 1),
    ])]);
    let sum_hi = Recipe::from_steps(vec![Step::Add(vec![
        (FactRef::Bank(f_x_le10), 1),
        (FactRef::Bank(f_y_le20), 1),
    ])]);
    assert!(verify_check_cert(
        &bank,
        &CheckFact::ArithNoOverflow {
            op: BinaryOp::Add,
            kind: IntKind::I8,
            lhs: Operand::Copy(int_place(0)),
            rhs: Operand::Copy(int_place(1)),
        },
        &CheckCert::all(vec![sum_lo, sum_hi]),
        &mir
    ));
    // Assert (x >= 1)
    assert!(verify_check_cert(
        &bank,
        &CheckFact::Assert {
            cond: Operand::Copy(int_place(0)),
            is_test: false,
            message: Vec::new(),
            walks_list: false,
            origin: AssertOrigin::Body,
        },
        &CheckCert::all(vec![Recipe::bank(f_x_ge1)]),
        &mir
    ));
    // Panic: rejected while bank is live; accepted once bank has contradiction.
    assert!(!verify_check_cert(
        &bank,
        &CheckFact::Panic { parts: Vec::new() },
        &CheckCert::all(vec![Recipe::bank(f_x_ge0)]),
        &mir
    ));
    let f_dead = bank.add_contradiction();
    assert!(verify_check_cert(
        &bank,
        &CheckFact::Panic { parts: Vec::new() },
        &CheckCert::all(vec![Recipe::bank(f_dead)]),
        &mir
    ));
    assert!(check_dead(&bank, &Recipe::bank(f_dead)));
}

// ===========================================================================
// Hand-check 1: loop over a list (`tests/run/48`)
// ===========================================================================

#[test]
fn hand_check_1_loop_over_list() {
    // locals: 0: xs ([]int param), 1: i (int), 2: _t0 (len), 3: _t2 (bool), 4: _t4, 5: _t5
    let xs_ty = MirType::View {
        elem: Box::new(MirType::Int(IntKind::Int)),
    };
    let func = mk_fn(
        0,
        "sum",
        1,
        vec![
            mk_local(0, "xs", xs_ty.clone(), true),
            mk_local(1, "i", MirType::Int(IntKind::Int), false),
            mk_local(2, "_t0", MirType::Int(IntKind::Int), false),
            mk_local(3, "_t2", MirType::Bool, false),
            mk_local(4, "_t4", MirType::Int(IntKind::Int), false),
            mk_local(5, "_t5", MirType::Int(IntKind::Int), false),
        ],
        MirType::Void,
        vec![
            // bb0: i = 0; _t0 = len(xs); goto bb1
            mk_block(
                0,
                vec![
                    assign(
                        int_place(1),
                        Rvalue::Use(Operand::ConstInt(0, IntKind::Int)),
                    ),
                    assign(
                        int_place(2),
                        Rvalue::Len {
                            place: Place::local(MirLocalId(0), xs_ty.clone()),
                            container: denim_mir::LenContainer::View,
                        },
                    ),
                ],
                Terminator::Goto(BlockId(1)),
            ),
            // bb1: _t2 = i < _t0; branch _t2 bb2 else bb4
            mk_block(
                1,
                vec![assign(
                    bool_place(3),
                    Rvalue::Binary {
                        op: BinaryOp::Lt,
                        lhs: Operand::Copy(int_place(1)),
                        rhs: Operand::Copy(int_place(2)),
                        operand_ty: MirType::Int(IntKind::Int),
                        result_ty: MirType::Bool,
                    },
                )],
                Terminator::Branch {
                    cond: Operand::Copy(bool_place(3)),
                    then_bb: BlockId(2),
                    else_bb: BlockId(4),
                    line: 2,
                },
            ),
            // bb2: _t4 = i; _t5 = len(xs); check InBounds(_t4, _t5); goto bb3
            mk_block(
                2,
                vec![
                    assign(int_place(4), Rvalue::Use(Operand::Copy(int_place(1)))),
                    assign(
                        int_place(5),
                        Rvalue::Len {
                            place: Place::local(MirLocalId(0), xs_ty),
                            container: denim_mir::LenContainer::View,
                        },
                    ),
                    check_stmt(
                        CheckKind::Bounds,
                        CheckFact::InBounds {
                            index: Operand::Copy(int_place(4)),
                            len: Operand::Copy(int_place(5)),
                        },
                    ),
                ],
                Terminator::Goto(BlockId(3)),
            ),
            // bb3: check i + 1 in int; i = i + 1; goto bb1
            mk_block(
                3,
                vec![
                    check_stmt(
                        CheckKind::Overflow,
                        CheckFact::ArithNoOverflow {
                            op: BinaryOp::Add,
                            kind: IntKind::Int,
                            lhs: Operand::Copy(int_place(1)),
                            rhs: Operand::ConstInt(1, IntKind::Int),
                        },
                    ),
                    assign(
                        int_place(1),
                        Rvalue::Binary {
                            op: BinaryOp::Add,
                            lhs: Operand::Copy(int_place(1)),
                            rhs: Operand::ConstInt(1, IntKind::Int),
                            operand_ty: MirType::Int(IntKind::Int),
                            result_ty: MirType::Int(IntKind::Int),
                        },
                    ),
                ],
                Terminator::Goto(BlockId(1)),
            ),
            // bb4: return
            mk_block(4, Vec::new(), Terminator::Return(None)),
        ],
    );

    let mut mir = empty_mir();
    mir.functions.push(func);

    // State facts:
    // bb0: 0 <= len(xs), len(xs) <= MAXINT
    let bb0_state = vec![
        StateFact::ineq(StateIneq::new([(blen(0), -1)], 0)),
        StateFact::ineq(StateIneq::new([(blen(0), 1), (BaseVar::MaxInt, -1)], 0)),
    ];
    // bb1: 0 <= i, i - _t0 <= 0, _t0 == len(xs), len(xs) <= MAXINT
    let bb1_state = vec![
        StateFact::ineq(StateIneq::new([(bval(1), -1)], 0)),
        StateFact::ineq(StateIneq::new([(bval(1), 1), (bval(2), -1)], 0)),
        StateFact::eq(StateIneq::new([(bval(2), 1), (blen(0), -1)], 0)),
        StateFact::ineq(StateIneq::new([(blen(0), 1), (BaseVar::MaxInt, -1)], 0)),
    ];
    // bb2 & bb3: 0 <= i, i - _t0 <= -1, _t0 == len(xs), len(xs) <= MAXINT
    let bb2_state = vec![
        StateFact::ineq(StateIneq::new([(bval(1), -1)], 0)),
        StateFact::ineq(StateIneq::new([(bval(1), 1), (bval(2), -1)], -1)),
        StateFact::eq(StateIneq::new([(bval(2), 1), (blen(0), -1)], 0)),
        StateFact::ineq(StateIneq::new([(blen(0), 1), (BaseVar::MaxInt, -1)], 0)),
    ];

    // Inspect exact bank indices via the verifier's deterministic fact order:
    // Entry bank: [0: -MAX <= -(2^31-1), 1: MIN+MAX == -1, 2: -len(xs) <= 0, 3: len(xs)-MAX <= 0, 4: len(xs)==EntryParam]
    let entry_edge = EdgeCert::live(vec![
        FactProof::single(Recipe::bank(3)),
        FactProof::single(Recipe::bank(4)),
    ]);

    // bb0 bank: [0,1: axioms, 2: -len<=0, 3: len-MAX<=0, 4..5: i type bounds, 6: i==0, 7..8: _t0 type bounds, 9: _t0==len(xs)]
    let edge_0_1 = EdgeCert::live(vec![
        FactProof::single(Recipe::bank(7)), // i == 0 => -i <= 0
        FactProof::single(Recipe::from_steps(vec![Step::Add(vec![
            (FactRef::Bank(7), 1),   // i == 0
            (FactRef::Bank(10), -1), // -_t0 + len == 0
            (FactRef::Bank(3), 1),   // -len <= 0  =>  i - _t0 <= 0
        ])])),
        FactProof::single(Recipe::bank(10)),
        FactProof::single(Recipe::bank(4)),
    ]);

    // bb1 bank: [0,1: axioms, 2: -i<=0, 3: i-_t0<=0, 4: _t0==len, 5: len-MAX<=0,
    //            6..7: _t2 in 0..=1, 8: (_t2>=1 => i-_t0<=-1), 9..11: other cmp guards, 12: _t2 == 1 (then) / 0 (else)]
    let edge_1_2 = EdgeCert::live(vec![
        FactProof::single(Recipe::bank(3)),
        FactProof::single(Recipe::from_steps(vec![Step::Use {
            fact: 9,
            guard_proofs: vec![FactRef::Bank(13)],
        }])),
        FactProof::single(Recipe::bank(5)),
        FactProof::single(Recipe::bank(6)),
    ]);
    let edge_1_4 = EdgeCert::live(Vec::new());

    // bb2 bank: [0,1: axioms, 2: -i<=0, 3: i-_t0<=-1, 4: _t0==len, 5: len-MAX<=0,
    //            6..7: _t4 bounds, 8: _t4==i, 9..10: _t5 bounds, 11: _t5==len]
    let check_bounds = CheckCert::all(vec![
        // 0 <= _t4: -_t4 + i == 0 and -i <= 0
        Recipe::from_steps(vec![Step::Add(vec![
            (FactRef::Bank(9), -1),
            (FactRef::Bank(3), 1),
        ])]),
        // _t4 - _t5 <= -1: (_t4 - i) + (i - _t0) + (_t0 - len) - (_t5 - len) <= -1
        Recipe::from_steps(vec![Step::Add(vec![
            (FactRef::Bank(9), 1),
            (FactRef::Bank(4), 1),
            (FactRef::Bank(5), 1),
            (FactRef::Bank(12), -1),
        ])]),
    ]);
    let edge_2_3 = EdgeCert::live(vec![
        FactProof::single(Recipe::bank(3)),
        FactProof::single(Recipe::bank(4)),
        FactProof::single(Recipe::bank(5)),
        FactProof::single(Recipe::bank(6)),
    ]);

    // bb3 bank before check: [0: -MAX<=-(2^31-1), 1: MIN+MAX==-1, 2: -i<=0, 3: i-_t0<=-1, 4: _t0==len, 5: len-MAX<=0]
    let check_add_ovf = CheckCert::all(vec![
        // MININT <= i + 1  (i.e. MININT - i <= 1): (MIN + MAX == -1) + (-MAX <= -(2^31-1)) + (-i <= 0)
        Recipe::from_steps(vec![Step::Add(vec![
            (FactRef::Bank(1), 1),
            (FactRef::Bank(0), 1),
            (FactRef::Bank(3), 1),
        ])]),
        // i + 1 <= MAXINT (i.e. i - MAXINT <= -1): (i - _t0 <= -1) + (_t0 - len == 0) + (len - MAX <= 0)
        Recipe::from_steps(vec![Step::Add(vec![
            (FactRef::Bank(4), 1),
            (FactRef::Bank(5), 1),
            (FactRef::Bank(6), 1),
        ])]),
    ]);
    // After check (+2 facts: 6, 7) and i = i + 1 (+2 bounds: 8, 9; 10: i@1 - i@0 == 1):
    let edge_3_1 = EdgeCert::live(vec![
        // -i@1 <= 0: -(i@1 - i@0 == 1) + (-i@0 <= 0) => -i@1 <= -1 <= 0
        FactProof::single(Recipe::from_steps(vec![Step::Add(vec![
            (FactRef::Bank(11), -1),
            (FactRef::Bank(3), 1),
        ])])),
        // i@1 - _t0 <= 0: (i@1 - i@0 == 1) + (i@0 - _t0 <= -1) => i@1 - _t0 <= 0
        FactProof::single(Recipe::from_steps(vec![Step::Add(vec![
            (FactRef::Bank(11), 1),
            (FactRef::Bank(4), 1),
        ])])),
        FactProof::single(Recipe::bank(5)),
        FactProof::single(Recipe::bank(6)),
    ]);

    let mut edges = BTreeMap::new();
    edges.insert((0, 1), edge_0_1);
    edges.insert((1, 2), edge_1_2);
    edges.insert((1, 4), edge_1_4);
    edges.insert((2, 3), edge_2_3);
    edges.insert((3, 1), edge_3_1);

    let mut checks = BTreeMap::new();
    checks.insert((2, 2), check_bounds);
    checks.insert((3, 0), check_add_ovf);

    let fc = LinearFnCert {
        blocks: vec![
            LinearBlockCert::Live(bb0_state),
            LinearBlockCert::Live(bb1_state),
            LinearBlockCert::Live(bb2_state.clone()),
            LinearBlockCert::Live(bb2_state),
            LinearBlockCert::Live(Vec::new()),
        ],
        block_ne: BTreeMap::new(),
        entry_edge,
        edges,
        unreachable_proofs: BTreeMap::new(),
        checks,
        returns: BTreeMap::new(),
        summary: None,
    };

    let mut cert = LinearModuleCert {
        scc_order: vec![vec![0]],
        functions: BTreeMap::from([(0, fc)]),
        ..LinearModuleCert::default()
    };

    let report = certify_linear_module(&mut mir, &cert);
    assert_eq!(
        report.certified_checks, 2,
        "rejections: {:?}",
        report.rejections
    );
    assert_eq!(report.rejected_checks, 0);

    // Corruption hook test: corrupting one fact rejects certification.
    assert!(corrupt_first_linear_fact(&mut cert));
    let bad = certify_linear_module(&mut mir, &cert);
    assert_eq!(bad.certified_checks, 0);
    assert_eq!(bad.rejected_checks, 2);
}

// ===========================================================================
// Hand-check 2: `&&` through a merged bool (`tests/run/49`)
// ===========================================================================

#[test]
fn hand_check_2_merged_bool_guarded_state() {
    // locals: 0: xs ([]int), 1: idx (int), 2: _t0 (bool), 3: _t1 (bool), 4: _t2 (bool), 5: _t3 (int len)
    let xs_ty = MirType::View {
        elem: Box::new(MirType::Int(IntKind::Int)),
    };
    let func = mk_fn(
        0,
        "guarded",
        2,
        vec![
            mk_local(0, "xs", xs_ty.clone(), true),
            mk_local(1, "idx", MirType::Int(IntKind::Int), true),
            mk_local(2, "_t0", MirType::Bool, false),
            mk_local(3, "_t1", MirType::Bool, false),
            mk_local(4, "_t2", MirType::Bool, false),
            mk_local(5, "_t3", MirType::Int(IntKind::Int), false),
        ],
        MirType::Void,
        vec![
            mk_block(
                0,
                vec![assign(
                    bool_place(3),
                    Rvalue::Binary {
                        op: BinaryOp::GtEq,
                        lhs: Operand::Copy(int_place(1)),
                        rhs: Operand::ConstInt(0, IntKind::Int),
                        operand_ty: MirType::Int(IntKind::Int),
                        result_ty: MirType::Bool,
                    },
                )],
                Terminator::Branch {
                    cond: Operand::Copy(bool_place(3)),
                    then_bb: BlockId(2),
                    else_bb: BlockId(3),
                    line: 1,
                },
            ),
            mk_block(1, Vec::new(), Terminator::Return(None)),
            mk_block(
                2,
                vec![
                    assign(
                        int_place(5),
                        Rvalue::Len {
                            place: Place::local(MirLocalId(0), xs_ty.clone()),
                            container: denim_mir::LenContainer::View,
                        },
                    ),
                    assign(
                        bool_place(4),
                        Rvalue::Binary {
                            op: BinaryOp::Lt,
                            lhs: Operand::Copy(int_place(1)),
                            rhs: Operand::Copy(int_place(5)),
                            operand_ty: MirType::Int(IntKind::Int),
                            result_ty: MirType::Bool,
                        },
                    ),
                    assign(bool_place(2), Rvalue::Use(Operand::Copy(bool_place(4)))),
                ],
                Terminator::Goto(BlockId(4)),
            ),
            mk_block(
                3,
                vec![assign(
                    bool_place(2),
                    Rvalue::Use(Operand::ConstBool(false)),
                )],
                Terminator::Goto(BlockId(4)),
            ),
            mk_block(
                4,
                Vec::new(),
                Terminator::Branch {
                    cond: Operand::Copy(bool_place(2)),
                    then_bb: BlockId(5),
                    else_bb: BlockId(1),
                    line: 4,
                },
            ),
            mk_block(
                5,
                vec![
                    assign(
                        int_place(5),
                        Rvalue::Len {
                            place: Place::local(MirLocalId(0), xs_ty),
                            container: denim_mir::LenContainer::View,
                        },
                    ),
                    check_stmt(
                        CheckKind::Bounds,
                        CheckFact::InBounds {
                            index: Operand::Copy(int_place(1)),
                            len: Operand::Copy(int_place(5)),
                        },
                    ),
                ],
                Terminator::Goto(BlockId(1)),
            ),
        ],
    );

    let mut mir = empty_mir();
    mir.functions.push(func);

    let guard_t0 = StateIneq::new([(bval(2), -1)], -1); // _t0 >= 1
    let bb4_state = vec![
        StateFact::guarded(
            vec![guard_t0.clone()],
            StateIneq::new([(bval(1), -1)], 0),
            false,
        ),
        StateFact::guarded(
            vec![guard_t0],
            StateIneq::new([(bval(1), 1), (blen(0), -1)], -1),
            false,
        ),
    ];
    let bb5_state = vec![
        StateFact::ineq(StateIneq::new([(bval(1), -1)], 0)),
        StateFact::ineq(StateIneq::new([(bval(1), 1), (blen(0), -1)], -1)),
    ];

    // bb0: [0,1: axioms, 2..3: _t1 bounds, 4: (_t1>=1 => 0<=idx), 5..7: other cmp, 8: _t1==1/0]
    let edge_0_2 = EdgeCert::live(vec![FactProof::single(Recipe::from_steps(vec![
        Step::Use {
            fact: 5,
            guard_proofs: vec![FactRef::Bank(9)],
        },
    ]))]);
    let edge_0_3 = EdgeCert::live(Vec::new());

    // bb2: [0,1: axioms, 2: -idx<=0, 3..4: _t3 bounds, 5: _t3==len(xs), 6..7: _t2 bounds,
    //       8: (_t2>=1 => idx-_t3<=-1), 9..11: other cmp, 12..13: _t0 bounds, 14: _t0==_t2]
    // When proving bb4's guarded facts, guard `_t0 >= 1` is pushed at bank index 15!
    let edge_2_4 = EdgeCert::live(vec![
        FactProof::single(Recipe::bank(3)), // -idx <= 0 directly
        FactProof::single(Recipe::from_steps(vec![
            // Step 0: _t2 >= 1 from (_t0 - _t2 == 0) + (-_t0 <= -1)
            Step::Add(vec![(FactRef::Bank(15), 1), (FactRef::Bank(16), 1)]),
            // Step 1: Use fact 8 (_t2 >= 1 => idx - _t3 <= -1)
            Step::Use {
                fact: 9,
                guard_proofs: vec![FactRef::Step(0)],
            },
            // Step 2: idx - len(xs) <= -1 from (idx - _t3 <= -1) + (_t3 - len(xs) == 0)
            Step::Add(vec![(FactRef::Step(1), 1), (FactRef::Bank(6), 1)]),
        ])),
    ]);

    // bb3: [0,1: axioms, 2..3: _t0 bounds, 4: _t0 == 0]; guard `-_t0 <= -1` pushed at index 5!
    // Sum (_t0 == 0) + (-_t0 <= -1) => 0 <= -1 (vacuously proves both guarded facts!).
    let vacuous = Recipe::from_steps(vec![Step::Add(vec![
        (FactRef::Bank(5), 1),
        (FactRef::Bank(6), 1),
    ])]);
    let edge_3_4 = EdgeCert::live(vec![
        FactProof::single(vacuous.clone()),
        FactProof::single(vacuous),
    ]);

    // bb4: [0,1: axioms, 2: guarded idx>=0, 3: guarded idx-len<=-1, 4: _t0==1/0]
    let edge_4_5 = EdgeCert::live(vec![
        FactProof::single(Recipe::from_steps(vec![Step::Use {
            fact: 3,
            guard_proofs: vec![FactRef::Bank(5)],
        }])),
        FactProof::single(Recipe::from_steps(vec![Step::Use {
            fact: 4,
            guard_proofs: vec![FactRef::Bank(5)],
        }])),
    ]);
    let edge_4_1 = EdgeCert::live(Vec::new());

    // bb5: [0,1: axioms, 2: -idx<=0, 3: idx-len<=-1, 4..5: _t3 bounds, 6: _t3==len]
    let check_bounds = CheckCert::all(vec![
        Recipe::bank(3),
        Recipe::from_steps(vec![Step::Add(vec![
            (FactRef::Bank(4), 1),
            (FactRef::Bank(7), -1),
        ])]),
    ]);

    let mut edges = BTreeMap::new();
    edges.insert((0, 2), edge_0_2);
    edges.insert((0, 3), edge_0_3);
    edges.insert((2, 4), edge_2_4);
    edges.insert((3, 4), edge_3_4);
    edges.insert((4, 5), edge_4_5);
    edges.insert((4, 1), edge_4_1);
    edges.insert((5, 1), EdgeCert::live(Vec::new()));

    let fc = LinearFnCert {
        blocks: vec![
            LinearBlockCert::Live(Vec::new()),
            LinearBlockCert::Live(Vec::new()),
            LinearBlockCert::Live(vec![StateFact::ineq(StateIneq::new([(bval(1), -1)], 0))]),
            LinearBlockCert::Live(Vec::new()),
            LinearBlockCert::Live(bb4_state),
            LinearBlockCert::Live(bb5_state),
        ],
        block_ne: BTreeMap::new(),
        entry_edge: EdgeCert::live(Vec::new()),
        edges,
        unreachable_proofs: BTreeMap::new(),
        checks: BTreeMap::from([((5, 1), check_bounds)]),
        returns: BTreeMap::new(),
        summary: None,
    };

    let cert = LinearModuleCert {
        scc_order: vec![vec![0]],
        functions: BTreeMap::from([(0, fc)]),
        ..LinearModuleCert::default()
    };

    let report = certify_linear_module(&mut mir, &cert);
    assert_eq!(
        report.certified_checks, 1,
        "rejections: {:?}",
        report.rejections
    );
    assert_eq!(report.rejected_checks, 0);
}

// ===========================================================================
// Hand-check 3: binary search (`tests/run/26`), the midpoint with Round
// ===========================================================================

#[test]
fn hand_check_3_binary_search_midpoint_with_round() {
    // locals: 0: xs ([]int), 1: lo, 2: hi, 3: _t0 (bool), 4: _t2 (hi-lo), 5: _t1 (_t2/2), 6: mid, 7: _t5 (len)
    let xs_ty = MirType::View {
        elem: Box::new(MirType::Int(IntKind::Int)),
    };
    let func = mk_fn(
        0,
        "bsearch",
        1,
        vec![
            mk_local(0, "xs", xs_ty.clone(), true),
            mk_local(1, "lo", MirType::Int(IntKind::Int), false),
            mk_local(2, "hi", MirType::Int(IntKind::Int), false),
            mk_local(3, "_t0", MirType::Bool, false),
            mk_local(4, "_t2", MirType::Int(IntKind::Int), false),
            mk_local(5, "_t1", MirType::Int(IntKind::Int), false),
            mk_local(6, "mid", MirType::Int(IntKind::Int), false),
            mk_local(7, "_t5", MirType::Int(IntKind::Int), false),
        ],
        MirType::Void,
        vec![
            mk_block(
                0,
                vec![
                    assign(
                        int_place(1),
                        Rvalue::Use(Operand::ConstInt(0, IntKind::Int)),
                    ),
                    assign(
                        int_place(2),
                        Rvalue::Len {
                            place: Place::local(MirLocalId(0), xs_ty.clone()),
                            container: denim_mir::LenContainer::View,
                        },
                    ),
                ],
                Terminator::Goto(BlockId(1)),
            ),
            mk_block(
                1,
                vec![assign(
                    bool_place(3),
                    Rvalue::Binary {
                        op: BinaryOp::Lt,
                        lhs: Operand::Copy(int_place(1)),
                        rhs: Operand::Copy(int_place(2)),
                        operand_ty: MirType::Int(IntKind::Int),
                        result_ty: MirType::Bool,
                    },
                )],
                Terminator::Branch {
                    cond: Operand::Copy(bool_place(3)),
                    then_bb: BlockId(2),
                    else_bb: BlockId(3),
                    line: 2,
                },
            ),
            mk_block(
                2,
                vec![
                    assign(
                        int_place(4),
                        Rvalue::Binary {
                            op: BinaryOp::Sub,
                            lhs: Operand::Copy(int_place(2)),
                            rhs: Operand::Copy(int_place(1)),
                            operand_ty: MirType::Int(IntKind::Int),
                            result_ty: MirType::Int(IntKind::Int),
                        },
                    ),
                    assign(
                        int_place(5),
                        Rvalue::Binary {
                            op: BinaryOp::Div,
                            lhs: Operand::Copy(int_place(4)),
                            rhs: Operand::ConstInt(2, IntKind::Int),
                            operand_ty: MirType::Int(IntKind::Int),
                            result_ty: MirType::Int(IntKind::Int),
                        },
                    ),
                    assign(
                        int_place(6),
                        Rvalue::Binary {
                            op: BinaryOp::Add,
                            lhs: Operand::Copy(int_place(1)),
                            rhs: Operand::Copy(int_place(5)),
                            operand_ty: MirType::Int(IntKind::Int),
                            result_ty: MirType::Int(IntKind::Int),
                        },
                    ),
                    assign(
                        int_place(7),
                        Rvalue::Len {
                            place: Place::local(MirLocalId(0), xs_ty),
                            container: denim_mir::LenContainer::View,
                        },
                    ),
                    check_stmt(
                        CheckKind::Bounds,
                        CheckFact::InBounds {
                            index: Operand::Copy(int_place(6)),
                            len: Operand::Copy(int_place(7)),
                        },
                    ),
                    assign(
                        int_place(1),
                        Rvalue::Binary {
                            op: BinaryOp::Add,
                            lhs: Operand::Copy(int_place(6)),
                            rhs: Operand::ConstInt(1, IntKind::Int),
                            operand_ty: MirType::Int(IntKind::Int),
                            result_ty: MirType::Int(IntKind::Int),
                        },
                    ),
                ],
                Terminator::Goto(BlockId(1)),
            ),
            mk_block(3, Vec::new(), Terminator::Return(None)),
        ],
    );

    let mut mir = empty_mir();
    mir.functions.push(func);

    let bb0_state = vec![StateFact::ineq(StateIneq::new([(blen(0), -1)], 0))];
    // bb1: 0 <= lo, lo - hi <= 0, hi - len(xs) <= 0
    let bb1_state = vec![
        StateFact::ineq(StateIneq::new([(bval(1), -1)], 0)),
        StateFact::ineq(StateIneq::new([(bval(1), 1), (bval(2), -1)], 0)),
        StateFact::ineq(StateIneq::new([(bval(2), 1), (blen(0), -1)], 0)),
    ];
    // bb2: 0 <= lo, lo - hi <= -1, hi - len(xs) <= 0
    let bb2_state = vec![
        StateFact::ineq(StateIneq::new([(bval(1), -1)], 0)),
        StateFact::ineq(StateIneq::new([(bval(1), 1), (bval(2), -1)], -1)),
        StateFact::ineq(StateIneq::new([(bval(2), 1), (blen(0), -1)], 0)),
    ];

    // Entry: [0,1: axioms, 2: -len<=0, 3: len-MAX<=0, 4: len==EntryParam]
    let entry_edge = EdgeCert::live(vec![FactProof::single(Recipe::bank(3))]);
    // bb0: [0,1: axioms, 2: -len<=0, 3..4: lo bounds, 5: lo==0, 6..7: hi bounds, 8: hi==len]
    let edge_0_1 = EdgeCert::live(vec![
        FactProof::single(Recipe::bank(6)),
        FactProof::single(Recipe::from_steps(vec![Step::Add(vec![
            (FactRef::Bank(6), 1),  // lo == 0
            (FactRef::Bank(9), -1), // -hi + len == 0
            (FactRef::Bank(3), 1),  // -len <= 0  => lo - hi <= 0
        ])])),
        FactProof::single(Recipe::bank(9)),
    ]);
    // bb1: [0,1: axioms, 2: -lo<=0, 3: lo-hi<=0, 4: hi-len<=0, 5..6: _t0 bounds, 7: (_t0>=1 => lo-hi<=-1), ..., 11: _t0==1]
    let edge_1_2 = EdgeCert::live(vec![
        FactProof::single(Recipe::bank(3)),
        FactProof::single(Recipe::from_steps(vec![Step::Use {
            fact: 8,
            guard_proofs: vec![FactRef::Bank(12)],
        }])),
        FactProof::single(Recipe::bank(5)),
    ]);

    // bb2 indices:
    // 0,1: axioms; 2: -lo<=0; 3: lo-hi<=-1; 4: hi-len<=0
    // 5,6: _t2 bounds; 7: _t2 - hi + lo == 0
    // 8,9: _t1 bounds;
    // 10: guard(-_t2<=0): 2*_t1 - _t2 <= 0
    // 11: guard(-_t2<=0): _t2 - 2*_t1 <= 1
    // 12,13: _t2<=0 mirror
    // 14: guard(-_t2<=0, 1<=2): -_t1 <= 0
    // 15: guard(-_t2<=0, 1<=2): _t1 - _t2 <= 0
    // 16: guard(1<=_t2, 2<=2): _t1 - _t2 <= -1
    // 17,18: mid bounds; 19: mid - lo - _t1 == 0
    // 20,21: _t5 bounds; 22: _t5 - len == 0
    // Check InBounds(mid, _t5):
    // 0 <= mid: guard -_t2 <= 0 from (lo - hi <= -1) + (_t2 - hi + lo == 0) * -1 => -_t2 <= -1 <= 0!
    let check_mid = CheckCert::all(vec![
        // 0 <= mid (-mid <= 0):
        Recipe::from_steps(vec![
            // Step 0: -_t2 <= -1 from (lo - hi <= -1) - (_t2 - hi + lo == 0)
            Step::Add(vec![(FactRef::Bank(4), 1), (FactRef::Bank(8), -1)]),
            // Step 1: 0 <= 0 (for 1 <= 2, which is 0 <= 1)
            Step::Add(Vec::new()),
            // Step 2: Use fact 14 (-_t1 <= 0)
            Step::Use {
                fact: 15,
                guard_proofs: vec![FactRef::Step(0), FactRef::Step(1)],
            },
            // Step 3: -mid <= 0 from -(mid - lo - _t1 == 0) + (-lo <= 0) + (-_t1 <= 0)
            Step::Add(vec![
                (FactRef::Bank(20), -1),
                (FactRef::Bank(3), 1),
                (FactRef::Step(2), 1),
            ]),
        ]),
        // mid - _t5 <= -1: exact sum for binary-search midpoint + Round
        Recipe::from_steps(vec![
            // Step 0: -_t2 <= -1
            Step::Add(vec![(FactRef::Bank(4), 1), (FactRef::Bank(8), -1)]),
            // Step 1: Use fact 10 (2*_t1 - _t2 <= 0)
            Step::Use {
                fact: 11,
                guard_proofs: vec![FactRef::Step(0)],
            },
            // Step 2: 2*mid - 2*_t5 <= -1
            Step::Add(vec![
                (FactRef::Bank(20), 2),  // 2*mid - 2*lo - 2*_t1 == 0
                (FactRef::Step(1), 1),   // 2*_t1 - _t2 <= 0
                (FactRef::Bank(8), 1),   // _t2 - hi + lo == 0
                (FactRef::Bank(4), 1),   // lo - hi <= -1
                (FactRef::Bank(5), 2),   // 2*hi - 2*len <= 0
                (FactRef::Bank(23), -2), // -2*_t5 + 2*len == 0
            ]),
            // Step 3: Round -> mid - _t5 <= -1!
            Step::Round(FactRef::Step(2)),
        ]),
    ]);

    // After check (+2 facts: 23: -mid<=0, 24: mid-_t5<=-1) and lo = mid + 1 (+2 bounds: 25, 26; 27: lo@1 - mid == 1):
    let edge_2_1 = EdgeCert::live(vec![
        // -lo@1 <= 0: -(lo@1 - mid == 1) + (-mid <= 0) => -lo@1 <= -1 <= 0
        FactProof::single(Recipe::from_steps(vec![Step::Add(vec![
            (FactRef::Bank(28), -1),
            (FactRef::Bank(24), 1),
        ])])),
        // lo@1 - hi <= 0: first prove mid - hi <= -1 via Round, then add (lo@1 - mid == 1)!
        FactProof::single(Recipe::from_steps(vec![
            Step::Add(vec![(FactRef::Bank(4), 1), (FactRef::Bank(8), -1)]),
            Step::Use {
                fact: 11,
                guard_proofs: vec![FactRef::Step(0)],
            },
            // 2*mid - 2*hi <= -1
            Step::Add(vec![
                (FactRef::Bank(20), 2),
                (FactRef::Step(1), 1),
                (FactRef::Bank(8), 1),
                (FactRef::Bank(4), 1),
            ]),
            // Round -> mid - hi <= -1
            Step::Round(FactRef::Step(2)),
            // (lo@1 - mid == 1) + (mid - hi <= -1) => lo@1 - hi <= 0!
            Step::Add(vec![(FactRef::Bank(28), 1), (FactRef::Step(3), 1)]),
        ])),
        FactProof::single(Recipe::bank(5)),
    ]);

    let fc = LinearFnCert {
        blocks: vec![
            LinearBlockCert::Live(bb0_state),
            LinearBlockCert::Live(bb1_state),
            LinearBlockCert::Live(bb2_state),
            LinearBlockCert::Live(Vec::new()),
        ],
        block_ne: BTreeMap::new(),
        entry_edge,
        edges: BTreeMap::from([
            ((0, 1), edge_0_1),
            ((1, 2), edge_1_2),
            ((1, 3), EdgeCert::live(Vec::new())),
            ((2, 1), edge_2_1),
        ]),
        unreachable_proofs: BTreeMap::new(),
        checks: BTreeMap::from([((2, 4), check_mid)]),
        returns: BTreeMap::new(),
        summary: None,
    };

    let cert = LinearModuleCert {
        scc_order: vec![vec![0]],
        functions: BTreeMap::from([(0, fc)]),
        ..LinearModuleCert::default()
    };
    let report = certify_linear_module(&mut mir, &cert);
    assert_eq!(
        report.certified_checks, 1,
        "rejections: {:?}",
        report.rejections
    );
    assert_eq!(report.rejected_checks, 0);
}

// ===========================================================================
// Hand-check 4: summary through `Option` (`tests/run/124`)
// ===========================================================================

#[test]
fn hand_check_4_option_summary_and_write_effect() {
    // Struct Parser { f0: int, f1: int (toknext) }
    // Callee 0: alloc_token(mut self: *Parser, mut tokens: *[]int) -> Option[int]
    //   checks 0 <= *self.f1 < len(*tokens), increments *self.f1, returns Some(idx) or None.
    //   Summary: writes only `*self.f1`; guarded by `tag(ret) == 1`: 0 <= payload_1(ret).0 < len(*tokens).
    // Caller 1: emit_token(mut self: *Parser, mut tokens: *[]int)
    //   assumes *self.f0 >= 0; calls ret = alloc_token(&*self, &*tokens);
    //   checks tag(ret) == 1 -> reads idx = payload_1(ret).0 -> checks InBounds(idx, len(*tokens))
    //   AND asserts *self.f0 >= 0 (survives because alloc_token writes only f1!).
    let mut mir = empty_mir();
    mir.structs.push(MirStruct {
        id: StructId(0),
        pkg: None,
        name: "Parser".to_string(),
        is_generic_template: false,
        c_name: None,
        fields: vec![
            MirField {
                name: "pos".to_string(),
                ty: MirType::Int(IntKind::Int),
                elem_rule: None,
                enters_type_param: false,
            },
            MirField {
                name: "toknext".to_string(),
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
        eq_fn: None,
        drop_fn: None,
        declares_drop: false,
        clone_fn: None,
        try_clone_fn: None,
    });
    let parser_ty = MirType::Struct(StructId(0));
    let toks_ty = MirType::View {
        elem: Box::new(MirType::Int(IntKind::Int)),
    };
    let opt_int = MirType::Option(Box::new(MirType::Int(IntKind::Int)));

    let self_f1 = Place {
        base: denim_mir::PlaceBase::Deref(MirLocalId(0)),
        projections: vec![denim_mir::Projection::Field {
            struct_id: StructId(0),
            field_idx: 1,
            field_ty: MirType::Int(IntKind::Int),
        }],
        ty: MirType::Int(IntKind::Int),
    };
    let self_f0 = Place {
        base: denim_mir::PlaceBase::Deref(MirLocalId(0)),
        projections: vec![denim_mir::Projection::Field {
            struct_id: StructId(0),
            field_idx: 0,
            field_ty: MirType::Int(IntKind::Int),
        }],
        ty: MirType::Int(IntKind::Int),
    };
    let deref_toks = Place::deref(MirLocalId(1), toks_ty.clone());

    let callee = mk_fn(
        0,
        "alloc_token",
        2,
        vec![
            mk_local(0, "self", MirType::Ptr(Box::new(parser_ty.clone())), true),
            mk_local(1, "tokens", MirType::Ptr(Box::new(toks_ty.clone())), true),
            mk_local(2, "c0", MirType::Bool, false),
            mk_local(3, "c1", MirType::Bool, false),
            mk_local(4, "tlen", MirType::Int(IntKind::Int), false),
            mk_local(5, "idx", MirType::Int(IntKind::Int), false),
            mk_local(6, "ret", opt_int.clone(), false),
        ],
        opt_int.clone(),
        vec![
            mk_block(
                0,
                vec![assign(
                    bool_place(2),
                    Rvalue::Binary {
                        op: BinaryOp::GtEq,
                        lhs: Operand::Copy(self_f1.clone()),
                        rhs: Operand::ConstInt(0, IntKind::Int),
                        operand_ty: MirType::Int(IntKind::Int),
                        result_ty: MirType::Bool,
                    },
                )],
                Terminator::Branch {
                    cond: Operand::Copy(bool_place(2)),
                    then_bb: BlockId(1),
                    else_bb: BlockId(3),
                    line: 1,
                },
            ),
            mk_block(
                1,
                vec![
                    assign(
                        int_place(4),
                        Rvalue::Len {
                            place: deref_toks.clone(),
                            container: denim_mir::LenContainer::View,
                        },
                    ),
                    assign(
                        bool_place(3),
                        Rvalue::Binary {
                            op: BinaryOp::Lt,
                            lhs: Operand::Copy(self_f1.clone()),
                            rhs: Operand::Copy(int_place(4)),
                            operand_ty: MirType::Int(IntKind::Int),
                            result_ty: MirType::Bool,
                        },
                    ),
                ],
                Terminator::Branch {
                    cond: Operand::Copy(bool_place(3)),
                    then_bb: BlockId(2),
                    else_bb: BlockId(3),
                    line: 2,
                },
            ),
            mk_block(
                2,
                vec![
                    assign(int_place(5), Rvalue::Use(Operand::Copy(self_f1.clone()))),
                    assign(
                        self_f1.clone(),
                        Rvalue::Binary {
                            op: BinaryOp::Add,
                            lhs: Operand::Copy(int_place(5)),
                            rhs: Operand::ConstInt(1, IntKind::Int),
                            operand_ty: MirType::Int(IntKind::Int),
                            result_ty: MirType::Int(IntKind::Int),
                        },
                    ),
                    assign(
                        Place::local(MirLocalId(6), opt_int.clone()),
                        Rvalue::OptionSome(Operand::Copy(int_place(5))),
                    ),
                ],
                Terminator::Return(Some(Operand::Copy(Place::local(
                    MirLocalId(6),
                    opt_int.clone(),
                )))),
            ),
            mk_block(
                3,
                vec![assign(
                    Place::local(MirLocalId(6), opt_int.clone()),
                    Rvalue::OptionNone,
                )],
                Terminator::Return(Some(Operand::Copy(Place::local(
                    MirLocalId(6),
                    opt_int.clone(),
                )))),
            ),
        ],
    );

    let caller = mk_fn(
        1,
        "emit_token",
        2,
        vec![
            mk_local(0, "self", MirType::Ptr(Box::new(parser_ty.clone())), true),
            mk_local(1, "tokens", MirType::Ptr(Box::new(toks_ty.clone())), true),
            mk_local(2, "_t8", opt_int.clone(), false),
            mk_local(3, "_t9", MirType::Int(IntKind::I32), false),
            mk_local(4, "_t10", MirType::Bool, false),
            mk_local(5, "idx", MirType::Int(IntKind::Int), false),
            mk_local(6, "tlen", MirType::Int(IntKind::Int), false),
            mk_local(7, "cpos", MirType::Bool, false),
        ],
        MirType::Void,
        vec![
            mk_block(
                0,
                vec![
                    MirStmt::Check {
                        kind: CheckKind::Bounds,
                        span: Span::new(0, 0),
                        line: 1,
                        fact: Box::new(CheckFact::InIntRange {
                            value: Operand::Copy(self_f0.clone()),
                            from: IntKind::Int,
                            to: IntKind::U32,
                        }),
                        proved: false,
                        certified: false,
                        check_id: 0,
                        template_check_idx: None,
                    },
                    MirStmt::Call {
                        dest: Some(Place::local(MirLocalId(2), opt_int.clone())),
                        callee: FnId(0),
                        args: vec![
                            Operand::AddrOf(Place::deref(MirLocalId(0), parser_ty)),
                            Operand::AddrOf(deref_toks.clone()),
                        ],
                        arg_spans: vec![Span::new(0, 0), Span::new(0, 0)],
                        span: Span::new(0, 0),
                        line: 2,
                    },
                    assign(
                        Place::local(MirLocalId(3), MirType::Int(IntKind::I32)),
                        Rvalue::ReadTag(Place::local(MirLocalId(2), opt_int.clone())),
                    ),
                    assign(
                        bool_place(4),
                        Rvalue::Binary {
                            op: BinaryOp::Eq,
                            lhs: Operand::Copy(Place::local(
                                MirLocalId(3),
                                MirType::Int(IntKind::I32),
                            )),
                            rhs: Operand::ConstInt(1, IntKind::I32),
                            operand_ty: MirType::Int(IntKind::I32),
                            result_ty: MirType::Bool,
                        },
                    ),
                ],
                Terminator::Branch {
                    cond: Operand::Copy(bool_place(4)),
                    then_bb: BlockId(1),
                    else_bb: BlockId(2),
                    line: 3,
                },
            ),
            mk_block(
                1,
                vec![
                    assign(
                        int_place(5),
                        Rvalue::ReadPayload {
                            place: Place::local(MirLocalId(2), opt_int),
                            kind: PayloadKind::OptionSome,
                            field_idx: 0,
                            move_out: false,
                        },
                    ),
                    assign(
                        int_place(6),
                        Rvalue::Len {
                            place: deref_toks,
                            container: denim_mir::LenContainer::View,
                        },
                    ),
                    check_stmt(
                        CheckKind::Bounds,
                        CheckFact::InBounds {
                            index: Operand::Copy(int_place(5)),
                            len: Operand::Copy(int_place(6)),
                        },
                    ),
                    check_stmt(
                        CheckKind::ConvRange,
                        CheckFact::InIntRange {
                            value: Operand::Copy(self_f0),
                            from: IntKind::Int,
                            to: IntKind::U32,
                        },
                    ),
                ],
                Terminator::Return(None),
            ),
            mk_block(2, Vec::new(), Terminator::Return(None)),
        ],
    );

    mir.functions.push(callee);
    mir.functions.push(caller);

    let tag_ret_1 = SummaryIneq::new(
        [(
            SummaryVar::Ret {
                fields: Vec::new(),
                leaf: VarLeaf::Tag,
            },
            -1,
        )],
        -1,
    );
    let summary = LinearSummary::Live {
        writes: vec![
            WriteEffect {
                full: false,
                fields: BTreeSet::from([vec![1]]),
                len_or_tag: false,
            },
            WriteEffect::default(),
        ],
        post: vec![
            SummaryFact {
                guards: vec![tag_ret_1.clone()],
                body: SummaryIneq::new(
                    [(
                        SummaryVar::RetPayload {
                            tag: 1,
                            field_idx: 0,
                            subfields: Vec::new(),
                            leaf: VarLeaf::Value,
                        },
                        -1,
                    )],
                    0,
                ),
                is_eq: false,
            },
            SummaryFact {
                guards: vec![tag_ret_1],
                body: SummaryIneq::new(
                    [
                        (
                            SummaryVar::RetPayload {
                                tag: 1,
                                field_idx: 0,
                                subfields: Vec::new(),
                                leaf: VarLeaf::Value,
                            },
                            1,
                        ),
                        (
                            SummaryVar::ParamPost {
                                param_idx: 1,
                                fields: Vec::new(),
                                leaf: VarLeaf::Len,
                            },
                            -1,
                        ),
                    ],
                    -1,
                ),
                is_eq: false,
            },
        ],
    };

    let sf1_base = BaseVar::place_val(PlacePath::deref(0).field(1));
    let sf0_base = BaseVar::place_val(PlacePath::deref(0).field(0));
    let toks_len_base = BaseVar::place_len(PlacePath::deref(1));

    // Callee cert:
    // bb0: [0,1: axioms, 2..3: c0 bounds, 4: (c0>=1 => -*self.f1<=0), 5..7: other cmp, 8: c0==1/0]
    let c_edge_0_1 = EdgeCert::live(vec![FactProof::single(Recipe::from_steps(vec![
        Step::Use {
            fact: 5,
            guard_proofs: vec![FactRef::Bank(9)],
        },
    ]))]);
    // bb1: [0,1: axioms, 2: -*self.f1<=0, 3..4: tlen bounds, 5: tlen==len(*toks), 6..7: c1 bounds,
    //       8: (c1>=1 => *self.f1 - tlen <= -1), 9..11: other, 12: c1==1/0]
    let c_edge_1_2 = EdgeCert::live(vec![
        FactProof::single(Recipe::bank(3)),
        FactProof::single(Recipe::from_steps(vec![
            Step::Use {
                fact: 9,
                guard_proofs: vec![FactRef::Bank(13)],
            },
            Step::Add(vec![(FactRef::Step(0), 1), (FactRef::Bank(6), 1)]),
        ])),
    ]);
    // bb2: [0,1: axioms, 2: -*self.f1@0<=0, 3: *self.f1@0 - len(*toks) <= -1,
    //       4..5: idx bounds, 6: idx == *self.f1@0,
    //       7..8: *self.f1@1 bounds, 9: *self.f1@1 == idx + 1,
    //       10..11: tag(ret) in 0..=1, 12: tag(ret)==1, 13: pay1(ret).0 == idx]
    let c_ret_2 = ReturnCert {
        dead_proof: None,
        post_proofs: vec![
            // -pay <= 0: -(pay - idx == 0) - (idx - f1 == 0) + (-f1 <= 0)
            FactProof::single(Recipe::from_steps(vec![Step::Add(vec![
                (FactRef::Bank(14), -1),
                (FactRef::Bank(7), -1),
                (FactRef::Bank(3), 1),
            ])])),
            // pay - len(*toks) <= -1: (pay - idx == 0) + (idx - f1 == 0) + (f1 - len <= -1)
            FactProof::single(Recipe::from_steps(vec![Step::Add(vec![
                (FactRef::Bank(14), 1),
                (FactRef::Bank(7), 1),
                (FactRef::Bank(4), 1),
            ])])),
        ],
    };
    // bb3: [0,1: axioms, 2..3: tag(ret) in 0..=1, 4: tag(ret)==0]; guard `-tag(ret) <= -1` pushed at 5!
    let vacuous_ret = Recipe::from_steps(vec![Step::Add(vec![
        (FactRef::Bank(5), 1),
        (FactRef::Bank(6), 1),
    ])]);
    let c_ret_3 = ReturnCert {
        dead_proof: None,
        post_proofs: vec![
            FactProof::single(vacuous_ret.clone()),
            FactProof::single(vacuous_ret),
        ],
    };

    let callee_cert = LinearFnCert {
        blocks: vec![
            LinearBlockCert::Live(Vec::new()),
            LinearBlockCert::Live(vec![StateFact::ineq(StateIneq::new(
                [(sf1_base.clone(), -1)],
                0,
            ))]),
            LinearBlockCert::Live(vec![
                StateFact::ineq(StateIneq::new([(sf1_base.clone(), -1)], 0)),
                StateFact::ineq(StateIneq::new(
                    [(sf1_base, 1), (toks_len_base.clone(), -1)],
                    -1,
                )),
            ]),
            LinearBlockCert::Live(Vec::new()),
        ],
        block_ne: BTreeMap::new(),
        entry_edge: EdgeCert::live(Vec::new()),
        edges: BTreeMap::from([
            ((0, 1), c_edge_0_1),
            ((0, 3), EdgeCert::live(Vec::new())),
            ((1, 2), c_edge_1_2),
            ((1, 3), EdgeCert::live(Vec::new())),
        ]),
        unreachable_proofs: BTreeMap::new(),
        checks: BTreeMap::new(),
        returns: BTreeMap::from([(2, c_ret_2), (3, c_ret_3)]),
        summary: Some(summary),
    };

    // Caller cert:
    // bb0:
    //  0,1: axioms
    //  2: -*self.f0 <= 0 (from InIntRange u32)
    //  3: *self.f0 <= u32::MAX
    //  4,5: tag(_t8) in 0..=1 (dest type bounds)
    //  6,7: *self.f1@1 bounds (ONLY f1 forgotten; f0 stays version 0!)
    //  8: guarded(tag(_t8)>=1): -pay1(_t8).0 <= 0
    //  9: guarded(tag(_t8)>=1): pay1(_t8).0 - len(*toks) <= -1
    //  10,11: _t9 bounds; 12: _t9 == tag(_t8)
    //  13,14: _t10 bounds; 15: (_t10>=1 => _t9 == 1); 16..20: other eq; 21: _t10 == 1
    let pay_t8 = BaseVar::Payload {
        path: PlacePath::local(2),
        tag: 1,
        field_idx: 0,
        subfields: Vec::new(),
        leaf: VarLeaf::Value,
    };
    let caller_edge_0_1 = EdgeCert::live(vec![
        // -pay1(_t8).0 <= 0
        FactProof::single(Recipe::from_steps(vec![
            Step::Use {
                fact: 16,
                guard_proofs: vec![FactRef::Bank(22)],
            }, // _t9 == 1
            Step::Add(vec![(FactRef::Bank(13), 1), (FactRef::Step(0), -1)]), // tag(_t8) == 1 (neg: _t9 - tag == 0, -_t9 == -1 => -tag == -1)
            Step::Use {
                fact: 9,
                guard_proofs: vec![FactRef::Step(1)],
            },
        ])),
        // pay1(_t8).0 - len(*toks) <= -1
        FactProof::single(Recipe::from_steps(vec![
            Step::Use {
                fact: 16,
                guard_proofs: vec![FactRef::Bank(22)],
            },
            Step::Add(vec![(FactRef::Bank(13), 1), (FactRef::Step(0), -1)]),
            Step::Use {
                fact: 10,
                guard_proofs: vec![FactRef::Step(1)],
            },
        ])),
        // *self.f0 in 0..=u32::MAX (survived the call!)
        FactProof::single(Recipe::bank(3)),
        FactProof::single(Recipe::bank(4)),
    ]);

    // bb1: [0,1: axioms, 2: -pay<=0, 3: pay-len<=-1, 4: -f0<=0, 5: f0<=u32::MAX,
    //       6,7: idx bounds, 8: idx == pay, 9,10: tlen bounds, 11: tlen == len]
    let caller_check_bounds = CheckCert::all(vec![
        Recipe::from_steps(vec![Step::Add(vec![
            (FactRef::Bank(9), -1),
            (FactRef::Bank(3), 1),
        ])]),
        Recipe::from_steps(vec![Step::Add(vec![
            (FactRef::Bank(9), 1),
            (FactRef::Bank(4), 1),
            (FactRef::Bank(12), -1),
        ])]),
    ]);
    let caller_check_f0 = CheckCert::all(vec![Recipe::bank(5), Recipe::bank(6)]);

    let caller_cert = LinearFnCert {
        blocks: vec![
            LinearBlockCert::Live(Vec::new()),
            LinearBlockCert::Live(vec![
                StateFact::ineq(StateIneq::new([(pay_t8.clone(), -1)], 0)),
                StateFact::ineq(StateIneq::new([(pay_t8, 1), (toks_len_base, -1)], -1)),
                StateFact::ineq(StateIneq::new([(sf0_base.clone(), -1)], 0)),
                StateFact::ineq(StateIneq::new([(sf0_base, 1)], i128::from(u32::MAX))),
            ]),
            LinearBlockCert::Live(Vec::new()),
        ],
        block_ne: BTreeMap::new(),
        entry_edge: EdgeCert::live(Vec::new()),
        edges: BTreeMap::from([
            ((0, 1), caller_edge_0_1),
            ((0, 2), EdgeCert::live(Vec::new())),
        ]),
        unreachable_proofs: BTreeMap::new(),
        checks: BTreeMap::from([((1, 2), caller_check_bounds), ((1, 3), caller_check_f0)]),
        returns: BTreeMap::new(),
        summary: None,
    };

    let cert = LinearModuleCert {
        scc_order: vec![vec![0], vec![1]],
        functions: BTreeMap::from([(0, callee_cert), (1, caller_cert)]),
        ..LinearModuleCert::default()
    };
    let report = certify_linear_module(&mut mir, &cert);
    assert_eq!(
        report.certified_checks, 2,
        "rejections: {:?}",
        report.rejections
    );
    assert_eq!(report.rejected_checks, 0);
}

// ===========================================================================
// SCC soundness: broken cycle never leaks unverified summaries to callers
// ===========================================================================

#[test]
fn scc_unverified_summary_never_leaks_to_callers() {
    // fn 0 & fn 1 form an SCC; both falsely claim `ret >= 10` (fn 0 returns 0!).
    // fn 2 calls fn 0 and tries to prove `assert(ret >= 10)` using fn 0's summary.
    // Because the SCC fails to verify, fn 0's summary MUST NOT enter `certified_sums`,
    // so fn 2's check MUST be rejected!
    let mk_scc_fn = |id: usize, callee: usize, ret_const: i128| {
        mk_fn(
            id,
            format!("scc_{id}"),
            1,
            vec![
                mk_local(0, "c", MirType::Bool, true),
                mk_local(1, "r", MirType::Int(IntKind::Int), false),
            ],
            MirType::Int(IntKind::Int),
            vec![
                mk_block(
                    0,
                    Vec::new(),
                    Terminator::Branch {
                        cond: Operand::Copy(bool_place(0)),
                        then_bb: BlockId(1),
                        else_bb: BlockId(2),
                        line: 1,
                    },
                ),
                mk_block(
                    1,
                    vec![MirStmt::Call {
                        dest: Some(int_place(1)),
                        callee: FnId(callee),
                        args: vec![Operand::ConstBool(false)],
                        arg_spans: vec![Span::new(0, 0)],
                        span: Span::new(0, 0),
                        line: 2,
                    }],
                    Terminator::Return(Some(Operand::Copy(int_place(1)))),
                ),
                mk_block(
                    2,
                    vec![assign(
                        int_place(1),
                        Rvalue::Use(Operand::ConstInt(ret_const, IntKind::Int)),
                    )],
                    Terminator::Return(Some(Operand::Copy(int_place(1)))),
                ),
            ],
        )
    };

    let caller = mk_fn(
        2,
        "caller",
        0,
        vec![mk_local(0, "r", MirType::Int(IntKind::Int), false)],
        MirType::Void,
        vec![mk_block(
            0,
            vec![
                MirStmt::Call {
                    dest: Some(int_place(0)),
                    callee: FnId(0),
                    args: vec![Operand::ConstBool(true)],
                    arg_spans: vec![Span::new(0, 0)],
                    span: Span::new(0, 0),
                    line: 1,
                },
                check_stmt(
                    CheckKind::Assert,
                    CheckFact::Assert {
                        cond: Operand::Copy(int_place(0)),
                        is_test: false,
                        message: Vec::new(),
                        walks_list: false,
                        origin: AssertOrigin::Body,
                    },
                ),
            ],
            Terminator::Return(None),
        )],
    );

    let mut mir = empty_mir();
    mir.functions.push(mk_scc_fn(0, 1, 0)); // base case returns 0 (does NOT satisfy ret >= 10)
    mir.functions.push(mk_scc_fn(1, 0, 10)); // base case returns 10
    mir.functions.push(caller);

    let fake_sum = LinearSummary::Live {
        writes: vec![WriteEffect::default()],
        post: vec![SummaryFact {
            guards: Vec::new(),
            body: SummaryIneq::new(
                [(
                    SummaryVar::Ret {
                        fields: Vec::new(),
                        leaf: VarLeaf::Value,
                    },
                    -1,
                )],
                -10,
            ),
            is_eq: false,
        }],
    };
    let mk_scc_cert = || LinearFnCert {
        blocks: vec![
            LinearBlockCert::Live(Vec::new()),
            LinearBlockCert::Live(Vec::new()),
            LinearBlockCert::Live(Vec::new()),
        ],
        block_ne: BTreeMap::new(),
        entry_edge: EdgeCert::live(Vec::new()),
        edges: BTreeMap::from([
            ((0, 1), EdgeCert::live(Vec::new())),
            ((0, 2), EdgeCert::live(Vec::new())),
        ]),
        unreachable_proofs: BTreeMap::new(),
        checks: BTreeMap::new(),
        returns: BTreeMap::from([
            // bb1: [0,1: axioms, 2,3: r bounds, 4: -r <= -10 (from group summary)]
            (
                1,
                ReturnCert {
                    dead_proof: None,
                    post_proofs: vec![FactProof::single(Recipe::bank(5))],
                },
            ),
            // bb2: [0,1: axioms, 2,3: r bounds, 4: r == ret_const].
            // Negate equality fact 4 with weight -1 to prove `-r <= -10`.
            (
                2,
                ReturnCert {
                    dead_proof: None,
                    post_proofs: vec![FactProof::single(Recipe::from_steps(vec![Step::Add(
                        vec![(FactRef::Bank(5), -1)],
                    )]))],
                },
            ),
        ]),
        summary: Some(fake_sum.clone()),
    };

    // Caller tries to use bank fact 4 (after 0..1 axioms and 2..3 `r` type bounds,
    // index 4 is `-r <= -10` ONLY if `fake_sum` entered `certified_sums`).
    let caller_cert = LinearFnCert {
        blocks: vec![LinearBlockCert::Live(Vec::new())],
        block_ne: BTreeMap::new(),
        entry_edge: EdgeCert::live(Vec::new()),
        edges: BTreeMap::new(),
        unreachable_proofs: BTreeMap::new(),
        checks: BTreeMap::from([((0, 1), CheckCert::all(vec![Recipe::bank(5)]))]),
        returns: BTreeMap::new(),
        summary: None,
    };

    let cert = LinearModuleCert {
        scc_order: vec![vec![0, 1], vec![2]],
        functions: BTreeMap::from([(0, mk_scc_cert()), (1, mk_scc_cert()), (2, caller_cert)]),
        ..LinearModuleCert::default()
    };

    // Sanity check: when both SCC members genuinely return 10, the exact same cert certifies caller.
    let mut valid_mir = mir.clone();
    valid_mir.functions[0] = mk_scc_fn(0, 1, 10);
    let valid_report = certify_linear_module(&mut valid_mir, &cert);
    assert_eq!(valid_report.certified_checks, 1);
    assert_eq!(valid_report.rejected_checks, 0);

    // With scc_0 returning 0, the SCC summary is rejected and MUST NOT leak to caller.
    let report = certify_linear_module(&mut mir, &cert);
    assert_eq!(report.certified_checks, 0);
    assert_eq!(report.rejected_checks, 1);
}

#[test]
fn version_counter_overflow_rejects_bank_and_recipes() {
    let mut bank = FactBank::new();
    let x = var0(bval(0));
    let f = bank.add_ineq(Ineq::var_ge(x.clone(), 0).unwrap());
    assert!(check_recipe(
        &bank,
        &Recipe::bank(f),
        &Ineq::var_ge(x.clone(), 0).unwrap()
    ));

    bank.set_next_version_for_test(u32::MAX);
    bank.forget_path(&PlacePath::local(0));
    assert!(bank.version_overflow);
    assert!(
        !check_recipe(&bank, &Recipe::bank(f), &Ineq::var_ge(x, 0).unwrap()),
        "overflowed FactBank must reject all recipes"
    );
}

#[test]
fn empty_block_function_cannot_claim_live_summary() {
    // fn 0 has NO blocks (extern/empty), yet tries to claim a Live summary `ret >= 10`.
    // fn 1 calls fn 0 and tries to use that summary to certify a check -> MUST be rejected!
    let empty_callee = mk_fn(
        0,
        "empty_fn",
        0,
        Vec::new(),
        MirType::Int(IntKind::Int),
        Vec::new(),
    );
    let caller = mk_fn(
        1,
        "caller",
        0,
        vec![mk_local(0, "r", MirType::Int(IntKind::Int), false)],
        MirType::Void,
        vec![mk_block(
            0,
            vec![
                MirStmt::Call {
                    dest: Some(int_place(0)),
                    callee: FnId(0),
                    args: Vec::new(),
                    arg_spans: Vec::new(),
                    span: Span::new(0, 0),
                    line: 1,
                },
                check_stmt(
                    CheckKind::Assert,
                    CheckFact::Assert {
                        cond: Operand::Copy(int_place(0)),
                        is_test: false,
                        message: Vec::new(),
                        walks_list: false,
                        origin: AssertOrigin::Body,
                    },
                ),
            ],
            Terminator::Return(None),
        )],
    );

    let mut mir = empty_mir();
    mir.functions.push(empty_callee);
    mir.functions.push(caller);

    let fake_live = LinearSummary::Live {
        writes: Vec::new(),
        post: vec![SummaryFact {
            guards: Vec::new(),
            body: SummaryIneq::new(
                [(
                    SummaryVar::Ret {
                        fields: Vec::new(),
                        leaf: VarLeaf::Value,
                    },
                    -1,
                )],
                -10,
            ),
            is_eq: false,
        }],
    };
    let callee_cert = LinearFnCert {
        blocks: Vec::new(),
        block_ne: BTreeMap::new(),
        entry_edge: EdgeCert::live(Vec::new()),
        edges: BTreeMap::new(),
        unreachable_proofs: BTreeMap::new(),
        checks: BTreeMap::new(),
        returns: BTreeMap::new(),
        summary: Some(fake_live),
    };
    // Caller bank after `Call { dest: Some(r) }`:
    //   0, 1: `FactBank::new()` axioms (`MAXINT >= 2^31 - 1`, `MININT + MAXINT == -1`)
    //   2, 3: `r` type bounds (`MININT <= r <= MAXINT`)
    //   4: `-r <= -10` ONLY if `fake_live` were accepted for `empty_fn`.
    let caller_cert = LinearFnCert {
        blocks: vec![LinearBlockCert::Live(Vec::new())],
        block_ne: BTreeMap::new(),
        entry_edge: EdgeCert::live(Vec::new()),
        edges: BTreeMap::new(),
        unreachable_proofs: BTreeMap::new(),
        checks: BTreeMap::from([((0, 1), CheckCert::all(vec![Recipe::bank(5)]))]),
        returns: BTreeMap::new(),
        summary: None,
    };

    // Sanity check: when fn 0 actually has a body returning 10, the exact same `caller_cert`
    // (using bank index 4) certifies caller's check.
    let mut real_mir = mir.clone();
    real_mir.functions[0] = mk_fn(
        0,
        "real_fn",
        0,
        Vec::new(),
        MirType::Int(IntKind::Int),
        vec![mk_block(
            0,
            Vec::new(),
            Terminator::Return(Some(Operand::ConstInt(10, IntKind::Int))),
        )],
    );
    let real_callee_cert = LinearFnCert {
        blocks: vec![LinearBlockCert::Live(Vec::new())],
        block_ne: BTreeMap::new(),
        entry_edge: EdgeCert::live(Vec::new()),
        edges: BTreeMap::new(),
        unreachable_proofs: BTreeMap::new(),
        checks: BTreeMap::new(),
        returns: BTreeMap::from([(
            0,
            ReturnCert {
                dead_proof: None,
                post_proofs: vec![FactProof::single(Recipe::from_steps(vec![Step::Add(
                    vec![],
                )]))],
            },
        )]),
        summary: callee_cert.summary.clone(),
    };
    let real_cert = LinearModuleCert {
        scc_order: vec![vec![0], vec![1]],
        functions: BTreeMap::from([(0, real_callee_cert), (1, caller_cert.clone())]),
        ..LinearModuleCert::default()
    };
    let real_report = certify_linear_module(&mut real_mir, &real_cert);
    assert_eq!(real_report.certified_checks, 1);
    assert_eq!(real_report.rejected_checks, 0);

    let cert = LinearModuleCert {
        scc_order: vec![vec![0], vec![1]],
        functions: BTreeMap::from([(0, callee_cert), (1, caller_cert)]),
        ..LinearModuleCert::default()
    };

    let report = certify_linear_module(&mut mir, &cert);
    assert_eq!(report.certified_checks, 0);
    assert_eq!(report.rejected_checks, 1);
}

#[test]
fn empty_block_function_cannot_claim_dead_summary() {
    // fn 0 has NO blocks (extern/body-less), yet tries to claim `LinearSummary::Dead`.
    // fn 1 calls fn 0 in bb0 and jumps to bb1 claiming bb1 is `Dead` via the `0 <= -1`
    // contradiction that a `Dead` summary pushes at bank index 2 (indices 0 and 1 are the
    // two `FactBank::new()` axioms `MAXINT >= 2^31 - 1` and `MININT + MAXINT == -1`).
    // The checker MUST reject fn 0's `Dead` summary, so bb1's check stays uncertified (at runtime).
    let empty_callee = mk_fn(0, "empty_fn", 0, Vec::new(), MirType::Void, Vec::new());
    let caller = mk_fn(
        1,
        "caller",
        1,
        vec![mk_local(0, "cond", MirType::Bool, true)],
        MirType::Void,
        vec![
            mk_block(
                0,
                vec![MirStmt::Call {
                    dest: None,
                    callee: FnId(0),
                    args: Vec::new(),
                    arg_spans: Vec::new(),
                    span: Span::new(0, 0),
                    line: 1,
                }],
                Terminator::Goto(BlockId(1)),
            ),
            mk_block(
                1,
                vec![check_stmt(
                    CheckKind::Assert,
                    CheckFact::Assert {
                        cond: Operand::Copy(bool_place(0)),
                        is_test: false,
                        message: Vec::new(),
                        walks_list: false,
                        origin: AssertOrigin::Body,
                    },
                )],
                Terminator::Return(None),
            ),
        ],
    );

    let mut mir = empty_mir();
    mir.functions.push(empty_callee);
    mir.functions.push(caller);

    let callee_cert = LinearFnCert {
        blocks: Vec::new(),
        block_ne: BTreeMap::new(),
        entry_edge: EdgeCert::live(Vec::new()),
        edges: BTreeMap::new(),
        unreachable_proofs: BTreeMap::new(),
        checks: BTreeMap::new(),
        returns: BTreeMap::new(),
        summary: Some(LinearSummary::Dead),
    };
    let caller_cert = LinearFnCert {
        blocks: vec![LinearBlockCert::Live(Vec::new()), LinearBlockCert::Dead],
        block_ne: BTreeMap::new(),
        entry_edge: EdgeCert::live(Vec::new()),
        // Index 2 (not 0): the two `FactBank::new()` axioms occupy indices 0 and 1,
        // so `apply_call` pushes the `Dead` contradiction `0 <= -1` at bank index 2.
        edges: BTreeMap::from([((0, 1), EdgeCert::dead(Recipe::bank(3)))]),
        unreachable_proofs: BTreeMap::new(),
        checks: BTreeMap::new(),
        returns: BTreeMap::new(),
        summary: None,
    };

    // Sanity check: when fn 0 actually diverges (1-block `Goto(0)` loop), its `Dead` summary
    // is accepted and the exact same `caller_cert` (`Recipe::bank(3)`) certifies bb1's check.
    let mut diverging_mir = mir.clone();
    diverging_mir.functions[0] = mk_fn(
        0,
        "loop_forever",
        0,
        Vec::new(),
        MirType::Void,
        vec![mk_block(0, Vec::new(), Terminator::Goto(BlockId(0)))],
    );
    let diverging_callee_cert = LinearFnCert {
        blocks: vec![LinearBlockCert::Live(Vec::new())],
        block_ne: BTreeMap::new(),
        entry_edge: EdgeCert::live(Vec::new()),
        edges: BTreeMap::from([((0, 0), EdgeCert::live(Vec::new()))]),
        unreachable_proofs: BTreeMap::new(),
        checks: BTreeMap::new(),
        returns: BTreeMap::new(),
        summary: Some(LinearSummary::Dead),
    };
    let diverging_cert = LinearModuleCert {
        scc_order: vec![vec![0], vec![1]],
        functions: BTreeMap::from([(0, diverging_callee_cert), (1, caller_cert.clone())]),
        ..LinearModuleCert::default()
    };
    let diverging_report = certify_linear_module(&mut diverging_mir, &diverging_cert);
    assert_eq!(diverging_report.certified_checks, 1);
    assert_eq!(diverging_report.rejected_checks, 0);

    let cert = LinearModuleCert {
        scc_order: vec![vec![0], vec![1]],
        functions: BTreeMap::from([(0, callee_cert), (1, caller_cert)]),
        ..LinearModuleCert::default()
    };

    let report = certify_linear_module(&mut mir, &cert);
    assert_eq!(report.certified_checks, 0);
    assert_eq!(report.rejected_checks, 1);
    assert!(
        matches!(
            mir.functions[1].blocks[1].stmts[0],
            MirStmt::Check {
                certified: false,
                ..
            }
        ),
        "caller's post-call check must remain uncertified (at runtime)"
    );
}

// ===========================================================================
// Growth scaling test (`#[ignore]`): chain of N functions & SCC of N functions
// ===========================================================================

fn build_chain_module(n: usize) -> (MirModule, LinearModuleCert) {
    let mut mir = empty_mir();
    let mut functions = BTreeMap::new();
    let mut scc_order = Vec::with_capacity(n);

    for i in 0..n {
        let mut stmts = Vec::new();
        let ret_cert = if i == 0 {
            // fn_0() -> int { r = 0; return r }  (summary: r >= 0)
            stmts.push(assign(
                int_place(0),
                Rvalue::Use(Operand::ConstInt(0, IntKind::Int)),
            ));
            // bank: [0,1: axioms, 2,3: r bounds, 4: r == 0]
            ReturnCert {
                dead_proof: None,
                post_proofs: vec![FactProof::single(Recipe::bank(5))],
            }
        } else {
            // fn_i() -> int { prev = fn_{i-1}(); r = prev + 1; return r }  (summary: r >= 0)
            stmts.push(MirStmt::Call {
                dest: Some(int_place(0)),
                callee: FnId(i - 1),
                args: Vec::new(),
                arg_spans: Vec::new(),
                span: Span::new(0, 0),
                line: 1,
            });
            stmts.push(assign(
                int_place(1),
                Rvalue::Binary {
                    op: BinaryOp::Add,
                    lhs: Operand::Copy(int_place(0)),
                    rhs: Operand::ConstInt(1, IntKind::Int),
                    operand_ty: MirType::Int(IntKind::Int),
                    result_ty: MirType::Int(IntKind::Int),
                },
            ));
            // bank: [0,1: axioms, 2,3: prev bounds, 4: -prev <= 0 (summary), 5,6: r bounds, 7: r - prev == 1]
            // -r <= -1 <= 0 from -(r - prev == 1) + (-prev <= 0)
            ReturnCert {
                dead_proof: None,
                post_proofs: vec![FactProof::single(Recipe::from_steps(vec![Step::Add(
                    vec![(FactRef::Bank(8), -1), (FactRef::Bank(5), 1)],
                )]))],
            }
        };

        let locals = if i == 0 {
            vec![mk_local(0, "r", MirType::Int(IntKind::Int), false)]
        } else {
            vec![
                mk_local(0, "prev", MirType::Int(IntKind::Int), false),
                mk_local(1, "r", MirType::Int(IntKind::Int), false),
            ]
        };
        let ret_id = if i == 0 { 0 } else { 1 };
        mir.functions.push(mk_fn(
            i,
            format!("chain_{i}"),
            0,
            locals,
            MirType::Int(IntKind::Int),
            vec![mk_block(
                0,
                stmts,
                Terminator::Return(Some(Operand::Copy(int_place(ret_id)))),
            )],
        ));

        let summary = LinearSummary::Live {
            writes: Vec::new(),
            post: vec![SummaryFact {
                guards: Vec::new(),
                body: SummaryIneq::new(
                    [(
                        SummaryVar::Ret {
                            fields: Vec::new(),
                            leaf: VarLeaf::Value,
                        },
                        -1,
                    )],
                    0,
                ),
                is_eq: false,
            }],
        };

        scc_order.push(vec![i]);
        functions.insert(
            i,
            LinearFnCert {
                blocks: vec![LinearBlockCert::Live(Vec::new())],
                block_ne: BTreeMap::new(),
                entry_edge: EdgeCert::live(Vec::new()),
                edges: BTreeMap::new(),
                unreachable_proofs: BTreeMap::new(),
                checks: BTreeMap::new(),
                returns: BTreeMap::from([(0, ret_cert)]),
                summary: Some(summary),
            },
        );
    }

    (
        mir,
        LinearModuleCert {
            scc_order,
            functions,
            ..LinearModuleCert::default()
        },
    )
}

fn build_scc_ring_module(n: usize) -> (MirModule, LinearModuleCert) {
    let mut mir = empty_mir();
    let mut functions = BTreeMap::new();
    let mut group = Vec::with_capacity(n);

    let summary = LinearSummary::Live {
        writes: vec![WriteEffect::default()],
        post: vec![SummaryFact {
            guards: Vec::new(),
            body: SummaryIneq::new(
                [(
                    SummaryVar::Ret {
                        fields: Vec::new(),
                        leaf: VarLeaf::Value,
                    },
                    -1,
                )],
                0,
            ),
            is_eq: false,
        }],
    };

    for i in 0..n {
        let next = (i + 1) % n;
        mir.functions.push(mk_fn(
            i,
            format!("ring_{i}"),
            1,
            vec![
                mk_local(0, "go", MirType::Bool, true),
                mk_local(1, "r", MirType::Int(IntKind::Int), false),
            ],
            MirType::Int(IntKind::Int),
            vec![
                mk_block(
                    0,
                    Vec::new(),
                    Terminator::Branch {
                        cond: Operand::Copy(bool_place(0)),
                        then_bb: BlockId(1),
                        else_bb: BlockId(2),
                        line: 1,
                    },
                ),
                mk_block(
                    1,
                    vec![MirStmt::Call {
                        dest: Some(int_place(1)),
                        callee: FnId(next),
                        args: vec![Operand::ConstBool(false)],
                        arg_spans: vec![Span::new(0, 0)],
                        span: Span::new(0, 0),
                        line: 2,
                    }],
                    Terminator::Return(Some(Operand::Copy(int_place(1)))),
                ),
                mk_block(
                    2,
                    vec![assign(
                        int_place(1),
                        Rvalue::Use(Operand::ConstInt(1, IntKind::Int)),
                    )],
                    Terminator::Return(Some(Operand::Copy(int_place(1)))),
                ),
            ],
        ));

        group.push(i);
        functions.insert(
            i,
            LinearFnCert {
                blocks: vec![
                    LinearBlockCert::Live(Vec::new()),
                    LinearBlockCert::Live(Vec::new()),
                    LinearBlockCert::Live(Vec::new()),
                ],
                block_ne: BTreeMap::new(),
                entry_edge: EdgeCert::live(Vec::new()),
                edges: BTreeMap::from([
                    ((0, 1), EdgeCert::live(Vec::new())),
                    ((0, 2), EdgeCert::live(Vec::new())),
                ]),
                unreachable_proofs: BTreeMap::new(),
                checks: BTreeMap::new(),
                returns: BTreeMap::from([
                    (
                        1,
                        ReturnCert {
                            dead_proof: None,
                            post_proofs: vec![FactProof::single(Recipe::bank(5))],
                        },
                    ),
                    (
                        2,
                        ReturnCert {
                            dead_proof: None,
                            post_proofs: vec![FactProof::single(Recipe::bank(5))],
                        },
                    ),
                ]),
                summary: Some(summary.clone()),
            },
        );
    }

    (
        mir,
        LinearModuleCert {
            scc_order: vec![group],
            functions,
            ..LinearModuleCert::default()
        },
    )
}

#[test]
#[ignore = "on-demand scaling benchmark for linear verifier (chain & SCC at N and 2N)"]
fn growth_scaling_chain_and_scc() {
    let n = 4_000usize;
    let two_n = n * 2;

    // Warm up allocator/caches with a small run.
    let (mut warm_mir, warm_cert) = build_chain_module(64);
    let _ = certify_linear_module(&mut warm_mir, &warm_cert);

    // 1. Chain of N vs 2N functions (each calls previous and adds 1).
    let (mut chain_n_mir, chain_n_cert) = build_chain_module(n);
    let t0 = Instant::now();
    let r_n = certify_linear_module(&mut chain_n_mir, &chain_n_cert);
    let dt_chain_n = t0.elapsed();
    assert_eq!(r_n.rejected_checks, 0);

    let (mut chain_2n_mir, chain_2n_cert) = build_chain_module(two_n);
    let t1 = Instant::now();
    let r_2n = certify_linear_module(&mut chain_2n_mir, &chain_2n_cert);
    let dt_chain_2n = t1.elapsed();
    assert_eq!(r_2n.rejected_checks, 0);

    let chain_ratio = dt_chain_2n.as_secs_f64() / dt_chain_n.as_secs_f64();

    // 2. Single SCC of N vs 2N mutually recursive functions.
    let (mut scc_n_mir, scc_n_cert) = build_scc_ring_module(n);
    let t2 = Instant::now();
    let sr_n = certify_linear_module(&mut scc_n_mir, &scc_n_cert);
    let dt_scc_n = t2.elapsed();
    assert_eq!(sr_n.rejected_checks, 0);

    let (mut scc_2n_mir, scc_2n_cert) = build_scc_ring_module(two_n);
    let t3 = Instant::now();
    let sr_2n = certify_linear_module(&mut scc_2n_mir, &scc_2n_cert);
    let dt_scc_2n = t3.elapsed();
    assert_eq!(sr_2n.rejected_checks, 0);

    let scc_ratio = dt_scc_2n.as_secs_f64() / dt_scc_n.as_secs_f64();

    eprintln!(
        "growth_scaling (N={n}, 2N={two_n}): chain {dt_chain_n:?} -> {dt_chain_2n:?} (ratio {chain_ratio:.2}x); scc {dt_scc_n:?} -> {dt_scc_2n:?} (ratio {scc_ratio:.2}x)"
    );

    assert!(
        chain_ratio <= 3.0,
        "chain scaling exceeded 3.0x: N={n} took {dt_chain_n:?}, 2N={two_n} took {dt_chain_2n:?} (ratio {chain_ratio:.2}x)"
    );
    assert!(
        scc_ratio <= 3.0,
        "SCC scaling exceeded 3.0x: N={n} took {dt_scc_n:?}, 2N={two_n} took {dt_scc_2n:?} (ratio {scc_ratio:.2}x)"
    );
}

#[test]
fn scalar_mut_summary_promises_nothing_leaves_caller_with_no_fact() {
    // Callee: `fn clobber(mut x: int)` writes `*x` and its summary promises nothing (`post: []`).
    // Caller sets `a = 5`, calls `clobber(mut a)`, then tries to certify `a >= 1` (NonZero).
    // Even with a certified summary, the caller must have NO fact about `a` after the call.
    let deref_x = Place::deref(MirLocalId(0), MirType::Int(IntKind::Int));
    let callee = mk_fn(
        0,
        "clobber",
        1,
        vec![mk_local(
            0,
            "x",
            MirType::Ptr(Box::new(MirType::Int(IntKind::Int))),
            true,
        )],
        MirType::Void,
        vec![mk_block(
            0,
            vec![assign(
                deref_x,
                Rvalue::Use(Operand::ConstInt(0, IntKind::Int)),
            )],
            Terminator::Return(None),
        )],
    );

    let caller = mk_fn(
        1,
        "caller",
        0,
        vec![mk_local(0, "a", MirType::Int(IntKind::Int), false)],
        MirType::Void,
        vec![mk_block(
            0,
            vec![
                assign(
                    int_place(0),
                    Rvalue::Use(Operand::ConstInt(5, IntKind::Int)),
                ),
                MirStmt::Call {
                    dest: None,
                    callee: FnId(0),
                    args: vec![Operand::AddrOf(int_place(0))],
                    arg_spans: vec![Span::new(0, 0)],
                    span: Span::new(0, 0),
                    line: 1,
                },
                check_stmt(
                    CheckKind::DivZero,
                    CheckFact::NonZero {
                        kind: IntKind::Int,
                        divisor: Operand::Copy(int_place(0)),
                        is_rem: false,
                    },
                ),
            ],
            Terminator::Return(None),
        )],
    );

    let mut mir = empty_mir();
    mir.functions = vec![callee, caller];

    let callee_summary = LinearSummary::Live {
        writes: vec![WriteEffect {
            full: true,
            len_or_tag: false,
            fields: BTreeSet::new(),
        }],
        post: Vec::new(),
    };
    let callee_cert = LinearFnCert {
        blocks: vec![LinearBlockCert::Live(Vec::new())],
        block_ne: BTreeMap::new(),
        entry_edge: EdgeCert::live(Vec::new()),
        edges: BTreeMap::new(),
        unreachable_proofs: BTreeMap::new(),
        checks: BTreeMap::new(),
        returns: BTreeMap::from([(
            0,
            ReturnCert {
                dead_proof: None,
                post_proofs: Vec::new(),
            },
        )]),
        summary: Some(callee_summary),
    };
    // Caller tries to reuse the pre-call `a@1 == 5` equality (bank index 4, after 0..1 axioms
    // and 2..3 `a@1` type bounds), negated with weight -1 to prove `-a@1 <= -5` (`a >= 1`).
    let caller_cert = LinearFnCert {
        blocks: vec![LinearBlockCert::Live(Vec::new())],
        block_ne: BTreeMap::new(),
        entry_edge: EdgeCert::live(Vec::new()),
        edges: BTreeMap::new(),
        unreachable_proofs: BTreeMap::new(),
        checks: BTreeMap::from([(
            (0, 2),
            CheckCert::choice(
                1,
                Recipe::from_steps(vec![Step::Add(vec![(FactRef::Bank(5), -1)])]),
            ),
        )]),
        returns: BTreeMap::new(),
        summary: None,
    };

    // Sanity check: when callee does NOT write `*x` (`WriteEffect::default()`), `a@1 == 5`
    // survives and the exact same `caller_cert` certifies caller's NonZero check.
    let mut ro_mir = mir.clone();
    ro_mir.functions[0].blocks[0].stmts.clear();
    let mut ro_callee_cert = callee_cert.clone();
    ro_callee_cert.summary = Some(LinearSummary::Live {
        writes: vec![WriteEffect::default()],
        post: Vec::new(),
    });
    let ro_cert = LinearModuleCert {
        scc_order: vec![vec![0], vec![1]],
        functions: BTreeMap::from([(0, ro_callee_cert), (1, caller_cert.clone())]),
        ..LinearModuleCert::default()
    };
    let ro_report = certify_linear_module(&mut ro_mir, &ro_cert);
    assert_eq!(ro_report.certified_checks, 1);
    assert_eq!(ro_report.rejected_checks, 0);

    let cert = LinearModuleCert {
        scc_order: vec![vec![0], vec![1]],
        functions: BTreeMap::from([(0, callee_cert), (1, caller_cert)]),
        ..LinearModuleCert::default()
    };

    let report = certify_linear_module(&mut mir, &cert);
    assert_eq!(report.certified_checks, 0);
    assert_eq!(report.rejected_checks, 1);
    assert!(
        matches!(
            mir.functions[1].blocks[0].stmts[2],
            MirStmt::Check {
                certified: false,
                ..
            }
        ),
        "callee with empty postcondition must leave caller with no fact about mutated scalar"
    );
}

#[test]
fn const_elem_rule_checked_by_certify() {
    use denim_mir::{MirConst, MirConstInit, MirElemRule, MirRuleBound, MirRuleCmpOp};
    use denim_sema::ConstId;

    let int_ty = MirType::Int(IntKind::U8);
    let arr_ty = MirType::Array {
        elem: Box::new(int_ty.clone()),
        len: 2,
    };
    let func = mk_fn(
        0,
        "f",
        0,
        vec![mk_local(0, "x", MirType::Int(IntKind::Int), false)],
        MirType::Void,
        vec![mk_block(
            0,
            vec![
                assign(
                    int_place(0),
                    Rvalue::Use(Operand::ConstInt(5, IntKind::Int)),
                ),
                check_stmt(
                    CheckKind::DivZero,
                    CheckFact::NonZero {
                        divisor: Operand::Copy(int_place(0)),
                        kind: IntKind::Int,
                        is_rem: false,
                    },
                ),
            ],
            Terminator::Return(None),
        )],
    );

    let fn_cert = LinearFnCert {
        blocks: vec![LinearBlockCert::Live(Vec::new())],
        block_ne: BTreeMap::new(),
        entry_edge: EdgeCert::live(Vec::new()),
        edges: BTreeMap::new(),
        unreachable_proofs: BTreeMap::new(),
        checks: BTreeMap::from([(
            (0, 1),
            CheckCert::choice(
                1,
                Recipe::from_steps(vec![Step::Add(vec![(FactRef::Bank(5), -1)])]),
            ),
        )]),
        returns: BTreeMap::new(),
        summary: None,
    };
    let cert = LinearModuleCert {
        scc_order: vec![vec![0]],
        functions: BTreeMap::from([(0, fn_cert)]),
        ..LinearModuleCert::default()
    };

    let range_rule = MirElemRule::Range {
        lo: MirRuleBound::Int(0),
        hi: MirRuleBound::Int(16),
        inclusive: true,
    };

    let mut ok_mir = empty_mir();
    ok_mir.functions.push(func.clone());
    ok_mir.consts.push(MirConst {
        id: ConstId(0),
        pkg: None,
        name: "GOOD".to_string(),
        ty: arr_ty.clone(),
        elem_rule: Some(range_rule.clone()),
        init: MirConstInit::Array {
            elem_ty: int_ty.clone(),
            elems: vec![
                MirConstInit::Int(0, IntKind::U8),
                MirConstInit::Int(16, IntKind::U8),
            ],
        },
    });
    let ok_report = certify_linear_module(&mut ok_mir, &cert);
    assert_eq!(ok_report.certified_checks, 1);
    assert_eq!(ok_report.rejected_checks, 0);

    let mut bad_arr = empty_mir();
    bad_arr.functions.push(func.clone());
    bad_arr.consts.push(MirConst {
        id: ConstId(0),
        pkg: None,
        name: "BAD".to_string(),
        ty: arr_ty.clone(),
        elem_rule: Some(range_rule),
        init: MirConstInit::Array {
            elem_ty: int_ty.clone(),
            elems: vec![
                MirConstInit::Int(0, IntKind::U8),
                MirConstInit::Int(200, IntKind::U8),
            ],
        },
    });
    let bad_arr_report = certify_linear_module(&mut bad_arr, &cert);
    assert_eq!(bad_arr_report.certified_checks, 0);
    assert_eq!(bad_arr_report.rejected_checks, 1);
    assert!(!bad_arr_report.rejections.is_empty());

    let mut bad_zero = empty_mir();
    bad_zero.functions.push(func);
    bad_zero.consts.push(MirConst {
        id: ConstId(0),
        pkg: None,
        name: "BAD_ZERO".to_string(),
        ty: arr_ty,
        elem_rule: Some(MirElemRule::Cmp {
            op: MirRuleCmpOp::Gt,
            rhs: MirRuleBound::Int(0),
        }),
        init: MirConstInit::ArrayZero {
            len: 2,
            elem_ty: int_ty,
        },
    });
    let bad_zero_report = certify_linear_module(&mut bad_zero, &cert);
    assert_eq!(bad_zero_report.certified_checks, 0);
    assert_eq!(bad_zero_report.rejected_checks, 1);
    assert!(!bad_zero_report.rejections.is_empty());
}

#[test]
fn pin_64_width_axioms_and_cross_width_call_guard() {
    use denim_sema::IntWidth;

    let mir = empty_mir();
    let shift63 = CheckFact::ShiftInRange {
        kind: IntKind::Int,
        shift: Operand::ConstInt(63, IntKind::Int),
    };
    let pin_bank = FactBank::new_for_width(IntWidth::Pin64);
    let port_bank = FactBank::new_for_width(IntWidth::Portable32Or64);
    let trivial = Recipe::from_steps(vec![Step::Add(Vec::new())]);
    let shift_cert = CheckCert::all(vec![trivial.clone(), trivial.clone()]);
    assert!(verify_check_cert(&pin_bank, &shift63, &shift_cert, &mir));
    assert!(!verify_check_cert(&port_bank, &shift63, &shift_cert, &mir));

    // A portable function calling a 64-bit-pinned function is rejected by certify_linear_module.
    let mut callee = mk_fn(
        1,
        "pinned_callee",
        0,
        Vec::new(),
        MirType::Void,
        vec![mk_block(0, Vec::new(), Terminator::Return(None))],
    );
    callee.int_width = IntWidth::Pin64;
    let caller = mk_fn(
        0,
        "portable_caller",
        0,
        Vec::new(),
        MirType::Void,
        vec![mk_block(
            0,
            vec![
                MirStmt::Call {
                    dest: None,
                    callee: FnId(1),
                    args: Vec::new(),
                    arg_spans: Vec::new(),
                    span: Span::new(0, 1),
                    line: 1,
                },
                MirStmt::Check {
                    kind: CheckKind::Bounds,
                    fact: Box::new(CheckFact::InBounds {
                        index: Operand::ConstInt(0, IntKind::Int),
                        len: Operand::ConstInt(1, IntKind::Int),
                    }),
                    proved: true,
                    certified: false,
                    check_id: 0,
                    template_check_idx: None,
                    span: Span::new(0, 1),
                    line: 1,
                },
            ],
            Terminator::Return(None),
        )],
    );
    let mut bad_mir = empty_mir();
    bad_mir.functions = vec![caller, callee];
    let mut cert = LinearModuleCert::default();
    cert.functions.insert(
        0,
        LinearFnCert {
            blocks: vec![LinearBlockCert::Live(Vec::new())],
            checks: [((0, 1), CheckCert::all(vec![trivial.clone(), trivial]))]
                .into_iter()
                .collect(),
            ..LinearFnCert::default()
        },
    );
    cert.functions.insert(
        1,
        LinearFnCert {
            blocks: vec![LinearBlockCert::Live(Vec::new())],
            ..LinearFnCert::default()
        },
    );
    let report = certify_linear_module(&mut bad_mir, &cert);
    assert_eq!(report.certified_checks, 0);
    assert_eq!(report.rejected_checks, 1);
    assert!(
        report
            .rejections
            .iter()
            .any(|r| r.reason.contains("cannot call 64-bit-pinned")),
        "{:?}",
        report.rejections
    );
}
