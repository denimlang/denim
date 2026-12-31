//! Canonical proof-store key hashing: body + contracts + callee summaries + prover version.

use std::collections::{BTreeMap, BTreeSet};

use denim_certify::linear::LinearSummary;
use denim_mir::{
    AssertOrigin, CheckFact, CheckKind, FormatKind, IndexContainer, LenContainer, MirConstInit,
    MirFn, MirModule, MirPrintPart, MirStmt, MirType, Operand, PayloadKind, Place, PlaceBase,
    Projection, Rvalue, Terminator,
};
use denim_sema::{
    BinaryOp, CapKind, ConstId, EnumId, FnId, IntKind, IntWidth, ParamMode, StdIntrinsic, StructId,
    UnaryOp,
};

use super::codec::{CERT_FORMAT_VERSION, encode_linear_summary};

/// Computes the 128-bit hex proof-store key for one non-cyclic function.
#[must_use]
#[allow(clippy::too_many_arguments)]
pub fn compute_fn_key(
    mir: &MirModule,
    func: &MirFn,
    functions: &[MirFn],
    entry_fn: Option<FnId>,
    linear_sums: &BTreeMap<usize, LinearSummary>,
    const_specs: &[Vec<(usize, i128)>],
    guarded_shrink_hints: &[(usize, Vec<usize>)],
    prover_version: &str,
) -> String {
    let mut ctx = KeyBuilder::new(mir, prover_version);
    ctx.h.write_u8(0); // single function key
    ctx.hash_fn_body(func, entry_fn == Some(func.id));
    ctx.h.write_usize(const_specs.len());
    for spec in const_specs {
        ctx.h.write_usize(spec.len());
        for &(pidx, val) in spec {
            ctx.h.write_usize(pidx);
            ctx.h.write_i128(val);
        }
    }
    ctx.h.write_usize(guarded_shrink_hints.len());
    for (pidx, fields) in guarded_shrink_hints {
        ctx.h.write_usize(*pidx);
        ctx.h.write_usize(fields.len());
        for &fi in fields {
            ctx.h.write_usize(fi);
        }
    }
    ctx.hash_referenced_items(functions, &[], linear_sums);
    ctx.h.finish_hex()
}

/// Computes the 128-bit hex proof-store key for one cyclic SCC of functions.
#[must_use]
pub fn compute_scc_key(
    mir: &MirModule,
    members: &[usize],
    functions: &[MirFn],
    entry_fn: Option<FnId>,
    linear_sums: &BTreeMap<usize, LinearSummary>,
    prover_version: &str,
) -> String {
    let mut ctx = KeyBuilder::new(mir, prover_version);
    ctx.h.write_u8(1); // cyclic SCC key
    ctx.h.write_usize(members.len());
    for (slot, &idx) in members.iter().enumerate() {
        ctx.fn_slots.insert(functions[idx].id.0, slot);
    }
    for &idx in members {
        let func = &functions[idx];
        ctx.hash_fn_body(func, entry_fn == Some(func.id));
    }
    ctx.hash_referenced_items(functions, members, linear_sums);
    ctx.h.finish_hex()
}

struct KeyHasher {
    hash: u128,
}

impl KeyHasher {
    fn new() -> Self {
        Self {
            hash: 0x6c62_272e_07bb_0142_62b8_2175_6295_c58d,
        }
    }

    fn write_bytes(&mut self, bytes: &[u8]) {
        const PRIME: u128 = 0x0000_0000_0100_0000_0000_0000_0000_013b;
        for &b in bytes {
            self.hash ^= u128::from(b);
            self.hash = self.hash.wrapping_mul(PRIME);
        }
    }

    fn write_u8(&mut self, v: u8) {
        self.write_bytes(&[v]);
    }

    fn write_bool(&mut self, v: bool) {
        self.write_u8(u8::from(v));
    }

    fn write_u32(&mut self, v: u32) {
        self.write_bytes(&v.to_le_bytes());
    }

    fn write_usize(&mut self, v: usize) {
        self.write_bytes(&(v as u64).to_le_bytes());
    }

    fn write_i128(&mut self, v: i128) {
        self.write_bytes(&v.to_le_bytes());
    }

    fn write_str(&mut self, s: &str) {
        self.write_usize(s.len());
        self.write_bytes(s.as_bytes());
    }

    fn finish_hex(self) -> String {
        format!("{:032x}", self.hash)
    }
}

struct KeyBuilder<'a> {
    mir: &'a MirModule,
    h: KeyHasher,
    fn_slots: BTreeMap<usize, usize>,
    ext_callees: Vec<usize>,
    seen_ext: BTreeSet<usize>,
    structs_to_hash: Vec<StructId>,
    seen_structs: BTreeSet<usize>,
    enums_to_hash: Vec<EnumId>,
    seen_enums: BTreeSet<usize>,
    consts_to_hash: Vec<ConstId>,
    seen_consts: BTreeSet<usize>,
}

impl<'a> KeyBuilder<'a> {
    fn new(mir: &'a MirModule, prover_version: &str) -> Self {
        let mut h = KeyHasher::new();
        h.write_u32(CERT_FORMAT_VERSION);
        h.write_str(prover_version);
        Self {
            mir,
            h,
            fn_slots: BTreeMap::new(),
            ext_callees: Vec::new(),
            seen_ext: BTreeSet::new(),
            structs_to_hash: Vec::new(),
            seen_structs: BTreeSet::new(),
            enums_to_hash: Vec::new(),
            seen_enums: BTreeSet::new(),
            consts_to_hash: Vec::new(),
            seen_consts: BTreeSet::new(),
        }
    }

    fn intern_callee(&mut self, fid: FnId) -> usize {
        if let Some(&slot) = self.fn_slots.get(&fid.0) {
            return slot;
        }
        let slot = self.fn_slots.len();
        self.fn_slots.insert(fid.0, slot);
        if self.seen_ext.insert(fid.0) {
            self.ext_callees.push(fid.0);
        }
        slot
    }

    fn note_struct(&mut self, sid: StructId) {
        if self.seen_structs.insert(sid.0) {
            self.structs_to_hash.push(sid);
        }
    }

    fn note_enum(&mut self, eid: EnumId) {
        if self.seen_enums.insert(eid.0) {
            self.enums_to_hash.push(eid);
        }
    }

    fn note_const(&mut self, cid: ConstId) {
        if self.seen_consts.insert(cid.0) {
            self.consts_to_hash.push(cid);
        }
    }

    fn hash_int_width(&mut self, width: IntWidth) {
        let tag = match width {
            IntWidth::Portable32Or64 => 0,
            IntWidth::Pin64 => 1,
        };
        self.h.write_u8(tag);
    }

    fn hash_fn_body(&mut self, func: &MirFn, is_entry: bool) {
        self.h.write_bool(is_entry);
        self.hash_int_width(func.int_width);
        self.h.write_bool(func.vis_pub);
        self.h.write_bool(func.has_declared_return_rule);
        self.h.write_bool(func.is_closure);
        self.h.write_bool(func.is_own_closure);
        // Raw pointers anywhere in the program change what may be proved here. Without
        // any, nothing is written, so those keys do not change between edits.
        if let Some((is_template, exposed)) = self.mir.exposure.key_parts(func) {
            self.h.write_bool(is_template);
            let exposed: Vec<usize> = exposed.collect();
            self.h.write_usize(exposed.len());
            for local in exposed {
                self.h.write_usize(local);
            }
        }
        self.h.write_usize(func.params.len());
        for &p in &func.params {
            self.h.write_usize(p.0);
        }
        self.h.write_usize(func.param_modes.len());
        for &m in &func.param_modes {
            self.hash_param_mode(m);
        }
        self.hash_type(&func.return_type);
        self.h.write_usize(func.locals.len());
        for loc in &func.locals {
            self.h.write_usize(loc.id.0);
            self.hash_type(&loc.ty);
            self.h.write_bool(loc.is_param);
            self.h.write_bool(loc.is_mut);
            self.hash_param_mode(loc.mode);
            self.h.write_bool(loc.is_borrowed);
        }
        self.h.write_usize(func.blocks.len());
        for bb in &func.blocks {
            self.h.write_usize(bb.id.0);
            self.h.write_usize(bb.stmts.len());
            for stmt in &bb.stmts {
                self.hash_stmt(stmt);
            }
            self.hash_terminator(&bb.terminator);
        }
    }

    fn hash_referenced_items(
        &mut self,
        functions: &[MirFn],
        scc_members: &[usize],
        linear_sums: &BTreeMap<usize, LinearSummary>,
    ) {
        let scc_ids: BTreeSet<usize> = scc_members.iter().map(|&i| functions[i].id.0).collect();
        let callees = std::mem::take(&mut self.ext_callees);
        let mut sum_buf = Vec::new();
        self.h.write_usize(callees.len());
        for callee_id in callees {
            if scc_ids.contains(&callee_id) {
                continue;
            }
            self.h.write_u8(1);
            if let Some(callee) = functions.get(callee_id) {
                self.hash_callee_contract(callee);
            } else {
                self.h.write_u8(0);
            }
            match linear_sums.get(&callee_id) {
                None => self.h.write_u8(0),
                Some(sum) => {
                    self.h.write_u8(1);
                    sum_buf.clear();
                    encode_linear_summary(sum, &mut sum_buf);
                    self.h.write_usize(sum_buf.len());
                    self.h.write_bytes(&sum_buf);
                }
            }
        }
        self.hash_type_and_const_closure();
    }

    fn hash_callee_contract(&mut self, callee: &MirFn) {
        self.h.write_u8(1);
        self.hash_int_width(callee.int_width);
        self.h.write_bool(callee.vis_pub);
        self.h.write_bool(callee.has_declared_return_rule);
        self.h.write_bool(callee.blocks.is_empty());
        self.h.write_usize(callee.params.len());
        for (&pid, &mode) in callee.params.iter().zip(callee.param_modes.iter()) {
            self.hash_param_mode(mode);
            self.hash_type(&callee.locals[pid.0].ty);
        }
        self.hash_type(&callee.return_type);
        // Hash entry `EntryAssume` checks so changes to explicit contracts invalidate callers.
        if let Some(entry_bb) = callee.blocks.first() {
            let assumes: Vec<&MirStmt> = entry_bb
                .stmts
                .iter()
                .filter(|s| {
                    matches!(
                        s,
                        MirStmt::Check { fact, .. }
                        if matches!(
                            fact.as_ref(),
                            CheckFact::Assert { origin: AssertOrigin::EntryAssume, .. }
                        )
                    )
                })
                .collect();
            self.h.write_usize(assumes.len());
            for stmt in assumes {
                self.hash_stmt(stmt);
            }
        }
    }

    fn hash_type_and_const_closure(&mut self) {
        let mut s_idx = 0;
        let mut e_idx = 0;
        let mut c_idx = 0;
        while s_idx < self.structs_to_hash.len()
            || e_idx < self.enums_to_hash.len()
            || c_idx < self.consts_to_hash.len()
        {
            while s_idx < self.structs_to_hash.len() {
                let sid = self.structs_to_hash[s_idx];
                s_idx += 1;
                self.h.write_u8(0xA1);
                if let Some(st) = self.mir.structs.get(sid.0) {
                    self.h.write_bool(st.is_copy);
                    self.h.write_bool(st.needs_drop);
                    self.h.write_usize(st.fields.len());
                    for f in &st.fields {
                        self.hash_type(&f.ty);
                    }
                }
            }
            while e_idx < self.enums_to_hash.len() {
                let eid = self.enums_to_hash[e_idx];
                e_idx += 1;
                self.h.write_u8(0xA2);
                if let Some(en) = self.mir.enums.get(eid.0) {
                    self.h.write_bool(en.is_copy);
                    self.h.write_bool(en.needs_drop);
                    self.h.write_usize(en.variants.len());
                    for v in &en.variants {
                        self.h.write_usize(v.fields.len());
                        for f in &v.fields {
                            self.hash_type(&f.ty);
                        }
                    }
                }
            }
            while c_idx < self.consts_to_hash.len() {
                let cid = self.consts_to_hash[c_idx];
                c_idx += 1;
                self.h.write_u8(0xA3);
                if let Some(cn) = self.mir.consts.get(cid.0) {
                    self.hash_type(&cn.ty);
                    self.hash_const_init(&cn.init);
                }
            }
        }
    }

    fn hash_param_mode(&mut self, mode: ParamMode) {
        let tag = match mode {
            ParamMode::Read => 0,
            ParamMode::Mut => 1,
            ParamMode::Own => 2,
        };
        self.h.write_u8(tag);
    }

    fn hash_int_kind(&mut self, k: IntKind) {
        let tag = match k {
            IntKind::Int => 0,
            IntKind::I8 => 1,
            IntKind::I16 => 2,
            IntKind::I32 => 3,
            IntKind::I64 => 4,
            IntKind::U8 => 5,
            IntKind::U16 => 6,
            IntKind::U32 => 7,
            IntKind::U64 => 8,
            IntKind::W8 => 9,
            IntKind::W16 => 10,
            IntKind::W32 => 11,
            IntKind::W64 => 12,
            IntKind::CChar
            | IntKind::CLong
            | IntKind::CULong
            | IntKind::CSize
            | IntKind::CSSize => k.to_tag(),
        };
        self.h.write_u8(tag);
    }

    fn hash_cap_kind(&mut self, k: CapKind) {
        let tag = match k {
            CapKind::Fs => 0,
            CapKind::Net => 1,
            CapKind::Proc => 2,
            CapKind::Vars => 3,
            CapKind::Clock => 4,
            CapKind::Random => 5,
            CapKind::Alloc => 6,
        };
        self.h.write_u8(tag);
    }

    fn hash_type(&mut self, ty: &MirType) {
        match ty {
            MirType::Int(k) => {
                self.h.write_u8(0);
                self.hash_int_kind(*k);
            }
            MirType::Bool => self.h.write_u8(1),
            MirType::String => self.h.write_u8(2),
            MirType::Void => self.h.write_u8(3),
            MirType::Array { len, elem } => {
                self.h.write_u8(4);
                self.h.write_usize(*len);
                self.hash_type(elem);
            }
            MirType::View { elem } => {
                self.h.write_u8(5);
                self.hash_type(elem);
            }
            MirType::List { elem } => {
                self.h.write_u8(6);
                self.hash_type(elem);
            }
            MirType::Ref { inner } => {
                self.h.write_u8(7);
                self.hash_type(inner);
            }
            MirType::Weak { inner } => {
                self.h.write_u8(8);
                self.hash_type(inner);
            }
            MirType::Atomic { inner } => {
                self.h.write_u8(9);
                self.hash_type(inner);
            }
            MirType::Lock { inner } => {
                self.h.write_u8(10);
                self.hash_type(inner);
            }
            MirType::Fn {
                is_mut,
                params,
                ret,
            } => {
                self.h.write_u8(11);
                self.h.write_bool(*is_mut);
                self.h.write_usize(params.len());
                for p in params {
                    self.hash_param_mode(p.mode);
                    self.hash_type(&p.ty);
                }
                self.hash_type(ret);
            }
            MirType::Struct(sid) => {
                self.h.write_u8(12);
                self.h.write_usize(sid.0);
                self.note_struct(*sid);
            }
            MirType::Enum(eid) => {
                self.h.write_u8(13);
                self.h.write_usize(eid.0);
                self.note_enum(*eid);
            }
            MirType::Option(inner) => {
                self.h.write_u8(14);
                self.hash_type(inner);
            }
            MirType::Result { ok, err } => {
                self.h.write_u8(15);
                self.hash_type(ok);
                self.hash_type(err);
            }
            MirType::Ptr(inner) => {
                self.h.write_u8(16);
                self.hash_type(inner);
            }
            MirType::Cap(k) => {
                self.h.write_u8(17);
                self.hash_cap_kind(*k);
            }
            MirType::Float(fk) => {
                self.h.write_u8(18);
                self.h.write_u8(*fk as u8);
            }
            MirType::TypeParam { id, is_copy } => {
                self.h.write_u8(19);
                self.h.write_usize(id.0);
                self.h.write_bool(*is_copy);
            }
            MirType::ViewPtr { inner, mutable } => {
                self.h.write_u8(20);
                self.h.write_bool(*mutable);
                self.hash_type(inner);
            }
            MirType::RawPtr(inner) => {
                self.h.write_u8(21);
                self.hash_type(inner);
            }
            MirType::RawMutPtr(inner) => {
                self.h.write_u8(22);
                self.hash_type(inner);
            }
        }
    }

    fn hash_const_init(&mut self, init: &MirConstInit) {
        match init {
            MirConstInit::Int(v, k) => {
                self.h.write_u8(0);
                self.h.write_i128(*v);
                self.hash_int_kind(*k);
            }
            MirConstInit::Float(bits, fk) => {
                self.h.write_u8(11);
                self.h.write_i128(i128::from(*bits));
                self.h.write_u8(*fk as u8);
            }
            MirConstInit::Bool(b) => {
                self.h.write_u8(1);
                self.h.write_bool(*b);
            }
            MirConstInit::String(s) => {
                self.h.write_u8(2);
                self.h.write_str(s);
            }
            MirConstInit::Array { elem_ty, elems } => {
                self.h.write_u8(3);
                self.hash_type(elem_ty);
                self.h.write_usize(elems.len());
                for e in elems {
                    self.hash_const_init(e);
                }
            }
            MirConstInit::ArrayZero { len, elem_ty } => {
                self.h.write_u8(4);
                self.h.write_usize(*len);
                self.hash_type(elem_ty);
            }
            MirConstInit::Struct { struct_id, fields } => {
                self.h.write_u8(5);
                self.note_struct(*struct_id);
                self.h.write_usize(fields.len());
                for (fi, val) in fields {
                    self.h.write_usize(*fi);
                    self.hash_const_init(val);
                }
            }
            MirConstInit::EnumVariant {
                enum_id,
                variant_idx,
                args,
            } => {
                self.h.write_u8(6);
                self.note_enum(*enum_id);
                self.h.write_usize(*variant_idx);
                self.h.write_usize(args.len());
                for a in args {
                    self.hash_const_init(a);
                }
            }
            MirConstInit::OptionSome(inner) => {
                self.h.write_u8(7);
                self.hash_const_init(inner);
            }
            MirConstInit::OptionNone => self.h.write_u8(8),
            MirConstInit::ResultOk(inner) => {
                self.h.write_u8(9);
                match inner {
                    None => self.h.write_u8(0),
                    Some(v) => {
                        self.h.write_u8(1);
                        self.hash_const_init(v);
                    }
                }
            }
            MirConstInit::ResultErr(inner) => {
                self.h.write_u8(10);
                self.hash_const_init(inner);
            }
        }
    }

    fn hash_place(&mut self, p: &Place) {
        match p.base {
            PlaceBase::Local(id) => {
                self.h.write_u8(0);
                self.h.write_usize(id.0);
            }
            PlaceBase::Deref(id) => {
                self.h.write_u8(1);
                self.h.write_usize(id.0);
            }
            PlaceBase::Global(gid) => {
                self.h.write_u8(2);
                self.h.write_usize(gid.0);
            }
        }
        self.h.write_usize(p.projections.len());
        for proj in &p.projections {
            match proj {
                Projection::Field {
                    struct_id,
                    field_idx,
                    field_ty,
                } => {
                    self.h.write_u8(0);
                    self.note_struct(*struct_id);
                    self.h.write_usize(*field_idx);
                    self.hash_type(field_ty);
                }
                Projection::Index {
                    index,
                    elem_ty,
                    container,
                } => {
                    self.h.write_u8(1);
                    self.hash_operand(index);
                    self.hash_type(elem_ty);
                    self.hash_index_container(*container);
                }
                Projection::RefDeref { inner_ty } => {
                    self.h.write_u8(2);
                    self.hash_type(inner_ty);
                }
                Projection::PtrDeref { inner_ty } => {
                    self.h.write_u8(3);
                    self.hash_type(inner_ty);
                }
            }
        }
        self.hash_type(&p.ty);
    }

    fn hash_index_container(&mut self, c: IndexContainer) {
        match c {
            IndexContainer::FixedArray(n) => {
                self.h.write_u8(0);
                self.h.write_usize(n);
            }
            IndexContainer::View => self.h.write_u8(1),
            IndexContainer::List => self.h.write_u8(2),
            IndexContainer::String => self.h.write_u8(3),
        }
    }

    fn hash_len_container(&mut self, c: LenContainer) {
        match c {
            LenContainer::FixedArray(n) => {
                self.h.write_u8(0);
                self.h.write_usize(n);
            }
            LenContainer::View => self.h.write_u8(1),
            LenContainer::List => self.h.write_u8(2),
            LenContainer::String => self.h.write_u8(3),
        }
    }

    fn hash_operand(&mut self, op: &Operand) {
        match op {
            Operand::Copy(p) => {
                self.h.write_u8(0);
                self.hash_place(p);
            }
            Operand::Move(p) => {
                self.h.write_u8(1);
                self.hash_place(p);
            }
            Operand::ConstInt(v, k) => {
                self.h.write_u8(2);
                self.h.write_i128(*v);
                self.hash_int_kind(*k);
            }
            Operand::ConstIntLimit { is_max, type_param } => {
                self.h.write_u8(8);
                self.h.write_u8(u8::from(*is_max));
                self.h.write_u8(u8::from(type_param.is_some()));
                if let Some(tp) = type_param {
                    self.h.write_usize(tp.0);
                }
            }
            Operand::ConstBool(b) => {
                self.h.write_u8(3);
                self.h.write_bool(*b);
            }
            Operand::ConstString(s) => {
                self.h.write_u8(4);
                self.h.write_str(s);
            }
            Operand::ConstRef(cid) => {
                self.h.write_u8(5);
                self.h.write_usize(cid.0);
                self.note_const(*cid);
            }
            Operand::AddrOf(p) => {
                self.h.write_u8(6);
                self.hash_place(p);
            }
            Operand::FnRef(fid) => {
                self.h.write_u8(7);
                let slot = self.intern_callee(*fid);
                self.h.write_usize(slot);
            }
        }
    }

    fn hash_payload_kind(&mut self, kind: PayloadKind) {
        match kind {
            PayloadKind::Enum {
                enum_id,
                variant_idx,
            } => {
                self.h.write_u8(0);
                self.note_enum(enum_id);
                self.h.write_usize(variant_idx);
            }
            PayloadKind::OptionSome => self.h.write_u8(1),
            PayloadKind::ResultOk => self.h.write_u8(2),
            PayloadKind::ResultErr => self.h.write_u8(3),
        }
    }

    fn hash_unary_op(&mut self, op: UnaryOp) {
        let tag = match op {
            UnaryOp::Neg => 0,
            UnaryOp::Not => 1,
            UnaryOp::BitNot => 2,
            UnaryOp::Deref => 3,
        };
        self.h.write_u8(tag);
    }

    fn hash_binary_op(&mut self, op: BinaryOp) {
        let tag = match op {
            BinaryOp::Add => 0,
            BinaryOp::Sub => 1,
            BinaryOp::Mul => 2,
            BinaryOp::Div => 3,
            BinaryOp::Rem => 4,
            BinaryOp::Eq => 5,
            BinaryOp::NotEq => 6,
            BinaryOp::Lt => 7,
            BinaryOp::LtEq => 8,
            BinaryOp::Gt => 9,
            BinaryOp::GtEq => 10,
            BinaryOp::And => 11,
            BinaryOp::Or => 12,
            BinaryOp::BitAnd => 13,
            BinaryOp::BitOr => 14,
            BinaryOp::BitXor => 15,
            BinaryOp::Shl => 16,
            BinaryOp::Shr => 17,
        };
        self.h.write_u8(tag);
    }

    fn hash_std_intrinsic(&mut self, kind: StdIntrinsic) {
        self.h.write_u8(kind as u8);
    }

    fn hash_rvalue(&mut self, rv: &Rvalue) {
        match rv {
            Rvalue::Use(op) => {
                self.h.write_u8(0);
                self.hash_operand(op);
            }
            Rvalue::ConstFloat { bits, kind } => {
                self.h.write_u8(51);
                self.h.write_i128(i128::from(*bits));
                self.h.write_u8(*kind as u8);
            }
            Rvalue::Unary { op, operand, ty } => {
                self.h.write_u8(1);
                self.hash_unary_op(*op);
                self.hash_operand(operand);
                self.hash_type(ty);
            }
            Rvalue::Binary {
                op,
                lhs,
                rhs,
                operand_ty,
                result_ty,
            } => {
                self.h.write_u8(2);
                self.hash_binary_op(*op);
                self.hash_operand(lhs);
                self.hash_operand(rhs);
                self.hash_type(operand_ty);
                self.hash_type(result_ty);
            }
            Rvalue::Widen { operand, from, to } => {
                self.h.write_u8(3);
                self.hash_operand(operand);
                self.hash_int_kind(*from);
                self.hash_int_kind(*to);
            }
            Rvalue::Convert { operand, from, to } => {
                self.h.write_u8(4);
                self.hash_operand(operand);
                self.hash_int_kind(*from);
                self.hash_int_kind(*to);
            }
            Rvalue::IntFits { operand, from, to } => {
                self.h.write_u8(49);
                self.hash_operand(operand);
                self.hash_int_kind(*from);
                self.hash_int_kind(*to);
            }
            Rvalue::ArrayToView {
                place,
                len,
                elem_ty,
            } => {
                self.h.write_u8(5);
                self.hash_place(place);
                self.h.write_usize(*len);
                self.hash_type(elem_ty);
            }
            Rvalue::Slice {
                place,
                container,
                elem_ty,
                start,
                end,
                inclusive,
            } => {
                self.h.write_u8(6);
                self.hash_place(place);
                self.hash_index_container(*container);
                self.hash_type(elem_ty);
                self.hash_operand(start);
                self.hash_operand(end);
                self.h.write_bool(*inclusive);
            }
            Rvalue::Len { place, container } => {
                self.h.write_u8(7);
                self.hash_place(place);
                self.hash_len_container(*container);
            }
            _ => self.hash_rvalue_rest(rv),
        }
    }

    fn hash_rvalue_rest(&mut self, rv: &Rvalue) {
        match rv {
            Rvalue::ArrayLit { elem_ty, elems } | Rvalue::ListLit { elem_ty, elems } => {
                self.h.write_u8(if matches!(rv, Rvalue::ArrayLit { .. }) {
                    8
                } else {
                    18
                });
                self.hash_type(elem_ty);
                self.h.write_usize(elems.len());
                for e in elems {
                    self.hash_operand(e);
                }
            }
            Rvalue::ArrayZero { len, elem_ty } => {
                self.h.write_u8(9);
                self.h.write_usize(*len);
                self.hash_type(elem_ty);
            }
            Rvalue::StructLit { struct_id, fields } => {
                self.h.write_u8(10);
                self.note_struct(*struct_id);
                self.h.write_usize(fields.len());
                for (fi, op) in fields {
                    self.h.write_usize(*fi);
                    self.hash_operand(op);
                }
            }
            Rvalue::EnumLit {
                enum_id,
                variant_idx,
                args,
            } => {
                self.h.write_u8(11);
                self.note_enum(*enum_id);
                self.h.write_usize(*variant_idx);
                self.h.write_usize(args.len());
                for a in args {
                    self.hash_operand(a);
                }
            }
            Rvalue::OptionSome(op) | Rvalue::ResultErr(op) => {
                self.h.write_u8(if matches!(rv, Rvalue::OptionSome(_)) {
                    12
                } else {
                    15
                });
                self.hash_operand(op);
            }
            Rvalue::OptionNone => self.h.write_u8(13),
            Rvalue::ResultOk(opt) => {
                self.h.write_u8(14);
                match opt {
                    None => self.h.write_u8(0),
                    Some(op) => {
                        self.h.write_u8(1);
                        self.hash_operand(op);
                    }
                }
            }
            _ => self.hash_rvalue_containers(rv),
        }
    }

    fn hash_rvalue_containers(&mut self, rv: &Rvalue) {
        match rv {
            Rvalue::ReadTag(p) => {
                self.h.write_u8(16);
                self.hash_place(p);
            }
            Rvalue::ReadPayload {
                place,
                kind,
                field_idx,
                move_out,
            } => {
                self.h.write_u8(17);
                self.hash_place(place);
                self.hash_payload_kind(*kind);
                self.h.write_usize(*field_idx);
                self.h.write_bool(*move_out);
            }
            Rvalue::AddrOfPayload {
                place,
                kind,
                field_idx,
            } => {
                self.h.write_u8(20);
                self.hash_place(place);
                self.hash_payload_kind(*kind);
                self.h.write_usize(*field_idx);
            }
            Rvalue::ListToView { place, elem_ty }
            | Rvalue::ListPop { place, elem_ty }
            | Rvalue::ListClone { place, elem_ty } => {
                let tag = match rv {
                    Rvalue::ListToView { .. } => 21,
                    Rvalue::ListPop { .. } => 22,
                    _ => 23,
                };
                self.h.write_u8(tag);
                self.hash_place(place);
                self.hash_type(elem_ty);
            }
            Rvalue::ReadString(place) => {
                self.h.write_u8(46);
                self.hash_place(place);
            }
            Rvalue::ListZero { elem_ty } => {
                self.h.write_u8(24);
                self.hash_type(elem_ty);
            }
            Rvalue::ValueClone { place, ty } => {
                self.h.write_u8(25);
                self.hash_place(place);
                self.hash_type(ty);
            }
            _ => self.hash_rvalue_alloc(rv),
        }
    }

    fn hash_rvalue_alloc(&mut self, rv: &Rvalue) {
        match rv {
            Rvalue::ListTryClone {
                place,
                elem_ty,
                err_enum,
            }
            | Rvalue::ValueTryClone {
                place,
                ty: elem_ty,
                err_enum,
            } => {
                let tag = if matches!(rv, Rvalue::ListTryClone { .. }) {
                    26
                } else {
                    27
                };
                self.h.write_u8(tag);
                self.hash_place(place);
                self.hash_type(elem_ty);
                self.note_enum(*err_enum);
            }
            Rvalue::ListTryPush {
                place,
                elem_ty,
                value,
                err_enum,
            }
            | Rvalue::ListTryReserve {
                place,
                elem_ty,
                cap: value,
                err_enum,
            } => {
                let tag = if matches!(rv, Rvalue::ListTryPush { .. }) {
                    28
                } else {
                    29
                };
                self.h.write_u8(tag);
                self.hash_place(place);
                self.hash_type(elem_ty);
                self.hash_operand(value);
                self.note_enum(*err_enum);
            }
            Rvalue::CloneIn { place, ty } => {
                self.h.write_u8(30);
                self.hash_place(place);
                self.hash_type(ty);
            }
            Rvalue::TryCloneIn {
                place,
                ty,
                err_enum,
            } => {
                self.h.write_u8(31);
                self.hash_place(place);
                self.hash_type(ty);
                self.note_enum(*err_enum);
            }
            Rvalue::RefNew { inner_ty, value }
            | Rvalue::AtomicNew { inner_ty, value }
            | Rvalue::LockNew { inner_ty, value } => {
                let tag = match rv {
                    Rvalue::RefNew { .. } => 32,
                    Rvalue::AtomicNew { .. } => 33,
                    _ => 34,
                };
                self.h.write_u8(tag);
                self.hash_type(inner_ty);
                self.hash_operand(value);
            }
            Rvalue::RefTryNew {
                inner_ty,
                value,
                err_enum,
            } => {
                self.h.write_u8(35);
                self.hash_type(inner_ty);
                self.hash_operand(value);
                self.note_enum(*err_enum);
            }
            Rvalue::RefTryMakeMut {
                place,
                inner_ty,
                err_enum,
            } => {
                self.h.write_u8(50);
                self.hash_place(place);
                self.hash_type(inner_ty);
                self.note_enum(*err_enum);
            }
            _ => self.hash_rvalue_runtime(rv),
        }
    }

    fn hash_list_try_insert(
        &mut self,
        place: &Place,
        elem_ty: &MirType,
        index: &Operand,
        value: &Operand,
        err_enum: EnumId,
    ) {
        self.h.write_u8(51);
        self.hash_place(place);
        self.hash_type(elem_ty);
        self.hash_operand(index);
        self.hash_operand(value);
        self.note_enum(err_enum);
    }

    fn hash_rvalue_runtime(&mut self, rv: &Rvalue) {
        match rv {
            Rvalue::ListTryInsert {
                place,
                elem_ty,
                index,
                value,
                err_enum,
            } => self.hash_list_try_insert(place, elem_ty, index, value, *err_enum),
            Rvalue::RefClone { place, inner_ty }
            | Rvalue::RefGet { place, inner_ty }
            | Rvalue::RefMakeMut { place, inner_ty }
            | Rvalue::WeakNew { place, inner_ty }
            | Rvalue::WeakUpgrade { place, inner_ty }
            | Rvalue::WeakClone { place, inner_ty }
            | Rvalue::AtomicLoad { place, inner_ty }
            | Rvalue::LockGet { place, inner_ty } => {
                let tag = match rv {
                    Rvalue::RefClone { .. } => 36,
                    Rvalue::RefGet { .. } => 37,
                    Rvalue::WeakNew { .. } => 38,
                    Rvalue::WeakUpgrade { .. } => 39,
                    Rvalue::WeakClone { .. } => 40,
                    Rvalue::AtomicLoad { .. } => 41,
                    Rvalue::RefMakeMut { .. } => 49,
                    _ => 42,
                };
                self.h.write_u8(tag);
                self.hash_place(place);
                self.hash_type(inner_ty);
            }
            Rvalue::RefSame { lhs, rhs, inner_ty } => {
                self.h.write_u8(43);
                self.hash_operand(lhs);
                self.hash_operand(rhs);
                self.hash_type(inner_ty);
            }
            Rvalue::AtomicAdd {
                place,
                inner_ty,
                delta,
            }
            | Rvalue::LockReplace {
                place,
                inner_ty,
                value: delta,
            } => {
                self.h.write_u8(if matches!(rv, Rvalue::AtomicAdd { .. }) {
                    44
                } else {
                    45
                });
                self.hash_place(place);
                self.hash_type(inner_ty);
                self.hash_operand(delta);
            }
            Rvalue::AtomicCompareExchange {
                place,
                inner_ty,
                current,
                new,
            } => {
                self.h.write_u8(63);
                self.hash_place(place);
                self.hash_type(inner_ty);
                self.hash_operand(current);
                self.hash_operand(new);
            }
            Rvalue::Replace { place, ty, value } => {
                self.h.write_u8(52);
                self.hash_place(place);
                self.hash_type(ty);
                self.hash_operand(value);
            }
            Rvalue::StdIntrinsic { kind, args, ret_ty } => {
                self.h.write_u8(46);
                self.hash_std_intrinsic(*kind);
                self.h.write_usize(args.len());
                for a in args {
                    self.hash_operand(a);
                }
                self.hash_type(ret_ty);
            }
            Rvalue::MakeClosure {
                fn_id,
                is_own,
                mutates_capture,
                captures,
                fn_ty,
            } => {
                self.h.write_u8(47);
                let slot = self.intern_callee(*fn_id);
                self.h.write_usize(slot);
                self.h.write_bool(*is_own);
                self.h.write_bool(*mutates_capture);
                self.h.write_usize(captures.len());
                for c in captures {
                    self.hash_operand(&c.operand);
                    self.hash_place(&c.outer_place);
                    self.hash_type(&c.ty);
                    self.h.write_bool(c.mutable);
                    self.h.write_bool(c.mutated);
                    self.h.write_bool(c.by_move);
                }
                self.hash_type(fn_ty);
            }
            Rvalue::Format { kind, parts } => {
                self.h.write_u8(48);
                self.hash_format_kind(kind);
                self.hash_print_parts(parts);
            }
            Rvalue::ViewAddrOf { place, mutable } => {
                self.h.write_u8(56);
                self.hash_place(place);
                self.h.write_bool(*mutable);
            }
            Rvalue::PtrSame { lhs, rhs } => {
                self.h.write_u8(57);
                self.hash_operand(lhs);
                self.hash_operand(rhs);
            }
            Rvalue::SizeOf(ty) => {
                self.h.write_u8(58);
                self.hash_type(ty);
            }
            Rvalue::AlignOf(ty) => {
                self.h.write_u8(59);
                self.hash_type(ty);
            }
            Rvalue::RawRead { ptr, ty } => {
                self.h.write_u8(60);
                self.hash_operand(ptr);
                self.hash_type(ty);
            }
            Rvalue::RawSlice {
                ptr,
                len,
                elem_ty,
                mutable,
            } => {
                self.h.write_u8(61);
                self.hash_operand(ptr);
                self.hash_operand(len);
                self.hash_type(elem_ty);
                self.h.write_bool(*mutable);
            }
            Rvalue::PtrCast { operand, from, to } => {
                self.h.write_u8(62);
                self.hash_operand(operand);
                self.hash_type(from);
                self.hash_type(to);
            }
            _ => unreachable!("handled in hash_rvalue"),
        }
    }

    fn hash_format_kind(&mut self, kind: &FormatKind) {
        match kind {
            FormatKind::String => self.h.write_u8(0),
            FormatKind::Writer {
                receiver,
                write_fn,
                arg_is_str,
                ret_ty,
            } => {
                self.h.write_u8(1);
                self.hash_operand(receiver);
                self.h.write_usize(write_fn.0);
                self.h.write_bool(*arg_is_str);
                self.hash_type(ret_ty);
            }
        }
    }

    fn hash_print_parts(&mut self, parts: &[MirPrintPart]) {
        self.h.write_usize(parts.len());
        for p in parts {
            match p {
                MirPrintPart::Literal(s) => {
                    self.h.write_u8(0);
                    self.h.write_str(s);
                }
                MirPrintPart::Value { operand, ty, .. } => {
                    self.h.write_u8(1);
                    self.hash_operand(operand);
                    self.hash_type(ty);
                }
            }
        }
    }

    fn hash_check_kind(&mut self, kind: CheckKind) {
        let tag = match kind {
            CheckKind::Overflow => 0,
            CheckKind::Bounds => 1,
            CheckKind::DivZero => 2,
            CheckKind::ShiftRange => 3,
            CheckKind::ConvRange => 4,
            CheckKind::Panic => 5,
            CheckKind::Assert => 6,
            CheckKind::TestAssert => 7,
            CheckKind::BorrowDistinct => 8,
            CheckKind::StackDepth => 9,
        };
        self.h.write_u8(tag);
    }

    fn hash_check_fact(&mut self, fact: &CheckFact) {
        match fact {
            CheckFact::ArithNoOverflow { op, kind, lhs, rhs } => {
                self.h.write_u8(0);
                self.hash_binary_op(*op);
                self.hash_int_kind(*kind);
                self.hash_operand(lhs);
                self.hash_operand(rhs);
            }
            CheckFact::NegNoOverflow { kind, operand } => {
                self.h.write_u8(1);
                self.hash_int_kind(*kind);
                self.hash_operand(operand);
            }
            CheckFact::DivNoOverflow { kind, lhs, rhs }
            | CheckFact::ShlNoOverflow { kind, lhs, rhs } => {
                self.h
                    .write_u8(if matches!(fact, CheckFact::DivNoOverflow { .. }) {
                        2
                    } else {
                        3
                    });
                self.hash_int_kind(*kind);
                self.hash_operand(lhs);
                self.hash_operand(rhs);
            }
            CheckFact::NonZero {
                kind,
                divisor,
                is_rem,
            } => {
                self.h.write_u8(4);
                self.hash_int_kind(*kind);
                self.hash_operand(divisor);
                self.h.write_bool(*is_rem);
            }
            CheckFact::ShiftInRange { kind, shift } => {
                self.h.write_u8(5);
                self.hash_int_kind(*kind);
                self.hash_operand(shift);
            }
            CheckFact::InBounds { index, len } => {
                self.h.write_u8(6);
                self.hash_operand(index);
                self.hash_operand(len);
            }
            CheckFact::SliceInBounds {
                start,
                end,
                len,
                inclusive,
            } => {
                self.h.write_u8(7);
                self.hash_operand(start);
                self.hash_operand(end);
                self.hash_operand(len);
                self.h.write_bool(*inclusive);
            }
            CheckFact::InIntRange { value, from, to } => {
                self.h.write_u8(8);
                self.hash_operand(value);
                self.hash_int_kind(*from);
                self.hash_int_kind(*to);
            }
            CheckFact::Panic { .. } => self.h.write_u8(9),
            CheckFact::StackDepth { below } => {
                self.h.write_u8(12);
                self.h.write_i128(i128::from(*below));
            }
            CheckFact::Assert {
                cond,
                is_test,
                walks_list,
                origin,
                ..
            } => {
                self.h.write_u8(10);
                self.hash_operand(cond);
                self.h.write_bool(*is_test);
                self.h.write_bool(*walks_list);
                self.hash_assert_origin(origin);
            }
            CheckFact::DisjointRanges {
                a_start,
                a_end,
                a_incl,
                b_start,
                b_end,
                b_incl,
            } => {
                self.h.write_u8(11);
                self.hash_operand(a_start);
                self.hash_operand(a_end);
                self.h.write_u8(u8::from(*a_incl));
                self.hash_operand(b_start);
                self.hash_operand(b_end);
                self.h.write_u8(u8::from(*b_incl));
            }
        }
    }

    fn hash_assert_origin(&mut self, origin: &AssertOrigin) {
        let otag = match origin {
            AssertOrigin::Body => 0,
            AssertOrigin::CallerReq { inferred, .. } => {
                self.h.write_u8(1);
                self.h.write_u8(u8::from(*inferred));
                return;
            }
            AssertOrigin::EntryAssume => 2,
            AssertOrigin::CalleePromise { .. } => 3,
            AssertOrigin::StructInvariant { .. } => 4,
            AssertOrigin::ElemRule { .. } => 5,
            AssertOrigin::LoopInvariant { header_bb } => {
                self.h.write_u8(6);
                self.h.write_usize(header_bb.0);
                return;
            }
            AssertOrigin::LoopTermination { .. } => 7,
            AssertOrigin::EnumFieldRule { .. } => 8,
        };
        self.h.write_u8(otag);
    }

    fn hash_stmt(&mut self, stmt: &MirStmt) {
        match stmt {
            MirStmt::Assign { place, rvalue, .. } => {
                self.h.write_u8(0);
                self.hash_place(place);
                self.hash_rvalue(rvalue);
            }
            MirStmt::Check { kind, fact, .. } => {
                self.h.write_u8(1);
                self.hash_check_kind(*kind);
                self.hash_check_fact(fact);
            }
            MirStmt::Call {
                dest, callee, args, ..
            } => {
                self.h.write_u8(2);
                self.hash_opt_place(dest.as_ref());
                let slot = self.intern_callee(*callee);
                self.h.write_usize(slot);
                self.h.write_usize(args.len());
                for a in args {
                    self.hash_operand(a);
                }
            }
            MirStmt::CallIndirect {
                dest,
                callee,
                args,
                arg_modes,
                ret_ty,
                ..
            } => {
                self.h.write_u8(3);
                self.hash_opt_place(dest.as_ref());
                self.hash_operand(callee);
                self.h.write_usize(args.len());
                for a in args {
                    self.hash_operand(a);
                }
                for &m in arg_modes {
                    self.hash_param_mode(m);
                }
                self.hash_type(ret_ty);
            }
            MirStmt::ConceptCall {
                dest,
                args,
                arg_modes,
                ..
            } => {
                self.h.write_u8(19);
                self.hash_opt_place(dest.as_ref());
                self.h.write_usize(args.len());
                for a in args {
                    self.hash_operand(a);
                }
                for &m in arg_modes {
                    self.hash_param_mode(m);
                }
            }
            MirStmt::ListPush {
                place,
                elem_ty,
                value,
                ..
            }
            | MirStmt::ListTruncate {
                place,
                elem_ty,
                new_len: value,
                ..
            }
            | MirStmt::ListReserve {
                place,
                elem_ty,
                cap: value,
                ..
            } => {
                let tag = match stmt {
                    MirStmt::ListPush { .. } => 4,
                    MirStmt::ListTruncate { .. } => 5,
                    _ => 6,
                };
                self.h.write_u8(tag);
                self.hash_place(place);
                self.hash_type(elem_ty);
                self.hash_operand(value);
            }
            MirStmt::ListClear { place, elem_ty, .. } => {
                self.h.write_u8(7);
                self.hash_place(place);
                self.hash_type(elem_ty);
            }
            _ => self.hash_stmt_runtime(stmt),
        }
    }

    fn hash_stmt_runtime(&mut self, stmt: &MirStmt) {
        match stmt {
            MirStmt::AtomicStore {
                place,
                inner_ty,
                value,
                ..
            }
            | MirStmt::LockSet {
                place,
                inner_ty,
                value,
                ..
            } => {
                let tag = if matches!(stmt, MirStmt::AtomicStore { .. }) {
                    9
                } else {
                    10
                };
                self.h.write_u8(tag);
                self.hash_place(place);
                self.hash_type(inner_ty);
                self.hash_operand(value);
            }
            MirStmt::LoanStart { .. } => self.h.write_u8(11),
            MirStmt::LoanEnd(_) => self.h.write_u8(12),
            MirStmt::LiveEnd { local } => {
                self.h.write_u8(13);
                self.h.write_usize(local.0);
            }
            MirStmt::Drop { place, ty } => {
                self.h.write_u8(14);
                self.hash_place(place);
                self.hash_type(ty);
            }
            MirStmt::ContextPush {
                kind,
                value,
                is_alloc_none,
                ..
            } => {
                self.h.write_u8(15);
                self.hash_cap_kind(*kind);
                self.hash_operand(value);
                self.h.write_bool(*is_alloc_none);
            }
            MirStmt::ContextPop { kind, .. } => {
                self.h.write_u8(16);
                self.hash_cap_kind(*kind);
            }
            MirStmt::Print { to_stderr, .. } => {
                self.h.write_u8(17);
                self.h.write_u8(u8::from(*to_stderr));
            }
            MirStmt::Swap { a, b, ty, .. } => {
                self.h.write_u8(20);
                self.hash_place(a);
                self.hash_place(b);
                self.hash_type(ty);
            }
            MirStmt::ListInsert {
                place,
                elem_ty,
                index,
                value,
                ..
            } => {
                self.h.write_u8(21);
                self.hash_place(place);
                self.hash_type(elem_ty);
                self.hash_operand(index);
                self.hash_operand(value);
            }
            MirStmt::RefMakeMutEnd { value } => {
                self.h.write_u8(23);
                self.hash_operand(value);
            }
            MirStmt::RawWrite { ptr, value, ty, .. } => {
                self.h.write_u8(22);
                self.hash_operand(ptr);
                self.hash_operand(value);
                self.hash_type(ty);
            }
            _ => unreachable!("handled in hash_stmt"),
        }
    }

    fn hash_opt_place(&mut self, p: Option<&Place>) {
        match p {
            None => self.h.write_u8(0),
            Some(pl) => {
                self.h.write_u8(1);
                self.hash_place(pl);
            }
        }
    }

    fn hash_terminator(&mut self, term: &Terminator) {
        match term {
            Terminator::Goto(bb) => {
                self.h.write_u8(0);
                self.h.write_usize(bb.0);
            }
            Terminator::Branch {
                cond,
                then_bb,
                else_bb,
                ..
            } => {
                self.h.write_u8(1);
                self.hash_operand(cond);
                self.h.write_usize(then_bb.0);
                self.h.write_usize(else_bb.0);
            }
            Terminator::Return(opt) => {
                self.h.write_u8(2);
                match opt {
                    None => self.h.write_u8(0),
                    Some(op) => {
                        self.h.write_u8(1);
                        self.hash_operand(op);
                    }
                }
            }
            Terminator::Unreachable => self.h.write_u8(3),
        }
    }
}
