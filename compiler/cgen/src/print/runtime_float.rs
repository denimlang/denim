//! On-demand C11 float runtime helpers: bit-level math, UBSan-safe conversions,
//! exact power-of-two range checks, and dispatch to vendored Ryu and Wuffs runtimes.

use crate::c_ast::{CFile, StdRuntimeHelper};

use super::{runtime_ryu, runtime_wuffs};

pub(super) fn print_float_runtime(out: &mut String, file: &CFile) {
    let has_ops = file.std_helpers.contains(&StdRuntimeHelper::FloatOps);
    let has_ryu_f64 = file.std_helpers.contains(&StdRuntimeHelper::FloatPrintF64);
    let has_ryu_f32 = file.std_helpers.contains(&StdRuntimeHelper::FloatPrintF32);
    let has_fixed = file
        .std_helpers
        .contains(&StdRuntimeHelper::FloatPrintFixed);
    let has_parse = file.std_helpers.contains(&StdRuntimeHelper::FloatParseF64);
    let has_hpd = has_fixed || has_parse;

    if has_ops || has_ryu_f64 || has_ryu_f32 || has_hpd {
        out.push_str(FLOAT_BITS_HELPERS);
    }
    if has_ops {
        out.push_str(FLOAT_MATH_AND_CONV_HELPERS);
    }
    if has_ryu_f64 || has_parse {
        out.push_str(FLOAT_UMUL128_HELPER);
    }
    if has_ryu_f64 || has_ryu_f32 {
        runtime_ryu::print_ryu_runtime(out, has_ryu_f64, has_ryu_f32);
    }
    if has_hpd {
        runtime_wuffs::print_wuffs_runtime(out, has_fixed, has_parse);
    }
}

const FLOAT_BITS_HELPERS: &str = r#"
#if defined(__GNUC__) || defined(__clang__)
#define PROTO_RT_MAYBE_UNUSED __attribute__((unused))
#else
#define PROTO_RT_MAYBE_UNUSED
#endif

PROTO_RT_MAYBE_UNUSED static inline uint64_t proto_rt_f64_to_bits(double x) {
    uint64_t u = 0;
    memcpy(&u, &x, sizeof(u));
    return u;
}

PROTO_RT_MAYBE_UNUSED static inline double proto_rt_f64_from_bits(uint64_t u) {
    double x = 0.0;
    memcpy(&x, &u, sizeof(x));
    return x;
}

PROTO_RT_MAYBE_UNUSED static inline uint32_t proto_rt_f32_to_bits(float x) {
    uint32_t u = 0;
    memcpy(&u, &x, sizeof(u));
    return u;
}

PROTO_RT_MAYBE_UNUSED static inline float proto_rt_f32_from_bits(uint32_t u) {
    float x = 0.0f;
    memcpy(&x, &u, sizeof(x));
    return x;
}
"#;

const FLOAT_UMUL128_HELPER: &str = r#"
static inline uint64_t proto_rt_umul128(uint64_t a, uint64_t b, uint64_t *hi_out) {
    uint32_t a_lo = (uint32_t)a;
    uint32_t a_hi = (uint32_t)(a >> 32);
    uint32_t b_lo = (uint32_t)b;
    uint32_t b_hi = (uint32_t)(b >> 32);
    uint64_t b00 = (uint64_t)a_lo * b_lo;
    uint64_t b01 = (uint64_t)a_lo * b_hi;
    uint64_t b10 = (uint64_t)a_hi * b_lo;
    uint64_t b11 = (uint64_t)a_hi * b_hi;
    uint32_t b00_lo = (uint32_t)b00;
    uint32_t b00_hi = (uint32_t)(b00 >> 32);
    uint64_t mid1 = b10 + b00_hi;
    uint32_t mid1_lo = (uint32_t)mid1;
    uint32_t mid1_hi = (uint32_t)(mid1 >> 32);
    uint64_t mid2 = b01 + mid1_lo;
    uint32_t mid2_lo = (uint32_t)mid2;
    uint32_t mid2_hi = (uint32_t)(mid2 >> 32);
    *hi_out = b11 + mid1_hi + mid2_hi;
    return ((uint64_t)mid2_lo << 32) | b00_lo;
}
"#;

const FLOAT_MATH_AND_CONV_HELPERS: &str = r#"
PROTO_RT_MAYBE_UNUSED static inline double proto_rt_f64_abs(double x) {
    return proto_rt_f64_from_bits(proto_rt_f64_to_bits(x) & 0x7FFFFFFFFFFFFFFFULL);
}

PROTO_RT_MAYBE_UNUSED static inline float proto_rt_f32_abs(float x) {
    return proto_rt_f32_from_bits(proto_rt_f32_to_bits(x) & 0x7FFFFFFFU);
}

PROTO_RT_MAYBE_UNUSED static inline bool proto_rt_f64_is_nan(double x) {
    return x != x;
}

PROTO_RT_MAYBE_UNUSED static inline bool proto_rt_f32_is_nan(float x) {
    return x != x;
}

PROTO_RT_MAYBE_UNUSED static inline bool proto_rt_f64_is_finite(double x) {
    return (proto_rt_f64_to_bits(x) & 0x7FF0000000000000ULL) != 0x7FF0000000000000ULL;
}

PROTO_RT_MAYBE_UNUSED static inline bool proto_rt_f32_is_finite(float x) {
    return (proto_rt_f32_to_bits(x) & 0x7F800000U) != 0x7F800000U;
}

PROTO_RT_MAYBE_UNUSED static inline uint64_t proto_rt_f64_total_key(double x) {
    uint64_t u = proto_rt_f64_to_bits(x);
    if ((u & 0x7FFFFFFFFFFFFFFFULL) > 0x7FF0000000000000ULL) {
        return 0xFFFFFFFFFFFFFFFFULL;
    }
    return ((u >> 63) != 0ULL) ? ~u : (u ^ (1ULL << 63));
}

PROTO_RT_MAYBE_UNUSED static inline bool proto_rt_f64_total_lt(double a, double b) {
    return proto_rt_f64_total_key(a) < proto_rt_f64_total_key(b);
}

PROTO_RT_MAYBE_UNUSED static inline uint32_t proto_rt_f32_total_key(float x) {
    uint32_t u = proto_rt_f32_to_bits(x);
    if ((u & 0x7FFFFFFFU) > 0x7F800000U) {
        return 0xFFFFFFFFU;
    }
    return ((u >> 31) != 0U) ? ~u : (u ^ (1U << 31));
}

PROTO_RT_MAYBE_UNUSED static inline bool proto_rt_f32_total_lt(float a, float b) {
    return proto_rt_f32_total_key(a) < proto_rt_f32_total_key(b);
}

PROTO_RT_MAYBE_UNUSED static inline double proto_rt_f64_sqrt(double x) {
    return __builtin_sqrt(x);
}

PROTO_RT_MAYBE_UNUSED static inline float proto_rt_f32_sqrt(float x) {
    return __builtin_sqrtf(x);
}

PROTO_RT_MAYBE_UNUSED static inline double proto_rt_f64_trunc(double x) {
    uint64_t u = proto_rt_f64_to_bits(x);
    int exp = (int)((u >> 52) & 0x7FFU) - 1023;
    if (exp >= 52) { return x; }
    if (exp < 0) { return proto_rt_f64_from_bits(u & (1ULL << 63)); }
    uint64_t mask = (1ULL << (52 - exp)) - 1ULL;
    return proto_rt_f64_from_bits(u & ~mask);
}

PROTO_RT_MAYBE_UNUSED static inline float proto_rt_f32_trunc(float x) {
    uint32_t u = proto_rt_f32_to_bits(x);
    int exp = (int)((u >> 23) & 0xFFU) - 127;
    if (exp >= 23) { return x; }
    if (exp < 0) { return proto_rt_f32_from_bits(u & (1U << 31)); }
    uint32_t mask = (1U << (23 - exp)) - 1U;
    return proto_rt_f32_from_bits(u & ~mask);
}

PROTO_RT_MAYBE_UNUSED static inline double proto_rt_f64_floor(double x) {
    uint64_t u = proto_rt_f64_to_bits(x);
    int exp = (int)((u >> 52) & 0x7FFU) - 1023;
    if (exp >= 52) { return x; }
    if (exp < 0) {
        if ((u & 0x7FFFFFFFFFFFFFFFULL) == 0ULL) { return x; }
        return ((u >> 63) != 0ULL) ? -1.0 : 0.0;
    }
    uint64_t mask = (1ULL << (52 - exp)) - 1ULL;
    if ((u & mask) == 0ULL) { return x; }
    u &= ~mask;
    if ((u >> 63) != 0ULL) { u += (1ULL << (52 - exp)); }
    return proto_rt_f64_from_bits(u);
}

PROTO_RT_MAYBE_UNUSED static inline float proto_rt_f32_floor(float x) {
    uint32_t u = proto_rt_f32_to_bits(x);
    int exp = (int)((u >> 23) & 0xFFU) - 127;
    if (exp >= 23) { return x; }
    if (exp < 0) {
        if ((u & 0x7FFFFFFFU) == 0U) { return x; }
        return ((u >> 31) != 0U) ? -1.0f : 0.0f;
    }
    uint32_t mask = (1U << (23 - exp)) - 1U;
    if ((u & mask) == 0U) { return x; }
    u &= ~mask;
    if ((u >> 31) != 0U) { u += (1U << (23 - exp)); }
    return proto_rt_f32_from_bits(u);
}

PROTO_RT_MAYBE_UNUSED static inline double proto_rt_f64_ceil(double x) {
    uint64_t u = proto_rt_f64_to_bits(x);
    int exp = (int)((u >> 52) & 0x7FFU) - 1023;
    if (exp >= 52) { return x; }
    if (exp < 0) {
        if ((u & 0x7FFFFFFFFFFFFFFFULL) == 0ULL) { return x; }
        return ((u >> 63) != 0ULL) ? proto_rt_f64_from_bits(1ULL << 63) : 1.0;
    }
    uint64_t mask = (1ULL << (52 - exp)) - 1ULL;
    if ((u & mask) == 0ULL) { return x; }
    u &= ~mask;
    if ((u >> 63) == 0ULL) { u += (1ULL << (52 - exp)); }
    return proto_rt_f64_from_bits(u);
}

PROTO_RT_MAYBE_UNUSED static inline float proto_rt_f32_ceil(float x) {
    uint32_t u = proto_rt_f32_to_bits(x);
    int exp = (int)((u >> 23) & 0xFFU) - 127;
    if (exp >= 23) { return x; }
    if (exp < 0) {
        if ((u & 0x7FFFFFFFU) == 0U) { return x; }
        return ((u >> 31) != 0U) ? proto_rt_f32_from_bits(1U << 31) : 1.0f;
    }
    uint32_t mask = (1U << (23 - exp)) - 1U;
    if ((u & mask) == 0U) { return x; }
    u &= ~mask;
    if ((u >> 31) == 0U) { u += (1U << (23 - exp)); }
    return proto_rt_f32_from_bits(u);
}

PROTO_RT_MAYBE_UNUSED static inline double proto_rt_f64_round(double x) {
    uint64_t u = proto_rt_f64_to_bits(x);
    uint64_t sign = u & (1ULL << 63);
    int exp = (int)((u >> 52) & 0x7FFU) - 1023;
    if (exp >= 52) { return x; }
    if (exp < -1) { return proto_rt_f64_from_bits(sign); }
    if (exp == -1) { return proto_rt_f64_from_bits(sign | 0x3FF0000000000000ULL); }
    uint64_t half_bit = 1ULL << (51 - exp);
    uint64_t frac_mask = (1ULL << (52 - exp)) - 1ULL;
    u = (u + half_bit) & ~frac_mask;
    return proto_rt_f64_from_bits(u);
}

PROTO_RT_MAYBE_UNUSED static inline float proto_rt_f32_round(float x) {
    uint32_t u = proto_rt_f32_to_bits(x);
    uint32_t sign = u & (1U << 31);
    int exp = (int)((u >> 23) & 0xFFU) - 127;
    if (exp >= 23) { return x; }
    if (exp < -1) { return proto_rt_f32_from_bits(sign); }
    if (exp == -1) { return proto_rt_f32_from_bits(sign | 0x3F800000U); }
    uint32_t half_bit = 1U << (22 - exp);
    uint32_t frac_mask = (1U << (23 - exp)) - 1U;
    u = (u + half_bit) & ~frac_mask;
    return proto_rt_f32_from_bits(u);
}

PROTO_RT_MAYBE_UNUSED static inline float proto_rt_f64_to_f32(double x) {
    uint64_t u = proto_rt_f64_to_bits(x);
    if ((u & 0x7FF0000000000000ULL) == 0x7FF0000000000000ULL) {
        if ((u & 0x000FFFFFFFFFFFFFULL) != 0ULL) {
            return proto_rt_f32_from_bits(0x7FC00000U);
        }
        return proto_rt_f32_from_bits((uint32_t)((u >> 32) & 0x80000000U) | 0x7F800000U);
    }
    if (x >= 0x1.ffffffp+127) { return proto_rt_f32_from_bits(0x7F800000U); }
    if (x <= -0x1.ffffffp+127) { return proto_rt_f32_from_bits(0xFF800000U); }
    return (float)x;
}

PROTO_RT_MAYBE_UNUSED static inline bool proto_rt_f64_in_int_range(double x, uint8_t tag) {
    double t = proto_rt_f64_trunc(x);
    switch (tag) {
        case 0:
#if INTPTR_MAX == INT64_MAX
            return -0x1p+63 <= t && t < 0x1p+63;
#else
            return -0x1p+31 <= t && t < 0x1p+31;
#endif
        case 1: return -0x1p+7 <= t && t < 0x1p+7;
        case 2: return -0x1p+15 <= t && t < 0x1p+15;
        case 3: return -0x1p+31 <= t && t < 0x1p+31;
        case 4: return -0x1p+63 <= t && t < 0x1p+63;
        case 5: case 9: return 0.0 <= t && t < 0x1p+8;
        case 6: case 10: return 0.0 <= t && t < 0x1p+16;
        case 7: case 11: return 0.0 <= t && t < 0x1p+32;
        case 8: case 12: return 0.0 <= t && t < 0x1p+64;
        default: return false;
    }
}

PROTO_RT_MAYBE_UNUSED static inline bool proto_rt_f32_in_int_range(float x, uint8_t tag) {
    float t = proto_rt_f32_trunc(x);
    switch (tag) {
        case 0:
#if INTPTR_MAX == INT64_MAX
            return -0x1p+63f <= t && t < 0x1p+63f;
#else
            return -0x1p+31f <= t && t < 0x1p+31f;
#endif
        case 1: return -0x1p+7f <= t && t < 0x1p+7f;
        case 2: return -0x1p+15f <= t && t < 0x1p+15f;
        case 3: return -0x1p+31f <= t && t < 0x1p+31f;
        case 4: return -0x1p+63f <= t && t < 0x1p+63f;
        case 5: case 9: return 0.0f <= t && t < 0x1p+8f;
        case 6: case 10: return 0.0f <= t && t < 0x1p+16f;
        case 7: case 11: return 0.0f <= t && t < 0x1p+32f;
        case 8: case 12: return 0.0f <= t && t < 0x1p+64f;
        default: return false;
    }
}
"#;
