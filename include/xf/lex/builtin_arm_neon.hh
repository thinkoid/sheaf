#pragma once

#include <string_view>

namespace xf {

// Clean-room ARMv8-A AArch64 ACLE <arm_neon.h> backed by sheaf vector types and __xf_neon_* builtins.
inline constexpr std::string_view k_builtin_arm_neon_h = R"neon(
#ifndef __XF_ARM_NEON_H
#define __XF_ARM_NEON_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef signed char    int8_t;
typedef short          int16_t;
typedef int            int32_t;
typedef long           int64_t;
typedef unsigned char  uint8_t;
typedef unsigned short uint16_t;
typedef unsigned int   uint32_t;
typedef unsigned long  uint64_t;
typedef float          float32_t;
typedef double         float64_t;
typedef uint8_t        poly8_t;
typedef uint16_t       poly16_t;
typedef uint64_t       poly64_t;

// 64-bit NEON vector types (AAPCS64 C++ ABI §3.1).
typedef int8_t    int8x8_t    __attribute__((__neon_vector_type__(8)));
typedef int16_t   int16x4_t   __attribute__((__neon_vector_type__(4)));
typedef int32_t   int32x2_t   __attribute__((__neon_vector_type__(2)));
typedef int64_t   int64x1_t   __attribute__((__neon_vector_type__(1)));
typedef uint8_t   uint8x8_t   __attribute__((__neon_vector_type__(8)));
typedef uint16_t  uint16x4_t  __attribute__((__neon_vector_type__(4)));
typedef uint32_t  uint32x2_t  __attribute__((__neon_vector_type__(2)));
typedef uint64_t  uint64x1_t  __attribute__((__neon_vector_type__(1)));
typedef float32_t float32x2_t __attribute__((__neon_vector_type__(2)));
typedef float64_t float64x1_t __attribute__((__neon_vector_type__(1)));
typedef uint8_t   poly8x8_t   __attribute__((__neon_vector_type__(8)));
typedef uint16_t  poly16x4_t  __attribute__((__neon_vector_type__(4)));

// 128-bit NEON vector types (AAPCS64 C++ ABI §3.1).
typedef int8_t    int8x16_t   __attribute__((__neon_vector_type__(16)));
typedef int16_t   int16x8_t   __attribute__((__neon_vector_type__(8)));
typedef int32_t   int32x4_t   __attribute__((__neon_vector_type__(4)));
typedef int64_t   int64x2_t   __attribute__((__neon_vector_type__(2)));
typedef uint8_t   uint8x16_t  __attribute__((__neon_vector_type__(16)));
typedef uint16_t  uint16x8_t  __attribute__((__neon_vector_type__(8)));
typedef uint32_t  uint32x4_t  __attribute__((__neon_vector_type__(4)));
typedef uint64_t  uint64x2_t  __attribute__((__neon_vector_type__(2)));
typedef float32_t float32x4_t __attribute__((__neon_vector_type__(4)));
typedef float64_t float64x2_t __attribute__((__neon_vector_type__(2)));
typedef uint8_t   poly8x16_t  __attribute__((__neon_vector_type__(16)));
typedef uint16_t  poly16x8_t  __attribute__((__neon_vector_type__(8)));
typedef uint64_t  poly64x2_t  __attribute__((__neon_vector_type__(2)));

// Multi-vector HVA structs.
#define __XF_NEON_ARRAY_TYPES(T) \
    typedef struct T##x2_t { T##_t val[2]; } T##x2_t; \
    typedef struct T##x3_t { T##_t val[3]; } T##x3_t; \
    typedef struct T##x4_t { T##_t val[4]; } T##x4_t;

__XF_NEON_ARRAY_TYPES(int8x8)
__XF_NEON_ARRAY_TYPES(int16x4)
__XF_NEON_ARRAY_TYPES(int32x2)
__XF_NEON_ARRAY_TYPES(int64x1)
__XF_NEON_ARRAY_TYPES(uint8x8)
__XF_NEON_ARRAY_TYPES(uint16x4)
__XF_NEON_ARRAY_TYPES(uint32x2)
__XF_NEON_ARRAY_TYPES(uint64x1)
__XF_NEON_ARRAY_TYPES(float32x2)
__XF_NEON_ARRAY_TYPES(float64x1)
__XF_NEON_ARRAY_TYPES(int8x16)
__XF_NEON_ARRAY_TYPES(int16x8)
__XF_NEON_ARRAY_TYPES(int32x4)
__XF_NEON_ARRAY_TYPES(int64x2)
__XF_NEON_ARRAY_TYPES(uint8x16)
__XF_NEON_ARRAY_TYPES(uint16x8)
__XF_NEON_ARRAY_TYPES(uint32x4)
__XF_NEON_ARRAY_TYPES(uint64x2)
__XF_NEON_ARRAY_TYPES(float32x4)
__XF_NEON_ARRAY_TYPES(float64x2)
#undef __XF_NEON_ARRAY_TYPES

#ifdef __cplusplus
#define __XF_VCAST(T, X) __builtin_bit_cast(T, (X))
#else
#define __XF_VCAST(T, X) ((T)(X))
#endif

// Loads, stores, broadcast, combine, split, lane extract/insert.
#define __XF_NEON_CORE_OPS(SUF, EL, V64, V128, U64, U128) \
    static inline V64  vld1_##SUF(const EL* p)           { return __xf_neon_load64(p); } \
    static inline V128 vld1q_##SUF(const EL* p)          { return __xf_neon_load128(p); } \
    static inline void vst1_##SUF(EL* p, V64 v)          { __xf_neon_store(p, v); } \
    static inline void vst1q_##SUF(EL* p, V128 v)        { __xf_neon_store(p, v); } \
    static inline V64  vld1_dup_##SUF(const EL* p)       { return __xf_neon_dup64(*p); } \
    static inline V128 vld1q_dup_##SUF(const EL* p)      { return __xf_neon_dup128(*p); } \
    static inline V64  vdup_n_##SUF(EL v)                { return __xf_neon_dup64(v); } \
    static inline V128 vdupq_n_##SUF(EL v)               { return __xf_neon_dup128(v); } \
    static inline V64  vmov_n_##SUF(EL v)                { return __xf_neon_dup64(v); } \
    static inline V128 vmovq_n_##SUF(EL v)               { return __xf_neon_dup128(v); } \
    static inline V64  vcreate_##SUF(uint64_t a)         { return __XF_VCAST(V64, __xf_neon_dup64(a)); } \
    static inline V128 vcombine_##SUF(V64 lo, V64 hi)    { return __xf_neon_combine(lo, hi); } \
    static inline V64  vget_low_##SUF(V128 v)            { return __xf_neon_low(v); } \
    static inline V64  vget_high_##SUF(V128 v)           { return __xf_neon_high(v); } \
    static inline V64  vadd_##SUF(V64 a, V64 b)          { return __xf_neon_bin(1, a, b); } \
    static inline V128 vaddq_##SUF(V128 a, V128 b)       { return __xf_neon_bin(1, a, b); } \
    static inline V64  vsub_##SUF(V64 a, V64 b)          { return __xf_neon_bin(2, a, b); } \
    static inline V128 vsubq_##SUF(V128 a, V128 b)       { return __xf_neon_bin(2, a, b); } \
    static inline U64  vceq_##SUF(V64 a, V64 b)          { return __xf_neon_bin(11, a, b); } \
    static inline U128 vceqq_##SUF(V128 a, V128 b)       { return __xf_neon_bin(11, a, b); } \
    static inline U64  vcgt_##SUF(V64 a, V64 b)          { return __xf_neon_bin(12, a, b); } \
    static inline U128 vcgtq_##SUF(V128 a, V128 b)       { return __xf_neon_bin(12, a, b); } \
    static inline U64  vcge_##SUF(V64 a, V64 b)          { return __xf_neon_bin(13, a, b); } \
    static inline U128 vcgeq_##SUF(V128 a, V128 b)       { return __xf_neon_bin(13, a, b); } \
    static inline U64  vclt_##SUF(V64 a, V64 b)          { return __xf_neon_bin(14, a, b); } \
    static inline U128 vcltq_##SUF(V128 a, V128 b)       { return __xf_neon_bin(14, a, b); } \
    static inline U64  vcle_##SUF(V64 a, V64 b)          { return __xf_neon_bin(15, a, b); } \
    static inline U128 vcleq_##SUF(V128 a, V128 b)       { return __xf_neon_bin(15, a, b); } \
    static inline U64  vceqz_##SUF(V64 a)                { return __xf_neon_bin(11, a, __xf_neon_dup64((EL)0)); } \
    static inline U128 vceqzq_##SUF(V128 a)              { return __xf_neon_bin(11, a, __xf_neon_dup128((EL)0)); } \
    static inline V64  vbsl_##SUF(U64 m, V64 a, V64 b)   { return __xf_neon_tern(10, m, a, b); } \
    static inline V128 vbslq_##SUF(U128 m, V128 a, V128 b) { return __xf_neon_tern(10, m, a, b); } \
    static inline V64  vpadd_##SUF(V64 a, V64 b)         { return __xf_neon_bin(44, a, b); } \
    static inline V128 vpaddq_##SUF(V128 a, V128 b)      { return __xf_neon_bin(44, a, b); } \
    static inline EL   vaddv_##SUF(V64 a)                { return __xf_neon_reduce(41, a); } \
    static inline EL   vaddvq_##SUF(V128 a)              { return __xf_neon_reduce(41, a); } \
    static inline EL   vmaxv_##SUF(V64 a)                { return __xf_neon_reduce(42, a); } \
    static inline EL   vmaxvq_##SUF(V128 a)              { return __xf_neon_reduce(42, a); } \
    static inline EL   vminv_##SUF(V64 a)                { return __xf_neon_reduce(43, a); } \
    static inline EL   vminvq_##SUF(V128 a)              { return __xf_neon_reduce(43, a); } \
    static inline V64  vzip1_##SUF(V64 a, V64 b)         { return __xf_neon_bin(26, a, b); } \
    static inline V128 vzip1q_##SUF(V128 a, V128 b)      { return __xf_neon_bin(26, a, b); } \
    static inline V64  vzip2_##SUF(V64 a, V64 b)         { return __xf_neon_bin(27, a, b); } \
    static inline V128 vzip2q_##SUF(V128 a, V128 b)      { return __xf_neon_bin(27, a, b); } \
    static inline V64  vuzp1_##SUF(V64 a, V64 b)         { return __xf_neon_bin(28, a, b); } \
    static inline V128 vuzp1q_##SUF(V128 a, V128 b)      { return __xf_neon_bin(28, a, b); } \
    static inline V64  vuzp2_##SUF(V64 a, V64 b)         { return __xf_neon_bin(29, a, b); } \
    static inline V128 vuzp2q_##SUF(V128 a, V128 b)      { return __xf_neon_bin(29, a, b); } \
    static inline V64  vtrn1_##SUF(V64 a, V64 b)         { return __xf_neon_bin(30, a, b); } \
    static inline V128 vtrn1q_##SUF(V128 a, V128 b)      { return __xf_neon_bin(30, a, b); } \
    static inline V64  vtrn2_##SUF(V64 a, V64 b)         { return __xf_neon_bin(31, a, b); } \
    static inline V128 vtrn2q_##SUF(V128 a, V128 b)      { return __xf_neon_bin(31, a, b); } \
    static inline V64  vrev64_##SUF(V64 a)               { return __xf_neon_unary(35, a); } \
    static inline V128 vrev64q_##SUF(V128 a)             { return __xf_neon_unary(35, a); }

__XF_NEON_CORE_OPS(s8,  int8_t,    int8x8_t,    int8x16_t,   uint8x8_t,  uint8x16_t)
__XF_NEON_CORE_OPS(u8,  uint8_t,   uint8x8_t,   uint8x16_t,  uint8x8_t,  uint8x16_t)
__XF_NEON_CORE_OPS(s16, int16_t,   int16x4_t,   int16x8_t,   uint16x4_t, uint16x8_t)
__XF_NEON_CORE_OPS(u16, uint16_t,  uint16x4_t,  uint16x8_t,  uint16x4_t, uint16x8_t)
__XF_NEON_CORE_OPS(s32, int32_t,   int32x2_t,   int32x4_t,   uint32x2_t, uint32x4_t)
__XF_NEON_CORE_OPS(u32, uint32_t,  uint32x2_t,  uint32x4_t,  uint32x2_t, uint32x4_t)
__XF_NEON_CORE_OPS(s64, int64_t,   int64x1_t,   int64x2_t,   uint64x1_t, uint64x2_t)
__XF_NEON_CORE_OPS(u64, uint64_t,  uint64x1_t,  uint64x2_t,  uint64x1_t, uint64x2_t)
__XF_NEON_CORE_OPS(f32, float32_t, float32x2_t, float32x4_t, uint32x2_t, uint32x4_t)
__XF_NEON_CORE_OPS(f64, float64_t, float64x1_t, float64x2_t, uint64x1_t, uint64x2_t)
#undef __XF_NEON_CORE_OPS

// Pairwise zip/uzp/trn returning x2_t HVA structs.
#define __XF_NEON_PAIR_PERM(SUF, V64, V128, V64X2, V128X2) \
    static inline V64X2  vzip_##SUF(V64 a, V64 b)    { V64X2 r;  r.val[0] = __xf_neon_bin(26, a, b); r.val[1] = __xf_neon_bin(27, a, b); return r; } \
    static inline V128X2 vzipq_##SUF(V128 a, V128 b) { V128X2 r; r.val[0] = __xf_neon_bin(26, a, b); r.val[1] = __xf_neon_bin(27, a, b); return r; } \
    static inline V64X2  vuzp_##SUF(V64 a, V64 b)    { V64X2 r;  r.val[0] = __xf_neon_bin(28, a, b); r.val[1] = __xf_neon_bin(29, a, b); return r; } \
    static inline V128X2 vuzpq_##SUF(V128 a, V128 b) { V128X2 r; r.val[0] = __xf_neon_bin(28, a, b); r.val[1] = __xf_neon_bin(29, a, b); return r; } \
    static inline V64X2  vtrn_##SUF(V64 a, V64 b)    { V64X2 r;  r.val[0] = __xf_neon_bin(30, a, b); r.val[1] = __xf_neon_bin(31, a, b); return r; } \
    static inline V128X2 vtrnq_##SUF(V128 a, V128 b) { V128X2 r; r.val[0] = __xf_neon_bin(30, a, b); r.val[1] = __xf_neon_bin(31, a, b); return r; }

__XF_NEON_PAIR_PERM(s8,  int8x8_t,    int8x16_t,   int8x8x2_t,    int8x16x2_t)
__XF_NEON_PAIR_PERM(u8,  uint8x8_t,   uint8x16_t,  uint8x8x2_t,   uint8x16x2_t)
__XF_NEON_PAIR_PERM(s16, int16x4_t,   int16x8_t,   int16x4x2_t,   int16x8x2_t)
__XF_NEON_PAIR_PERM(u16, uint16x4_t,  uint16x8_t,  uint16x4x2_t,  uint16x8x2_t)
__XF_NEON_PAIR_PERM(s32, int32x2_t,   int32x4_t,   int32x2x2_t,   int32x4x2_t)
__XF_NEON_PAIR_PERM(u32, uint32x2_t,  uint32x4_t,  uint32x2x2_t,  uint32x4x2_t)
__XF_NEON_PAIR_PERM(f32, float32x2_t, float32x4_t, float32x2x2_t, float32x4x2_t)
#undef __XF_NEON_PAIR_PERM

// Integer bitwise, test, and rev16/rev32 ops.
#define __XF_NEON_INT_BITOPS(SUF, V64, V128, U64, U128) \
    static inline V64  vand_##SUF(V64 a, V64 b)    { return __xf_neon_bin(5, a, b); } \
    static inline V128 vandq_##SUF(V128 a, V128 b) { return __xf_neon_bin(5, a, b); } \
    static inline V64  vorr_##SUF(V64 a, V64 b)    { return __xf_neon_bin(6, a, b); } \
    static inline V128 vorrq_##SUF(V128 a, V128 b) { return __xf_neon_bin(6, a, b); } \
    static inline V64  veor_##SUF(V64 a, V64 b)    { return __xf_neon_bin(7, a, b); } \
    static inline V128 veorq_##SUF(V128 a, V128 b) { return __xf_neon_bin(7, a, b); } \
    static inline V64  vbic_##SUF(V64 a, V64 b)    { return __xf_neon_bin(8, a, b); } \
    static inline V128 vbicq_##SUF(V128 a, V128 b) { return __xf_neon_bin(8, a, b); } \
    static inline V64  vmvn_##SUF(V64 a)           { return __xf_neon_unary(9, a); } \
    static inline V128 vmvnq_##SUF(V128 a)         { return __xf_neon_unary(9, a); } \
    static inline U64  vtst_##SUF(V64 a, V64 b)    { return __xf_neon_bin(16, a, b); } \
    static inline U128 vtstq_##SUF(V128 a, V128 b) { return __xf_neon_bin(16, a, b); }

__XF_NEON_INT_BITOPS(s8,  int8x8_t,   int8x16_t,  uint8x8_t,  uint8x16_t)
__XF_NEON_INT_BITOPS(u8,  uint8x8_t,  uint8x16_t, uint8x8_t,  uint8x16_t)
__XF_NEON_INT_BITOPS(s16, int16x4_t,  int16x8_t,  uint16x4_t, uint16x8_t)
__XF_NEON_INT_BITOPS(u16, uint16x4_t, uint16x8_t, uint16x4_t, uint16x8_t)
__XF_NEON_INT_BITOPS(s32, int32x2_t,  int32x4_t,  uint32x2_t, uint32x4_t)
__XF_NEON_INT_BITOPS(u32, uint32x2_t, uint32x4_t, uint32x2_t, uint32x4_t)
__XF_NEON_INT_BITOPS(s64, int64x1_t,  int64x2_t,  uint64x1_t, uint64x2_t)
__XF_NEON_INT_BITOPS(u64, uint64x1_t, uint64x2_t, uint64x1_t, uint64x2_t)
#undef __XF_NEON_INT_BITOPS

// Integer mul / min / max / mla (8/16/32-bit lanes).
#define __XF_NEON_INT_MUL_MM(SUF, V64, V128) \
    static inline V64  vmul_##SUF(V64 a, V64 b)            { return __xf_neon_bin(3, a, b); } \
    static inline V128 vmulq_##SUF(V128 a, V128 b)         { return __xf_neon_bin(3, a, b); } \
    static inline V64  vmin_##SUF(V64 a, V64 b)            { return __xf_neon_bin(17, a, b); } \
    static inline V128 vminq_##SUF(V128 a, V128 b)         { return __xf_neon_bin(17, a, b); } \
    static inline V64  vmax_##SUF(V64 a, V64 b)            { return __xf_neon_bin(18, a, b); } \
    static inline V128 vmaxq_##SUF(V128 a, V128 b)         { return __xf_neon_bin(18, a, b); } \
    static inline V64  vmla_##SUF(V64 a, V64 b, V64 c)     { return __xf_neon_tern(22, a, b, c); } \
    static inline V128 vmlaq_##SUF(V128 a, V128 b, V128 c) { return __xf_neon_tern(22, a, b, c); }

__XF_NEON_INT_MUL_MM(s8,  int8x8_t,   int8x16_t)
__XF_NEON_INT_MUL_MM(u8,  uint8x8_t,  uint8x16_t)
__XF_NEON_INT_MUL_MM(s16, int16x4_t,  int16x8_t)
__XF_NEON_INT_MUL_MM(u16, uint16x4_t, uint16x8_t)
__XF_NEON_INT_MUL_MM(s32, int32x2_t,  int32x4_t)
__XF_NEON_INT_MUL_MM(u32, uint32x2_t, uint32x4_t)
#undef __XF_NEON_INT_MUL_MM

// Signed abs/neg.
#define __XF_NEON_SIGNED_UN(SUF, V64, V128) \
    static inline V64  vabs_##SUF(V64 a)   { return __xf_neon_unary(19, a); } \
    static inline V128 vabsq_##SUF(V128 a) { return __xf_neon_unary(19, a); } \
    static inline V64  vneg_##SUF(V64 a)   { return __xf_neon_unary(20, a); } \
    static inline V128 vnegq_##SUF(V128 a) { return __xf_neon_unary(20, a); }

__XF_NEON_SIGNED_UN(s8,  int8x8_t,    int8x16_t)
__XF_NEON_SIGNED_UN(s16, int16x4_t,   int16x8_t)
__XF_NEON_SIGNED_UN(s32, int32x2_t,   int32x4_t)
__XF_NEON_SIGNED_UN(s64, int64x1_t,   int64x2_t)
__XF_NEON_SIGNED_UN(f32, float32x2_t, float32x4_t)
__XF_NEON_SIGNED_UN(f64, float64x1_t, float64x2_t)
#undef __XF_NEON_SIGNED_UN

// Floating-point mul / div / min / max / sqrt / fma / mla.
#define __XF_NEON_FP_OPS(SUF, V64, V128) \
    static inline V64  vmul_##SUF(V64 a, V64 b)            { return __xf_neon_bin(3, a, b); } \
    static inline V128 vmulq_##SUF(V128 a, V128 b)         { return __xf_neon_bin(3, a, b); } \
    static inline V64  vdiv_##SUF(V64 a, V64 b)            { return __xf_neon_bin(4, a, b); } \
    static inline V128 vdivq_##SUF(V128 a, V128 b)         { return __xf_neon_bin(4, a, b); } \
    static inline V64  vmin_##SUF(V64 a, V64 b)            { return __xf_neon_bin(17, a, b); } \
    static inline V128 vminq_##SUF(V128 a, V128 b)         { return __xf_neon_bin(17, a, b); } \
    static inline V64  vmax_##SUF(V64 a, V64 b)            { return __xf_neon_bin(18, a, b); } \
    static inline V128 vmaxq_##SUF(V128 a, V128 b)         { return __xf_neon_bin(18, a, b); } \
    static inline V64  vsqrt_##SUF(V64 a)                  { return __xf_neon_unary(21, a); } \
    static inline V128 vsqrtq_##SUF(V128 a)                { return __xf_neon_unary(21, a); } \
    static inline V64  vfma_##SUF(V64 a, V64 b, V64 c)     { return __xf_neon_tern(22, a, b, c); } \
    static inline V128 vfmaq_##SUF(V128 a, V128 b, V128 c) { return __xf_neon_tern(22, a, b, c); } \
    static inline V64  vmla_##SUF(V64 a, V64 b, V64 c)     { return __xf_neon_tern(22, a, b, c); } \
    static inline V128 vmlaq_##SUF(V128 a, V128 b, V128 c) { return __xf_neon_tern(22, a, b, c); }

__XF_NEON_FP_OPS(f32, float32x2_t, float32x4_t)
__XF_NEON_FP_OPS(f64, float64x1_t, float64x2_t)
#undef __XF_NEON_FP_OPS

// Pairwise add & widen (vpaddl / vpaddlq).
static inline int16x4_t  vpaddl_s8(int8x8_t a)    { return __xf_neon_unary(45, a); }
static inline uint16x4_t vpaddl_u8(uint8x8_t a)   { return __xf_neon_unary(45, a); }
static inline int32x2_t  vpaddl_s16(int16x4_t a)  { return __xf_neon_unary(45, a); }
static inline uint32x2_t vpaddl_u16(uint16x4_t a) { return __xf_neon_unary(45, a); }
static inline int64x1_t  vpaddl_s32(int32x2_t a)  { return __xf_neon_unary(45, a); }
static inline uint64x1_t vpaddl_u32(uint32x2_t a) { return __xf_neon_unary(45, a); }
static inline int16x8_t  vpaddlq_s8(int8x16_t a)  { return __xf_neon_unary(45, a); }
static inline uint16x8_t vpaddlq_u8(uint8x16_t a) { return __xf_neon_unary(45, a); }
static inline int32x4_t  vpaddlq_s16(int16x8_t a) { return __xf_neon_unary(45, a); }
static inline uint32x4_t vpaddlq_u16(uint16x8_t a){ return __xf_neon_unary(45, a); }
static inline int64x2_t  vpaddlq_s32(int32x4_t a) { return __xf_neon_unary(45, a); }
static inline uint64x2_t vpaddlq_u32(uint32x4_t a){ return __xf_neon_unary(45, a); }

// Byte/halfword reversal.
static inline int8x8_t   vrev16_s8(int8x8_t a)    { return __xf_neon_unary(33, a); }
static inline uint8x8_t  vrev16_u8(uint8x8_t a)   { return __xf_neon_unary(33, a); }
static inline int8x16_t  vrev16q_s8(int8x16_t a)  { return __xf_neon_unary(33, a); }
static inline uint8x16_t vrev16q_u8(uint8x16_t a) { return __xf_neon_unary(33, a); }
static inline int8x8_t   vrev32_s8(int8x8_t a)    { return __xf_neon_unary(34, a); }
static inline uint8x8_t  vrev32_u8(uint8x8_t a)   { return __xf_neon_unary(34, a); }
static inline int16x4_t  vrev32_s16(int16x4_t a)  { return __xf_neon_unary(34, a); }
static inline uint16x4_t vrev32_u16(uint16x4_t a) { return __xf_neon_unary(34, a); }
static inline int8x16_t  vrev32q_s8(int8x16_t a)  { return __xf_neon_unary(34, a); }
static inline uint8x16_t vrev32q_u8(uint8x16_t a) { return __xf_neon_unary(34, a); }
static inline int16x8_t  vrev32q_s16(int16x8_t a) { return __xf_neon_unary(34, a); }
static inline uint16x8_t vrev32q_u16(uint16x8_t a){ return __xf_neon_unary(34, a); }

// Immediate-index macros for lane extract/insert, shifts, and ext (require compile-time constant imm).
#define vget_lane_s8(v, n)     __xf_neon_get_lane((v), (n))
#define vget_lane_u8(v, n)     __xf_neon_get_lane((v), (n))
#define vget_lane_s16(v, n)    __xf_neon_get_lane((v), (n))
#define vget_lane_u16(v, n)    __xf_neon_get_lane((v), (n))
#define vget_lane_s32(v, n)    __xf_neon_get_lane((v), (n))
#define vget_lane_u32(v, n)    __xf_neon_get_lane((v), (n))
#define vget_lane_s64(v, n)    __xf_neon_get_lane((v), (n))
#define vget_lane_u64(v, n)    __xf_neon_get_lane((v), (n))
#define vget_lane_f32(v, n)    __xf_neon_get_lane((v), (n))
#define vget_lane_f64(v, n)    __xf_neon_get_lane((v), (n))
#define vgetq_lane_s8(v, n)    __xf_neon_get_lane((v), (n))
#define vgetq_lane_u8(v, n)    __xf_neon_get_lane((v), (n))
#define vgetq_lane_s16(v, n)   __xf_neon_get_lane((v), (n))
#define vgetq_lane_u16(v, n)   __xf_neon_get_lane((v), (n))
#define vgetq_lane_s32(v, n)   __xf_neon_get_lane((v), (n))
#define vgetq_lane_u32(v, n)   __xf_neon_get_lane((v), (n))
#define vgetq_lane_s64(v, n)   __xf_neon_get_lane((v), (n))
#define vgetq_lane_u64(v, n)   __xf_neon_get_lane((v), (n))
#define vgetq_lane_f32(v, n)   __xf_neon_get_lane((v), (n))
#define vgetq_lane_f64(v, n)   __xf_neon_get_lane((v), (n))

#define vset_lane_s8(a, v, n)  __xf_neon_set_lane((a), (v), (n))
#define vset_lane_u8(a, v, n)  __xf_neon_set_lane((a), (v), (n))
#define vset_lane_s16(a, v, n) __xf_neon_set_lane((a), (v), (n))
#define vset_lane_u16(a, v, n) __xf_neon_set_lane((a), (v), (n))
#define vset_lane_s32(a, v, n) __xf_neon_set_lane((a), (v), (n))
#define vset_lane_u32(a, v, n) __xf_neon_set_lane((a), (v), (n))
#define vset_lane_s64(a, v, n) __xf_neon_set_lane((a), (v), (n))
#define vset_lane_u64(a, v, n) __xf_neon_set_lane((a), (v), (n))
#define vset_lane_f32(a, v, n) __xf_neon_set_lane((a), (v), (n))
#define vset_lane_f64(a, v, n) __xf_neon_set_lane((a), (v), (n))
#define vsetq_lane_s8(a, v, n) __xf_neon_set_lane((a), (v), (n))
#define vsetq_lane_u8(a, v, n) __xf_neon_set_lane((a), (v), (n))
#define vsetq_lane_s16(a, v, n) __xf_neon_set_lane((a), (v), (n))
#define vsetq_lane_u16(a, v, n) __xf_neon_set_lane((a), (v), (n))
#define vsetq_lane_s32(a, v, n) __xf_neon_set_lane((a), (v), (n))
#define vsetq_lane_u32(a, v, n) __xf_neon_set_lane((a), (v), (n))
#define vsetq_lane_s64(a, v, n) __xf_neon_set_lane((a), (v), (n))
#define vsetq_lane_u64(a, v, n) __xf_neon_set_lane((a), (v), (n))
#define vsetq_lane_f32(a, v, n) __xf_neon_set_lane((a), (v), (n))
#define vsetq_lane_f64(a, v, n) __xf_neon_set_lane((a), (v), (n))

#define vshl_n_s8(v, n)        __xf_neon_shift(23, (v), (n))
#define vshl_n_u8(v, n)        __xf_neon_shift(23, (v), (n))
#define vshl_n_s16(v, n)       __xf_neon_shift(23, (v), (n))
#define vshl_n_u16(v, n)       __xf_neon_shift(23, (v), (n))
#define vshl_n_s32(v, n)       __xf_neon_shift(23, (v), (n))
#define vshl_n_u32(v, n)       __xf_neon_shift(23, (v), (n))
#define vshl_n_s64(v, n)       __xf_neon_shift(23, (v), (n))
#define vshl_n_u64(v, n)       __xf_neon_shift(23, (v), (n))
#define vshlq_n_s8(v, n)       __xf_neon_shift(23, (v), (n))
#define vshlq_n_u8(v, n)       __xf_neon_shift(23, (v), (n))
#define vshlq_n_s16(v, n)      __xf_neon_shift(23, (v), (n))
#define vshlq_n_u16(v, n)      __xf_neon_shift(23, (v), (n))
#define vshlq_n_s32(v, n)      __xf_neon_shift(23, (v), (n))
#define vshlq_n_u32(v, n)      __xf_neon_shift(23, (v), (n))
#define vshlq_n_s64(v, n)      __xf_neon_shift(23, (v), (n))
#define vshlq_n_u64(v, n)      __xf_neon_shift(23, (v), (n))

#define vshr_n_s8(v, n)        __xf_neon_shift(24, (v), (n))
#define vshr_n_u8(v, n)        __xf_neon_shift(24, (v), (n))
#define vshr_n_s16(v, n)       __xf_neon_shift(24, (v), (n))
#define vshr_n_u16(v, n)       __xf_neon_shift(24, (v), (n))
#define vshr_n_s32(v, n)       __xf_neon_shift(24, (v), (n))
#define vshr_n_u32(v, n)       __xf_neon_shift(24, (v), (n))
#define vshr_n_s64(v, n)       __xf_neon_shift(24, (v), (n))
#define vshr_n_u64(v, n)       __xf_neon_shift(24, (v), (n))
#define vshrq_n_s8(v, n)       __xf_neon_shift(24, (v), (n))
#define vshrq_n_u8(v, n)       __xf_neon_shift(24, (v), (n))
#define vshrq_n_s16(v, n)      __xf_neon_shift(24, (v), (n))
#define vshrq_n_u16(v, n)      __xf_neon_shift(24, (v), (n))
#define vshrq_n_s32(v, n)      __xf_neon_shift(24, (v), (n))
#define vshrq_n_u32(v, n)      __xf_neon_shift(24, (v), (n))
#define vshrq_n_s64(v, n)      __xf_neon_shift(24, (v), (n))
#define vshrq_n_u64(v, n)      __xf_neon_shift(24, (v), (n))

#define vshrn_n_s16(v, n)      __xf_neon_shift(25, (v), (n))
#define vshrn_n_u16(v, n)      __xf_neon_shift(25, (v), (n))
#define vshrn_n_s32(v, n)      __xf_neon_shift(25, (v), (n))
#define vshrn_n_u32(v, n)      __xf_neon_shift(25, (v), (n))
#define vshrn_n_s64(v, n)      __xf_neon_shift(25, (v), (n))
#define vshrn_n_u64(v, n)      __xf_neon_shift(25, (v), (n))

#define vext_s8(a, b, n)       __xf_neon_ext((a), (b), (n))
#define vext_u8(a, b, n)       __xf_neon_ext((a), (b), (n))
#define vext_s16(a, b, n)      __xf_neon_ext((a), (b), (n))
#define vext_u16(a, b, n)      __xf_neon_ext((a), (b), (n))
#define vext_s32(a, b, n)      __xf_neon_ext((a), (b), (n))
#define vext_u32(a, b, n)      __xf_neon_ext((a), (b), (n))
#define vext_f32(a, b, n)      __xf_neon_ext((a), (b), (n))
#define vextq_s8(a, b, n)      __xf_neon_ext((a), (b), (n))
#define vextq_u8(a, b, n)      __xf_neon_ext((a), (b), (n))
#define vextq_s16(a, b, n)     __xf_neon_ext((a), (b), (n))
#define vextq_u16(a, b, n)     __xf_neon_ext((a), (b), (n))
#define vextq_s32(a, b, n)     __xf_neon_ext((a), (b), (n))
#define vextq_u32(a, b, n)     __xf_neon_ext((a), (b), (n))
#define vextq_s64(a, b, n)     __xf_neon_ext((a), (b), (n))
#define vextq_u64(a, b, n)     __xf_neon_ext((a), (b), (n))
#define vextq_f32(a, b, n)     __xf_neon_ext((a), (b), (n))
#define vextq_f64(a, b, n)     __xf_neon_ext((a), (b), (n))

// Full 10x10 reinterpret matrix for 64-bit and 128-bit NEON vector types.
#define __XF_REINTERP_ROW_64(DS, DT) \
    static inline DT vreinterpret_##DS##_s8(int8x8_t a)     { return __XF_VCAST(DT, a); } \
    static inline DT vreinterpret_##DS##_u8(uint8x8_t a)    { return __XF_VCAST(DT, a); } \
    static inline DT vreinterpret_##DS##_s16(int16x4_t a)   { return __XF_VCAST(DT, a); } \
    static inline DT vreinterpret_##DS##_u16(uint16x4_t a)  { return __XF_VCAST(DT, a); } \
    static inline DT vreinterpret_##DS##_s32(int32x2_t a)   { return __XF_VCAST(DT, a); } \
    static inline DT vreinterpret_##DS##_u32(uint32x2_t a)  { return __XF_VCAST(DT, a); } \
    static inline DT vreinterpret_##DS##_s64(int64x1_t a)   { return __XF_VCAST(DT, a); } \
    static inline DT vreinterpret_##DS##_u64(uint64x1_t a)  { return __XF_VCAST(DT, a); } \
    static inline DT vreinterpret_##DS##_f32(float32x2_t a) { return __XF_VCAST(DT, a); } \
    static inline DT vreinterpret_##DS##_f64(float64x1_t a) { return __XF_VCAST(DT, a); }

__XF_REINTERP_ROW_64(s8,  int8x8_t)
__XF_REINTERP_ROW_64(u8,  uint8x8_t)
__XF_REINTERP_ROW_64(s16, int16x4_t)
__XF_REINTERP_ROW_64(u16, uint16x4_t)
__XF_REINTERP_ROW_64(s32, int32x2_t)
__XF_REINTERP_ROW_64(u32, uint32x2_t)
__XF_REINTERP_ROW_64(s64, int64x1_t)
__XF_REINTERP_ROW_64(u64, uint64x1_t)
__XF_REINTERP_ROW_64(f32, float32x2_t)
__XF_REINTERP_ROW_64(f64, float64x1_t)
#undef __XF_REINTERP_ROW_64

#define __XF_REINTERP_ROW_128(DS, DT) \
    static inline DT vreinterpretq_##DS##_s8(int8x16_t a)    { return __XF_VCAST(DT, a); } \
    static inline DT vreinterpretq_##DS##_u8(uint8x16_t a)   { return __XF_VCAST(DT, a); } \
    static inline DT vreinterpretq_##DS##_s16(int16x8_t a)   { return __XF_VCAST(DT, a); } \
    static inline DT vreinterpretq_##DS##_u16(uint16x8_t a)  { return __XF_VCAST(DT, a); } \
    static inline DT vreinterpretq_##DS##_s32(int32x4_t a)   { return __XF_VCAST(DT, a); } \
    static inline DT vreinterpretq_##DS##_u32(uint32x4_t a)  { return __XF_VCAST(DT, a); } \
    static inline DT vreinterpretq_##DS##_s64(int64x2_t a)   { return __XF_VCAST(DT, a); } \
    static inline DT vreinterpretq_##DS##_u64(uint64x2_t a)  { return __XF_VCAST(DT, a); } \
    static inline DT vreinterpretq_##DS##_f32(float32x4_t a) { return __XF_VCAST(DT, a); } \
    static inline DT vreinterpretq_##DS##_f64(float64x2_t a) { return __XF_VCAST(DT, a); }

__XF_REINTERP_ROW_128(s8,  int8x16_t)
__XF_REINTERP_ROW_128(u8,  uint8x16_t)
__XF_REINTERP_ROW_128(s16, int16x8_t)
__XF_REINTERP_ROW_128(u16, uint16x8_t)
__XF_REINTERP_ROW_128(s32, int32x4_t)
__XF_REINTERP_ROW_128(u32, uint32x4_t)
__XF_REINTERP_ROW_128(s64, int64x2_t)
__XF_REINTERP_ROW_128(u64, uint64x2_t)
__XF_REINTERP_ROW_128(f32, float32x4_t)
__XF_REINTERP_ROW_128(f64, float64x2_t)
#undef __XF_REINTERP_ROW_128

#undef __XF_VCAST

#ifdef __cplusplus
}
#endif

#endif // __XF_ARM_NEON_H
)neon";

} // namespace xf
