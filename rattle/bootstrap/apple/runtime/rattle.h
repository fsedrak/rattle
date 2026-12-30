// SPDX-License-Identifier: Apache-2.0
// What the C that `backend/` writes is made of. A word is 64 bits, and a float is passed around as its bits.

#pragma once
#include <math.h>
#include <stdint.h>
#include <string.h>

typedef uint64_t W;
typedef unsigned __int128 W2;
typedef __int128 I2;
#define F static inline __attribute__((always_inline, unused))

// ---- Memory. Any address may be unaligned.

#define ACCESS(bits)                                                                                  \
  F W L##bits(const void *at) { uint##bits##_t it; memcpy(&it, at, sizeof it); return it; }           \
  F void S##bits(void *at, W value) { uint##bits##_t it = (uint##bits##_t)value; memcpy(at, &it, sizeof it); }
ACCESS(8) ACCESS(16) ACCESS(32) ACCESS(64)
F void S128(void *at, W low, W high) { W it[2] = {low, high}; memcpy(at, it, sizeof it); }

// The first `size` bytes are repeated, until there are `count` copies of them.
F void spread(void *to, W size, W count) {
  if (size == 1) { memset(to, *(unsigned char *)to, count); return; }
  for (W i = 1; i < count; i++) memcpy((char *)to + i * size, to, size);
}

F W compare(W a, W b, W count) {
  int order = memcmp((const void *)a, (const void *)b, count);
  return order < 0 ? ~0ull : order > 0;
}

// ---- Words

F W zx8(W a) { return (uint8_t)a; }
F W zx16(W a) { return (uint16_t)a; }
F W zx32(W a) { return (uint32_t)a; }
F W zx64(W a) { return a; }
F W sx8(W a) { return (W)(int64_t)(int8_t)a; }
F W sx16(W a) { return (W)(int64_t)(int16_t)a; }
F W sx32(W a) { return (W)(int64_t)(int32_t)a; }
F W sx64(W a) { return a; }
F W lzcnt(W a) { return a ? (W)__builtin_clzll(a) : 64; }
F W tzcnt(W a) { return a ? (W)__builtin_ctzll(a) : 64; }
F W popcnt(W a) { return (W)__builtin_popcountll(a); }
F W less(W a, W b) { return (int64_t)a < (int64_t)b; }
F W mulhi(W a, W b) { return (W)((W2)a * b >> 64); }
// ARM gives 0 for a division by 0, where x86 stops.
F W udiv(W a, W b) { if (!b) __builtin_trap(); return a / b; }
F W urem(W a, W b) { if (!b) __builtin_trap(); return a % b; }
F W shl(W a, W b) { return a << (b & 63); }
F W shr(W a, W b) { return a >> (b & 63); }
F W sar(W a, W b) { return (W)((int64_t)a >> (b & 63)); }
F W2 pair(W low, W high) { return (W2)high << 64 | low; }
F W low(W2 a) { return (W)a; }
F W high(W2 a) { return (W)(a >> 64); }
F W2 udiv128(W a, W b, W c, W d) { W2 by = pair(c, d); if (!by) __builtin_trap(); return pair(a, b) / by; }
F W2 urem128(W a, W b, W c, W d) { W2 by = pair(c, d); if (!by) __builtin_trap(); return pair(a, b) % by; }

// ---- Atomics. The model of MIR is x86's, so these are the strongest that ARM has.

#define ORDER __ATOMIC_SEQ_CST
#define ATOMICS(bits)                                                                                    \
  F W atomic_load##bits(W at) { return __atomic_load_n((uint##bits##_t *)at, ORDER); }                  \
  F void atomic_store##bits(W at, W it) { __atomic_store_n((uint##bits##_t *)at, (uint##bits##_t)it, ORDER); } \
  F W atomic_swap##bits(W at, W it) { return __atomic_exchange_n((uint##bits##_t *)at, (uint##bits##_t)it, ORDER); } \
  F W atomic_exchange_if##bits(W at, W expected, W it) {                                                 \
    uint##bits##_t old = (uint##bits##_t)expected;                                                       \
    __atomic_compare_exchange_n((uint##bits##_t *)at, &old, (uint##bits##_t)it, 0, ORDER, ORDER);        \
    return old;                                                                                          \
  }                                                                                                      \
  FETCH(bits, add, __atomic_fetch_add) FETCH(bits, sub, __atomic_fetch_sub)                              \
  FETCH(bits, and, __atomic_fetch_and) FETCH(bits, or, __atomic_fetch_or)                                \
  FETCH(bits, xor, __atomic_fetch_xor) FETCH(bits, nand, __atomic_fetch_nand)                            \
  FETCH(bits, umin, __atomic_fetch_min) FETCH(bits, umax, __atomic_fetch_max)                            \
  F W atomic_smin##bits(W at, W it) { return (uint##bits##_t)__atomic_fetch_min((int##bits##_t *)at, (int##bits##_t)it, ORDER); } \
  F W atomic_smax##bits(W at, W it) { return (uint##bits##_t)__atomic_fetch_max((int##bits##_t *)at, (int##bits##_t)it, ORDER); }
#define FETCH(bits, name, function) \
  F W atomic_##name##bits(W at, W it) { return function((uint##bits##_t *)at, (uint##bits##_t)it, ORDER); }
ATOMICS(8) ATOMICS(16) ATOMICS(32) ATOMICS(64)
F W atomic_fence(void) { __atomic_thread_fence(ORDER); return 0; }

// ---- Floats

F float f32(W a) { uint32_t bits = (uint32_t)a; float it; memcpy(&it, &bits, 4); return it; }
F double f64(W a) { double it; memcpy(&it, &a, 8); return it; }
F W b32(float a) { uint32_t bits; memcpy(&bits, &a, 4); return bits; }
F W b64(double a) { W bits; memcpy(&bits, &a, 8); return bits; }

#define FLOATS(bits, T, s)                                                                    \
  F W fadd##bits(W a, W b) { return b##bits(f##bits(a) + f##bits(b)); }                       \
  F W fsub##bits(W a, W b) { return b##bits(f##bits(a) - f##bits(b)); }                       \
  F W fmul##bits(W a, W b) { return b##bits(f##bits(a) * f##bits(b)); }                       \
  F W fdiv##bits(W a, W b) { return b##bits(f##bits(a) / f##bits(b)); }                       \
  F W frem##bits(W a, W b) { return b##bits(__builtin_fmod##s(f##bits(a), f##bits(b))); }     \
  F W feq##bits(W a, W b) { return f##bits(a) == f##bits(b); }                                \
  F W fne##bits(W a, W b) { return f##bits(a) != f##bits(b); }                                \
  F W flt##bits(W a, W b) { return f##bits(a) < f##bits(b); }                                 \
  F W fle##bits(W a, W b) { return f##bits(a) <= f##bits(b); }                                \
  F W fgt##bits(W a, W b) { return f##bits(a) > f##bits(b); }                                 \
  F W fge##bits(W a, W b) { return f##bits(a) >= f##bits(b); }                                \
  F W fisnan##bits(W a) { return f##bits(a) != f##bits(a); }                                  \
  F W fsame##bits(W a) { return a; }                                                          \
  /* A tie gives the first, and a NaN gives way to a number. */                               \
  F W fmin##bits(W a, W b) { return fisnan##bits(a) || f##bits(b) < f##bits(a) ? b : a; }     \
  F W fmax##bits(W a, W b) { return fisnan##bits(a) || f##bits(b) > f##bits(a) ? b : a; }     \
  /* A NaN wins, and -0 is below +0. */                                                       \
  F W fminimum##bits(W a, W b) {                                                              \
    if (fisnan##bits(a) || fisnan##bits(b)) return fisnan##bits(a) ? a : b;                   \
    return feq##bits(a, b) ? a | b : flt##bits(a, b) ? a : b;                                 \
  }                                                                                           \
  F W fmaximum##bits(W a, W b) {                                                              \
    if (fisnan##bits(a) || fisnan##bits(b)) return fisnan##bits(a) ? a : b;                   \
    return feq##bits(a, b) ? a & b : fgt##bits(a, b) ? a : b;                                 \
  }                                                                                           \
  F W fcopysign##bits(W a, W b) { return b##bits(__builtin_copysign##s(f##bits(a), f##bits(b))); } \
  F W fsqrt##bits(W a) { return b##bits(__builtin_sqrt##s(f##bits(a))); }                     \
  F W ftrunc##bits(W a) { return b##bits(__builtin_trunc##s(f##bits(a))); }                   \
  F W ffloor##bits(W a) { return b##bits(__builtin_floor##s(f##bits(a))); }                   \
  F W fceil##bits(W a) { return b##bits(__builtin_ceil##s(f##bits(a))); }                     \
  F W fround##bits(W a) { return b##bits(__builtin_round##s(f##bits(a))); }                   \
  F W froundeven##bits(W a) { return b##bits(__builtin_roundeven##s(f##bits(a))); }           \
  F W fma##bits(W a, W b, W c) { return b##bits(__builtin_fma##s(f##bits(a), f##bits(b), f##bits(c))); } \
  F W f##bits##fromi64(W a) { return b##bits((T)(int64_t)a); }                                \
  F W f##bits##fromu64(W a) { return b##bits((T)a); }                                         \
  F W f##bits##fromi128(W a, W b) { return b##bits((T)(I2)pair(a, b)); }                      \
  F W f##bits##fromu128(W a, W b) { return b##bits((T)pair(a, b)); }                          \
  /* Out of range gives the nearest integer, and a NaN gives 0. */                            \
  F W2 ifrom##bits(W a, int width) {                                                          \
    T x = f##bits(a), end = (T)__builtin_ldexp(1.0, width - 1);                               \
    I2 most = (I2)(((W2)1 << (width - 1)) - 1);                                               \
    return x != x ? 0 : x >= end ? (W2)most : x < -end ? (W2)(-most - 1) : (W2)(I2)x;         \
  }                                                                                           \
  F W2 ufrom##bits(W a, int width) {                                                          \
    T x = f##bits(a);                                                                         \
    W2 most = width == 128 ? ~(W2)0 : ((W2)1 << (width & 127)) - 1;                           \
    return !(x > 0) ? 0 : x >= (T)__builtin_ldexp(1.0, width) ? most : (W2)x;                 \
  }
FLOATS(32, float, f)
FLOATS(64, double, )
F W fconvert32(W a) { return b64((double)f32(a)); }
F W fconvert64(W a) { return b32((float)f64(a)); }

// ---- `runtime.c`

_Noreturn void rattle_overflow(void);
_Noreturn void rattle_panic(void);
_Noreturn void rattle_stop(W reason) __attribute__((cold));
W rattle_map_pages(W size);
W rattle_unmap_pages(W start, W size);
W rattle_remap_pages(W start, W old_size, W new_size);
W rattle_spawn(W entry, W argument, W stack_size);
W rattle_wait(W word, W expected, W has_limit, W nanoseconds);
W rattle_wake(W word, W count);
