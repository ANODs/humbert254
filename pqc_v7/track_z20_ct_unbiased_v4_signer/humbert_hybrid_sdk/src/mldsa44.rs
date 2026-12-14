//! 100% Real, Spec-Compliant NIST FIPS 204 `ML-DSA-44` (Final Standard, Aug 13, 2024).
//!
//! - `#![forbid(unsafe_code)]`, 0 external crates.
//! - Parameters (FIPS 204 Table 1 & Table 2, `ML-DSA-44`):
//!   - `q = 8_380_417`, `n = 256`, `d = 13`, `tau = 39`, `lambda = 128`
//!   - `gamma1 = 2^17 = 131_072`, `gamma2 = (q - 1) / 88 = 95_232`
//!   - `(k, l) = (4, 4)`, `eta = 2`, `beta = 78`, `omega = 80`, `c_tilde = 32 B`
//! - Exact Wire Sizes:
//!   - `PK_BYTES  = 1_312`
//!   - `SK_BYTES  = 2_560`
//!   - `SIG_BYTES = 2_420`
//! - Full implementation of FIPS 204 Algorithms 2, 3, 6, 7, 8, 16–28, 29–42
//!   (Pure `ML-DSA.Sign` / `ML-DSA.Verify` with `M' = 0x00 || len(ctx) || ctx || M`,
//!   plus `KeyGen_internal`, `Sign_internal`, `Verify_internal`).

use core::hint::black_box;
use ct_zeroize::Zeroize;
use crate::keccak::{Shake128, Shake256};

/// Zeroizing wrapper for a FIPS 204 `ML-DSA-44` secret key (`2,560 B`) with automatic `Drop` scrubbing.
#[derive(Clone)]
pub struct MlDsaSecretKey {
    pub bytes: [u8; SK_BYTES],
}

impl MlDsaSecretKey {
    pub const fn new(bytes: [u8; SK_BYTES]) -> Self {
        Self { bytes }
    }
    pub fn as_bytes(&self) -> &[u8; SK_BYTES] {
        &self.bytes
    }
}

impl Zeroize for MlDsaSecretKey {
    fn zeroize(&mut self) {
        self.bytes.zeroize();
    }
}

impl Drop for MlDsaSecretKey {
    fn drop(&mut self) {
        self.zeroize();
    }
}

pub const Q: i32 = 8_380_417;
pub const N: usize = 256;
pub const D: usize = 13;
pub const TAU: usize = 39;
pub const GAMMA1: i32 = 1 << 17; // 131_072
pub const GAMMA2: i32 = (Q - 1) / 88; // 95_232
pub const K: usize = 4;
pub const L: usize = 4;
pub const ETA: i32 = 2;
pub const BETA: i32 = (TAU as i32) * ETA; // 78
pub const OMEGA: usize = 80;
pub const CTILDE_BYTES: usize = 32; // lambda / 4 = 128 / 4

pub const PK_BYTES: usize = 1_312;
pub const SK_BYTES: usize = 2_560;
pub const SIG_BYTES: usize = 2_420;

const POLY_T1_BYTES: usize = 320; // 256 * 10 / 8
const POLY_T0_BYTES: usize = 416; // 256 * 13 / 8
const POLY_ETA_BYTES: usize = 96; // 256 * 3 / 8
const POLY_Z_BYTES: usize = 576; // 256 * 18 / 8
const POLY_W1_BYTES: usize = 192; // 256 * 6 / 8

// Montgomery arithmetic constants for q = 8_380_417, R = 2^32:
//   Q * QINV == 1 (mod 2^32)
const QINV: i32 = 58_728_449;
//   F_MONT2 = 256^{-1} * R^2 mod q (cancels R^{-1} from pointwise_mont and scales by 1/256)
//   Compute at compile time so there is zero magic-constant error risk.
const fn pow_mod_q(mut base: i64, mut exp: u32) -> i32 {
    let q = Q as i64;
    let mut acc = 1i64;
    base %= q;
    while exp > 0 {
        if (exp & 1) == 1 {
            acc = (acc * base) % q;
        }
        base = (base * base) % q;
        exp >>= 1;
    }
    acc as i32
}

const fn bitrev8(x: usize) -> u32 {
    let mut v = x as u32;
    let mut r = 0u32;
    let mut i = 0;
    while i < 8 {
        r = (r << 1) | (v & 1);
        v >>= 1;
        i += 1;
    }
    r
}

const fn to_mont_centered(a: i32) -> i32 {
    let q = Q as i64;
    let mut v = ((a as i64) * (1i64 << 32)) % q;
    if v < 0 {
        v += q;
    }
    if v > q / 2 {
        v -= q;
    }
    v as i32
}

/// Standard FIPS 204 Appendix B `zetas[k] = 1753^{bitrev8(k)} mod q`.
pub const ZETAS_STD: [i32; N] = {
    let mut arr = [0i32; N];
    let mut k = 0usize;
    while k < N {
        arr[k] = pow_mod_q(1753, bitrev8(k));
        k += 1;
    }
    arr
};

/// Centered Montgomery form `zetas[k] * 2^32 mod+- q` in `[-q/2, q/2]`.
const ZETAS_MONT: [i32; N] = {
    let mut arr = [0i32; N];
    let mut k = 0usize;
    while k < N {
        arr[k] = to_mont_centered(ZETAS_STD[k]);
        k += 1;
    }
    arr
};

// 256^{-1} mod q = 8_347_681
const INV256: i32 = 8_347_681;
// (256^{-1} * R) mod+- q -> mont_reduce(x * F_MONT1) = x * 256^{-1} mod q
const F_MONT1: i32 = to_mont_centered(INV256);
// (256^{-1} * R^2) mod+- q -> mont_reduce(x * F_MONT2) = x * 256^{-1} * R mod q
const F_MONT2: i32 = {
    let r_mod_q = ((1i64 << 32) % (Q as i64)) as i64;
    let val = (((INV256 as i64) * r_mod_q) % (Q as i64)) as i32;
    to_mont_centered(val)
};

pub type Poly = [i32; N];

#[inline(always)]
fn mont_reduce(a: i64) -> i32 {
    let t = (a as i32).wrapping_mul(QINV);
    ((a - (t as i64) * (Q as i64)) >> 32) as i32
}

/// Centered reduction mapping `[-2^31 + 2^22, 2^31 - 2^22]` to `[-6_283_008, 6_283_008]`.
#[inline(always)]
fn reduce32(a: i32) -> i32 {
    let t = (a + (1 << 22)) >> 23;
    a - t * Q
}

/// Branchless add `q` if `a < 0` (hardened with `black_box` mask barrier).
#[inline(always)]
fn caddq(a: i32) -> i32 {
    a + (black_box(a >> 31) & Q)
}

/// Branchless canonical reduction into `[0, q)`.
#[inline(always)]
fn freeze(a: i32) -> i32 {
    caddq(reduce32(a))
}

/// Branchless centered reduction into `(-(q-1)/2, (q-1)/2]` (hardened with `black_box`).
#[inline(always)]
fn center_q(a: i32) -> i32 {
    let r = freeze(a);
    let gt = (Q / 2) - r; // < 0 iff r > (Q-1)/2
    r - (black_box(gt >> 31) & Q)
}

// ============================================================================
// 1. Exact FIPS 204 NTT / INTT (Algorithms 41 & 42)
// ============================================================================

/// Forward NTT (FIPS 204 Algorithm 41). Input coeffs reduced mod q; output in `(-q, q)`.
pub fn ntt(a: &mut Poly) {
    let mut k = 0usize;
    let mut len = 128usize;
    while len >= 1 {
        let mut start = 0usize;
        while start < N {
            k += 1;
            let zeta = ZETAS_MONT[k] as i64;
            for j in start..(start + len) {
                let t = mont_reduce(zeta * (a[j + len] as i64));
                a[j + len] = a[j] - t;
                a[j] = a[j] + t;
            }
            start += 2 * len;
        }
        len >>= 1;
    }
    for x in a.iter_mut() {
        *x = reduce32(*x);
    }
}

/// Inverse NTT (FIPS 204 Algorithm 42) scaling by `256^{-1} * R` so `invntt_tomont(pointwise_mont(ntt(a), ntt(b))) == a * b`.
pub fn invntt_tomont(a: &mut Poly) {
    for x in a.iter_mut() {
        *x = reduce32(*x);
    }
    let mut k = N;
    let mut len = 1usize;
    while len < N {
        let mut start = 0usize;
        while start < N {
            k -= 1;
            let zeta = -(ZETAS_MONT[k] as i64);
            for j in start..(start + len) {
                let t = a[j];
                a[j] = t + a[j + len];
                a[j + len] = mont_reduce(zeta * ((t - a[j + len]) as i64));
            }
            start += 2 * len;
        }
        if len == 8 {
            for x in a.iter_mut() {
                *x = reduce32(*x);
            }
        }
        len <<= 1;
    }
    let f = F_MONT2 as i64;
    for x in a.iter_mut() {
        *x = reduce32(mont_reduce(f * (*x as i64)));
    }
}

/// Plain Inverse NTT (no extra Montgomery `R` factor): `invntt(ntt(a)) == a mod q`.
pub fn invntt(a: &mut Poly) {
    for x in a.iter_mut() {
        *x = reduce32(*x);
    }
    let mut k = N;
    let mut len = 1usize;
    while len < N {
        let mut start = 0usize;
        while start < N {
            k -= 1;
            let zeta = -(ZETAS_MONT[k] as i64);
            for j in start..(start + len) {
                let t = a[j];
                a[j] = t + a[j + len];
                a[j + len] = mont_reduce(zeta * ((t - a[j + len]) as i64));
            }
            start += 2 * len;
        }
        if len == 8 {
            for x in a.iter_mut() {
                *x = reduce32(*x);
            }
        }
        len <<= 1;
    }
    let f = F_MONT1 as i64;
    for x in a.iter_mut() {
        *x = freeze(mont_reduce(f * (*x as i64)));
    }
}

#[inline]
fn poly_pointwise_mont(a: &Poly, b: &Poly) -> Poly {
    let mut out = [0i32; N];
    for i in 0..N {
        out[i] = mont_reduce((a[i] as i64) * (b[i] as i64));
    }
    out
}

/// Negacyclic polynomial multiplication `a * b mod (X^256 + 1, q)` via NTT/INTT (canonical `[0, q)`).
pub fn poly_mul_ntt(a: &Poly, b: &Poly) -> Poly {
    let mut ah = *a;
    let mut bh = *b;
    ntt(&mut ah);
    ntt(&mut bh);
    let mut c = poly_pointwise_mont(&ah, &bh);
    invntt_tomont(&mut c);
    poly_freeze(&mut c);
    c
}

#[inline]
fn poly_add(a: &Poly, b: &Poly) -> Poly {
    let mut out = [0i32; N];
    for i in 0..N {
        out[i] = a[i] + b[i];
    }
    out
}

#[inline]
fn poly_sub(a: &Poly, b: &Poly) -> Poly {
    let mut out = [0i32; N];
    for i in 0..N {
        out[i] = a[i] - b[i];
    }
    out
}

#[inline]
fn poly_neg(a: &Poly) -> Poly {
    let mut out = [0i32; N];
    for i in 0..N {
        out[i] = -a[i];
    }
    out
}

#[inline]
fn poly_shiftl_d(a: &Poly) -> Poly {
    let mut out = [0i32; N];
    for i in 0..N {
        out[i] = a[i] << D;
    }
    out
}

#[inline]
fn poly_reduce(a: &mut Poly) {
    for x in a.iter_mut() {
        *x = reduce32(*x);
    }
}

#[inline]
fn poly_freeze(a: &mut Poly) {
    for x in a.iter_mut() {
        *x = freeze(*x);
    }
}

#[inline]
fn poly_center_q(a: &mut Poly) {
    for x in a.iter_mut() {
        *x = center_q(*x);
    }
}

/// Matrix-vector product in NTT domain (with `R^{-1}` factor from `pointwise_mont`).
fn mat_vec_mul_ntt(a_hat: &[[Poly; L]; K], v_hat: &[Poly; L]) -> [Poly; K] {
    let mut out = [[0i32; N]; K];
    for r in 0..K {
        let mut acc = [0i32; N];
        for s in 0..L {
            let p = poly_pointwise_mont(&a_hat[r][s], &v_hat[s]);
            for i in 0..N {
                acc[i] += p[i];
            }
        }
        poly_reduce(&mut acc);
        out[r] = acc;
    }
    out
}

/// Returns `true` iff any coefficient has `|c| >= bound` (centered mod q).
/// Strictly branchless bitwise-OR accumulation across all 256 coefficients!
pub fn poly_chknorm_centered(a: &Poly, bound: i32) -> bool {
    let mut fail_mask = 0i32;
    for &x in a.iter() {
        let c = center_q(x);
        let m = black_box(c >> 31);
        let abs_c = (c ^ m) - m;
        // abs_c >= bound <=> (abs_c - bound) >= 0 <=> !( (abs_c - bound) >> 31 )
        // Equivalently (bound - 1 - abs_c) < 0 <=> sign bit == -1!
        fail_mask |= black_box((bound - 1 - abs_c) >> 31);
    }
    fail_mask != 0
}

// ============================================================================
// 2. Rounding & Decomposition (FIPS 204 §7.4, Algorithms 35–40)
// ============================================================================

/// Algorithm 35: `Power2Round(r)` for `r in [0, q)`. Returns `(r1, r0)`.
#[inline(always)]
pub fn power2round(r: i32) -> (i32, i32) {
    let r = freeze(r);
    let r1 = (r + (1 << (D - 1)) - 1) >> D;
    let r0 = r - (r1 << D);
    (r1, r0)
}

/// Algorithm 36: `Decompose(r)` for `r in [0, q)` with `gamma2 = (q-1)/88 = 95_232`.
/// Returns `(r1, r0)` with `r1 in [0, 43]`, `r0 in [-gamma2, gamma2]`.
#[inline(always)]
pub fn decompose(r: i32) -> (i32, i32) {
    let r = freeze(r);
    // Exact branchless Dilithium/FIPS-204 Decompose for gamma2 = (q-1)/88:
    let mut r1 = (r + 127) >> 7;
    r1 = (r1 * 11_275 + (1 << 23)) >> 24;
    r1 ^= black_box((43 - r1) >> 31) & r1;
    let mut r0 = r - r1 * (2 * GAMMA2);
    r0 -= black_box(((Q - 1) / 2 - r0) >> 31) & Q;
    (r1, r0)
}

#[inline(always)]
pub fn high_bits(r: i32) -> i32 {
    decompose(r).0
}

#[inline(always)]
pub fn low_bits(r: i32) -> i32 {
    decompose(r).1
}

/// Algorithm 39: `MakeHint(z, r)` returns `1` iff `HighBits(r) != HighBits(r + z)` (branchless).
#[inline(always)]
pub fn make_hint(z: i32, r: i32) -> u8 {
    let r1 = high_bits(r);
    let v1 = high_bits(r + z);
    let d = black_box(r1 ^ v1);
    (((d | d.wrapping_neg()) as u32) >> 31) as u8
}

/// Algorithm 40: `UseHint(h, r)`.
#[inline(always)]
pub fn use_hint(h: u8, r: i32) -> i32 {
    const M: i32 = (Q - 1) / (2 * GAMMA2); // 44
    let (r1, r0) = decompose(r);
    if h == 0 {
        return r1;
    }
    if r0 > 0 {
        if r1 == M - 1 { 0 } else { r1 + 1 }
    } else if r1 == 0 {
        M - 1
    } else {
        r1 - 1
    }
}

// ============================================================================
// 3. Sampling Algorithms (FIPS 204 §7.3, Algorithms 29–34)
// ============================================================================

/// Algorithm 29: `SampleInBall(rho)` (`rho` is 32 B `c_tilde`).
pub fn sample_in_ball(c_tilde: &[u8; CTILDE_BYTES]) -> Poly {
    let mut xof = Shake256::new();
    xof.absorb(c_tilde);
    let sign_bytes = xof.squeeze_array::<8>();
    let mut signs = u64::from_le_bytes(sign_bytes);

    let mut c = [0i32; N];
    for i in (N - TAU)..N {
        let j = loop {
            let b = xof.squeeze_byte() as usize;
            if b <= i {
                break b;
            }
        };
        c[i] = c[j];
        c[j] = if (signs & 1) == 1 { -1 } else { 1 };
        signs >>= 1;
    }
    c
}

/// Algorithm 30: `RejNTTPoly(rho || s || r)` via SHAKE128.
fn rej_ntt_poly(rho: &[u8; 32], s: u8, r: u8) -> Poly {
    let mut xof = Shake128::new();
    xof.absorb(rho);
    xof.absorb(&[s, r]);
    let mut a = [0i32; N];
    let mut j = 0usize;
    let mut buf = [0u8; 3];
    while j < N {
        xof.squeeze(&mut buf);
        let z = (buf[0] as u32) | ((buf[1] as u32) << 8) | (((buf[2] & 0x7F) as u32) << 16);
        if (z as i32) < Q {
            a[j] = z as i32;
            j += 1;
        }
    }
    a
}

/// Algorithm 32: `ExpandA(rho)` -> `k x l` matrix in NTT domain.
fn expand_a(rho: &[u8; 32]) -> [[Poly; L]; K] {
    let mut a_hat = [[[0i32; N]; L]; K];
    for r in 0..K {
        for s in 0..L {
            a_hat[r][s] = rej_ntt_poly(rho, s as u8, r as u8);
        }
    }
    a_hat
}

/// Algorithm 31: `RejBoundedPoly(rho' || u16_le(nonce))` for `eta = 2`.
fn rej_bounded_poly(rho_prime: &[u8; 64], nonce: u16) -> Poly {
    let mut xof = Shake256::new();
    xof.absorb(rho_prime);
    xof.absorb(&nonce.to_le_bytes());
    let mut a = [0i32; N];
    let mut j = 0usize;
    while j < N {
        let z = xof.squeeze_byte();
        let z0 = z & 0x0F;
        let z1 = z >> 4;
        if z0 < 15 {
            a[j] = 2 - ((z0 % 5) as i32);
            j += 1;
        }
        if z1 < 15 && j < N {
            a[j] = 2 - ((z1 % 5) as i32);
            j += 1;
        }
    }
    a
}

/// Algorithm 33: `ExpandS(rho')` -> `(s1[L], s2[K])`.
fn expand_s(rho_prime: &[u8; 64]) -> ([Poly; L], [Poly; K]) {
    let mut s1 = [[0i32; N]; L];
    let mut s2 = [[0i32; N]; K];
    for r in 0..L {
        s1[r] = rej_bounded_poly(rho_prime, r as u16);
    }
    for r in 0..K {
        s2[r] = rej_bounded_poly(rho_prime, (r + L) as u16);
    }
    (s1, s2)
}

/// Algorithm 34: `ExpandMask(rho'', mu)` -> `y[L]` with coefficients in `[-(gamma1 - 1), gamma1]`.
fn expand_mask(rho_dp: &[u8; 64], mu: u16) -> [Poly; L] {
    let mut y = [[0i32; N]; L];
    let mut buf = [0u8; POLY_Z_BYTES];
    for r in 0..L {
        let mut xof = Shake256::new();
        xof.absorb(rho_dp);
        xof.absorb(&(mu + r as u16).to_le_bytes());
        xof.squeeze(&mut buf);
        y[r] = bit_unpack_z(&buf);
    }
    y
}

// ============================================================================
// 4. Bit Packing / Encoding (FIPS 204 §7.1–7.2, Algorithms 16–28)
// ============================================================================

/// Pack `t1` (10 bits/coeff, `320 B`).
fn simple_bit_pack_t1(p: &Poly, out: &mut [u8]) {
    debug_assert_eq!(out.len(), POLY_T1_BYTES);
    for i in 0..(N / 4) {
        let a0 = p[4 * i] as u32;
        let a1 = p[4 * i + 1] as u32;
        let a2 = p[4 * i + 2] as u32;
        let a3 = p[4 * i + 3] as u32;
        out[5 * i] = (a0 & 0xFF) as u8;
        out[5 * i + 1] = ((a0 >> 8) | (a1 << 2)) as u8;
        out[5 * i + 2] = ((a1 >> 6) | (a2 << 4)) as u8;
        out[5 * i + 3] = ((a2 >> 4) | (a3 << 6)) as u8;
        out[5 * i + 4] = (a3 >> 2) as u8;
    }
}

/// Unpack `t1` (10 bits/coeff, `320 B`).
fn simple_bit_unpack_t1(inp: &[u8]) -> Poly {
    debug_assert_eq!(inp.len(), POLY_T1_BYTES);
    let mut p = [0i32; N];
    for i in 0..(N / 4) {
        let b0 = inp[5 * i] as u32;
        let b1 = inp[5 * i + 1] as u32;
        let b2 = inp[5 * i + 2] as u32;
        let b3 = inp[5 * i + 3] as u32;
        let b4 = inp[5 * i + 4] as u32;
        p[4 * i] = (b0 | ((b1 & 0x03) << 8)) as i32;
        p[4 * i + 1] = ((b1 >> 2) | ((b2 & 0x0F) << 6)) as i32;
        p[4 * i + 2] = ((b2 >> 4) | ((b3 & 0x3F) << 4)) as i32;
        p[4 * i + 3] = ((b3 >> 6) | (b4 << 2)) as i32;
    }
    p
}

/// Pack `t0` (`a = 4095, b = 4096`, 13 bits/coeff, `416 B`). Stores `4096 - t0[i]`.
fn bit_pack_t0(p: &Poly, out: &mut [u8]) {
    debug_assert_eq!(out.len(), POLY_T0_BYTES);
    for i in 0..(N / 8) {
        let mut t = [0u32; 8];
        for j in 0..8 {
            t[j] = ((1 << (D - 1)) - p[8 * i + j]) as u32;
        }
        out[13 * i] = t[0] as u8;
        out[13 * i + 1] = ((t[0] >> 8) | (t[1] << 5)) as u8;
        out[13 * i + 2] = (t[1] >> 3) as u8;
        out[13 * i + 3] = ((t[1] >> 11) | (t[2] << 2)) as u8;
        out[13 * i + 4] = ((t[2] >> 6) | (t[3] << 7)) as u8;
        out[13 * i + 5] = (t[3] >> 1) as u8;
        out[13 * i + 6] = ((t[3] >> 9) | (t[4] << 4)) as u8;
        out[13 * i + 7] = (t[4] >> 4) as u8;
        out[13 * i + 8] = ((t[4] >> 12) | (t[5] << 1)) as u8;
        out[13 * i + 9] = ((t[5] >> 7) | (t[6] << 6)) as u8;
        out[13 * i + 10] = (t[6] >> 2) as u8;
        out[13 * i + 11] = ((t[6] >> 10) | (t[7] << 3)) as u8;
        out[13 * i + 12] = (t[7] >> 5) as u8;
    }
}

/// Unpack `t0` (13 bits/coeff, `416 B`). Returns `4096 - u`.
fn bit_unpack_t0(inp: &[u8]) -> Poly {
    debug_assert_eq!(inp.len(), POLY_T0_BYTES);
    let mut p = [0i32; N];
    for i in 0..(N / 8) {
        let b = &inp[13 * i..13 * i + 13];
        let u0 = (b[0] as u32) | (((b[1] as u32) & 0x1F) << 8);
        let u1 = ((b[1] as u32) >> 5) | ((b[2] as u32) << 3) | (((b[3] as u32) & 0x03) << 11);
        let u2 = ((b[3] as u32) >> 2) | (((b[4] as u32) & 0x7F) << 6);
        let u3 = ((b[4] as u32) >> 7) | ((b[5] as u32) << 1) | (((b[6] as u32) & 0x0F) << 9);
        let u4 = ((b[6] as u32) >> 4) | ((b[7] as u32) << 4) | (((b[8] as u32) & 0x01) << 12);
        let u5 = ((b[8] as u32) >> 1) | (((b[9] as u32) & 0x3F) << 7);
        let u6 = ((b[9] as u32) >> 6) | ((b[10] as u32) << 2) | (((b[11] as u32) & 0x07) << 10);
        let u7 = ((b[11] as u32) >> 3) | ((b[12] as u32) << 5);
        let half = 1i32 << (D - 1);
        p[8 * i] = half - (u0 as i32);
        p[8 * i + 1] = half - (u1 as i32);
        p[8 * i + 2] = half - (u2 as i32);
        p[8 * i + 3] = half - (u3 as i32);
        p[8 * i + 4] = half - (u4 as i32);
        p[8 * i + 5] = half - (u5 as i32);
        p[8 * i + 6] = half - (u6 as i32);
        p[8 * i + 7] = half - (u7 as i32);
    }
    p
}

/// Pack `s1`/`s2` (`eta = 2`, 3 bits/coeff, `96 B`). Stores `2 - s[i]`.
fn bit_pack_eta(p: &Poly, out: &mut [u8]) {
    debug_assert_eq!(out.len(), POLY_ETA_BYTES);
    for i in 0..(N / 8) {
        let mut t = [0u8; 8];
        for j in 0..8 {
            t[j] = (ETA - p[8 * i + j]) as u8;
        }
        out[3 * i] = t[0] | (t[1] << 3) | (t[2] << 6);
        out[3 * i + 1] = (t[2] >> 2) | (t[3] << 1) | (t[4] << 4) | (t[5] << 7);
        out[3 * i + 2] = (t[5] >> 1) | (t[6] << 2) | (t[7] << 5);
    }
}

/// Unpack `s1`/`s2` (`eta = 2`, 3 bits/coeff, `96 B`).
fn bit_unpack_eta(inp: &[u8]) -> Option<Poly> {
    if inp.len() != POLY_ETA_BYTES {
        return None;
    }
    let mut p = [0i32; N];
    for i in 0..(N / 8) {
        let b0 = inp[3 * i];
        let b1 = inp[3 * i + 1];
        let b2 = inp[3 * i + 2];
        let u = [
            b0 & 7,
            (b0 >> 3) & 7,
            ((b0 >> 6) | (b1 << 2)) & 7,
            (b1 >> 1) & 7,
            (b1 >> 4) & 7,
            ((b1 >> 7) | (b2 << 1)) & 7,
            (b2 >> 2) & 7,
            (b2 >> 5) & 7,
        ];
        for j in 0..8 {
            if (u[j] as i32) > 2 * ETA {
                return None;
            }
            p[8 * i + j] = ETA - (u[j] as i32);
        }
    }
    Some(p)
}

/// Pack `z` (`gamma1 = 2^17`, 18 bits/coeff, `576 B`). Stores `gamma1 - z[i]`.
fn bit_pack_z(p: &Poly, out: &mut [u8]) {
    debug_assert_eq!(out.len(), POLY_Z_BYTES);
    for i in 0..(N / 4) {
        let t0 = (GAMMA1 - p[4 * i]) as u32;
        let t1 = (GAMMA1 - p[4 * i + 1]) as u32;
        let t2 = (GAMMA1 - p[4 * i + 2]) as u32;
        let t3 = (GAMMA1 - p[4 * i + 3]) as u32;
        out[9 * i] = t0 as u8;
        out[9 * i + 1] = (t0 >> 8) as u8;
        out[9 * i + 2] = ((t0 >> 16) | (t1 << 2)) as u8;
        out[9 * i + 3] = (t1 >> 6) as u8;
        out[9 * i + 4] = ((t1 >> 14) | (t2 << 4)) as u8;
        out[9 * i + 5] = (t2 >> 4) as u8;
        out[9 * i + 6] = ((t2 >> 12) | (t3 << 6)) as u8;
        out[9 * i + 7] = (t3 >> 2) as u8;
        out[9 * i + 8] = (t3 >> 10) as u8;
    }
}

/// Unpack `z` / `y` (`gamma1 = 2^17`, 18 bits/coeff, `576 B`). Returns `gamma1 - u`.
fn bit_unpack_z(inp: &[u8]) -> Poly {
    debug_assert_eq!(inp.len(), POLY_Z_BYTES);
    let mut p = [0i32; N];
    for i in 0..(N / 4) {
        let b = &inp[9 * i..9 * i + 9];
        let u0 = (b[0] as u32) | ((b[1] as u32) << 8) | (((b[2] as u32) & 0x03) << 16);
        let u1 = ((b[2] as u32) >> 2) | ((b[3] as u32) << 6) | (((b[4] as u32) & 0x0F) << 14);
        let u2 = ((b[4] as u32) >> 4) | ((b[5] as u32) << 4) | (((b[6] as u32) & 0x3F) << 12);
        let u3 = ((b[6] as u32) >> 6) | ((b[7] as u32) << 2) | ((b[8] as u32) << 10);
        p[4 * i] = GAMMA1 - (u0 as i32);
        p[4 * i + 1] = GAMMA1 - (u1 as i32);
        p[4 * i + 2] = GAMMA1 - (u2 as i32);
        p[4 * i + 3] = GAMMA1 - (u3 as i32);
    }
    p
}

/// Pack `w1` (6 bits/coeff for `ML-DSA-44`, `192 B` per poly -> `768 B` total).
fn w1_encode(w1: &[Poly; K]) -> [u8; K * POLY_W1_BYTES] {
    let mut out = [0u8; K * POLY_W1_BYTES];
    for r in 0..K {
        let dst = &mut out[r * POLY_W1_BYTES..(r + 1) * POLY_W1_BYTES];
        let p = &w1[r];
        for i in 0..(N / 4) {
            let a0 = p[4 * i] as u8;
            let a1 = p[4 * i + 1] as u8;
            let a2 = p[4 * i + 2] as u8;
            let a3 = p[4 * i + 3] as u8;
            dst[3 * i] = a0 | (a1 << 6);
            dst[3 * i + 1] = (a1 >> 2) | (a2 << 4);
            dst[3 * i + 2] = (a2 >> 4) | (a3 << 2);
        }
    }
    out
}

/// Algorithm 20: `HintBitPack(h)` (`omega + k = 84 B`).
fn hint_bit_pack(h: &[[u8; N]; K], out: &mut [u8]) {
    debug_assert_eq!(out.len(), OMEGA + K);
    out.fill(0);
    let mut index = 0usize;
    for i in 0..K {
        for j in 0..N {
            if h[i][j] != 0 {
                out[index] = j as u8;
                index += 1;
            }
        }
        out[OMEGA + i] = index as u8;
    }
}

/// Algorithm 21: `HintBitUnpack(y)` with strict canonicality checks.
fn hint_bit_unpack(y: &[u8]) -> Option<[[u8; N]; K]> {
    if y.len() != OMEGA + K {
        return None;
    }
    let mut h = [[0u8; N]; K];
    let mut index = 0usize;
    for i in 0..K {
        let limit = y[OMEGA + i] as usize;
        if limit < index || limit > OMEGA {
            return None;
        }
        let first = index;
        while index < limit {
            if index > first && y[index - 1] >= y[index] {
                return None;
            }
            h[i][y[index] as usize] = 1;
            index += 1;
        }
    }
    for &b in &y[index..OMEGA] {
        if b != 0 {
            return None;
        }
    }
    Some(h)
}

/// Algorithm 22: `pkEncode(rho, t1)` (`1_312 B`).
fn pk_encode(rho: &[u8; 32], t1: &[Poly; K]) -> [u8; PK_BYTES] {
    let mut pk = [0u8; PK_BYTES];
    pk[0..32].copy_from_slice(rho);
    for r in 0..K {
        simple_bit_pack_t1(
            &t1[r],
            &mut pk[32 + r * POLY_T1_BYTES..32 + (r + 1) * POLY_T1_BYTES],
        );
    }
    pk
}

/// Algorithm 23: `pkDecode(pk)`.
fn pk_decode(pk: &[u8]) -> Option<([u8; 32], [Poly; K])> {
    if pk.len() != PK_BYTES {
        return None;
    }
    let mut rho = [0u8; 32];
    rho.copy_from_slice(&pk[0..32]);
    let mut t1 = [[0i32; N]; K];
    for r in 0..K {
        t1[r] = simple_bit_unpack_t1(&pk[32 + r * POLY_T1_BYTES..32 + (r + 1) * POLY_T1_BYTES]);
    }
    Some((rho, t1))
}

/// Algorithm 24: `skEncode(rho, K, tr, s1, s2, t0)` (`2_560 B`).
fn sk_encode(
    rho: &[u8; 32],
    key_k: &[u8; 32],
    tr: &[u8; 64],
    s1: &[Poly; L],
    s2: &[Poly; K],
    t0: &[Poly; K],
) -> [u8; SK_BYTES] {
    let mut sk = [0u8; SK_BYTES];
    let mut off = 0usize;
    sk[off..off + 32].copy_from_slice(rho);
    off += 32;
    sk[off..off + 32].copy_from_slice(key_k);
    off += 32;
    sk[off..off + 64].copy_from_slice(tr);
    off += 64;
    for r in 0..L {
        bit_pack_eta(&s1[r], &mut sk[off..off + POLY_ETA_BYTES]);
        off += POLY_ETA_BYTES;
    }
    for r in 0..K {
        bit_pack_eta(&s2[r], &mut sk[off..off + POLY_ETA_BYTES]);
        off += POLY_ETA_BYTES;
    }
    for r in 0..K {
        bit_pack_t0(&t0[r], &mut sk[off..off + POLY_T0_BYTES]);
        off += POLY_T0_BYTES;
    }
    debug_assert_eq!(off, SK_BYTES);
    sk
}

/// Algorithm 25: `skDecode(sk)`.
#[allow(clippy::type_complexity)]
fn sk_decode(sk: &[u8]) -> Option<([u8; 32], [u8; 32], [u8; 64], [Poly; L], [Poly; K], [Poly; K])> {
    if sk.len() != SK_BYTES {
        return None;
    }
    let mut off = 0usize;
    let mut rho = [0u8; 32];
    rho.copy_from_slice(&sk[off..off + 32]);
    off += 32;
    let mut key_k = [0u8; 32];
    key_k.copy_from_slice(&sk[off..off + 32]);
    off += 32;
    let mut tr = [0u8; 64];
    tr.copy_from_slice(&sk[off..off + 64]);
    off += 64;
    let mut s1 = [[0i32; N]; L];
    for r in 0..L {
        s1[r] = bit_unpack_eta(&sk[off..off + POLY_ETA_BYTES])?;
        off += POLY_ETA_BYTES;
    }
    let mut s2 = [[0i32; N]; K];
    for r in 0..K {
        s2[r] = bit_unpack_eta(&sk[off..off + POLY_ETA_BYTES])?;
        off += POLY_ETA_BYTES;
    }
    let mut t0 = [[0i32; N]; K];
    for r in 0..K {
        t0[r] = bit_unpack_t0(&sk[off..off + POLY_T0_BYTES]);
        off += POLY_T0_BYTES;
    }
    debug_assert_eq!(off, SK_BYTES);
    Some((rho, key_k, tr, s1, s2, t0))
}

/// Algorithm 26: `sigEncode(c_tilde, z, h)` (`2_420 B`).
fn sig_encode(c_tilde: &[u8; CTILDE_BYTES], z: &[Poly; L], h: &[[u8; N]; K]) -> [u8; SIG_BYTES] {
    let mut sig = [0u8; SIG_BYTES];
    let mut off = 0usize;
    sig[off..off + CTILDE_BYTES].copy_from_slice(c_tilde);
    off += CTILDE_BYTES;
    for r in 0..L {
        bit_pack_z(&z[r], &mut sig[off..off + POLY_Z_BYTES]);
        off += POLY_Z_BYTES;
    }
    hint_bit_pack(h, &mut sig[off..off + OMEGA + K]);
    off += OMEGA + K;
    debug_assert_eq!(off, SIG_BYTES);
    sig
}

/// Algorithm 27: `sigDecode(sig)`.
#[allow(clippy::type_complexity)]
fn sig_decode(sig: &[u8]) -> Option<([u8; CTILDE_BYTES], [Poly; L], [[u8; N]; K])> {
    if sig.len() != SIG_BYTES {
        return None;
    }
    let mut c_tilde = [0u8; CTILDE_BYTES];
    c_tilde.copy_from_slice(&sig[0..CTILDE_BYTES]);
    let mut off = CTILDE_BYTES;
    let mut z = [[0i32; N]; L];
    for r in 0..L {
        z[r] = bit_unpack_z(&sig[off..off + POLY_Z_BYTES]);
        off += POLY_Z_BYTES;
    }
    let h = hint_bit_unpack(&sig[off..off + OMEGA + K])?;
    Some((c_tilde, z, h))
}

// ============================================================================
// 5. Internal & External FIPS 204 ML-DSA-44 Algorithms (Alg 2, 3, 6, 7, 8)
// ============================================================================

/// Cached public key state (optional acceleration for repeated verifications).
#[derive(Clone)]
pub struct PreparedMlDsa44Pk {
    pub pk: [u8; PK_BYTES],
    pub tr: [u8; 64],
    pub a_hat: [[Poly; L]; K],
    pub t1_2d_hat: [Poly; K],
}

impl PreparedMlDsa44Pk {
    pub fn from_bytes(pk: &[u8]) -> Option<Self> {
        let (rho, t1) = pk_decode(pk)?;
        let mut pk_arr = [0u8; PK_BYTES];
        pk_arr.copy_from_slice(pk);
        let mut xof = Shake256::new();
        xof.absorb(&pk_arr);
        let tr = xof.squeeze_array::<64>();
        let a_hat = expand_a(&rho);
        let mut t1_2d_hat = [[0i32; N]; K];
        for r in 0..K {
            let mut p = poly_shiftl_d(&t1[r]);
            ntt(&mut p);
            t1_2d_hat[r] = p;
        }
        Some(Self {
            pk: pk_arr,
            tr,
            a_hat,
            t1_2d_hat,
        })
    }
}

/// FIPS 204 Algorithm 6: `ML-DSA.KeyGen_internal(xi)`.
/// Returns exact `(pk: [u8; 1312], sk: [u8; 2560])`.
pub fn keygen_internal(xi: &[u8; 32]) -> ([u8; PK_BYTES], [u8; SK_BYTES]) {
    let mut xof = Shake256::new();
    xof.absorb(xi);
    xof.absorb(&[K as u8, L as u8]); // Final FIPS 204 domain separation (k, l) = (4, 4)
    let mut seed_exp = xof.squeeze_array::<128>();

    let mut rho = [0u8; 32];
    let mut rho_prime = [0u8; 64];
    let mut key_k = [0u8; 32];
    rho.copy_from_slice(&seed_exp[0..32]);
    rho_prime.copy_from_slice(&seed_exp[32..96]);
    key_k.copy_from_slice(&seed_exp[96..128]);
    seed_exp.zeroize();

    let a_hat = expand_a(&rho);
    let (mut s1, mut s2) = expand_s(&rho_prime);
    rho_prime.zeroize();

    let mut s1_hat = s1;
    for r in 0..L {
        ntt(&mut s1_hat[r]);
    }

    let mut t = mat_vec_mul_ntt(&a_hat, &s1_hat);
    let mut t1 = [[0i32; N]; K];
    let mut t0 = [[0i32; N]; K];
    for r in 0..K {
        invntt_tomont(&mut t[r]);
        t[r] = poly_add(&t[r], &s2[r]);
        poly_freeze(&mut t[r]);
        for i in 0..N {
            let (hi, lo) = power2round(t[r][i]);
            t1[r][i] = hi;
            t0[r][i] = lo;
        }
    }

    let pk = pk_encode(&rho, &t1);
    let mut tr_xof = Shake256::new();
    tr_xof.absorb(&pk);
    let tr = tr_xof.squeeze_array::<64>();

    let sk = sk_encode(&rho, &key_k, &tr, &s1, &s2, &t0);
    key_k.zeroize();
    s1.zeroize();
    s2.zeroize();
    s1_hat.zeroize();
    t0.zeroize();
    t.zeroize();
    (pk, sk)
}

/// Derive the canonical 1,312-byte public key from a 2,560-byte FIPS 204 `ML-DSA-44` secret key,
/// verifying internal consistency against the embedded `tr = SHAKE256(pk, 64)`.
pub fn pk_from_sk(sk: &[u8]) -> Option<[u8; PK_BYTES]> {
    let (rho, mut key_k, tr, mut s1, mut s2, mut t0) = sk_decode(sk)?;
    let a_hat = expand_a(&rho);
    let mut s1_hat = s1;
    for r in 0..L {
        ntt(&mut s1_hat[r]);
    }
    let mut t = mat_vec_mul_ntt(&a_hat, &s1_hat);
    let mut t1 = [[0i32; N]; K];
    for r in 0..K {
        invntt_tomont(&mut t[r]);
        t[r] = poly_add(&t[r], &s2[r]);
        poly_freeze(&mut t[r]);
        for i in 0..N {
            let (hi, _lo) = power2round(t[r][i]);
            t1[r][i] = hi;
        }
    }
    key_k.zeroize();
    s1.zeroize();
    s2.zeroize();
    t0.zeroize();
    s1_hat.zeroize();
    t.zeroize();
    let pk = pk_encode(&rho, &t1);
    let mut tr_xof = Shake256::new();
    tr_xof.absorb(&pk);
    let tr_check = tr_xof.squeeze_array::<64>();
    if tr_check != tr {
        return None;
    }
    Some(pk)
}

/// FIPS 204 Algorithm 7: `ML-DSA.Sign_internal(sk, M', rnd)`.
/// Pass `rnd = &[0u8; 32]` for deterministic signing, or 32 random bytes for hedged signing.
pub fn sign_internal(sk: &[u8], m_prime: &[u8], rnd: &[u8; 32]) -> Option<[u8; SIG_BYTES]> {
    let (rho, mut key_k, tr, mut s1, mut s2, mut t0) = sk_decode(sk)?;

    let mut s1_hat = s1;
    for r in 0..L {
        ntt(&mut s1_hat[r]);
    }
    let mut s2_hat = s2;
    for r in 0..K {
        ntt(&mut s2_hat[r]);
    }
    let mut t0_hat = t0;
    for r in 0..K {
        ntt(&mut t0_hat[r]);
    }
    s1.zeroize();
    s2.zeroize();
    t0.zeroize();
    let a_hat = expand_a(&rho);

    // mu = H(tr || M', 64)
    let mut mu_xof = Shake256::new();
    mu_xof.absorb(&tr);
    mu_xof.absorb(m_prime);
    let mu = mu_xof.squeeze_array::<64>();

    // rho'' = H(K || rnd || mu, 64)
    let mut rdp_xof = Shake256::new();
    rdp_xof.absorb(&key_k);
    rdp_xof.absorb(rnd);
    rdp_xof.absorb(&mu);
    let mut rho_dp = rdp_xof.squeeze_array::<64>();
    key_k.zeroize();

    let mut kappa: u16 = 0;
    let sig_out = loop {
        let mut y = expand_mask(&rho_dp, kappa);
        kappa = kappa.wrapping_add(L as u16);

        let mut y_hat = y;
        for r in 0..L {
            ntt(&mut y_hat[r]);
        }

        let mut w = mat_vec_mul_ntt(&a_hat, &y_hat);
        y_hat.zeroize();
        let mut w1 = [[0i32; N]; K];
        for r in 0..K {
            invntt_tomont(&mut w[r]);
            poly_freeze(&mut w[r]);
            for i in 0..N {
                w1[r][i] = high_bits(w[r][i]);
            }
        }

        // c_tilde = H(mu || w1Encode(w1), 32)
        let w1_bytes = w1_encode(&w1);
        let mut c_xof = Shake256::new();
        c_xof.absorb(&mu);
        c_xof.absorb(&w1_bytes);
        let c_tilde = c_xof.squeeze_array::<CTILDE_BYTES>();

        let c = sample_in_ball(&c_tilde);
        let mut c_hat = c;
        ntt(&mut c_hat);

        // cs1 = INTT(c_hat * s1_hat), z = y + cs1
        let mut z = [[0i32; N]; L];
        let mut rej_z = false;
        for r in 0..L {
            let mut cs1 = poly_pointwise_mont(&c_hat, &s1_hat[r]);
            invntt_tomont(&mut cs1);
            z[r] = poly_add(&y[r], &cs1);
            cs1.zeroize();
            poly_center_q(&mut z[r]);
            if poly_chknorm_centered(&z[r], GAMMA1 - BETA) {
                rej_z = true;
            }
        }
        y.zeroize();
        if rej_z {
            z.zeroize();
            continue;
        }

        // cs2 = INTT(c_hat * s2_hat), r0 = LowBits(w - cs2)
        let mut w_minus_cs2 = [[0i32; N]; K];
        let mut rej_r0 = false;
        for r in 0..K {
            let mut cs2 = poly_pointwise_mont(&c_hat, &s2_hat[r]);
            invntt_tomont(&mut cs2);
            w_minus_cs2[r] = poly_sub(&w[r], &cs2);
            cs2.zeroize();
            poly_freeze(&mut w_minus_cs2[r]);
            let mut r0_poly = [0i32; N];
            for i in 0..N {
                r0_poly[i] = low_bits(w_minus_cs2[r][i]);
            }
            if poly_chknorm_centered(&r0_poly, GAMMA2 - BETA) {
                rej_r0 = true;
            }
            r0_poly.zeroize();
        }
        if rej_r0 {
            w_minus_cs2.zeroize();
            z.zeroize();
            continue;
        }

        // ct0 = INTT(c_hat * t0_hat), check ||ct0||_inf < gamma2
        let mut ct0 = [[0i32; N]; K];
        let mut rej_ct0 = false;
        for r in 0..K {
            let mut p = poly_pointwise_mont(&c_hat, &t0_hat[r]);
            invntt_tomont(&mut p);
            poly_center_q(&mut p);
            if poly_chknorm_centered(&p, GAMMA2) {
                rej_ct0 = true;
            }
            ct0[r] = p;
        }
        if rej_ct0 {
            ct0.zeroize();
            w_minus_cs2.zeroize();
            z.zeroize();
            continue;
        }

        // h = MakeHint(-ct0, w - cs2 + ct0)
        let mut h = [[0u8; N]; K];
        let mut h_weight = 0usize;
        for r in 0..K {
            let mut neg_ct0 = poly_neg(&ct0[r]);
            let mut w_cs2_ct0 = poly_add(&w_minus_cs2[r], &ct0[r]);
            poly_freeze(&mut w_cs2_ct0);
            for i in 0..N {
                let bit = make_hint(neg_ct0[i], w_cs2_ct0[i]);
                h[r][i] = bit;
                h_weight += bit as usize;
            }
            neg_ct0.zeroize();
            w_cs2_ct0.zeroize();
        }
        ct0.zeroize();
        w_minus_cs2.zeroize();
        if h_weight > OMEGA {
            z.zeroize();
            continue;
        }

        break sig_encode(&c_tilde, &z, &h);
    };

    rho_dp.zeroize();
    s1_hat.zeroize();
    s2_hat.zeroize();
    t0_hat.zeroize();
    Some(sig_out)
}

/// FIPS 204 Algorithm 8: `ML-DSA.Verify_internal(pk, M', sig)` (Cold verify).
pub fn verify_internal(pk: &[u8], m_prime: &[u8], sig: &[u8]) -> bool {
    let Some(prep) = PreparedMlDsa44Pk::from_bytes(pk) else {
        return false;
    };
    verify_internal_prepared(&prep, m_prime, sig)
}

/// FIPS 204 Algorithm 8 using pre-expanded `PreparedMlDsa44Pk` (Warm verify).
pub fn verify_internal_prepared(prep: &PreparedMlDsa44Pk, m_prime: &[u8], sig: &[u8]) -> bool {
    let Some((c_tilde, z, h)) = sig_decode(sig) else {
        return false;
    };
    for r in 0..L {
        if poly_chknorm_centered(&z[r], GAMMA1 - BETA) {
            return false;
        }
    }

    // mu = H(tr || M', 64)
    let mut mu_xof = Shake256::new();
    mu_xof.absorb(&prep.tr);
    mu_xof.absorb(m_prime);
    let mu = mu_xof.squeeze_array::<64>();

    let c = sample_in_ball(&c_tilde);
    let mut c_hat = c;
    ntt(&mut c_hat);

    let mut z_hat = z;
    for r in 0..L {
        ntt(&mut z_hat[r]);
    }

    let az_hat = mat_vec_mul_ntt(&prep.a_hat, &z_hat);
    let mut w1_prime = [[0i32; N]; K];
    for r in 0..K {
        let ct1_hat = poly_pointwise_mont(&c_hat, &prep.t1_2d_hat[r]);
        let mut w_approx = poly_sub(&az_hat[r], &ct1_hat);
        invntt_tomont(&mut w_approx);
        poly_freeze(&mut w_approx);
        for i in 0..N {
            w1_prime[r][i] = use_hint(h[r][i], w_approx[i]);
        }
    }

    let w1_bytes = w1_encode(&w1_prime);
    let mut c_xof = Shake256::new();
    c_xof.absorb(&mu);
    c_xof.absorb(&w1_bytes);
    let c_tilde_prime = c_xof.squeeze_array::<CTILDE_BYTES>();

    // Constant-time comparison of c_tilde and c_tilde_prime
    let mut diff = 0u8;
    for i in 0..CTILDE_BYTES {
        diff |= c_tilde[i] ^ c_tilde_prime[i];
    }
    diff == 0
}

fn build_pure_m_prime(msg: &[u8], ctx: &[u8]) -> Option<Vec<u8>> {
    if ctx.len() > 255 {
        return None;
    }
    let mut m_prime = Vec::with_capacity(2 + ctx.len() + msg.len());
    m_prime.push(0x00);
    m_prime.push(ctx.len() as u8);
    m_prime.extend_from_slice(ctx);
    m_prime.extend_from_slice(msg);
    Some(m_prime)
}

/// FIPS 204 Algorithm 2: Pure `ML-DSA.Sign(sk, M, ctx)` with caller-supplied 32-byte `rnd`
/// (`rnd = &[0u8; 32]` for deterministic FIPS 204 signing).
pub fn sign(sk: &[u8], msg: &[u8], ctx: &[u8], rnd: &[u8; 32]) -> Option<[u8; SIG_BYTES]> {
    let m_prime = build_pure_m_prime(msg, ctx)?;
    sign_internal(sk, &m_prime, rnd)
}

/// FIPS 204 Algorithm 3: Pure `ML-DSA.Verify(pk, M, sig, ctx)` (Cold verify).
pub fn verify(pk: &[u8], msg: &[u8], sig: &[u8], ctx: &[u8]) -> bool {
    let Some(m_prime) = build_pure_m_prime(msg, ctx) else {
        return false;
    };
    verify_internal(pk, &m_prime, sig)
}

/// FIPS 204 Algorithm 3 using `PreparedMlDsa44Pk` (Warm verify).
pub fn verify_prepared(prep: &PreparedMlDsa44Pk, msg: &[u8], sig: &[u8], ctx: &[u8]) -> bool {
    let Some(m_prime) = build_pure_m_prime(msg, ctx) else {
        return false;
    };
    verify_internal_prepared(prep, &m_prime, sig)
}
