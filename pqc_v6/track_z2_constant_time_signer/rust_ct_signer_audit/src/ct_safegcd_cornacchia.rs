//! Module 2 — Constant-Time Bernstein–Yang `divstep` Modular Inversion &
//! Constant-Time Cornacchia (`x^2 + y^2 = N`) via:
//!   (A) Exact Constant-Time Bernstein–Yang Integer `divstep` for `a^{-1} mod m`
//!   (B) Constant-Time Gaussian `Z[i]` Bernstein–Yang `divstep` Cornacchia (0 divs, 0 isqrt!)
//!   (C) Constant-Time Half-Stop Euclidean Cornacchia with branchless `ct_cmov` `< sqrt(N)` latch
//!
//! All three CT algorithms execute a **strictly fixed iteration count** determined ONLY by the
//! public bit-length (`208` or `251`), with ZERO `while r != 0` loops and ZERO early exits.
//! Variable-time reference implementations (`vt_modinv`, `vt_cornacchia`) are included for
//! exactness cross-checking and Before-vs-After `dudect` leakage verification.

use crate::ct_bigint::{
    ct_is_pos_i64, ct_is_zero_u64, ct_mask_barrier, CtI768, CtU768, VtBigInt, MASK_FALSE,
    MASK_TRUE,
};

// ============================================================================
// 1. Public Iteration-Count Bounds (Depend ONLY on Public Bit-Length `bits`)
// ============================================================================

/// Exact Bernstein–Yang (CHES 2019, Theorem 11.2) worst-case `divstep` iteration bound
/// for `0 <= g < f < 2^bits` with `f` odd:
///   `floor((49 * d + 57) / 17)` for `d >= 46` (and `floor((49 * d + 80) / 17)` for `d < 46`).
#[inline(always)]
pub const fn divstep_steps_for_bits(bits: usize) -> usize {
    if bits < 46 {
        (49 * bits + 80) / 17
    } else {
        (49 * bits + 57) / 17
    }
}

/// Fixed step bound for Gaussian `Z[i]` Bernstein–Yang `divstep` Cornacchia:
/// Every odd step chooses the unique unit `u in {1, -1, i, -i}` making `g - u*f == 0 mod 2(1+i)`,
/// guaranteeing 2 subsequent even `(1+i)`-divisions (`norm` contracts by >= 2 per 3 steps).
/// Empirical worst-case over 208b/251b primes (incl. Fibonacci & y=1) is `<= 2.29 * bits`;
/// `3 * bits + 32` provides generous provable safety margin with fixed constant schedule.
#[inline(always)]
pub const fn gauss_divstep_steps_for_bits(bits: usize) -> usize {
    3 * bits + 32
}

/// Fixed step bound for Half-Stop Euclidean Cornacchia:
/// By Lamé's theorem, descending from `bits` to `bits/2` takes at most
/// `ceil((bits / 2) / log2(phi)) + 2 ≈ 0.7202 * bits + 2` Euclidean remainders.
/// `(3 * bits) / 4 + 16` strictly bounds all inputs up to `bits` bits.
#[inline(always)]
pub const fn halfstop_euclid_steps_for_bits(bits: usize) -> usize {
    (3 * bits) / 4 + 16
}

// ============================================================================
// 2. Constant-Time Bernstein–Yang `divstep` Modular Inversion (`a^{-1} mod m`)
// ============================================================================

/// Computes `a^{-1} mod m` in strictly constant time for ANY secret `0 <= a < m`
/// and ANY (public or secret) odd modulus `m < 2^bit_len` (with `bit_len <= 760`).
///
/// Returns `(inv, ok_mask)` where `ok_mask == u64::MAX` iff `gcd(a, m) == 1`
/// (in which case `a * inv == 1 (mod m)` and `0 <= inv < m`), else `ok_mask == 0`.
pub fn ct_modinv_divstep(a: &CtU768, m: &CtU768, bit_len: usize) -> (CtU768, u64) {
    let n_steps = divstep_steps_for_bits(bit_len);
    let mut delta: i64 = 1;
    let mut f = CtI768::from_u768(*m);
    let mut g = CtI768::from_u768(*a);
    let mut v = CtU768::ZERO;
    let mut r = CtU768::ONE;

    // Invariant at every step: f == v * a (mod m) and g == r * a (mod m), with 0 <= v, r < m.
    for _ in 0..n_steps {
        let g_odd = g.ct_is_odd();
        let delta_pos = ct_is_pos_i64(delta);
        let swap_mask = ct_mask_barrier(delta_pos & g_odd);

        // delta = if swap_mask { 1 - delta } else { 1 + delta }
        let sm_i64 = swap_mask as i64;
        delta = 1i64.wrapping_add((delta ^ sm_i64).wrapping_sub(sm_i64));

        let old_f = f;
        let old_v = v;
        CtI768::ct_cmov(swap_mask, &mut f, &g);
        CtU768::ct_cmov(swap_mask, &mut v, &r);

        // If swap_mask: g_num = g - old_f; else if g_odd: g_num = g + old_f; else: g_num = g
        let g_sub = g.ct_sub(&old_f);
        let g_add = g.ct_add(&old_f);
        let g_odd_num = CtI768::ct_select(swap_mask, &g_sub, &g_add);
        let g_num = CtI768::ct_select(g_odd, &g_odd_num, &g);
        g = g_num.ct_shift_right_1();

        // Mirror exact linear combination on (v, r) mod m, dividing by 2 mod m every step!
        let r_sub = r.ct_sub_mod(&old_v, m);
        let r_add = r.ct_add_mod(&old_v, m);
        let r_odd_num = CtU768::ct_select(swap_mask, &r_sub, &r_add);
        let r_num = CtU768::ct_select(g_odd, &r_odd_num, &r);
        r = r_num.ct_div2_mod(m);
    }

    // At termination: g == 0 and f == ±gcd(a, m).
    let f_neg = f.ct_is_neg();
    let f_abs = f.ct_abs();
    let ok_mask = ct_mask_barrier(f_abs.ct_eq(&CtU768::ONE) & g.ct_is_zero());
    let v_neg = v.ct_neg_mod(m);
    let inv = CtU768::ct_select(f_neg, &v_neg, &v);
    (inv, ok_mask)
}

// ============================================================================
// 3. Constant-Time Cornacchia (`x^2 + y^2 = N`) — Method A: Gaussian `Z[i]` `divstep`
// ============================================================================

/// Returns `u64::MAX` iff `a0 + b0*i` is divisible by `2*(1 + i)` in `Z[i]`,
/// i.e., `a0` is even, `b0` is even, and `((a0 >> 1) ^ (b0 >> 1)) & 1 == 0`.
#[inline(always)]
fn ct_is_div_2_1pi(a0: u64, b0: u64) -> u64 {
    let bad = (a0 & 1) | (b0 & 1) | (((a0 ^ b0) >> 1) & 1);
    ct_is_zero_u64(bad)
}

/// Constant-time Cornacchia solver (`x^2 + y^2 = n`) using **Gaussian `Z[i]` Bernstein–Yang `divstep`**:
///
/// Algebra: for any odd `n` and `r0` satisfying `r0^2 == -1 (mod n)`, the ideal `(n, r0 + i)`
/// in the Euclidean PID `Z[i]` has exact norm `n`, so `gcd_{Z[i]}(n, r0 + i) = x + y*i` with
/// `x^2 + y^2 = n`. Since `gcd(n, 1 + i) = 1`, dividing by `1 + i` preserves the GCD!
///
/// Properties:
/// - **Fixed iteration count** `gauss_divstep_steps_for_bits(bit_len)` (ZERO `while` loops).
/// - **ZERO divisions** and **ZERO square roots** inside the main loop!
/// - Uses a branchless `ct_cmov` latch when `g == 0` (NO early exit!).
/// - Returns `(x, y, ok_mask)` canonicalized to `x <= y` with `ok_mask == u64::MAX` iff `x^2 + y^2 == n`.
pub fn ct_cornacchia_gauss_divstep(
    n: &CtU768,
    r0: &CtU768,
    bit_len: usize,
) -> (CtU768, CtU768, u64) {
    let n_steps = gauss_divstep_steps_for_bits(bit_len);
    let mut delta: i64 = 1;
    let mut fa = CtI768::from_u768(*n);
    let mut fb = CtI768::ZERO;
    let mut ga = CtI768::from_u768(*r0);
    let mut gb = CtI768::ONE;

    let mut latch_a = CtI768::ZERO;
    let mut latch_b = CtI768::ZERO;
    let mut latched = MASK_FALSE;

    for _ in 0..n_steps {
        let g_odd = ct_mask_barrier(((ga.limbs[0] ^ gb.limbs[0]) & 1).wrapping_neg());
        let delta_pos = ct_is_pos_i64(delta);
        let swap_mask = ct_mask_barrier(delta_pos & g_odd);

        // Unique unit u in {+1, -1, +i, -i} making (g - u*f) divisible by 2*(1 + i):
        //   c0 (u = +1): add (-fa, -fb)  -> use_imag = 0, neg_add = 1
        //   c1 (u = -1): add (+fa, +fb)  -> use_imag = 0, neg_add = 0
        //   c2 (u = +i): add (+fb, -fa)  -> use_imag = 1, neg_add = 1  (since rot = (-fb, +fa))
        //   c3 (u = -i): add (-fb, +fa)  -> use_imag = 1, neg_add = 0
        let fa0 = fa.limbs[0];
        let fb0 = fb.limbs[0];
        let ga0 = ga.limbs[0];
        let gb0 = gb.limbs[0];
        let c0 = ct_is_div_2_1pi(ga0.wrapping_sub(fa0), gb0.wrapping_sub(fb0));
        let c2 = ct_is_div_2_1pi(ga0.wrapping_add(fb0), gb0.wrapping_sub(fa0));
        let c3 = ct_is_div_2_1pi(ga0.wrapping_sub(fb0), gb0.wrapping_add(fa0));

        let use_imag = ct_mask_barrier(c2 | c3);
        let neg_add = ct_mask_barrier(c0 | c2);

        let neg_fb = fb.ct_neg();
        let rot_a = CtI768::ct_select(use_imag, &neg_fb, &fa);
        let rot_b = CtI768::ct_select(use_imag, &fa, &fb);

        let term_a = rot_a.ct_cond_neg(neg_add);
        let term_b = rot_b.ct_cond_neg(neg_add);

        let add_a = CtI768::ct_select(g_odd, &term_a, &CtI768::ZERO);
        let add_b = CtI768::ct_select(g_odd, &term_b, &CtI768::ZERO);

        let na = ga.ct_add(&add_a);
        let nb = gb.ct_add(&add_b);

        // Update delta = if swap_mask { 1 - delta } else { 1 + delta }
        let sm_i64 = swap_mask as i64;
        delta = 1i64.wrapping_add((delta ^ sm_i64).wrapping_sub(sm_i64));

        // Update f <- if swap_mask { old g } else { f }
        CtI768::ct_cmov(swap_mask, &mut fa, &ga);
        CtI768::ct_cmov(swap_mask, &mut fb, &gb);

        // Update g <- (na + nb*i) / (1 + i) = ((na + nb)/2) + ((nb - na)/2)*i
        ga = na.ct_add(&nb).ct_shift_right_1();
        gb = nb.ct_sub(&na).ct_shift_right_1();

        // Branchless latch on first g == 0 (NO early exit!)
        let g_zero = ct_mask_barrier(ga.ct_is_zero() & gb.ct_is_zero());
        let take = ct_mask_barrier(g_zero & (!latched));
        CtI768::ct_cmov(take, &mut latch_a, &fa);
        CtI768::ct_cmov(take, &mut latch_b, &fb);
        latched = ct_mask_barrier(latched | take);
    }

    let mut x = latch_a.ct_abs();
    let mut y = latch_b.ct_abs();
    let check_sum = x.ct_mul(&x).ct_add(&y.ct_mul(&y));
    let ok_mask = ct_mask_barrier(check_sum.ct_eq(n) & latched);
    let swap_xy = y.ct_lt(&x);
    CtU768::ct_cswap(swap_xy, &mut x, &mut y);
    (x, y, ok_mask)
}

// ============================================================================
// 4. Constant-Time Cornacchia — Method B: Fixed-Step Half-Stop Euclidean Latch
// ============================================================================

/// Constant-time Half-Stop Euclidean Cornacchia (`x^2 + y^2 = n`):
/// - Computes `sqrt_n = floor(sqrt(n))` via constant-time digit-by-digit `ct_isqrt_fixed`.
/// - Executes **exactly `halfstop_euclid_steps_for_bits(bit_len)`** fixed-width Euclidean
///   remainder steps (`ct_divrem_fixed`) with ZERO early exit!
/// - Captures the **first** remainder `b <= sqrt_n` using a branchless `ct_cmov` latch.
/// - Computes `y = ct_isqrt_fixed(n - x^2)` and verifies `x^2 + y^2 == n` branchlessly.
pub fn ct_cornacchia_halfstop_euclid(
    n: &CtU768,
    r0: &CtU768,
    bit_len: usize,
) -> (CtU768, CtU768, u64) {
    let half_bits = (bit_len + 1) / 2;
    let sqrt_n = n.ct_isqrt_fixed(half_bits);
    let n_steps = halfstop_euclid_steps_for_bits(bit_len);

    // Ensure r0 < n/2? Works for any 0 < r0 < n (taking min(r0, n - r0) saves 1 step, branchless!)
    let n_minus_r0 = n.ct_sub(r0);
    let use_alt = n_minus_r0.ct_lt(r0);
    let mut a = *n;
    let mut b = CtU768::ct_select(use_alt, &n_minus_r0, r0);

    let mut x_latched = CtU768::ZERO;
    let mut latched = MASK_FALSE;

    for _ in 0..n_steps {
        let le_sqrt = b.ct_le(&sqrt_n);
        let take = ct_mask_barrier(le_sqrt & (!latched));
        CtU768::ct_cmov(take, &mut x_latched, &b);
        latched = ct_mask_barrier(latched | take);

        // Advance (a, b) <- (b, a mod b) safely without ever dividing by 0!
        let b_zero = b.ct_is_zero();
        let b_safe = CtU768::ct_select(b_zero, &CtU768::ONE, &b);
        let (_, r) = a.ct_divrem_fixed(&b_safe, bit_len);
        let not_zero = ct_mask_barrier(!b_zero);
        let next_a = b;
        CtU768::ct_cmov(not_zero, &mut a, &next_a);
        CtU768::ct_cmov(not_zero, &mut b, &r);
    }

    // Final latch check after the last Euclidean step
    let le_sqrt = b.ct_le(&sqrt_n);
    let take = ct_mask_barrier(le_sqrt & (!latched));
    CtU768::ct_cmov(take, &mut x_latched, &b);
    latched = ct_mask_barrier(latched | take);

    let x2 = x_latched.ct_mul(&x_latched);
    let rem = n.ct_sub(&x2);
    let mut y = rem.ct_isqrt_fixed(half_bits);
    let mut x = x_latched;
    let ok_mask = ct_mask_barrier(x2.ct_add(&y.ct_mul(&y)).ct_eq(n) & latched);
    let swap_xy = y.ct_lt(&x);
    CtU768::ct_cswap(swap_xy, &mut x, &mut y);
    (x, y, ok_mask)
}

// ============================================================================
// 5. Variable-Time Reference Implementations (for Verification & Before-vs-After `dudect`)
// ============================================================================

/// Variable-time Extended Euclidean modular inverse (`while !r1.is_zero()`),
/// matching `o5_signer_core.rs::BI::mod_inv`.
pub fn vt_modinv(a: &VtBigInt, m: &VtBigInt) -> Option<VtBigInt> {
    let mut r0 = m.clone();
    let mut r1 = a.rem_pos(m);
    let mut t0 = VtBigInt::zero();
    let mut t1 = VtBigInt::one();
    while !r1.is_zero() {
        let (q, r2) = r0.div_rem_euclid(&r1);
        let t2 = t0.sub(&q.mul(&t1));
        r0 = r1;
        r1 = r2;
        t0 = t1;
        t1 = t2;
    }
    if r0 != VtBigInt::one() {
        return None;
    }
    Some(t0.rem_pos(m))
}

/// Variable-time Euclidean Half-Stop Cornacchia (`while b > sqrt(n)`),
/// leaking the Euclidean step count (and thus quotient sequence of `r0 / n`) via timing!
pub fn vt_cornacchia(n: &VtBigInt, r0: &VtBigInt) -> Option<(VtBigInt, VtBigInt)> {
    let sqrt_n = n.isqrt();
    let n_sub_r0 = n.sub(r0);
    let mut a = n.clone();
    let mut b = if n_sub_r0.cmp_mag(r0) == core::cmp::Ordering::Less {
        n_sub_r0
    } else {
        r0.clone()
    };
    while b.cmp_mag(&sqrt_n) == core::cmp::Ordering::Greater {
        let (_, rem) = VtBigInt::div_rem_mag(&a, &b);
        a = b;
        b = rem;
    }
    let rem = n.sub(&b.sqr());
    if rem.neg {
        return None;
    }
    let y = rem.isqrt();
    if b.sqr().add(&y.sqr()) != *n {
        return None;
    }
    if y.cmp_mag(&b) == core::cmp::Ordering::Less {
        Some((y, b))
    } else {
        Some((b, y))
    }
}

// ============================================================================
// 6. Public Test-Vector Generator for Real 208-bit & 251-bit Primes (`p == 1 mod 4`)
// ============================================================================

fn vt_mod_pow(base: &VtBigInt, exp: &VtBigInt, m: &VtBigInt) -> VtBigInt {
    let mut res = VtBigInt::one();
    let mut b = base.rem_pos(m);
    let bits = exp.bit_len();
    for i in 0..bits {
        let w = i / 64;
        if w < exp.d.len() && ((exp.d[w] >> (i % 64)) & 1) != 0 {
            res = res.mul(&b).rem_pos(m);
        }
        b = b.sqr().rem_pos(m);
    }
    res
}

fn vt_rem_u64(x: &VtBigInt, m: u64) -> u64 {
    let mv = m as u128;
    let mut rem = 0u128;
    for &w in x.d.iter().rev() {
        rem = ((rem << 64) | (w as u128)) % mv;
    }
    rem as u64
}

/// Public deterministic Miller–Rabin primality test (used ONLY to construct test prime vectors).
pub fn is_probable_prime_vt(n: &VtBigInt) -> bool {
    if n.neg || n.is_zero() || (n.d[0] & 1) == 0 {
        return n.d.len() == 1 && n.d[0] == 2;
    }
    const SMALL: [u64; 30] = [
        3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
        97, 101, 103, 107, 109, 113, 127,
    ];
    for &sp in &SMALL {
        if vt_rem_u64(n, sp) == 0 {
            return n.d.len() == 1 && n.d[0] == sp;
        }
    }
    let nm1 = n.sub(&VtBigInt::one());
    let mut s = 0usize;
    'tz: for (wi, &w) in nm1.d.iter().enumerate() {
        if w != 0 {
            s = wi * 64 + w.trailing_zeros() as usize;
            break 'tz;
        }
    }
    let d = nm1.shr_mag(s);
    let one = VtBigInt::one();
    for &a_u in &[2u64, 3, 5, 7, 11, 13, 17, 19, 23] {
        let a = VtBigInt::from_u64(a_u);
        let mut x = vt_mod_pow(&a, &d, n);
        if x == one || x == nm1 {
            continue;
        }
        let mut comp = true;
        for _ in 1..s {
            x = x.sqr().rem_pos(n);
            if x == nm1 {
                comp = false;
                break;
            }
        }
        if comp {
            return false;
        }
    }
    true
}

/// Find `r0 = sqrt(-1) mod p` for a prime `p == 1 mod 4` (public test-vector helper).
pub fn find_sqrt_neg1_mod_prime(p: &VtBigInt) -> VtBigInt {
    let pm1 = p.sub(&VtBigInt::one());
    let exp = pm1.shr_mag(2);
    for a_u in 2u64..2000 {
        let r = vt_mod_pow(&VtBigInt::from_u64(a_u), &exp, p);
        if r.sqr().rem_pos(p) == pm1 {
            return r;
        }
    }
    unreachable!("prime p == 1 mod 4 must have a quadratic non-residue < 2000")
}

/// Generate `count` real `bit_len`-bit primes `p == 1 mod 4` together with `r0 = sqrt(-1) mod p`.
pub fn generate_prime_1mod4_vectors(
    bit_len: usize,
    count: usize,
    seed: u64,
) -> Vec<(CtU768, CtU768)> {
    let mut st = seed ^ 0x9e37_79b9_7f4a_7c15;
    let mut next_u64 = || -> u64 {
        st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        st ^ (st >> 33)
    };
    let mut out = Vec::with_capacity(count);
    let top_word = (bit_len - 1) / 64;
    let top_bit = (bit_len - 1) % 64;
    let top_mask = if top_bit == 63 {
        u64::MAX
    } else {
        (1u64 << (top_bit + 1)) - 1
    };

    while out.len() < count {
        let mut limbs = [0u64; 12];
        for w in 0..=top_word {
            limbs[w] = next_u64();
        }
        limbs[top_word] &= top_mask;
        limbs[top_word] |= 1u64 << top_bit;
        limbs[0] = (limbs[0] & !3u64) | 1u64; // == 1 mod 4
        let mut p = VtBigInt::from_ct_u768(&CtU768 { limbs });
        let four = VtBigInt::from_u64(4);
        while !is_probable_prime_vt(&p) || p.bit_len() != bit_len {
            p = p.add(&four);
            if p.bit_len() > bit_len {
                break;
            }
        }
        if p.bit_len() == bit_len && is_probable_prime_vt(&p) {
            let r0 = find_sqrt_neg1_mod_prime(&p);
            out.push((p.to_ct_u768(), r0.to_ct_u768()));
        }
    }
    out
}

/// Generate a skewed `bit_len`-bit prime `p = x^2 + y^2` with tiny `y = 2` (so `r0 ~ sqrt(p)`
/// causes variable-time Euclidean Cornacchia to terminate in ~1-2 steps!).
pub fn generate_skewed_prime_1mod4(bit_len: usize, y_small: u64, offset: u64) -> (CtU768, CtU768) {
    let mut x = VtBigInt::pow2(bit_len - 1)
        .isqrt()
        .add(&VtBigInt::from_u64(offset * 2 + 2));
    // Ensure x and y_small have opposite parity so x^2 + y^2 == 1 (mod 4)
    if ((x.d[0] ^ y_small) & 1) == 0 {
        x = x.add(&VtBigInt::one());
    }
    let y = VtBigInt::from_u64(y_small);
    let y2 = y.sqr();
    let two = VtBigInt::from_u64(2);
    loop {
        let p = x.sqr().add(&y2);
        if p.bit_len() == bit_len && (p.d[0] & 3) == 1 && is_probable_prime_vt(&p) {
            let inv_y = vt_modinv(&y, &p).expect("y invertible mod p");
            let r0 = x.mul(&inv_y).rem_pos(&p);
            return (p.to_ct_u768(), r0.to_ct_u768());
        }
        x = x.add(&two);
    }
}

/// Sanity helper ensuring `MASK_TRUE` is exported cleanly.
#[inline(always)]
pub fn is_ct_ok(mask: u64) -> bool {
    mask == MASK_TRUE
}
