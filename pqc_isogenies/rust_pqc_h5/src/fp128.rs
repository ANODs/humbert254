/// Fast 128-bit prime field F_p with Crandall prime p = 2^128 - 1305 (p == 1 mod 5, p == 3 mod 4).
pub const C_CRANDALL: u128 = 1305;
pub const P128: u128 = u128::MAX - (C_CRANDALL - 1);
const MASK64: u128 = 0xffff_ffff_ffff_ffff;

#[derive(Copy, Clone, Debug, PartialEq, Eq, Default)]
pub struct Fp(pub u128);

impl Fp {
    pub const ZERO: Fp = Fp(0);
    pub const ONE: Fp = Fp(1);

    #[inline(always)]
    pub const fn new(x: u128) -> Self {
        if x >= P128 {
            Fp(x - P128)
        } else {
            Fp(x)
        }
    }

    #[inline(always)]
    pub const fn from_i64(x: i64) -> Self {
        if x >= 0 {
            Fp(x as u128)
        } else {
            Fp(P128 - ((-x) as u128))
        }
    }

    #[inline(always)]
    pub fn is_zero(self) -> bool {
        self.0 == 0
    }

    #[inline(always)]
    pub fn add(self, rhs: Fp) -> Fp {
        let (s, c) = self.0.overflowing_add(rhs.0);
        if c {
            // a + b = 2^128 + s <= 2*(P - 1) => s <= P - C - 2 => s + C <= P - 2 < P
            Fp(s.wrapping_add(C_CRANDALL))
        } else if s >= P128 {
            Fp(s - P128)
        } else {
            Fp(s)
        }
    }

    #[inline(always)]
    pub fn sub(self, rhs: Fp) -> Fp {
        let (d, b) = self.0.overflowing_sub(rhs.0);
        if b {
            // d + P = d + 2^128 - C == d.wrapping_sub(C)
            Fp(d.wrapping_sub(C_CRANDALL))
        } else {
            Fp(d)
        }
    }

    #[inline(always)]
    pub fn neg(self) -> Fp {
        if self.0 == 0 {
            Fp(0)
        } else {
            Fp(P128 - self.0)
        }
    }

    #[inline(always)]
    pub fn double(self) -> Fp {
        self.add(self)
    }

    #[inline(always)]
    pub fn mul4(self) -> Fp {
        self.double().double()
    }

    #[inline(always)]
    fn reduce_hi_lo(hi: u128, lo: u128) -> Fp {
        let h0 = hi & MASK64;
        let h1 = hi >> 64;
        let t0 = h0 * C_CRANDALL;
        let t1 = h1 * C_CRANDALL;
        let (m_lo, c1) = t0.overflowing_add(t1 << 64);
        let m_hi = (t1 >> 64) + (c1 as u128);
        let (s0, c2) = lo.overflowing_add(m_lo);
        let rem_hi = m_hi + (c2 as u128);
        let fold = rem_hi * C_CRANDALL;
        let (mut s1, c3) = s0.overflowing_add(fold);
        if c3 {
            s1 += C_CRANDALL;
        }
        if s1 >= P128 {
            s1 -= P128;
        }
        Fp(s1)
    }

    #[inline(always)]
    pub fn mul(self, rhs: Fp) -> Fp {
        let a0 = self.0 & MASK64;
        let a1 = self.0 >> 64;
        let b0 = rhs.0 & MASK64;
        let b1 = rhs.0 >> 64;

        let p00 = a0 * b0;
        let p01 = a0 * b1;
        let p10 = a1 * b0;
        let p11 = a1 * b1;

        let mid = (p00 >> 64) + (p01 & MASK64) + (p10 & MASK64);
        let lo = (p00 & MASK64) | (mid << 64);
        let hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);

        Self::reduce_hi_lo(hi, lo)
    }

    #[inline(always)]
    pub fn sqr(self) -> Fp {
        let a0 = self.0 & MASK64;
        let a1 = self.0 >> 64;

        let p00 = a0 * a0;
        let p01 = a0 * a1;
        let p11 = a1 * a1;

        let mid = (p00 >> 64) + ((p01 & MASK64) << 1);
        let lo = (p00 & MASK64) | (mid << 64);
        let hi = p11 + ((p01 >> 64) << 1) + (mid >> 64);

        Self::reduce_hi_lo(hi, lo)
    }

    #[inline(always)]
    pub fn mul_u64(self, k: u64) -> Fp {
        let a0 = self.0 & MASK64;
        let a1 = self.0 >> 64;
        let ku = k as u128;
        let p0 = a0 * ku;
        let p1 = a1 * ku;
        let mid = (p0 >> 64) + (p1 & MASK64);
        let lo = (p0 & MASK64) | (mid << 64);
        let hi = (p1 >> 64) + (mid >> 64);
        Self::reduce_hi_lo(hi, lo)
    }

    /// Modular exponentiation x^e mod p
    pub fn pow(self, mut exp: u128) -> Fp {
        let mut base = self;
        let mut res = Fp::ONE;
        while exp > 0 {
            if exp & 1 == 1 {
                res = res.mul(base);
            }
            exp >>= 1;
            if exp > 0 {
                base = base.sqr();
            }
        }
        res
    }

    /// Multiplicative inverse using Fermat's little theorem x^(p-2) mod p
    /// (constant-time, ~127S + ~18M via addition chain for p - 2 = 2^128 - 1307).
    pub fn inv(self) -> Fp {
        debug_assert!(!self.is_zero());
        // p - 2 = (2^128 - 1) - 1306 = (2^117 - 1) * 2^11 + (2^11 - 1 - 1306)
        // Compute x^(2^117 - 1) via fast binary addition chain:
        let x1 = self;
        let x2 = x1.sqr().mul(x1); // 2^2 - 1
        let mut t = x2;
        for _ in 0..2 { t = t.sqr(); }
        let x4 = t.mul(x2); // 2^4 - 1
        t = x4;
        for _ in 0..4 { t = t.sqr(); }
        let x8 = t.mul(x4); // 2^8 - 1
        t = x8;
        for _ in 0..8 { t = t.sqr(); }
        let x16 = t.mul(x8); // 2^16 - 1
        t = x16;
        for _ in 0..16 { t = t.sqr(); }
        let x32 = t.mul(x16); // 2^32 - 1
        t = x32;
        for _ in 0..32 { t = t.sqr(); }
        let x64 = t.mul(x32); // 2^64 - 1

        // 117 = 64 + 32 + 16 + 4 + 1
        t = x64;
        for _ in 0..32 { t = t.sqr(); }
        t = t.mul(x32); // 96
        for _ in 0..16 { t = t.sqr(); }
        t = t.mul(x16); // 112
        for _ in 0..4 { t = t.sqr(); }
        t = t.mul(x4); // 116
        t = t.sqr().mul(x1); // 117

        // Remaining 11 bits: (2^11 - 1) - 1306 = 2047 - 1306 = 741 = 0b010_1110_0101
        let rem: u32 = 741;
        for bit in (0..11).rev() {
            t = t.sqr();
            if (rem >> bit) & 1 == 1 {
                t = t.mul(x1);
            }
        }
        t
    }

    /// Montgomery's trick batch inverse for N elements (1I + 3(N-1)M)
    pub fn batch_inv<const N: usize>(xs: &[Fp; N]) -> [Fp; N] {
        let mut prod = [Fp::ONE; N];
        prod[0] = xs[0];
        for i in 1..N {
            prod[i] = prod[i - 1].mul(xs[i]);
        }
        let mut inv_acc = prod[N - 1].inv();
        let mut out = [Fp::ZERO; N];
        for i in (1..N).rev() {
            out[i] = inv_acc.mul(prod[i - 1]);
            inv_acc = inv_acc.mul(xs[i]);
        }
        out[0] = inv_acc;
        out
    }
}

/// Simple 256-bit unsigned integer [lo, hi] for exact Babai / GLV lattice decomposition!
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct U256 {
    pub hi: u128,
    pub lo: u128,
}

impl U256 {
    pub const ZERO: U256 = U256 { hi: 0, lo: 0 };

    pub fn from_u128(x: u128) -> Self {
        U256 { hi: 0, lo: x }
    }

    pub fn add(self, rhs: U256) -> (U256, bool) {
        let (lo, c1) = self.lo.overflowing_add(rhs.lo);
        let (hi1, c2) = self.hi.overflowing_add(rhs.hi);
        let (hi, c3) = hi1.overflowing_add(c1 as u128);
        (U256 { hi, lo }, c2 || c3)
    }

    pub fn sub(self, rhs: U256) -> (U256, bool) {
        let (lo, b1) = self.lo.overflowing_sub(rhs.lo);
        let (hi1, b2) = self.hi.overflowing_sub(rhs.hi);
        let (hi, b3) = hi1.overflowing_sub(b1 as u128);
        (U256 { hi, lo }, b2 || b3)
    }

    pub fn mul_u128(self, k: u128) -> (U256, u128) {
        // Returns (low 256 bits, high 128 bits) of self * k
        let (hi0, lo0) = mul_u128_wide(self.lo, k);
        let (hi1, lo1) = mul_u128_wide(self.hi, k);
        let (mid, c) = lo1.overflowing_add(hi0);
        (U256 { hi: mid, lo: lo0 }, hi1 + (c as u128))
    }

    /// Exact (self * k) >> 256 rounded to nearest integer (for Babai GLV decomposition!)
    /// Given precomputed c = round(2^256 * v / N) (fits in u128 or U256), compute round(k * c / 2^256).
    pub fn mul_hi_round(a: U256, b: U256) -> U256 {
        // Full 512-bit product a * b = [w0, w1, w2, w3] (each u128), return [w2, w3] + bit(w1 >> 127)
        let (p00_h, p00_l) = mul_u128_wide(a.lo, b.lo);
        let (p01_h, p01_l) = mul_u128_wide(a.lo, b.hi);
        let (p10_h, p10_l) = mul_u128_wide(a.hi, b.lo);
        let (p11_h, p11_l) = mul_u128_wide(a.hi, b.hi);

        let _w0 = p00_l;
        let (s1a, c1a) = p00_h.overflowing_add(p01_l);
        let (w1, c1b) = s1a.overflowing_add(p10_l);
        let carry1 = (c1a as u128) + (c1b as u128);

        let (s2a, c2a) = p01_h.overflowing_add(p10_h);
        let (s2b, c2b) = s2a.overflowing_add(p11_l);
        let (w2, c2c) = s2b.overflowing_add(carry1);
        let carry2 = (c2a as u128) + (c2b as u128) + (c2c as u128);

        let w3 = p11_h.wrapping_add(carry2);
        let round_bit = w1 >> 127;
        let (lo, c) = w2.overflowing_add(round_bit);
        let hi = w3.wrapping_add(c as u128);
        U256 { hi, lo }
    }

    pub fn bit(self, idx: usize) -> u8 {
        if idx < 128 {
            ((self.lo >> idx) & 1) as u8
        } else {
            ((self.hi >> (idx - 128)) & 1) as u8
        }
    }

    pub fn bit_len(self) -> usize {
        if self.hi != 0 {
            256 - self.hi.leading_zeros() as usize
        } else {
            128 - self.lo.leading_zeros() as usize
        }
    }
}

#[inline(always)]
pub fn mul_u128_wide(a: u128, b: u128) -> (u128, u128) {
    let a0 = a & MASK64;
    let a1 = a >> 64;
    let b0 = b & MASK64;
    let b1 = b >> 64;
    let p00 = a0 * b0;
    let p01 = a0 * b1;
    let p10 = a1 * b0;
    let p11 = a1 * b1;
    let mid = (p00 >> 64) + (p01 & MASK64) + (p10 & MASK64);
    let lo = (p00 & MASK64) | (mid << 64);
    let hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
    (hi, lo)
}

/// Signed 129-bit-ish integer (sign + u128 magnitude) for GLV half-scalars (k0, k1).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Signed128 {
    pub neg: bool,
    pub mag: u128,
}

impl Signed128 {
    pub fn from_i128(x: i128) -> Self {
        if x < 0 {
            Signed128 { neg: true, mag: x.unsigned_abs() }
        } else {
            Signed128 { neg: false, mag: x as u128 }
        }
    }

    pub fn add_signed(a: (bool, U256), b: (bool, U256)) -> (bool, U256) {
        if a.0 == b.0 {
            let (s, _) = a.1.add(b.1);
            (a.0, s)
        } else if a.1 >= b.1 {
            let (d, _) = a.1.sub(b.1);
            (a.0, d)
        } else {
            let (d, _) = b.1.sub(a.1);
            (b.0, d)
        }
    }
}

/// Precomputed 2D GLV lattice basis for k0 + k1 * lambda == k (mod N)
/// with short basis vectors v1 = (a1, b1), v2 = (a2, b2) where a1*b2 - b1*a2 = +/- N.
pub struct GlvBasis {
    pub n: U256,
    pub a1: Signed128,
    pub b1: Signed128,
    pub a2: Signed128,
    pub b2: Signed128,
    /// c1 = round(2^256 * |b2| / N), sign_c1 = sign(b2 / det)
    pub c1: U256,
    pub c1_neg: bool,
    /// c2 = round(2^256 * |-b1| / N), sign_c2 = sign(-b1 / det)
    pub c2: U256,
    pub c2_neg: bool,
}

impl GlvBasis {
    /// Babai rounding: decompose 256-bit k into (k0, k1) with k0 + k1*lam == k (mod N)
    /// and |k0|, |k1| < 2^128.
    #[inline]
    pub fn decompose(&self, k: U256) -> (Signed128, Signed128) {
        // q1 = round(k * c1 / 2^256), q2 = round(k * c2 / 2^256)
        let q1_mag = U256::mul_hi_round(k, self.c1);
        let q2_mag = U256::mul_hi_round(k, self.c2);

        // k0 = k - q1*a1 - q2*a2
        // k1 =   - q1*b1 - q2*b2
        let (p1a_lo, _) = q1_mag.mul_u128(self.a1.mag);
        let p1a = (self.c1_neg ^ self.a1.neg, p1a_lo);
        let (p2a_lo, _) = q2_mag.mul_u128(self.a2.mag);
        let p2a = (self.c2_neg ^ self.a2.neg, p2a_lo);

        let sum_a = Signed128::add_signed(p1a, p2a);
        let k0_full = Signed128::add_signed((false, k), (!sum_a.0, sum_a.1));

        let (p1b_lo, _) = q1_mag.mul_u128(self.b1.mag);
        let p1b = (self.c1_neg ^ self.b1.neg, p1b_lo);
        let (p2b_lo, _) = q2_mag.mul_u128(self.b2.mag);
        let p2b = (self.c2_neg ^ self.b2.neg, p2b_lo);
        let sum_b = Signed128::add_signed(p1b, p2b);
        let k1_full = (!sum_b.0, sum_b.1);

        debug_assert!(k0_full.1.hi == 0 && k1_full.1.hi == 0);
        (
            Signed128 { neg: k0_full.0 && k0_full.1.lo != 0, mag: k0_full.1.lo },
            Signed128 { neg: k1_full.0 && k1_full.1.lo != 0, mag: k1_full.1.lo },
        )
    }
}
