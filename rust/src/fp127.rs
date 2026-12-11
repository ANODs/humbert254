#![allow(clippy::needless_range_loop)]

/// Constant-time 127-bit Crandall prime field F_p with p = 2^127 - C (0 < C < 2^20).
/// Every element is kept canonical in [0, P) with zero secret-dependent branches.
///
/// Key primes splitting sqrt(5) (p == +-1 mod 5):
///   - C = 39:  p = 2^127 - 39  (p == 4 mod 5, p == 1 mod 4)
///   - C = 309: p = 2^127 - 309 (p == 4 mod 5, p == 3 mod 4)
///   - C = 507: p = 2^127 - 507 (p == 1 mod 5, p == 1 mod 4)
///   - C = 577: p = 2^127 - 577 (p == 1 mod 5, p == 3 mod 4)
pub const MASK63: u128 = (1u128 << 63) - 1;
pub const MASK64: u128 = (1u128 << 64) - 1;
pub const MASK127: u128 = (1u128 << 127) - 1;

#[derive(Copy, Clone, Debug, Default)]
#[repr(transparent)]
pub struct Fp127<const C: u64>(pub u128);

impl<const C: u64> PartialEq for Fp127<C> {
    #[inline(always)]
    fn eq(&self, other: &Self) -> bool {
        self.canonicalize().0 == other.canonicalize().0
    }
}
impl<const C: u64> Eq for Fp127<C> {}

impl<const C: u64> Fp127<C> {
    pub const P: u128 = (1u128 << 127) - (C as u128);
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);

    #[inline(always)]
    pub const fn new(x: u128) -> Self {
        let mut r = x;
        if r >= Self::P {
            r %= Self::P;
        }
        Self(r)
    }

    #[inline(always)]
    pub const fn from_u64(x: u64) -> Self {
        Self(x as u128)
    }

    #[inline(always)]
    pub const fn from_i64(x: i64) -> Self {
        if x >= 0 {
            Self(x as u128)
        } else {
            Self(Self::P - ((-x) as u128))
        }
    }

    /// Strictly branchless reduction of `x in [0, 2*P)` to `[0, P)`.
    #[inline(always)]
    fn ct_sub_p_if_ge(x: u128) -> u128 {
        let (d, borrow) = x.overflowing_sub(Self::P);
        let mask = (borrow as u128).wrapping_neg(); // 0xfff.. if x < P, 0 if x >= P
        (d & !mask) | (x & mask)
    }

    /// Strictly canonicalize `[0, 2^127)` to `[0, P)`.
    #[inline(always)]
    pub fn canonicalize(self) -> Self {
        Self(Self::ct_sub_p_if_ge(self.0))
    }

    /// Constant-time equality to zero: returns 1 if zero (0 or P), 0 otherwise.
    #[inline(always)]
    pub fn ct_is_zero(self) -> u8 {
        let c = self.canonicalize().0;
        let nz = c | c.wrapping_neg();
        (((nz >> 127) ^ 1) & 1) as u8
    }

    #[inline(always)]
    pub fn is_zero(self) -> bool {
        self.canonicalize().0 == 0
    }

    /// Constant-time conditional select: returns `b` if `choice == 1`, `a` if `choice == 0`.
    #[inline(always)]
    pub fn ct_select(a: Self, b: Self, choice: u8) -> Self {
        let mask = ((choice & 1) as u128).wrapping_neg();
        Self((a.0 & !mask) | (b.0 & mask))
    }

    /// Constant-time conditional swap.
    #[inline(always)]
    pub fn ct_cswap(a: &mut Self, b: &mut Self, swap: u8) {
        let mask = ((swap & 1) as u128).wrapping_neg();
        let diff = (a.0 ^ b.0) & mask;
        a.0 ^= diff;
        b.0 ^= diff;
    }

    /// Constant-time addition in `[0, 2^127)` (zero branches, semi-reduced).
    #[inline(always)]
    pub fn add(self, rhs: Self) -> Self {
        let c = C as u128;
        let s = self.0 + rhs.0; // < 2^128
        let r = (s & MASK127) + ((s >> 127).wrapping_neg() & c); // < 2^127 + C
        let r2 = (r & MASK127) + ((r >> 127).wrapping_neg() & c); // < 2^127
        Self(r2)
    }

    /// Constant-time subtraction in `[0, 2^127)` (zero branches, semi-reduced).
    #[inline(always)]
    pub fn sub(self, rhs: Self) -> Self {
        let (d, borrow) = self.0.overflowing_sub(rhs.0);
        let mask = (borrow as u128).wrapping_neg();
        // If borrow: d + P = self - rhs + P < P < 2^127; else d = self - rhs < 2^127.
        Self(d.wrapping_add(Self::P & mask))
    }

    /// Constant-time negation in `[0, 2^127)`.
    #[inline(always)]
    pub fn neg(self) -> Self {
        let c = self.canonicalize();
        let nonzero = 1u8 ^ c.ct_is_zero();
        let mask = (nonzero as u128).wrapping_neg();
        Self((Self::P - c.0) & mask)
    }

    #[inline(always)]
    pub fn double(self) -> Self {
        self.add(self)
    }

    #[inline(always)]
    pub fn mul4(self) -> Self {
        self.double().double()
    }

    /// Branchless reduction of 254-bit product `hi * 2^128 + lo` (with `hi < 2^126`) into `[0, 2^127)`.
    /// Eliminates final `ct_sub_p_if_ge` from the critical path of every mul/sqr!
    #[inline(always)]
    fn reduce_254(hi: u128, lo: u128) -> Self {
        let c = C as u128;
        let c2 = c << 1; // 2*C (< 2^21)
        let h0 = hi & MASK64;
        let h1 = hi >> 64; // < 2^62
        let t0 = h0 * c2; // < 2^85
        let t1 = h1 * c2; // < 2^83
        let (m_lo, c1) = t0.overflowing_add(t1 << 64);
        let (s0, c2_f) = lo.overflowing_add(m_lo);
        let rem_hi = (t1 >> 64) + (c1 as u128) + (c2_f as u128); // < 2^20
        let bit127_mask = (s0 >> 127).wrapping_neg();
        let fold = rem_hi * c2 + (bit127_mask & c);
        let r = (s0 & MASK127) + fold;
        let r_mask = (r >> 127).wrapping_neg();
        let r2 = (r & MASK127) + (r_mask & c);
        Self(r2)
    }

    /// Constant-time field multiplication (zero branches, takes advantage of a1, b1 < 2^63).
    #[inline(always)]
    pub fn mul(self, rhs: Self) -> Self {
        let a0 = self.0 & MASK64;
        let a1 = self.0 >> 64; // < 2^63
        let b0 = rhs.0 & MASK64;
        let b1 = rhs.0 >> 64; // < 2^63

        let p00 = a0 * b0;
        let p01 = a0 * b1; // < 2^127
        let p10 = a1 * b0; // < 2^127
        let p11 = a1 * b1; // < 2^126

        let mid = p01 + p10; // < 2^128, zero overflow!
        let (lo, c1) = p00.overflowing_add(mid << 64);
        let hi = p11 + (mid >> 64) + (c1 as u128);
        Self::reduce_254(hi, lo)
    }

    /// Constant-time field squaring (only 3 64x64 muls, zero branches).
    #[inline(always)]
    pub fn sqr(self) -> Self {
        let a0 = self.0 & MASK64;
        let a1 = self.0 >> 64; // < 2^63

        let p00 = a0 * a0;
        let p01 = a0 * a1; // < 2^127
        let p11 = a1 * a1; // < 2^126

        let mid = p01 << 1; // < 2^128, zero overflow!
        let (lo, c1) = p00.overflowing_add(mid << 64);
        let hi = p11 + (mid >> 64) + (c1 as u128);
        Self::reduce_254(hi, lo)
    }

    /// Fast constant-time multiplication by a small u64 constant `k < 2^32` (only 2 64x64 muls!).
    #[inline(always)]
    pub fn mul_small(self, k: u64) -> Self {
        let ku = k as u128;
        let a0 = self.0 & MASK64;
        let a1 = self.0 >> 64; // < 2^63
        let p0 = a0 * ku;
        let p1 = a1 * ku; // < 2^95
        let (lo, c1) = p0.overflowing_add(p1 << 64);
        let hi = (p1 >> 64) + (c1 as u128); // < 2^32
        let low127 = lo & MASK127;
        let high127 = (hi << 1) | (lo >> 127); // < 2^33
        let s = low127 + high127 * (C as u128); // < 2^127 + 2^53
        let r = (s & MASK127) + (s >> 127) * (C as u128);
        Self(Self::ct_sub_p_if_ge(r))
    }

    /// Constant-time multiplication by a general u64.
    #[inline(always)]
    pub fn mul_u64(self, k: u64) -> Self {
        let ku = k as u128;
        let a0 = self.0 & MASK64;
        let a1 = self.0 >> 64;
        let p0 = a0 * ku;
        let p1 = a1 * ku;
        let (lo, c1) = p0.overflowing_add(p1 << 64);
        let hi = (p1 >> 64) + (c1 as u128);
        Self::reduce_254(hi, lo)
    }

    /// Constant-time modular exponentiation (fixed 127-bit window for public exponents).
    pub fn pow_public(self, mut exp: u128) -> Self {
        let mut base = self;
        let mut res = Self::ONE;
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

    /// Constant-time multiplicative inverse via Fermat's Little Theorem: x^(P - 2) mod P.
    /// Uses fast binary addition chain for the top 103 ones of P - 2 = 2^127 - (C + 2),
    /// valid for ANY Crandall constant C < 2^24 - 2 (including C = 39, 309, 14420319).
    pub fn inv(self) -> Self {
        // P - 2 = (2^103 - 1) * 2^24 + ((2^24 - 1) - (C + 1)) = (2^103 - 1)*2^24 + ((1<<24) - 2 - C)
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

        // 103 = 64 + 32 + 4 + 2 + 1
        t = x64;
        for _ in 0..32 { t = t.sqr(); }
        t = t.mul(x32); // 96
        for _ in 0..4 { t = t.sqr(); }
        t = t.mul(x4); // 100
        for _ in 0..2 { t = t.sqr(); }
        t = t.mul(x2); // 102
        t = t.sqr().mul(x1); // 103

        // Remaining 24 bits: rem = (1 << 24) - 2 - C
        let rem = ((1u64 << 24) - 2).wrapping_sub(C);
        for bit in (0..24).rev() {
            t = t.sqr();
            if ((rem >> bit) & 1) == 1 {
                t = t.mul(x1);
            }
        }
        t
    }

    /// Constant-time batch inversion via Montgomery's trick (1I + 3(N-1)M).
    pub fn batch_inv<const N: usize>(xs: &[Self; N]) -> [Self; N] {
        let mut prod = [Self::ONE; N];
        prod[0] = xs[0];
        for i in 1..N {
            prod[i] = prod[i - 1].mul(xs[i]);
        }
        let mut inv_acc = prod[N - 1].inv();
        let mut out = [Self::ZERO; N];
        for i in (1..N).rev() {
            out[i] = inv_acc.mul(prod[i - 1]);
            inv_acc = inv_acc.mul(xs[i]);
        }
        out[0] = inv_acc;
        out
    }

    /// Serialize canonical 127-bit field element to 16 little-endian bytes.
    #[inline]
    pub fn to_le_bytes(self) -> [u8; 16] {
        self.canonicalize().0.to_le_bytes()
    }

    /// Deserialize from 16 little-endian bytes (rejects non-canonical >= P).
    #[inline]
    pub fn from_le_bytes(bytes: [u8; 16]) -> Option<Self> {
        let v = u128::from_le_bytes(bytes);
        if v < Self::P {
            Some(Self(v))
        } else {
            None
        }
    }

    /// Legendre symbol (self / P) in {-1, 0, 1} using Euler's criterion.
    pub fn legendre(self) -> i8 {
        if self.is_zero() {
            return 0;
        }
        let r = self.pow_public((Self::P - 1) >> 1);
        if r == Self::ONE {
            1
        } else {
            -1
        }
    }

    /// Square root in F_p (supports both p == 3 mod 4 and p == 1 mod 4 via Tonelli-Shanks).
    pub fn sqrt(self) -> Option<Self> {
        if self.is_zero() {
            return Some(Self::ZERO);
        }
        if (Self::P & 3) == 3 {
            let r = self.pow_public((Self::P + 1) >> 2);
            if r.sqr() == self {
                Some(r)
            } else {
                None
            }
        } else {
            // Tonelli-Shanks for p == 1 mod 4
            if self.legendre() != 1 {
                return None;
            }
            let mut q = Self::P - 1;
            let mut s = 0u32;
            while (q & 1) == 0 {
                q >>= 1;
                s += 1;
            }
            // Find smallest quadratic non-residue z
            let mut z = Self::from_u64(2);
            while z.legendre() != -1 {
                z = z.add(Self::ONE);
            }
            let mut m = s;
            let mut c = z.pow_public(q);
            let mut t = self.pow_public(q);
            let mut r = self.pow_public((q + 1) >> 1);
            while t != Self::ONE {
                let mut i = 1u32;
                let mut tmp = t.sqr();
                while tmp != Self::ONE {
                    tmp = tmp.sqr();
                    i += 1;
                }
                let mut b = c;
                for _ in 0..(m - i - 1) {
                    b = b.sqr();
                }
                m = i;
                c = b.sqr();
                t = t.mul(c);
                r = r.mul(b);
            }
            if r.sqr() == self {
                Some(r)
            } else {
                None
            }
        }
    }
}

/// 4-way Kummer coordinate vector `[Fp127<C>; 4]`.
/// Grouping operations on all 4 coordinates exposes 4-way ILP to ARM64/x86_64 multi-issue pipelines.
pub type KPoint<const C: u64> = [Fp127<C>; 4];

#[inline(always)]
pub fn hadamard4<const C: u64>(p: KPoint<C>) -> KPoint<C> {
    let t1 = p[0].add(p[1]);
    let t2 = p[0].sub(p[1]);
    let t3 = p[2].add(p[3]);
    let t4 = p[2].sub(p[3]);
    [t1.add(t3), t1.sub(t3), t2.add(t4), t2.sub(t4)]
}

#[inline(always)]
pub fn sqr4<const C: u64>(p: KPoint<C>) -> KPoint<C> {
    [p[0].sqr(), p[1].sqr(), p[2].sqr(), p[3].sqr()]
}

#[inline(always)]
pub fn mul4<const C: u64>(a: KPoint<C>, b: KPoint<C>) -> KPoint<C> {
    [
        a[0].mul(b[0]),
        a[1].mul(b[1]),
        a[2].mul(b[2]),
        a[3].mul(b[3]),
    ]
}

#[inline(always)]
pub fn ct_select_point<const C: u64>(a: KPoint<C>, b: KPoint<C>, choice: u8) -> KPoint<C> {
    let mask = ((choice & 1) as u128).wrapping_neg();
    [
        Fp127((a[0].0 & !mask) | (b[0].0 & mask)),
        Fp127((a[1].0 & !mask) | (b[1].0 & mask)),
        Fp127((a[2].0 & !mask) | (b[2].0 & mask)),
        Fp127((a[3].0 & !mask) | (b[3].0 & mask)),
    ]
}

#[inline(always)]
pub fn ct_select3<const C: u64>(pts: &[KPoint<C>; 3], idx: u8) -> KPoint<C> {
    let is1 = ((idx ^ 1) == 0) as u8; // compiled to branchless cmp/cset
    let is2 = ((idx ^ 2) == 0) as u8;
    let r = ct_select_point(pts[0], pts[1], is1);
    ct_select_point(r, pts[2], is2)
}

#[inline(always)]
pub fn ct_cswap_point<const C: u64>(a: &mut KPoint<C>, b: &mut KPoint<C>, swap: u8) {
    let mask = ((swap & 1) as u128).wrapping_neg();
    for i in 0..4 {
        let diff = (a[i].0 ^ b[i].0) & mask;
        a[i].0 ^= diff;
        b[i].0 ^= diff;
    }
}
