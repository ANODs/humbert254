/// Constant-time 256-bit scalar & 2D GLV Babai lattice decomposition (no_std, zero dependencies).
use crate::fp127::MASK64;

#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Default)]
pub struct U256 {
    pub hi: u128,
    pub lo: u128,
}

impl U256 {
    pub const ZERO: Self = Self { hi: 0, lo: 0 };
    pub const ONE: Self = Self { hi: 0, lo: 1 };

    #[inline(always)]
    pub const fn new(hi: u128, lo: u128) -> Self {
        Self { hi, lo }
    }

    #[inline(always)]
    pub const fn from_u128(lo: u128) -> Self {
        Self { hi: 0, lo }
    }

    #[inline(always)]
    pub fn from_le_bytes(b: [u8; 32]) -> Self {
        let mut lo_b = [0u8; 16];
        let mut hi_b = [0u8; 16];
        lo_b.copy_from_slice(&b[0..16]);
        hi_b.copy_from_slice(&b[16..32]);
        Self {
            lo: u128::from_le_bytes(lo_b),
            hi: u128::from_le_bytes(hi_b),
        }
    }

    #[inline(always)]
    pub fn to_le_bytes(self) -> [u8; 32] {
        let mut out = [0u8; 32];
        out[0..16].copy_from_slice(&self.lo.to_le_bytes());
        out[16..32].copy_from_slice(&self.hi.to_le_bytes());
        out
    }

    #[inline(always)]
    pub fn add(self, rhs: Self) -> (Self, bool) {
        let (lo, c1) = self.lo.overflowing_add(rhs.lo);
        let (hi1, c2) = self.hi.overflowing_add(rhs.hi);
        let (hi, c3) = hi1.overflowing_add(c1 as u128);
        (Self { hi, lo }, c2 || c3)
    }

    #[inline(always)]
    pub fn sub(self, rhs: Self) -> (Self, bool) {
        let (lo, b1) = self.lo.overflowing_sub(rhs.lo);
        let (hi1, b2) = self.hi.overflowing_sub(rhs.hi);
        let (hi, b3) = hi1.overflowing_sub(b1 as u128);
        (Self { hi, lo }, b2 || b3)
    }

    #[inline(always)]
    pub fn ct_select(a: Self, b: Self, choice: u8) -> Self {
        let mask = ((choice & 1) as u128).wrapping_neg();
        Self {
            hi: (a.hi & !mask) | (b.hi & mask),
            lo: (a.lo & !mask) | (b.lo & mask),
        }
    }

    #[inline(always)]
    pub fn bit(self, idx: usize) -> u8 {
        if idx < 128 {
            ((self.lo >> idx) & 1) as u8
        } else {
            ((self.hi >> (idx - 128)) & 1) as u8
        }
    }

    #[inline(always)]
    pub fn mul_u128(self, k: u128) -> (Self, u128) {
        let (hi0, lo0) = mul_u128_wide(self.lo, k);
        let (hi1, lo1) = mul_u128_wide(self.hi, k);
        let (mid, c) = lo1.overflowing_add(hi0);
        (Self { hi: mid, lo: lo0 }, hi1 + (c as u128))
    }

    /// Exact round((a * b) / 2^256) in constant time.
    #[inline(always)]
    pub fn mul_hi_round(a: Self, b: Self) -> Self {
        let (p00_h, _p00_l) = mul_u128_wide(a.lo, b.lo);
        let (p01_h, p01_l) = mul_u128_wide(a.lo, b.hi);
        let (p10_h, p10_l) = mul_u128_wide(a.hi, b.lo);
        let (p11_h, p11_l) = mul_u128_wide(a.hi, b.hi);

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
        Self { hi, lo }
    }

    /// Constant-time modular addition mod `q` (for `a, b < q`).
    #[inline]
    pub fn add_mod(self, rhs: Self, q: Self) -> Self {
        let (s, c1) = self.add(rhs);
        let (d, b) = s.sub(q);
        let use_d = (c1 || !b) as u8;
        Self::ct_select(s, d, use_d)
    }

    /// Constant-time modular subtraction mod `q` (for `a, b < q`).
    #[inline]
    pub fn sub_mod(self, rhs: Self, q: Self) -> Self {
        let (d, b) = self.sub(rhs);
        let (d_plus_q, _) = d.add(q);
        Self::ct_select(d, d_plus_q, b as u8)
    }

    /// Constant-time modular multiplication mod `q` (schoolbook double-and-add mod q; used once per sign/verify).
    pub fn mul_mod(self, rhs: Self, q: Self) -> Self {
        let mut acc = Self::ZERO;
        for i in (0..256).rev() {
            acc = acc.add_mod(acc, q);
            let added = acc.add_mod(self, q);
            acc = Self::ct_select(acc, added, rhs.bit(i));
        }
        acc
    }

    /// Reduce a 256-bit value modulo `q` (for q > 2^245, at most a few hundred subtractions or bit-shift reduction).
    pub fn rem_mod(self, q: Self) -> Self {
        // Constant-time bit-by-bit Barrett/restoring reduction of 256-bit value mod q
        let mut r = Self::ZERO;
        for i in (0..256).rev() {
            // r = 2*r + bit(i)
            let carry = (r.hi >> 127) != 0;
            r = Self {
                hi: (r.hi << 1) | (r.lo >> 127),
                lo: (r.lo << 1) | (self.bit(i) as u128),
            };
            let (d, b) = r.sub(q);
            r = Self::ct_select(r, d, (carry || !b) as u8);
        }
        r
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

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Signed128 {
    pub neg: u8, // 0 or 1 (constant-time friendly)
    pub mag: u128,
}

impl Signed128 {
    #[inline(always)]
    pub const fn new(neg: bool, mag: u128) -> Self {
        Self {
            neg: if neg && mag != 0 { 1 } else { 0 },
            mag,
        }
    }

    /// Constant-time signed addition of two (neg: u8, mag: U256).
    #[inline(always)]
    fn ct_add_signed(a: (u8, U256), b: (u8, U256)) -> (u8, U256) {
        let same = (a.0 ^ b.0) ^ 1;
        let (sum, _) = a.1.add(b.1);
        let (diff_ab, borrow_ab) = a.1.sub(b.1);
        let (diff_ba, _) = b.1.sub(a.1);
        // If same == 1: (a.0, sum).
        // If same == 0 and borrow_ab == 0 (a >= b): (a.0, diff_ab).
        // If same == 0 and borrow_ab == 1 (a < b): (b.0, diff_ba).
        let diff_mag = U256::ct_select(diff_ab, diff_ba, borrow_ab as u8);
        let diff_sign = (a.0 & (1 ^ (borrow_ab as u8))) | (b.0 & (borrow_ab as u8));
        let out_mag = U256::ct_select(diff_mag, sum, same);
        let out_sign = (diff_sign & (1 ^ same)) | (a.0 & same);
        (out_sign, out_mag)
    }
}

/// Precomputed 2D GLV lattice basis for k0 + k1 * lambda == k (mod q).
#[derive(Copy, Clone, Debug)]
pub struct GlvBasis {
    pub q: U256,
    pub a1: Signed128,
    pub b1: Signed128,
    pub a2: Signed128,
    pub b2: Signed128,
    pub c1: U256,
    pub c1_neg: u8,
    pub c2: U256,
    pub c2_neg: u8,
}

impl GlvBasis {
    /// Strictly constant-time Babai rounding decomposition: k -> (k0, k1) with k0 + k1*lam == k (mod q).
    #[inline]
    pub fn decompose(&self, k: U256) -> (Signed128, Signed128) {
        let q1_mag = U256::mul_hi_round(k, self.c1);
        let q2_mag = U256::mul_hi_round(k, self.c2);

        let (p1a_lo, _) = q1_mag.mul_u128(self.a1.mag);
        let p1a = (self.c1_neg ^ self.a1.neg, p1a_lo);
        let (p2a_lo, _) = q2_mag.mul_u128(self.a2.mag);
        let p2a = (self.c2_neg ^ self.a2.neg, p2a_lo);

        let sum_a = Signed128::ct_add_signed(p1a, p2a);
        let k0_full = Signed128::ct_add_signed((0, k), (sum_a.0 ^ 1, sum_a.1));

        let (p1b_lo, _) = q1_mag.mul_u128(self.b1.mag);
        let p1b = (self.c1_neg ^ self.b1.neg, p1b_lo);
        let (p2b_lo, _) = q2_mag.mul_u128(self.b2.mag);
        let p2b = (self.c2_neg ^ self.b2.neg, p2b_lo);

        let sum_b = Signed128::ct_add_signed(p1b, p2b);
        let k1_full = (sum_b.0 ^ 1, sum_b.1);

        let k0_nz = ((k0_full.1.lo | k0_full.1.lo.wrapping_neg()) >> 127) as u8;
        let k1_nz = ((k1_full.1.lo | k1_full.1.lo.wrapping_neg()) >> 127) as u8;
        (
            Signed128 {
                neg: k0_full.0 & k0_nz,
                mag: k0_full.1.lo,
            },
            Signed128 {
                neg: k1_full.0 & k1_nz,
                mag: k1_full.1.lo,
            },
        )
    }
}

/// Minimal FIPS 180-4 SHA-256 (zero-dependency, no_std) for deterministic qDSA nonces & challenges.
pub struct Sha256 {
    state: [u32; 8],
    buf: [u8; 64],
    buf_len: usize,
    total_bits: u64,
}

const K256: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

impl Sha256 {
    pub fn new() -> Self {
        Self {
            state: [
                0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
                0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
            ],
            buf: [0u8; 64],
            buf_len: 0,
            total_bits: 0,
        }
    }

    fn compress(state: &mut [u32; 8], block: &[u8; 64]) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                block[4 * i],
                block[4 * i + 1],
                block[4 * i + 2],
                block[4 * i + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = h.wrapping_add(s1).wrapping_add(ch).wrapping_add(K256[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        state[0] = state[0].wrapping_add(a);
        state[1] = state[1].wrapping_add(b);
        state[2] = state[2].wrapping_add(c);
        state[3] = state[3].wrapping_add(d);
        state[4] = state[4].wrapping_add(e);
        state[5] = state[5].wrapping_add(f);
        state[6] = state[6].wrapping_add(g);
        state[7] = state[7].wrapping_add(h);
    }

    pub fn update(&mut self, data: &[u8]) {
        self.total_bits = self.total_bits.wrapping_add((data.len() as u64) * 8);
        let mut idx = 0;
        if self.buf_len > 0 {
            let take = (64 - self.buf_len).min(data.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            idx += take;
            if self.buf_len == 64 {
                let blk = self.buf;
                Self::compress(&mut self.state, &blk);
                self.buf_len = 0;
            }
        }
        while idx + 64 <= data.len() {
            let mut blk = [0u8; 64];
            blk.copy_from_slice(&data[idx..idx + 64]);
            Self::compress(&mut self.state, &blk);
            idx += 64;
        }
        if idx < data.len() {
            let rem = data.len() - idx;
            self.buf[..rem].copy_from_slice(&data[idx..]);
            self.buf_len = rem;
        }
    }

    pub fn finalize(mut self) -> [u8; 32] {
        let bits = self.total_bits;
        self.buf[self.buf_len] = 0x80;
        self.buf_len += 1;
        if self.buf_len > 56 {
            for b in &mut self.buf[self.buf_len..64] {
                *b = 0;
            }
            let blk = self.buf;
            Self::compress(&mut self.state, &blk);
            self.buf_len = 0;
        }
        for b in &mut self.buf[self.buf_len..56] {
            *b = 0;
        }
        self.buf[56..64].copy_from_slice(&bits.to_be_bytes());
        let blk = self.buf;
        Self::compress(&mut self.state, &blk);
        let mut out = [0u8; 32];
        for i in 0..8 {
            out[4 * i..4 * i + 4].copy_from_slice(&self.state[i].to_be_bytes());
        }
        out
    }
}
