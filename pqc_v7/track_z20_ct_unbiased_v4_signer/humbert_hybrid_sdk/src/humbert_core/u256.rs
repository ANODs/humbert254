// u256.rs
// Fixed-width stack-only 256-bit unsigned integer U256([u64; 4]) + O_5 mod 2^k arithmetic
// (supports arbitrary k <= 256, covering BOTH P199_C45 (e_ver ~ 103..105, e_com = 188)
// and P251_C5 (e_ver ~ 130..131, e_com = 244)!). Zero external crates, zero unsafe.

use crate::humbert_core::o5_signer_core::{BI, O5};

#[derive(Copy, Clone, Debug, PartialEq, Eq, Default)]
pub struct U256(pub [u64; 4]);

pub type O5Mod = (U256, U256);

impl U256 {
    pub const ZERO: Self = Self([0, 0, 0, 0]);
    pub const ONE: Self = Self([1, 0, 0, 0]);

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub const fn from_u64(v: u64) -> Self {
        Self([v, 0, 0, 0])
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn is_zero(self) -> bool {
        (self.0[0] | self.0[1] | self.0[2] | self.0[3]) == 0
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn is_odd(self) -> bool {
        (self.0[0] & 1) == 1
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn low_u64(self) -> u64 {
        self.0[0]
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn get_bit(self, bit: usize) -> bool {
        if bit >= 256 {
            false
        } else {
            ((self.0[bit >> 6] >> (bit & 63)) & 1) != 0
        }
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn set_bit(&mut self, bit: usize) {
        if bit < 256 {
            self.0[bit >> 6] |= 1u64 << (bit & 63);
        }
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn bit_len(self) -> usize {
        for i in (0..4).rev() {
            if self.0[i] != 0 {
                return i * 64 + (64 - self.0[i].leading_zeros() as usize);
            }
        }
        0
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn mask_bits(k_bits: usize) -> Self {
        if k_bits == 0 {
            return Self::ZERO;
        }
        if k_bits >= 256 {
            return Self([u64::MAX; 4]);
        }
        let mut out = [0u64; 4];
        let full = k_bits / 64;
        let rem = k_bits % 64;
        for i in 0..full {
            out[i] = u64::MAX;
        }
        if rem > 0 {
            out[full] = (1u64 << rem) - 1;
        }
        Self(out)
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn bitand(self, rhs: Self) -> Self {
        Self([
            self.0[0] & rhs.0[0],
            self.0[1] & rhs.0[1],
            self.0[2] & rhs.0[2],
            self.0[3] & rhs.0[3],
        ])
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn shl(self, shift: usize) -> Self {
        if shift >= 256 {
            return Self::ZERO;
        }
        if shift == 0 {
            return self;
        }
        let word_shift = shift / 64;
        let bit_shift = shift % 64;
        let mut out = [0u64; 4];
        for i in (word_shift..4).rev() {
            let mut v = self.0[i - word_shift] << bit_shift;
            if bit_shift > 0 && i > word_shift {
                v |= self.0[i - word_shift - 1] >> (64 - bit_shift);
            }
            out[i] = v;
        }
        Self(out)
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn shr(self, shift: usize) -> Self {
        if shift >= 256 {
            return Self::ZERO;
        }
        if shift == 0 {
            return self;
        }
        let word_shift = shift / 64;
        let bit_shift = shift % 64;
        let mut out = [0u64; 4];
        for i in 0..(4 - word_shift) {
            let mut v = self.0[i + word_shift] >> bit_shift;
            if bit_shift > 0 && i + word_shift + 1 < 4 {
                v |= self.0[i + word_shift + 1] << (64 - bit_shift);
            }
            out[i] = v;
        }
        Self(out)
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn wrapping_add(self, rhs: Self) -> Self {
        let (s0, c0) = self.0[0].overflowing_add(rhs.0[0]);
        let (s1, c1a) = self.0[1].overflowing_add(rhs.0[1]);
        let (s1, c1b) = s1.overflowing_add(c0 as u64);
        let (s2, c2a) = self.0[2].overflowing_add(rhs.0[2]);
        let (s2, c2b) = s2.overflowing_add((c1a | c1b) as u64);
        let s3 = self.0[3]
            .wrapping_add(rhs.0[3])
            .wrapping_add((c2a | c2b) as u64);
        Self([s0, s1, s2, s3])
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn wrapping_sub(self, rhs: Self) -> Self {
        let (d0, b0) = self.0[0].overflowing_sub(rhs.0[0]);
        let (d1, b1a) = self.0[1].overflowing_sub(rhs.0[1]);
        let (d1, b1b) = d1.overflowing_sub(b0 as u64);
        let (d2, b2a) = self.0[2].overflowing_sub(rhs.0[2]);
        let (d2, b2b) = d2.overflowing_sub((b1a | b1b) as u64);
        let d3 = self.0[3]
            .wrapping_sub(rhs.0[3])
            .wrapping_sub((b2a | b2b) as u64);
        Self([d0, d1, d2, d3])
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn wrapping_neg(self) -> Self {
        Self::ZERO.wrapping_sub(self)
    }

    /// Low 256 bits of `self * rhs` (mod 2^256).
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn wrapping_mul(self, rhs: Self) -> Self {
        let a = self.0;
        let b = rhs.0;
        let mut r = [0u64; 4];

        // i = 0
        let p00 = (a[0] as u128) * (b[0] as u128);
        r[0] = p00 as u64;
        let p01 = (a[0] as u128) * (b[1] as u128) + (p00 >> 64);
        r[1] = p01 as u64;
        let p02 = (a[0] as u128) * (b[2] as u128) + (p01 >> 64);
        r[2] = p02 as u64;
        r[3] = a[0].wrapping_mul(b[3]).wrapping_add((p02 >> 64) as u64);

        // i = 1
        let p10 = (a[1] as u128) * (b[0] as u128) + (r[1] as u128);
        r[1] = p10 as u64;
        let p11 = (a[1] as u128) * (b[1] as u128) + (r[2] as u128) + (p10 >> 64);
        r[2] = p11 as u64;
        r[3] = r[3]
            .wrapping_add(a[1].wrapping_mul(b[2]))
            .wrapping_add((p11 >> 64) as u64);

        // i = 2
        let p20 = (a[2] as u128) * (b[0] as u128) + (r[2] as u128);
        r[2] = p20 as u64;
        r[3] = r[3]
            .wrapping_add(a[2].wrapping_mul(b[1]))
            .wrapping_add((p20 >> 64) as u64);

        // i = 3
        r[3] = r[3].wrapping_add(a[3].wrapping_mul(b[0]));

        Self(r)
    }

    pub fn to_bi(self) -> BI {
        let mut len = 4;
        while len > 0 && self.0[len - 1] == 0 {
            len -= 1;
        }
        if len == 0 {
            return BI::zero();
        }
        let mut bi = BI::zero();
        for i in 0..len {
            bi.d.push(self.0[i]);
        }
        bi
    }

    pub fn from_bi_mod(x: &BI, k_bits: usize) -> Self {
        let s = x.d.as_slice();
        let raw = Self([
            if !s.is_empty() { s[0] } else { 0 },
            if s.len() > 1 { s[1] } else { 0 },
            if s.len() > 2 { s[2] } else { 0 },
            if s.len() > 3 { s[3] } else { 0 },
        ]);
        let mask = Self::mask_bits(k_bits);
        let val = raw.bitand(mask);
        if x.neg {
            val.wrapping_neg().bitand(mask)
        } else {
            val
        }
    }
}

#[cfg_attr(not(target_arch = "wasm32"), inline(always))]
pub fn o5_from_bi_mod(x: &O5, k_bits: usize) -> O5Mod {
    (U256::from_bi_mod(&x.a, k_bits), U256::from_bi_mod(&x.b, k_bits))
}

#[cfg_attr(not(target_arch = "wasm32"), inline(always))]
pub fn o5_add_mod(x: O5Mod, y: O5Mod, mask: U256) -> O5Mod {
    (
        x.0.wrapping_add(y.0).bitand(mask),
        x.1.wrapping_add(y.1).bitand(mask),
    )
}

#[cfg_attr(not(target_arch = "wasm32"), inline(always))]
pub fn o5_sub_mod(x: O5Mod, y: O5Mod, mask: U256) -> O5Mod {
    (
        x.0.wrapping_sub(y.0).bitand(mask),
        x.1.wrapping_sub(y.1).bitand(mask),
    )
}

/// Exact multiplication in O_5 = Z[phi]/(phi^2 + phi - 1) mod 2^k (via mask).
/// (x0 + x1*phi)(y0 + y1*phi) = (x0*y0 + x1*y1) + (x0*y1 + x1*y0 - x1*y1)*phi.
#[cfg_attr(not(target_arch = "wasm32"), inline(always))]
pub fn o5_mul_mod(x: O5Mod, y: O5Mod, mask: U256) -> O5Mod {
    let x1y1 = x.1.wrapping_mul(y.1);
    let u = x.0.wrapping_mul(y.0).wrapping_add(x1y1).bitand(mask);
    let v = x.0
        .wrapping_mul(y.1)
        .wrapping_add(x.1.wrapping_mul(y.0))
        .wrapping_sub(x1y1)
        .bitand(mask);
    (u, v)
}

#[cfg_attr(not(target_arch = "wasm32"), inline(always))]
pub fn o5_det_mod(m: &[O5Mod; 4], mask: U256) -> O5Mod {
    o5_sub_mod(o5_mul_mod(m[0], m[3], mask), o5_mul_mod(m[1], m[2], mask), mask)
}

#[cfg_attr(not(target_arch = "wasm32"), inline(always))]
pub fn o5_is_unit_mod2(x: O5Mod) -> bool {
    x.0.is_odd() || x.1.is_odd()
}

/// Multiply an O_5 element by phi: phi*(a + b*phi) = b + (a - b)*phi.
#[cfg_attr(not(target_arch = "wasm32"), inline(always))]
pub fn o5_mul_phi_mod(x: O5Mod, mask: U256) -> O5Mod {
    (x.1.bitand(mask), x.0.wrapping_sub(x.1).bitand(mask))
}

/// Invert an odd U256 mod 2^k using 8 Newton iterations (exact up to k = 256).
#[inline]
pub fn inv_u256_mod_2k(a: U256, mask: U256) -> U256 {
    let two = U256::from_u64(2);
    let mut inv = U256::ONE;
    for _ in 0..8 {
        inv = inv
            .wrapping_mul(two.wrapping_sub(a.wrapping_mul(inv)))
            .bitand(mask);
    }
    inv
}

/// Invert x in O_5 / 2^{k_bits} O_5 (for any k_bits <= 256).
#[inline]
pub fn o5_inv_mod_2k(x: O5Mod, k_bits: usize) -> Option<O5Mod> {
    let mask = U256::mask_bits(k_bits);
    let a = x.0.bitand(mask);
    let b = x.1.bitand(mask);
    // N(a + b*phi) = a^2 - a*b - b^2
    let norm = a
        .wrapping_mul(a)
        .wrapping_sub(a.wrapping_mul(b))
        .wrapping_sub(b.wrapping_mul(b))
        .bitand(mask);
    if !norm.is_odd() {
        return None;
    }
    let inv_n = inv_u256_mod_2k(norm, mask);
    // Conjugate of a + b*phi is (a - b) - b*phi
    let ca = a.wrapping_sub(b).bitand(mask);
    let cb = b.wrapping_neg().bitand(mask);
    Some((
        ca.wrapping_mul(inv_n).bitand(mask),
        cb.wrapping_mul(inv_n).bitand(mask),
    ))
}

/// Fast Hensel square root in O_5 mod 2^256 for target == (1, 0) mod 8!
/// 8 Newton iterations reach full 256-bit precision (`2^3 -> 2^4 -> 2^6 -> 2^10 -> 2^18 -> 2^34 -> 2^66 -> 2^130 -> 2^258`)!
pub fn o5_hensel_sqrt_mod_2_256(target: O5Mod) -> O5Mod {
    let full = U256([u64::MAX; 4]);
    let mut r: O5Mod = (U256::ONE, U256::ZERO);
    for _ in 0..8 {
        let r2 = o5_mul_mod(r, r, full);
        let diff = (
            target.0.wrapping_sub(r2.0),
            target.1.wrapping_sub(r2.1),
        );
        let half = (diff.0.shr(1), diff.1.shr(1));
        let inv_r = o5_inv_mod_2k(r, 256).expect("r is odd in Hensel sqrt");
        let corr = o5_mul_mod(half, inv_r, full);
        r = (r.0.wrapping_add(corr.0), r.1.wrapping_add(corr.1));
    }
    r
}

pub fn mat4_inv_mod_2k(m: &[[U256; 4]; 4], mask: U256) -> Option<[[U256; 4]; 4]> {
    let mut aug = [[U256::ZERO; 8]; 4];
    for r in 0..4 {
        for c in 0..4 {
            aug[r][c] = m[r][c].bitand(mask);
        }
        aug[r][4 + r] = U256::ONE;
    }
    for col in 0..4 {
        let piv = (col..4).find(|&r| aug[r][col].is_odd())?;
        if piv != col {
            aug.swap(col, piv);
        }
        let inv_p = inv_u256_mod_2k(aug[col][col], mask);
        for j in 0..8 {
            aug[col][j] = aug[col][j].wrapping_mul(inv_p).bitand(mask);
        }
        for r in 0..4 {
            if r != col {
                let fac = aug[r][col];
                if !fac.is_zero() {
                    for j in 0..8 {
                        let prod = fac.wrapping_mul(aug[col][j]);
                        aug[r][j] = aug[r][j].wrapping_sub(prod).bitand(mask);
                    }
                }
            }
        }
    }
    Some(std::array::from_fn(|r| std::array::from_fn(|c| aug[r][4 + c])))
}

pub fn mat4_mul_mod_2k(a: &[[U256; 4]; 4], b: &[[U256; 4]; 4], mask: U256) -> [[U256; 4]; 4] {
    std::array::from_fn(|r| {
        std::array::from_fn(|c| {
            let mut s = U256::ZERO;
            for k in 0..4 {
                s = s.wrapping_add(a[r][k].wrapping_mul(b[k][c]));
            }
            s.bitand(mask)
        })
    })
}

pub fn extract_o5_matrix_2x2(m4: &[[U256; 4]; 4], mask: U256) -> Option<[O5Mod; 4]> {
    let chk = |r0: usize, c0: usize| -> Option<O5Mod> {
        let u = m4[r0][c0].bitand(mask);
        let v = m4[r0 + 1][c0].bitand(mask);
        if m4[r0][c0 + 1].bitand(mask) != v {
            return None;
        }
        if m4[r0 + 1][c0 + 1].bitand(mask) != u.wrapping_sub(v).bitand(mask) {
            return None;
        }
        Some((u, v))
    };
    Some([chk(0, 0)?, chk(2, 0)?, chk(0, 2)?, chk(2, 2)?])
}

/// Canonical non-malleable compression of O_5 matrix M mod 2^{e_ver}:
///   - Verifies det(M) == -1 mod 2^{e_ver} (all top bits >= e_ver are stripped; ZERO u2_idx malleability!)
///   - Selects the unique canonical first-unit pivot piv in {0,1,2,3}.
pub fn compress_o5_matrix(m_o5: &[O5Mod; 4], e_ver: usize) -> Option<(u8, [O5Mod; 3])> {
    let mask_e = U256::mask_bits(e_ver);
    let m_e: [O5Mod; 4] = std::array::from_fn(|i| (m_o5[i].0.bitand(mask_e), m_o5[i].1.bitand(mask_e)));
    let det_e = o5_det_mod(&m_e, mask_e);
    if det_e.0 != mask_e || !det_e.1.is_zero() {
        return None;
    }
    let [m00, m01, m10, m11] = m_e;
    if o5_is_unit_mod2(m00) {
        Some((0, [m00, m01, m10]))
    } else if o5_is_unit_mod2(m01) {
        Some((1, [m00, m01, m11]))
    } else if o5_is_unit_mod2(m10) {
        Some((2, [m00, m10, m11]))
    } else if o5_is_unit_mod2(m11) {
        Some((3, [m01, m10, m11]))
    } else {
        None
    }
}

/// Canonical non-malleable decompression + deterministic 2^{e_ver+1}-isotropic lift of M:
///   - Enforces unique first-unit pivot `piv` (rejects non-canonical pivots).
///   - Deterministically lifts det(M) == -1 mod 2^{e_ver+1} with 0 top bits on the 3 kept entries.
pub fn decompress_o5_matrix(
    piv: u8,
    kept: [O5Mod; 3],
    e_ver: usize,
) -> Option<[O5Mod; 4]> {
    if piv >= 4 {
        return None;
    }
    let k_lift = e_ver + 1;
    let mask = U256::mask_bits(k_lift);
    let det = (mask, U256::ZERO); // canonical -1 mod 2^{e_ver + 1} (strictly 2^{e_ver+1}-isotropic!)
    match piv {
        0 => {
            let (m00, m01, m10) = (kept[0], kept[1], kept[2]);
            let inv = o5_inv_mod_2k(m00, k_lift)?;
            let m11 = o5_mul_mod(o5_add_mod(det, o5_mul_mod(m01, m10, mask), mask), inv, mask);
            Some([m00, m01, m10, m11])
        }
        1 => {
            let (m00, m01, m11) = (kept[0], kept[1], kept[2]);
            if o5_is_unit_mod2(m00) {
                return None;
            }
            let inv = o5_inv_mod_2k(m01, k_lift)?;
            let m10 = o5_mul_mod(o5_sub_mod(o5_mul_mod(m00, m11, mask), det, mask), inv, mask);
            Some([m00, m01, m10, m11])
        }
        2 => {
            let (m00, m10, m11) = (kept[0], kept[1], kept[2]);
            if o5_is_unit_mod2(m00) {
                return None;
            }
            let inv = o5_inv_mod_2k(m10, k_lift)?;
            let m01 = o5_mul_mod(o5_sub_mod(o5_mul_mod(m00, m11, mask), det, mask), inv, mask);
            if o5_is_unit_mod2(m01) {
                return None;
            }
            Some([m00, m01, m10, m11])
        }
        3 => {
            let (m01, m10, m11) = (kept[0], kept[1], kept[2]);
            if o5_is_unit_mod2(m01) || o5_is_unit_mod2(m10) {
                return None;
            }
            let inv = o5_inv_mod_2k(m11, k_lift)?;
            let m00 = o5_mul_mod(o5_add_mod(det, o5_mul_mod(m01, m10, mask), mask), inv, mask);
            if o5_is_unit_mod2(m00) {
                return None;
            }
            Some([m00, m01, m10, m11])
        }
        _ => None,
    }
}

pub fn pack_3_o5_entries(kept: &[O5Mod; 3], n_bits: usize) -> Vec<u8> {
    let total_bits = 6 * n_bits;
    let nbytes = (total_bits + 7) / 8;
    let mut out = vec![0u8; nbytes];
    let mut bit_off = 0usize;
    for &(u, v) in kept {
        for val in [u, v] {
            for b in 0..n_bits {
                if val.get_bit(b) {
                    let pos = bit_off + b;
                    out[pos >> 3] |= 1u8 << (pos & 7);
                }
            }
            bit_off += n_bits;
        }
    }
    out
}

pub fn unpack_3_o5_entries(data: &[u8], n_bits: usize) -> Option<[O5Mod; 3]> {
    let total_bits = 6 * n_bits;
    let expected = (total_bits + 7) / 8;
    if data.len() != expected {
        return None;
    }
    // Strict canonical zero-padding check on unused top bits of final byte (SUF-CMA!)
    let rem_bits = total_bits & 7;
    if rem_bits != 0 && (data[expected - 1] >> rem_bits) != 0 {
        return None;
    }
    let get_bits = |bit_off: usize, nb: usize| -> U256 {
        let mut out = U256::ZERO;
        for b in 0..nb {
            let pos = bit_off + b;
            let byte = data[pos >> 3];
            if ((byte >> (pos & 7)) & 1) != 0 {
                out.set_bit(b);
            }
        }
        out
    };
    let mut out = [(U256::ZERO, U256::ZERO); 3];
    let mut off = 0usize;
    for i in 0..3 {
        let u = get_bits(off, n_bits);
        off += n_bits;
        let v = get_bits(off, n_bits);
        off += n_bits;
        out[i] = (u, v);
    }
    Some(out)
}
