//! Wire formats for `Humbert7Sign-2D` in zero-dependency safe Rust (`#![forbid(unsafe_code)]`):
//!
//! 1. **Track Z3 Tier-4 (`366 B` @ `P130_C11`, `530 B` @ `P194_C19`):**
//!    - `pk`: `4` `F_{p^2}` ratios `(u_1..u_4)` (`136 B` @ `P130_C11`, `200 B` @ `P194_C19`),
//!    - `sig`: `u_auxp` (`136 / 200 B`) || bit-packed body (`94 / 130 B`) = `230 / 330 B`.
//!
//! 2. **Track Z8 Mixed-Radix Tier-3 (`290 B` @ `P130_C11`, `422 B` @ `P194_C19`):**
//!    - `pk`: exact base-`p` mixed-radix integer `N = sum_{i=0}^5 a_i p^i + tag * p^6 < 128 p^6`
//!      (`98 B` @ `P130_C11`, `146 B` @ `P194_C19`),
//!    - `sig`: `u_auxp` (`98 / 146 B`) || bit-packed body (`94 / 130 B`) = `192 / 276 B`.
//!
//! Both formats enforce strict canonicality: exact lengths, `a_i < p`, `N < 128 p^6`,
//! `tag < 128`, zero trailing padding bits, and header/step-0 consistency.

use std::cmp::Ordering;

use crate::field::FieldExt2;

/// Strict wire-format validation errors.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WireError {
    InvalidLength { expected: usize, got: usize },
    NonCanonicalFieldElement,
    NonCanonicalMixedRadixOverflow,
    TagOutOfRange { tag: u8, max_exclusive: usize },
    NonCanonicalTrailingBits,
    HeaderStep0Mismatch,
    MatrixCoeffOutOfRange,
    PathDigitOutOfRange,
    InvalidHeaderField,
}

// ============================================================================
// 1. Exact Unsigned Big Integer (Zero Dependencies, Little-Endian u64 Limbs)
// ============================================================================

/// Minimal exact unsigned big integer for mixed-radix `N < 128 p^6` encoding/decoding.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BigUint {
    limbs: Vec<u64>,
}

impl BigUint {
    pub fn zero() -> Self {
        Self { limbs: Vec::new() }
    }

    pub fn from_u64(v: u64) -> Self {
        if v == 0 {
            Self::zero()
        } else {
            Self { limbs: vec![v] }
        }
    }

    pub fn from_limbs(mut limbs: Vec<u64>) -> Self {
        while limbs.last() == Some(&0) {
            limbs.pop();
        }
        Self { limbs }
    }

    pub fn from_le_bytes(bytes: &[u8]) -> Self {
        let n_limbs = (bytes.len() + 7) / 8;
        let mut limbs = vec![0u64; n_limbs];
        for (i, &b) in bytes.iter().enumerate() {
            limbs[i / 8] |= (b as u64) << (8 * (i % 8));
        }
        Self::from_limbs(limbs)
    }

    pub fn to_le_bytes_fixed(&self, width: usize) -> Result<Vec<u8>, WireError> {
        if self.bit_len() > width * 8 {
            return Err(WireError::NonCanonicalMixedRadixOverflow);
        }
        let mut out = vec![0u8; width];
        for (i, &w) in self.limbs.iter().enumerate() {
            let base = i * 8;
            for b in 0..8 {
                if base + b < width {
                    out[base + b] = ((w >> (8 * b)) & 0xff) as u8;
                } else if ((w >> (8 * b)) & 0xff) != 0 {
                    return Err(WireError::NonCanonicalMixedRadixOverflow);
                }
            }
        }
        Ok(out)
    }

    pub fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    pub fn bit_len(&self) -> usize {
        let Some(&top) = self.limbs.last() else {
            return 0;
        };
        (self.limbs.len() - 1) * 64 + (64 - top.leading_zeros() as usize)
    }

    pub fn limbs(&self) -> &[u64] {
        &self.limbs
    }

    pub fn to_u64_checked(&self) -> Option<u64> {
        match self.limbs.len() {
            0 => Some(0),
            1 => Some(self.limbs[0]),
            _ => None,
        }
    }

    pub fn cmp_val(&self, other: &Self) -> Ordering {
        if self.limbs.len() != other.limbs.len() {
            return self.limbs.len().cmp(&other.limbs.len());
        }
        for i in (0..self.limbs.len()).rev() {
            if self.limbs[i] != other.limbs[i] {
                return self.limbs[i].cmp(&other.limbs[i]);
            }
        }
        Ordering::Equal
    }

    pub fn add(&self, rhs: &Self) -> Self {
        let n = self.limbs.len().max(rhs.limbs.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry = 0u128;
        for i in 0..n {
            let a = if i < self.limbs.len() { self.limbs[i] as u128 } else { 0 };
            let b = if i < rhs.limbs.len() { rhs.limbs[i] as u128 } else { 0 };
            let s = a + b + carry;
            out.push(s as u64);
            carry = s >> 64;
        }
        if carry != 0 {
            out.push(carry as u64);
        }
        Self::from_limbs(out)
    }

    pub fn sub_checked(&self, rhs: &Self) -> Option<Self> {
        if self.cmp_val(rhs) == Ordering::Less {
            return None;
        }
        let mut out = Vec::with_capacity(self.limbs.len());
        let mut borrow = 0u128;
        for i in 0..self.limbs.len() {
            let a = self.limbs[i] as u128;
            let b = (if i < rhs.limbs.len() { rhs.limbs[i] as u128 } else { 0 }) + borrow;
            if a >= b {
                out.push((a - b) as u64);
                borrow = 0;
            } else {
                out.push(((1u128 << 64) + a - b) as u64);
                borrow = 1;
            }
        }
        Some(Self::from_limbs(out))
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        if self.is_zero() || rhs.is_zero() {
            return Self::zero();
        }
        let mut out = vec![0u64; self.limbs.len() + rhs.limbs.len()];
        for (i, &ai) in self.limbs.iter().enumerate() {
            let mut carry = 0u128;
            let a = ai as u128;
            for (j, &bj) in rhs.limbs.iter().enumerate() {
                let prod = a * (bj as u128) + (out[i + j] as u128) + carry;
                out[i + j] = prod as u64;
                carry = prod >> 64;
            }
            out[i + rhs.limbs.len()] = carry as u64;
        }
        Self::from_limbs(out)
    }

    pub fn shl1_add_bit(&mut self, bit: u64) {
        let mut carry = bit & 1;
        for w in self.limbs.iter_mut() {
            let next_carry = *w >> 63;
            *w = (*w << 1) | carry;
            carry = next_carry;
        }
        if carry != 0 {
            self.limbs.push(carry);
        }
    }

    pub fn get_bit(&self, idx: usize) -> u64 {
        let w = idx >> 6;
        if w >= self.limbs.len() {
            0
        } else {
            (self.limbs[w] >> (idx & 63)) & 1
        }
    }

    pub fn set_bit(&mut self, idx: usize) {
        let w = idx >> 6;
        if w >= self.limbs.len() {
            self.limbs.resize(w + 1, 0);
        }
        self.limbs[w] |= 1u64 << (idx & 63);
    }

    /// Exact Euclidean division `(q, r)` with `self = q * d + r`, `0 <= r < d`.
    pub fn div_rem(&self, d: &Self) -> (Self, Self) {
        assert!(!d.is_zero(), "BigUint division by zero");
        if self.cmp_val(d) == Ordering::Less {
            return (Self::zero(), self.clone());
        }
        let n_bits = self.bit_len();
        let mut q = Self::zero();
        let mut r = Self::zero();
        for bit_idx in (0..n_bits).rev() {
            r.shl1_add_bit(self.get_bit(bit_idx));
            if r.cmp_val(d) != Ordering::Less {
                r = r.sub_checked(d).unwrap();
                q.set_bit(bit_idx);
            }
        }
        (Self::from_limbs(q.limbs), Self::from_limbs(r.limbs))
    }

    /// Compute `128 * p^6` for a prime `p`.
    pub fn bound_128_p6(p: &Self) -> Self {
        let p2 = p.mul(p);
        let p3 = p2.mul(p);
        let p6 = p3.mul(&p3);
        p6.mul(&Self::from_u64(128))
    }
}

// ============================================================================
// 2. Z3 1-Byte Header & Z8 Contiguous Bit-Packed Signature Body (94 / 130 B)
// ============================================================================

/// Exact 1-byte Track Z3 header (`2 * 4 * 8 * 2 * 2 = 256` states).
pub fn pack_hdr_z3(
    e_off: u8,
    piv: u8,
    u2_bits: u8,
    ch_factor: u8,
    dual_step0_is8: u8,
) -> Result<u8, WireError> {
    if e_off > 1 || piv > 3 || u2_bits > 7 || ch_factor > 1 || dual_step0_is8 > 1 {
        return Err(WireError::InvalidHeaderField);
    }
    let val = ((((e_off * 4 + piv) * 8 + u2_bits) * 2 + ch_factor) * 2) + dual_step0_is8;
    Ok(val)
}

/// Unpack 1-byte Track Z3 header into `(e_off, piv, u2_bits, ch_factor, dual_step0_is8)`.
pub const fn unpack_hdr_z3(mut hdr: u8) -> (u8, u8, u8, u8, u8) {
    let dual_step0_is8 = hdr & 1;
    hdr >>= 1;
    let ch_factor = hdr & 1;
    hdr >>= 1;
    let u2_bits = hdr & 7;
    hdr >>= 3;
    let piv = hdr & 3;
    hdr >>= 2;
    let e_off = hdr & 1;
    (e_off, piv, u2_bits, ch_factor, dual_step0_is8)
}

/// Exact Z8 bit-packed body size in bytes: `ceil((8 + 9*(e_ver + 1) + 3*l_ch) / 8)`.
/// - `P130_C11` (`e_ver = 67, l_ch = 43`): `749 bits -> 94 B`
/// - `P194_C19` (`e_ver = 99, l_ch = 43`): `1037 bits -> 130 B`
pub const fn z8_body_size(e_ver: usize, l_ch: usize) -> usize {
    (8 + 9 * (e_ver + 1) + 3 * l_ch + 7) / 8
}

/// Pack `(hdr, matrix9, path)` contiguously in LSB-first bit order (exact match to Z8 `layout.py`).
pub fn pack_body_z8(
    e_ver: usize,
    hdr: u8,
    matrix9: &[u128; 9],
    path: &[u8],
) -> Result<Vec<u8>, WireError> {
    let l_ch = path.len();
    let k_bits = e_ver + 1;
    if k_bits == 0 || k_bits > 127 {
        return Err(WireError::MatrixCoeffOutOfRange);
    }
    let limit = 1u128 << k_bits;
    for &c in matrix9 {
        if c >= limit {
            return Err(WireError::MatrixCoeffOutOfRange);
        }
    }
    for (j, &d) in path.iter().enumerate() {
        let max_d = if j == 0 { 9 } else { 8 };
        if d >= max_d {
            return Err(WireError::PathDigitOutOfRange);
        }
    }
    let step0_is8 = u8::from(path[0] == 8);
    if (hdr & 1) != step0_is8 {
        return Err(WireError::HeaderStep0Mismatch);
    }

    let n_bytes = z8_body_size(e_ver, l_ch);
    let mut buf = vec![0u8; n_bytes];
    buf[0] = hdr;
    let mut bit_pos = 8usize;
    for &c in matrix9 {
        for b in 0..k_bits {
            if ((c >> b) & 1) != 0 {
                buf[bit_pos >> 3] |= 1u8 << (bit_pos & 7);
            }
            bit_pos += 1;
        }
    }
    for &d in path {
        let code = d % 8;
        for b in 0..3 {
            if ((code >> b) & 1) != 0 {
                buf[bit_pos >> 3] |= 1u8 << (bit_pos & 7);
            }
            bit_pos += 1;
        }
    }
    Ok(buf)
}

/// Unpack and strictly validate a Z8 bit-packed body (exact match to Z8 `layout.py`).
/// Rejects wrong length, non-zero trailing padding bits, and header/step-0 mismatch.
pub fn unpack_body_z8(
    e_ver: usize,
    l_ch: usize,
    data: &[u8],
) -> Result<(u8, [u128; 9], Vec<u8>), WireError> {
    let expected = z8_body_size(e_ver, l_ch);
    if data.len() != expected {
        return Err(WireError::InvalidLength { expected, got: data.len() });
    }
    let k_bits = e_ver + 1;
    let hdr = data[0];
    let mut bit_pos = 8usize;
    let mut matrix9 = [0u128; 9];
    for coeff in matrix9.iter_mut() {
        let mut val = 0u128;
        for b in 0..k_bits {
            if ((data[bit_pos >> 3] >> (bit_pos & 7)) & 1) != 0 {
                val |= 1u128 << b;
            }
            bit_pos += 1;
        }
        *coeff = val;
    }
    let mut path = Vec::with_capacity(l_ch);
    for _ in 0..l_ch {
        let mut d = 0u8;
        for b in 0..3 {
            if ((data[bit_pos >> 3] >> (bit_pos & 7)) & 1) != 0 {
                d |= 1u8 << b;
            }
            bit_pos += 1;
        }
        path.push(d);
    }
    // Check ALL trailing unused bits up to `8 * expected` are strictly ZERO!
    for rem_bit in bit_pos..(expected * 8) {
        if ((data[rem_bit >> 3] >> (rem_bit & 7)) & 1) != 0 {
            return Err(WireError::NonCanonicalTrailingBits);
        }
    }
    if (hdr & 1) != 0 {
        if path[0] != 0 {
            return Err(WireError::HeaderStep0Mismatch);
        }
        path[0] = 8;
    }
    Ok((hdr, matrix9, path))
}

// ============================================================================
// 3. Z8 Mixed-Radix Tier-3 Point Wire (98 B @ P130_C11, 146 B @ P194_C19)
// ============================================================================

/// Exact Z8 mixed-radix point byte width: `ceil(bit_len(128 * p^6 - 1) / 8)`.
pub fn z8_point_size<F: FieldExt2>() -> usize {
    let p = BigUint::from_limbs(F::prime_limbs_vec());
    let bound = BigUint::bound_128_p6(&p);
    let max_val = bound.sub_checked(&BigUint::from_u64(1)).unwrap();
    (max_val.bit_len() + 7) / 8
}

/// Pack 3 `F_{p^2}` ratios `(u_1, u_2, u_3)` + 7-bit candidate `tag` (`0 <= tag < 128`)
/// as `N = a_0 + p*a_1 + ... + p^5*a_5 + tag*p^6 < 128*p^6` little-endian (exact match to Z8 `point_wire.py`).
pub fn pack_point_z8<F: FieldExt2>(coords3: &[F; 3], tag: u8) -> Result<Vec<u8>, WireError> {
    if tag >= 128 {
        return Err(WireError::TagOutOfRange { tag, max_exclusive: 128 });
    }
    let p = BigUint::from_limbs(F::prime_limbs_vec());
    let width = z8_point_size::<F>();
    let mut digits = Vec::with_capacity(6);
    for &c in coords3 {
        let (re, im) = c.to_std_limbs_vec();
        digits.push(BigUint::from_limbs(re));
        digits.push(BigUint::from_limbs(im));
    }
    let mut v = BigUint::from_u64(tag as u64);
    for d in digits.iter().rev() {
        v = v.mul(&p).add(d);
    }
    v.to_le_bytes_fixed(width)
}

/// Unpack and strictly validate a Z8 mixed-radix Tier-3 point wire.
/// Rejects wrong byte length and any `N >= 128 * p^6` (including `tag >= 128` or high padding bits).
pub fn unpack_point_z8<F: FieldExt2>(data: &[u8]) -> Result<([F; 3], u8), WireError> {
    let p = BigUint::from_limbs(F::prime_limbs_vec());
    let bound = BigUint::bound_128_p6(&p);
    let max_val = bound.sub_checked(&BigUint::from_u64(1)).unwrap();
    let expected = (max_val.bit_len() + 7) / 8;
    if data.len() != expected {
        return Err(WireError::InvalidLength { expected, got: data.len() });
    }
    let mut v = BigUint::from_le_bytes(data);
    if v.cmp_val(&bound) != Ordering::Less {
        return Err(WireError::NonCanonicalMixedRadixOverflow);
    }
    let mut digits = Vec::with_capacity(6);
    for _ in 0..6 {
        let (q, rem) = v.div_rem(&p);
        digits.push(rem);
        v = q;
    }
    let tag_u64 = v.to_u64_checked().ok_or(WireError::NonCanonicalMixedRadixOverflow)?;
    if tag_u64 >= 128 {
        return Err(WireError::TagOutOfRange { tag: 128, max_exclusive: 128 });
    }
    let mut coords3 = [F::ZERO; 3];
    for i in 0..3 {
        coords3[i] = F::from_std_limbs_slice(digits[2 * i].limbs(), digits[2 * i + 1].limbs())
            .ok_or(WireError::NonCanonicalFieldElement)?;
    }
    Ok((coords3, tag_u64 as u8))
}

// ============================================================================
// 4. Track Z3 Tier-4 Point Wire (136 B @ P130_C11, 200 B @ P194_C19)
// ============================================================================

/// Exact Tier-4 point byte width: `8 * BYTE_LEN` (`4` `F_{p^2}` elements).
pub const fn tier4_point_size<F: FieldExt2>() -> usize {
    8 * F::BYTE_LEN
}

/// Pack 4 `F_{p^2}` ratios `(u_1, u_2, u_3, u_4)` into exact `8 * BYTE_LEN` little-endian bytes.
pub fn pack_point_tier4<F: FieldExt2>(coords4: &[F; 4]) -> Vec<u8> {
    let mut out = Vec::with_capacity(tier4_point_size::<F>());
    for &c in coords4 {
        out.extend_from_slice(&c.to_le_bytes());
    }
    out
}

/// Unpack and strictly validate a Tier-4 point wire (`len == 8 * BYTE_LEN` and every limb `< p`).
pub fn unpack_point_tier4<F: FieldExt2>(data: &[u8]) -> Result<[F; 4], WireError> {
    let expected = tier4_point_size::<F>();
    if data.len() != expected {
        return Err(WireError::InvalidLength { expected, got: data.len() });
    }
    let nb = F::BYTE_LEN;
    let mut coords4 = [F::ZERO; 4];
    for i in 0..4 {
        let re = &data[(2 * i) * nb..(2 * i + 1) * nb];
        let im = &data[(2 * i + 1) * nb..(2 * i + 2) * nb];
        coords4[i] = F::from_le_bytes_strict(re, im).ok_or(WireError::NonCanonicalFieldElement)?;
    }
    Ok(coords4)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::{Fp2P130C11, Fp2P194C19};

    fn hex_to_bytes(h: &str) -> Vec<u8> {
        (0..h.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&h[i..i + 2], 16).unwrap())
            .collect()
    }

    #[test]
    fn test_exact_wire_sizes_tier4_and_z8_tier3() {
        // P130_C11 (e_ver = 67, L_ch = 43)
        assert_eq!(tier4_point_size::<Fp2P130C11>(), 136);
        assert_eq!(z8_point_size::<Fp2P130C11>(), 98);
        assert_eq!(z8_body_size(67, 43), 94);
        assert_eq!(tier4_point_size::<Fp2P130C11>() * 2 + z8_body_size(67, 43), 366);
        assert_eq!(z8_point_size::<Fp2P130C11>() * 2 + z8_body_size(67, 43), 290);

        // P194_C19 (e_ver = 99, L_ch = 43)
        assert_eq!(tier4_point_size::<Fp2P194C19>(), 200);
        assert_eq!(z8_point_size::<Fp2P194C19>(), 146);
        assert_eq!(z8_body_size(99, 43), 130);
        assert_eq!(tier4_point_size::<Fp2P194C19>() * 2 + z8_body_size(99, 43), 530);
        assert_eq!(z8_point_size::<Fp2P194C19>() * 2 + z8_body_size(99, 43), 422);
    }

    #[test]
    fn test_z8_synthetic_roundtrip_and_canonicality_rejections() {
        fn check_profile<F: FieldExt2>(e_ver: usize, exp_pt: usize, exp_body: usize) {
            assert_eq!(z8_point_size::<F>(), exp_pt);
            assert_eq!(z8_body_size(e_ver, 43), exp_body);

            let p = BigUint::from_limbs(F::prime_limbs_vec());
            let p_minus_1 = p.sub_checked(&BigUint::from_u64(1)).unwrap();
            let max_fp2 = F::from_std_limbs_slice(p_minus_1.limbs(), p_minus_1.limbs()).unwrap();

            // Boundary roundtrips: all-zeros/tag=0 and all-(p-1)/tag=127
            for (coords, tag) in [([F::ZERO; 3], 0u8), ([max_fp2; 3], 127u8)] {
                let w = pack_point_z8(&coords, tag).unwrap();
                assert_eq!(w.len(), exp_pt);
                let (c2, t2) = unpack_point_z8::<F>(&w).unwrap();
                assert_eq!((c2, t2), (coords, tag));
            }

            // Overflow N = 128 * p^6 MUST be rejected!
            let overflow_bytes = BigUint::bound_128_p6(&p).to_le_bytes_fixed(exp_pt).unwrap();
            assert_eq!(
                unpack_point_z8::<F>(&overflow_bytes),
                Err(WireError::NonCanonicalMixedRadixOverflow)
            );
            // Wrong length rejected
            assert_eq!(
                unpack_point_z8::<F>(&vec![0u8; exp_pt + 1]),
                Err(WireError::InvalidLength { expected: exp_pt, got: exp_pt + 1 })
            );
            // Tag >= 128 rejected on pack
            assert_eq!(
                pack_point_z8(&[F::ZERO; 3], 128),
                Err(WireError::TagOutOfRange { tag: 128, max_exclusive: 128 })
            );

            // Body roundtrip + canonicality checks
            let limit_mask = (1u128 << (e_ver + 1)) - 1;
            let mat9 = [
                1u128,
                limit_mask,
                0xdead_beef_cafe_babe & limit_mask,
                0,
                42,
                (1u128 << e_ver) | 7,
                1234567,
                limit_mask - 1,
                999,
            ];
            for first_step in [0u8, 3u8, 8u8] {
                let mut path = vec![0u8; 43];
                path[0] = first_step;
                for j in 1..43 {
                    path[j] = ((j * 5 + 1) & 7) as u8;
                }
                let hdr = pack_hdr_z3(0, 2, 5, 1, u8::from(first_step == 8)).unwrap();
                let b = pack_body_z8(e_ver, hdr, &mat9, &path).unwrap();
                assert_eq!(b.len(), exp_body);
                let (h2, m2, p2) = unpack_body_z8(e_ver, 43, &b).unwrap();
                assert_eq!((h2, m2, p2), (hdr, mat9, path));
            }

            // Non-zero high trailing padding bit MUST be rejected!
            let mut bad_pad = vec![0u8; exp_body];
            bad_pad[exp_body - 1] = 0x80;
            assert_eq!(
                unpack_body_z8(e_ver, 43, &bad_pad),
                Err(WireError::NonCanonicalTrailingBits)
            );

            // Header bit 0 == 1 with non-zero step-0 code MUST be rejected!
            let mut bad_step0 = vec![0u8; exp_body];
            bad_step0[0] = 1; // dual_step0_is8 = 1
            let s0_bit = 8 + 9 * (e_ver + 1);
            bad_step0[s0_bit >> 3] |= 1u8 << (s0_bit & 7);
            assert_eq!(
                unpack_body_z8(e_ver, 43, &bad_step0),
                Err(WireError::HeaderStep0Mismatch)
            );
        }

        check_profile::<Fp2P130C11>(67, 98, 94);
        check_profile::<Fp2P194C19>(99, 146, 130);
    }

    #[test]
    fn test_z8_exact_jsonl_point_wire_match() {
        // Exact wire hex strings from track_z8_mixed_radix_wire/P130_C11.jsonl & P194_C19.jsonl
        let p130_wires = [
            (
                1u8,
                "06384227ffe9c49c5ea5a6e45d413cf7ebfc9420aa7e52ed8d301fe198f86dc7c163a01e314604af4ca6ec05b14578bcc76835d5ce3c01a9fbfc069995222470d5eae39395275395d414d4cf5e655fb33a2b6c2765485bf170e0479abfa7b8b60603",
            ),
            (
                1u8,
                "e4e39df6fb098d1aa91cce74ae7e64c42d1dca76b5296bc245c6b877ec0a0e7b15eeeba04f8c1430e16ec3c0b5fb9c48ae70f6513f028644d9936aa1bda8c78b5008594f643e7c6ea3b7faaa84e14ec1eb957cd62ace566cc97caa0b69cf8c3acd02",
            ),
            (
                1u8,
                "62d5e07029ee0ad647f817792e9d75427348387eefbb9a08ece88f0094ee952559a72998de93282c8da8429ab29770f131c8d6b41144e5aa33e7aa0034f65a40943a2f9c781f68611d873f7354143f232124c6d46253932621a5fe219909a6776e02",
            ),
        ];
        for (exp_tag, hex) in p130_wires {
            let bytes = hex_to_bytes(hex);
            let (coords, tag) = unpack_point_z8::<Fp2P130C11>(&bytes).unwrap();
            assert_eq!(tag, exp_tag);
            assert_eq!(pack_point_z8(&coords, tag).unwrap(), bytes);
        }

        let p194_wires = [
            (
                0u8,
                "4050019106ecdbfbd9eb426c68ec9807090b3356c9ea16b5efde1a6397372b0630d2182890887043399774b7ebea6cb50485a0d21af401d306e5e374c6d4b31e9b4e01b94380715f6f0c52587380b6e038f9c0189925e13c64b21e1ecbc381b44d5f2e4d956d3df7bbab91ec08a8f759984e7a8d8553296c1b22bdbab1b2478708bb5bf18a506b933a245928599dfa340c00",
            ),
            (
                0u8,
                "9b048d378397d1d448c4c58cbfc5ce3dfed7d2d31010e707320b3886b2fa6502a72ea1922ef59716ab46ce72002a80cf3fa6f6919c09e241cad53b970d9aa1f51b112034dc473de2fa7d57826e52dcdf2dc39d1cecf55e591a11f08977d0d2e755446ee64fc1898e7a17b5b5044e63fa048c2e3177950f5b053c7074217722a8f080e40458d146fd3c346964f972ae789200",
            ),
            (
                1u8,
                "715df9c7f8085c85185b574b2a1f15fee151eb942ce11e8701ff632e795f297e8ffc91dfabd72642a25e8be90471d8504b491df21bcbdf5cf458f1ddb7e6d223ce5e19b566bc1e2e7da2eca0a38064f6f2cb5b46128584cd8ec6ef5939ba333d6de27bfdd5547b935d146218005529161d49a9a45d12c76fe2963f0518dcdc7c32a99956f4d11e6a788f1ad9ea1a057a6601",
            ),
        ];
        for (exp_tag, hex) in p194_wires {
            let bytes = hex_to_bytes(hex);
            let (coords, tag) = unpack_point_z8::<Fp2P194C19>(&bytes).unwrap();
            assert_eq!(tag, exp_tag);
            assert_eq!(pack_point_z8(&coords, tag).unwrap(), bytes);
        }
    }
}
