use std::cmp::Ordering;
use crate::field_trait::FieldExt2;

/// 3-limb Montgomery field F_p for certified unique optimal 136-bit prime:
///   P136_C115 = 115 * 2^129 - 1 = 230 * 2^128 - 1 = 0xe5ffffffffffffffffffffffffffffffff
/// Properties (Lean 4.36 formally verified in HumbertSign2Dv2.lean):
///   - Exact 136 bits => 17 B/limb => byte-aligned pk = 68 B, X'_aux = 68 B!
///   - p == 3 (mod 4), p == 4 (mod 5), p == 1 (mod 9), v_3(p-1) = 4, 3 \nmid (p+1)
///   - v_2(p + 1) = 129 >= 128 => P + 1 = 0xe6 * 2^128 => -p^{-1} == +1 (mod 2^64)
///     and 3-mul-by-0xe6 Montgomery reduction in [u64; 3] (ZERO 64x64 N_PRIME muls!)
///   - (p + 1)/4 = 115 * 2^127 => sqrt exponent 133S + 4M!
///   - (p - 3)/4 = 115 * 2^127 - 1 => addition-chain inv in 134S + 16M!
///   - 0-loop norm-reduced cbrt in F_{p^2}: a^{1/3} = a^{(p+2)/3} * N(a)^{(p-1) - E_cbrt} * corr
///     with 146S + 14M addition chain for (p+2)/3 + single 4-bit windowed F_p exp + 27-entry table!
pub const P: [u64; 3] = [0xffff_ffff_ffff_ffff, 0xffff_ffff_ffff_ffff, 0x0000_0000_0000_00e5];
pub const P2: [u64; 3] = [0xffff_ffff_ffff_fffe, 0xffff_ffff_ffff_ffff, 0x0000_0000_0000_01cb];
pub const P4: [u64; 3] = [0xffff_ffff_ffff_fffc, 0xffff_ffff_ffff_ffff, 0x0000_0000_0000_0397];
pub const P8: [u64; 3] = [0xffff_ffff_ffff_fff8, 0xffff_ffff_ffff_ffff, 0x0000_0000_0000_072f];
pub const P16: [u64; 3] = [0xffff_ffff_ffff_fff0, 0xffff_ffff_ffff_ffff, 0x0000_0000_0000_0e5f];

pub const R1: [u64; 3] = [0x011c_f06a_da28_11cf, 0x0000_0000_0000_0000, 0x0000_0000_0000_0006];
pub const R2: [u64; 3] = [0xf83c_dbf9_e212_da9f, 0x2813_0c2c_fc7f_0fa8, 0x0000_0000_0000_0000];
// (p - 1) - EXP_FP_CBRT = 0xe5_0db20a88f469598c_1d7f7926fabb85c9
// Computes (N(a)^{-1})^{EXP_FP_CBRT} in ONE F_p exponentiation (eliminates na.inv()!).
const EXP_FP_CBRT_INV: [u64; 3] = [0x1d7f_7926_fabb_85c9, 0x0db2_0a88_f469_598c, 0x0000_0000_0000_00e5];

const OM0_M: [u64; 3] = [0xc32d_d6fe_320d_3b80, 0xdd45_169d_c821_a151, 0x0000_0000_0000_0040];
const OM2_0_M: [u64; 3] = [0x3bb5_3896_f3ca_b2b0, 0x22ba_e962_37de_5eae, 0x0000_0000_0000_009f];
const INV2_M: [u64; 3] = [0x008e_7835_6d14_08e7, 0x0000_0000_0000_0000, 0x0000_0000_0000_0076];
const INV3_M: [u64; 3] = [0xab09_a578_f362_b09a, 0xaaaa_aaaa_aaaa_aaaa, 0x0000_0000_0000_004e];
const INV4_M: [u64; 3] = [0x0047_3c1a_b68a_0473, 0x0000_0000_0000_0000, 0x0000_0000_0000_00ae];
const INV27_M: [u64; 3] = [0xda1d_8429_e227_68f4, 0x12f6_84bd_a12f_684b, 0x0000_0000_0000_00a2];

// 27-entry F_p lookup table (key = z27^k in Mont, val = z81^{(81-k)%81} in Mont):
const CBRT_Z27_KEYS: [[u64; 3]; 27] = [
    [0x011cf06ada2811cf, 0x0000000000000000, 0x0000000000000006],
    [0x65acae7fd47dc3c5, 0xfd7047df38e4f2fd, 0x0000000000000067],
    [0x6e7633972a5beeb2, 0x5a1280fbf25b1c6c, 0x0000000000000097],
    [0x029598f950d8c151, 0xd56d52f7628e5e8a, 0x000000000000003a],
    [0x37c4b21ca5af9652, 0x647481116a568976, 0x00000000000000a9],
    [0x9a9a3e226188cb4c, 0xcffb957af6cbb9c2, 0x00000000000000a1],
    [0x4cec7778c9dfdaf5, 0x875bb23891c4b1b9, 0x0000000000000029],
    [0x0fcbc816e0b077ca, 0xad2cf176d1e7ec80, 0x000000000000006a],
    [0x0f6e985755ddaf36, 0x58d2a6930f25c7ff, 0x00000000000000b6],
    [0xc32dd6fe320d3b80, 0xdd45169dc821a151, 0x0000000000000040],
    [0x8d7b917a31e301a5, 0x2aefa07c22a6c9fc, 0x000000000000003e],
    [0x25b59d9556e98624, 0x16821c66e219b765, 0x0000000000000045],
    [0x7459d8cf383721b0, 0x1af95f99d7c87378, 0x0000000000000014],
    [0xce4d783dd37db706, 0x1ebf39725380ea0c, 0x00000000000000d6],
    [0xc9ba3feb6e8351dd, 0x9b78482706d2e176, 0x0000000000000053],
    [0x1ef136a132741a48, 0x533e73c09bbd8e99, 0x0000000000000039],
    [0x6487edd4bf90f1fa, 0x31df116d323b88b7, 0x0000000000000076],
    [0x981479cf2a96366a, 0x8240fa8790829ab9, 0x000000000000007f],
    [0x3bb53896f3cab2b0, 0x22bae96237de5eae, 0x000000000000009f],
    [0x0cd7c005f99f3a95, 0xd7a017a4a4744306, 0x000000000000003f],
    [0x6bd42ed37eba8b29, 0x8f6b629d2b8b2c2e, 0x0000000000000009],
    [0x89108e3776f01cfe, 0x0f994d6ec5a92dfd, 0x0000000000000097],
    [0xf9edd5a586d2b2a6, 0x7ccc457c42288c7c, 0x000000000000004c],
    [0x9bab81f22ff3e2d5, 0x948c225e026164c6, 0x00000000000000d6],
    [0x942251e603ac0ac2, 0x2565da06d27dbfad, 0x0000000000000083],
    [0x8bac4a145fbe963b, 0x20f3fd1bfbdc8ac8, 0x0000000000000005],
    [0x587cedd97f8c1a5e, 0x24ec5ee560579d47, 0x0000000000000096],
];
const CBRT_Z81_VALS: [[u64; 3]; 27] = [
    [0x011cf06ada2811cf, 0x0000000000000000, 0x0000000000000006],
    [0xfa3df980c89ae1c3, 0x0b7934737670bf54, 0x0000000000000006],
    [0x80dd7581dd7918c4, 0xe207643591dfd7b8, 0x0000000000000075],
    [0x587cedd97f8c1a5e, 0x24ec5ee560579d47, 0x0000000000000096],
    [0x4fa55825b0734b8a, 0x4fdf7794a2046e33, 0x0000000000000031],
    [0xd08dcd0ebc692287, 0xa56b255140ecaac7, 0x0000000000000049],
    [0x8bac4a145fbe963b, 0x20f3fd1bfbdc8ac8, 0x0000000000000005],
    [0x1db012f348ba70aa, 0xbc13136b7354dd3c, 0x00000000000000be],
    [0x1bf6cc17a59b9653, 0xbe55ee89f0a9d2a1, 0x0000000000000028],
    [0x942251e603ac0ac2, 0x2565da06d27dbfad, 0x0000000000000083],
    [0x948de6fa177482fb, 0x4cd090d393c6484c, 0x000000000000008e],
    [0xabe3239b4d05c01e, 0x1cec469cf776942b, 0x000000000000006b],
    [0x9bab81f22ff3e2d5, 0x948c225e026164c6, 0x00000000000000d6],
    [0x801447645286d592, 0xf597a5efdfe1ba88, 0x00000000000000b8],
    [0xbc55176cd9c081e8, 0xe9044bb94e8e0e2b, 0x00000000000000c8],
    [0xf9edd5a586d2b2a6, 0x7ccc457c42288c7c, 0x000000000000004c],
    [0x22124197863698ae, 0xa1e87a27eed3b933, 0x00000000000000a8],
    [0xd7807694bdffbc6d, 0x2dd4415c592f04aa, 0x00000000000000cd],
    [0x89108e3776f01cfe, 0x0f994d6ec5a92dfd, 0x0000000000000097],
    [0x365130df57cf5596, 0xa155786dd80fc19f, 0x000000000000009b],
    [0x3cc1f913d7ddff65, 0x2545e458e656502c, 0x000000000000009e],
    [0x6bd42ed37eba8b29, 0x8f6b629d2b8b2c2e, 0x0000000000000009],
    [0x006bd4024bbfba7d, 0x3d1f96cea9638322, 0x0000000000000001],
    [0xbe3a2fd4845c89a7, 0x7137180a4a02ab79, 0x0000000000000056],
    [0x0cd7c005f99f3a95, 0xd7a017a4a4744306, 0x000000000000003f],
    [0xd6d5c5796271d767, 0x68451a103f8d5bd4, 0x0000000000000019],
    [0xebdeb1a1e1d8876e, 0x57eaf126d3a2bd7e, 0x0000000000000030],
];

// ============================================================================
// Low-Level 3-Limb & 5-Limb Helpers for P136_C115 = 230*2^128 - 1
// ============================================================================

#[inline(always)]
pub(crate) fn add3_unreduced(a: [u64; 3], b: [u64; 3]) -> [u64; 3] {
    let (s0, c0) = a[0].overflowing_add(b[0]);
    let (s1, c1a) = a[1].overflowing_add(b[1]);
    let (s1, c1b) = s1.overflowing_add(c0 as u64);
    let s2 = a[2].wrapping_add(b[2]).wrapping_add((c1a | c1b) as u64);
    [s0, s1, s2]
}

/// Computes `a + (kp - b)` with ZERO branches and ZERO underflow whenever `b < kp`.
#[inline(always)]
pub(crate) fn sub3_biased(a: [u64; 3], b: [u64; 3], kp: [u64; 3]) -> [u64; 3] {
    let (t0, b0) = kp[0].overflowing_sub(b[0]);
    let (t1, b1a) = kp[1].overflowing_sub(b[1]);
    let (t1, b1b) = t1.overflowing_sub(b0 as u64);
    let t2 = kp[2].wrapping_sub(b[2]).wrapping_sub((b1a | b1b) as u64);
    add3_unreduced(a, [t0, t1, t2])
}

#[inline(always)]
fn shl1_3(a: [u64; 3]) -> [u64; 3] {
    [a[0] << 1, (a[1] << 1) | (a[0] >> 63), (a[2] << 1) | (a[1] >> 63)]
}

/// Portable Comba 3x3 -> 5-limb exact product for inputs with `a[2], b[2] < 2^16` (up to 284*P!).
#[inline(always)]
pub(crate) fn mul_wide_5_portable(a: [u64; 3], b: [u64; 3]) -> [u64; 5] {
    let (a0, a1, a2) = (a[0] as u128, a[1] as u128, a[2] as u128);
    let (b0, b1, b2) = (b[0] as u128, b[1] as u128, b[2] as u128);

    let p00 = a0 * b0;
    let p01 = a0 * b1 + (p00 >> 64);
    let p02 = a0 * b2 + (p01 >> 64);
    let t0 = p00 as u64;
    let mut t1 = p01 as u64;
    let mut t2 = p02 as u64;
    let mut t3 = (p02 >> 64) as u64;

    let p10 = a1 * b0 + (t1 as u128);
    t1 = p10 as u64;
    let p11 = a1 * b1 + (t2 as u128) + (p10 >> 64);
    t2 = p11 as u64;
    let p12 = a1 * b2 + (t3 as u128) + (p11 >> 64);
    t3 = p12 as u64;
    let t4_a = (p12 >> 64) as u64;

    let p20 = a2 * b0 + (t2 as u128);
    t2 = p20 as u64;
    let p21 = a2 * b1 + (t3 as u128) + (p20 >> 64);
    t3 = p21 as u64;
    let t4 = a[2]
        .wrapping_mul(b[2])
        .wrapping_add(t4_a)
        .wrapping_add((p21 >> 64) as u64);

    [t0, t1, t2, t3, t4]
}

/// Portable 3-limb -> 5-limb exact squaring for `a[2] < 2^16`.
#[inline(always)]
pub(crate) fn sqr_wide_5_portable(a: [u64; 3]) -> [u64; 5] {
    let (a0, a1, a2) = (a[0] as u128, a[1] as u128, a[2] as u128);
    let p01 = a0 * a1;
    let p02 = a0 * a2 + (p01 >> 64);
    let p12 = a1 * a2 + (p02 >> 64);
    let c1 = p01 as u64;
    let c2 = p02 as u64;
    let c3 = p12 as u64;
    let c4 = (p12 >> 64) as u64;

    let d1 = c1 << 1;
    let d2 = (c2 << 1) | (c1 >> 63);
    let d3 = (c3 << 1) | (c2 >> 63);
    let d4 = (c4 << 1) | (c3 >> 63);

    let s0 = a0 * a0;
    let t0 = s0 as u64;
    let u1 = (d1 as u128) + (s0 >> 64);
    let t1 = u1 as u64;

    let s1 = a1 * a1;
    let u2 = (d2 as u128) + (s1 as u64 as u128) + (u1 >> 64);
    let t2 = u2 as u64;
    let u3 = (d3 as u128) + (s1 >> 64) + (u2 >> 64);
    let t3 = u3 as u64;

    let t4 = a[2]
        .wrapping_mul(a[2])
        .wrapping_add(d4)
        .wrapping_add((u3 >> 64) as u64);
    [t0, t1, t2, t3, t4]
}

#[inline(always)]
fn sub_wide_5(a: [u64; 5], b: [u64; 5]) -> [u64; 5] {
    let (d0, b0) = a[0].overflowing_sub(b[0]);
    let (d1, b1a) = a[1].overflowing_sub(b[1]);
    let (d1, b1b) = d1.overflowing_sub(b0 as u64);
    let (d2, b2a) = a[2].overflowing_sub(b[2]);
    let (d2, b2b) = d2.overflowing_sub((b1a | b1b) as u64);
    let (d3, b3a) = a[3].overflowing_sub(b[3]);
    let (d3, b3b) = d3.overflowing_sub((b2a | b2b) as u64);
    let d4 = a[4].wrapping_sub(b[4]).wrapping_sub((b3a | b3b) as u64);
    [d0, d1, d2, d3, d4]
}

#[inline(always)]
fn sub_wide_5_padded(p0: [u64; 5], p1: [u64; 5], pad2: u64, pad4: u64) -> [u64; 5] {
    let (s2, c2) = p0[2].overflowing_add(pad2);
    let (s3, c3a) = p0[3].overflowing_add(u64::MAX);
    let (s3, c3b) = s3.overflowing_add(c2 as u64);
    let s4 = p0[4].wrapping_add(pad4).wrapping_add((c3a | c3b) as u64);
    sub_wide_5([p0[0], p0[1], s2, s3, s4], p1)
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Default)]
pub struct Fp136(pub [u64; 3]);

impl Fp136 {
    pub const ZERO: Self = Self([0, 0, 0]);
    pub const ONE: Self = Self(R1);

    #[inline(always)]
    pub fn is_zero(self) -> bool {
        (self.0[0] | self.0[1] | self.0[2]) == 0
    }

    /// Truly constant-time branchless reduction for `0 <= r < 2*P`:
    /// Since `P = 0xe6 * 2^128 - 1`, `r >= P <=> r + 1 >= 0xe6 * 2^128`
    /// and `r - P = (r + 1) - 0xe6 * 2^128`!
    #[inline(always)]
    fn sub_p_if_ge_branchless(r: [u64; 3]) -> Self {
        let (d0, c0) = r[0].overflowing_add(1);
        let (d1, c1) = r[1].overflowing_add(c0 as u64);
        let d2 = r[2].wrapping_add(c1 as u64);
        let (d2_sub, borrow) = d2.overflowing_sub(0xe6);
        let mask = (borrow as u64).wrapping_sub(1);
        Self([
            (d0 & mask) | (r[0] & !mask),
            (d1 & mask) | (r[1] & !mask),
            (d2_sub & mask) | (r[2] & !mask),
        ])
    }

    #[inline(always)]
    fn sub_p_if_ge_unlikely(r: [u64; 3]) -> Self {
        Self::sub_p_if_ge_branchless(r)
    }

    /// Unreduced 3-step `0xe6` Montgomery reduction on `[0, 2^320)` -> `[0, 2*P)` (ZERO final sub_p!).
    #[inline(always)]
    fn mont_reduce_5_raw(t: [u64; 5]) -> Self {
        const P2_P1: u128 = 0xe6;
        let u2 = (t[2] as u128) + (t[0] as u128) * P2_P1;
        let u3 = (t[3] as u128) + (t[1] as u128) * P2_P1 + (u2 >> 64);
        let u4 = (t[4] as u128) + ((u2 as u64) as u128) * P2_P1 + (u3 >> 64);
        Self([u3 as u64, u4 as u64, (u4 >> 64) as u64])
    }

    /// Unreduced Montgomery multiply on `[0, 2*P)` -> `[0, 2*P)` (ZERO final sub_p!).
    /// Used inside exponentiation chains (134S + 16M) with ONE final reduction at the end!
    #[inline(always)]
    fn mul_raw(self, rhs: Self) -> Self {
        Self::mont_reduce_5_raw(mul_wide_5_portable(self.0, rhs.0))
    }

    /// Unreduced Montgomery squaring on `[0, 2*P)` -> `[0, 2*P)` (ZERO final sub_p!).
    #[inline(always)]
    fn sqr_raw(self) -> Self {
        Self::mont_reduce_5_raw(sqr_wide_5_portable(self.0))
    }

    /// Exact reduction of ANY 3-limb `[s0, s1, s2]` mod `P = 230 * 2^128 - 1`:
    /// Since `230 * 2^128 == 1 (mod P)`, write `s2 = 230 * q + r2` -> `[s0, s1, r2] + q < 2*P`.
    #[inline(always)]
    pub fn reduce_3limb(s: [u64; 3]) -> Self {
        let q = s[2] / 230;
        let r2 = s[2] % 230;
        let (d0, c0) = s[0].overflowing_add(q);
        let (d1, c1) = s[1].overflowing_add(c0 as u64);
        let d2 = r2 + (c1 as u64);
        Self::sub_p_if_ge_unlikely([d0, d1, d2])
    }

    /// Specialized 3-step Montgomery reduction for `P = 230 * 2^128 - 1` (`R = 2^192`).
    /// Exact for ALL 320-bit inputs `t: [u64; 5]` (since `T < 2^320 < 2^192 * P`)!
    /// Requires ONLY 3 multiplies by the 8-bit constant `0xe6 = 230` and 3 u128 additions!
    #[inline(always)]
    pub(crate) fn mont_reduce_5(t: [u64; 5]) -> Self {
        Self::sub_p_if_ge_unlikely(Self::mont_reduce_5_raw(t).0)
    }

    #[inline(always)]
    pub fn mul(self, rhs: Self) -> Self {
        Self::mont_reduce_5(mul_wide_5_portable(self.0, rhs.0))
    }

    #[inline(always)]
    pub fn sqr(self) -> Self {
        Self::mont_reduce_5(sqr_wide_5_portable(self.0))
    }

    /// Raw unreduced product of two 3-limb values with `a[2], b[2] < 2^16` followed by Mont reduction.
    #[inline(always)]
    pub(crate) fn mul_unreduced_mont(a: [u64; 3], b: [u64; 3]) -> Self {
        Self::mont_reduce_5(mul_wide_5_portable(a, b))
    }

    #[inline(always)]
    pub fn from_u64(v: u64) -> Self {
        Self([v, 0, 0]).mul(Self(R2))
    }

    #[inline(always)]
    pub fn from_raw(limbs: [u64; 3]) -> Self {
        Self(limbs).mul(Self(R2))
    }

    #[inline(always)]
    pub fn to_canonical(self) -> [u64; 3] {
        Self::mont_reduce_5([self.0[0], self.0[1], self.0[2], 0, 0]).0
    }

    #[inline(always)]
    pub fn add(self, rhs: Self) -> Self {
        Self::sub_p_if_ge_branchless(add3_unreduced(self.0, rhs.0))
    }

    #[inline(always)]
    pub fn sub(self, rhs: Self) -> Self {
        let (d0, b0) = self.0[0].overflowing_sub(rhs.0[0]);
        let (d1, b1a) = self.0[1].overflowing_sub(rhs.0[1]);
        let (d1, b1b) = d1.overflowing_sub(b0 as u64);
        let (d2, b2) = self.0[2].overflowing_sub(rhs.0[2].wrapping_add((b1a | b1b) as u64));
        let mask = (b2 as u64).wrapping_neg();
        // [d0, d1, d2] + P = ([d0, d1, d2] - 1) + 0xe6 * 2^128
        let (r0, bb0) = d0.overflowing_sub(1);
        let (r1, bb1) = d1.overflowing_sub(bb0 as u64);
        let r2 = d2.wrapping_add(0xe6).wrapping_sub(bb1 as u64);
        Self([
            (r0 & mask) | (d0 & !mask),
            (r1 & mask) | (d1 & !mask),
            (r2 & mask) | (d2 & !mask),
        ])
    }

    /// Ultra-fast branchless negation exploiting `P = [u64::MAX, u64::MAX, 0xe5]`: ZERO borrows!
    #[inline(always)]
    pub fn neg(self) -> Self {
        let nz = self.0[0] | self.0[1] | self.0[2];
        let mask = ((nz != 0) as u64).wrapping_neg();
        Self([
            (!self.0[0]) & mask,
            (!self.0[1]) & mask,
            0xe5u64.wrapping_sub(self.0[2]) & mask,
        ])
    }

    #[inline(always)]
    pub fn double(self) -> Self {
        Self::sub_p_if_ge_branchless(shl1_3(self.0))
    }

    /// Direct scalar multiplication `(x * R) * k = (k * x) * R (mod P)` with ZERO Montgomery muls!
    #[inline]
    pub fn mul_u64(self, k: u64) -> Self {
        let kk = k as u128;
        let p0 = (self.0[0] as u128) * kk;
        let p1 = (self.0[1] as u128) * kk + (p0 >> 64);
        let (q, r2) = if k < (1u64 << 55) {
            let s2 = self.0[2].wrapping_mul(k).wrapping_add((p1 >> 64) as u64);
            (s2 / 230, s2 % 230)
        } else {
            let p2 = (self.0[2] as u128) * kk + (p1 >> 64);
            ((p2 / 230) as u64, (p2 % 230) as u64)
        };
        let (d0, c0) = (p0 as u64).overflowing_add(q);
        let (d1, c1) = (p1 as u64).overflowing_add(c0 as u64);
        let d2 = r2 + (c1 as u64);
        Self::sub_p_if_ge_unlikely([d0, d1, d2])
    }

    #[inline]
    pub fn mul_i64(self, k: i64) -> Self {
        match k {
            0 => Self::ZERO,
            1 => self,
            -1 => self.neg(),
            2 => self.double(),
            -2 => self.double().neg(),
            4 => self.double().double(),
            -4 => self.double().double().neg(),
            _ if k > 0 => self.mul_u64(k as u64),
            _ => self.mul_u64(k.unsigned_abs()).neg(),
        }
    }

    /// Optimal 10-mul addition chain for x^{2^127 - 1} in [0, 2*P): ONLY 126S + 10M, ZERO sub_p!
    #[inline]
    fn pow_2m1_127_raw(self) -> Self {
        #[inline(always)]
        fn sqr_n(mut v: Fp136, n: usize) -> Fp136 {
            for _ in 0..n {
                v = v.sqr_raw();
            }
            v
        }
        let x1 = self;                          // 2^1 - 1
        let x2 = x1.sqr_raw().mul_raw(x1);      // 2^2 - 1
        let x3 = x2.sqr_raw().mul_raw(x1);      // 2^3 - 1
        let x6 = sqr_n(x3, 3).mul_raw(x3);      // 2^6 - 1
        let x12 = sqr_n(x6, 6).mul_raw(x6);     // 2^12 - 1
        let x15 = sqr_n(x12, 3).mul_raw(x3);    // 2^15 - 1
        let x30 = sqr_n(x15, 15).mul_raw(x15);  // 2^30 - 1
        let x60 = sqr_n(x30, 30).mul_raw(x30);  // 2^60 - 1
        let x63 = sqr_n(x60, 3).mul_raw(x3);    // 2^63 - 1
        let x126 = sqr_n(x63, 63).mul_raw(x63); // 2^126 - 1
        x126.sqr_raw().mul_raw(x1)              // 2^127 - 1
    }

    /// Ultra-fast (p - 3) / 4 = 115 * 2^127 - 1: 132S + 15M, ZERO intermediate sub_p!
    #[inline]
    pub fn pow_pm3d4(self) -> Self {
        let x127 = self.pow_2m1_127_raw();
        let y = x127.mul_raw(self);
        let y2 = y.sqr_raw();
        let y16 = y2.sqr_raw().sqr_raw().sqr_raw();
        let y32 = y16.sqr_raw();
        let y64 = y32.sqr_raw();
        Self::sub_p_if_ge_branchless(y64.mul_raw(y32).mul_raw(y16).mul_raw(y2).mul_raw(x127).0)
    }

    /// Ultra-fast (p + 1) / 4 = 115 * 2^127 power: ONLY 133S + 4M, ZERO intermediate sub_p!
    #[inline]
    pub fn pow_pp1d4(self) -> Self {
        let mut y = self;
        for _ in 0..127 {
            y = y.sqr_raw();
        }
        let y2 = y.sqr_raw();
        let y3 = y2.mul_raw(y);
        let y16 = y2.sqr_raw().sqr_raw().sqr_raw();
        let y32 = y16.sqr_raw();
        let y64 = y32.sqr_raw();
        Self::sub_p_if_ge_branchless(y64.mul_raw(y32).mul_raw(y16).mul_raw(y3).0)
    }

    /// 4-bit fixed-window exponentiation for arbitrary 136-bit exponent (ZERO intermediate sub_p!).
    pub fn pow_limbs_w4(self, exp: [u64; 3]) -> Self {
        let mut tbl = [Self::ONE; 16];
        tbl[1] = self;
        for i in 2..16 {
            tbl[i] = tbl[i - 1].mul_raw(self);
        }
        let mut acc = Self::ONE;
        let mut started = false;
        let top_limb = if exp[2] != 0 { 2 } else if exp[1] != 0 { 1 } else { 0 };
        for limb_idx in (0..=top_limb).rev() {
            let w = exp[limb_idx];
            let start_nib = if limb_idx == top_limb {
                (63 - w.leading_zeros() as usize) / 4
            } else {
                15
            };
            for nib in (0..=start_nib).rev() {
                if started {
                    acc = acc.sqr_raw().sqr_raw().sqr_raw().sqr_raw();
                }
                let d = ((w >> (nib * 4)) & 0xf) as usize;
                if d != 0 {
                    acc = if started { acc.mul_raw(tbl[d]) } else { tbl[d] };
                    started = true;
                }
            }
        }
        Self::sub_p_if_ge_branchless(acc.0)
    }

    /// Ultra-fast F_p inversion x^{p-2} = (x^{(p-3)/4})^4 * x: ONLY 134S + 16M, ONE sub_p!
    #[inline]
    pub fn inv(self) -> Self {
        let x127 = self.pow_2m1_127_raw();
        let y = x127.mul_raw(self);
        let y2 = y.sqr_raw();
        let y16 = y2.sqr_raw().sqr_raw().sqr_raw();
        let y32 = y16.sqr_raw();
        let y64 = y32.sqr_raw();
        let pm3d4 = y64.mul_raw(y32).mul_raw(y16).mul_raw(y2).mul_raw(x127);
        Self::sub_p_if_ge_branchless(pm3d4.sqr_raw().sqr_raw().mul_raw(self).0)
    }

    /// 2-way ILP pow_pp1d4 (ZERO intermediate sub_p!)
    #[inline]
    pub fn pow_pp1d4_2(mut y: [Self; 2]) -> [Self; 2] {
        for _ in 0..127 {
            y[0] = y[0].sqr_raw();
            y[1] = y[1].sqr_raw();
        }
        let y2 = [y[0].sqr_raw(), y[1].sqr_raw()];
        let y3 = [y2[0].mul_raw(y[0]), y2[1].mul_raw(y[1])];
        let mut y16 = y2;
        for _ in 0..3 {
            y16[0] = y16[0].sqr_raw();
            y16[1] = y16[1].sqr_raw();
        }
        let y32 = [y16[0].sqr_raw(), y16[1].sqr_raw()];
        let y64 = [y32[0].sqr_raw(), y32[1].sqr_raw()];
        let a = [y64[0].mul_raw(y32[0]), y64[1].mul_raw(y32[1])];
        let b = [y16[0].mul_raw(y3[0]), y16[1].mul_raw(y3[1])];
        [
            Self::sub_p_if_ge_branchless(a[0].mul_raw(b[0]).0),
            Self::sub_p_if_ge_branchless(a[1].mul_raw(b[1]).0),
        ]
    }

    /// 2-way ILP pow_pm3d4 (10-mul chain, ZERO intermediate sub_p!)
    #[inline]
    pub fn pow_pm3d4_2(x1: [Self; 2]) -> [Self; 2] {
        #[inline(always)]
        fn sqr2_n(mut v: [Fp136; 2], n: usize) -> [Fp136; 2] {
            for _ in 0..n {
                v[0] = v[0].sqr_raw();
                v[1] = v[1].sqr_raw();
            }
            v
        }
        #[inline(always)]
        fn mul2(a: [Fp136; 2], b: [Fp136; 2]) -> [Fp136; 2] {
            [a[0].mul_raw(b[0]), a[1].mul_raw(b[1])]
        }
        let x2 = mul2(sqr2_n(x1, 1), x1);
        let x3 = mul2(sqr2_n(x2, 1), x1);
        let x6 = mul2(sqr2_n(x3, 3), x3);
        let x12 = mul2(sqr2_n(x6, 6), x6);
        let x15 = mul2(sqr2_n(x12, 3), x3);
        let x30 = mul2(sqr2_n(x15, 15), x15);
        let x60 = mul2(sqr2_n(x30, 30), x30);
        let x63 = mul2(sqr2_n(x60, 3), x3);
        let x126 = mul2(sqr2_n(x63, 63), x63);
        let x127 = mul2(sqr2_n(x126, 1), x1);
        let y = mul2(x127, x1);
        let y2 = sqr2_n(y, 1);
        let y16 = sqr2_n(y2, 3);
        let y32 = sqr2_n(y16, 1);
        let y64 = sqr2_n(y32, 1);
        let a = mul2(y64, y32);
        let b = mul2(y16, y2);
        let r = mul2(mul2(a, b), x127);
        [Self::sub_p_if_ge_branchless(r[0].0), Self::sub_p_if_ge_branchless(r[1].0)]
    }

    /// 4-way ILP pow_pp1d4 (ZERO intermediate sub_p!)
    #[inline]
    pub fn pow_pp1d4_4(mut y: [Self; 4]) -> [Self; 4] {
        for _ in 0..127 {
            y[0] = y[0].sqr_raw();
            y[1] = y[1].sqr_raw();
            y[2] = y[2].sqr_raw();
            y[3] = y[3].sqr_raw();
        }
        let y2 = [y[0].sqr_raw(), y[1].sqr_raw(), y[2].sqr_raw(), y[3].sqr_raw()];
        let y3 = [y2[0].mul_raw(y[0]), y2[1].mul_raw(y[1]), y2[2].mul_raw(y[2]), y2[3].mul_raw(y[3])];
        let mut y16 = y2;
        for _ in 0..3 {
            y16[0] = y16[0].sqr_raw();
            y16[1] = y16[1].sqr_raw();
            y16[2] = y16[2].sqr_raw();
            y16[3] = y16[3].sqr_raw();
        }
        let y32 = [y16[0].sqr_raw(), y16[1].sqr_raw(), y16[2].sqr_raw(), y16[3].sqr_raw()];
        let y64 = [y32[0].sqr_raw(), y32[1].sqr_raw(), y32[2].sqr_raw(), y32[3].sqr_raw()];
        let a = [y64[0].mul_raw(y32[0]), y64[1].mul_raw(y32[1]), y64[2].mul_raw(y32[2]), y64[3].mul_raw(y32[3])];
        let b = [y16[0].mul_raw(y3[0]), y16[1].mul_raw(y3[1]), y16[2].mul_raw(y3[2]), y16[3].mul_raw(y3[3])];
        [
            Self::sub_p_if_ge_branchless(a[0].mul_raw(b[0]).0),
            Self::sub_p_if_ge_branchless(a[1].mul_raw(b[1]).0),
            Self::sub_p_if_ge_branchless(a[2].mul_raw(b[2]).0),
            Self::sub_p_if_ge_branchless(a[3].mul_raw(b[3]).0),
        ]
    }

    /// 4-way ILP pow_pm3d4 (10-mul chain, ZERO intermediate sub_p!)
    #[inline]
    pub fn pow_pm3d4_4(x1: [Self; 4]) -> [Self; 4] {
        #[inline(always)]
        fn sqr4_n(mut v: [Fp136; 4], n: usize) -> [Fp136; 4] {
            for _ in 0..n {
                v[0] = v[0].sqr_raw();
                v[1] = v[1].sqr_raw();
                v[2] = v[2].sqr_raw();
                v[3] = v[3].sqr_raw();
            }
            v
        }
        #[inline(always)]
        fn mul4(a: [Fp136; 4], b: [Fp136; 4]) -> [Fp136; 4] {
            [a[0].mul_raw(b[0]), a[1].mul_raw(b[1]), a[2].mul_raw(b[2]), a[3].mul_raw(b[3])]
        }
        let x2 = mul4(sqr4_n(x1, 1), x1);
        let x3 = mul4(sqr4_n(x2, 1), x1);
        let x6 = mul4(sqr4_n(x3, 3), x3);
        let x12 = mul4(sqr4_n(x6, 6), x6);
        let x15 = mul4(sqr4_n(x12, 3), x3);
        let x30 = mul4(sqr4_n(x15, 15), x15);
        let x60 = mul4(sqr4_n(x30, 30), x30);
        let x63 = mul4(sqr4_n(x60, 3), x3);
        let x126 = mul4(sqr4_n(x63, 63), x63);
        let x127 = mul4(sqr4_n(x126, 1), x1);
        let y = mul4(x127, x1);
        let y2 = sqr4_n(y, 1);
        let y16 = sqr4_n(y2, 3);
        let y32 = sqr4_n(y16, 1);
        let y64 = sqr4_n(y32, 1);
        let a = mul4(y64, y32);
        let b = mul4(y16, y2);
        let r = mul4(mul4(a, b), x127);
        [
            Self::sub_p_if_ge_branchless(r[0].0),
            Self::sub_p_if_ge_branchless(r[1].0),
            Self::sub_p_if_ge_branchless(r[2].0),
            Self::sub_p_if_ge_branchless(r[3].0),
        ]
    }
}

#[allow(non_camel_case_types)]
#[derive(Copy, Clone, Debug, PartialEq, Eq, Default)]
pub struct Fp136_2 {
    pub c0: Fp136,
    pub c1: Fp136,
}

impl Fp136_2 {
    pub fn new_raw(c0: [u64; 3], c1: [u64; 3]) -> Self {
        Self { c0: Fp136::from_raw(c0), c1: Fp136::from_raw(c1) }
    }

    /// Lazy 16-point Walsh-Hadamard transform with ZERO mod-p reductions across all 4 stages!
    /// Inputs must be canonical `[0, P)`; outputs have unreduced coordinates strictly `< 16*P`
    /// and can be fed DIRECTLY into `Fp136_2::sqr_lazy`, `Fp136_2::mul_lazy_canon`, or `reduce_lazy`!
    #[inline(always)]
    pub fn hadamard_16_lazy(mut x: [Self; 16]) -> [Self; 16] {
        #[inline(always)]
        fn bfly(u: Fp136_2, v: Fp136_2, kp: [u64; 3]) -> (Fp136_2, Fp136_2) {
            (
                Fp136_2 {
                    c0: Fp136(add3_unreduced(u.c0.0, v.c0.0)),
                    c1: Fp136(add3_unreduced(u.c1.0, v.c1.0)),
                },
                Fp136_2 {
                    c0: Fp136(sub3_biased(u.c0.0, v.c0.0, kp)),
                    c1: Fp136(sub3_biased(u.c1.0, v.c1.0, kp)),
                },
            )
        }
        // Stage 0 (step = 1, inputs < P -> outputs < 2P)
        let mut i = 0;
        while i < 16 {
            let (a, b) = bfly(x[i], x[i + 1], P);
            x[i] = a;
            x[i + 1] = b;
            i += 2;
        }
        // Stage 1 (step = 2, inputs < 2P -> outputs < 4P)
        let mut i = 0;
        while i < 16 {
            for j in i..(i + 2) {
                let (a, b) = bfly(x[j], x[j + 2], P2);
                x[j] = a;
                x[j + 2] = b;
            }
            i += 4;
        }
        // Stage 2 (step = 4, inputs < 4P -> outputs < 8P)
        let mut i = 0;
        while i < 16 {
            for j in i..(i + 4) {
                let (a, b) = bfly(x[j], x[j + 4], P4);
                x[j] = a;
                x[j + 4] = b;
            }
            i += 8;
        }
        // Stage 3 (step = 8, inputs < 8P -> outputs < 16P)
        for j in 0..8 {
            let (a, b) = bfly(x[j], x[j + 8], P8);
            x[j] = a;
            x[j + 8] = b;
        }
        x
    }

    /// Canonical 16-point Walsh-Hadamard transform: runs lazy 4-stage WHT + single final reduction!
    #[inline(always)]
    pub fn hadamard_16_canon(x: [Self; 16]) -> [Self; 16] {
        let mut h = Self::hadamard_16_lazy(x);
        for i in 0..16 {
            h[i] = h[i].reduce_lazy();
        }
        h
    }

    /// Reduce an unreduced `Fp136_2` (e.g. from lazy WHT-16, coordinates < 16*P) back to canonical `[0, P)`.
    #[inline(always)]
    pub fn reduce_lazy(self) -> Self {
        Self {
            c0: Fp136::reduce_3limb(self.c0.0),
            c1: Fp136::reduce_3limb(self.c1.0),
        }
    }

    /// Exact squaring of an unreduced `Fp136_2` with coordinates `< 16*P`, returning canonical `[0, P)`.
    /// Saves ALL 16*2 reductions between `hadamard_16_lazy` and `sqr_16`!
    #[inline(always)]
    pub fn sqr_lazy(self) -> Self {
        let a0 = self.c0.0;
        let a1 = self.c1.0;
        let t0 = add3_unreduced(a0, a1);   // < 32*P (< 2^13 in limb 2)
        let t1 = sub3_biased(a0, a1, P16); // < 32*P
        let a0x2 = shl1_3(a0);             // < 32*P
        Self {
            c0: Fp136::mul_unreduced_mont(t0, t1),
            c1: Fp136::mul_unreduced_mont(a0x2, a1),
        }
    }

    /// Exact product of unreduced `a < 16*P` and canonical `b < P`, returning canonical `[0, P)`.
    /// Uses lazy Karatsuba with ONLY 2 `mont_reduce_5` calls!
    #[inline(always)]
    pub fn mul_lazy_canon(self, rhs: Self) -> Self {
        let a0 = self.c0.0;
        let a1 = self.c1.0;
        let b0 = rhs.c0.0;
        let b1 = rhs.c1.0;
        let sa = add3_unreduced(a0, a1); // < 32*P
        let sb = add3_unreduced(b0, b1); // < 2*P
        let p0 = mul_wide_5_portable(a0, b0);     // < 16*P^2
        let p1 = mul_wide_5_portable(a1, b1);     // < 16*P^2
        let p2 = mul_wide_5_portable(sa, sb);     // < 64*P^2
        // M_PAD_16 = 4096 * 2^128 * P = 0xe6000 * 2^256 - 0x1000 * 2^128 > 16*P^2
        let d0 = sub_wide_5_padded(p0, p1, 0xffff_ffff_ffff_f000, 0x000e_5fff);
        let d1 = sub_wide_5(sub_wide_5(p2, p0), p1);
        Self {
            c0: Fp136::mont_reduce_5(d0),
            c1: Fp136::mont_reduce_5(d1),
        }
    }

    /// Exact norm `c0^2 + c1^2` using ONE fused `mont_reduce_5` instead of two!
    #[inline(always)]
    pub fn norm_fp(self) -> Fp136 {
        let p0 = sqr_wide_5_portable(self.c0.0);
        let p1 = sqr_wide_5_portable(self.c1.0);
        let (s0, c0) = p0[0].overflowing_add(p1[0]);
        let (s1, c1a) = p0[1].overflowing_add(p1[1]);
        let (s1, c1b) = s1.overflowing_add(c0 as u64);
        let (s2, c2a) = p0[2].overflowing_add(p1[2]);
        let (s2, c2b) = s2.overflowing_add((c1a | c1b) as u64);
        let (s3, c3a) = p0[3].overflowing_add(p1[3]);
        let (s3, c3b) = s3.overflowing_add((c2a | c2b) as u64);
        let s4 = p0[4].wrapping_add(p1[4]).wrapping_add((c3a | c3b) as u64);
        Fp136::mont_reduce_5([s0, s1, s2, s3, s4])
    }

    /// Ultra-fast addition chain for self^{(p + 2)/3} = self^{0x4c_aaaa...aaab}: 146S + 14M!
    #[inline]
    fn pow_pp2d3(self) -> Self {
        #[inline(always)]
        fn sqr_n(mut v: Fp136_2, n: usize) -> Fp136_2 {
            for _ in 0..n {
                v = v.sqr();
            }
            v
        }
        let s2 = self.sqr();                    // 2
        let s4 = s2.sqr();                      // 4
        let s8 = s4.sqr();                      // 8
        let aa = s8.mul(s2);                    // 0xa
        let a8 = sqr_n(aa, 4).mul(aa);          // 0xaa
        let a16 = sqr_n(a8, 8).mul(a8);         // 0xaaaa
        let s16 = s8.sqr();                     // 16
        let s19 = s16.mul(s2).mul(self);        // 19 = 0x13
        let mut acc = s19.sqr().sqr();          // 76 = 0x4c
        for _ in 0..8 {
            acc = sqr_n(acc, 16).mul(a16);
        }
        acc.mul(self)
    }

    /// 2-way ILP batch square root in F_{p^2} (used in Ferrari quartic solver!).
    #[inline]
    pub fn sqrt_batch_2_impl(vals: [Self; 2]) -> Option<[Self; 2]> {
        if vals[0].c1.is_zero() || vals[1].c1.is_zero() {
            return Some([vals[0].sqrt()?, vals[1].sqrt()?]);
        }
        let norms = [vals[0].norm_fp(), vals[1].norm_fp()];
        let rs = Fp136::pow_pp1d4_2(norms);
        let inv2 = Fp136(INV2_M);
        let mut us = [Fp136::ZERO; 2];
        for i in 0..2 {
            if rs[i].sqr() != norms[i] {
                return None;
            }
            let mut u = vals[i].c0.add(rs[i]).mul(inv2);
            if u.is_zero() {
                u = vals[i].c0.sub(rs[i]).mul(inv2);
            }
            us[i] = u;
        }
        let vs = Fp136::pow_pm3d4_2(us);
        let mut out = [Self::ZERO; 2];
        for i in 0..2 {
            let x = us[i].mul(vs[i]);
            if x.sqr() == us[i] {
                let y = vals[i].c1.mul(inv2).mul(vs[i]);
                out[i] = Self { c0: x, c1: y };
            } else {
                let x2 = vals[i].c1.neg().mul(inv2).mul(vs[i]);
                out[i] = Self { c0: x2, c1: x };
            }
        }
        Some(out)
    }

    /// 4-way ILP batch square root in F_{p^2}: computes 4 independent sqrts simultaneously
    /// across M4 Pro's 4 multiplier pipelines!
    #[inline]
    pub fn sqrt_batch_4(vals: [Self; 4]) -> Option<[Self; 4]> {
        if vals[0].c1.is_zero() || vals[1].c1.is_zero() || vals[2].c1.is_zero() || vals[3].c1.is_zero() {
            return Some([vals[0].sqrt()?, vals[1].sqrt()?, vals[2].sqrt()?, vals[3].sqrt()?]);
        }
        let norms = [
            vals[0].norm_fp(),
            vals[1].norm_fp(),
            vals[2].norm_fp(),
            vals[3].norm_fp(),
        ];
        let rs = Fp136::pow_pp1d4_4(norms);
        let inv2 = Fp136(INV2_M);
        let mut us = [Fp136::ZERO; 4];
        for i in 0..4 {
            if rs[i].sqr() != norms[i] {
                return None;
            }
            let mut u = vals[i].c0.add(rs[i]).mul(inv2);
            if u.is_zero() {
                u = vals[i].c0.sub(rs[i]).mul(inv2);
            }
            us[i] = u;
        }
        let vs = Fp136::pow_pm3d4_4(us);
        let mut out = [Self::ZERO; 4];
        for i in 0..4 {
            let x = us[i].mul(vs[i]);
            if x.sqr() == us[i] {
                let y = vals[i].c1.mul(inv2).mul(vs[i]);
                out[i] = Self { c0: x, c1: y };
            } else {
                let x2 = vals[i].c1.neg().mul(inv2).mul(vs[i]);
                out[i] = Self { c0: x2, c1: x };
            }
        }
        Some(out)
    }
}

impl FieldExt2 for Fp136_2 {
    const ZERO: Self = Self { c0: Fp136::ZERO, c1: Fp136::ZERO };
    const ONE: Self = Self { c0: Fp136::ONE, c1: Fp136::ZERO };
    const NAME: &'static str = "P136_C115 (115*2^129 - 1, v2=129, c=115, lazy-Karatsuba + 0-loop norm-cbrt)";
    const BYTE_LEN: usize = 34;

    #[inline(always)]
    fn from_u64(v: u64) -> Self {
        Self { c0: Fp136::from_u64(v), c1: Fp136::ZERO }
    }
    #[inline(always)]
    fn imag_unit() -> Self {
        Self { c0: Fp136::ZERO, c1: Fp136::ONE }
    }
    #[inline(always)]
    fn is_zero(self) -> bool {
        self.c0.is_zero() && self.c1.is_zero()
    }
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        Self { c0: self.c0.add(rhs.c0), c1: self.c1.add(rhs.c1) }
    }
    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        Self { c0: self.c0.sub(rhs.c0), c1: self.c1.sub(rhs.c1) }
    }
    #[inline(always)]
    fn neg(self) -> Self {
        Self { c0: self.c0.neg(), c1: self.c1.neg() }
    }
    #[inline(always)]
    fn double(self) -> Self {
        Self { c0: self.c0.double(), c1: self.c1.double() }
    }
    /// Lazy-reduction Karatsuba F_{p^2} multiplication: ONLY 3 wide muls + 2 mont_reduce_5!
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        let a0 = self.c0.0;
        let a1 = self.c1.0;
        let b0 = rhs.c0.0;
        let b1 = rhs.c1.0;
        let sa = add3_unreduced(a0, a1); // < 2*P
        let sb = add3_unreduced(b0, b1); // < 2*P
        let p0 = mul_wide_5_portable(a0, b0);     // < P^2
        let p1 = mul_wide_5_portable(a1, b1);     // < P^2
        let p2 = mul_wide_5_portable(sa, sb);     // < 4*P^2
        // M_PAD = 256 * 2^128 * P = 0xe600 * 2^256 - 0x100 * 2^128 > P^2
        let d0 = sub_wide_5_padded(p0, p1, 0xffff_ffff_ffff_ff00, 0x0000_e5ff);
        let d1 = sub_wide_5(sub_wide_5(p2, p0), p1);
        Self {
            c0: Fp136::mont_reduce_5(d0),
            c1: Fp136::mont_reduce_5(d1),
        }
    }
    /// Lazy-reduction F_{p^2} squaring: ONLY 2 fused unreduced Mont muls (ZERO intermediate reductions)!
    #[inline(always)]
    fn sqr(self) -> Self {
        let a0 = self.c0.0;
        let a1 = self.c1.0;
        let t0 = add3_unreduced(a0, a1); // < 2*P
        let t1 = sub3_biased(a0, a1, P); // < 2*P
        let a0x2 = shl1_3(a0);           // < 2*P
        Self {
            c0: Fp136::mul_unreduced_mont(t0, t1),
            c1: Fp136::mul_unreduced_mont(a0x2, a1),
        }
    }
    #[inline]
    fn mul_i64(self, k: i64) -> Self {
        Self { c0: self.c0.mul_i64(k), c1: self.c1.mul_i64(k) }
    }
    #[inline(always)]
    fn inv(self) -> Self {
        let norm = self.norm_fp();
        let inorm = norm.inv();
        Self { c0: self.c0.mul(inorm), c1: self.c1.neg().mul(inorm) }
    }
    #[inline(always)]
    fn frob(self) -> Self {
        Self { c0: self.c0, c1: self.c1.neg() }
    }

    fn sqrt(self) -> Option<Self> {
        if self.c1.is_zero() {
            if self.c0.is_zero() {
                return Some(Self::ZERO);
            }
            let x = self.c0.pow_pp1d4();
            if x.sqr() == self.c0 {
                return Some(Self { c0: x, c1: Fp136::ZERO });
            } else {
                return Some(Self { c0: Fp136::ZERO, c1: x });
            }
        }
        let norm = self.norm_fp();
        let r = norm.pow_pp1d4();
        if r.sqr() != norm {
            return None;
        }
        let inv2 = Fp136(INV2_M);
        let mut u = self.c0.add(r).mul(inv2);
        if u.is_zero() {
            u = self.c0.sub(r).mul(inv2);
        }
        let v = u.pow_pm3d4();
        let x = u.mul(v);
        if x.sqr() == u {
            let y = self.c1.mul(inv2).mul(v);
            Some(Self { c0: x, c1: y })
        } else {
            let x2 = self.c1.neg().mul(inv2).mul(v);
            Some(Self { c0: x2, c1: x })
        }
    }

    #[inline]
    fn sqrt_batch_2(vals: [Self; 2]) -> Option<[Self; 2]> {
        Self::sqrt_batch_2_impl(vals)
    }

    /// 0-loop norm-reduced cube root for P136_C115 (p == 1 mod 9, v_3(p-1) = 4, 3 \nmid p+1):
    /// Computes (N(a)^{-1})^{EXP_FP_CBRT} = N(a)^{(p-1) - EXP_FP_CBRT} in ONE 4-bit windowed F_p exp
    /// (eliminates na.inv() completely!) + 146S+14M addition chain + 27-entry F_p lookup table!
    fn cbrt(self) -> Option<Self> {
        if self.is_zero() {
            return Some(Self::ZERO);
        }
        let na = self.norm_fp();
        if na.is_zero() {
            return None;
        }
        let r_fp = na.pow_limbs_w4(EXP_FP_CBRT_INV);
        let err = r_fp.sqr().mul(r_fp).mul(na);
        let mut corr_opt: Option<Fp136> = None;
        for k in 0..27 {
            if err.0 == CBRT_Z27_KEYS[k] {
                corr_opt = Some(Fp136(CBRT_Z81_VALS[k]));
                break;
            }
        }
        let corr = corr_opt?;
        let u_cbrt = r_fp.mul(corr);
        let ap = self.pow_pp2d3();
        let r = Self { c0: ap.c0.mul(u_cbrt), c1: ap.c1.mul(u_cbrt) };
        if r.sqr().mul(r) == self {
            Some(r)
        } else {
            None
        }
    }

    #[inline(always)]
    fn omega() -> Self {
        Self { c0: Fp136(OM0_M), c1: Fp136::ZERO }
    }
    #[inline(always)]
    fn omega2() -> Self {
        Self { c0: Fp136(OM2_0_M), c1: Fp136::ZERO }
    }
    #[inline(always)]
    fn inv2() -> Self {
        Self { c0: Fp136(INV2_M), c1: Fp136::ZERO }
    }
    #[inline(always)]
    fn inv3() -> Self {
        Self { c0: Fp136(INV3_M), c1: Fp136::ZERO }
    }
    #[inline(always)]
    fn inv4() -> Self {
        Self { c0: Fp136(INV4_M), c1: Fp136::ZERO }
    }
    #[inline(always)]
    fn inv27() -> Self {
        Self { c0: Fp136(INV27_M), c1: Fp136::ZERO }
    }

    #[inline]
    fn cmp_canonical(self, rhs: Self) -> Ordering {
        let a0 = self.c0.to_canonical();
        let b0 = rhs.c0.to_canonical();
        let ord0 = (a0[2], a0[1], a0[0]).cmp(&(b0[2], b0[1], b0[0]));
        if ord0 != Ordering::Equal {
            return ord0;
        }
        let a1 = self.c1.to_canonical();
        let b1 = rhs.c1.to_canonical();
        (a1[2], a1[1], a1[0]).cmp(&(b1[2], b1[1], b1[0]))
    }

    fn to_bytes_vec(self) -> Vec<u8> {
        let c0 = self.c0.to_canonical();
        let c1 = self.c1.to_canonical();
        let mut out = Vec::with_capacity(34);
        out.extend_from_slice(&c0[0].to_le_bytes());
        out.extend_from_slice(&c0[1].to_le_bytes());
        out.push(c0[2] as u8);
        out.extend_from_slice(&c1[0].to_le_bytes());
        out.extend_from_slice(&c1[1].to_le_bytes());
        out.push(c1[2] as u8);
        out
    }
}
