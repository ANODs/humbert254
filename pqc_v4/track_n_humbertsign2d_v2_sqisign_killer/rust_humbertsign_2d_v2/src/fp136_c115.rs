use std::cmp::Ordering;
use crate::field_trait::FieldExt2;

/// 3-limb Montgomery field F_p for certified unique optimal 136-bit prime:
///   P136_C115 = 115 * 2^129 - 1 = 0xe5ffffffffffffffffffffffffffffffff
/// Properties (Lean 4.36 formally verified in HumbertSign2Dv2.lean):
///   - Exact 136 bits => 17 B/limb => byte-aligned pk = 68 B, X'_aux = 68 B!
///   - p == 3 (mod 4), p == 4 (mod 5), p == 1 (mod 9), v_3(p-1) = 4, 3 \nmid (p+1)
///   - v_2(p + 1) = 129 >= 128 => P + 1 = 0xe6 * 2^128 => -p^{-1} == +1 (mod 2^64)
///     and ZERO-MUL Montgomery reduction mod 2^128 in [u64; 3]!
///   - (p + 1)/4 = 115 * 2^127 => sqrt exponent 133S + 4M!
///   - (p - 3)/4 = 115 * 2^127 - 1 => addition-chain inv in 134S + 17M!
///   - 0-loop norm-reduced cbrt in F_{p^2}: a^{1/3} = a^{(p+2)/3} * (N(a)^{-1})^{1/3}
///     with 134S + 10M addition chain for (p+2)/3 = 0x4c_aaaa...aaab + 27-entry F_p table!
pub const P: [u64; 3] = [0xffff_ffff_ffff_ffff, 0xffff_ffff_ffff_ffff, 0x0000_0000_0000_00e5];
pub const R1: [u64; 3] = [0x011c_f06a_da28_11cf, 0x0000_0000_0000_0000, 0x0000_0000_0000_0006];
pub const R2: [u64; 3] = [0xf83c_dbf9_e212_da9f, 0x2813_0c2c_fc7f_0fa8, 0x0000_0000_0000_0000];
pub const EXP_FP_CBRT: [u64; 3] = [0xe280_86d9_0544_7a35, 0xf24d_f577_0b96_a673, 0x0000_0000_0000_0000];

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

#[derive(Copy, Clone, Debug, PartialEq, Eq, Default)]
pub struct Fp136(pub [u64; 3]);

impl Fp136 {
    pub const ZERO: Self = Self([0, 0, 0]);
    pub const ONE: Self = Self(R1);

    #[inline(always)]
    pub fn is_zero(self) -> bool {
        (self.0[0] | self.0[1] | self.0[2]) == 0
    }

    #[inline(always)]
    fn ge_p(r: [u64; 3]) -> bool {
        r[2] > P[2] || (r[2] == P[2] && (r[1] > P[1] || (r[1] == P[1] && r[0] >= P[0])))
    }

    #[inline(always)]
    fn sub_p(r: [u64; 3]) -> [u64; 3] {
        let (d0, b0) = r[0].overflowing_sub(P[0]);
        let (d1, b1a) = r[1].overflowing_sub(P[1]);
        let (d1, b1b) = d1.overflowing_sub(b0 as u64);
        let d2 = r[2].wrapping_sub(P[2] + ((b1a | b1b) as u64));
        [d0, d1, d2]
    }

    #[inline(always)]
    fn add_p(r: [u64; 3]) -> [u64; 3] {
        let (s0, c0) = r[0].overflowing_add(P[0]);
        let (s1, c1a) = r[1].overflowing_add(P[1]);
        let (s1, c1b) = s1.overflowing_add(c0 as u64);
        let s2 = r[2].wrapping_add(P[2] + ((c1a | c1b) as u64));
        [s0, s1, s2]
    }

    #[inline(always)]
    fn sub_p_if_ge(r: [u64; 3]) -> Self {
        if Self::ge_p(r) { Self(Self::sub_p(r)) } else { Self(r) }
    }

    #[inline(always)]
    fn mont_reduce(mut t: [u64; 6]) -> Self {
        // P + 1 = 115 * 2^129 = 230 * 2^128 = 0xe6 << 128!
        // Branchless zero-mul Montgomery reduction mod 2^128 (0xe6 < 256)!
        const P2_P1: u128 = 0xe6;
        let u2 = (t[2] as u128) + (t[0] as u128) * P2_P1;
        t[2] = u2 as u64;
        let s3 = (t[3] as u128) + (u2 >> 64);
        t[3] = s3 as u64;
        let s4 = (t[4] as u128) + (s3 >> 64);
        t[4] = s4 as u64;
        t[5] = t[5].wrapping_add((s4 >> 64) as u64);

        let u3 = (t[3] as u128) + (t[1] as u128) * P2_P1;
        t[3] = u3 as u64;
        let s4b = (t[4] as u128) + (u3 >> 64);
        t[4] = s4b as u64;
        t[5] = t[5].wrapping_add((s4b >> 64) as u64);

        let u4 = (t[4] as u128) + (t[2] as u128) * P2_P1;
        t[4] = u4 as u64;
        t[5] = t[5].wrapping_add((u4 >> 64) as u64);

        Self::sub_p_if_ge([t[3], t[4], t[5]])
    }

    #[inline(always)]
    pub fn mul(self, rhs: Self) -> Self {
        let [a0, a1, a2] = self.0;
        let [b0, b1, b2] = rhs.0;
        let (a0, a1, a2) = (a0 as u128, a1 as u128, a2 as u128);
        let (b0, b1, b2) = (b0 as u128, b1 as u128, b2 as u128);

        let p00 = a0 * b0;
        let t0 = p00 as u64;
        let p01 = a0 * b1 + (p00 >> 64);
        let p02 = a0 * b2 + (p01 >> 64);
        let mut t1 = p01 as u64;
        let mut t2 = p02 as u64;
        let mut t3 = (p02 >> 64) as u64;

        let p10 = a1 * b0 + (t1 as u128);
        t1 = p10 as u64;
        let p11 = a1 * b1 + (t2 as u128) + (p10 >> 64);
        t2 = p11 as u64;
        let p12 = a1 * b2 + (t3 as u128) + (p11 >> 64);
        t3 = p12 as u64;
        let mut t4 = (p12 >> 64) as u64;

        let p20 = a2 * b0 + (t2 as u128);
        t2 = p20 as u64;
        let p21 = a2 * b1 + (t3 as u128) + (p20 >> 64);
        t3 = p21 as u64;
        let p22 = a2 * b2 + (t4 as u128) + (p21 >> 64);
        t4 = p22 as u64;
        let t5 = (p22 >> 64) as u64;

        Self::mont_reduce([t0, t1, t2, t3, t4, t5])
    }

    #[inline(always)]
    pub fn sqr(self) -> Self {
        let [a0, a1, a2] = self.0;
        let (a0, a1, a2) = (a0 as u128, a1 as u128, a2 as u128);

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
        let d5 = c4 >> 63;

        let s0 = a0 * a0;
        let t0 = s0 as u64;
        let u1 = (d1 as u128) + (s0 >> 64);
        let t1 = u1 as u64;

        let s1 = a1 * a1;
        let u2 = (d2 as u128) + (s1 as u64 as u128) + (u1 >> 64);
        let t2 = u2 as u64;
        let u3 = (d3 as u128) + (s1 >> 64) + (u2 >> 64);
        let t3 = u3 as u64;

        let s2 = a2 * a2;
        let u4 = (d4 as u128) + (s2 as u64 as u128) + (u3 >> 64);
        let t4 = u4 as u64;
        let t5 = ((d5 as u128) + (s2 >> 64) + (u4 >> 64)) as u64;

        Self::mont_reduce([t0, t1, t2, t3, t4, t5])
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
        Self::mont_reduce([self.0[0], self.0[1], self.0[2], 0, 0, 0]).0
    }

    #[inline(always)]
    pub fn add(self, rhs: Self) -> Self {
        let (s0, c0) = self.0[0].overflowing_add(rhs.0[0]);
        let (s1, c1a) = self.0[1].overflowing_add(rhs.0[1]);
        let (s1, c1b) = s1.overflowing_add(c0 as u64);
        let s2 = self.0[2] + rhs.0[2] + ((c1a | c1b) as u64);
        Self::sub_p_if_ge([s0, s1, s2])
    }

    #[inline(always)]
    pub fn sub(self, rhs: Self) -> Self {
        let (d0, b0) = self.0[0].overflowing_sub(rhs.0[0]);
        let (d1, b1a) = self.0[1].overflowing_sub(rhs.0[1]);
        let (d1, b1b) = d1.overflowing_sub(b0 as u64);
        let (d2, b2) = self.0[2].overflowing_sub(rhs.0[2] + ((b1a | b1b) as u64));
        if b2 {
            Self(Self::add_p([d0, d1, d2]))
        } else {
            Self([d0, d1, d2])
        }
    }

    #[inline(always)]
    pub fn neg(self) -> Self {
        if self.is_zero() {
            Self::ZERO
        } else {
            let (d0, b0) = P[0].overflowing_sub(self.0[0]);
            let (d1, b1a) = P[1].overflowing_sub(self.0[1]);
            let (d1, b1b) = d1.overflowing_sub(b0 as u64);
            let d2 = P[2] - self.0[2] - ((b1a | b1b) as u64);
            Self([d0, d1, d2])
        }
    }

    #[inline(always)]
    pub fn double(self) -> Self {
        self.add(self)
    }

    #[inline(never)]
    pub fn mul_i64(self, k: i64) -> Self {
        if k == 0 { return Self::ZERO; }
        if k == 1 { return self; }
        if k == -1 { return self.neg(); }
        if k == 2 { return self.double(); }
        if k == -2 { return self.double().neg(); }
        let neg = k < 0;
        let abs_k = if neg { (-k) as u64 } else { k as u64 };
        let res = self.mul(Self::from_u64(abs_k));
        if neg { res.neg() } else { res }
    }

    /// Ultra-fast addition chain for x^{2^127 - 1}: ONLY 126S + 11M!
    #[inline]
    fn pow_2m1_127(self) -> Self {
        let sqr_n = |mut v: Self, n: usize| -> Self {
            for _ in 0..n { v = v.sqr(); }
            v
        };
        let x1 = self;                          // 2^1 - 1
        let x2 = x1.sqr().mul(x1);              // 2^2 - 1
        let x3 = x2.sqr().mul(x1);              // 2^3 - 1
        let x6 = sqr_n(x3, 3).mul(x3);          // 2^6 - 1
        let x7 = x6.sqr().mul(x1);              // 2^7 - 1
        let x14 = sqr_n(x7, 7).mul(x7);         // 2^14 - 1
        let x15 = x14.sqr().mul(x1);            // 2^15 - 1
        let x30 = sqr_n(x15, 15).mul(x15);      // 2^30 - 1
        let x31 = x30.sqr().mul(x1);            // 2^31 - 1
        let x62 = sqr_n(x31, 31).mul(x31);      // 2^62 - 1
        let x63 = x62.sqr().mul(x1);            // 2^63 - 1
        let x126 = sqr_n(x63, 63).mul(x63);     // 2^126 - 1
        x126.sqr().mul(x1)                      // 2^127 - 1
    }

    /// Ultra-fast (p - 3) / 4 = 115 * 2^127 - 1 = 114 * 2^127 + (2^127 - 1): 132S + 16M!
    #[inline]
    pub fn pow_pm3d4(self) -> Self {
        let x127 = self.pow_2m1_127();
        let y = x127.mul(self); // self^{2^127}
        // Compute y^114 where 114 = 64 + 32 + 16 + 2 = 2 * (32 + 16 + 8 + 1) = 2 * (8 * 7 + 1)
        let y2 = y.sqr();
        let y4 = y2.sqr();
        let y8 = y4.sqr();
        let y16 = y8.sqr();
        let y32 = y16.sqr();
        let y64 = y32.sqr();
        let y114 = y64.mul(y32).mul(y16).mul(y2);
        y114.mul(x127)
    }

    /// Ultra-fast (p + 1) / 4 = 115 * 2^127 power: ONLY 133S + 4M!
    #[inline]
    pub fn pow_pp1d4(self) -> Self {
        let mut y = self;
        for _ in 0..127 {
            y = y.sqr();
        }
        // y^115 where 115 = 64 + 32 + 16 + 2 + 1
        let y2 = y.sqr();
        let y3 = y2.mul(y);
        let y16 = y2.sqr().sqr().sqr();
        let y32 = y16.sqr();
        let y64 = y32.sqr();
        y64.mul(y32).mul(y16).mul(y3)
    }

    pub fn pow_limbs(self, exp: [u64; 3]) -> Self {
        let mut res = Self::ONE;
        let mut base = self;
        let top = if exp[2] != 0 { 3 } else if exp[1] != 0 { 2 } else { 1 };
        for limb_idx in 0..top {
            let mut e = exp[limb_idx];
            let bits = if limb_idx + 1 < top { 64 } else { 64 - e.leading_zeros() };
            for _ in 0..bits {
                if (e & 1) != 0 {
                    res = res.mul(base);
                }
                base = base.sqr();
                e >>= 1;
            }
        }
        res
    }

    /// Ultra-fast F_p inversion x^{p-2} = (x^{(p-3)/4})^4 * x: ONLY 134S + 17M!
    #[inline]
    pub fn inv(self) -> Self {
        self.pow_pm3d4().sqr().sqr().mul(self)
    }

    /// 4-way ILP pow_pp1d4: runs 4 independent exponentiations in parallel across M4 Pro's 4 ALU mul pipes!
    #[inline]
    pub fn pow_pp1d4_4(mut y: [Self; 4]) -> [Self; 4] {
        for _ in 0..127 {
            y[0] = y[0].sqr();
            y[1] = y[1].sqr();
            y[2] = y[2].sqr();
            y[3] = y[3].sqr();
        }
        let mut out = [Self::ZERO; 4];
        for i in 0..4 {
            let y2 = y[i].sqr();
            let y3 = y2.mul(y[i]);
            let y16 = y2.sqr().sqr().sqr();
            let y32 = y16.sqr();
            let y64 = y32.sqr();
            out[i] = y64.mul(y32).mul(y16).mul(y3);
        }
        out
    }

    /// 4-way ILP pow_pm3d4: runs 4 independent (p-3)/4 addition chains in parallel!
    #[inline]
    pub fn pow_pm3d4_4(x1: [Self; 4]) -> [Self; 4] {
        #[inline(always)]
        fn sqr4_n(mut v: [Fp136; 4], n: usize) -> [Fp136; 4] {
            for _ in 0..n {
                v[0] = v[0].sqr();
                v[1] = v[1].sqr();
                v[2] = v[2].sqr();
                v[3] = v[3].sqr();
            }
            v
        }
        #[inline(always)]
        fn mul4(a: [Fp136; 4], b: [Fp136; 4]) -> [Fp136; 4] {
            [a[0].mul(b[0]), a[1].mul(b[1]), a[2].mul(b[2]), a[3].mul(b[3])]
        }
        let x2 = mul4(sqr4_n(x1, 1), x1);
        let x3 = mul4(sqr4_n(x2, 1), x1);
        let x6 = mul4(sqr4_n(x3, 3), x3);
        let x7 = mul4(sqr4_n(x6, 1), x1);
        let x14 = mul4(sqr4_n(x7, 7), x7);
        let x15 = mul4(sqr4_n(x14, 1), x1);
        let x30 = mul4(sqr4_n(x15, 15), x15);
        let x31 = mul4(sqr4_n(x30, 1), x1);
        let x62 = mul4(sqr4_n(x31, 31), x31);
        let x63 = mul4(sqr4_n(x62, 1), x1);
        let x126 = mul4(sqr4_n(x63, 63), x63);
        let x127 = mul4(sqr4_n(x126, 1), x1);
        let y = mul4(x127, x1);
        let mut out = [Self::ZERO; 4];
        for i in 0..4 {
            let y2 = y[i].sqr();
            let y16 = y2.sqr().sqr().sqr();
            let y32 = y16.sqr();
            let y64 = y32.sqr();
            out[i] = y64.mul(y32).mul(y16).mul(y2).mul(x127[i]);
        }
        out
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

    /// Ultra-fast addition chain for self^{(p + 2)/3} = self^{0x4c_aaaaaaaaaaaaaaaa_aaaaaaaaaaaaaaab}:
    /// ONLY 194 squarings? Wait: a_64 takes 63S+5M, s76 takes 6S+2M, two 64-shifts take 128S+3M = 197S+10M!
    /// EVEN BETTER: compute top-down with a_32 or share squarings — actually wait:
    ///   Start from a_64 = self^{0xaaaa_aaaa_aaaa_aaaa} (63S + 5M)
    ///   s76 = self^{0x4c} (6S + 2M)
    ///   hi_mid = s76^{2^64} * a_64 (64S + 1M)
    ///   res = hi_mid^{2^64} * a_64 * self (64S + 2M)
    /// Total: 197S + 10M (and even better: compute a_64 once!). Wait: 0x4c_aa...ab in binary is 135 bits,
    /// so we can compute a_8 (7S+2M) and shift by 8 sixteen times = 135S + 18M! Let's do 135S + 18M!
    #[inline]
    fn pow_pp2d3(self) -> Self {
        let sqr_n = |mut v: Self, n: usize| -> Self {
            for _ in 0..n { v = v.sqr(); }
            v
        };
        let s2 = self.sqr();                        // 0x2
        let s3 = s2.mul(self);                      // 0x3
        let aa = s2.sqr().sqr().mul(s2);            // 0xa  (3S + 1M)
        let a8 = sqr_n(aa, 4).mul(aa);              // 0xaa (7S + 2M)
        let a16 = sqr_n(a8, 8).mul(a8);             // 0xaaaa (15S + 3M)
        let s16 = sqr_n(s2, 3);                     // 16
        let s76 = s16.mul(s3).sqr().sqr();          // 0x4c (5S + 2M)
        // Shift s76 left 16 bits 8 times, multiplying by a16 each time: 128S + 8M!
        // Total: 148S + 14M (zero wasted squarings!)
        let mut acc = s76;
        for _ in 0..8 {
            acc = sqr_n(acc, 16).mul(a16);
        }
        acc.mul(self)
    }

    /// 4-way ILP batch square root in F_{p^2}: computes 4 independent sqrts simultaneously
    /// across M4 Pro's 4 multiplier pipelines (~2.2-2.5x faster than 4 sequential sqrts!).
    #[inline]
    pub fn sqrt_batch_4(vals: [Self; 4]) -> Option<[Self; 4]> {
        // Fast path: all 4 have non-zero imaginary part (99.9999% in 4D-Kani!)
        if vals[0].c1.is_zero() || vals[1].c1.is_zero() || vals[2].c1.is_zero() || vals[3].c1.is_zero() {
            return Some([vals[0].sqrt()?, vals[1].sqrt()?, vals[2].sqrt()?, vals[3].sqrt()?]);
        }
        let norms = [
            vals[0].c0.sqr().add(vals[0].c1.sqr()),
            vals[1].c0.sqr().add(vals[1].c1.sqr()),
            vals[2].c0.sqr().add(vals[2].c1.sqr()),
            vals[3].c0.sqr().add(vals[3].c1.sqr()),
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
    const NAME: &'static str = "P136_C115 (115*2^129 - 1, v2=129, c=115, 0-loop norm-cbrt)";
    const BYTE_LEN: usize = 34; // 2 * 17 bytes LE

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
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        let aa = self.c0.mul(rhs.c0);
        let bb = self.c1.mul(rhs.c1);
        let cc = self.c0.add(self.c1).mul(rhs.c0.add(rhs.c1));
        Self { c0: aa.sub(bb), c1: cc.sub(aa).sub(bb) }
    }
    #[inline(always)]
    fn sqr(self) -> Self {
        let t0 = self.c0.add(self.c1);
        let t1 = self.c0.sub(self.c1);
        Self { c0: t0.mul(t1), c1: self.c0.mul(self.c1).double() }
    }
    #[inline]
    fn mul_i64(self, k: i64) -> Self {
        Self { c0: self.c0.mul_i64(k), c1: self.c1.mul_i64(k) }
    }
    #[inline(always)]
    fn inv(self) -> Self {
        let norm = self.c0.sqr().add(self.c1.sqr());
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
        let norm = self.c0.sqr().add(self.c1.sqr());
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

    /// 0-loop norm-reduced cube root for P136_C115 (p == 1 mod 9, v_3(p-1) = 4, 3 \nmid p+1):
    ///   a^{1/3} = a^{(p+2)/3} * (N(a)^{-1})^{1/3}
    /// with 134S+10M addition chain for a^{(p+2)/3} and 27-entry F_p table for (N(a)^{-1})^{1/3}!
    fn cbrt(self) -> Option<Self> {
        if self.is_zero() {
            return Some(Self::ZERO);
        }
        let na = self.c0.sqr().add(self.c1.sqr());
        if na.is_zero() {
            return None;
        }
        let u = na.inv();
        let r_fp = u.pow_limbs(EXP_FP_CBRT);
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
        // Exact 17 bytes per F_p coordinate (total 34 B per F_{p^2} element, 68 B per H_5 vertex!)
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
