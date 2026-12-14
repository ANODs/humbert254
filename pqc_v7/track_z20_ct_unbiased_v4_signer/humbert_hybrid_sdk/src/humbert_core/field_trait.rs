use std::cmp::Ordering;
use std::fmt::Debug;

/// Generic quadratic extension field F_{p^2} = F_p[i]/(i^2 + 1) (p == 3 mod 4)
/// for HumbertSign-2D v3 (4-limb [u64; 4] post-Wesolowski profiles P199_C45 & P251_C5).
/// Zero external crates, zero unsafe.
pub trait FieldExt2: Copy + Clone + Debug + PartialEq + Eq + Default + 'static {
    const ZERO: Self;
    const ONE: Self;
    const NAME: &'static str;
    const PROFILE_ID: &'static str;
    #[allow(dead_code)]
    const NBYTES_FP: usize;
    const BYTE_LEN: usize;
    const PRIME_F: usize;
    const PRIME_C: u64;
    /// Step-1 length of 2-step unbiased commitment/KeyGen walk (`204` / `247`).
    const E_COM_1: usize;
    /// Step-2 length of 2-step unbiased commitment/KeyGen walk (`64` / `64`).
    const E_COM_2: usize;
    /// Total 2-step Ramanujan-mixing walk length `E_COM = E_COM_1 + E_COM_2` (`268` / `311`, TVD <= 2^{-128}).
    const E_COM: usize;
    const E_VER_BASE: usize;
    const NU_RATIO_CAP: f64;
    const PUSH_LAZY: bool;
    const P_LIMBS: [u64; 4];
    const P_DEC: &'static str;

    fn from_u64(v: u64) -> Self;
    fn from_u64_pair(c0: u64, c1: u64) -> Self;
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn from_i64(v: i64) -> Self {
        if v >= 0 {
            Self::from_u64(v as u64)
        } else {
            Self::from_u64(v.unsigned_abs()).neg()
        }
    }
    #[allow(dead_code)]
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn from_frac_i64(num: i64, den: i64) -> Self {
        Self::from_i64(num).mul(Self::from_i64(den).inv())
    }
    fn imag_unit() -> Self;
    fn mul_imag_unit(self) -> Self;
    fn neg27_i() -> Self;
    fn is_zero(self) -> bool;
    /// Constant-time zero predicate returning `u64::MAX` (`MASK_TRUE`) if zero, else `0`.
    fn ct_is_zero(self) -> u64;
    /// Constant-time equality predicate returning `u64::MAX` (`MASK_TRUE`) if equal, else `0`.
    fn ct_eq(self, rhs: Self) -> u64;
    /// Constant-time conditional move: if `mask == u64::MAX`, `*dst = src`.
    fn ct_cmov(mask: u64, dst: &mut Self, src: Self);
    /// Constant-time conditional swap: if `mask == u64::MAX`, swap `a` and `b`.
    fn ct_cswap(mask: u64, a: &mut Self, b: &mut Self);
    /// Constant-time conditional select: `if mask == u64::MAX { if_true } else { if_false }`.
    fn ct_select(mask: u64, if_true: Self, if_false: Self) -> Self;
    /// Constant-time square root in `F_{p^2}` returning `(root, ok_mask)`.
    fn ct_sqrt(self) -> (Self, u64);
    fn add(self, rhs: Self) -> Self;
    fn sub(self, rhs: Self) -> Self;
    fn neg(self) -> Self;
    fn double(self) -> Self;
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn mul4(self) -> Self {
        self.double().double()
    }
    fn mul(self, rhs: Self) -> Self;
    fn sqr(self) -> Self;
    fn mul_i64(self, k: i64) -> Self;
    fn inv(self) -> Self;
    fn frob(self) -> Self;

    fn sqrt(self) -> Option<Self>;
    #[inline]
    fn sqrt_batch_2(vals: [Self; 2]) -> Option<[Self; 2]> {
        Some([vals[0].sqrt()?, vals[1].sqrt()?])
    }
    /// Computes `[sqrt(vals[0]), sqrt(vals[1])]` AND `(w0 * w1)^{-1}` in one fused 3-way ILP pass!
    #[inline]
    fn sqrt_batch_2_with_prod_inv(vals: [Self; 2]) -> Option<([Self; 2], Self)> {
        let ws = Self::sqrt_batch_2(vals)?;
        let prod = ws[0].mul(ws[1]);
        if prod.is_zero() {
            return None;
        }
        Some((ws, prod.inv()))
    }
    #[inline]
    fn sqrt_batch_4(vals: [Self; 4]) -> Option<[Self; 4]> {
        Some([vals[0].sqrt()?, vals[1].sqrt()?, vals[2].sqrt()?, vals[3].sqrt()?])
    }
    /// Computes `sqrt_batch_4(vals)` AND `to_inv.inv()` in one fused 5-way ILP pass!
    #[inline]
    fn sqrt_batch_4_plus_inv(vals: [Self; 4], to_inv: Self) -> Option<([Self; 4], Self)> {
        let ws = Self::sqrt_batch_4(vals)?;
        if to_inv.is_zero() {
            return None;
        }
        Some((ws, to_inv.inv()))
    }
    fn cbrt(self) -> Option<Self>;
    /// Computes `(r, r^{-1})` where `r^3 == self` (ZERO extra F_{p^2} inversion!).
    #[inline]
    fn cbrt_with_inv(self) -> Option<(Self, Self)> {
        if self.is_zero() {
            return None;
        }
        let r = self.cbrt()?;
        Some((r, r.inv()))
    }
    /// Cyclotomic squaring for norm-1 elements in G_{p+1} (c0^2 + c1^2 == 1).
    #[inline]
    fn sqr_cyc(self) -> Self {
        self.sqr()
    }

    fn omega() -> Self;
    fn omega2() -> Self;
    fn inv2() -> Self;
    fn inv3() -> Self;
    fn inv4() -> Self;
    fn inv27() -> Self;

    /// Canonical smaller square root of 5 in F_p, embedded in F_{p^2}.
    fn canonical_sqrt5_fp() -> Self;
    /// Raise self to PRIME_C (used once in CanonicalParams for zeta_f).
    fn pow_cofactor(self) -> Self;

    /// Lazy 16-point Walsh-Hadamard transform (zero mod-p reductions across all 4 stages).
    fn hadamard_16_lazy(x: [Self; 16]) -> [Self; 16];
    /// Canonical 16-point Walsh-Hadamard transform.
    fn hadamard_16_canon(x: [Self; 16]) -> [Self; 16];
    /// Exact squaring of a lazy (< 16*P) element, returning canonical [0, P).
    fn sqr_lazy(self) -> Self;
    /// Exact product of lazy (< 16*P) `self` and canonical (< P) `rhs`, returning canonical [0, P).
    fn mul_lazy_canon(self, rhs: Self) -> Self;

    fn cmp_canonical(self, rhs: Self) -> Ordering;
    fn to_bytes_vec(self) -> Vec<u8>;
    fn from_wire_bytes(b: &[u8]) -> Option<Self>;
    fn from_raw_limbs_pair(c0: [u64; 4], c1: [u64; 4]) -> Option<Self>;
}
