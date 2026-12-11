use std::cmp::Ordering;
use std::fmt::Debug;

/// Generic quadratic extension field F_{p^2} = F_p[i]/(i^2 + 1)
/// with exact closed-form sqrt, 0-loop single-Frobenius cbrt, and canonical ordering
/// for HumbertSign (H_5 Ferrari 2-bit & explicit-root & PhiStep Kummer verification).
pub trait FieldExt2: Copy + Clone + Debug + PartialEq + Eq + Default {
    const ZERO: Self;
    const ONE: Self;
    const NAME: &'static str;
    /// Byte length of one F_{p^2} element (2 * ceil(log2(p)/8)).
    const BYTE_LEN: usize;
    const PRIME_BITS: usize;

    fn from_u64(v: u64) -> Self;
    #[inline(always)]
    fn from_i64(v: i64) -> Self {
        if v >= 0 {
            Self::from_u64(v as u64)
        } else {
            Self::from_u64((-v) as u64).neg()
        }
    }
    fn is_zero(self) -> bool;
    fn add(self, rhs: Self) -> Self;
    fn sub(self, rhs: Self) -> Self;
    fn neg(self) -> Self;
    fn double(self) -> Self;
    #[inline(always)]
    fn mul4(self) -> Self {
        self.double().double()
    }
    fn mul(self, rhs: Self) -> Self;
    fn sqr(self) -> Self;
    fn mul_i64(self, k: i64) -> Self;
    fn inv(self) -> Self;

    /// Inversion-free square root in F_{p^2}.
    fn sqrt(self) -> Option<Self>;

    /// 0-loop single-Frobenius constant-time cube root in F_{p^2}.
    fn cbrt(self) -> Option<Self>;

    /// Precomputed constants for Ferrari's quartic solver.
    fn omega() -> Self;
    fn omega2() -> Self;
    fn inv2() -> Self;
    fn inv3() -> Self;
    fn inv4() -> Self;
    fn inv27() -> Self;

    /// Canonical total ordering on F_{p^2} (lexicographic on canonical F_p residues (c0, c1)).
    fn cmp_canonical(self, rhs: Self) -> Ordering;

    /// Canonical little-endian byte serialization (c0 || c1), exact BYTE_LEN bytes.
    fn to_bytes_vec(self) -> Vec<u8>;

    /// Deterministic test element from u64 seeds.
    fn from_seed(s0: u64, s1: u64) -> Self;
}
