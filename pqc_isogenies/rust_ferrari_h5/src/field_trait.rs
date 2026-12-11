use std::cmp::Ordering;
use std::fmt::Debug;

/// Generic quadratic extension field F_{p^2} = F_p[i]/(i^2 + 1)
/// with exact closed-form sqrt, cbrt, and canonical ordering for Ferrari quartic root-finding.
pub trait FieldExt2: Copy + Clone + Debug + PartialEq + Eq + Default {
    const ZERO: Self;
    const ONE: Self;
    const NAME: &'static str;
    const BYTE_LEN: usize;

    fn from_u64(v: u64) -> Self;
    fn from_i64(v: i64) -> Self {
        if v >= 0 { Self::from_u64(v as u64) } else { Self::from_u64((-v) as u64).neg() }
    }
    fn is_zero(self) -> bool;
    fn add(self, rhs: Self) -> Self;
    fn sub(self, rhs: Self) -> Self;
    fn neg(self) -> Self;
    fn double(self) -> Self;
    fn mul(self, rhs: Self) -> Self;
    fn sqr(self) -> Self;
    fn mul_i64(self, k: i64) -> Self;
    fn inv(self) -> Self;

    /// Square root in F_{p^2}: returns Some(r) with r^2 == self, or None if non-square.
    fn sqrt(self) -> Option<Self>;

    /// Cube root in F_{p^2}: returns Some(r) with r^3 == self, or None if non-cube.
    fn cbrt(self) -> Option<Self>;

    /// Precomputed constants for Ferrari's quartic solver
    fn omega() -> Self;
    fn omega2() -> Self;
    fn inv2() -> Self;
    fn inv3() -> Self;
    fn inv4() -> Self;
    fn inv27() -> Self;

    /// Canonical total ordering on F_{p^2} (lexicographic on canonical F_p residues (c0, c1))
    fn cmp_canonical(self, rhs: Self) -> Ordering;

    /// Canonical little-endian byte serialization (c0 || c1)
    fn to_bytes_vec(self) -> Vec<u8>;

    /// Exponent q = p^2 (little-endian 64-bit limbs) for Cantor-Zassenhaus cross-check
    fn q_limbs() -> Vec<u64>;
    /// (q - 1) / 2 (little-endian 64-bit limbs) for Cantor-Zassenhaus cross-check
    fn qm1_half_limbs() -> Vec<u64>;
    /// Deterministic pseudo-random element from u64 seed (for CZ cross-check only)
    fn from_seed(s0: u64, s1: u64) -> Self;
}
