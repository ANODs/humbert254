use std::cmp::Ordering;
use std::fmt::Debug;

/// Generic quadratic extension field F_{p^2} = F_p[i]/(i^2 + 1) (p == 3 mod 4)
/// with exact closed-form sqrt, 0-loop cbrt, Frobenius, and canonical ordering
/// for HumbertSign E2E (O_5-IdealToIsogeny + production zero-pad Dual-2b Verify).
pub trait FieldExt2: Copy + Clone + Debug + PartialEq + Eq + Default {
    const ZERO: Self;
    const ONE: Self;
    const NAME: &'static str;
    const BYTE_LEN: usize;

    fn from_u64(v: u64) -> Self;
    #[inline(always)]
    fn from_i64(v: i64) -> Self {
        if v >= 0 {
            Self::from_u64(v as u64)
        } else {
            Self::from_u64((-v) as u64).neg()
        }
    }
    #[inline(always)]
    fn from_frac_i64(num: i64, den: i64) -> Self {
        Self::from_i64(num).mul(Self::from_i64(den).inv())
    }
    fn imag_unit() -> Self;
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
    fn frob(self) -> Self;

    fn sqrt(self) -> Option<Self>;
    fn cbrt(self) -> Option<Self>;

    fn omega() -> Self;
    fn omega2() -> Self;
    fn inv2() -> Self;
    fn inv3() -> Self;
    fn inv4() -> Self;
    fn inv27() -> Self;

    fn cmp_canonical(self, rhs: Self) -> Ordering;
    fn to_bytes_vec(self) -> Vec<u8>;
}
