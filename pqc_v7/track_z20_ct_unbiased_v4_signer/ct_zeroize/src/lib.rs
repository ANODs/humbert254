//! Minimal audited leaf crate isolating volatile secret memory scrubbing
//! (`core::ptr::write_volatile` + `core::sync::atomic::compiler_fence(Ordering::SeqCst)`)
//! so `humbert_hybrid_sdk` retains `#![forbid(unsafe_code)]` with zero external crates.

use core::ptr;
use core::sync::atomic::{compiler_fence, Ordering};

/// Scrub a value in place using volatile writes that the compiler may not elide.
pub trait Zeroize {
    fn zeroize(&mut self);
}

#[inline(never)]
pub fn zeroize_slice<T: Copy + Default>(slice: &mut [T]) {
    let z = T::default();
    for slot in slice.iter_mut() {
        // SAFETY: `slot` is a valid, aligned, uniquely borrowed mutable reference.
        unsafe { ptr::write_volatile(slot as *mut T, z) };
    }
    compiler_fence(Ordering::SeqCst);
}

macro_rules! impl_zeroize_prim {
    ($($t:ty),* $(,)?) => {
        $(
            impl Zeroize for $t {
                #[inline(always)]
                fn zeroize(&mut self) {
                    // SAFETY: `self` is a valid, aligned, uniquely borrowed mutable reference.
                    unsafe { ptr::write_volatile(self as *mut $t, <$t>::default()) };
                    compiler_fence(Ordering::SeqCst);
                }
            }
        )*
    };
}

impl_zeroize_prim!(u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize, bool, f64);

impl<T: Zeroize> Zeroize for [T] {
    #[inline]
    fn zeroize(&mut self) {
        for item in self.iter_mut() {
            item.zeroize();
        }
        compiler_fence(Ordering::SeqCst);
    }
}

impl<T: Zeroize, const N: usize> Zeroize for [T; N] {
    #[inline]
    fn zeroize(&mut self) {
        self.as_mut_slice().zeroize();
    }
}

impl<T: Zeroize> Zeroize for Vec<T> {
    #[inline]
    fn zeroize(&mut self) {
        self.as_mut_slice().zeroize();
        self.clear();
    }
}

impl<T: Zeroize> Zeroize for Option<T> {
    #[inline]
    fn zeroize(&mut self) {
        if let Some(ref mut inner) = self {
            inner.zeroize();
        }
        *self = None;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_volatile_zeroize_array_and_vec() {
        let mut secret = [0xA5u8; 64];
        secret.zeroize();
        for &b in &secret {
            assert_eq!(b, 0);
        }
        let mut limbs = [0xDEAD_BEEF_CAFE_BABEu64; 12];
        limbs.zeroize();
        assert_eq!(limbs, [0u64; 12]);

        let mut v = vec![0x5Au8; 128];
        let ptr = v.as_ptr();
        let cap = v.capacity();
        assert!(cap >= 128);
        v.zeroize();
        assert!(v.is_empty());
        // Verify backing allocation was actually scrubbed before clear()
        for i in 0..128 {
            let byte = unsafe { ptr::read_volatile(ptr.add(i)) };
            assert_eq!(byte, 0, "backing byte {i} was not scrubbed");
        }
    }
}
