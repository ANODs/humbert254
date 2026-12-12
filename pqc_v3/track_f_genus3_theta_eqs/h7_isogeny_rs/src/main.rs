// Zero-dependency Rust implementation of fast 3-bit/step (2,2,2)-isogeny walks
// on the genus-3 Hilbert modular threefold H_7(F_{p^2}) subset P^7(F_{p^2})
// using our exact integer degree-10 defining equations P_0(u) = P_1(u) = P_2(u)
// and O(1) 16-point Walsh-Hadamard sign solver.

use std::time::Instant;

const PERM_G: [usize; 8] = [0, 3, 5, 6, 2, 1, 7, 4];

const PHASE_TABLE: [[u8; 8]; 8] = [
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 2, 1, 2, 3, 2, 1],
    [0, 3, 1, 0, 2, 3, 3, 0],
    [0, 0, 3, 1, 0, 2, 1, 1],
    [0, 2, 2, 2, 3, 1, 1, 1],
    [0, 3, 0, 3, 1, 0, 3, 2],
    [0, 1, 3, 2, 1, 0, 0, 1],
    [0, 2, 1, 3, 3, 3, 2, 2],
];

const P0_TERMS: [([(usize, usize); 6], i8, usize); 49] = [
    ([(0, 3), (1, 3), (4, 1), (5, 1), (6, 2), (0, 0)], 2, 2),
    ([(0, 3), (1, 2), (2, 3), (5, 1), (7, 1), (0, 0)], 2, 10),
    ([(0, 3), (1, 1), (2, 1), (3, 3), (7, 2), (0, 0)], 2, 1),
    ([(0, 3), (1, 1), (5, 2), (6, 1), (7, 3), (0, 0)], 2, 12),
    ([(0, 3), (2, 2), (3, 1), (4, 3), (7, 1), (0, 0)], 2, 9),
    ([(0, 3), (2, 1), (3, 2), (4, 1), (6, 3), (0, 0)], 2, 4),
    ([(0, 3), (3, 1), (4, 2), (5, 3), (6, 1), (0, 0)], 2, 7),
    ([(0, 2), (1, 4), (5, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 2), (1, 4), (7, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 2), (1, 3), (3, 1), (4, 2), (5, 1), (7, 1)], 2, 11),
    ([(0, 2), (1, 2), (2, 1), (3, 3), (4, 1), (5, 1)], 2, 3),
    ([(0, 2), (1, 1), (2, 1), (3, 2), (5, 3), (6, 1)], 2, 6),
    ([(0, 2), (1, 1), (2, 1), (4, 1), (6, 2), (7, 3)], 2, 8),
    ([(0, 2), (1, 1), (3, 1), (4, 3), (6, 1), (7, 2)], 2, 5),
    ([(0, 2), (2, 4), (3, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 2), (2, 4), (7, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 2), (2, 3), (3, 1), (5, 2), (6, 1), (7, 1)], 2, 13),
    ([(0, 2), (2, 2), (4, 1), (5, 1), (6, 3), (7, 1)], 2, 14),
    ([(0, 2), (3, 4), (4, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 2), (4, 4), (6, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 2), (5, 4), (6, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 1), (1, 5), (4, 1), (5, 1), (7, 2), (0, 0)], -2, 2),
    ([(0, 1), (1, 4), (2, 1), (4, 1), (5, 2), (6, 1)], -2, 4),
    ([(0, 1), (1, 3), (2, 2), (4, 3), (5, 1), (0, 0)], 2, 2),
    ([(0, 1), (1, 3), (2, 1), (3, 3), (6, 2), (0, 0)], 2, 1),
    ([(0, 1), (1, 2), (2, 3), (4, 1), (6, 3), (0, 0)], 2, 4),
    ([(0, 1), (1, 2), (3, 1), (5, 5), (6, 1), (0, 0)], -2, 7),
    ([(0, 1), (1, 2), (3, 1), (5, 1), (6, 1), (7, 4)], -2, 7),
    ([(0, 1), (1, 1), (2, 4), (4, 1), (5, 1), (7, 2)], -2, 2),
    ([(0, 1), (1, 1), (2, 2), (3, 4), (6, 1), (7, 1)], -2, 12),
    ([(0, 1), (1, 1), (2, 2), (6, 1), (7, 5), (0, 0)], -2, 12),
    ([(0, 1), (1, 1), (2, 1), (3, 5), (4, 2), (0, 0)], -2, 1),
    ([(0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (6, 4)], -2, 1),
    ([(0, 1), (1, 1), (3, 2), (6, 3), (7, 3), (0, 0)], 2, 12),
    ([(0, 1), (2, 5), (3, 2), (5, 1), (7, 1), (0, 0)], -2, 10),
    ([(0, 1), (2, 3), (4, 2), (5, 3), (7, 1), (0, 0)], 2, 10),
    ([(0, 1), (2, 1), (3, 2), (4, 4), (5, 1), (7, 1)], -2, 10),
    ([(0, 1), (2, 1), (4, 1), (5, 2), (6, 5), (0, 0)], -2, 4),
    ([(0, 1), (3, 3), (5, 3), (6, 1), (7, 2), (0, 0)], 2, 7),
    ([(0, 1), (3, 1), (4, 5), (6, 2), (7, 1), (0, 0)], -2, 9),
    ([(0, 1), (3, 1), (4, 3), (5, 2), (7, 3), (0, 0)], 2, 9),
    ([(0, 1), (3, 1), (4, 1), (5, 4), (6, 2), (7, 1)], -2, 9),
    ([(1, 3), (3, 1), (4, 1), (5, 2), (6, 1), (7, 2)], 6, 5),
    ([(1, 2), (2, 2), (4, 1), (5, 1), (6, 1), (7, 3)], 6, 14),
    ([(1, 2), (2, 1), (3, 1), (4, 1), (5, 3), (6, 2)], 6, 3),
    ([(1, 1), (2, 3), (3, 2), (5, 1), (6, 1), (7, 2)], 6, 6),
    ([(1, 1), (2, 2), (3, 3), (4, 2), (5, 1), (7, 1)], 6, 11),
    ([(1, 1), (2, 1), (3, 2), (4, 3), (6, 2), (7, 1)], 6, 8),
    ([(2, 1), (3, 1), (4, 2), (5, 2), (6, 3), (7, 1)], 6, 13),
];

const P1_TERMS: [([(usize, usize); 6], i8, usize); 49] = [
    ([(0, 3), (1, 3), (2, 1), (3, 1), (5, 2), (0, 0)], 2, 1),
    ([(0, 3), (1, 2), (3, 1), (4, 1), (7, 3), (0, 0)], 2, 9),
    ([(0, 3), (1, 1), (3, 2), (4, 3), (5, 1), (0, 0)], 2, 2),
    ([(0, 3), (1, 1), (4, 2), (6, 3), (7, 1), (0, 0)], 2, 12),
    ([(0, 3), (2, 3), (4, 1), (6, 1), (7, 2), (0, 0)], 2, 4),
    ([(0, 3), (2, 2), (3, 3), (5, 1), (6, 1), (0, 0)], 2, 7),
    ([(0, 3), (2, 1), (5, 3), (6, 2), (7, 1), (0, 0)], 2, 10),
    ([(0, 2), (1, 4), (3, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 2), (1, 4), (4, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 2), (1, 3), (2, 2), (3, 1), (4, 1), (6, 1)], 2, 5),
    ([(0, 2), (1, 2), (2, 1), (3, 1), (6, 3), (7, 1)], 2, 13),
    ([(0, 2), (1, 1), (2, 3), (4, 2), (5, 1), (6, 1)], 2, 6),
    ([(0, 2), (1, 1), (2, 1), (4, 3), (5, 2), (7, 1)], 2, 8),
    ([(0, 2), (1, 1), (3, 3), (5, 1), (6, 2), (7, 1)], 2, 11),
    ([(0, 2), (2, 4), (5, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 2), (2, 4), (6, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 2), (2, 1), (3, 1), (4, 1), (5, 3), (7, 2)], 2, 3),
    ([(0, 2), (3, 4), (5, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 2), (3, 2), (4, 1), (5, 1), (6, 1), (7, 3)], 2, 14),
    ([(0, 2), (4, 4), (7, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 2), (6, 4), (7, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 1), (1, 5), (2, 1), (3, 1), (4, 2), (0, 0)], -2, 1),
    ([(0, 1), (1, 4), (2, 1), (3, 2), (5, 1), (7, 1)], -2, 10),
    ([(0, 1), (1, 3), (2, 3), (3, 1), (7, 2), (0, 0)], 2, 1),
    ([(0, 1), (1, 3), (5, 2), (6, 3), (7, 1), (0, 0)], 2, 12),
    ([(0, 1), (1, 2), (2, 1), (5, 3), (7, 3), (0, 0)], 2, 10),
    ([(0, 1), (1, 2), (3, 5), (5, 1), (6, 1), (0, 0)], -2, 7),
    ([(0, 1), (1, 2), (3, 1), (4, 4), (5, 1), (6, 1)], -2, 7),
    ([(0, 1), (1, 1), (2, 2), (5, 4), (6, 1), (7, 1)], -2, 12),
    ([(0, 1), (1, 1), (2, 2), (6, 5), (7, 1), (0, 0)], -2, 12),
    ([(0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (7, 4)], -2, 1),
    ([(0, 1), (1, 1), (4, 5), (5, 1), (7, 2), (0, 0)], -2, 2),
    ([(0, 1), (1, 1), (4, 3), (5, 3), (6, 2), (0, 0)], 2, 2),
    ([(0, 1), (1, 1), (4, 1), (5, 1), (6, 4), (7, 2)], -2, 2),
    ([(0, 1), (2, 5), (4, 1), (5, 2), (6, 1), (0, 0)], -2, 4),
    ([(0, 1), (2, 4), (3, 1), (4, 1), (6, 2), (7, 1)], -2, 9),
    ([(0, 1), (2, 3), (3, 2), (4, 3), (6, 1), (0, 0)], 2, 4),
    ([(0, 1), (2, 2), (3, 3), (4, 1), (7, 3), (0, 0)], 2, 9),
    ([(0, 1), (2, 1), (3, 4), (4, 1), (5, 2), (6, 1)], -2, 4),
    ([(0, 1), (2, 1), (3, 2), (5, 5), (7, 1), (0, 0)], -2, 10),
    ([(0, 1), (3, 3), (4, 2), (5, 1), (6, 3), (0, 0)], 2, 7),
    ([(0, 1), (3, 1), (4, 1), (6, 2), (7, 5), (0, 0)], -2, 9),
    ([(1, 3), (2, 1), (3, 2), (4, 2), (5, 1), (6, 1)], 6, 6),
    ([(1, 2), (2, 1), (3, 3), (5, 2), (6, 1), (7, 1)], 6, 13),
    ([(1, 2), (2, 1), (3, 1), (4, 3), (5, 1), (7, 2)], 6, 3),
    ([(1, 1), (2, 3), (4, 1), (5, 2), (6, 2), (7, 1)], 6, 8),
    ([(1, 1), (2, 2), (3, 1), (4, 1), (6, 3), (7, 2)], 6, 5),
    ([(1, 1), (3, 1), (4, 2), (5, 1), (6, 2), (7, 3)], 6, 11),
    ([(2, 2), (3, 2), (4, 1), (5, 3), (6, 1), (7, 1)], 6, 14),
];

const P2_TERMS: [([(usize, usize); 6], i8, usize); 49] = [
    ([(0, 3), (1, 3), (3, 2), (6, 1), (7, 1), (0, 0)], 2, 12),
    ([(0, 3), (1, 2), (2, 1), (4, 3), (6, 1), (0, 0)], 2, 4),
    ([(0, 3), (1, 1), (2, 3), (3, 1), (6, 2), (0, 0)], 2, 1),
    ([(0, 3), (1, 1), (2, 2), (4, 1), (5, 3), (0, 0)], 2, 2),
    ([(0, 3), (2, 1), (4, 2), (5, 1), (7, 3), (0, 0)], 2, 10),
    ([(0, 3), (3, 3), (4, 1), (5, 2), (7, 1), (0, 0)], 2, 9),
    ([(0, 3), (3, 1), (5, 1), (6, 3), (7, 2), (0, 0)], 2, 7),
    ([(0, 2), (1, 4), (2, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 2), (1, 4), (6, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 2), (1, 3), (2, 1), (5, 1), (6, 1), (7, 2)], 2, 6),
    ([(0, 2), (1, 2), (4, 1), (5, 3), (6, 1), (7, 1)], 2, 14),
    ([(0, 2), (1, 1), (2, 3), (3, 2), (4, 1), (7, 1)], 2, 8),
    ([(0, 2), (1, 1), (2, 2), (3, 1), (5, 1), (7, 3)], 2, 11),
    ([(0, 2), (1, 1), (3, 1), (4, 1), (5, 2), (6, 3)], 2, 5),
    ([(0, 2), (2, 4), (4, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 2), (2, 1), (3, 3), (4, 2), (6, 1), (7, 1)], 2, 13),
    ([(0, 2), (2, 1), (3, 1), (4, 3), (5, 1), (6, 2)], 2, 3),
    ([(0, 2), (3, 4), (6, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 2), (3, 4), (7, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 2), (4, 4), (5, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 2), (5, 4), (7, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 1), (1, 5), (2, 2), (6, 1), (7, 1), (0, 0)], -2, 12),
    ([(0, 1), (1, 4), (3, 1), (4, 1), (6, 2), (7, 1)], -2, 9),
    ([(0, 1), (1, 3), (3, 2), (4, 1), (5, 3), (0, 0)], 2, 2),
    ([(0, 1), (1, 3), (4, 2), (6, 1), (7, 3), (0, 0)], 2, 12),
    ([(0, 1), (1, 2), (2, 4), (3, 1), (5, 1), (6, 1)], -2, 7),
    ([(0, 1), (1, 2), (3, 3), (4, 3), (7, 1), (0, 0)], 2, 9),
    ([(0, 1), (1, 2), (3, 1), (5, 1), (6, 5), (0, 0)], -2, 7),
    ([(0, 1), (1, 1), (2, 5), (3, 1), (4, 2), (0, 0)], -2, 1),
    ([(0, 1), (1, 1), (2, 3), (3, 3), (5, 2), (0, 0)], 2, 1),
    ([(0, 1), (1, 1), (2, 2), (4, 4), (6, 1), (7, 1)], -2, 12),
    ([(0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (5, 4)], -2, 1),
    ([(0, 1), (1, 1), (3, 4), (4, 1), (5, 1), (7, 2)], -2, 2),
    ([(0, 1), (1, 1), (4, 1), (5, 5), (7, 2), (0, 0)], -2, 2),
    ([(0, 1), (2, 3), (5, 1), (6, 2), (7, 3), (0, 0)], 2, 10),
    ([(0, 1), (2, 2), (3, 1), (5, 3), (6, 3), (0, 0)], 2, 7),
    ([(0, 1), (2, 1), (3, 2), (5, 1), (6, 4), (7, 1)], -2, 10),
    ([(0, 1), (2, 1), (3, 2), (5, 1), (7, 5), (0, 0)], -2, 10),
    ([(0, 1), (2, 1), (4, 5), (5, 2), (6, 1), (0, 0)], -2, 4),
    ([(0, 1), (2, 1), (4, 3), (6, 3), (7, 2), (0, 0)], 2, 4),
    ([(0, 1), (2, 1), (4, 1), (5, 2), (6, 1), (7, 4)], -2, 4),
    ([(0, 1), (3, 5), (4, 1), (6, 2), (7, 1), (0, 0)], -2, 9),
    ([(1, 3), (2, 2), (3, 1), (5, 1), (6, 2), (7, 1)], 6, 11),
    ([(1, 2), (2, 3), (3, 1), (4, 2), (6, 1), (7, 1)], 6, 13),
    ([(1, 2), (3, 2), (4, 1), (5, 1), (6, 3), (7, 1)], 6, 14),
    ([(1, 1), (2, 2), (3, 1), (4, 3), (5, 2), (6, 1)], 6, 5),
    ([(1, 1), (2, 1), (3, 2), (4, 1), (5, 2), (7, 3)], 6, 8),
    ([(1, 1), (2, 1), (4, 2), (5, 3), (6, 1), (7, 2)], 6, 6),
    ([(2, 1), (3, 3), (4, 1), (5, 1), (6, 2), (7, 2)], 6, 3),
];

// =========================================================================
// Generic N-limb CIOS Montgomery Prime Field Fp (for p == 27 mod 28)
// =========================================================================

// ---------- 2-limb Fp (p88: 88-bit Grover-128) ----------
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
struct Fp2L([u64; 2]);

const P88: [u64; 2]       = [0x00000000000000f3u64, 0x0000000000800000u64];
const P88_INV64: u64      = 0x9beaee172d4ce7c5u64;
const P88_R1: [u64; 2]    = [0xfffe1a00000000f3u64, 0x00000000007fffffu64];
const P88_HALF: [u64; 2]  = [0x0000000000000079u64, 0x0000000000400000u64];
const P88_INV2: [u64; 2]  = [0xffff0d00000000f3u64, 0x00000000007fffffu64];
const P88_SQRT_EXP: [u64; 2] = [0x000000000000003du64, 0x0000000000200000u64];
const P88_INV_EXP: [u64; 2]  = [0x00000000000000f1u64, 0x0000000000800000u64];
const P88_RSEED: [u64; 2] = [0xc85654d28a9b1097u64, 0x000000000070c37fu64];

#[inline(always)]
fn cmp2(a: [u64; 2], b: [u64; 2]) -> core::cmp::Ordering {
    if a[1] != b[1] { return a[1].cmp(&b[1]); }
    a[0].cmp(&b[0])
}

#[inline(always)]
fn sub2_raw(a: [u64; 2], b: [u64; 2]) -> ([u64; 2], bool) {
    let (d0, br0) = a[0].overflowing_sub(b[0]);
    let (d1a, br1a) = a[1].overflowing_sub(b[1]);
    let (d1, br1b) = d1a.overflowing_sub(br0 as u64);
    ([d0, d1], br1a | br1b)
}

#[inline(always)]
fn add2_raw(a: [u64; 2], b: [u64; 2]) -> ([u64; 2], bool) {
    let (s0, c0) = a[0].overflowing_add(b[0]);
    let (s1a, c1a) = a[1].overflowing_add(b[1]);
    let (s1, c1b) = s1a.overflowing_add(c0 as u64);
    ([s0, s1], c1a | c1b)
}

impl Fp2L {
    const ZERO: Self = Fp2L([0, 0]);
    const ONE: Self  = Fp2L(P88_R1);

    #[inline(always)]
    fn is_zero(self) -> bool { self.0[0] == 0 && self.0[1] == 0 }

    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        let (s, c) = add2_raw(self.0, rhs.0);
        if c || cmp2(s, P88) != core::cmp::Ordering::Less {
            Fp2L(sub2_raw(s, P88).0)
        } else {
            Fp2L(s)
        }
    }

    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        let (d, br) = sub2_raw(self.0, rhs.0);
        if br { Fp2L(add2_raw(d, P88).0) } else { Fp2L(d) }
    }

    #[inline(always)]
    fn neg(self) -> Self {
        if self.is_zero() { self } else { Fp2L(sub2_raw(P88, self.0).0) }
    }

    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        // 2-limb CIOS Montgomery multiplication
        let a = self.0;
        let b = rhs.0;
        let mut t = [0u64; 4];
        for i in 0..2 {
            let mut carry = 0u128;
            for j in 0..2 {
                let prod = (a[j] as u128) * (b[i] as u128) + (t[j] as u128) + carry;
                t[j] = prod as u64;
                carry = prod >> 64;
            }
            let sum = (t[2] as u128) + carry;
            t[2] = sum as u64;
            t[3] = (sum >> 64) as u64;

            let m = t[0].wrapping_mul(P88_INV64);
            let mut carry = ((t[0] as u128) + (m as u128) * (P88[0] as u128)) >> 64;
            let prod1 = (t[1] as u128) + (m as u128) * (P88[1] as u128) + carry;
            t[0] = prod1 as u64;
            carry = prod1 >> 64;
            let s2 = (t[2] as u128) + carry;
            t[1] = s2 as u64;
            t[2] = t[3] + ((s2 >> 64) as u64);
            t[3] = 0;
        }
        let res = [t[0], t[1]];
        if t[2] != 0 || cmp2(res, P88) != core::cmp::Ordering::Less {
            Fp2L(sub2_raw(res, P88).0)
        } else {
            Fp2L(res)
        }
    }

    #[inline(always)]
    fn sqr(self) -> Self { self.mul(self) }

    fn to_canon(self) -> [u64; 2] { self.mul(Fp2L([1, 0])).0 }

    fn pow(self, exp: [u64; 2]) -> Self {
        // Exact bit-length scan (88 bits, MSB-first binary square-and-multiply, zero wasted squarings!)
        let mut res = Self::ONE;
        let mut started = false;
        for limb in (0..2).rev() {
            let e = exp[limb];
            for bit in (0..64).rev() {
                if started { res = res.sqr(); }
                if ((e >> bit) & 1) != 0 {
                    res = if started { res.mul(self) } else { self };
                    started = true;
                }
            }
        }
        res
    }

    fn inv(self) -> Self { self.pow(P88_INV_EXP) }

    fn sqrt_canon(self) -> Option<Self> {
        if self.is_zero() { return Some(Self::ZERO); }
        let r = self.pow(P88_SQRT_EXP);
        if r.sqr() != self { return None; }
        let rc = r.to_canon();
        if cmp2(rc, P88_HALF) == core::cmp::Ordering::Greater {
            Some(r.neg())
        } else {
            Some(r)
        }
    }
}

// ---------- 3-limb Fp (p130: 130-bit Tani-128) ----------
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
struct Fp3L([u64; 3]);

const P130: [u64; 3]       = [0x000000000000004bu64, 0x0000000000000000u64, 0x0000000000000002u64];
const P130_INV64: u64      = 0xd0369d0369d0369du64;
const P130_R1: [u64; 3]    = [0x800000000000004bu64, 0xffffffffffffffdau64, 0x0000000000000001u64];
const P130_HALF: [u64; 3]  = [0x0000000000000025u64, 0x0000000000000000u64, 0x0000000000000001u64];
const P130_INV2: [u64; 3]  = [0x400000000000004bu64, 0xffffffffffffffedu64, 0x0000000000000001u64];
const P130_SQRT_EXP: [u64; 3] = [0x0000000000000013u64, 0x8000000000000000u64, 0x0000000000000000u64];
const P130_INV_EXP: [u64; 3]  = [0x0000000000000049u64, 0x0000000000000000u64, 0x0000000000000002u64];
const P130_RSEED: [u64; 3] = [0x14d80dc685465e3fu64, 0xe759374ac05ca1f8u64, 0x0000000000000000u64];

#[inline(always)]
fn cmp3(a: [u64; 3], b: [u64; 3]) -> core::cmp::Ordering {
    if a[2] != b[2] { return a[2].cmp(&b[2]); }
    if a[1] != b[1] { return a[1].cmp(&b[1]); }
    a[0].cmp(&b[0])
}

#[inline(always)]
fn sub3_raw(a: [u64; 3], b: [u64; 3]) -> ([u64; 3], bool) {
    let (d0, br0) = a[0].overflowing_sub(b[0]);
    let (d1a, br1a) = a[1].overflowing_sub(b[1]);
    let (d1, br1b) = d1a.overflowing_sub(br0 as u64);
    let br1 = br1a | br1b;
    let (d2a, br2a) = a[2].overflowing_sub(b[2]);
    let (d2, br2b) = d2a.overflowing_sub(br1 as u64);
    ([d0, d1, d2], br2a | br2b)
}

#[inline(always)]
fn add3_raw(a: [u64; 3], b: [u64; 3]) -> ([u64; 3], bool) {
    let (s0, c0) = a[0].overflowing_add(b[0]);
    let (s1a, c1a) = a[1].overflowing_add(b[1]);
    let (s1, c1b) = s1a.overflowing_add(c0 as u64);
    let c1 = c1a | c1b;
    let (s2a, c2a) = a[2].overflowing_add(b[2]);
    let (s2, c2b) = s2a.overflowing_add(c1 as u64);
    ([s0, s1, s2], c2a | c2b)
}

impl Fp3L {
    const ZERO: Self = Fp3L([0, 0, 0]);
    const ONE: Self  = Fp3L(P130_R1);

    #[inline(always)]
    fn is_zero(self) -> bool { self.0[0] == 0 && self.0[1] == 0 && self.0[2] == 0 }

    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        let (s, c) = add3_raw(self.0, rhs.0);
        if c || cmp3(s, P130) != core::cmp::Ordering::Less {
            Fp3L(sub3_raw(s, P130).0)
        } else {
            Fp3L(s)
        }
    }

    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        let (d, br) = sub3_raw(self.0, rhs.0);
        if br { Fp3L(add3_raw(d, P130).0) } else { Fp3L(d) }
    }

    #[inline(always)]
    fn neg(self) -> Self {
        if self.is_zero() { self } else { Fp3L(sub3_raw(P130, self.0).0) }
    }

    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        let a = self.0;
        let b = rhs.0;
        let mut t = [0u64; 5];
        for i in 0..3 {
            let mut carry = 0u128;
            for j in 0..3 {
                let prod = (a[j] as u128) * (b[i] as u128) + (t[j] as u128) + carry;
                t[j] = prod as u64;
                carry = prod >> 64;
            }
            let sum = (t[3] as u128) + carry;
            t[3] = sum as u64;
            t[4] = (sum >> 64) as u64;

            let m = t[0].wrapping_mul(P130_INV64);
            let mut carry = ((t[0] as u128) + (m as u128) * (P130[0] as u128)) >> 64;
            for j in 1..3 {
                let prod = (t[j] as u128) + (m as u128) * (P130[j] as u128) + carry;
                t[j - 1] = prod as u64;
                carry = prod >> 64;
            }
            let s3 = (t[3] as u128) + carry;
            t[2] = s3 as u64;
            t[3] = t[4] + ((s3 >> 64) as u64);
            t[4] = 0;
        }
        let res = [t[0], t[1], t[2]];
        if t[3] != 0 || cmp3(res, P130) != core::cmp::Ordering::Less {
            Fp3L(sub3_raw(res, P130).0)
        } else {
            Fp3L(res)
        }
    }

    #[inline(always)]
    fn sqr(self) -> Self { self.mul(self) }

    fn to_canon(self) -> [u64; 3] { self.mul(Fp3L([1, 0, 0])).0 }

    fn pow(self, exp: [u64; 3]) -> Self {
        // Exact bit-length scan (130 bits, MSB-first binary square-and-multiply, zero wasted squarings!)
        let mut res = Self::ONE;
        let mut started = false;
        for limb in (0..3).rev() {
            let e = exp[limb];
            for bit in (0..64).rev() {
                if started { res = res.sqr(); }
                if ((e >> bit) & 1) != 0 {
                    res = if started { res.mul(self) } else { self };
                    started = true;
                }
            }
        }
        res
    }

    fn inv(self) -> Self { self.pow(P130_INV_EXP) }

    fn sqrt_canon(self) -> Option<Self> {
        if self.is_zero() { return Some(Self::ZERO); }
        let r = self.pow(P130_SQRT_EXP);
        if r.sqr() != self { return None; }
        let rc = r.to_canon();
        if cmp3(rc, P130_HALF) == core::cmp::Ordering::Greater {
            Some(r.neg())
        } else {
            Some(r)
        }
    }
}

// =========================================================================
// Unified Trait for Fp -> Fp2 -> H_7 Isogeny Walk!
// =========================================================================
trait PrimeField: Copy + Clone + PartialEq + Eq {
    const ZERO: Self;
    const ONE: Self;
    const INV2: Self;
    fn is_zero(self) -> bool;
    fn add(self, rhs: Self) -> Self;
    fn sub(self, rhs: Self) -> Self;
    fn neg(self) -> Self;
    fn mul(self, rhs: Self) -> Self;
    fn sqr(self) -> Self;
    fn inv(self) -> Self;
    fn sqrt_canon(self) -> Option<Self>;
}

impl PrimeField for Fp2L {
    const ZERO: Self = Fp2L::ZERO;
    const ONE: Self  = Fp2L::ONE;
    const INV2: Self = Fp2L(P88_INV2);
    #[inline(always)] fn is_zero(self) -> bool { self.is_zero() }
    #[inline(always)] fn add(self, r: Self) -> Self { self.add(r) }
    #[inline(always)] fn sub(self, r: Self) -> Self { self.sub(r) }
    #[inline(always)] fn neg(self) -> Self { self.neg() }
    #[inline(always)] fn mul(self, r: Self) -> Self { self.mul(r) }
    #[inline(always)] fn sqr(self) -> Self { self.sqr() }
    #[inline(always)] fn inv(self) -> Self { self.inv() }
    #[inline(always)] fn sqrt_canon(self) -> Option<Self> { self.sqrt_canon() }
}

impl PrimeField for Fp3L {
    const ZERO: Self = Fp3L::ZERO;
    const ONE: Self  = Fp3L::ONE;
    const INV2: Self = Fp3L(P130_INV2);
    #[inline(always)] fn is_zero(self) -> bool { self.is_zero() }
    #[inline(always)] fn add(self, r: Self) -> Self { self.add(r) }
    #[inline(always)] fn sub(self, r: Self) -> Self { self.sub(r) }
    #[inline(always)] fn neg(self) -> Self { self.neg() }
    #[inline(always)] fn mul(self, r: Self) -> Self { self.mul(r) }
    #[inline(always)] fn sqr(self) -> Self { self.sqr() }
    #[inline(always)] fn inv(self) -> Self { self.inv() }
    #[inline(always)] fn sqrt_canon(self) -> Option<Self> { self.sqrt_canon() }
}

#[derive(Copy, Clone, PartialEq, Eq)]
struct Fp2<F: PrimeField> { re: F, im: F }

impl<F: PrimeField> Fp2<F> {
    const ZERO: Self = Fp2 { re: F::ZERO, im: F::ZERO };
    const ONE: Self  = Fp2 { re: F::ONE,  im: F::ZERO };

    #[inline(always)] fn is_zero(self) -> bool { self.re.is_zero() && self.im.is_zero() }
    #[inline(always)] fn add(self, r: Self) -> Self { Fp2 { re: self.re.add(r.re), im: self.im.add(r.im) } }
    #[inline(always)] fn sub(self, r: Self) -> Self { Fp2 { re: self.re.sub(r.re), im: self.im.sub(r.im) } }
    #[inline(always)] fn neg(self) -> Self { Fp2 { re: self.re.neg(), im: self.im.neg() } }
    #[inline(always)] fn double(self) -> Self { self.add(self) }

    #[inline(always)]
    fn mul_phase(self, q: u8) -> Self {
        match q & 3 {
            0 => self,
            1 => Fp2 { re: self.im.neg(), im: self.re },
            2 => self.neg(),
            _ => Fp2 { re: self.im, im: self.re.neg() },
        }
    }

    #[inline(always)]
    fn mul(self, r: Self) -> Self {
        // Karatsuba: 3 Fp muls!
        let aa = self.re.mul(r.re);
        let bb = self.im.mul(r.im);
        let ab = self.re.add(self.im).mul(r.re.add(r.im));
        Fp2 { re: aa.sub(bb), im: ab.sub(aa).sub(bb) }
    }

    #[inline(always)]
    fn sqr(self) -> Self {
        // 2 Fp muls!
        let re = self.re.add(self.im).mul(self.re.sub(self.im));
        let t = self.re.mul(self.im);
        Fp2 { re, im: t.add(t) }
    }

    #[inline(always)]
    fn mul_small_coeff(self, c: i8) -> Self {
        match c {
            1  => self,
            2  => self.double(),
            -2 => self.double().neg(),
            6  => {
                let d = self.double();
                let t = d.add(self);
                t.double()
            }
            _ => unreachable!(),
        }
    }

    #[inline(always)]
    fn inv(self) -> Self {
        let nrm = self.re.sqr().add(self.im.sqr());
        let inv_n = nrm.inv();
        Fp2 { re: self.re.mul(inv_n), im: self.im.neg().mul(inv_n) }
    }

    fn sqrt_canon(self) -> Self {
        if self.is_zero() { return Self::ZERO; }
        if self.im.is_zero() {
            if let Some(r) = self.re.sqrt_canon() {
                return Fp2 { re: r, im: F::ZERO };
            }
            let r = self.re.neg().sqrt_canon().unwrap();
            return Fp2 { re: F::ZERO, im: r };
        }
        let nrm = self.re.sqr().add(self.im.sqr());
        let delta = nrm.sqrt_canon().unwrap();
        let u = match self.re.add(delta).mul(F::INV2).sqrt_canon() {
            Some(val) => val,
            None => self.re.sub(delta).mul(F::INV2).sqrt_canon().unwrap(),
        };
        if u.is_zero() {
            let v = self.re.neg().sqrt_canon().unwrap();
            return Fp2 { re: F::ZERO, im: v };
        }
        let v = self.im.mul(u.add(u).inv());
        Fp2 { re: u, im: v }
    }
}

#[inline(always)]
fn wht8<F: PrimeField>(mut a: [Fp2<F>; 8]) -> [Fp2<F>; 8] {
    for &step in &[1usize, 2, 4] {
        let mut i = 0;
        while i < 8 {
            for j in i..(i + step) {
                let u = a[j];
                let v = a[j + step];
                a[j] = u.add(v);
                a[j + step] = u.sub(v);
            }
            i += 2 * step;
        }
    }
    a
}

#[inline(always)]
fn wht16<F: PrimeField>(mut a: [Fp2<F>; 16]) -> [Fp2<F>; 16] {
    for &step in &[1usize, 2, 4, 8] {
        let mut i = 0;
        while i < 16 {
            for j in i..(i + step) {
                let u = a[j];
                let v = a[j + step];
                a[j] = u.add(v);
                a[j + step] = u.sub(v);
            }
            i += 2 * step;
        }
    }
    a
}

fn eval_p012<F: PrimeField>(u: &[Fp2<F>; 8]) -> (Fp2<F>, Fp2<F>, Fp2<F>) {
    let mut pows = [[Fp2::<F>::ONE; 6]; 8];
    for k in 0..8 {
        pows[k][1] = u[k];
        pows[k][2] = u[k].sqr();
        pows[k][3] = pows[k][2].mul(u[k]);
        pows[k][4] = pows[k][2].sqr();
        pows[k][5] = pows[k][4].mul(u[k]);
    }
    let eval_t = |terms: &[([(usize, usize); 6], i8, usize); 49]| -> Fp2<F> {
        let mut tot = Fp2::<F>::ZERO;
        for &(pairs, c, _) in terms.iter() {
            let mut prod = pows[pairs[0].0][pairs[0].1];
            for k in 1..6 {
                if pairs[k].1 > 0 {
                    prod = prod.mul(pows[pairs[k].0][pairs[k].1]);
                }
            }
            tot = tot.add(prod.mul_small_coeff(c));
        }
        tot
    };
    (eval_t(&P0_TERMS), eval_t(&P1_TERMS), eval_t(&P2_TERMS))
}

fn check_4eq<F: PrimeField>(u: &[Fp2<F>; 8]) -> bool {
    let (v0, v1, v2) = eval_p012(u);
    if v0 != v1 || v1 != v2 { return false; }
    let hu = wht8(*u);
    let mut su = [Fp2::<F>::ZERO; 8];
    for i in 0..8 { su[i] = hu[PERM_G[i]]; }
    let (w0, w1, w2) = eval_p012(&su);
    w0 == w1 && w1 == w2
}

#[inline(never)]
fn step_h7<F: PrimeField>(u: &[Fp2<F>; 8], b: usize, full_filter: bool) -> [Fp2<F>; 8] {
    let mut u_til = [Fp2::<F>::ZERO; 8];
    let ph = &PHASE_TABLE[b];
    for a in 0..8 {
        u_til[a] = u[a].mul_phase(ph[a]);
    }
    let hu = wht8(u_til);
    let mut hu_sq = [Fp2::<F>::ZERO; 8];
    for a in 0..8 { hu_sq[a] = hu[a].sqr(); }
    let u_next_sq = wht8(hu_sq);

    // Normalize by first nonzero coordinate -> saves 1 sqrt!
    // Use Montgomery batch inversion for all 7 denominators (2*u_a) in Fp2::sqrt_canon!
    let mut lead = 0usize;
    while lead < 8 && u_next_sq[lead].is_zero() { lead += 1; }
    let inv_l = u_next_sq[lead].inv();
    let mut r = [Fp2::<F>::ZERO; 8];
    let mut need_inv_idx = [0usize; 8];
    let mut need_inv_num = [F::ZERO; 8];
    let mut need_inv_den = [F::ZERO; 8];
    let mut n_inv = 0usize;
    for a in 0..8 {
        if a == lead {
            r[a] = Fp2::<F>::ONE;
        } else if !u_next_sq[a].is_zero() {
            let z = u_next_sq[a].mul(inv_l);
            if z.im.is_zero() {
                r[a] = z.sqrt_canon();
            } else {
                let nrm = z.re.sqr().add(z.im.sqr());
                let delta = nrm.sqrt_canon().unwrap();
                let u_re = match z.re.add(delta).mul(F::INV2).sqrt_canon() {
                    Some(val) => val,
                    None => z.re.sub(delta).mul(F::INV2).sqrt_canon().unwrap(),
                };
                if u_re.is_zero() {
                    r[a] = Fp2 { re: F::ZERO, im: z.re.neg().sqrt_canon().unwrap() };
                } else {
                    r[a].re = u_re;
                    need_inv_idx[n_inv] = a;
                    need_inv_num[n_inv] = z.im;
                    need_inv_den[n_inv] = u_re.add(u_re);
                    n_inv += 1;
                }
            }
        }
    }
    if n_inv > 0 {
        let mut pref = [F::ONE; 8];
        pref[0] = need_inv_den[0];
        for k in 1..n_inv { pref[k] = pref[k - 1].mul(need_inv_den[k]); }
        let mut inv_all = pref[n_inv - 1].inv();
        for k in (1..n_inv).rev() {
            let inv_k = inv_all.mul(pref[k - 1]);
            r[need_inv_idx[k]].im = need_inv_num[k].mul(inv_k);
            inv_all = inv_all.mul(need_inv_den[k]);
        }
        r[need_inv_idx[0]].im = need_inv_num[0].mul(inv_all);
    }

    // Precompute powers r[k]^1..5
    let mut pows = [[Fp2::<F>::ONE; 6]; 8];
    for k in 0..8 {
        pows[k][1] = r[k];
        pows[k][2] = r[k].sqr();
        pows[k][3] = pows[k][2].mul(r[k]);
        pows[k][4] = pows[k][2].sqr();
        pows[k][5] = pows[k][4].mul(r[k]);
    }

    // Bucket P0, P1, P2 by 4-bit sign parity mask
    let mut a0 = [Fp2::<F>::ZERO; 16];
    let mut a1 = [Fp2::<F>::ZERO; 16];
    let mut a2 = [Fp2::<F>::ZERO; 16];

    for &(pairs, c, mask) in P0_TERMS.iter() {
        let mut prod = pows[pairs[0].0][pairs[0].1];
        for k in 1..6 { if pairs[k].1 > 0 { prod = prod.mul(pows[pairs[k].0][pairs[k].1]); } }
        a0[mask] = a0[mask].add(prod.mul_small_coeff(c));
    }
    for &(pairs, c, mask) in P1_TERMS.iter() {
        let mut prod = pows[pairs[0].0][pairs[0].1];
        for k in 1..6 { if pairs[k].1 > 0 { prod = prod.mul(pows[pairs[k].0][pairs[k].1]); } }
        a1[mask] = a1[mask].add(prod.mul_small_coeff(c));
    }
    for &(pairs, c, mask) in P2_TERMS.iter() {
        let mut prod = pows[pairs[0].0][pairs[0].1];
        for k in 1..6 { if pairs[k].1 > 0 { prod = prod.mul(pows[pairs[k].0][pairs[k].1]); } }
        a2[mask] = a2[mask].add(prod.mul_small_coeff(c));
    }

    let mut d01 = [Fp2::<F>::ZERO; 16];
    let mut d12 = [Fp2::<F>::ZERO; 16];
    for k in 0..16 {
        d01[k] = a0[k].sub(a1[k]);
        d12[k] = a1[k].sub(a2[k]);
    }
    let v01 = wht16(d01);
    let v12 = wht16(d12);

    for s in 0..16usize {
        if v01[s].is_zero() && v12[s].is_zero() {
            let mut cand = r;
            if (s & 1) != 0 { cand[3] = cand[3].neg(); }
            if (s & 2) != 0 { cand[5] = cand[5].neg(); }
            if (s & 4) != 0 { cand[6] = cand[6].neg(); }
            if (s & 8) != 0 { cand[7] = cand[7].neg(); }
            if !full_filter || check_4eq(&cand) {
                return cand;
            }
        }
    }
    panic!("No valid H_7 sign found!");
}

fn make_seed<F: PrimeField>(r_seed: F) -> [Fp2<F>; 8] {
    let t = Fp2 { re: r_seed, im: r_seed };
    let t2 = t.sqr();
    let t3 = t2.mul(t);
    let u0 = [Fp2::<F>::ONE, t, t2, t, t2, t3, t2, t];
    assert!(check_4eq(&u0));
    let u1 = step_h7(&u0, 2, true);
    step_h7(&u1, 3, true)
}

fn main() {
    println!("==============================================================================");
    println!("H_7 GENUS-3 CUBIC-RM 3-BIT/STEP (2,2,2)-ISOGENY WALK — ZERO-DEP RUST BENCHMARK");
    println!("==============================================================================");

    // --- 1. 88-bit Grover-128 prime (p88, 2-limb CIOS Montgomery) ---
    let u_start_88 = make_seed(Fp2L(P88_RSEED));
    let mut u88 = u_start_88;
    for i in 0..86usize {
        u88 = step_h7(&u88, (i * 5 + 3) & 7, false);
    }
    assert!(check_4eq(&u88), "p88 final vertex failed 4-eq check!");
    let u88_1_re = u88[1].re.to_canon();
    let u88_1_im = u88[1].im.to_canon();
    let exp88_re = [0x592ddf5360b5887du64, 0x00000000002daa8au64];
    let exp88_im = [0x564caf77d7fe6b02u64, 0x000000000055f0c8u64];
    assert_eq!(u88_1_re, exp88_re, "p88 re mismatch vs Python!");
    assert_eq!(u88_1_im, exp88_im, "p88 im mismatch vs Python!");
    println!("[PASS] p88  (88-bit,  86 steps = 258 bits): BIT-FOR-BIT EXACT MATCH WITH PYTHON + 4-EQ VERIFIED!");

    // Benchmark 2000 steps for p88
    let t0 = Instant::now();
    let mut ub = u_start_88;
    for i in 0..2000usize {
        ub = step_h7(&ub, (i * 5 + 3) & 7, false);
    }
    let dt88 = t0.elapsed();
    assert!(check_4eq(&ub));
    let us_step_88 = dt88.as_secs_f64() * 1e6 / 2000.0;
    println!("       p88  latency: {:.2} us/step | 86-step Grover-128 hash (258 bits) = {:.3} ms!",
             us_step_88, us_step_88 * 86.0 / 1000.0);

    // --- 2. 130-bit Tani-128 prime (p130, 3-limb CIOS Montgomery) ---
    let u_start_130 = make_seed(Fp3L(P130_RSEED));
    let mut u130 = u_start_130;
    for i in 0..128usize {
        u130 = step_h7(&u130, (i * 5 + 3) & 7, false);
    }
    assert!(check_4eq(&u130), "p130 final vertex failed 4-eq check!");
    let u130_1_re = u130[1].re.to_canon();
    let u130_1_im = u130[1].im.to_canon();
    let exp130_re = [0x143de86ef127209cu64, 0x24d50928bb1bde83u64, 0x0000000000000000u64];
    let exp130_im = [0x729e92776cf23301u64, 0xb27c4bb2b05d3752u64, 0x0000000000000001u64];
    assert_eq!(u130_1_re, exp130_re, "p130 re mismatch vs Python!");
    assert_eq!(u130_1_im, exp130_im, "p130 im mismatch vs Python!");
    println!("[PASS] p130 (130-bit, 128 steps = 384 bits): BIT-FOR-BIT EXACT MATCH WITH PYTHON + 4-EQ VERIFIED!");

    // Benchmark 2000 steps for p130
    let t1 = Instant::now();
    let mut ub130 = u_start_130;
    for i in 0..2000usize {
        ub130 = step_h7(&ub130, (i * 5 + 3) & 7, false);
    }
    let dt130 = t1.elapsed();
    assert!(check_4eq(&ub130));
    let us_step_130 = dt130.as_secs_f64() * 1e6 / 2000.0;
    println!("       p130 latency: {:.2} us/step | 128-step Tani-128 hash (384 bits) = {:.3} ms!",
             us_step_130, us_step_130 * 128.0 / 1000.0);
}
