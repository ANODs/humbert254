// Zero-dependency 2-limb [u64; 2] Rust engine for Track O (Part O1):
// O_7^+-IdealToIsogeny Balanced-Tree Bridge on H_7(F_{p^2}) subset P^7(F_{p^2})
// Prime: P88_SMOOTH_SPLIT = 91 * 2^81 - 1 (88-bit, v_2(p+1) = 81, P_INV64 = 1, HW((p+1)/4) = 5!)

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



const EVEN_CHARS: [(usize, usize); 36] = [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 0), (1, 2), (1, 4), (1, 6), (2, 0), (2, 1), (2, 4), (2, 5), (3, 0), (3, 3), (3, 4), (3, 7), (4, 0), (4, 1), (4, 2), (4, 3), (5, 0), (5, 2), (5, 5), (5, 7), (6, 0), (6, 1), (6, 6), (6, 7), (7, 0), (7, 3), (7, 5), (7, 6)];

// ---------- 2-limb CIOS Montgomery Fp for P88_SMOOTH_SPLIT = 91 * 2^81 - 1 ----------
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Fp2L([u64; 2]);

const P88S: [u64; 2]      = [0xffffffffffffffffu64, 0x0000000000b5ffffu64];
const P88S_R1: [u64; 2]   = [0x0000016816816816u64, 0x00000000005c0000u64];
const P88S_HALF: [u64; 2] = [0xffffffffffffffffu64, 0x00000000005affffu64];
const P88S_INV2: [u64; 2] = [0x000000b40b40b40bu64, 0x00000000002e0000u64];
const P88S_INV: [u64; 2]  = [0xfffffffffffffffdu64, 0x0000000000b5ffffu64];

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
    const ONE: Self  = Fp2L(P88S_R1);
    const INV2: Self = Fp2L(P88S_INV2);

    #[inline(always)] fn is_zero(self) -> bool { self.0[0] == 0 && self.0[1] == 0 }

    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        let (s, c) = add2_raw(self.0, rhs.0);
        if c || cmp2(s, P88S) != core::cmp::Ordering::Less { Fp2L(sub2_raw(s, P88S).0) } else { Fp2L(s) }
    }

    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        let (d, br) = sub2_raw(self.0, rhs.0);
        if br { Fp2L(add2_raw(d, P88S).0) } else { Fp2L(d) }
    }

    #[inline(always)]
    fn neg(self) -> Self {
        if self.is_zero() { self } else { Fp2L(sub2_raw(P88S, self.0).0) }
    }

    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        // Specialized 2-limb CIOS Montgomery mul with P_INV64 = 1!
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

            // m = t[0] * P_INV64 = t[0] since -p^-1 == 1 (mod 2^64)!
            let m = t[0] as u128;
            let carry0 = ((t[0] as u128) + m * (P88S[0] as u128)) >> 64;
            let prod1 = (t[1] as u128) + m * (P88S[1] as u128) + carry0;
            t[0] = prod1 as u64;
            let s2 = (t[2] as u128) + (prod1 >> 64);
            t[1] = s2 as u64;
            t[2] = t[3] + ((s2 >> 64) as u64);
            t[3] = 0;
        }
        let res = [t[0], t[1]];
        if t[2] != 0 || cmp2(res, P88S) != core::cmp::Ordering::Less {
            Fp2L(sub2_raw(res, P88S).0)
        } else {
            Fp2L(res)
        }
    }

    #[inline(always)] fn sqr(self) -> Self { self.mul(self) }
    #[inline(always)] fn to_canon(self) -> [u64; 2] { self.mul(Fp2L([1, 0])).0 }

    #[inline(always)]
    fn pow_sqrt_exp(self) -> Self {
        // Exact addition chain for (p + 1)/4 = 91 * 2^79!
        // 91 = 0b1011011: only 5 muls + 85 sqrs total!
        let x2 = self.sqr();
        let x3 = x2.mul(self);
        let x5 = x3.mul(x2);
        let x10 = x5.sqr();
        let x11 = x10.mul(self);
        let x22 = x11.sqr();
        let x44 = x22.sqr();
        let x45 = x44.mul(self);
        let x90 = x45.sqr();
        let mut r = x90.mul(self); // self^91
        for _ in 0..79 {
            r = r.sqr();
        }
        r
    }

    fn pow(self, exp: [u64; 2]) -> Self {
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

    fn inv(self) -> Self { self.pow(P88S_INV) }

    fn sqrt_canon(self) -> Option<Self> {
        if self.is_zero() { return Some(Self::ZERO); }
        let r = self.pow_sqrt_exp();
        if r.sqr() != self { return None; }
        let rc = r.to_canon();
        if cmp2(rc, P88S_HALF) == core::cmp::Ordering::Greater { Some(r.neg()) } else { Some(r) }
    }
}

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
struct Fp2 { re: Fp2L, im: Fp2L }

impl Fp2 {
    const ZERO: Self = Fp2 { re: Fp2L::ZERO, im: Fp2L::ZERO };
    const ONE: Self  = Fp2 { re: Fp2L::ONE,  im: Fp2L::ZERO };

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
        let aa = self.re.mul(r.re);
        let bb = self.im.mul(r.im);
        let ab = self.re.add(self.im).mul(r.re.add(r.im));
        Fp2 { re: aa.sub(bb), im: ab.sub(aa).sub(bb) }
    }

    #[inline(always)]
    fn sqr(self) -> Self {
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
            6  => { let d = self.double(); d.add(self).double() }
            _  => unreachable!(),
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
            if let Some(r) = self.re.sqrt_canon() { return Fp2 { re: r, im: Fp2L::ZERO }; }
            return Fp2 { re: Fp2L::ZERO, im: self.re.neg().sqrt_canon().unwrap() };
        }
        let nrm = self.re.sqr().add(self.im.sqr());
        let delta = nrm.sqrt_canon().unwrap();
        let u = match self.re.add(delta).mul(Fp2L::INV2).sqrt_canon() {
            Some(val) => val,
            None => self.re.sub(delta).mul(Fp2L::INV2).sqrt_canon().unwrap(),
        };
        if u.is_zero() {
            return Fp2 { re: Fp2L::ZERO, im: self.re.neg().sqrt_canon().unwrap() };
        }
        Fp2 { re: u, im: self.im.mul(u.add(u).inv()) }
    }
}

#[inline(always)]
fn wht8(mut a: [Fp2; 8]) -> [Fp2; 8] {
    for &step in &[1usize, 2, 4] {
        let mut i = 0;
        while i < 8 {
            for j in i..(i + step) {
                let u = a[j]; let v = a[j + step];
                a[j] = u.add(v); a[j + step] = u.sub(v);
            }
            i += 2 * step;
        }
    }
    a
}

#[inline(always)]
fn wht16(mut a: [Fp2; 16]) -> [Fp2; 16] {
    for &step in &[1usize, 2, 4, 8] {
        let mut i = 0;
        while i < 16 {
            for j in i..(i + step) {
                let u = a[j]; let v = a[j + step];
                a[j] = u.add(v); a[j + step] = u.sub(v);
            }
            i += 2 * step;
        }
    }
    a
}

#[inline(always)]
fn batch_inv_16(vals: &[Fp2; 16]) -> [Fp2; 16] {
    let mut pref = [Fp2::ONE; 16];
    pref[0] = vals[0];
    for i in 1..16 { pref[i] = pref[i - 1].mul(vals[i]); }
    let mut inv_all = pref[15].inv();
    let mut out = [Fp2::ZERO; 16];
    for i in (1..16).rev() {
        out[i] = inv_all.mul(pref[i - 1]);
        inv_all = inv_all.mul(vals[i]);
    }
    out[0] = inv_all;
    out
}

#[inline(always)]
fn batch_inv_8(vals: &[Fp2; 8]) -> [Fp2; 8] {
    let mut pref = [Fp2::ONE; 8];
    pref[0] = vals[0];
    for i in 1..8 { pref[i] = pref[i - 1].mul(vals[i]); }
    let mut inv_all = pref[7].inv();
    let mut out = [Fp2::ZERO; 8];
    for i in (1..8).rev() {
        out[i] = inv_all.mul(pref[i - 1]);
        inv_all = inv_all.mul(vals[i]);
    }
    out[0] = inv_all;
    out
}

#[inline(always)]
fn proj_eq8(a: &[Fp2; 8], b: &[Fp2; 8]) -> bool {
    let mut idx = 0usize;
    while idx < 8 && b[idx].is_zero() { idx += 1; }
    if idx == 8 || a[idx].is_zero() { return false; }
    let ai = a[idx];
    let bi = b[idx];
    for k in 0..8 {
        if a[k].mul(bi) != b[k].mul(ai) { return false; }
    }
    true
}

#[inline(always)]
fn norm_proj8(v: [Fp2; 8]) -> [Fp2; 8] {
    let mut idx = 0usize;
    while idx < 8 && v[idx].is_zero() { idx += 1; }
    if idx == 8 { return v; }
    let inv = v[idx].inv();
    let mut out = [Fp2::ZERO; 8];
    for k in 0..8 { out[k] = v[k].mul(inv); }
    out
}

#[inline(always)]
fn lr_double(inv_u: &[Fp2; 8], inv_y0: &[Fp2; 8], v: &[Fp2; 8]) -> [Fp2; 8] {
    let mut vsq = [Fp2::ZERO; 8];
    for a in 0..8 { vsq[a] = v[a].sqr(); }
    let yz = wht8(vsq);
    let mut w = [Fp2::ZERO; 8];
    for a in 0..8 { w[a] = yz[a].sqr().mul(inv_y0[a]); }
    let hw = wht8(w);
    let mut out = [Fp2::ZERO; 8];
    for a in 0..8 { out[a] = hw[a].mul(inv_u[a]); }
    out
}

#[inline(always)]
fn identify_branch(u: &[Fp2; 8], vq: &[Fp2; 8]) -> usize {
    for b in 0..8usize {
        let ph = &PHASE_TABLE[b];
        let mut ut = [Fp2::ZERO; 8];
        let mut vt = [Fp2::ZERO; 8];
        for a in 0..8 {
            ut[a] = u[a].mul_phase(ph[a]);
            vt[a] = vq[a].mul_phase(ph[a]);
        }
        let hu = wht8(ut);
        let hv = wht8(vt);
        let mut hus = [Fp2::ZERO; 8];
        let mut hvs = [Fp2::ZERO; 8];
        for a in 0..8 { hus[a] = hu[a].sqr(); hvs[a] = hv[a].sqr(); }
        let y0 = wht8(hus);
        let yq = wht8(hvs);
        if proj_eq8(&yq, &y0) { return b; }
    }
    panic!("2-torsion point did not match any branch 0..7!");
}

#[inline(never)]
fn step_h7(u: &[Fp2; 8], b: usize) -> [Fp2; 8] {
    let ph = &PHASE_TABLE[b];
    let mut u_til = [Fp2::ZERO; 8];
    for a in 0..8 { u_til[a] = u[a].mul_phase(ph[a]); }
    let hu = wht8(u_til);
    let mut hu_sq = [Fp2::ZERO; 8];
    for a in 0..8 { hu_sq[a] = hu[a].sqr(); }
    let u_next_sq = wht8(hu_sq);

    let mut lead = 0usize;
    while lead < 8 && u_next_sq[lead].is_zero() { lead += 1; }
    let inv_l = u_next_sq[lead].inv();
    let mut r = [Fp2::ZERO; 8];
    let mut need_idx = [0usize; 8];
    let mut need_num = [Fp2L::ZERO; 8];
    let mut need_den = [Fp2L::ZERO; 8];
    let mut n_inv = 0usize;
    for a in 0..8 {
        if a == lead {
            r[a] = Fp2::ONE;
        } else if !u_next_sq[a].is_zero() {
            let z = u_next_sq[a].mul(inv_l);
            if z.im.is_zero() {
                r[a] = z.sqrt_canon();
            } else {
                let nrm = z.re.sqr().add(z.im.sqr());
                let delta = nrm.sqrt_canon().unwrap();
                let u_re = match z.re.add(delta).mul(Fp2L::INV2).sqrt_canon() {
                    Some(val) => val,
                    None => z.re.sub(delta).mul(Fp2L::INV2).sqrt_canon().unwrap(),
                };
                if u_re.is_zero() {
                    r[a] = Fp2 { re: Fp2L::ZERO, im: z.re.neg().sqrt_canon().unwrap() };
                } else {
                    r[a].re = u_re;
                    need_idx[n_inv] = a;
                    need_num[n_inv] = z.im;
                    need_den[n_inv] = u_re.add(u_re);
                    n_inv += 1;
                }
            }
        }
    }
    if n_inv > 0 {
        let mut pref = [Fp2L::ONE; 8];
        pref[0] = need_den[0];
        for k in 1..n_inv { pref[k] = pref[k - 1].mul(need_den[k]); }
        let mut inv_all = pref[n_inv - 1].inv();
        for k in (1..n_inv).rev() {
            let inv_k = inv_all.mul(pref[k - 1]);
            r[need_idx[k]].im = need_num[k].mul(inv_k);
            inv_all = inv_all.mul(need_den[k]);
        }
        r[need_idx[0]].im = need_num[0].mul(inv_all);
    }

    let mut pows = [[Fp2::ONE; 6]; 8];
    for k in 0..8 {
        pows[k][1] = r[k];
        pows[k][2] = r[k].sqr();
        pows[k][3] = pows[k][2].mul(r[k]);
        pows[k][4] = pows[k][2].sqr();
        pows[k][5] = pows[k][4].mul(r[k]);
    }
    let mut a0 = [Fp2::ZERO; 16];
    let mut a1 = [Fp2::ZERO; 16];
    let mut a2 = [Fp2::ZERO; 16];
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
    let mut d01 = [Fp2::ZERO; 16];
    let mut d12 = [Fp2::ZERO; 16];
    for k in 0..16 { d01[k] = a0[k].sub(a1[k]); d12[k] = a1[k].sub(a2[k]); }
    let v01 = wht16(d01);
    let v12 = wht16(d12);
    for s in 0..16usize {
        if v01[s].is_zero() && v12[s].is_zero() {
            let mut cand = r;
            if (s & 1) != 0 { cand[3] = cand[3].neg(); }
            if (s & 2) != 0 { cand[5] = cand[5].neg(); }
            if (s & 4) != 0 { cand[6] = cand[6].neg(); }
            if (s & 8) != 0 { cand[7] = cand[7].neg(); }
            return cand;
        }
    }
    panic!("WHT-16 failed!");
}

#[inline(never)]
fn balanced_tree_eval(u_entry: [Fp2; 8], vt_entry: [Fp2; 8], steps: usize) -> ([Fp2; 8], Vec<usize>) {
    let mut u_cur = u_entry;
    let mut stack: Vec<([Fp2; 8], usize)> = Vec::with_capacity(16);
    stack.push((vt_entry, steps));
    let mut branches = Vec::with_capacity(steps);

    for _ in 0..steps {
        let mut usq = [Fp2::ZERO; 8];
        for a in 0..8 { usq[a] = u_cur[a].sqr(); }
        let y0_dbl = wht8(usq);
        let mut cat16 = [Fp2::ZERO; 16];
        for a in 0..8 { cat16[a] = u_cur[a]; cat16[8 + a] = y0_dbl[a]; }
        let inv16 = batch_inv_16(&cat16);
        let mut inv_u = [Fp2::ZERO; 8];
        let mut inv_y0 = [Fp2::ZERO; 8];
        for a in 0..8 { inv_u[a] = inv16[a]; inv_y0[a] = inv16[8 + a]; }

        while stack.last().unwrap().1 > 1 {
            let (mut cur_pt, k_ord) = *stack.last().unwrap();
            let split = k_ord >> 1;
            for _ in 0..split { cur_pt = lr_double(&inv_u, &inv_y0, &cur_pt); }
            stack.push((norm_proj8(cur_pt), k_ord - split));
        }

        let (vq, k_top) = stack.pop().unwrap();
        debug_assert_eq!(k_top, 1);
        let b = identify_branch(&u_cur, &vq);
        branches.push(b);
        let u_next = step_h7(&u_cur, b);

        if !stack.is_empty() {
            let ph = &PHASE_TABLE[b];
            let inv_un = batch_inv_8(&u_next);
            for (pt, k_ord) in stack.iter_mut() {
                let mut pt_til = [Fp2::ZERO; 8];
                for a in 0..8 { pt_til[a] = pt[a].mul_phase(ph[a]); }
                let hp = wht8(pt_til);
                let mut hps = [Fp2::ZERO; 8];
                for a in 0..8 { hps[a] = hp[a].sqr(); }
                let yp = wht8(hps);
                let mut p_next = [Fp2::ZERO; 8];
                for a in 0..8 { p_next[a] = yp[a].mul(inv_un[a]); }
                *pt = norm_proj8(p_next);
                *k_ord -= 1;
            }
        }
        u_cur = u_next;
    }
    (u_cur, branches)
}

fn eval_p012(u: &[Fp2; 8]) -> (Fp2, Fp2, Fp2) {
    let mut pows = [[Fp2::ONE; 6]; 8];
    for k in 0..8 {
        pows[k][1] = u[k];
        pows[k][2] = u[k].sqr();
        pows[k][3] = pows[k][2].mul(u[k]);
        pows[k][4] = pows[k][2].sqr();
        pows[k][5] = pows[k][4].mul(u[k]);
    }
    let eval_t = |terms: &[([(usize, usize); 6], i8, usize); 49]| -> Fp2 {
        let mut tot = Fp2::ZERO;
        for &(pairs, c, _) in terms.iter() {
            let mut prod = pows[pairs[0].0][pairs[0].1];
            for k in 1..6 { if pairs[k].1 > 0 { prod = prod.mul(pows[pairs[k].0][pairs[k].1]); } }
            tot = tot.add(prod.mul_small_coeff(c));
        }
        tot
    };
    (eval_t(&P0_TERMS), eval_t(&P1_TERMS), eval_t(&P2_TERMS))
}

fn check_4eq(u: &[Fp2; 8]) -> bool {
    let (v0, v1, v2) = eval_p012(u);
    if v0 != v1 || v1 != v2 { return false; }
    let hu = wht8(*u);
    let mut su = [Fp2::ZERO; 8];
    for i in 0..8 { su[i] = hu[PERM_G[i]]; }
    let (w0, w1, w2) = eval_p012(&su);
    w0 == w1 && w1 == w2
}

fn sp6_vertex_digest(u: &[Fp2; 8]) -> [([u64; 2], [u64; 2]); 36] {
    let mut th8 = [Fp2::ZERO; 36];
    let mut s1 = Fp2::ZERO;
    for (idx, &(e_int, ep_int)) in EVEN_CHARS.iter().enumerate() {
        let mut tot = Fp2::ZERO;
        for c in 0..8usize {
            let term = u[c].mul(u[c ^ e_int]);
            if ((c & ep_int).count_ones() & 1) != 0 {
                tot = tot.sub(term);
            } else {
                tot = tot.add(term);
            }
        }
        let t8 = tot.sqr().sqr();
        th8[idx] = t8;
        s1 = s1.add(t8);
    }
    let inv_s = s1.inv();
    let mut out = [([0u64; 2], [0u64; 2]); 36];
    for i in 0..36 {
        let v = th8[i].mul(inv_s);
        out[i] = (v.re.to_canon(), v.im.to_canon());
    }
    out.sort();
    out
}

fn main() {
    println!("==============================================================================");
    println!("TRACK O (PART O1): 88-BIT [u64; 2] RUST O_7^+-IdealToIsogeny & COLLISION BENCH");
    println!("  Prime: P88_SMOOTH_SPLIT = 91 * 2^81 - 1 (P_INV64 = 1, HW((p+1)/4) = 5)");
    println!("==============================================================================");

    let u1_entry: [Fp2; 8] = [
    Fp2 { re: Fp2L([0x0000016816816816u64, 0x00000000005c0000u64]), im: Fp2L([0x0000000000000000u64, 0x0000000000000000u64]) },
    Fp2 { re: Fp2L([0xd55d8a7c0b44ca74u64, 0x0000000000ac51f7u64]), im: Fp2L([0x16dcd19adf8bc4dau64, 0x0000000000a81b36u64]) },
    Fp2 { re: Fp2L([0x07549e09bafef42eu64, 0x00000000003a439cu64]), im: Fp2L([0x7eb53f75ca84a481u64, 0x000000000048165cu64]) },
    Fp2 { re: Fp2L([0xa257f17d033042ddu64, 0x000000000007e513u64]), im: Fp2L([0x50630df6837d0a3fu64, 0x00000000001f64d2u64]) },
    Fp2 { re: Fp2L([0xb11f75571f353bccu64, 0x000000000057d6eeu64]), im: Fp2L([0xa73ca362949d8374u64, 0x00000000004c0d85u64]) },
    Fp2 { re: Fp2L([0x6227c68340b6da91u64, 0x00000000005b4c99u64]), im: Fp2L([0xa7760f6d40b3576cu64, 0x00000000005bacd9u64]) },
    Fp2 { re: Fp2L([0x5889f092bf4ca893u64, 0x00000000005a5326u64]), im: Fp2L([0x6227c68340b6da91u64, 0x00000000005b4c99u64]) },
    Fp2 { re: Fp2L([0x58c35c9d6b627c8bu64, 0x000000000069f27au64]), im: Fp2L([0xb11f75571f353bccu64, 0x000000000057d6eeu64]) },
];
    let vt1_entry: [Fp2; 8] = [
    Fp2 { re: Fp2L([0x0000016816816816u64, 0x00000000005c0000u64]), im: Fp2L([0x0000000000000000u64, 0x0000000000000000u64]) },
    Fp2 { re: Fp2L([0x399d73013f6863f3u64, 0x000000000001ffd1u64]), im: Fp2L([0x55afd123918d1bf8u64, 0x00000000004be8a9u64]) },
    Fp2 { re: Fp2L([0xab1db562802721bbu64, 0x00000000004ce388u64]), im: Fp2L([0xbca4e2bb03d7b128u64, 0x0000000000afa706u64]) },
    Fp2 { re: Fp2L([0x6d168403d59ada38u64, 0x000000000019fc02u64]), im: Fp2L([0xdafe677ad17c2635u64, 0x0000000000690decu64]) },
    Fp2 { re: Fp2L([0x9102ef4dd2c841a8u64, 0x00000000004bf240u64]), im: Fp2L([0x16601eacf660d1f5u64, 0x00000000008e1129u64]) },
    Fp2 { re: Fp2L([0x3d84f5b6bad1aca4u64, 0x0000000000aad33du64]), im: Fp2L([0xd1bef49caf9342e9u64, 0x00000000008ca622u64]) },
    Fp2 { re: Fp2L([0xc4803147365e2268u64, 0x000000000036a600u64]), im: Fp2L([0x9ce4b1b52e80bc27u64, 0x00000000002b4e4bu64]) },
    Fp2 { re: Fp2L([0x04f7dde617cb5852u64, 0x00000000007fe5e3u64]), im: Fp2L([0x109ba387affa58ecu64, 0x0000000000529e6bu64]) },
];
    let exp1_branches: [usize; 68] = [5, 2, 6, 7, 4, 4, 4, 7, 7, 4, 5, 7, 4, 1, 7, 5, 4, 2, 3, 4, 7, 5, 5, 6, 3, 3, 4, 1, 0, 6, 4, 4, 4, 1, 1, 7, 7, 2, 4, 4, 0, 4, 2, 4, 1, 1, 7, 0, 6, 4, 5, 3, 3, 7, 7, 7, 2, 7, 7, 2, 1, 1, 2, 0, 1, 3, 4, 0];
    let exp1_end: [([u64; 2], [u64; 2]); 8] = [
    ([0x0000000000000001u64, 0x0000000000000000u64], [0x0000000000000000u64, 0x0000000000000000u64]),
    ([0x14080f6c097a070fu64, 0x0000000000004e7fu64], [0xaf79dce50a34a6a5u64, 0x00000000001b4bdfu64]),
    ([0xcfcb73f4a8e0842fu64, 0x00000000002bba5au64], [0x5a1e0d5b0fb97ff3u64, 0x00000000009f258au64]),
    ([0xe3f2e0901e7542fcu64, 0x00000000001cf1e1u64], [0xde1e8c31ad9382f0u64, 0x00000000001595fbu64]),
    ([0x444f70a26b548d2bu64, 0x00000000001ea941u64], [0x172004b8f23378b9u64, 0x00000000001be1a0u64]),
    ([0x0cdeebcb0dd49649u64, 0x000000000025a94bu64], [0x8207ca2ec7a41f35u64, 0x00000000006a902bu64]),
    ([0x278d4b625e43cc44u64, 0x0000000000b173feu64], [0x1050c3bacdd072e8u64, 0x000000000002bb19u64]),
    ([0xfe6c459fe6187bd2u64, 0x000000000052d748u64], [0xc0c3ceeee2e1a72eu64, 0x00000000006668a9u64]),
];

    let u2_entry: [Fp2; 8] = [
    Fp2 { re: Fp2L([0x0000016816816816u64, 0x00000000005c0000u64]), im: Fp2L([0x0000000000000000u64, 0x0000000000000000u64]) },
    Fp2 { re: Fp2L([0x4b735bffe8ae3e02u64, 0x0000000000a9bd50u64]), im: Fp2L([0x97abc2ab7ce954eeu64, 0x00000000003c9ad6u64]) },
    Fp2 { re: Fp2L([0xd4f6469853b50d2au64, 0x00000000003043f1u64]), im: Fp2L([0x4e1202e171ab499eu64, 0x00000000001c0d05u64]) },
    Fp2 { re: Fp2L([0xd4f6469853b50d2au64, 0x00000000003043f1u64]), im: Fp2L([0xa42575b0ca412f49u64, 0x0000000000718521u64]) },
    Fp2 { re: Fp2L([0x1ed6f8306adabd53u64, 0x00000000005c7a74u64]), im: Fp2L([0x0000016816816816u64, 0x00000000005c0000u64]) },
    Fp2 { re: Fp2L([0x0000016816816816u64, 0x00000000005c0000u64]), im: Fp2L([0x1ed6f8306adabd53u64, 0x00000000005c7a74u64]) },
    Fp2 { re: Fp2L([0x31c63197e1cd2cfeu64, 0x000000000001d27du64]), im: Fp2L([0xce39ce681e32d301u64, 0x0000000000b42d82u64]) },
    Fp2 { re: Fp2L([0x561372cf5895e5abu64, 0x000000000055781cu64]), im: Fp2L([0x0000000000000000u64, 0x0000000000000000u64]) },
];
    let vt2_entry: [Fp2; 8] = [
    Fp2 { re: Fp2L([0x0000016816816816u64, 0x00000000005c0000u64]), im: Fp2L([0x0000000000000000u64, 0x0000000000000000u64]) },
    Fp2 { re: Fp2L([0x3905425c53553ce4u64, 0x0000000000685a20u64]), im: Fp2L([0x43e79f83aa27150cu64, 0x0000000000021724u64]) },
    Fp2 { re: Fp2L([0x4f1e303950967424u64, 0x000000000083bd97u64]), im: Fp2L([0x8fb35dfef2e719acu64, 0x0000000000138bb9u64]) },
    Fp2 { re: Fp2L([0x53040b6d16214878u64, 0x000000000093039au64]), im: Fp2L([0x58182d7db2298e2fu64, 0x0000000000181413u64]) },
    Fp2 { re: Fp2L([0xaadd9c46cecdd284u64, 0x000000000015cf23u64]), im: Fp2L([0xe0e8845d98c31303u64, 0x00000000001d305eu64]) },
    Fp2 { re: Fp2L([0x5619e26fd96e3c63u64, 0x00000000009ab9c2u64]), im: Fp2L([0x2f354dd9ea054f99u64, 0x0000000000748eeeu64]) },
    Fp2 { re: Fp2L([0xd55a679b4412e045u64, 0x0000000000388187u64]), im: Fp2L([0xaa505a641eb55d10u64, 0x000000000052d11fu64]) },
    Fp2 { re: Fp2L([0x2eea058e1e3c47f6u64, 0x000000000016d7cau64]), im: Fp2L([0x8aea88208e0c00e0u64, 0x00000000009e1becu64]) },
];
    let exp2_branches: [usize; 68] = [3, 6, 0, 1, 2, 0, 0, 4, 7, 6, 1, 0, 7, 5, 5, 5, 0, 7, 5, 7, 3, 4, 1, 3, 5, 4, 3, 2, 0, 0, 3, 6, 1, 3, 5, 1, 7, 2, 4, 0, 5, 2, 3, 2, 3, 6, 1, 0, 1, 1, 1, 1, 6, 7, 5, 6, 6, 7, 7, 3, 4, 2, 0, 1, 6, 3, 3, 0];
    let exp2_end: [([u64; 2], [u64; 2]); 8] = [
    ([0x0000000000000001u64, 0x0000000000000000u64], [0x0000000000000000u64, 0x0000000000000000u64]),
    ([0x2d15dde95e94d3a1u64, 0x0000000000310e20u64], [0x41c580b4956f5feeu64, 0x0000000000a5bf01u64]),
    ([0x1a93e4aa009cc466u64, 0x0000000000207f82u64], [0x9465d703fddb1930u64, 0x00000000002818f9u64]),
    ([0x5b11dcaae8774c4bu64, 0x0000000000773bd4u64], [0x34fe5f481cc4c918u64, 0x0000000000982b09u64]),
    ([0xbd8e8b6c232c7e2fu64, 0x000000000045b715u64], [0x6046b2429031749du64, 0x00000000004fe662u64]),
    ([0xa8e9103f56ed3b5au64, 0x0000000000ab095du64], [0xd816391671ec9fb5u64, 0x00000000004998edu64]),
    ([0x7ce1c8ab451ffd52u64, 0x0000000000297f8bu64], [0xebdbfc38f8aa1f49u64, 0x00000000001de8ddu64]),
    ([0x850dd722ccc5573fu64, 0x0000000000b1fa38u64], [0xc9e418baaf4e2895u64, 0x0000000000b2c117u64]),
];

    // 1. Exact bit-for-bit cross-verification against Python!
    let (u1_end, br1) = balanced_tree_eval(u1_entry, vt1_entry, 68);
    let (u2_end, br2) = balanced_tree_eval(u2_entry, vt2_entry, 68);
    assert_eq!(br1.as_slice(), &exp1_branches[..], "Path 1 branch mismatch vs Python!");
    assert_eq!(br2.as_slice(), &exp2_branches[..], "Path 2 branch mismatch vs Python!");
    for k in 0..8 {
        assert_eq!((u1_end[k].re.to_canon(), u1_end[k].im.to_canon()), exp1_end[k], "Path 1 u_end mismatch!");
        assert_eq!((u2_end[k].re.to_canon(), u2_end[k].im.to_canon()), exp2_end[k], "Path 2 u_end mismatch!");
    }
    assert!(check_4eq(&u1_end) && check_4eq(&u2_end), "Final 4-eq check failed!");
    let d1 = sp6_vertex_digest(&u1_end);
    let d2 = sp6_vertex_digest(&u2_end);
    assert_eq!(d1, d2, "Sp_6(Z) theta_e^8 collision digest mismatch!");
    println!("  [BIT-EXACT VERIFIED] Path 1 (68/68 steps) & Path 2 (68/68 steps) match Python 100%!");
    println!("  [GENUS-3 COLLISION]  Sp_6(Z) theta_e^8 digest(Path 1) == digest(Path 2): TRUE!");

    // 2. Benchmark full 68-step balanced-tree O_7^+-IdealToIsogeny (204 bits)!
    let n_tree = 200usize;
    let t0 = Instant::now();
    let mut acc = Fp2::ZERO;
    for _ in 0..n_tree {
        let (ue, _) = balanced_tree_eval(u1_entry, vt1_entry, 68);
        acc = acc.add(ue[1]);
    }
    let dt_tree_us = t0.elapsed().as_secs_f64() * 1e6 / (n_tree as f64);

    // 3. Benchmark pure WHT-16 step_h7 on P88_SMOOTH_SPLIT (P_INV64=1, HW_sqrt=5)!
    let n_step = 2000usize;
    let t1 = Instant::now();
    let mut cur = u1_entry;
    for i in 0..n_step {
        cur = step_h7(&cur, exp1_branches[i % 68]);
    }
    let dt_step_us = t1.elapsed().as_secs_f64() * 1e6 / (n_step as f64);
    acc = acc.add(cur[1]);

    println!("  [RUST BENCH (M4 Pro, [u64; 2], single core)]:");
    println!("    WHT-16 step_h7 (3 bits/step):              {:.2} us/step  ({:.2} us/bit, 86-step hash = {:.3} ms)",
             dt_step_us, dt_step_us / 3.0, dt_step_us * 86.0 / 1000.0);
    println!("    Balanced-Tree O_7^+-IdealToIsogeny (68 st): {:.3} ms total ({:.2} us/step, 204 bits)",
             dt_tree_us / 1000.0, dt_tree_us / (68 as f64));
    if acc.re.0[0] == 0xdeadbeefcafebabe { println!("{:?}", acc); }
}
