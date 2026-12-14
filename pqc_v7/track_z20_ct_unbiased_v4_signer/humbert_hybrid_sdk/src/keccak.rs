//! Pure-Rust, zero-dependency, `#![forbid(unsafe_code)]` NIST FIPS 202
//! Keccak-f[1600], SHAKE128 (rate = 168 B), and SHAKE256 (rate = 136 B) streaming XOFs.

use ct_zeroize::Zeroize;

const RC: [u64; 24] = [
    0x0000000000000001,
    0x0000000000008082,
    0x800000000000808a,
    0x8000000080008000,
    0x000000000000808b,
    0x0000000080000001,
    0x8000000080008081,
    0x8000000000008009,
    0x000000000000008a,
    0x0000000000000088,
    0x0000000080008009,
    0x000000008000000a,
    0x000000008000808b,
    0x800000000000008b,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000000080,
    0x000000000000800a,
    0x800000008000000a,
    0x8000000080008081,
    0x8000000000008080,
    0x0000000080000001,
    0x8000000080008008,
];

const RHO: [u32; 24] = [
    1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14, 27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44,
];

const PI: [usize; 24] = [
    10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1,
];

#[inline]
pub fn keccak_f1600(st: &mut [u64; 25]) {
    for &rc in &RC {
        let mut c = [0u64; 5];
        for x in 0..5 {
            c[x] = st[x] ^ st[x + 5] ^ st[x + 10] ^ st[x + 15] ^ st[x + 20];
        }
        for x in 0..5 {
            let t = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
            for y in (0..25).step_by(5) {
                st[y + x] ^= t;
            }
        }
        let mut cur = st[1];
        for i in 0..24 {
            let j = PI[i];
            let tmp = st[j];
            st[j] = cur.rotate_left(RHO[i]);
            cur = tmp;
        }
        for y in (0..25).step_by(5) {
            let t = [st[y], st[y + 1], st[y + 2], st[y + 3], st[y + 4]];
            for x in 0..5 {
                st[y + x] = t[x] ^ ((!t[(x + 1) % 5]) & t[(x + 2) % 5]);
            }
        }
        st[0] ^= rc;
    }
}

#[derive(Clone)]
pub struct ShakeXof<const RATE: usize> {
    st: [u64; 25],
    buf: [u8; RATE],
    pos: usize,
    squeezing: bool,
}

impl<const RATE: usize> ShakeXof<RATE> {
    #[inline]
    pub fn new() -> Self {
        Self {
            st: [0u64; 25],
            buf: [0u8; RATE],
            pos: 0,
            squeezing: false,
        }
    }

    #[inline]
    fn xor_block_and_permute(&mut self) {
        let lanes = RATE / 8;
        for i in 0..lanes {
            let w = u64::from_le_bytes([
                self.buf[8 * i],
                self.buf[8 * i + 1],
                self.buf[8 * i + 2],
                self.buf[8 * i + 3],
                self.buf[8 * i + 4],
                self.buf[8 * i + 5],
                self.buf[8 * i + 6],
                self.buf[8 * i + 7],
            ]);
            self.st[i] ^= w;
        }
        keccak_f1600(&mut self.st);
    }

    #[inline]
    fn fill_squeeze_buf(&mut self) {
        let lanes = RATE / 8;
        for i in 0..lanes {
            let bytes = self.st[i].to_le_bytes();
            self.buf[8 * i..8 * i + 8].copy_from_slice(&bytes);
        }
    }

    pub fn absorb(&mut self, mut input: &[u8]) {
        debug_assert!(!self.squeezing, "cannot absorb after finalize");
        while !input.is_empty() {
            let take = (RATE - self.pos).min(input.len());
            self.buf[self.pos..self.pos + take].copy_from_slice(&input[..take]);
            self.pos += take;
            input = &input[take..];
            if self.pos == RATE {
                self.xor_block_and_permute();
                self.pos = 0;
            }
        }
    }

    pub fn finalize(&mut self) {
        if self.squeezing {
            return;
        }
        self.buf[self.pos..].fill(0);
        self.buf[self.pos] ^= 0x1F;
        self.buf[RATE - 1] ^= 0x80;
        self.xor_block_and_permute();
        self.fill_squeeze_buf();
        self.pos = 0;
        self.squeezing = true;
    }

    pub fn squeeze(&mut self, mut out: &mut [u8]) {
        if !self.squeezing {
            self.finalize();
        }
        while !out.is_empty() {
            if self.pos == RATE {
                keccak_f1600(&mut self.st);
                self.fill_squeeze_buf();
                self.pos = 0;
            }
            let take = (RATE - self.pos).min(out.len());
            out[..take].copy_from_slice(&self.buf[self.pos..self.pos + take]);
            self.pos += take;
            out = &mut out[take..];
        }
    }

    #[inline]
    pub fn squeeze_byte(&mut self) -> u8 {
        if !self.squeezing {
            self.finalize();
        }
        if self.pos == RATE {
            keccak_f1600(&mut self.st);
            self.fill_squeeze_buf();
            self.pos = 0;
        }
        let b = self.buf[self.pos];
        self.pos += 1;
        b
    }

    #[inline]
    pub fn squeeze_array<const N: usize>(&mut self) -> [u8; N] {
        let mut out = [0u8; N];
        self.squeeze(&mut out);
        out
    }
}

impl<const RATE: usize> Default for ShakeXof<RATE> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const RATE: usize> Zeroize for ShakeXof<RATE> {
    fn zeroize(&mut self) {
        self.st.zeroize();
        self.buf.zeroize();
        self.pos.zeroize();
        self.squeezing.zeroize();
    }
}

impl<const RATE: usize> Drop for ShakeXof<RATE> {
    fn drop(&mut self) {
        self.zeroize();
    }
}

pub type Shake128 = ShakeXof<168>;
pub type Shake256 = ShakeXof<136>;

pub fn shake256(input: &[u8], out_len: usize) -> Vec<u8> {
    let mut xof = Shake256::new();
    xof.absorb(input);
    let mut out = vec![0u8; out_len];
    xof.squeeze(&mut out);
    out
}

pub fn shake256_fixed<const N: usize>(input: &[u8]) -> [u8; N] {
    let mut xof = Shake256::new();
    xof.absorb(input);
    xof.squeeze_array::<N>()
}

pub fn shake128(input: &[u8], out_len: usize) -> Vec<u8> {
    let mut xof = Shake128::new();
    xof.absorb(input);
    let mut out = vec![0u8; out_len];
    xof.squeeze(&mut out);
    out
}
