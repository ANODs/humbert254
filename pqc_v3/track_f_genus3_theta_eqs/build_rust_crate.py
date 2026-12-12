"""
Generate the zero-dependency Rust crate `h7_isogeny_rs/` for fast 3-bit/step (2,2,2)-isogeny
walks on H_7(F_{p^2}) subset P^7(F_{p^2}) for:
  - p88  = 154742504910672534362390771 (88-bit Grover-128, 2-limb Montgomery)
  - p130 = 680564733841876926926749214863536422987 (130-bit Tani-128, 3-limb Montgomery)
And compute exact Python reference outputs (with deterministic canonical Fp2::sqrt)
to verify BIT-FOR-BIT equality with Rust!
"""

import os
import sympy as sp
import numpy as np

from h7_theta_lib import BITS3_F8, PERM_ALPHA, PERM_GAL, PERM_G, A_ALPHA, G_GRAM

BASE = "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_f_genus3_theta_eqs"
CRATE = os.path.join(BASE, "h7_isogeny_rs")
os.makedirs(os.path.join(CRATE, "src"), exist_ok=True)

# Build P0, P1, P2
def apply_perm_mon(mon, perm):
    return tuple(sorted(perm[i] for i in mon))

def c7_orbit(mon):
    orb = []
    cur = mon
    for _ in range(7):
        if cur not in orb: orb.append(cur)
        cur = apply_perm_mon(cur, PERM_ALPHA)
    return orb

P0_SEEDS = [
    (+1, (0,0,1,1,1,1,5,5,5,5)),
    (+2, (0,0,0,1,1,1,4,5,6,6)),
    (+2, (0,0,1,1,1,3,4,4,5,7)),
    (-2, (0,1,1,1,1,1,4,5,7,7)),
    (-2, (0,1,1,1,1,2,4,5,5,6)),
    (+2, (0,1,1,1,2,2,4,4,4,5)),
    (+6, (1,1,1,3,4,5,5,6,7,7)),
]

P0 = {}
for c, s in P0_SEEDS:
    for m in c7_orbit(s): P0[m] = P0.get(m, 0) + c
P1 = {apply_perm_mon(m, PERM_GAL): c for m, c in P0.items()}
P2 = {apply_perm_mon(m, PERM_GAL): c for m, c in P1.items()}

def mon_sign_mask(mon):
    return (mon.count(3) & 1) | ((mon.count(5) & 1) << 1) | ((mon.count(6) & 1) << 2) | ((mon.count(7) & 1) << 3)

def compile_poly_for_rust(poly):
    # Each term: (exps: [u8; 8], coeff: i8, mask: u8) -> even faster: list of (idx, exp) padded to len 6!
    terms = []
    for m, c in sorted(poly.items()):
        ex = {}
        for idx in m: ex[idx] = ex.get(idx, 0) + 1
        pairs = sorted(ex.items())
        assert len(pairs) <= 6
        # Pad with (0, 0)
        while len(pairs) < 6:
            pairs.append((0, 0))
        terms.append((pairs, c, mon_sign_mask(m)))
    return terms

T0 = compile_poly_for_rust(P0)
T1 = compile_poly_for_rust(P1)
T2 = compile_poly_for_rust(P2)
assert len(T0) == 49 and len(T1) == 49 and len(T2) == 49

A2 = A_ALPHA @ A_ALPHA
B_ALL8 = [G_GRAM @ ((b & 1)*np.eye(3, dtype=int) + ((b>>1)&1)*A_ALPHA + ((b>>2)&1)*A2) for b in range(8)]
PHASE_TABLE = [
    [int(np.array(a) @ B_ALL8[b] @ np.array(a)) % 4 for a in BITS3_F8]
    for b in range(8)
]

# Primes p88 and p130 (p == 27 mod 28)
p88  = 154742504910672534362390771
p130 = 680564733841876926926749214863536422987
assert sp.isprime(p88) and p88 % 28 == 27 and p88.bit_length() == 88
assert sp.isprime(p130) and p130 % 28 == 27 and p130.bit_length() == 130

def mont_params(p, n_limbs):
    R = 1 << (64 * n_limbs)
    R2 = (R * R) % p
    R1 = R % p
    p_inv64 = (-pow(p, -1, 1 << 64)) % (1 << 64)
    p_limbs = [(p >> (64*i)) & ((1<<64)-1) for i in range(n_limbs)]
    r1_limbs = [(R1 >> (64*i)) & ((1<<64)-1) for i in range(n_limbs)]
    r2_limbs = [(R2 >> (64*i)) & ((1<<64)-1) for i in range(n_limbs)]
    exp_sqrt = (p + 1) // 4
    exp_inv = p - 2
    s7 = pow(7, exp_sqrt, p)
    assert (s7 * s7) % p == 7
    # Canonical sqrt(7): <= (p-1)/2
    if s7 > (p - 1) // 2:
        s7 = p - s7
    r_seed = ((3 - s7) * ((p + 1) // 2)) % p
    r_seed_mont = (r_seed * R) % p
    r_seed_limbs = [(r_seed_mont >> (64*i)) & ((1<<64)-1) for i in range(n_limbs)]
    half_p = (p - 1) // 2
    half_limbs = [(half_p >> (64*i)) & ((1<<64)-1) for i in range(n_limbs)]
    inv2_mont = (((p + 1) // 2) * R) % p
    inv2_limbs = [(inv2_mont >> (64*i)) & ((1<<64)-1) for i in range(n_limbs)]
    return dict(
        p=p, p_limbs=p_limbs, p_inv64=p_inv64,
        r1_limbs=r1_limbs, r2_limbs=r2_limbs,
        exp_sqrt=exp_sqrt, exp_inv=exp_inv,
        r_seed=r_seed, r_seed_limbs=r_seed_limbs,
        half_limbs=half_limbs, inv2_limbs=inv2_limbs
    )

M88 = mont_params(p88, 2)
M130 = mont_params(p130, 3)

# Compute exact Python reference walk (with canonical sqrt) for p88 and p130!
def py_canonical_fp_sqrt(x, p):
    x %= p
    if x == 0: return 0
    r = pow(x, (p + 1) // 4, p)
    if (r * r) % p != x: return None
    if r > (p - 1) // 2: r = p - r
    return r

def py_canonical_fp2_sqrt(a, p):
    x, y = a[0] % p, a[1] % p
    half = (p - 1) // 2
    inv2 = (p + 1) // 2
    if x == 0 and y == 0: return (0, 0)
    if y == 0:
        r = py_canonical_fp_sqrt(x, p)
        if r is not None: return (r, 0)
        r = py_canonical_fp_sqrt((-x) % p, p)
        return (0, r)
    nrm = (x*x + y*y) % p
    delta = py_canonical_fp_sqrt(nrm, p)
    assert delta is not None
    u = py_canonical_fp_sqrt(((x + delta) * inv2) % p, p)
    if u is None:
        u = py_canonical_fp_sqrt(((x - delta) * inv2) % p, p)
    assert u is not None
    if u == 0:
        v = py_canonical_fp_sqrt((-x) % p, p)
        return (0, v)
    v = (y * pow((2 * u) % p, -1, p)) % p
    # Canonical sign: u is already in [1, half], so unique!
    return (u, v)

def py_run_ref_walk(p, r_seed, steps_list):
    def add(a, b): return ((a[0]+b[0])%p, (a[1]+b[1])%p)
    def sub(a, b): return ((a[0]-b[0])%p, (a[1]-b[1])%p)
    def neg(a): return ((-a[0])%p, (-a[1])%p)
    def mul(a, b): return ((a[0]*b[0]-a[1]*b[1])%p, (a[0]*b[1]+a[1]*b[0])%p)
    def sqr(a): return ((a[0]*a[0]-a[1]*a[1])%p, (2*a[0]*a[1])%p)
    def mul_i(a, c): return ((a[0]*c)%p, (a[1]*c)%p)
    def inv(a):
        n = (a[0]*a[0]+a[1]*a[1])%p
        in_ = pow(n, -1, p)
        return ((a[0]*in_)%p, (-a[1]*in_)%p)
    def ph(a, q):
        q &= 3
        if q == 0: return a
        if q == 1: return ((-a[1])%p, a[0])
        if q == 2: return ((-a[0])%p, (-a[1])%p)
        return (a[1], (-a[0])%p)
    def wht8(v):
        a = list(v)
        for st in (1,2,4):
            for i in range(0,8,2*st):
                for j in range(i,i+st):
                    u,w = a[j], a[j+st]; a[j]=add(u,w); a[j+st]=sub(u,w)
        return a
    def wht16(v):
        a = list(v)
        for st in (1,2,4,8):
            for i in range(0,16,2*st):
                for j in range(i,i+st):
                    u,w = a[j], a[j+st]; a[j]=add(u,w); a[j+st]=sub(u,w)
        return a
    def eval_p012(u):
        pows = [[(1,0)] for _ in range(8)]
        for k in range(8):
            cur = (1,0)
            for _ in range(5):
                cur = mul(cur, u[k]); pows[k].append(cur)
        res = []
        for T in (T0, T1, T2):
            tot = (0,0)
            for pairs, c, _ in T:
                pr = (1,0)
                for idx, e in pairs:
                    if e > 0: pr = mul(pr, pows[idx][e])
                tot = add(tot, mul_i(pr, c))
            res.append(tot)
        return res
    def check_4eq(u):
        v0,v1,v2 = eval_p012(u)
        if v0 != v1 or v1 != v2: return False
        Hu = wht8(u); Su = [Hu[PERM_G[i]] for i in range(8)]
        w0,w1,w2 = eval_p012(Su)
        return w0 == w1 and w1 == w2

    def step(u, b, full_filter=False):
        u_til = [ph(u[a], PHASE_TABLE[b][a]) for a in range(8)]
        Hu = wht8(u_til)
        u_sq = wht8([sqr(x) for x in Hu])
        lead = next(i for i in range(8) if u_sq[i] != (0,0))
        inv_l = inv(u_sq[lead])
        r = [py_canonical_fp2_sqrt(mul(x, inv_l), p) for x in u_sq]
        pows = [[(1,0)] for _ in range(8)]
        for k in range(8):
            cur = (1,0)
            for _ in range(5):
                cur = mul(cur, r[k]); pows[k].append(cur)
        A = [[(0,0)]*16 for _ in range(3)]
        for ti, T in enumerate((T0, T1, T2)):
            for pairs, c, mask in T:
                pr = (1,0)
                for idx, e in pairs:
                    if e > 0: pr = mul(pr, pows[idx][e])
                A[ti][mask] = add(A[ti][mask], mul_i(pr, c))
        V01 = wht16([sub(A[0][k], A[1][k]) for k in range(16)])
        V12 = wht16([sub(A[1][k], A[2][k]) for k in range(16)])
        for s in range(16):
            if V01[s] == (0,0) and V12[s] == (0,0):
                cand = list(r)
                if (s>>0)&1: cand[3] = neg(cand[3])
                if (s>>1)&1: cand[5] = neg(cand[5])
                if (s>>2)&1: cand[6] = neg(cand[6])
                if (s>>3)&1: cand[7] = neg(cand[7])
                if not full_filter or check_4eq(cand):
                    return cand
        raise RuntimeError("No valid sign found!")

    t = (r_seed, r_seed)
    t2 = sqr(t); t3 = mul(t2, t)
    u = [(1,0), t, t2, t, t2, t3, t2, t]
    # Exit seed: b=2 (full filter), then b=3 (full filter), then steps_list!
    u = step(u, 2, full_filter=True)
    u = step(u, 3, full_filter=True)
    for b in steps_list:
        u = step(u, b, full_filter=False)
    assert check_4eq(u)
    return u

# Deterministic test message: 86 steps for p88 (258 bits), 128 steps for p130 (384 bits)!
STEPS_88  = [(i * 5 + 3) & 7 for i in range(86)]
STEPS_130 = [(i * 5 + 3) & 7 for i in range(128)]

ref_u88  = py_run_ref_walk(p88,  M88['r_seed'],  STEPS_88)
ref_u130 = py_run_ref_walk(p130, M130['r_seed'], STEPS_130)
print(f"Python ref p88  final u[1] = ({ref_u88[1][0]}, {ref_u88[1][1]})")
print(f"Python ref p130 final u[1] = ({ref_u130[1][0]}, {ref_u130[1][1]})")

# Format tables for Rust
def fmt_terms(T, name):
    lines = [f"const {name}: [([(usize, usize); 6], i8, usize); 49] = ["]
    for pairs, c, mask in T:
        p_str = ", ".join(f"({i}, {e})" for i, e in pairs)
        lines.append(f"    ([{p_str}], {c}, {mask}),")
    lines.append("];")
    return "\n".join(lines)

def fmt_limbs(limbs):
    return "[" + ", ".join(f"0x{x:016x}u64" for x in limbs) + "]"

def fmt_bits_u64(val, n_limbs):
    limbs = [(val >> (64*i)) & ((1<<64)-1) for i in range(n_limbs)]
    return fmt_limbs(limbs)

cargo_toml = """[package]
name = "h7_isogeny_rs"
version = "0.1.0"
edition = "2021"

[profile.release]
opt-level = 3
lto = true
codegen-units = 1
"""

with open(os.path.join(CRATE, "Cargo.toml"), "w") as f:
    f.write(cargo_toml)

rust_src = f"""// Zero-dependency Rust implementation of fast 3-bit/step (2,2,2)-isogeny walks
// on the genus-3 Hilbert modular threefold H_7(F_{{p^2}}) subset P^7(F_{{p^2}})
// using our exact integer degree-10 defining equations P_0(u) = P_1(u) = P_2(u)
// and O(1) 16-point Walsh-Hadamard sign solver.

use std::time::Instant;

const PERM_G: [usize; 8] = {list(PERM_G)};

const PHASE_TABLE: [[u8; 8]; 8] = [
""" + "\n".join(f"    {row}," for row in PHASE_TABLE) + """
];

""" + fmt_terms(T0, "P0_TERMS") + "\n\n" + fmt_terms(T1, "P1_TERMS") + "\n\n" + fmt_terms(T2, "P2_TERMS") + f"""

// =========================================================================
// Generic N-limb CIOS Montgomery Prime Field Fp (for p == 27 mod 28)
// =========================================================================
trait FieldSpec: Copy + Clone {{
    const N: usize;
}}

// ---------- 2-limb Fp (p88: 88-bit Grover-128) ----------
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
struct Fp2L([u64; 2]);

const P88: [u64; 2]       = {fmt_limbs(M88['p_limbs'])};
const P88_INV64: u64      = 0x{M88['p_inv64']:016x}u64;
const P88_R1: [u64; 2]    = {fmt_limbs(M88['r1_limbs'])};
const P88_R2: [u64; 2]    = {fmt_limbs(M88['r2_limbs'])};
const P88_HALF: [u64; 2]  = {fmt_limbs(M88['half_limbs'])};
const P88_INV2: [u64; 2]  = {fmt_limbs(M88['inv2_limbs'])};
const P88_SQRT_EXP: [u64; 2] = {fmt_bits_u64(M88['exp_sqrt'], 2)};
const P88_INV_EXP: [u64; 2]  = {fmt_bits_u64(M88['exp_inv'], 2)};
const P88_RSEED: [u64; 2] = {fmt_limbs(M88['r_seed_limbs'])};

#[inline(always)]
fn cmp2(a: [u64; 2], b: [u64; 2]) -> core::cmp::Ordering {{
    if a[1] != b[1] {{ return a[1].cmp(&b[1]); }}
    a[0].cmp(&b[0])
}}

#[inline(always)]
fn sub2_raw(a: [u64; 2], b: [u64; 2]) -> ([u64; 2], bool) {{
    let (d0, br0) = a[0].overflowing_sub(b[0]);
    let (d1a, br1a) = a[1].overflowing_sub(b[1]);
    let (d1, br1b) = d1a.overflowing_sub(br0 as u64);
    ([d0, d1], br1a | br1b)
}}

#[inline(always)]
fn add2_raw(a: [u64; 2], b: [u64; 2]) -> ([u64; 2], bool) {{
    let (s0, c0) = a[0].overflowing_add(b[0]);
    let (s1a, c1a) = a[1].overflowing_add(b[1]);
    let (s1, c1b) = s1a.overflowing_add(c0 as u64);
    ([s0, s1], c1a | c1b)
}}

impl Fp2L {{
    const ZERO: Self = Fp2L([0, 0]);
    const ONE: Self  = Fp2L(P88_R1);

    #[inline(always)]
    fn is_zero(self) -> bool {{ self.0[0] == 0 && self.0[1] == 0 }}

    #[inline(always)]
    fn add(self, rhs: Self) -> Self {{
        let (s, c) = add2_raw(self.0, rhs.0);
        if c || cmp2(s, P88) != core::cmp::Ordering::Less {{
            Fp2L(sub2_raw(s, P88).0)
        }} else {{
            Fp2L(s)
        }}
    }}

    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {{
        let (d, br) = sub2_raw(self.0, rhs.0);
        if br {{ Fp2L(add2_raw(d, P88).0) }} else {{ Fp2L(d) }}
    }}

    #[inline(always)]
    fn neg(self) -> Self {{
        if self.is_zero() {{ self }} else {{ Fp2L(sub2_raw(P88, self.0).0) }}
    }}

    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {{
        // 2-limb CIOS Montgomery multiplication
        let a = self.0;
        let b = rhs.0;
        let mut t = [0u64; 4];
        for i in 0..2 {{
            let mut carry = 0u128;
            for j in 0..2 {{
                let prod = (a[j] as u128) * (b[i] as u128) + (t[j] as u128) + carry;
                t[j] = prod as u64;
                carry = prod >> 64;
            }}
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
        }}
        let res = [t[0], t[1]];
        if t[2] != 0 || cmp2(res, P88) != core::cmp::Ordering::Less {{
            Fp2L(sub2_raw(res, P88).0)
        }} else {{
            Fp2L(res)
        }}
    }}

    #[inline(always)]
    fn sqr(self) -> Self {{ self.mul(self) }}

    fn to_canon(self) -> [u64; 2] {{ self.mul(Fp2L([1, 0])).0 }}

    fn pow(self, exp: [u64; 2]) -> Self {{
        let mut res = Self::ONE;
        let mut base = self;
        for limb in 0..2 {{
            let mut e = exp[limb];
            for _ in 0..64 {{
                if (e & 1) != 0 {{ res = res.mul(base); }}
                base = base.sqr();
                e >>= 1;
            }}
        }}
        res
    }}

    fn inv(self) -> Self {{ self.pow(P88_INV_EXP) }}

    fn sqrt_canon(self) -> Option<Self> {{
        if self.is_zero() {{ return Some(Self::ZERO); }}
        let r = self.pow(P88_SQRT_EXP);
        if r.sqr() != self {{ return None; }}
        let rc = r.to_canon();
        if cmp2(rc, P88_HALF) == core::cmp::Ordering::Greater {{
            Some(r.neg())
        }} else {{
            Some(r)
        }}
    }}
}}

// ---------- 3-limb Fp (p130: 130-bit Tani-128) ----------
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
struct Fp3L([u64; 3]);

const P130: [u64; 3]       = {fmt_limbs(M130['p_limbs'])};
const P130_INV64: u64      = 0x{M130['p_inv64']:016x}u64;
const P130_R1: [u64; 3]    = {fmt_limbs(M130['r1_limbs'])};
const P130_HALF: [u64; 3]  = {fmt_limbs(M130['half_limbs'])};
const P130_INV2: [u64; 3]  = {fmt_limbs(M130['inv2_limbs'])};
const P130_SQRT_EXP: [u64; 3] = {fmt_bits_u64(M130['exp_sqrt'], 3)};
const P130_INV_EXP: [u64; 3]  = {fmt_bits_u64(M130['exp_inv'], 3)};
const P130_RSEED: [u64; 3] = {fmt_limbs(M130['r_seed_limbs'])};

#[inline(always)]
fn cmp3(a: [u64; 3], b: [u64; 3]) -> core::cmp::Ordering {{
    if a[2] != b[2] {{ return a[2].cmp(&b[2]); }}
    if a[1] != b[1] {{ return a[1].cmp(&b[1]); }}
    a[0].cmp(&b[0])
}}

#[inline(always)]
fn sub3_raw(a: [u64; 3], b: [u64; 3]) -> ([u64; 3], bool) {{
    let (d0, br0) = a[0].overflowing_sub(b[0]);
    let (d1a, br1a) = a[1].overflowing_sub(b[1]);
    let (d1, br1b) = d1a.overflowing_sub(br0 as u64);
    let br1 = br1a | br1b;
    let (d2a, br2a) = a[2].overflowing_sub(b[2]);
    let (d2, br2b) = d2a.overflowing_sub(br1 as u64);
    ([d0, d1, d2], br2a | br2b)
}}

#[inline(always)]
fn add3_raw(a: [u64; 3], b: [u64; 3]) -> ([u64; 3], bool) {{
    let (s0, c0) = a[0].overflowing_add(b[0]);
    let (s1a, c1a) = a[1].overflowing_add(b[1]);
    let (s1, c1b) = s1a.overflowing_add(c0 as u64);
    let c1 = c1a | c1b;
    let (s2a, c2a) = a[2].overflowing_add(b[2]);
    let (s2, c2b) = s2a.overflowing_add(c1 as u64);
    ([s0, s1, s2], c2a | c2b)
}}

impl Fp3L {{
    const ZERO: Self = Fp3L([0, 0, 0]);
    const ONE: Self  = Fp3L(P130_R1);

    #[inline(always)]
    fn is_zero(self) -> bool {{ self.0[0] == 0 && self.0[1] == 0 && self.0[2] == 0 }}

    #[inline(always)]
    fn add(self, rhs: Self) -> Self {{
        let (s, c) = add3_raw(self.0, rhs.0);
        if c || cmp3(s, P130) != core::cmp::Ordering::Less {{
            Fp3L(sub3_raw(s, P130).0)
        }} else {{
            Fp3L(s)
        }}
    }}

    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {{
        let (d, br) = sub3_raw(self.0, rhs.0);
        if br {{ Fp3L(add3_raw(d, P130).0) }} else {{ Fp3L(d) }}
    }}

    #[inline(always)]
    fn neg(self) -> Self {{
        if self.is_zero() {{ self }} else {{ Fp3L(sub3_raw(P130, self.0).0) }}
    }}

    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {{
        let a = self.0;
        let b = rhs.0;
        let mut t = [0u64; 5];
        for i in 0..3 {{
            let mut carry = 0u128;
            for j in 0..3 {{
                let prod = (a[j] as u128) * (b[i] as u128) + (t[j] as u128) + carry;
                t[j] = prod as u64;
                carry = prod >> 64;
            }}
            let sum = (t[3] as u128) + carry;
            t[3] = sum as u64;
            t[4] = (sum >> 64) as u64;

            let m = t[0].wrapping_mul(P130_INV64);
            let mut carry = ((t[0] as u128) + (m as u128) * (P130[0] as u128)) >> 64;
            for j in 1..3 {{
                let prod = (t[j] as u128) + (m as u128) * (P130[j] as u128) + carry;
                t[j - 1] = prod as u64;
                carry = prod >> 64;
            }}
            let s3 = (t[3] as u128) + carry;
            t[2] = s3 as u64;
            t[3] = t[4] + ((s3 >> 64) as u64);
            t[4] = 0;
        }}
        let res = [t[0], t[1], t[2]];
        if t[3] != 0 || cmp3(res, P130) != core::cmp::Ordering::Less {{
            Fp3L(sub3_raw(res, P130).0)
        }} else {{
            Fp3L(res)
        }}
    }}

    #[inline(always)]
    fn sqr(self) -> Self {{ self.mul(self) }}

    fn to_canon(self) -> [u64; 3] {{ self.mul(Fp3L([1, 0, 0])).0 }}

    fn pow(self, exp: [u64; 3]) -> Self {{
        let mut res = Self::ONE;
        let mut base = self;
        for limb in 0..3 {{
            let mut e = exp[limb];
            for _ in 0..64 {{
                if (e & 1) != 0 {{ res = res.mul(base); }}
                base = base.sqr();
                e >>= 1;
            }}
        }}
        res
    }}

    fn inv(self) -> Self {{ self.pow(P130_INV_EXP) }}

    fn sqrt_canon(self) -> Option<Self> {{
        if self.is_zero() {{ return Some(Self::ZERO); }}
        let r = self.pow(P130_SQRT_EXP);
        if r.sqr() != self {{ return None; }}
        let rc = r.to_canon();
        if cmp3(rc, P130_HALF) == core::cmp::Ordering::Greater {{
            Some(r.neg())
        }} else {{
            Some(r)
        }}
    }}
}}

// =========================================================================
// Unified Trait for Fp -> Fp2 -> H_7 Isogeny Walk!
// =========================================================================
trait PrimeField: Copy + Clone + PartialEq + Eq {{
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
}}

impl PrimeField for Fp2L {{
    const ZERO: Self = Fp2L::ZERO;
    const ONE: Self  = Fp2L::ONE;
    const INV2: Self = Fp2L(P88_INV2);
    #[inline(always)] fn is_zero(self) -> bool {{ self.is_zero() }}
    #[inline(always)] fn add(self, r: Self) -> Self {{ self.add(r) }}
    #[inline(always)] fn sub(self, r: Self) -> Self {{ self.sub(r) }}
    #[inline(always)] fn neg(self) -> Self {{ self.neg() }}
    #[inline(always)] fn mul(self, r: Self) -> Self {{ self.mul(r) }}
    #[inline(always)] fn sqr(self) -> Self {{ self.sqr() }}
    #[inline(always)] fn inv(self) -> Self {{ self.inv() }}
    #[inline(always)] fn sqrt_canon(self) -> Option<Self> {{ self.sqrt_canon() }}
}}

impl PrimeField for Fp3L {{
    const ZERO: Self = Fp3L::ZERO;
    const ONE: Self  = Fp3L::ONE;
    const INV2: Self = Fp3L(P130_INV2);
    #[inline(always)] fn is_zero(self) -> bool {{ self.is_zero() }}
    #[inline(always)] fn add(self, r: Self) -> Self {{ self.add(r) }}
    #[inline(always)] fn sub(self, r: Self) -> Self {{ self.sub(r) }}
    #[inline(always)] fn neg(self) -> Self {{ self.neg() }}
    #[inline(always)] fn mul(self, r: Self) -> Self {{ self.mul(r) }}
    #[inline(always)] fn sqr(self) -> Self {{ self.sqr() }}
    #[inline(always)] fn inv(self) -> Self {{ self.inv() }}
    #[inline(always)] fn sqrt_canon(self) -> Option<Self> {{ self.sqrt_canon() }}
}}

#[derive(Copy, Clone, PartialEq, Eq)]
struct Fp2<F: PrimeField> {{ re: F, im: F }}

impl<F: PrimeField> Fp2<F> {{
    const ZERO: Self = Fp2 {{ re: F::ZERO, im: F::ZERO }};
    const ONE: Self  = Fp2 {{ re: F::ONE,  im: F::ZERO }};

    #[inline(always)] fn is_zero(self) -> bool {{ self.re.is_zero() && self.im.is_zero() }}
    #[inline(always)] fn add(self, r: Self) -> Self {{ Fp2 {{ re: self.re.add(r.re), im: self.im.add(r.im) }} }}
    #[inline(always)] fn sub(self, r: Self) -> Self {{ Fp2 {{ re: self.re.sub(r.re), im: self.im.sub(r.im) }} }}
    #[inline(always)] fn neg(self) -> Self {{ Fp2 {{ re: self.re.neg(), im: self.im.neg() }} }}
    #[inline(always)] fn double(self) -> Self {{ self.add(self) }}

    #[inline(always)]
    fn mul_phase(self, q: u8) -> Self {{
        match q & 3 {{
            0 => self,
            1 => Fp2 {{ re: self.im.neg(), im: self.re }},
            2 => self.neg(),
            _ => Fp2 {{ re: self.im, im: self.re.neg() }},
        }}
    }}

    #[inline(always)]
    fn mul(self, r: Self) -> Self {{
        // Karatsuba: 3 Fp muls!
        let aa = self.re.mul(r.re);
        let bb = self.im.mul(r.im);
        let ab = self.re.add(self.im).mul(r.re.add(r.im));
        Fp2 {{ re: aa.sub(bb), im: ab.sub(aa).sub(bb) }}
    }}

    #[inline(always)]
    fn sqr(self) -> Self {{
        // 2 Fp muls!
        let re = self.re.add(self.im).mul(self.re.sub(self.im));
        let t = self.re.mul(self.im);
        Fp2 {{ re, im: t.add(t) }}
    }}

    #[inline(always)]
    fn mul_small_coeff(self, c: i8) -> Self {{
        match c {{
            1  => self,
            2  => self.double(),
            -2 => self.double().neg(),
            6  => {{
                let d = self.double();
                let t = d.add(self);
                t.double()
            }}
            _ => unreachable!(),
        }}
    }}

    #[inline(always)]
    fn inv(self) -> Self {{
        let nrm = self.re.sqr().add(self.im.sqr());
        let inv_n = nrm.inv();
        Fp2 {{ re: self.re.mul(inv_n), im: self.im.neg().mul(inv_n) }}
    }}

    fn sqrt_canon(self) -> Self {{
        if self.is_zero() {{ return Self::ZERO; }}
        if self.im.is_zero() {{
            if let Some(r) = self.re.sqrt_canon() {{
                return Fp2 {{ re: r, im: F::ZERO }};
            }}
            let r = self.re.neg().sqrt_canon().unwrap();
            return Fp2 {{ re: F::ZERO, im: r }};
        }}
        let nrm = self.re.sqr().add(self.im.sqr());
        let delta = nrm.sqrt_canon().unwrap();
        let u = match self.re.add(delta).mul(F::INV2).sqrt_canon() {{
            Some(val) => val,
            None => self.re.sub(delta).mul(F::INV2).sqrt_canon().unwrap(),
        }};
        if u.is_zero() {{
            let v = self.re.neg().sqrt_canon().unwrap();
            return Fp2 {{ re: F::ZERO, im: v }};
        }}
        let v = self.im.mul(u.add(u).inv());
        Fp2 {{ re: u, im: v }}
    }}
}}

#[inline(always)]
fn wht8<F: PrimeField>(mut a: [Fp2<F>; 8]) -> [Fp2<F>; 8] {{
    for &step in &[1usize, 2, 4] {{
        let mut i = 0;
        while i < 8 {{
            for j in i..(i + step) {{
                let u = a[j];
                let v = a[j + step];
                a[j] = u.add(v);
                a[j + step] = u.sub(v);
            }}
            i += 2 * step;
        }}
    }}
    a
}}

#[inline(always)]
fn wht16<F: PrimeField>(mut a: [Fp2<F>; 16]) -> [Fp2<F>; 16] {{
    for &step in &[1usize, 2, 4, 8] {{
        let mut i = 0;
        while i < 16 {{
            for j in i..(i + step) {{
                let u = a[j];
                let v = a[j + step];
                a[j] = u.add(v);
                a[j + step] = u.sub(v);
            }}
            i += 2 * step;
        }}
    }}
    a
}}

fn eval_p012<F: PrimeField>(u: &[Fp2<F>; 8]) -> (Fp2<F>, Fp2<F>, Fp2<F>) {{
    let mut pows = [[Fp2::<F>::ONE; 6]; 8];
    for k in 0..8 {{
        pows[k][1] = u[k];
        pows[k][2] = u[k].sqr();
        pows[k][3] = pows[k][2].mul(u[k]);
        pows[k][4] = pows[k][2].sqr();
        pows[k][5] = pows[k][4].mul(u[k]);
    }}
    let eval_t = |terms: &[([(usize, usize); 6], i8, usize); 49]| -> Fp2<F> {{
        let mut tot = Fp2::<F>::ZERO;
        for &(pairs, c, _) in terms.iter() {{
            let mut prod = pows[pairs[0].0][pairs[0].1];
            for k in 1..6 {{
                if pairs[k].1 > 0 {{
                    prod = prod.mul(pows[pairs[k].0][pairs[k].1]);
                }}
            }}
            tot = tot.add(prod.mul_small_coeff(c));
        }}
        tot
    }};
    (eval_t(&P0_TERMS), eval_t(&P1_TERMS), eval_t(&P2_TERMS))
}}

fn check_4eq<F: PrimeField>(u: &[Fp2<F>; 8]) -> bool {{
    let (v0, v1, v2) = eval_p012(u);
    if v0 != v1 || v1 != v2 {{ return false; }}
    let hu = wht8(*u);
    let mut su = [Fp2::<F>::ZERO; 8];
    for i in 0..8 {{ su[i] = hu[PERM_G[i]]; }}
    let (w0, w1, w2) = eval_p012(&su);
    w0 == w1 && w1 == w2
}}

#[inline(never)]
fn step_h7<F: PrimeField>(u: &[Fp2<F>; 8], b: usize, full_filter: bool) -> [Fp2<F>; 8] {{
    let mut u_til = [Fp2::<F>::ZERO; 8];
    let ph = &PHASE_TABLE[b];
    for a in 0..8 {{
        u_til[a] = u[a].mul_phase(ph[a]);
    }}
    let hu = wht8(u_til);
    let mut hu_sq = [Fp2::<F>::ZERO; 8];
    for a in 0..8 {{ hu_sq[a] = hu[a].sqr(); }}
    let u_next_sq = wht8(hu_sq);

    // Normalize by first nonzero coordinate -> saves 1 sqrt!
    let mut lead = 0usize;
    while lead < 8 && u_next_sq[lead].is_zero() {{ lead += 1; }}
    let inv_l = u_next_sq[lead].inv();
    let mut r = [Fp2::<F>::ZERO; 8];
    for a in 0..8 {{
        if a == lead {{
            r[a] = Fp2::<F>::ONE;
        }} else if !u_next_sq[a].is_zero() {{
            r[a] = u_next_sq[a].mul(inv_l).sqrt_canon();
        }}
    }}

    // Precompute powers r[k]^1..5
    let mut pows = [[Fp2::<F>::ONE; 6]; 8];
    for k in 0..8 {{
        pows[k][1] = r[k];
        pows[k][2] = r[k].sqr();
        pows[k][3] = pows[k][2].mul(r[k]);
        pows[k][4] = pows[k][2].sqr();
        pows[k][5] = pows[k][4].mul(r[k]);
    }}

    // Bucket P0, P1, P2 by 4-bit sign parity mask
    let mut a0 = [Fp2::<F>::ZERO; 16];
    let mut a1 = [Fp2::<F>::ZERO; 16];
    let mut a2 = [Fp2::<F>::ZERO; 16];

    for &(pairs, c, mask) in P0_TERMS.iter() {{
        let mut prod = pows[pairs[0].0][pairs[0].1];
        for k in 1..6 {{ if pairs[k].1 > 0 {{ prod = prod.mul(pows[pairs[k].0][pairs[k].1]); }} }}
        a0[mask] = a0[mask].add(prod.mul_small_coeff(c));
    }}
    for &(pairs, c, mask) in P1_TERMS.iter() {{
        let mut prod = pows[pairs[0].0][pairs[0].1];
        for k in 1..6 {{ if pairs[k].1 > 0 {{ prod = prod.mul(pows[pairs[k].0][pairs[k].1]); }} }}
        a1[mask] = a1[mask].add(prod.mul_small_coeff(c));
    }}
    for &(pairs, c, mask) in P2_TERMS.iter() {{
        let mut prod = pows[pairs[0].0][pairs[0].1];
        for k in 1..6 {{ if pairs[k].1 > 0 {{ prod = prod.mul(pows[pairs[k].0][pairs[k].1]); }} }}
        a2[mask] = a2[mask].add(prod.mul_small_coeff(c));
    }}

    let mut d01 = [Fp2::<F>::ZERO; 16];
    let mut d12 = [Fp2::<F>::ZERO; 16];
    for k in 0..16 {{
        d01[k] = a0[k].sub(a1[k]);
        d12[k] = a1[k].sub(a2[k]);
    }}
    let v01 = wht16(d01);
    let v12 = wht16(d12);

    for s in 0..16usize {{
        if v01[s].is_zero() && v12[s].is_zero() {{
            let mut cand = r;
            if (s & 1) != 0 {{ cand[3] = cand[3].neg(); }}
            if (s & 2) != 0 {{ cand[5] = cand[5].neg(); }}
            if (s & 4) != 0 {{ cand[6] = cand[6].neg(); }}
            if (s & 8) != 0 {{ cand[7] = cand[7].neg(); }}
            if !full_filter || check_4eq(&cand) {{
                return cand;
            }}
        }}
    }}
    panic!("No valid H_7 sign found!");
}}

fn make_seed<F: PrimeField>(r_seed: F) -> [Fp2<F>; 8] {{
    let t = Fp2 {{ re: r_seed, im: r_seed }};
    let t2 = t.sqr();
    let t3 = t2.mul(t);
    let u0 = [Fp2::<F>::ONE, t, t2, t, t2, t3, t2, t];
    assert!(check_4eq(&u0));
    let u1 = step_h7(&u0, 2, true);
    step_h7(&u1, 3, true)
}}

fn main() {{
    println!("==============================================================================");
    println!("H_7 GENUS-3 CUBIC-RM 3-BIT/STEP (2,2,2)-ISOGENY WALK — ZERO-DEP RUST BENCHMARK");
    println!("==============================================================================");

    // --- 1. 88-bit Grover-128 prime (p88, 2-limb CIOS Montgomery) ---
    let u_start_88 = make_seed(Fp2L(P88_RSEED));
    let mut u88 = u_start_88;
    for i in 0..86usize {{
        u88 = step_h7(&u88, (i * 5 + 3) & 7, false);
    }}
    assert!(check_4eq(&u88), "p88 final vertex failed 4-eq check!");
    let u88_1_re = u88[1].re.to_canon();
    let u88_1_im = u88[1].im.to_canon();
    let exp88_re = {fmt_bits_u64(ref_u88[1][0], 2)};
    let exp88_im = {fmt_bits_u64(ref_u88[1][1], 2)};
    assert_eq!(u88_1_re, exp88_re, "p88 re mismatch vs Python!");
    assert_eq!(u88_1_im, exp88_im, "p88 im mismatch vs Python!");
    println!("[PASS] p88  (88-bit,  86 steps = 258 bits): BIT-FOR-BIT EXACT MATCH WITH PYTHON + 4-EQ VERIFIED!");

    // Benchmark 2000 steps for p88
    let t0 = Instant::now();
    let mut ub = u_start_88;
    for i in 0..2000usize {{
        ub = step_h7(&ub, (i * 5 + 3) & 7, false);
    }}
    let dt88 = t0.elapsed();
    assert!(check_4eq(&ub));
    let us_step_88 = dt88.as_secs_f64() * 1e6 / 2000.0;
    println!("       p88  latency: {{:.2}} us/step | 86-step Grover-128 hash (258 bits) = {{:.3}} ms!",
             us_step_88, us_step_88 * 86.0 / 1000.0);

    // --- 2. 130-bit Tani-128 prime (p130, 3-limb CIOS Montgomery) ---
    let u_start_130 = make_seed(Fp3L(P130_RSEED));
    let mut u130 = u_start_130;
    for i in 0..128usize {{
        u130 = step_h7(&u130, (i * 5 + 3) & 7, false);
    }}
    assert!(check_4eq(&u130), "p130 final vertex failed 4-eq check!");
    let u130_1_re = u130[1].re.to_canon();
    let u130_1_im = u130[1].im.to_canon();
    let exp130_re = {fmt_bits_u64(ref_u130[1][0], 3)};
    let exp130_im = {fmt_bits_u64(ref_u130[1][1], 3)};
    assert_eq!(u130_1_re, exp130_re, "p130 re mismatch vs Python!");
    assert_eq!(u130_1_im, exp130_im, "p130 im mismatch vs Python!");
    println!("[PASS] p130 (130-bit, 128 steps = 384 bits): BIT-FOR-BIT EXACT MATCH WITH PYTHON + 4-EQ VERIFIED!");

    // Benchmark 2000 steps for p130
    let t1 = Instant::now();
    let mut ub130 = u_start_130;
    for i in 0..2000usize {{
        ub130 = step_h7(&ub130, (i * 5 + 3) & 7, false);
    }}
    let dt130 = t1.elapsed();
    assert!(check_4eq(&ub130));
    let us_step_130 = dt130.as_secs_f64() * 1e6 / 2000.0;
    println!("       p130 latency: {{:.2}} us/step | 128-step Tani-128 hash (384 bits) = {{:.3}} ms!",
             us_step_130, us_step_130 * 128.0 / 1000.0);
}}
"""

with open(os.path.join(CRATE, "src", "main.rs"), "w") as f:
    f.write(rust_src)

print(f"[OK] Wrote Rust crate to {CRATE}")
