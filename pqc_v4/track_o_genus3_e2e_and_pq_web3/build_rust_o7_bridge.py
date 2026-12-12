#!/usr/bin/env python3
"""
build_rust_o7_bridge.py
Generates the zero-dependency 2-limb [u64; 2] Rust crate `rust_o7_bridge/`
for P88_SMOOTH_SPLIT = 91 * 2^81 - 1 (P_INV64 = 1, HW((p+1)/4) = 5!),
embedding the exact verified 70-step (210-bit) Genus-3 O_7^+ collision vectors
from `o7_bridge_vectors.json` for bit-for-bit cross-verification and M4 Pro benchmarking.
"""
import json
import os
import sys

sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_f_genus3_theta_eqs")
import h7_theta_lib as h7

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
VEC_PATH = os.path.join(BASE_DIR, "o7_bridge_vectors.json")
CRATE_DIR = os.path.join(BASE_DIR, "rust_o7_bridge")

# Extract P0_TERMS, P1_TERMS, P2_TERMS identically to Track F's h7_isogeny_rs
with open("/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_f_genus3_theta_eqs/h7_isogeny_rs/src/main.rs") as fh:
    tf_lines = fh.readlines()
poly_block = "".join(tf_lines[7:176])

with open(VEC_PATH) as fh:
    vec = json.load(fh)

p = int(vec["p_dec"])
assert p == (91 << 81) - 1
R = 1 << 128

def to_limbs_str(x):
    return f"[0x{x & ((1 << 64) - 1):016x}u64, 0x{x >> 64:016x}u64]"

def to_mont_fp2_arr(arr8):
    rows = []
    for re_s, im_s in arr8:
        re_m = (int(re_s) * R) % p
        im_m = (int(im_s) * R) % p
        rows.append(f"    Fp2 {{ re: Fp2L({to_limbs_str(re_m)}), im: Fp2L({to_limbs_str(im_m)}) }},")
    return "[\n" + "\n".join(rows) + "\n]"

def to_canon_fp2_arr(arr8):
    rows = []
    for re_s, im_s in arr8:
        rows.append(f"    ({to_limbs_str(int(re_s))}, {to_limbs_str(int(im_s))}),")
    return "[\n" + "\n".join(rows) + "\n]"

# Even characteristics (36 pairs of (e_int, epsp_int))
even_chars_rs = []
for eps, epsp in h7.EVEN_CHARS:
    e_int = eps[0] + 2 * eps[1] + 4 * eps[2]
    ep_int = epsp[0] + 2 * epsp[1] + 4 * epsp[2]
    even_chars_rs.append(f"({e_int}, {ep_int})")
even_chars_str = ", ".join(even_chars_rs)

p1 = vec["path1"]
p2 = vec["path2"]
rem1 = vec["e"] - p1["early_steps"]
rem2 = vec["e"] - p2["early_steps"]
assert rem1 == rem2 == 68

cargo_toml = """[package]
name = "rust_o7_bridge"
version = "0.1.0"
edition = "2021"

[profile.release]
opt-level = 3
lto = true
codegen-units = 1
"""

main_rs = f"""// Zero-dependency 2-limb [u64; 2] Rust engine for Track O (Part O1):
// O_7^+-IdealToIsogeny Balanced-Tree Bridge on H_7(F_{{p^2}}) subset P^7(F_{{p^2}})
// Prime: P88_SMOOTH_SPLIT = 91 * 2^81 - 1 (88-bit, v_2(p+1) = 81, P_INV64 = 1, HW((p+1)/4) = 5!)

use std::time::Instant;

{poly_block}

const EVEN_CHARS: [(usize, usize); 36] = [{even_chars_str}];

// ---------- 2-limb CIOS Montgomery Fp for P88_SMOOTH_SPLIT = 91 * 2^81 - 1 ----------
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Fp2L([u64; 2]);

const P88S: [u64; 2]      = {to_limbs_str(p)};
const P88S_R1: [u64; 2]   = {to_limbs_str(R % p)};
const P88S_HALF: [u64; 2] = {to_limbs_str(p >> 1)};
const P88S_INV2: [u64; 2] = {to_limbs_str((pow(2, -1, p) * R) % p)};
const P88S_INV: [u64; 2]  = {to_limbs_str(p - 2)};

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
    const ONE: Self  = Fp2L(P88S_R1);
    const INV2: Self = Fp2L(P88S_INV2);

    #[inline(always)] fn is_zero(self) -> bool {{ self.0[0] == 0 && self.0[1] == 0 }}

    #[inline(always)]
    fn add(self, rhs: Self) -> Self {{
        let (s, c) = add2_raw(self.0, rhs.0);
        if c || cmp2(s, P88S) != core::cmp::Ordering::Less {{ Fp2L(sub2_raw(s, P88S).0) }} else {{ Fp2L(s) }}
    }}

    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {{
        let (d, br) = sub2_raw(self.0, rhs.0);
        if br {{ Fp2L(add2_raw(d, P88S).0) }} else {{ Fp2L(d) }}
    }}

    #[inline(always)]
    fn neg(self) -> Self {{
        if self.is_zero() {{ self }} else {{ Fp2L(sub2_raw(P88S, self.0).0) }}
    }}

    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {{
        // Specialized 2-limb CIOS Montgomery mul with P_INV64 = 1!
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

            // m = t[0] * P_INV64 = t[0] since -p^{-1} == 1 (mod 2^64)!
            let m = t[0] as u128;
            let carry0 = ((t[0] as u128) + m * (P88S[0] as u128)) >> 64;
            let prod1 = (t[1] as u128) + m * (P88S[1] as u128) + carry0;
            t[0] = prod1 as u64;
            let s2 = (t[2] as u128) + (prod1 >> 64);
            t[1] = s2 as u64;
            t[2] = t[3] + ((s2 >> 64) as u64);
            t[3] = 0;
        }}
        let res = [t[0], t[1]];
        if t[2] != 0 || cmp2(res, P88S) != core::cmp::Ordering::Less {{
            Fp2L(sub2_raw(res, P88S).0)
        }} else {{
            Fp2L(res)
        }}
    }}

    #[inline(always)] fn sqr(self) -> Self {{ self.mul(self) }}
    #[inline(always)] fn to_canon(self) -> [u64; 2] {{ self.mul(Fp2L([1, 0])).0 }}

    #[inline(always)]
    fn pow_sqrt_exp(self) -> Self {{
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
        for _ in 0..79 {{
            r = r.sqr();
        }}
        r
    }}

    fn pow(self, exp: [u64; 2]) -> Self {{
        let mut res = Self::ONE;
        let mut started = false;
        for limb in (0..2).rev() {{
            let e = exp[limb];
            for bit in (0..64).rev() {{
                if started {{ res = res.sqr(); }}
                if ((e >> bit) & 1) != 0 {{
                    res = if started {{ res.mul(self) }} else {{ self }};
                    started = true;
                }}
            }}
        }}
        res
    }}

    fn inv(self) -> Self {{ self.pow(P88S_INV) }}

    fn sqrt_canon(self) -> Option<Self> {{
        if self.is_zero() {{ return Some(Self::ZERO); }}
        let r = self.pow_sqrt_exp();
        if r.sqr() != self {{ return None; }}
        let rc = r.to_canon();
        if cmp2(rc, P88S_HALF) == core::cmp::Ordering::Greater {{ Some(r.neg()) }} else {{ Some(r) }}
    }}
}}

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
struct Fp2 {{ re: Fp2L, im: Fp2L }}

impl Fp2 {{
    const ZERO: Self = Fp2 {{ re: Fp2L::ZERO, im: Fp2L::ZERO }};
    const ONE: Self  = Fp2 {{ re: Fp2L::ONE,  im: Fp2L::ZERO }};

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
        let aa = self.re.mul(r.re);
        let bb = self.im.mul(r.im);
        let ab = self.re.add(self.im).mul(r.re.add(r.im));
        Fp2 {{ re: aa.sub(bb), im: ab.sub(aa).sub(bb) }}
    }}

    #[inline(always)]
    fn sqr(self) -> Self {{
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
            6  => {{ let d = self.double(); d.add(self).double() }}
            _  => unreachable!(),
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
            if let Some(r) = self.re.sqrt_canon() {{ return Fp2 {{ re: r, im: Fp2L::ZERO }}; }}
            return Fp2 {{ re: Fp2L::ZERO, im: self.re.neg().sqrt_canon().unwrap() }};
        }}
        let nrm = self.re.sqr().add(self.im.sqr());
        let delta = nrm.sqrt_canon().unwrap();
        let u = match self.re.add(delta).mul(Fp2L::INV2).sqrt_canon() {{
            Some(val) => val,
            None => self.re.sub(delta).mul(Fp2L::INV2).sqrt_canon().unwrap(),
        }};
        if u.is_zero() {{
            return Fp2 {{ re: Fp2L::ZERO, im: self.re.neg().sqrt_canon().unwrap() }};
        }}
        Fp2 {{ re: u, im: self.im.mul(u.add(u).inv()) }}
    }}
}}

#[inline(always)]
fn wht8(mut a: [Fp2; 8]) -> [Fp2; 8] {{
    for &step in &[1usize, 2, 4] {{
        let mut i = 0;
        while i < 8 {{
            for j in i..(i + step) {{
                let u = a[j]; let v = a[j + step];
                a[j] = u.add(v); a[j + step] = u.sub(v);
            }}
            i += 2 * step;
        }}
    }}
    a
}}

#[inline(always)]
fn wht16(mut a: [Fp2; 16]) -> [Fp2; 16] {{
    for &step in &[1usize, 2, 4, 8] {{
        let mut i = 0;
        while i < 16 {{
            for j in i..(i + step) {{
                let u = a[j]; let v = a[j + step];
                a[j] = u.add(v); a[j + step] = u.sub(v);
            }}
            i += 2 * step;
        }}
    }}
    a
}}

#[inline(always)]
fn batch_inv_16(vals: &[Fp2; 16]) -> [Fp2; 16] {{
    let mut pref = [Fp2::ONE; 16];
    pref[0] = vals[0];
    for i in 1..16 {{ pref[i] = pref[i - 1].mul(vals[i]); }}
    let mut inv_all = pref[15].inv();
    let mut out = [Fp2::ZERO; 16];
    for i in (1..16).rev() {{
        out[i] = inv_all.mul(pref[i - 1]);
        inv_all = inv_all.mul(vals[i]);
    }}
    out[0] = inv_all;
    out
}}

#[inline(always)]
fn batch_inv_8(vals: &[Fp2; 8]) -> [Fp2; 8] {{
    let mut pref = [Fp2::ONE; 8];
    pref[0] = vals[0];
    for i in 1..8 {{ pref[i] = pref[i - 1].mul(vals[i]); }}
    let mut inv_all = pref[7].inv();
    let mut out = [Fp2::ZERO; 8];
    for i in (1..8).rev() {{
        out[i] = inv_all.mul(pref[i - 1]);
        inv_all = inv_all.mul(vals[i]);
    }}
    out[0] = inv_all;
    out
}}

#[inline(always)]
fn proj_eq8(a: &[Fp2; 8], b: &[Fp2; 8]) -> bool {{
    let mut idx = 0usize;
    while idx < 8 && b[idx].is_zero() {{ idx += 1; }}
    if idx == 8 || a[idx].is_zero() {{ return false; }}
    let ai = a[idx];
    let bi = b[idx];
    for k in 0..8 {{
        if a[k].mul(bi) != b[k].mul(ai) {{ return false; }}
    }}
    true
}}

#[inline(always)]
fn norm_proj8(v: [Fp2; 8]) -> [Fp2; 8] {{
    let mut idx = 0usize;
    while idx < 8 && v[idx].is_zero() {{ idx += 1; }}
    if idx == 8 {{ return v; }}
    let inv = v[idx].inv();
    let mut out = [Fp2::ZERO; 8];
    for k in 0..8 {{ out[k] = v[k].mul(inv); }}
    out
}}

#[inline(always)]
fn lr_double(inv_u: &[Fp2; 8], inv_y0: &[Fp2; 8], v: &[Fp2; 8]) -> [Fp2; 8] {{
    let mut vsq = [Fp2::ZERO; 8];
    for a in 0..8 {{ vsq[a] = v[a].sqr(); }}
    let yz = wht8(vsq);
    let mut w = [Fp2::ZERO; 8];
    for a in 0..8 {{ w[a] = yz[a].sqr().mul(inv_y0[a]); }}
    let hw = wht8(w);
    let mut out = [Fp2::ZERO; 8];
    for a in 0..8 {{ out[a] = hw[a].mul(inv_u[a]); }}
    out
}}

#[inline(always)]
fn identify_branch(u: &[Fp2; 8], vq: &[Fp2; 8]) -> usize {{
    for b in 0..8usize {{
        let ph = &PHASE_TABLE[b];
        let mut ut = [Fp2::ZERO; 8];
        let mut vt = [Fp2::ZERO; 8];
        for a in 0..8 {{
            ut[a] = u[a].mul_phase(ph[a]);
            vt[a] = vq[a].mul_phase(ph[a]);
        }}
        let hu = wht8(ut);
        let hv = wht8(vt);
        let mut hus = [Fp2::ZERO; 8];
        let mut hvs = [Fp2::ZERO; 8];
        for a in 0..8 {{ hus[a] = hu[a].sqr(); hvs[a] = hv[a].sqr(); }}
        let y0 = wht8(hus);
        let yq = wht8(hvs);
        if proj_eq8(&yq, &y0) {{ return b; }}
    }}
    panic!("2-torsion point did not match any branch 0..7!");
}}

#[inline(never)]
fn step_h7(u: &[Fp2; 8], b: usize) -> [Fp2; 8] {{
    let ph = &PHASE_TABLE[b];
    let mut u_til = [Fp2::ZERO; 8];
    for a in 0..8 {{ u_til[a] = u[a].mul_phase(ph[a]); }}
    let hu = wht8(u_til);
    let mut hu_sq = [Fp2::ZERO; 8];
    for a in 0..8 {{ hu_sq[a] = hu[a].sqr(); }}
    let u_next_sq = wht8(hu_sq);

    let mut lead = 0usize;
    while lead < 8 && u_next_sq[lead].is_zero() {{ lead += 1; }}
    let inv_l = u_next_sq[lead].inv();
    let mut r = [Fp2::ZERO; 8];
    let mut need_idx = [0usize; 8];
    let mut need_num = [Fp2L::ZERO; 8];
    let mut need_den = [Fp2L::ZERO; 8];
    let mut n_inv = 0usize;
    for a in 0..8 {{
        if a == lead {{
            r[a] = Fp2::ONE;
        }} else if !u_next_sq[a].is_zero() {{
            let z = u_next_sq[a].mul(inv_l);
            if z.im.is_zero() {{
                r[a] = z.sqrt_canon();
            }} else {{
                let nrm = z.re.sqr().add(z.im.sqr());
                let delta = nrm.sqrt_canon().unwrap();
                let u_re = match z.re.add(delta).mul(Fp2L::INV2).sqrt_canon() {{
                    Some(val) => val,
                    None => z.re.sub(delta).mul(Fp2L::INV2).sqrt_canon().unwrap(),
                }};
                if u_re.is_zero() {{
                    r[a] = Fp2 {{ re: Fp2L::ZERO, im: z.re.neg().sqrt_canon().unwrap() }};
                }} else {{
                    r[a].re = u_re;
                    need_idx[n_inv] = a;
                    need_num[n_inv] = z.im;
                    need_den[n_inv] = u_re.add(u_re);
                    n_inv += 1;
                }}
            }}
        }}
    }}
    if n_inv > 0 {{
        let mut pref = [Fp2L::ONE; 8];
        pref[0] = need_den[0];
        for k in 1..n_inv {{ pref[k] = pref[k - 1].mul(need_den[k]); }}
        let mut inv_all = pref[n_inv - 1].inv();
        for k in (1..n_inv).rev() {{
            let inv_k = inv_all.mul(pref[k - 1]);
            r[need_idx[k]].im = need_num[k].mul(inv_k);
            inv_all = inv_all.mul(need_den[k]);
        }}
        r[need_idx[0]].im = need_num[0].mul(inv_all);
    }}

    let mut pows = [[Fp2::ONE; 6]; 8];
    for k in 0..8 {{
        pows[k][1] = r[k];
        pows[k][2] = r[k].sqr();
        pows[k][3] = pows[k][2].mul(r[k]);
        pows[k][4] = pows[k][2].sqr();
        pows[k][5] = pows[k][4].mul(r[k]);
    }}
    let mut a0 = [Fp2::ZERO; 16];
    let mut a1 = [Fp2::ZERO; 16];
    let mut a2 = [Fp2::ZERO; 16];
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
    let mut d01 = [Fp2::ZERO; 16];
    let mut d12 = [Fp2::ZERO; 16];
    for k in 0..16 {{ d01[k] = a0[k].sub(a1[k]); d12[k] = a1[k].sub(a2[k]); }}
    let v01 = wht16(d01);
    let v12 = wht16(d12);
    for s in 0..16usize {{
        if v01[s].is_zero() && v12[s].is_zero() {{
            let mut cand = r;
            if (s & 1) != 0 {{ cand[3] = cand[3].neg(); }}
            if (s & 2) != 0 {{ cand[5] = cand[5].neg(); }}
            if (s & 4) != 0 {{ cand[6] = cand[6].neg(); }}
            if (s & 8) != 0 {{ cand[7] = cand[7].neg(); }}
            return cand;
        }}
    }}
    panic!("WHT-16 failed!");
}}

#[inline(never)]
fn balanced_tree_eval(u_entry: [Fp2; 8], vt_entry: [Fp2; 8], steps: usize) -> ([Fp2; 8], Vec<usize>) {{
    let mut u_cur = u_entry;
    let mut stack: Vec<([Fp2; 8], usize)> = Vec::with_capacity(16);
    stack.push((vt_entry, steps));
    let mut branches = Vec::with_capacity(steps);

    for _ in 0..steps {{
        let mut usq = [Fp2::ZERO; 8];
        for a in 0..8 {{ usq[a] = u_cur[a].sqr(); }}
        let y0_dbl = wht8(usq);
        let mut cat16 = [Fp2::ZERO; 16];
        for a in 0..8 {{ cat16[a] = u_cur[a]; cat16[8 + a] = y0_dbl[a]; }}
        let inv16 = batch_inv_16(&cat16);
        let mut inv_u = [Fp2::ZERO; 8];
        let mut inv_y0 = [Fp2::ZERO; 8];
        for a in 0..8 {{ inv_u[a] = inv16[a]; inv_y0[a] = inv16[8 + a]; }}

        while stack.last().unwrap().1 > 1 {{
            let (mut cur_pt, k_ord) = *stack.last().unwrap();
            let split = k_ord >> 1;
            for _ in 0..split {{ cur_pt = lr_double(&inv_u, &inv_y0, &cur_pt); }}
            stack.push((norm_proj8(cur_pt), k_ord - split));
        }}

        let (vq, k_top) = stack.pop().unwrap();
        debug_assert_eq!(k_top, 1);
        let b = identify_branch(&u_cur, &vq);
        branches.push(b);
        let u_next = step_h7(&u_cur, b);

        if !stack.is_empty() {{
            let ph = &PHASE_TABLE[b];
            let inv_un = batch_inv_8(&u_next);
            for (pt, k_ord) in stack.iter_mut() {{
                let mut pt_til = [Fp2::ZERO; 8];
                for a in 0..8 {{ pt_til[a] = pt[a].mul_phase(ph[a]); }}
                let hp = wht8(pt_til);
                let mut hps = [Fp2::ZERO; 8];
                for a in 0..8 {{ hps[a] = hp[a].sqr(); }}
                let yp = wht8(hps);
                let mut p_next = [Fp2::ZERO; 8];
                for a in 0..8 {{ p_next[a] = yp[a].mul(inv_un[a]); }}
                *pt = norm_proj8(p_next);
                *k_ord -= 1;
            }}
        }}
        u_cur = u_next;
    }}
    (u_cur, branches)
}}

fn eval_p012(u: &[Fp2; 8]) -> (Fp2, Fp2, Fp2) {{
    let mut pows = [[Fp2::ONE; 6]; 8];
    for k in 0..8 {{
        pows[k][1] = u[k];
        pows[k][2] = u[k].sqr();
        pows[k][3] = pows[k][2].mul(u[k]);
        pows[k][4] = pows[k][2].sqr();
        pows[k][5] = pows[k][4].mul(u[k]);
    }}
    let eval_t = |terms: &[([(usize, usize); 6], i8, usize); 49]| -> Fp2 {{
        let mut tot = Fp2::ZERO;
        for &(pairs, c, _) in terms.iter() {{
            let mut prod = pows[pairs[0].0][pairs[0].1];
            for k in 1..6 {{ if pairs[k].1 > 0 {{ prod = prod.mul(pows[pairs[k].0][pairs[k].1]); }} }}
            tot = tot.add(prod.mul_small_coeff(c));
        }}
        tot
    }};
    (eval_t(&P0_TERMS), eval_t(&P1_TERMS), eval_t(&P2_TERMS))
}}

fn check_4eq(u: &[Fp2; 8]) -> bool {{
    let (v0, v1, v2) = eval_p012(u);
    if v0 != v1 || v1 != v2 {{ return false; }}
    let hu = wht8(*u);
    let mut su = [Fp2::ZERO; 8];
    for i in 0..8 {{ su[i] = hu[PERM_G[i]]; }}
    let (w0, w1, w2) = eval_p012(&su);
    w0 == w1 && w1 == w2
}}

fn sp6_vertex_digest(u: &[Fp2; 8]) -> [([u64; 2], [u64; 2]); 36] {{
    let mut th8 = [Fp2::ZERO; 36];
    let mut s1 = Fp2::ZERO;
    for (idx, &(e_int, ep_int)) in EVEN_CHARS.iter().enumerate() {{
        let mut tot = Fp2::ZERO;
        for c in 0..8usize {{
            let term = u[c].mul(u[c ^ e_int]);
            if ((c & ep_int).count_ones() & 1) != 0 {{
                tot = tot.sub(term);
            }} else {{
                tot = tot.add(term);
            }}
        }}
        let t8 = tot.sqr().sqr();
        th8[idx] = t8;
        s1 = s1.add(t8);
    }}
    let inv_s = s1.inv();
    let mut out = [([0u64; 2], [0u64; 2]); 36];
    for i in 0..36 {{
        let v = th8[i].mul(inv_s);
        out[i] = (v.re.to_canon(), v.im.to_canon());
    }}
    out.sort();
    out
}}

fn main() {{
    println!("==============================================================================");
    println!("TRACK O (PART O1): 88-BIT [u64; 2] RUST O_7^+-IdealToIsogeny & COLLISION BENCH");
    println!("  Prime: P88_SMOOTH_SPLIT = 91 * 2^81 - 1 (P_INV64 = 1, HW((p+1)/4) = 5)");
    println!("==============================================================================");

    let u1_entry: [Fp2; 8] = {to_mont_fp2_arr(p1["u_entry"])};
    let vt1_entry: [Fp2; 8] = {to_mont_fp2_arr(p1["vT_entry"])};
    let exp1_branches: [usize; {rem1}] = {p1["branches"][p1["early_steps"]:]};
    let exp1_end: [([u64; 2], [u64; 2]); 8] = {to_canon_fp2_arr(p1["u_end"])};

    let u2_entry: [Fp2; 8] = {to_mont_fp2_arr(p2["u_entry"])};
    let vt2_entry: [Fp2; 8] = {to_mont_fp2_arr(p2["vT_entry"])};
    let exp2_branches: [usize; {rem2}] = {p2["branches"][p2["early_steps"]:]};
    let exp2_end: [([u64; 2], [u64; 2]); 8] = {to_canon_fp2_arr(p2["u_end"])};

    // 1. Exact bit-for-bit cross-verification against Python!
    let (u1_end, br1) = balanced_tree_eval(u1_entry, vt1_entry, {rem1});
    let (u2_end, br2) = balanced_tree_eval(u2_entry, vt2_entry, {rem2});
    assert_eq!(br1.as_slice(), &exp1_branches[..], "Path 1 branch mismatch vs Python!");
    assert_eq!(br2.as_slice(), &exp2_branches[..], "Path 2 branch mismatch vs Python!");
    for k in 0..8 {{
        assert_eq!((u1_end[k].re.to_canon(), u1_end[k].im.to_canon()), exp1_end[k], "Path 1 u_end mismatch!");
        assert_eq!((u2_end[k].re.to_canon(), u2_end[k].im.to_canon()), exp2_end[k], "Path 2 u_end mismatch!");
    }}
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
    for _ in 0..n_tree {{
        let (ue, _) = balanced_tree_eval(u1_entry, vt1_entry, {rem1});
        acc = acc.add(ue[1]);
    }}
    let dt_tree_us = t0.elapsed().as_secs_f64() * 1e6 / (n_tree as f64);

    // 3. Benchmark pure WHT-16 step_h7 on P88_SMOOTH_SPLIT (P_INV64=1, HW_sqrt=5)!
    let n_step = 2000usize;
    let t1 = Instant::now();
    let mut cur = u1_entry;
    for i in 0..n_step {{
        cur = step_h7(&cur, exp1_branches[i % {rem1}]);
    }}
    let dt_step_us = t1.elapsed().as_secs_f64() * 1e6 / (n_step as f64);
    acc = acc.add(cur[1]);

    println!("  [RUST BENCH (M4 Pro, [u64; 2], single core)]:");
    println!("    WHT-16 step_h7 (3 bits/step):              {{:.2}} us/step  ({{:.2}} us/bit, 86-step hash = {{:.3}} ms)",
             dt_step_us, dt_step_us / 3.0, dt_step_us * 86.0 / 1000.0);
    println!("    Balanced-Tree O_7^+-IdealToIsogeny (68 st): {{:.3}} ms total ({{:.2}} us/step, 204 bits)",
             dt_tree_us / 1000.0, dt_tree_us / ({rem1} as f64));
    if acc.re.0[0] == 0xdeadbeefcafebabe {{ println!("{{:?}}", acc); }}
}}
"""

os.makedirs(os.path.join(CRATE_DIR, "src"), exist_ok=True)
with open(os.path.join(CRATE_DIR, "Cargo.toml"), "w") as fh:
    fh.write(cargo_toml)
with open(os.path.join(CRATE_DIR, "src", "main.rs"), "w") as fh:
    fh.write(main_rs)
print(f"Generated zero-dependency Rust crate at {CRATE_DIR}")
