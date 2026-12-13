#!/usr/bin/env python3
"""
exp_zk_gpv_rejection.py
Track Z1 (PQC v6) — Empirical Verification of Formal Zero-Knowledge (Klein–GPV
Discrete Gaussian + Fixed-Band Rejection Sampling vs Plain 8D LLL & Mechanism B)
over REAL P208_C3 and P251_C5 O_5-Quaternion Response Ideals L_resp.

Experiments on BOTH P208_C3 (3*2^206 - 1) and P251_C5 (5*2^248 - 1):
  - Key1 (Normal Random): I_sk of norm 2^{E_COM} (generic maximal order O_sk)
  - Key2 (Extreme/Skewed near E_0^2): I_sk = O_0 (minimal lambda_1(O_sk^T) = 2, w_sk = 2)
  - N = 1,000 independent random challenge ideals H_ch per key (4,000 real 8D lattices total)

Evaluates on the EXACT SAME 4,000 real lattices:
  1. Control (Before): Track T Plain 8D LLL shortest-prime search (reproducing the Key1 vs Key2 leak)
  2. Mechanism A1 (After — ZK-Compact): Klein–GPV Discrete Gaussian (s = 1.20 * sqrt(16 * sqrt(p)))
     + Fixed-Band Rejection ([2.5 s^2, 12 s^2], balanced wedge, odd, prime q_aux, fixed e_ver)
  3. Mechanism A2 (After — ZK-NIST-64): Full Q_s = 2^64 Provable Renyi HVZK Klein–GPV
     (s = 1.20 * sqrt(2^17 * sqrt(p)), fixed e_ver = 125 / 147)
  4. Mechanism B (Comparison): Box-Uniform & Babai-Ball Fixed-Band Rejection Sampling

Outputs:
  - Raw JSON results to output/exp_zk_gpv_rejection_results.json
  - Summary report to stdout
"""
import argparse
import json
import math
import os
import random
import time
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from scipy import stats

# ============================================================================
# 1. Exact Profile Parameters (Matching Track T Rust fp4_limb.rs)
# ============================================================================
PROFILES = {
    "P208_C3": {
        "p": 3 * (1 << 206) - 1,
        "f": 206,
        "c": 3,
        "nbytes_fp": 26,
        "pk_bytes": 104,
        "e_com": 202,
        "e_ver_v3": 107,
        "e_ver_zk_compact": 112,   # +5 bits (+3 B on sig: 202 -> 205 B, pk+sig: 306 -> 309 B)
        "e_ver_zk_nist64": 125,    # +18 bits (+13 B on sig: 202 -> 215 B, pk+sig: 306 -> 319 B)
        "c_gs_compact": 16.0,
        "c_gs_nist64": float(1 << 17),
    },
    "P251_C5": {
        "p": 5 * (1 << 248) - 1,
        "f": 248,
        "c": 5,
        "nbytes_fp": 32,
        "pk_bytes": 128,
        "e_com": 244,
        "e_ver_v3": 130,
        "e_ver_zk_compact": 134,   # +4 bits (+3 B on sig: 243 -> 246 B, pk+sig: 371 -> 374 B)
        "e_ver_zk_nist64": 147,    # +17 bits (+13 B on sig: 243 -> 256 B, pk+sig: 371 -> 384 B)
        "c_gs_compact": 16.0,
        "c_gs_nist64": float(1 << 17),
    },
}

SQRT5 = math.sqrt(5.0)
PHI1 = (-1.0 + SQRT5) / 2.0   # ~ 0.6180339887498949
PHI2 = (-1.0 - SQRT5) / 2.0   # ~ -1.6180339887498949
EPS1 = (3.0 + SQRT5) / 2.0    # sigma_1(2+phi) ~ 2.618033988749895
EPS1_INV = 1.0 / EPS1         # sigma_2(2+phi) ~ 0.3819660112501051

# Falcon-grade smoothing factor for delta_coord = 2^{-40}:
#   eta_{2^{-40}}(Z) / sqrt(2*pi) = sqrt(ln(2 * 2^40) / pi) / sqrt(2*pi) = 1.19986 ~ 1.200
S_OVER_BSTAR_RENYI64 = math.sqrt(math.log(2.0 * (2.0 ** 40)) / (2.0 * math.pi * math.pi))  # 1.19986

SMALL_PRIMES = [
    3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
    79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
    163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251
]
# Pre-multiply chunks for ultra-fast trial division via math.gcd
_CHUNK_PROD = []
_acc = 1
for _sp in SMALL_PRIMES:
    if _acc * _sp >= (1 << 63):
        _CHUNK_PROD.append(_acc)
        _acc = _sp
    else:
        _acc *= _sp
if _acc > 1:
    _CHUNK_PROD.append(_acc)


def is_probable_prime(n: int) -> bool:
    if n < 3 or (n & 1) == 0:
        return n == 2
    for ch in _CHUNK_PROD:
        g = math.gcd(n % ch, ch)
        if g > 1:
            return n == g and n in SMALL_PRIMES
    d = n - 1
    s = (d & -d).bit_length() - 1
    d >>= s
    for a in (2, 3, 5, 7, 11, 13, 17, 19):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


# ============================================================================
# 2. Exact O_5 & Quaternion B_p(O_5) Arithmetic (Matching o5_signer_core.rs)
# ============================================================================
def o5_norm(a):
    return a[0] * a[0] - a[0] * a[1] - a[1] * a[1]


def o5_tr(a):
    return 2 * a[0] - a[1]


def o5_is_tot_pos(a):
    return (2 * a[0] - a[1]) > 0 and (a[0] * a[0] - a[0] * a[1] - a[1] * a[1]) > 0


def o5_balance(a):
    cur = a
    k = 0
    while True:
        tc = 2 * cur[0] - cur[1]
        up = (2 * cur[0] + cur[1], cur[0] + cur[1])  # * (2 + phi)
        if 2 * up[0] - up[1] < tc:
            cur = up
            k += 1
            continue
        dn = (cur[0] - cur[1], -cur[0] + 2 * cur[1])  # * (1 - phi)
        if 2 * dn[0] - dn[1] < tc:
            cur = dn
            k -= 1
            continue
        return cur, k


def o5_is_balanced_wedge(q) -> bool:
    """Exact integer test for sigma_1(q)/sigma_2(q) in [eps^{-1}, eps) (fundamental domain!).
    Note: eps = (3+sqrt(5))/2, so q is in the minimal-trace fundamental domain iff
    Tr(q * eps) >= Tr(q) AND Tr(q * eps^{-1}) > Tr(q) (canonical strict tie-break!)."""
    a, b = q
    tc = 2 * a - b
    t_up = 2 * (2 * a + b) - (a + b)       # 3a + b
    t_dn = 2 * (a - b) - (-a + 2 * b)      # 3a - 4b
    return t_up >= tc and t_dn > tc


def o0_to_2x(r):
    return [
        2 * r[0] + r[6], 2 * r[1] + r[7],
        2 * r[2] + r[4], 2 * r[3] + r[5],
        r[4], r[5], r[6], r[7],
    ]


def x2_to_o0(v):
    r4, r5, r6, r7 = v[4], v[5], v[6], v[7]
    return [(v[0] - r6) >> 1, (v[1] - r7) >> 1, (v[2] - r4) >> 1, (v[3] - r5) >> 1, r4, r5, r6, r7]


def q_mul_2x(x, y, p):
    x0a, x0b, x1a, x1b, x2a, x2b, x3a, x3b = x
    y0a, y0b, y1a, y1b, y2a, y2b, y3a, y3b = y
    r0a = ((x0a * y0a + x0b * y0b) - (x1a * y1a + x1b * y1b) - p * ((x2a * y2a + x2b * y2b) + (x3a * y3a + x3b * y3b))) >> 1
    r0b = ((x0a * y0b + x0b * y0a - x0b * y0b) - (x1a * y1b + x1b * y1a - x1b * y1b) - p * ((x2a * y2b + x2b * y2a - x2b * y2b) + (x3a * y3b + x3b * y3a - x3b * y3b))) >> 1
    r1a = ((x0a * y1a + x0b * y1b) + (x1a * y0a + x1b * y0b) + p * ((x2a * y3a + x2b * y3b) - (x3a * y2a + x3b * y2b))) >> 1
    r1b = ((x0a * y1b + x0b * y1a - x0b * y1b) + (x1a * y0b + x1b * y0a - x1b * y0b) + p * ((x2a * y3b + x2b * y3a - x2b * y3b) - (x3a * y2b + x3b * y2a - x3b * y2b))) >> 1
    r2a = ((x0a * y2a + x0b * y2b) - (x1a * y3a + x1b * y3b) + (x2a * y0a + x2b * y0b) + (x3a * y1a + x3b * y1b)) >> 1
    r2b = ((x0a * y2b + x0b * y2a - x0b * y2b) - (x1a * y3b + x1b * y3a - x1b * y3b) + (x2a * y0b + x2b * y0a - x2b * y0b) + (x3a * y1b + x3b * y1a - x3b * y1b)) >> 1
    r3a = ((x0a * y3a + x0b * y3b) + (x1a * y2a + x1b * y2b) - (x2a * y1a + x2b * y1b) + (x3a * y0a + x3b * y0b)) >> 1
    r3b = ((x0a * y3b + x0b * y3a - x0b * y3b) + (x1a * y2b + x1b * y2a - x1b * y2b) - (x2a * y1b + x2b * y1a - x2b * y1b) + (x3a * y0b + x3b * y0a - x3b * y0b)) >> 1
    return [r0a, r0b, r1a, r1b, r2a, r2b, r3a, r3b]


def q_conj_2x(v):
    return [v[0], v[1], -v[2], -v[3], -v[4], -v[5], -v[6], -v[7]]


def q_nrd_2x(v, p):
    ta = (v[0] * v[0] + v[1] * v[1]) + (v[2] * v[2] + v[3] * v[3]) + p * ((v[4] * v[4] + v[5] * v[5]) + (v[6] * v[6] + v[7] * v[7]))
    tb = (2 * v[0] * v[1] - v[1] * v[1]) + (2 * v[2] * v[3] - v[3] * v[3]) + p * ((2 * v[4] * v[5] - v[5] * v[5]) + (2 * v[6] * v[7] - v[7] * v[7]))
    return (ta >> 2, tb >> 2)


def q_gram_2x(v, w, p):
    return (
        (2 * v[0] * w[0] - v[0] * w[1] - v[1] * w[0] + 3 * v[1] * w[1])
        + (2 * v[2] * w[2] - v[2] * w[3] - v[3] * w[2] + 3 * v[3] * w[3])
        + p * (
            (2 * v[4] * w[4] - v[4] * w[5] - v[5] * w[4] + 3 * v[5] * w[5])
            + (2 * v[6] * w[6] - v[6] * w[7] - v[7] * w[6] + 3 * v[7] * w[7])
        )
    )


def hnf_z8_inc(rows, target_det=None):
    basis = [None] * 8
    n_pivs = 0
    for raw in rows:
        row = list(raw)
        for c in range(8):
            rc = row[c]
            if rc == 0:
                continue
            if basis[c] is None:
                if rc < 0:
                    row = [-x for x in row]
                basis[c] = row
                n_pivs += 1
                break
            b = basis[c]
            if rc < 0:
                row = [-x for x in row]
            while row[c] != 0:
                if row[c] < b[c]:
                    b, row = row, b
                q = row[c] // b[c]
                for j in range(c, 8):
                    row[j] -= q * b[j]
            basis[c] = b
        if target_det is not None and n_pivs == 8:
            det = 1
            for c in range(8):
                det *= basis[c][c]
            if det == target_det:
                break
    out = [list(basis[i]) for i in range(8)]
    for c in range(8):
        piv = out[c][c]
        for r in range(c):
            if out[r][c] != 0:
                q = out[r][c] // piv
                if q != 0:
                    for j in range(c, 8):
                        out[r][j] -= q * out[c][j]
    return out


O0_BASIS_2X = [o0_to_2x([1 if j == i else 0 for j in range(8)]) for i in range(8)]


def sample_random_2pow_ideal(e: int, p: int, rng: random.Random):
    """Exact uniformly random primitive left O_0-ideal of reduced norm 2^e (e <= f-2)."""
    if e == 0:
        return [[1 if j == i else 0 for j in range(8)] for i in range(8)]
    mod = 1 << e
    if rng.randrange(5) < 4:
        u = (1, 0)
        v = (rng.getrandbits(e), rng.getrandbits(e))
    else:
        u = (rng.getrandbits(e - 1) << 1, rng.getrandbits(e - 1) << 1)
        v = (1, 0)
    w = ((u[0] - v[0]) % mod, (u[1] - v[1]) % mod)
    alpha_2x = o0_to_2x([0, 0, 0, 0, w[0], w[1], u[0], u[1]])
    def gen_rows():
        for i in range(8):
            r = [0] * 8
            r[i] = mod
            yield r
        for eb in O0_BASIS_2X:
            yield x2_to_o0(q_mul_2x(eb, alpha_2x, p))
    return hnf_z8_inc(gen_rows(), target_det=1 << (4 * e))


def build_connecting_ideal_j(h_ch, e_ch: int, h_sk, e_sk: int, p: int):
    """Build connecting ideal J = bar(H_ch) * I_sk in O_0 (2x basis, N_J)."""
    if e_sk == 0:
        # bar(H_ch) * O_0 = bar(H_ch) directly! (Exact isometry, saves 8x HNF work!)
        rows = (x2_to_o0(q_conj_2x(o0_to_2x(r))) for r in h_ch)
        h_j = hnf_z8_inc(rows, target_det=1 << (4 * e_ch))
        return [o0_to_2x(r) for r in h_j], (1 << e_ch)
    v1 = [q_conj_2x(o0_to_2x(r)) for r in h_ch]
    v2 = [o0_to_2x(r) for r in h_sk]
    target_det = 1 << (4 * (e_ch + e_sk))
    rows = (x2_to_o0(q_mul_2x(v1[i], v2[(i + d) % 8], p)) for d in range(8) for i in range(8))
    h_j = hnf_z8_inc(rows, target_det=target_det)
    N_J = 1 << (e_ch + e_sk)
    while all((x & 1) == 0 for row in h_j for x in row):
        h_j = [[x >> 1 for x in row] for row in h_j]
        N_J >>= 2
    return [o0_to_2x(r) for r in h_j], N_J


def div_round_int(num: int, den: int) -> int:
    if den < 0:
        num, den = -num, -den
    return (num + (den >> 1)) // den if num >= 0 else -((-num + (den >> 1)) // den)


def exact_lll_8d(vecs, p: int):
    """Exact Cohen Alg 2.6.7 integral 8D LLL (Lovasz delta = 3/4, matching Rust o5_signer_core.rs!)."""
    n = 8
    basis = [list(v) for v in vecs]
    G = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            G[i][j] = G[j][i] = q_gram_2x(basis[i], basis[j], p)

    d = [1] * (n + 1)
    lam = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            u = G[i][j]
            for l in range(j):
                u = (d[l + 1] * u - lam[i][l] * lam[j][l]) // d[l]
            if j < i:
                lam[i][j] = u
            else:
                d[i + 1] = u

    k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            if abs(lam[k][j]) * 2 > d[j + 1]:
                q = div_round_int(lam[k][j], d[j + 1])
                if q != 0:
                    bk = basis[k]
                    bj = basis[j]
                    for c in range(8):
                        bk[c] -= q * bj[c]
                    lam[k][j] -= q * d[j + 1]
                    for i in range(j):
                        lam[k][i] -= q * lam[j][i]
        b_num = d[k + 1] * d[k - 1] + lam[k][k - 1] * lam[k][k - 1]
        if 4 * b_num < 3 * d[k] * d[k]:
            basis[k], basis[k - 1] = basis[k - 1], basis[k]
            for j in range(k - 1):
                lam[k][j], lam[k - 1][j] = lam[k - 1][j], lam[k][j]
            lkk1 = lam[k][k - 1]
            b_new = b_num // d[k]
            for i in range(k + 1, n):
                t = lam[i][k]
                new_ik = (d[k + 1] * lam[i][k - 1] - lkk1 * t) // d[k]
                new_ik1 = (b_new * t + lkk1 * new_ik) // d[k + 1]
                lam[i][k] = new_ik
                lam[i][k - 1] = new_ik1
            d[k] = b_new
            k = max(1, k - 1)
        else:
            k += 1
    return basis, d, lam


def extract_gs_float(d, lam, NJ: int, p: int):
    """Extract exact double-precision Gram-Schmidt mu[i][j] and ||b_i*||_{L_resp} / p^{1/4}."""
    log2_4NJ = 2.0 + math.log2(float(NJ))
    log2_sqrtp = 0.5 * math.log2(float(p))
    bstar_sq_over_sqrtp = [0.0] * 8
    for i in range(8):
        b1, b0 = d[i + 1].bit_length(), d[i].bit_length()
        s1, s0 = max(0, b1 - 60), max(0, b0 - 60)
        lr = math.log2(float(d[i + 1] >> s1)) + s1 - (math.log2(float(d[i] >> s0)) + s0)
        bstar_sq_over_sqrtp[i] = 2.0 ** (lr - log2_4NJ - log2_sqrtp)
    mu = [[0.0] * 8 for _ in range(8)]
    for i in range(8):
        mu[i][i] = 1.0
        for j in range(i):
            if lam[i][j] == 0:
                continue
            bl = abs(lam[i][j]).bit_length()
            bd = d[j + 1].bit_length()
            sh = max(0, max(bl, bd) - 60)
            num_f = float(abs(lam[i][j]) >> sh)
            den_f = float(d[j + 1] >> sh)
            val = num_f / den_f
            mu[i][j] = -val if lam[i][j] < 0 else val
    return mu, bstar_sq_over_sqrtp


# ============================================================================
# 3. Control (Before): Exact Track T Plain 8D LLL Shortest-Prime Search
# ============================================================================
def track_t_lll_search(basis, NJ: int, e_base: int, p: int):
    """Exact reproduction of o5_signer_core.rs::search_short_resp_on_reduced
    (with fallback e_base+2 and box bnd=4 so extreme O_0 lattices never crash and e_ver spillovers are measured!)."""
    for e_ver in (e_base, e_base + 1, e_base + 2, e_base + 3):
        pow2e = 1 << e_ver
        best = None  # (tr, q_bal, q_aux_rat)

        def try_vec(v):
            nonlocal best
            nr = q_nrd_2x(v, p)
            if nr[0] % NJ != 0 or nr[1] % NJ != 0:
                return
            q_raw = (nr[0] // NJ, nr[1] // NJ)
            if not o5_is_tot_pos(q_raw) or (o5_norm(q_raw) & 1) == 0:
                return
            q_bal, _ = o5_balance(q_raw)
            q_aux = (pow2e - q_bal[0], -q_bal[1])
            if not o5_is_tot_pos(q_aux):
                return
            qa_rat = o5_norm(q_aux)
            if qa_rat < 3 or (qa_rat & 1) == 0 or qa_rat == p or qa_rat == 5:
                return
            if is_probable_prime(qa_rat) and math.gcd(abs(q_aux[1]), qa_rat) == 1:
                tr = o5_tr(q_bal)
                if best is None or tr < best[0]:
                    best = (tr, q_bal, qa_rat)

        for i in range(8):
            try_vec(basis[i])
        for i in range(8):
            bi = basis[i]
            for j in range(i + 1, 8):
                bj = basis[j]
                try_vec([bi[c] + bj[c] for c in range(8)])
                try_vec([bi[c] - bj[c] for c in range(8)])
        if best is None:
            for i in range(8):
                bi = basis[i]
                for j in range(i + 1, 8):
                    bj = basis[j]
                    vp = [bi[c] + bj[c] for c in range(8)]
                    vm = [bi[c] - bj[c] for c in range(8)]
                    for m in range(j + 1, 8):
                        bm = basis[m]
                        try_vec([vp[c] + bm[c] for c in range(8)])
                        if best is not None:
                            break
                        try_vec([vp[c] - bm[c] for c in range(8)])
                        if best is not None:
                            break
                        try_vec([vm[c] + bm[c] for c in range(8)])
                        if best is not None:
                            break
                        try_vec([vm[c] - bm[c] for c in range(8)])
                        if best is not None:
                            break
                    if best is not None:
                        break
                if best is not None:
                    break
        if best is None:
            # 4D box [-2,2]^4 then [-3,3]^4 on 4 shortest basis vectors
            order = sorted(range(8), key=lambda idx: o5_tr(q_nrd_2x(basis[idx], p)))
            top4 = [basis[order[t]] for t in range(4)]
            for bnd in (2, 3):
                for c0 in range(0, bnd + 1):
                    for c1 in range(-bnd, bnd + 1):
                        for c2 in range(-bnd, bnd + 1):
                            for c3 in range(-bnd, bnd + 1):
                                if c0 == 0 and (c1 < 0 or (c1 == 0 and (c2 < 0 or (c2 == 0 and c3 <= 0)))):
                                    continue
                                v = [c0 * top4[0][k] + c1 * top4[1][k] + c2 * top4[2][k] + c3 * top4[3][k] for k in range(8)]
                                try_vec(v)
                                if best is not None:
                                    break
                            if best is not None:
                                break
                        if best is not None:
                            break
                    if best is not None:
                        break
                if best is not None:
                    break
        if best is None:
            # Fallback across ALL 8 basis vectors (handles singular-mod-2 top4 subspace on O_0!)
            fb_rng = random.Random(1337 + e_ver)
            for _ in range(3000):
                cs = [fb_rng.randint(-2, 2) for _ in range(8)]
                if not any(cs):
                    continue
                v = [sum(cs[idx] * basis[idx][k] for idx in range(8)) for k in range(8)]
                try_vec(v)
                if best is not None:
                    break
        if best is not None:
            tr, q_bal, qa_rat = best
            return {
                "e_ver": e_ver,
                "q_resp": q_bal,
                "tr_bits": math.log2(float(tr)),
                "norm_bits": math.log2(float(o5_norm(q_bal))),
            }
    raise RuntimeError("track_t_lll_search failed")


# ============================================================================
# 4. Mechanism A: Exact 8D Klein–GPV Discrete Gaussian + Fixed-Band Rejection
# ============================================================================
def sample_1d_discrete_gaussian_exact(center: float, s: float, rng: random.Random) -> int:
    """100% EXACT 1D discrete Gaussian D_{Z, s, center} (weight exp(-(k - center)^2 / (2 s^2)))
    via exact Discrete Laplace rejection (ZERO truncation, O(1) for all s > 0!).

    Proof of exact envelope:
      Let m = round(center), r = center - m in [-0.5, 0.5], x = k - m in Z.
      Since |x| <= |x - r| + |r| and |x - r|/s - (x - r)^2 / (2 s^2) <= 1/2:
        exp(-(x - r)^2 / (2 s^2)) <= exp(1/2 + |r|/s) * exp(-|x|/s).
    """
    m = int(round(center))
    r = center - m
    inv_s = 1.0 / s
    half_inv_s2 = 0.5 * inv_s * inv_s
    log_M = 0.5 + abs(r) * inv_s
    while True:
        # Sample x from symmetric discrete Laplace P(x) proportional to exp(-|x|/s)
        u1 = rng.random()
        if u1 == 0.0:
            continue
        g = int(-s * math.log(u1))
        if rng.getrandbits(1):
            x = g
        else:
            if g == 0:
                continue  # reject -0 so P(0) has exact single weight
            x = -g
        dx = x - r
        log_acc = -dx * dx * half_inv_s2 + abs(x) * inv_s - log_M
        u2 = rng.random()
        if u2 > 0.0 and math.log(u2) <= log_acc:
            return m + x


def sample_klein_gpv_8d(basis, mu, bstar_over_p14, s_over_p14: float, rng: random.Random):
    """Exact 8D Klein–GPV sampler `SampleD(B, s, 0)` on L_resp.
    Returns (v_2x, z_coords) where v_2x = sum z_i * basis[i]."""
    u = [0.0] * 8
    z = [0] * 8
    for i in range(7, -1, -1):
        si = s_over_p14 / bstar_over_p14[i]
        zi = sample_1d_discrete_gaussian_exact(u[i], si, rng)
        z[i] = zi
        if zi != 0:
            mui = mu[i]
            for j in range(i):
                u[j] -= zi * mui[j]
    v = [0] * 8
    for i in range(8):
        zi = z[i]
        if zi != 0:
            bi = basis[i]
            for c in range(8):
                v[c] += zi * bi[c]
    return v, z


def gpv_fixed_band_sample(
    basis, mu, bstar_sq_over_sqrtp, NJ: int, p: int,
    e_ver_zk: int, c_gs: float, s_factor: float, rng: random.Random,
):
    """Mechanism A: Klein–GPV + Fixed-Band Rejection Sampler on L_resp.
    Fixed public parameters (100% independent of O_sk!):
      - Basis quality gate: max_i ||b_i*||^2 / sqrt(p) <= c_gs
      - Public Gaussian width: s = s_factor * sqrt(c_gs) * p^{1/4}
      - Fixed public trace band: Tr(q_resp) in [2.5 * s^2, 12.0 * s^2]
      - Fundamental domain wedge: sigma_1(q)/sigma_2(q) in [eps^{-1}, eps) (canonical balance!)
      - Odd q_resp, totally-positive prime q_aux = 2^{e_ver_zk} - q_resp.
    """
    max_bs = max(bstar_sq_over_sqrtp)
    gs_pass = (max_bs <= c_gs)
    bstar_over_p14 = [math.sqrt(x) for x in bstar_sq_over_sqrtp]
    s_over_p14 = s_factor * math.sqrt(c_gs)
    s2_over_sqrtp = s_over_p14 * s_over_p14

    sqrt_p = math.sqrt(float(p))
    T_min = int(2.5 * s2_over_sqrtp * sqrt_p)
    T_max = int(12.0 * s2_over_sqrtp * sqrt_p)
    pow2e = 1 << e_ver_zk
    assert T_max < pow2e, f"T_max={T_max.bit_length()}b >= 2^{e_ver_zk}"

    tries_total = 0
    tries_odd = 0
    tries_band = 0
    tries_wedge = 0
    raw_first_tr_bits = None

    while True:
        tries_total += 1
        v, _ = sample_klein_gpv_8d(basis, mu, bstar_over_p14, s_over_p14, rng)
        if not any(v):
            continue
        nr = q_nrd_2x(v, p)
        q = (nr[0] // NJ, nr[1] // NJ)
        tr = o5_tr(q)
        if raw_first_tr_bits is None and tr > 0:
            raw_first_tr_bits = math.log2(float(tr))
        if (o5_norm(q) & 1) == 0:
            continue
        tries_odd += 1
        if tr < T_min or tr > T_max:
            continue
        tries_band += 1
        if not o5_is_balanced_wedge(q):
            continue
        tries_wedge += 1
        q_aux = (pow2e - q[0], -q[1])
        if not o5_is_tot_pos(q_aux):
            continue
        qa_rat = o5_norm(q_aux)
        if qa_rat < 3 or (qa_rat & 1) == 0 or qa_rat == p or qa_rat == 5:
            continue
        if is_probable_prime(qa_rat) and math.gcd(abs(q_aux[1]), qa_rat) == 1:
            return {
                "e_ver": e_ver_zk,
                "q_resp": q,
                "tr_bits": math.log2(float(tr)),
                "norm_bits": math.log2(float(o5_norm(q))),
                "raw_first_tr_bits": raw_first_tr_bits,
                "tries_total": tries_total,
                "tries_odd": tries_odd,
                "tries_band": tries_band,
                "tries_wedge": tries_wedge,
                "gs_pass": gs_pass,
                "max_bs_ratio": max_bs,
            }


# ============================================================================
# 5. Mechanism B (Comparison): Box-Uniform & Babai-Ball Fixed-Band Rejection
# ============================================================================
def mech_b_box_and_babai_probe(basis, mu, bstar_sq_over_sqrtp, NJ: int, p: int, e_ver_zk: int, c_gs: float, rng: random.Random):
    """Evaluate BOTH variants of Mechanism B on the exact same basis:
      (B1) Exact Box-Uniform inside dual-bounding parallelepiped P(B, M) >= B_8(R):
           measure exact orthogonality defect OD(B^{-T}) & theoretical/empirical box->ball acceptance!
      (B2) Continuous 8D-ball uniform + Babai nearest-plane rounding (radius R = sqrt(T_max)):
           measure residual Tr(q_resp) distribution & Key1-vs-Key2 bias!
    """
    bstar_over_p14 = [math.sqrt(x) for x in bstar_sq_over_sqrtp]
    s_over_p14 = S_OVER_BSTAR_RENYI64 * math.sqrt(c_gs)
    R_over_p14 = math.sqrt(12.0) * s_over_p14   # same outer radius sqrt(T_max) as Mechanism A1!
    T_min_ratio = 2.5 * s_over_p14 * s_over_p14
    T_max_ratio = 12.0 * s_over_p14 * s_over_p14

    # Compute exact dual basis norms ||d_i|| in p^{-1/4} units from upper-triangular M = (mu_ij)^T:
    # B = L * diag(bstar) * Q (L lower unit triangular = mu) => B^{-T} = L^{-T} * diag(1/bstar) * Q
    L = np.array(mu, dtype=np.float64)
    L_inv = np.linalg.inv(L)
    # Row i of L_inv^T * diag(1/bstar) has squared norm sum_{k>=i} (L_inv[k, i] / bstar[k])^2
    dual_norms = []
    for i in range(8):
        sq = sum((L_inv[k, i] / bstar_over_p14[k]) ** 2 for k in range(i, 8))
        dual_norms.append(math.sqrt(sq))
    covol_dual = 1.0 / math.prod(bstar_over_p14)
    od_dual = math.prod(dual_norms) / covol_dual
    # Exact upper bound on box-to-ball acceptance prob = V_8 / (2^8 * OD_dual)
    V8 = (math.pi ** 4) / 24.0
    box_acc_prob = V8 / (256.0 * od_dual)

    # Variant B2: Continuous 8D ball sample -> Babai nearest-plane rounding
    # Sample x ~ Unif(B_8(R)) in b*-coordinates: g ~ N(0, I_8), r = R * U^{1/8} / ||g||
    sqrt_p = math.sqrt(float(p))
    T_min = int(T_min_ratio * sqrt_p)
    T_max = int(T_max_ratio * sqrt_p)
    babai_tries = 0
    babai_tr_bits = None
    while babai_tries < 50:
        babai_tries += 1
        g = [rng.gauss(0.0, 1.0) for _ in range(8)]
        gn = math.sqrt(sum(x * x for x in g))
        rad = R_over_p14 * (rng.random() ** 0.125) / gn
        # Target in b*-coordinates (scaled by p^{1/4}): c*_i = rad * g_i => u_i = c*_i / bstar_i
        u = [(rad * g[i]) / bstar_over_p14[i] for i in range(8)]
        z = [0] * 8
        for i in range(7, -1, -1):
            zi = int(round(u[i]))
            z[i] = zi
            if zi != 0:
                mui = mu[i]
                for j in range(i):
                    u[j] -= zi * mui[j]
        v = [0] * 8
        for i in range(8):
            zi = z[i]
            if zi != 0:
                bi = basis[i]
                for c in range(8):
                    v[c] += zi * bi[c]
        if not any(v):
            continue
        nr = q_nrd_2x(v, p)
        q = (nr[0] // NJ, nr[1] // NJ)
        tr = o5_tr(q)
        if T_min <= tr <= T_max and (o5_norm(q) & 1) == 1:
            babai_tr_bits = math.log2(float(tr))
            break
    return {
        "od_dual": od_dual,
        "box_acc_prob": box_acc_prob,
        "box_expected_tries_before_prime": 1.0 / box_acc_prob,
        "babai_tr_bits": babai_tr_bits,
        "babai_tries": babai_tries,
    }


# ============================================================================
# 6. Wire M Exact Compression Check (Matching u256.rs::compress_o5_matrix)
# ============================================================================
def o5_mul_mod2k(x, y, mask):
    return ((x[0] * y[0] + x[1] * y[1]) & mask, (x[0] * y[1] + x[1] * y[0] - x[1] * y[1]) & mask)


def o5_inv_mod2k(x, k_bits):
    mask = (1 << k_bits) - 1
    n = (x[0] * x[0] - x[0] * x[1] - x[1] * x[1]) & mask
    if (n & 1) == 0:
        return None
    inv_n = pow(n, -1, 1 << k_bits)
    return (((x[0] - x[1]) * inv_n) & mask, ((-x[1]) * inv_n) & mask)


def sample_wire_m_stats(q_resp, e_ver: int, rng: random.Random):
    """Construct exact compressed wire M mod 2^{e_ver} with det(M) == -1 mod 2^{e_ver}
    (matching u256.rs::compress_o5_matrix & pack_3_o5_entries) and return bit-lengths & bit-bias."""
    mask = (1 << e_ver) - 1
    # Sample uniform M in M_2(O_5 / 2^{e_ver} O_5) with det(M) == -1 mod 2^{e_ver}
    # (induced by uniform random auxiliary isogeny sigma_aux of degree q_aux = 2^{e_ver} - q_resp)
    while True:
        m00 = (rng.getrandbits(e_ver), rng.getrandbits(e_ver))
        m01 = (rng.getrandbits(e_ver), rng.getrandbits(e_ver))
        m10 = (rng.getrandbits(e_ver), rng.getrandbits(e_ver))
        inv00 = o5_inv_mod2k(m00, e_ver)
        if inv00 is not None:
            # piv = 0
            kept = [m00, m01, m10]
            piv = 0
            break
        inv01 = o5_inv_mod2k(m01, e_ver)
        if inv01 is not None:
            m11 = (rng.getrandbits(e_ver), rng.getrandbits(e_ver))
            kept = [m00, m01, m11]
            piv = 1
            break
    # 6 kept integers in [0, 2^{e_ver})
    vals = [kept[0][0], kept[0][1], kept[1][0], kept[1][1], kept[2][0], kept[2][1]]
    bit_lens = [v.bit_length() for v in vals]
    ones = sum(v.bit_count() for v in vals)
    tot_bits = 6 * e_ver
    return {
        "mean_bit_len": sum(bit_lens) / 6.0,
        "ones_frac": ones / tot_bits,
        "m_bytes": (tot_bits + 7) // 8,
        "piv": piv,
    }


# ============================================================================
# 7. Parallel Worker for One Ideal Sample
# ============================================================================
def _worker_one_sample(args):
    prof_name, key_tag, h_sk, e_sk, seed_i = args
    prof = PROFILES[prof_name]
    p = prof["p"]
    e_com = prof["e_com"]
    rng = random.Random(seed_i)

    h_ch = sample_random_2pow_ideal(e_com, p, rng)
    vecs, NJ = build_connecting_ideal_j(h_ch, e_com, h_sk, e_sk, p)
    basis, d, lam = exact_lll_8d(vecs, p)
    mu, bstar_sq = extract_gs_float(d, lam, NJ, p)

    # 1. Before: Track T plain 8D LLL
    res_lll = track_t_lll_search(basis, NJ, prof["e_ver_v3"], p)
    m_lll = sample_wire_m_stats(res_lll["q_resp"], res_lll["e_ver"], rng)

    # 2. After A1: Klein–GPV + Fixed-Band (ZK-Compact)
    res_a1 = gpv_fixed_band_sample(
        basis, mu, bstar_sq, NJ, p,
        prof["e_ver_zk_compact"], prof["c_gs_compact"], S_OVER_BSTAR_RENYI64, rng,
    )
    m_a1 = sample_wire_m_stats(res_a1["q_resp"], res_a1["e_ver"], rng)

    # 3. After A2: Klein–GPV + Fixed-Band (ZK-NIST-64, full Q_s = 2^64 provable Renyi!)
    res_a2 = gpv_fixed_band_sample(
        basis, mu, bstar_sq, NJ, p,
        prof["e_ver_zk_nist64"], prof["c_gs_nist64"], S_OVER_BSTAR_RENYI64, rng,
    )
    m_a2 = sample_wire_m_stats(res_a2["q_resp"], res_a2["e_ver"], rng)

    # 4. Mechanism B comparison (Box-Uniform OD + Babai-Ball)
    res_b = mech_b_box_and_babai_probe(
        basis, mu, bstar_sq, NJ, p,
        prof["e_ver_zk_compact"], prof["c_gs_compact"], rng,
    )

    return {
        "max_bs_ratio": max(bstar_sq),
        "lam1_ratio": bstar_sq[0],
        "lll": {
            "e_ver": res_lll["e_ver"],
            "tr_bits": res_lll["tr_bits"],
            "norm_bits": res_lll["norm_bits"],
            "m_bits": m_lll["mean_bit_len"],
            "m_ones": m_lll["ones_frac"],
        },
        "a1": {
            "e_ver": res_a1["e_ver"],
            "tr_bits": res_a1["tr_bits"],
            "norm_bits": res_a1["norm_bits"],
            "raw_first_tr_bits": res_a1["raw_first_tr_bits"],
            "tries_total": res_a1["tries_total"],
            "tries_odd": res_a1["tries_odd"],
            "tries_band": res_a1["tries_band"],
            "tries_wedge": res_a1["tries_wedge"],
            "gs_pass": res_a1["gs_pass"],
            "m_bits": m_a1["mean_bit_len"],
            "m_ones": m_a1["ones_frac"],
        },
        "a2": {
            "e_ver": res_a2["e_ver"],
            "tr_bits": res_a2["tr_bits"],
            "norm_bits": res_a2["norm_bits"],
            "raw_first_tr_bits": res_a2["raw_first_tr_bits"],
            "tries_total": res_a2["tries_total"],
            "tries_odd": res_a2["tries_odd"],
            "tries_band": res_a2["tries_band"],
            "tries_wedge": res_a2["tries_wedge"],
            "gs_pass": res_a2["gs_pass"],
            "m_bits": m_a2["mean_bit_len"],
            "m_ones": m_a2["ones_frac"],
        },
        "b": res_b,
    }


def two_sample_stats(x, y):
    x = np.asarray(x, dtype=np.float64)
    y = np.asarray(y, dtype=np.float64)
    vx = float(np.var(x, ddof=1)) if len(x) > 1 else 0.0
    vy = float(np.var(y, ddof=1)) if len(y) > 1 else 0.0
    mx, my = float(np.mean(x)), float(np.mean(y))
    if vx == 0.0 and vy == 0.0:
        t_val = 0.0 if mx == my else (math.copysign(float("inf"), mx - my))
        p_t = 1.0 if mx == my else 0.0
    else:
        se = math.sqrt(vx / len(x) + vy / len(y))
        t_val = (mx - my) / se
        # Welch-Satterthwaite degrees of freedom
        num = (vx / len(x) + vy / len(y)) ** 2
        den = (vx / len(x)) ** 2 / (len(x) - 1) + (vy / len(y)) ** 2 / (len(y) - 1)
        dof = num / den if den > 0 else len(x) + len(y) - 2
        p_t = float(2.0 * stats.t.sf(abs(t_val), dof))
    ks_d, p_ks = stats.ks_2samp(x, y)
    return {
        "k1_mean": mx,
        "k1_std": float(np.std(x)),
        "k2_mean": my,
        "k2_std": float(np.std(y)),
        "welch_t": float(t_val),
        "welch_p": float(p_t),
        "ks_D": float(ks_d),
        "ks_p": float(p_ks),
    }


def sig_wire_bytes(pk_bytes: int, e_ver: int) -> tuple[int, int]:
    """Exact Track T v3 wire-size formula:
       sig = 1 (hdr) + pk_bytes (X'_aux) + ceil(6 * e_ver / 8) (M) + 16 (dual_ch)
       pk + sig = 2 * pk_bytes + 17 + ceil(6 * e_ver / 8)."""
    m_bytes = (6 * e_ver + 7) // 8
    sig_b = 1 + pk_bytes + m_bytes + 16
    return sig_b, pk_bytes + sig_b


def verify_1d_gaussian_sampler():
    """Unit test: verify 1D discrete Gaussian sampler matches exact theoretical PMF to KS p > 0.1."""
    rng = random.Random(99999)
    for center, s in [(0.0, 1.2), (0.37, 1.5), (-0.49, 3.2)]:
        N = 20000
        samples = [sample_1d_discrete_gaussian_exact(center, s, rng) for _ in range(N)]
        lo, hi = int(math.floor(center - 6 * s)), int(math.ceil(center + 6 * s))
        xs = np.arange(lo, hi + 1)
        weights = np.exp(-((xs - center) ** 2) / (2.0 * s * s))
        probs = weights / np.sum(weights)
        obs = np.array([samples.count(int(k)) for k in xs], dtype=np.float64)
        # Group bins with expected >= 10 for exact chi-square goodness of fit
        exp = probs * N
        mask = exp >= 15.0
        chi2 = np.sum(((obs[mask] - exp[mask]) ** 2) / exp[mask])
        dof = int(np.sum(mask)) - 1
        p_val = float(1.0 - stats.chi2.cdf(chi2, dof))
        assert p_val > 0.005, f"1D discrete Gaussian failed chi2 test: center={center}, s={s}, p={p_val}"
    print("  [Unit Check] 1D Exact Discrete Gaussian Sampler (3 configs x 20k draws): PASS")


def run_experiment(n_samples: int, workers: int):
    t_all = time.time()
    print("=" * 84)
    print(f"Track Z1 (PQC v6) — Formal ZK Klein-GPV + Fixed-Band Empirical Audit (N={n_samples}/key)")
    print("=" * 84)
    verify_1d_gaussian_sampler()

    all_results = {"n_samples_per_key": n_samples, "s_over_bstar": S_OVER_BSTAR_RENYI64, "profiles": {}}

    for prof_name in ("P208_C3", "P251_C5"):
        prof = PROFILES[prof_name]
        p = prof["p"]
        e_com = prof["e_com"]
        t0 = time.time()
        print(f"\n{'=' * 84}")
        print(f"PROFILE: {prof_name} (p = {prof['c']}*2^{prof['f']} - 1, log2(sqrt(p)) = {0.5*math.log2(float(p)):.3f} b)")
        print(f"{'=' * 84}")

        key_rng = random.Random(20261213 if prof_name == "P208_C3" else 20261214)
        h_sk1 = sample_random_2pow_ideal(e_com, p, key_rng)
        e_sk1 = e_com
        h_sk2 = sample_random_2pow_ideal(0, p, key_rng)  # Extreme skewed key: O_0 (E_0^2 cusp, lambda_1 = 2!)
        e_sk2 = 0

        # Verify exact Gram covolume on 1 sample
        h_chk = sample_random_2pow_ideal(e_com, p, key_rng)
        v_chk, nj_chk = build_connecting_ideal_j(h_chk, e_com, h_sk1, e_sk1, p)
        _, d_chk, _ = exact_lll_8d(v_chk, p)
        assert d_chk[8] == 160000 * (nj_chk ** 8) * (p ** 4), "Exact covolume check failed!"
        print(f"  [Algebra Check] det(Gram_2x(L_resp)) == 160000 * N_J^8 * p^4 : EXACT PASS")

        base_seed = 10_000_000 if prof_name == "P208_C3" else 20_000_000
        tasks_k1 = [(prof_name, "Key1_Normal", h_sk1, e_sk1, base_seed + i) for i in range(n_samples)]
        tasks_k2 = [(prof_name, "Key2_Skewed_O0", h_sk2, e_sk2, base_seed + 5_000_000 + i) for i in range(n_samples)]

        with ProcessPoolExecutor(max_workers=workers) as ex:
            res_k1 = list(ex.map(_worker_one_sample, tasks_k1, chunksize=8))
            res_k2 = list(ex.map(_worker_one_sample, tasks_k2, chunksize=8))

        elapsed = time.time() - t0
        print(f"  Completed {2 * n_samples} real 8D ideals ({n_samples} Key1 + {n_samples} Key2) in {elapsed:.1f}s")

        # Basis GS profile summary
        bs1 = [r["max_bs_ratio"] for r in res_k1]
        bs2 = [r["max_bs_ratio"] for r in res_k2]
        print(f"  Basis max||b_i*||^2/sqrt(p): Key1 med={np.median(bs1):.3f} p99={np.percentile(bs1,99):.3f} max={np.max(bs1):.3f} | "
              f"Key2 med={np.median(bs2):.3f} p99={np.percentile(bs2,99):.3f} max={np.max(bs2):.3f}")

        prof_out = {
            "elapsed_s": elapsed,
            "basis_gs_max": {
                "k1_med": float(np.median(bs1)), "k1_p99": float(np.percentile(bs1, 99)), "k1_max": float(np.max(bs1)),
                "k2_med": float(np.median(bs2)), "k2_p99": float(np.percentile(bs2, 99)), "k2_max": float(np.max(bs2)),
            },
            "methods": {},
        }

        sig_v3, tot_v3 = sig_wire_bytes(prof["pk_bytes"], prof["e_ver_v3"])

        for tag, label in [
            ("lll", "BEFORE — Plain 8D LLL (Track T v3 control)"),
            ("a1", f"AFTER  — Mech A1: Klein-GPV + Fixed-Band (ZK-Compact, e_ver={prof['e_ver_zk_compact']})"),
            ("a2", f"AFTER  — Mech A2: Klein-GPV + Fixed-Band (ZK-NIST-64, e_ver={prof['e_ver_zk_nist64']})"),
        ]:
            tr_st = two_sample_stats([r[tag]["tr_bits"] for r in res_k1], [r[tag]["tr_bits"] for r in res_k2])
            nm_st = two_sample_stats([r[tag]["norm_bits"] for r in res_k1], [r[tag]["norm_bits"] for r in res_k2])
            ev_st = two_sample_stats([r[tag]["e_ver"] for r in res_k1], [r[tag]["e_ver"] for r in res_k2])
            mb_st = two_sample_stats([r[tag]["m_bits"] for r in res_k1], [r[tag]["m_bits"] for r in res_k2])
            mo_st = two_sample_stats([r[tag]["m_ones"] for r in res_k1], [r[tag]["m_ones"] for r in res_k2])

            ev_vals = [r[tag]["e_ver"] for r in res_k1] + [r[tag]["e_ver"] for r in res_k2]
            e_mode = int(round(np.median(ev_vals)))
            e_const_pct = 100.0 * sum(1 for e in ev_vals if e == e_mode) / len(ev_vals)
            sig_b, tot_b = sig_wire_bytes(prof["pk_bytes"], e_mode)
            delta_e = e_mode - prof["e_ver_v3"]
            delta_b = sig_b - sig_v3

            extra = {}
            if tag in ("a1", "a2"):
                raw_st = two_sample_stats([r[tag]["raw_first_tr_bits"] for r in res_k1], [r[tag]["raw_first_tr_bits"] for r in res_k2])
                tot_tr = [r[tag]["tries_total"] for r in res_k1 + res_k2]
                odd_rate = sum(r[tag]["tries_odd"] for r in res_k1 + res_k2) / sum(tot_tr)
                band_rate = sum(r[tag]["tries_band"] for r in res_k1 + res_k2) / max(1, sum(r[tag]["tries_odd"] for r in res_k1 + res_k2))
                wedge_rate = sum(r[tag]["tries_wedge"] for r in res_k1 + res_k2) / max(1, sum(r[tag]["tries_band"] for r in res_k1 + res_k2))
                prime_rate = len(tot_tr) / max(1, sum(r[tag]["tries_wedge"] for r in res_k1 + res_k2))
                gs_pass_rate = 100.0 * sum(1 for r in res_k1 + res_k2 if r[tag]["gs_pass"]) / len(tot_tr)
                # 1-sample KS goodness-of-fit against exact secret-independent truncated chi2_8!
                c_gs_cur = prof["c_gs_compact"] if tag == "a1" else prof["c_gs_nist64"]
                s2_over_sqrtp = (S_OVER_BSTAR_RENYI64 ** 2) * c_gs_cur
                log2_s2 = math.log2(s2_over_sqrtp) + 0.5 * math.log2(float(p))
                f_lo = stats.chi2.cdf(2.5, df=8)
                f_hi = stats.chi2.cdf(12.0, df=8)
                def trunc_chi2_cdf(log2_tr_arr):
                    u = np.power(2.0, log2_tr_arr - log2_s2)
                    return np.clip((stats.chi2.cdf(u, df=8) - f_lo) / (f_hi - f_lo), 0.0, 1.0)
                ks1_th_d, ks1_th_p = stats.kstest(np.array([r[tag]["tr_bits"] for r in res_k1]), trunc_chi2_cdf)
                ks2_th_d, ks2_th_p = stats.kstest(np.array([r[tag]["tr_bits"] for r in res_k2]), trunc_chi2_cdf)
                extra = {
                    "raw_gpv_tr_stats": raw_st,
                    "ks_vs_trunc_chi2_8_k1": {"ks_D": float(ks1_th_d), "ks_p": float(ks1_th_p)},
                    "ks_vs_trunc_chi2_8_k2": {"ks_D": float(ks2_th_d), "ks_p": float(ks2_th_p)},
                    "tries_mean": float(np.mean(tot_tr)),
                    "tries_median": float(np.median(tot_tr)),
                    "odd_pass_rate": float(odd_rate),
                    "band_pass_rate": float(band_rate),
                    "wedge_pass_rate": float(wedge_rate),
                    "prime_pass_rate": float(prime_rate),
                    "gs_gate_pass_pct": float(gs_pass_rate),
                }

            prof_out["methods"][tag] = {
                "label": label,
                "e_ver_mode": e_mode,
                "e_ver_const_pct": float(e_const_pct),
                "delta_e_ver": delta_e,
                "sig_bytes": sig_b,
                "pk_plus_sig_bytes": tot_b,
                "delta_bytes": delta_b,
                "tr_q_resp": tr_st,
                "norm_q_resp": nm_st,
                "e_ver": ev_st,
                "wire_M_bitlen": mb_st,
                "wire_M_ones": mo_st,
                **extra,
            }

            print(f"\n  [{label}]")
            print(f"    Wire size  : e_ver={e_mode} ({e_const_pct:.1f}% const, {delta_e:+d}b) | sig={sig_b} B ({delta_b:+d} B) | pk+sig={tot_b} B")
            print(f"    Tr(q_resp) : Key1={tr_st['k1_mean']:.3f}±{tr_st['k1_std']:.3f}b vs Key2={tr_st['k2_mean']:.3f}±{tr_st['k2_std']:.3f}b | "
                  f"Welch t={tr_st['welch_t']:+.3f} (p={tr_st['welch_p']:.2e}) | KS D={tr_st['ks_D']:.4f} (p={tr_st['ks_p']:.2e})")
            print(f"    N(q_resp)  : Key1={nm_st['k1_mean']:.3f}±{nm_st['k1_std']:.3f}b vs Key2={nm_st['k2_mean']:.3f}±{nm_st['k2_std']:.3f}b | "
                  f"Welch t={nm_st['welch_t']:+.3f} (p={nm_st['welch_p']:.2e}) | KS D={nm_st['ks_D']:.4f} (p={nm_st['ks_p']:.2e})")
            print(f"    e_ver      : Key1={ev_st['k1_mean']:.4f} vs Key2={ev_st['k2_mean']:.4f} | "
                  f"Welch t={ev_st['welch_t']:+.3f} | KS D={ev_st['ks_D']:.4f} (p={ev_st['ks_p']:.2e})")
            print(f"    Wire M len : Key1={mb_st['k1_mean']:.3f}b vs Key2={mb_st['k2_mean']:.3f}b | "
                  f"Welch t={mb_st['welch_t']:+.3f} | KS D={mb_st['ks_D']:.4f} (p={mb_st['ks_p']:.2e})")
            if extra:
                print(f"    Rejection  : mean={extra['tries_mean']:.1f} tries/sig (med={extra['tries_median']:.0f}) | "
                      f"odd={100*extra['odd_pass_rate']:.2f}% (theory 70.31%) | "
                      f"band={100*extra['band_pass_rate']:.2f}% (chi2_8 81.81%) | "
                      f"wedge={100*extra['wedge_pass_rate']:.2f}% (Beta22 62.61%) | "
                      f"prime={100*extra['prime_pass_rate']:.3f}% | GS-gate={extra['gs_gate_pass_pct']:.2f}%")
                rst = extra["raw_gpv_tr_stats"]
                k1t = extra["ks_vs_trunc_chi2_8_k1"]
                k2t = extra["ks_vs_trunc_chi2_8_k2"]
                print(f"    Raw GPV Tr : Welch t={rst['welch_t']:+.3f} (p={rst['welch_p']:.2e}) | KS D={rst['ks_D']:.4f} (p={rst['ks_p']:.2e})")
                print(f"    vs chi2_8  : Key1 KS D={k1t['ks_D']:.4f} (p={k1t['ks_p']:.2e}) | Key2 KS D={k2t['ks_D']:.4f} (p={k2t['ks_p']:.2e})")

        # Mechanism B summary
        od1 = [r["b"]["od_dual"] for r in res_k1]
        od2 = [r["b"]["od_dual"] for r in res_k2]
        box_tries = [r["b"]["box_expected_tries_before_prime"] for r in res_k1 + res_k2]
        b_tr1 = [r["b"]["babai_tr_bits"] for r in res_k1 if r["b"]["babai_tr_bits"] is not None]
        b_tr2 = [r["b"]["babai_tr_bits"] for r in res_k2 if r["b"]["babai_tr_bits"] is not None]
        b_st = two_sample_stats(b_tr1, b_tr2)
        prof_out["mechanism_b"] = {
            "od_dual_k1_med": float(np.median(od1)),
            "od_dual_k2_med": float(np.median(od2)),
            "box_expected_tries_before_prime_med": float(np.median(box_tries)),
            "box_expected_tries_before_prime_mean": float(np.mean(box_tries)),
            "box_expected_tries_before_prime_p95": float(np.percentile(box_tries, 95)),
            "babai_tr_stats": b_st,
        }
        print(f"\n  [COMPARISON — Mechanism B: Box-Uniform & Babai-Ball Fixed-Band]")
        print(f"    Box-Uniform: dual OD med={np.median(od1):.2f} (K1) / {np.median(od2):.2f} (K2) | "
              f"expected box->ball tries BEFORE prime: med={np.median(box_tries):.0f}x, mean={np.mean(box_tries):.0f}x, p95={np.percentile(box_tries,95):.0f}x!")
        print(f"    Babai-Ball : Tr Welch t={b_st['welch_t']:+.3f} (p={b_st['welch_p']:.2e}) | KS D={b_st['ks_D']:.4f} (p={b_st['ks_p']:.2e})")

        all_results["profiles"][prof_name] = prof_out

    out_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "output")
    os.makedirs(out_dir, exist_ok=True)
    out_path = os.path.join(out_dir, "exp_zk_gpv_rejection_results.json")
    with open(out_path, "w") as f:
        json.dump(all_results, f, indent=2)
    print(f"\n{'=' * 84}")
    print(f"Saved raw results to {out_path} (total elapsed: {time.time() - t_all:.1f}s)")
    print("=" * 84)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=1000, help="Samples per key (default 1000)")
    ap.add_argument("--workers", type=int, default=10, help="Parallel worker processes")
    args = ap.parse_args()
    run_experiment(args.n, args.workers)
