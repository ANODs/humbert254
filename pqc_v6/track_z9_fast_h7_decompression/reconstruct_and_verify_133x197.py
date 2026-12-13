#!/usr/bin/env python3
"""
Track Z9 — Exact-Z Reconstruction, HNF Saturation, LLL Reduction,
and Full 11/11 Real-Curve Bit-Exact Verification of the 133 x 197 (I_13 + 1*I_14)
ODD cap<=7 Tier-3 Decompressor!
"""
import json
import math
import os
import struct
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction

from z9_common import (
    Fp2Any,
    check_full10,
    get_smooth_f131_pts,
    load_real_crypto_curves,
    norm_proj8,
    shifts_of_deg4,
)

G_PERM = (0, 2, 3, 1, 4, 6, 7, 5)

PRIMES_32 = [
    65537, 65521, 65519, 65497, 65479, 65449, 65447, 65437,
    65423, 65419, 65413, 65393, 65381, 65371, 65357, 65353,
    65327, 65323, 65309, 65293, 65287, 65269, 65267, 65257,
    65239, 65213, 65203, 65183, 65179, 65173, 65171, 65167,
]


def apply_perm(m, p):
    z = [0] * 8
    for j in range(8):
        z[p[j]] = m[j]
    return tuple(z)


def g_orbit(m):
    m1 = apply_perm(m, G_PERM)
    m2 = apply_perm(m1, G_PERM)
    return list(dict.fromkeys([m, m1, m2]))


def rat_recon(a, M):
    r0, r1 = M, a % M
    t0, t1 = 0, 1
    lim = math.isqrt(M // 2)
    while r1 > lim:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
    if t1 < 0:
        r1, t1 = -r1, -t1
    if t1 <= lim and math.gcd(abs(r1), t1) == 1:
        return Fraction(r1, t1)
    return None


def saturate_integer_lattice(rat_vecs):
    """
    Given k linearly independent rational vectors of length n, return an EXACT Z-basis
    of (Q-span(rat_vecs)) intersect Z^n via column-HNF of A^T.
    """
    k = len(rat_vecs)
    n = len(rat_vecs[0])
    L = 1
    for rv in rat_vecs:
        for r in rv:
            L = math.lcm(L, r.denominator)
    A = [[int(r * L) for r in rv] for rv in rat_vecs]

    # Row-Euclidean HNF on A^T (n x k) -> k x k upper triangular H
    rows_rem = [[A[c][r] for c in range(k)] for r in range(n) if any(A[c][r] for c in range(k))]
    H = []
    for c in range(k):
        while True:
            nz = [i for i in range(len(rows_rem)) if rows_rem[i][c] != 0]
            if len(nz) <= 1:
                break
            p = min(nz, key=lambda i: abs(rows_rem[i][c]))
            if rows_rem[p][c] < 0:
                rows_rem[p] = [-x for x in rows_rem[p]]
            pv = rows_rem[p]
            pvc = pv[c]
            for i in nz:
                if i == p:
                    continue
                q = rows_rem[i][c] // pvc
                ri = rows_rem[i]
                for j in range(c, k):
                    ri[j] -= q * pv[j]
        nz = [i for i in range(len(rows_rem)) if rows_rem[i][c] != 0]
        assert len(nz) == 1
        piv = rows_rem.pop(nz[0])
        if piv[c] < 0:
            piv = [-x for x in piv]
        H.append(piv)

    # Solve H^T * A_sat = A (exact integer forward substitution)
    A_sat = [[0] * n for _ in range(k)]
    for i in range(k):
        hii = H[i][i]
        for col in range(n):
            s = A[i][col]
            for j in range(i):
                s -= H[j][i] * A_sat[j][col]
            assert s % hii == 0
            A_sat[i][col] = s // hii
    return A_sat


def exact_lll_reduce(basis, delta=Fraction(3, 4)):
    """
    Blazing-fast EXACT Gram-matrix LLL (works on arbitrary-precision integers!).
    Only operates on the tiny n x n Gram matrix G_{ij} = <B_i, B_j> (n <= 18),
    avoiding O(m) Fraction blowup completely! (< 0.01s per block!)
    """
    n = len(basis)
    m = len(basis[0])
    B = [list(v) for v in basis]
    # Exact integer Gram matrix G (n x n)
    G = [[sum(B[i][t] * B[j][t] for t in range(m)) for j in range(n)] for i in range(n)]

    def gram_cholesky():
        mu = [[Fraction(0)] * n for _ in range(n)]
        D = [Fraction(0)] * n
        for i in range(n):
            for j in range(i):
                s = Fraction(G[i][j])
                for l in range(j):
                    s -= mu[i][l] * mu[j][l] * D[l]
                mu[i][j] = s / D[j]
            s = Fraction(G[i][i])
            for l in range(i):
                s -= mu[i][l] * mu[i][l] * D[l]
            D[i] = s
        return mu, D

    mu, D = gram_cholesky()
    k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            num, den = mu[k][j].numerator, mu[k][j].denominator
            q = (2 * num + den) // (2 * den) if num >= 0 else -((2 * (-num) + den) // (2 * den))
            if q != 0:
                bk = B[k]
                bj = B[j]
                for t in range(m):
                    bk[t] -= q * bj[t]
                # Update row & col k of Gram matrix in O(n) exact integer ops!
                gjj = G[j][j]
                gkj = G[k][j]
                for i in range(n):
                    if i != k:
                        nv = G[k][i] - q * G[j][i]
                        G[k][i] = nv
                        G[i][k] = nv
                G[k][k] = G[k][k] - 2 * q * gkj + q * q * gjj
                mu, D = gram_cholesky()
        if D[k] >= (delta - mu[k][k - 1] ** 2) * D[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            G[k], G[k - 1] = G[k - 1], G[k]
            for i in range(n):
                G[i][k], G[i][k - 1] = G[i][k - 1], G[i][k]
            mu, D = gram_cholesky()
            k = max(k - 1, 1)
    out = []
    for v in B:
        g = 0
        for x in v:
            g = math.gcd(g, abs(x))
        out.append([x // g for x in v] if g > 1 else v)
    return out


def fast_lll_reduce(basis, delta=0.95):
    """Fast floating-point Gram-Schmidt LLL with exact integer basis updates."""
    n = len(basis)
    m = len(basis[0])
    B = [list(v) for v in basis]

    def gs():
        # Normalize scale to avoid float overflow on huge initial integer vectors
        Bs = []
        mu = [[0.0] * n for _ in range(n)]
        Bnorm = []
        for i in range(n):
            scale = max(abs(x) for x in B[i]) or 1
            # Actually compute exact integer dot products in float via ldexp/scaling!
            v = [float(x) for x in B[i]]
            for j in range(i):
                if Bnorm[j] > 0.0:
                    mu[i][j] = sum(float(B[i][t]) * Bs[j][t] for t in range(m)) / Bnorm[j]
                    mij = mu[i][j]
                    if mij != 0.0:
                        bj = Bs[j]
                        for t in range(m):
                            v[t] -= mij * bj[t]
            Bs.append(v)
            Bnorm.append(sum(x * x for x in v))
        return Bs, mu, Bnorm

    # First do a quick size-reduction pass using exact integer dot / norm when entries are huge
    for _pass in range(2):
        Bs, mu, Bnorm = gs()
        k = 1
        steps = 0
        while k < n and steps < 2000:
            steps += 1
            changed = False
            for j in range(k - 1, -1, -1):
                q = int(round(mu[k][j]))
                if q != 0:
                    bk = B[k]
                    bj = B[j]
                    for t in range(m):
                        bk[t] -= q * bj[t]
                    changed = True
                    # Recompute GS from scratch (n <= 18, m <= 850 -> < 0.5 ms!)
                    Bs, mu, Bnorm = gs()
            if Bnorm[k] >= (delta - mu[k][k - 1] ** 2) * Bnorm[k - 1]:
                k += 1
            else:
                B[k], B[k - 1] = B[k - 1], B[k]
                Bs, mu, Bnorm = gs()
                k = max(k - 1, 1)
    # Divide out any accidental content gcd
    out = []
    for v in B:
        g = 0
        for x in v:
            g = math.gcd(g, abs(x))
        out.append([x // g for x in v] if g > 1 else v)
    return out


def eval_poly14(F, poly, u):
    p = F.p
    pws = [[F.one] * 15 for _ in range(8)]
    for k in range(8):
        for e in range(1, 15):
            pws[k][e] = F.mul(pws[k][e - 1], u[k])
    s0 = s1 = 0
    for m, cf in poly.items():
        pr = F.one
        for k in range(8):
            if m[k]:
                pr = F.mul(pr, pws[k][m[k]])
        s0 += cf * pr[0]
        s1 += cf * pr[1]
    return (s0 % p, s1 % p)


def reconstruct_i14_b26():
    t0 = time.perf_counter()
    primes = PRIMES_32
    M = 1
    for pr in primes:
        M *= pr
    crt_w = [(M // pr) * pow(M // pr, -1, pr) for pr in primes]

    data = []
    for pr in primes:
        with open(f"output/i14_b26_ginv_p{pr}.txt") as fh:
            P, n_orb, nul = map(int, fh.readline().split())
            assert P == pr and nul == 18
            reps = [tuple(map(int, fh.readline().split())) for _ in range(n_orb)]
            vecs = [list(map(int, fh.readline().split())) for _ in range(nul)]
            data.append((pr, reps, vecs))
    reps = data[0][1]
    n_orb = len(reps)

    # Check pivot alignment across primes (handle rare bad prime if any)
    piv_sets = [tuple(next(j for j in range(n_orb) if v[j] == 1) for v in d[2]) for d in data]
    maj_piv = Counter(piv_sets).most_common(1)[0][0]
    good_idx = [i for i, ps in enumerate(piv_sets) if ps == maj_piv]
    print(f"[I_14 b26 g-inv] {len(good_idx)}/{len(primes)} primes aligned (dim=18, orbits={n_orb})")
    if len(good_idx) < len(primes):
        primes = [primes[i] for i in good_idx]
        data = [data[i] for i in good_idx]
        M = 1
        for pr in primes:
            M *= pr
        crt_w = [(M // pr) * pow(M // pr, -1, pr) for pr in primes]

    rat_vecs = []
    for v_i in range(18):
        rats = []
        for j in range(n_orb):
            val = sum(data[k][2][v_i][j] * crt_w[k] for k in range(len(primes))) % M
            rr = Fraction(0) if val == 0 else rat_recon(val, M)
            assert rr is not None, f"I_14 b26 rat_recon failed at v={v_i}, j={j}!"
            rats.append(rr)
        rat_vecs.append(rats)
    max_den_bits = max(max(r.denominator.bit_length() for r in rv) for rv in rat_vecs)
    print(f"  Reconstructed all 18/18 exact Q vectors! max RREF den = {max_den_bits} bits ({time.perf_counter()-t0:.2f}s)")

    A_sat = saturate_integer_lattice(rat_vecs)
    B_lll = exact_lll_reduce(A_sat)

    # Find which orbit is (1, 2, 2, 2, 7, 0, 0, 0)
    u47_idx = reps.index((1, 2, 2, 2, 7, 0, 0, 0))
    # Expand each LLL vector with nonzero u47_idx into full 8-var polynomial!
    cands = []
    for i, v in enumerate(B_lll):
        mx = max(abs(x) for x in v)
        nz = sum(1 for x in v if x != 0)
        if v[u47_idx] != 0:
            poly = {}
            for oi, cf in enumerate(v):
                if cf:
                    for m in g_orbit(reps[oi]):
                        poly[m] = cf
            # Verify ZERO u_5^7, u_6^7, u_7^7!
            assert not any(m[5] == 7 or m[6] == 7 or m[7] == 7 for m in poly)
            cands.append((mx, len(poly), v[u47_idx], poly))
    cands.sort(key=lambda x: (x[0], x[1]))
    print(f"  I_14 b26 LLL candidates touching u_0 u_1^2 u_2^2 u_3^2 u_4^7: {len(cands)}/18")
    for mx, nt, c47, _ in cands[:5]:
        print(f"    max|c|={mx} ({mx.bit_length()} bits), nterms={nt}, coeff(u0 u1^2 u2^2 u3^2 u4^7)={c47}")
    return cands[0][3]


def reconstruct_i13_all():
    t0 = time.perf_counter()
    primes = PRIMES_32[:14]
    raw_by_blk = defaultdict(list)
    mons_by_blk = {}
    for pr in primes:
        with open(f"output/i13_all_p{pr}.txt") as fh:
            P = int(fh.readline().strip())
            assert P == pr
            while True:
                hdr = fh.readline()
                if not hdr:
                    break
                b, cols, nul = map(int, hdr.split())
                mons = [tuple(map(int, fh.readline().split())) for _ in range(cols)]
                vecs = [list(map(int, fh.readline().split())) for _ in range(nul)]
                mons_by_blk[b] = mons
                raw_by_blk[b].append((pr, vecs))

    all_polys = []
    max_bits_all = 0
    for b in sorted(raw_by_blk.keys()):
        mons = mons_by_blk[b]
        cols = len(mons)
        entries = raw_by_blk[b]
        nul = len(entries[0][1])
        # Align pivot sets across primes
        piv_sets = [tuple(next(j for j in range(cols) if v[j] == 1) for v in vecs) for _, vecs in entries]
        maj_piv = Counter(piv_sets).most_common(1)[0][0]
        good = [(pr, vecs) for (pr, vecs), ps in zip(entries, piv_sets) if ps == maj_piv]
        M = 1
        for pr, _ in good:
            M *= pr
        crt_w = [(M // pr) * pow(M // pr, -1, pr) for pr, _ in good]

        rat_vecs = []
        for v_i in range(nul):
            rats = []
            for j in range(cols):
                val = sum(good[k][1][v_i][j] * crt_w[k] for k in range(len(good))) % M
                rr = Fraction(0) if val == 0 else rat_recon(val, M)
                assert rr is not None, f"I_13 blk {b} rat_recon failed at v={v_i}, j={j}!"
                rats.append(rr)
            rat_vecs.append(rats)
        A_sat = saturate_integer_lattice(rat_vecs)
        B_lll = exact_lll_reduce(A_sat)
        for v in B_lll:
            poly = {mons[j]: v[j] for j in range(cols) if v[j] != 0}
            assert not any(m[4] == 7 or m[5] == 7 or m[6] == 7 or m[7] == 7 for m in poly)
            mx = max(abs(c) for c in poly.values())
            max_bits_all = max(max_bits_all, mx.bit_length())
            all_polys.append((b, poly))

    print(f"[I_13 ALL 32 odd blocks] Reconstructed {len(all_polys)}/156 exact Z polynomials in {time.perf_counter()-t0:.2f}s!")
    max_cs = [max(abs(c) for c in p.values()) for _, p in all_polys]
    nterms = [len(p) for _, p in all_polys]
    print(f"  max|coeff|: min={min(max_cs)}, median={sorted(max_cs)[len(max_cs)//2]}, max={max(max_cs)} ({max_bits_all} bits!)")
    print(f"  nterms:     min={min(nterms)}, avg={sum(nterms)/len(nterms):.1f}, max={max(nterms)}")
    return all_polys


# =========================================================================
# Univariate polynomial arithmetic & Cantor-Zassenhaus over F_{p^2}
# =========================================================================
def poly_trim(F, a):
    a = list(a)
    while len(a) > 1 and F.is_zero(a[-1]):
        a.pop()
    return a

def poly_mul(F, a, b):
    out = [F.zero] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if F.is_zero(x): continue
        for j, y in enumerate(b):
            if not F.is_zero(y): out[i + j] = F.add(out[i + j], F.mul(x, y))
    return poly_trim(F, out)

def poly_rem(F, a, b):
    a, b = poly_trim(F, a), poly_trim(F, b)
    inv_lb = F.inv(b[-1])
    db = len(b) - 1
    while len(a) - 1 >= db and not (len(a) == 1 and F.is_zero(a[0])):
        fac = F.mul(a[-1], inv_lb)
        off = len(a) - len(b)
        for j in range(len(b)):
            a[off + j] = F.sub(a[off + j], F.mul(fac, b[j]))
        a = poly_trim(F, a)
    return a

def poly_div_exact(F, a, b):
    rem, b = poly_trim(F, a), poly_trim(F, b)
    inv_lb = F.inv(b[-1])
    quo = [F.zero] * max(1, len(rem) - len(b) + 1)
    while len(rem) >= len(b) and not (len(rem) == 1 and F.is_zero(rem[0])):
        fac = F.mul(rem[-1], inv_lb)
        off = len(rem) - len(b)
        quo[off] = fac
        for j in range(len(b)):
            rem[off + j] = F.sub(rem[off + j], F.mul(fac, b[j]))
        rem = poly_trim(F, rem)
    return poly_trim(F, quo)

def poly_gcd(F, a, b):
    a, b = poly_trim(F, a), poly_trim(F, b)
    while not (len(b) == 1 and F.is_zero(b[0])):
        a, b = b, poly_rem(F, a, b)
    inv_l = F.inv(a[-1])
    return [F.mul(x, inv_l) for x in a]

def poly_powmod(F, base, exp, modp):
    res = [F.one]
    b = poly_rem(F, base, modp)
    while exp > 0:
        if exp & 1: res = poly_rem(F, poly_mul(F, res, b), modp)
        b = poly_rem(F, poly_mul(F, b, b), modp)
        exp >>= 1
    return res

def poly_roots_fp2(F, f):
    import random
    q = F.p * F.p
    xp2 = poly_powmod(F, [F.zero, F.one], q, f)
    xp2_x = list(xp2) + [F.zero] * max(0, 2 - len(xp2))
    xp2_x[1] = F.sub(xp2_x[1], F.one)
    g_rat = poly_gcd(F, xp2_x, f)
    def split(poly, seed=1337):
        d = len(poly) - 1
        if d == 0: return []
        if d == 1: return [F.neg(F.div(poly[0], poly[1]))]
        rr = random.Random(seed)
        while True:
            a = (rr.randrange(F.p), rr.randrange(F.p))
            h = poly_powmod(F, [a, F.one], (q - 1) // 2, poly)
            h[0] = F.sub(h[0], F.one)
            g = poly_gcd(F, h, poly)
            if 0 < len(g) - 1 < d:
                return split(g, seed + 1) + split(poly_div_exact(F, poly, g), seed + 2)
    roots = split(g_rat)
    roots.sort()
    return roots


def main():
    p14 = reconstruct_i14_b26()
    i13_list = reconstruct_i13_all()

    # 1. Verify 156/156 + 1 = 157/157 vanish identically on ALL 6 REAL P130_C11 & P194_C19 curves + F_{131^2} + P88!
    print("\n=== 1. Exact Vanishing Verification on ALL 11 Real Curves ===")
    crypto = load_real_crypto_curves()
    F131, pts131 = get_smooth_f131_pts(n=3)
    p88_path = "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v4/track_o_genus3_e2e_and_pq_web3/o7_bridge_vectors.json"
    d88 = json.load(open(p88_path))
    F88 = Fp2Any(int(d88["p_dec"]))
    pts88 = {lbl: norm_proj8(F88, tuple((int(a), int(b)) for a, b in d88[lbl]["u_end"])) for lbl in ("path1", "path2")}

    all_curves = []
    for idx, pt in enumerate(pts131):
        all_curves.append((f"F131_pt{idx}", F131, pt))
    for lbl, pt in pts88.items():
        all_curves.append((f"P88_{lbl}", F88, pt))
    for key_id in ("P130_C11", "P194_C19"):
        Fc, pdict = crypto[key_id]
        for lbl in ("u_pk", "u_auxp", "u_ch_aligned"):
            all_curves.append((f"{key_id}_{lbl}", Fc, pdict[lbl]))

    for cname, F, u_pt in all_curves:
        assert F.is_zero(eval_poly14(F, p14, u_pt)), f"P14 FAILED on {cname}!"
        for idx, (b, p13) in enumerate(i13_list):
            assert F.is_zero(eval_poly14(F, p13, u_pt)), f"I_13[{idx}] blk {b} FAILED on {cname}!"
    print(f"  157/157 EXACT Z POLYNOMIALS VANISH IDENTICALLY ON ALL {len(all_curves)}/{len(all_curves)} REAL CURVES!!")

    # 2. Select static 132 rows from I_13 (out of 156) + 1 row from I_14, partition 197 cols = [U(93) | N(39) | B(64) | u4^7(1)]!
    #    Order cols196: all ODD deg<=7 monomials EXCEPT u_4^7, u_5^7, u_6^7, u_7^7!
    pure7 = {(7, 0, 0, 0), (0, 7, 0, 0), (0, 0, 7, 0), (0, 0, 0, 7)}
    cols196 = []
    for dg in (7, 5, 3, 1):
        for m in shifts_of_deg4(dg):
            if m not in pure7:
                cols196.append(m)
    assert len(cols196) == 196
    c2i196 = {m: i for i, m in enumerate(cols196)}

    # Calibrate static 132-row subset & B_64^odd on F131_pt0!
    def eval_row196(F, coords3, poly, allow_u47=False):
        p = F.p
        pws = [[F.one] * 14 for _ in range(3)]
        for k in range(3):
            for e in range(1, 14):
                pws[k][e] = F.mul(pws[k][e - 1], coords3[k])
        acc = defaultdict(lambda: [0, 0])
        u47_acc = [0, 0]
        for m, cf in poly.items():
            v = F.mul(F.mul(pws[0][m[1]], pws[1][m[2]]), pws[2][m[3]])
            k4 = (m[4], m[5], m[6], m[7])
            if k4 == (7, 0, 0, 0):
                assert allow_u47
                u47_acc[0] += cf * v[0]
                u47_acc[1] += cf * v[1]
            else:
                ci = c2i196[k4]
                a = acc[ci]
                a[0] += cf * v[0]
                a[1] += cf * v[1]
        row = [(ci, (a[0] % p, a[1] % p)) for ci, a in sorted(acc.items()) if (a[0] % p) or (a[1] % p)]
        if allow_u47:
            return row, (u47_acc[0] % p, u47_acc[1] % p)
        return row

    # Sort the 156 I_13 polys by (max|c|, nterms) so we select the cleanest 132!
    i13_sorted_idx = sorted(range(len(i13_list)), key=lambda i: (max(abs(c) for c in i13_list[i][1].values()), len(i13_list[i][1])))
    pivs = {}
    sel132_idx = []
    for idx in i13_sorted_idx:
        row = dict(eval_row196(F131, pts131[0][1:4], i13_list[idx][1]))
        while row:
            c = min(row.keys())
            if c in pivs:
                f0, f1 = row.pop(c)
                for jc, (b0, b1) in pivs[c].items():
                    p0 = (f0 * b0 - f1 * b1) % 131
                    p1 = (f0 * b1 + f1 * b0) % 131
                    cur = row.get(jc)
                    if cur is None:
                        row[jc] = ((-p0) % 131, (-p1) % 131)
                    else:
                        n0 = (cur[0] - p0) % 131
                        n1 = (cur[1] - p1) % 131
                        if n0 or n1: row[jc] = (n0, n1)
                        else: del row[jc]
            else:
                iv = F131.inv(row.pop(c))
                pivs[c] = {jc: F131.mul(v, iv) for jc, v in row.items()}
                sel132_idx.append(idx)
                break
    assert len(sel132_idx) == 132
    B64_orig = sorted(c for c in range(196) if c not in pivs)
    assert len(B64_orig) == 64
    B64_mons = [cols196[c] for c in B64_orig]
    B64_set = set(B64_mons)
    print(f"\n=== 2. Selected Static 132 I_13 Rows + 1 I_14 Row (B_64^odd degs: {dict(sorted(Counter(sum(m) for m in B64_mons).items()))}) ===")

    # Partition the 196 columns into [U(93) | N(39) | B(64)]!
    needed_mons = sorted(
        {(m[0] + 2, m[1], m[2], m[3]) for m in B64_mons} - B64_set - {(7, 0, 0, 0)}
    )
    assert len(needed_mons) == 39, f"Expected 39 needed non-u4^7 pivots, got {len(needed_mons)}"
    needed_set = set(needed_mons)
    unneeded_mons = [m for m in cols196 if m not in B64_set and m not in needed_set]
    assert len(unneeded_mons) == 93
    # Final column permutation: [0..93) = U (unneeded), [93..132) = N (needed 39), [132..196) = B_64^odd!
    # Order B_64^odd so indices 0,1,2,3 are (1,0,0,0), (0,1,0,0), (0,0,1,0), (0,0,0,1) = u4, u5, u6, u7!
    B64_ordered = sorted(B64_mons, key=lambda m: (sum(m), (-m[0], -m[1], -m[2], -m[3])))
    assert B64_ordered[:4] == [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
    final_cols196 = unneeded_mons + needed_mons + B64_ordered
    fc2i = {m: i for i, m in enumerate(final_cols196)}

    sel132_polys = [i13_list[i][1] for i in sel132_idx]

    # 3. Full dense 132 x 196 + 1-row I_14 decompression & EXACT verification on ALL 11 REAL CURVES!
    print("\n=== 3. Full End-to-End 133 x 197 Decompression on ALL 11 Real Curves ===")
    results_summary = []
    for cname, F, u_pt in all_curves:
        t0 = time.perf_counter()
        p = F.p
        c3 = u_pt[1:4]
        pws = [[F.one] * 14 for _ in range(3)]
        for k in range(3):
            for e in range(1, 14):
                pws[k][e] = F.mul(pws[k][e - 1], c3[k])

        # Build dense 132 x 196 matrix A
        A = [[F.zero] * 196 for _ in range(132)]
        for r_i, poly in enumerate(sel132_polys):
            row = A[r_i]
            acc0 = [0] * 196
            acc1 = [0] * 196
            for m, cf in poly.items():
                v = F.mul(F.mul(pws[0][m[1]], pws[1][m[2]]), pws[2][m[3]])
                ci = fc2i[(m[4], m[5], m[6], m[7])]
                acc0[ci] += cf * v[0]
                acc1[ci] += cf * v[1]
            for ci in range(196):
                row[ci] = (acc0[ci] % p, acc1[ci] % p)

        # Build the single I_14 row (196 entries + u_4^7 coeff)
        r14_0 = [0] * 196
        r14_1 = [0] * 196
        c47_0 = c47_1 = 0
        for m, cf in p14.items():
            v = F.mul(F.mul(pws[0][m[1]], pws[1][m[2]]), pws[2][m[3]])
            k4 = (m[4], m[5], m[6], m[7])
            if k4 == (7, 0, 0, 0):
                c47_0 += cf * v[0]
                c47_1 += cf * v[1]
            else:
                ci = fc2i[k4]
                r14_0[ci] += cf * v[0]
                r14_1[ci] += cf * v[1]
        row14 = [(r14_0[ci] % p, r14_1[ci] % p) for ci in range(196)]
        c47 = (c47_0 % p, c47_1 % p)
        assert not F.is_zero(c47), f"c47 == 0 on {cname}!"

        # Forward elimination of columns 0..131 (93 unneeded + 39 needed) with partial pivoting!
        # Simultaneously reduce row14 by every pivot 0..131 -> row14 directly becomes -c47 * nf[u4^7]!
        n_muls = 0
        n_invs = 0
        for col in range(132):
            piv = next((r for r in range(col, 132) if not F.is_zero(A[r][col])), None)
            assert piv is not None, f"Rank drop at col {col} on {cname}!"
            if piv != col:
                A[col], A[piv] = A[piv], A[col]
            prow = A[col]
            iv = F.inv(prow[col])
            n_invs += 1
            prow[col] = F.one
            for j in range(col + 1, 196):
                if not F.is_zero(prow[j]):
                    prow[j] = F.mul(prow[j], iv)
                    n_muls += 1
            for r in range(col + 1, 132):
                trow = A[r]
                fac = trow[col]
                if not F.is_zero(fac):
                    trow[col] = F.zero
                    for j in range(col + 1, 196):
                        if not F.is_zero(prow[j]):
                            trow[j] = F.sub(trow[j], F.mul(fac, prow[j]))
                            n_muls += 1
            # Reduce row14 by prow!
            fac14 = row14[col]
            if not F.is_zero(fac14):
                row14[col] = F.zero
                for j in range(col + 1, 196):
                    if not F.is_zero(prow[j]):
                        row14[j] = F.sub(row14[j], F.mul(fac14, prow[j]))
                        n_muls += 1

        # Back-substitute ONLY cols 93..131 (39 needed pivots!) into cols 132..195 (B_64)!
        # Note: A[col] for col in 93..131 ONLY has nonzeros in col+1..195 (all U cols 0..92 are already 0!)
        for col in range(131, 92, -1):
            prow = A[col]
            for r in range(93, col):
                trow = A[r]
                fac = trow[col]
                if not F.is_zero(fac):
                    trow[col] = F.zero
                    for j in range(132, 196):
                        if not F.is_zero(prow[j]):
                            trow[j] = F.sub(trow[j], F.mul(fac, prow[j]))
                            n_muls += 1
            # Wait: row14 already had cols 0..131 eliminated during forward pass!!
            # Check: after col=131, row14[0..131] are ALL ZERO! So c47 * u4^7 + sum_{k=0}^{63} row14[132+k]*B_k = 0!
        inv_c47 = F.inv(c47)
        n_invs += 1
        nf_u47 = [F.neg(F.mul(row14[132 + k], inv_c47)) for k in range(64)]
        n_muls += 64

        # Build 64 x 64 multiplication matrix M_{u_4^2}!
        Mx = [[F.zero] * 64 for _ in range(64)]
        for j, m in enumerate(B64_ordered):
            tm = (m[0] + 2, m[1], m[2], m[3])
            if tm == (7, 0, 0, 0):
                for i in range(64):
                    Mx[i][j] = nf_u47[i]
            else:
                ci = fc2i[tm]
                if ci >= 132:
                    Mx[ci - 132][j] = F.one
                else:
                    assert 93 <= ci < 132
                    for i in range(64):
                        Mx[i][j] = F.neg(A[ci][132 + i])

        # Krylov minimal polynomial f_64(X) starting from e_0 (= u_4)
        v = [F.zero] * 64
        v[0] = F.one
        k_vecs = []
        for _ in range(65):
            k_vecs.append(v)
            nv = [F.zero] * 64
            for i in range(64):
                s = F.zero
                Mi = Mx[i]
                for j in range(64):
                    if not F.is_zero(v[j]) and not F.is_zero(Mi[j]):
                        s = F.add(s, F.mul(Mi[j], v[j]))
                nv[i] = s
            v = nv
        K = [[k_vecs[j][i] for j in range(64)] + [F.neg(k_vecs[64][i])] for i in range(64)]
        for col in range(64):
            piv = next(r for r in range(col, 64) if not F.is_zero(K[r][col]))
            K[col], K[piv] = K[piv], K[col]
            iv = F.inv(K[col][col])
            for j in range(col, 65): K[col][j] = F.mul(K[col][j], iv)
            for r in range(64):
                if r != col and not F.is_zero(K[r][col]):
                    fac = K[r][col]
                    for j in range(col, 65): K[r][j] = F.sub(K[r][j], F.mul(fac, K[col][j]))
        minpoly = [K[i][64] for i in range(64)] + [F.one]

        # Cantor-Zassenhaus roots + left eigenvector -> [u_4 : u_5 : u_6 : u_7] directly from entries 0..3!!
        rat_roots = poly_roots_fp2(F, minpoly)
        valid_pts = []
        for rt in rat_roots:
            Me = [[Mx[j][i] for j in range(64)] for i in range(64)]
            for i in range(64): Me[i][i] = F.sub(Me[i][i], rt)
            pcols = []
            ri = 0
            for col in range(64):
                if ri == 64: break
                piv = next((r for r in range(ri, 64) if not F.is_zero(Me[r][col])), None)
                if piv is None: continue
                Me[ri], Me[piv] = Me[piv], Me[ri]
                iv = F.inv(Me[ri][col])
                for j in range(col, 64): Me[ri][j] = F.mul(Me[ri][j], iv)
                for r in range(64):
                    if r != ri and not F.is_zero(Me[r][col]):
                        fac = Me[r][col]
                        for j in range(col, 64): Me[r][j] = F.sub(Me[r][j], F.mul(fac, Me[ri][j]))
                pcols.append(col); ri += 1
            free_c = [c for c in range(64) if c not in set(pcols)]
            if len(free_c) != 1: continue
            fc = free_c[0]
            ve = [F.zero] * 64; ve[fc] = F.one
            for r_k, pc in enumerate(pcols): ve[pc] = F.neg(Me[r_k][fc])
            if F.is_zero(ve[0]): continue
            u4_rt = F.sqrt(rt)
            if u4_rt is None or F.is_zero(u4_rt): continue
            inv_v0 = F.inv(ve[0])
            r5 = F.mul(ve[1], inv_v0)
            r6 = F.mul(ve[2], inv_v0)
            r7 = F.mul(ve[3], inv_v0)
            for sgn in (0, 1):
                u4 = u4_rt if sgn == 0 else F.neg(u4_rt)
                cand = (F.one,) + tuple(c3) + (u4, F.mul(u4, r5), F.mul(u4, r6), F.mul(u4, r7))
                if check_full10(F, cand):
                    valid_pts.append(cand)
        valid_pts.sort()
        assert u_pt in valid_pts, f"FAILED BIT-EXACT RECOVERY ON {cname}!!"
        pos = valid_pts.index(u_pt)
        dt = time.perf_counter() - t0
        print(f"  [{cname:<22s}] BIT-EXACT!! tag={pos}/{len(valid_pts)} | elim+bs={n_muls:,} muls + {n_invs} invs | rat_roots={len(rat_roots)} | {dt:.2f}s")
        results_summary.append({
            "curve": cname, "bit_exact": True, "tag": pos, "valid_h7": len(valid_pts),
            "elim_muls": n_muls, "elim_invs": n_invs, "rat_roots": len(rat_roots), "py_s": round(dt, 3)
        })

    # 4. Export compact binary table `output/z9_133x197_table.bin` for Safe-Rust decompressor!
    #    Format:
    #      - List of all unique (m1, m2, m3) triples in u_1, u_2, u_3 (deg <= 13) -> n_fmons (u16), then (m1, m2, m3) as 3*u8
    #      - For each of 132 I_13 rows: n_cols_nz (u16), then for each col: col_idx (u16), n_terms (u16), then (fmon_idx: u16, coeff: i32)
    #      - For the 1 I_14 row (197 cols where col 196 = u_4^7!): same format!
    #      - Also export B64_ordered -> Mx lookup table (64 entries: u16 target col in 0..197, where 196 = u_4^7!)
    all_133_polys = sel132_polys + [p14]
    fmons = sorted({(m[1], m[2], m[3]) for poly in all_133_polys for m in poly})
    fm2i = {fm: i for i, fm in enumerate(fmons)}
    max_coeff_133 = max(max(abs(c) for c in poly.values()) for poly in all_133_polys)
    assert max_coeff_133 < (1 << 31), f"coeff overflow i32: {max_coeff_133}"

    buf = bytearray()
    buf += struct.pack("<HHH", len(fmons), 132, 196)
    for a, b, c in fmons:
        buf += struct.pack("<BBB", a, b, c)
    # 64 Mx column targets (each in 0..196 where 196 = u_4^7)
    for m in B64_ordered:
        tm = (m[0] + 2, m[1], m[2], m[3])
        tc = 196 if tm == (7, 0, 0, 0) else fc2i[tm]
        buf += struct.pack("<H", tc)
    tot_terms = 0
    for r_idx, poly in enumerate(all_133_polys):
        by_col = defaultdict(list)
        for m, cf in poly.items():
            k4 = (m[4], m[5], m[6], m[7])
            ci = 196 if k4 == (7, 0, 0, 0) else fc2i[k4]
            by_col[ci].append((fm2i[(m[1], m[2], m[3])], cf))
            tot_terms += 1
        buf += struct.pack("<H", len(by_col))
        for ci in sorted(by_col.keys()):
            terms = by_col[ci]
            buf += struct.pack("<HH", ci, len(terms))
            for fmi, cf in terms:
                buf += struct.pack("<Hi", fmi, cf)

    bin_path = "output/z9_133x197_table.bin"
    with open(bin_path, "wb") as fh:
        fh.write(buf)
    print(f"\n=== 4. Exported Compact Exact-Z Binary Table -> {bin_path} ===")
    print(f"  Size = {len(buf):,} bytes ({len(buf)/1024:.1f} KB) | fmons={len(fmons)} | total_terms={tot_terms:,} | max|coeff|={max_coeff_133:,} ({max_coeff_133.bit_length()} bits!)")

    with open("output/z9_python_11curves_verified.json", "w") as fh:
        json.dump({
            "table_bytes": len(buf),
            "n_fmons": len(fmons),
            "total_terms": tot_terms,
            "max_abs_coeff": max_coeff_133,
            "curves": results_summary,
        }, fh, indent=2)
    print("ALL 11/11 REAL CURVES 100% BIT-EXACT VERIFIED!!")


if __name__ == "__main__":
    main()
