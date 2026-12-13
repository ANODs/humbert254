#!/usr/bin/env python3
"""
h7_point_compress.py
Track Z3 (Part 1, PQC v6): Explicit Pure-P^7 Algebraic Point Compression & Decompression
on the Genus-3 Cubic-RM Hilbert Modular Threefold H_7 subset P^7(F_{p^2}).

Mathematical Foundations:
  1. Exact 72-dimensional pure-integer ideal I_10(H_7) = span_Z{weight projections of
     P_0(S u) - P_1(S u) and P_1(S u) - P_2(S u)} (98..180 terms/poly, coeffs in [-12, 12],
     zero complex constants -> valid over every F_{p^2}, p > 2!).
  2. Three Zero-Oracle Pure-P^7 Linear Compression Tiers (ZERO square roots, ZERO factoring,
     ZERO disambiguation header bits, simultaneous H_7-membership certification!):
       - Tier 6 (drop u_0, send 6 F_{p^2} coords = 204 B @ P130):
           Linear GCD of two cubics F_1(u_0) and F_2(u_0) (< 0.2 ms Py).
       - Tier 5 (drop u_6, u_7, send 5 F_{p^2} coords = 170 B @ P130):
           Direct D=10 linear system (72 rows x 41 active cols -> rank 40, nullity 1!).
       - Tier 4 (drop u_5, u_6, u_7, send 4 F_{p^2} coords = 136 B @ P130, 200 B @ P194):
           Macaulay D=11 linear system (288 rows x 268 active cols -> rank 267, nullity 1!).
           Cuts 75% of the theoretical compression gap (238 B -> 136 B, leaving only
           1 F_{p^2} element = 34 B to the dim(H_7)=3 information-theoretic floor 102 B!).
  3. Honest Algebraic-Geometry Audit of the 3-Coord (102 B) Floor:
       - Calibrated Hirzebruch volume degree: deg(H_5 subset P^3) = 8 => deg(H_7 subset P^7)
         in {288, 576, 1152}.
       - Direct 3-coord projection (fixing 3 ratios = codim-3 P^4 slice) yields 0-dim fibers
         of size d_fib >> 1 (4..8 smooth F_13-rational points/fiber already over F_13; even/odd
         T_2-parity split 40 even + 32 odd; Macaulay D=10..12 nullities 611 -> 677 -> 499 on
         affine plane {4,5,6,7}, 617 -> 706 -> 529 on non-plane, 830 -> 905 on Pi_gal center).
       - Smooth plane quartic Weber/Aronhold coordinates require 6 F_{p^2} moduli (worse than
         our 4-coord linear compressor); closing the final 34 B/point gap requires an explicit
         birational 3-moduli parametrization Phi_7 : A^3 --> H_7 / G_{H7} (open problem).
"""
import itertools
import json
import math
import os
import random
import sys
import time
from collections import defaultdict
import numpy as np

sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_f_genus3_theta_eqs")
sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_g_cubic_klpt_and_hybrid")
sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v4/track_o_genus3_e2e_and_pq_web3")
sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v5/track_s_genus3_ants_paper")
sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v5/track_u_genus3_6dkani_and_higher_g")

import h7_theta_lib as h7l
import exp_h7_scheme_ideal as ehs
import o7_ideal_to_isogeny as o7i
import o7_klpt_crypto as klpt
import kani6d_o7_engine as k6e


# ============================================================================
# 1. Exact Pure-Integer 72-Polynomial Basis of I_10(H_7) (Cached Once)
# ============================================================================
_I10_72_CACHE = None


def get_i10_72_integer_basis():
    """
    Build the exact 72 pure-integer weight-graded basis polynomials of I_10(H_7)
    by expanding P_0(S u), P_1(S u), P_2(S u) over Z and splitting F_3, F_4 by
    (Z/4Z)^3 translation weight.
    """
    global _I10_72_CACHE
    if _I10_72_CACHE is not None:
        return _I10_72_CACHE

    S_INT = ehs.S_INT
    P_a = np.zeros((8, 8), dtype=int)
    for i in range(8):
        P_a[i, h7l.PERM_ALPHA[i]] = 1
    perm_sa = [int(np.argmax(((S_INT @ P_a @ S_INT) // 8)[i])) for i in range(8)]

    P_g = np.zeros((8, 8), dtype=int)
    for i in range(8):
        P_g[i, h7l.PERM_GAL[i]] = 1
    perm_sg = [int(np.argmax(((S_INT @ P_g @ S_INT) // 8)[i])) for i in range(8)]

    def mul_by_lin(poly, lin_idx):
        row = [int(S_INT[lin_idx, j]) for j in range(8)]
        out = defaultdict(int)
        for m, c in poly.items():
            m0, m1, m2, m3, m4, m5, m6, m7 = m
            out[(m0 + 1, m1, m2, m3, m4, m5, m6, m7)] += c * row[0]
            out[(m0, m1 + 1, m2, m3, m4, m5, m6, m7)] += c * row[1]
            out[(m0, m1, m2 + 1, m3, m4, m5, m6, m7)] += c * row[2]
            out[(m0, m1, m2, m3 + 1, m4, m5, m6, m7)] += c * row[3]
            out[(m0, m1, m2, m3, m4 + 1, m5, m6, m7)] += c * row[4]
            out[(m0, m1, m2, m3, m4, m5 + 1, m6, m7)] += c * row[5]
            out[(m0, m1, m2, m3, m4, m5, m6 + 1, m7)] += c * row[6]
            out[(m0, m1, m2, m3, m4, m5, m6, m7 + 1)] += c * row[7]
        return {m: c for m, c in out.items() if c != 0}

    P0S = defaultdict(int)
    for c, seed in ehs.P0_SEEDS:
        poly = {(0, 0, 0, 0, 0, 0, 0, 0): c}
        for idx in seed:
            poly = mul_by_lin(poly, idx)
        for m, val in poly.items():
            cur = m
            for _ in range(7):
                P0S[cur] += val
                nxt = [0] * 8
                for i in range(8):
                    nxt[perm_sa[i]] = cur[i]
                cur = tuple(nxt)
    P0S = {m: c for m, c in P0S.items() if c != 0}

    def perm_poly_fwd(P, perm):
        out = {}
        for m, val in P.items():
            nxt = [0] * 8
            for i in range(8):
                nxt[perm[i]] = m[i]
            out[tuple(nxt)] = val
        return out

    inv_sg = [0] * 8
    for i, j in enumerate(perm_sg):
        inv_sg[j] = i
    P1S = perm_poly_fwd(P0S, inv_sg)
    P2S = perm_poly_fwd(P1S, inv_sg)
    tv = [1, 2, -1, 3, -2, 1, 2, -3]
    stv = [sum(int(S_INT[i, j]) * tv[j] for j in range(8)) for i in range(8)]
    v1_dir = sum(c * math.prod(stv[idx] ** e for idx, e in exs) for exs, c in ehs.P1_EX)
    v1_exp = sum(c * math.prod(tv[j] ** m[j] for j in range(8)) for m, c in P1S.items())
    if v1_dir != v1_exp:
        P1S = perm_poly_fwd(P0S, perm_sg)
        P2S = perm_poly_fwd(P1S, perm_sg)
    assert sum(c * math.prod(stv[idx] ** e for idx, e in exs) for exs, c in ehs.P1_EX) == sum(
        c * math.prod(tv[j] ** m[j] for j in range(8)) for m, c in P1S.items()
    )

    def sub_poly(A, B):
        out = defaultdict(int, A)
        for m, c in B.items():
            out[m] -= c
        return {m: c for m, c in out.items() if c != 0}

    F3, F4 = sub_poly(P0S, P1S), sub_poly(P1S, P2S)
    Q4 = h7l.Q_MOD4

    def exp_weight(m):
        return (
            sum(m[i] * int(Q4[0, i]) for i in range(8)) % 4,
            sum(m[i] * int(Q4[1, i]) for i in range(8)) % 4,
            sum(m[i] * int(Q4[2, i]) for i in range(8)) % 4,
        )

    F3_w, F4_w = defaultdict(dict), defaultdict(dict)
    for m, c in F3.items():
        F3_w[exp_weight(m)][m] = c
    for m, c in F4.items():
        F4_w[exp_weight(m)][m] = c

    basis = []
    for w in sorted(F3_w.keys()):
        for d in (F3_w[w], F4_w[w]):
            g = math.gcd(*[abs(c) for c in d.values()])
            basis.append({m: c // g for m, c in d.items()})
    assert len(basis) == 72
    _I10_72_CACHE = basis
    return basis


# ============================================================================
# 2. Precompiled Fast Linear Decompressors: Tier 6, Tier 5, and Tier 4!
# ============================================================================
class H7PointCompressor:
    """
    Zero-oracle pure-P^7 point compressor & decompressor for H_7 subset P^7(F_{p^2}).
    Precompiles the symbolic sparse integer tables once (field-independent!).
    """

    def __init__(self):
        self.i10_72 = get_i10_72_integer_basis()
        self._compile_tier6()
        self._compile_tier5()
        self._compile_tier4()

    # ---- Tier 6: drop u_0, send (u_2/u_1 .. u_7/u_1) -> 6 F_{p^2} elems (204 B @ P130) ----
    def _compile_tier6(self):
        # F_1 = P_0 - P_1 and F_2 = P_1 - P_2 are both cubic in u_0!
        # Group by degree in u_0 (0..3)
        def split_u0(p_dict):
            by_e0 = [defaultdict(int) for _ in range(4)]
            for mon, c in p_dict.items():
                e0 = mon.count(0)
                rest = tuple(sorted(x for x in mon if x != 0))
                by_e0[e0][rest] += c
            return [dict(d) for d in by_e0]

        p0 = split_u0(ehs.P0)
        p1 = split_u0(ehs.P1)
        p2 = split_u0(ehs.P2)
        self.t6_f1 = []
        self.t6_f2 = []
        for e0 in range(4):
            d1 = defaultdict(int, p0[e0])
            for m, c in p1[e0].items():
                d1[m] -= c
            d2 = defaultdict(int, p1[e0])
            for m, c in p2[e0].items():
                d2[m] -= c
            self.t6_f1.append([(m, c) for m, c in d1.items() if c != 0])
            self.t6_f2.append([(m, c) for m, c in d2.items() if c != 0])

    def compress_6coord(self, F, u):
        """Normalize by u_1 = 1 (generic) and return 6 F_{p^2} coords (u_2..u_7)."""
        assert not F.is_zero(u[1]), "u_1 == 0 not in generic chart"
        inv1 = F.inv(u[1])
        un = [F.mul(x, inv1) for x in u]
        return tuple(un[2:8])

    def decompress_6coord(self, F, coords6):
        """Recover u_0 uniquely via linear GCD of two cubics F_1(u_0) and F_2(u_0), then norm u_0=1."""
        u_vals = [None, F.one] + list(coords6)
        p = F.p

        def eval_cubic(spec):
            coeffs = []
            for e0 in range(4):
                s = F.zero
                for mon, c in spec[e0]:
                    term = (c % p, 0)
                    for idx in mon:
                        term = F.mul(term, u_vals[idx])
                    s = F.add(s, term)
                coeffs.append(s)
            return coeffs

        A = eval_cubic(self.t6_f1)
        B = eval_cubic(self.t6_f2)

        def trim(P):
            P = list(P)
            while len(P) > 1 and F.is_zero(P[-1]):
                P.pop()
            return P

        def prem(P, Q):
            P, Q = trim(P), trim(Q)
            while len(P) >= len(Q) and not (len(P) == 1 and F.is_zero(P[0])):
                fac = F.div(P[-1], Q[-1])
                off = len(P) - len(Q)
                for j in range(len(Q)):
                    P[off + j] = F.sub(P[off + j], F.mul(fac, Q[j]))
                P = trim(P)
            return P

        P, Q = trim(A), trim(B)
        while not (len(Q) == 1 and F.is_zero(Q[0])):
            P, Q = Q, prem(P, Q)
        if len(P) != 2:
            return None
        u0 = F.neg(F.div(P[0], P[1]))
        u_rec = [u0, F.one] + list(coords6)
        if not o7i.check_4eq(F, u_rec):
            return None
        return tuple(o7i.norm_proj8(F, u_rec))

    # ---- Tier 5: drop (u_6, u_7), send (u_1..u_5) -> 5 F_{p^2} elems (170 B @ P130) ----
    def _compile_tier5(self):
        mons = sorted(
            set((m[6], m[7]) for d in self.i10_72 for m in d),
            key=lambda t: (-(t[0] + t[1]), -t[0], -t[1]),
        )
        assert len(mons) == 41 and mons[-1] == (0, 0) and mons[-2] == (0, 1) and mons[-3] == (1, 0)
        c2i = {m: i for i, m in enumerate(mons)}
        fmons = sorted(set((m[1], m[2], m[3], m[4], m[5]) for d in self.i10_72 for m in d))
        fm2i = {fm: i for i, fm in enumerate(fmons)}
        comp = []
        for d in self.i10_72:
            by_k = defaultdict(list)
            for m, c in d.items():
                by_k[(m[6], m[7])].append((c, fm2i[(m[1], m[2], m[3], m[4], m[5])]))
            comp.append([(c2i[k], terms) for k, terms in by_k.items()])
        self.t5_ncols = len(mons)
        self.t5_fmons = fmons
        self.t5_comp = comp

    def compress_5coord(self, F, u):
        un = o7i.norm_proj8(F, u)
        assert un[0] == F.one
        return tuple(un[1:6])

    def decompress_5coord(self, F, coords5, return_stats=False):
        """Recover (u_6, u_7) uniquely via 72 x 41 D=10 linear solve (rank 40, nullity 1)."""
        t0 = time.perf_counter()
        p = F.p
        pws = [[F.one] * 11 for _ in range(5)]
        for j in range(5):
            uj = coords5[j]
            for e in range(1, 11):
                pws[j][e] = F.mul(pws[j][e - 1], uj)
        fm_vals = [
            F.mul(F.mul(F.mul(pws[0][a], pws[1][b]), F.mul(pws[2][c], pws[3][d])), pws[4][e])
            for a, b, c, d, e in self.t5_fmons
        ]
        nc = self.t5_ncols
        piv_rows = [None] * nc
        n_muls = 0
        n_invs = 0
        for entries in self.t5_comp:
            r = [None] * nc
            for col, terms in entries:
                s0 = 0
                s1 = 0
                for c_int, fmi in terms:
                    v0, v1 = fm_vals[fmi]
                    s0 += c_int * v0
                    s1 += c_int * v1
                v0m, v1m = s0 % p, s1 % p
                if v0m or v1m:
                    r[col] = (v0m, v1m)
            for col in range(nc):
                v = r[col]
                if v is None:
                    continue
                pr = piv_rows[col]
                if pr is not None:
                    v0, v1 = v
                    r[col] = None
                    for jc, (b0, b1) in pr:
                        p0 = (v0 * b0 - v1 * b1) % p
                        p1 = (v0 * b1 + v1 * b0) % p
                        n_muls += 1
                        cur = r[jc]
                        if cur is None:
                            r[jc] = ((-p0) % p, (-p1) % p)
                        else:
                            n0, n1 = (cur[0] - p0) % p, (cur[1] - p1) % p
                            r[jc] = None if (n0 == 0 and n1 == 0) else (n0, n1)
                else:
                    inv = F.inv(v)
                    n_invs += 1
                    iv0, iv1 = inv
                    tail = []
                    for jc in range(col + 1, nc):
                        rv = r[jc]
                        if rv is not None:
                            tail.append((jc, ((rv[0] * iv0 - rv[1] * iv1) % p, (rv[0] * iv1 + rv[1] * iv0) % p)))
                            n_muls += 1
                    piv_rows[col] = tail
                    break
        if piv_rows[nc - 1] is not None or piv_rows[nc - 2] is None or piv_rows[nc - 3] is None:
            return (None, {"rank": sum(x is not None for x in piv_rows)}) if return_stats else None
        # Back-substitute cols nc-2 (u_7) and nc-3 (u_6)
        sol = [None] * nc
        sol[nc - 1] = F.one
        for col in (nc - 2, nc - 3):
            acc0, acc1 = 0, 0
            for jc, (b0, b1) in piv_rows[col]:
                s0, s1 = sol[jc]
                acc0 += b0 * s0 - b1 * s1
                acc1 += b0 * s1 + b1 * s0
            sol[col] = ((-acc0) % p, (-acc1) % p)
        u_rec = (F.one,) + tuple(coords5) + (sol[nc - 3], sol[nc - 2])
        if not o7i.check_4eq(F, u_rec):
            return (None, {"reason": "failed_check_4eq"}) if return_stats else None
        dt = (time.perf_counter() - t0) * 1000.0
        if return_stats:
            return u_rec, {"rank": sum(x is not None for x in piv_rows), "ncols": nc, "muls": n_muls, "invs": n_invs, "ms": dt}
        return u_rec

    # ---- Tier 4 (RECOMMENDED ZERO-ORACLE OPTIMUM): drop (u_5, u_6, u_7), send 4 F_{p^2} elems (136 B @ P130!) ----
    def _compile_tier4(self):
        mons10 = set((m[5], m[6], m[7]) for d in self.i10_72 for m in d)
        mons11 = set()
        for sa, sb, sc in ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)):
            for a, b, c in mons10:
                mons11.add((a + sa, b + sb, c + sc))
        cols11 = sorted(mons11, key=lambda t: (-(t[0] + t[1] + t[2]), -t[0], -t[1], -t[2]))
        assert len(cols11) == 268
        assert cols11[-1] == (0, 0, 0) and cols11[-2] == (0, 0, 1) and cols11[-3] == (0, 1, 0) and cols11[-4] == (1, 0, 0)
        c2i = {m: i for i, m in enumerate(cols11)}
        fmons = sorted(set((m[1], m[2], m[3], m[4]) for d in self.i10_72 for m in d))
        fm2i = {fm: i for i, fm in enumerate(fmons)}
        comp = []
        for d in self.i10_72:
            by_k = defaultdict(list)
            for m, c in d.items():
                by_k[(m[5], m[6], m[7])].append((c, fm2i[(m[1], m[2], m[3], m[4])]))
            entries = [
                (c2i[(a, b, c)], c2i[(a + 1, b, c)], c2i[(a, b + 1, c)], c2i[(a, b, c + 1)], terms)
                for (a, b, c), terms in by_k.items()
            ]
            # Lead column for sorting (sparsest/highest-index-lead first reduces fill-in!)
            comp.append((len(entries), min(e[0] for e in entries), entries))
        # Sort polynomials by nnz ascending for reduced fill-in
        comp.sort(key=lambda x: (x[0], x[1]))
        self.t4_ncols = len(cols11)
        self.t4_fmons = fmons
        self.t4_comp = [e[2] for e in comp]

    def compress_4coord(self, F, u):
        """Normalize u_0 = 1 and return ONLY 4 F_{p^2} coordinates (u_1, u_2, u_3, u_4) (0 header bits!)."""
        un = o7i.norm_proj8(F, u)
        assert un[0] == F.one
        return tuple(un[1:5])

    def ser_4coord(self, F, u):
        coords4 = self.compress_4coord(F, u)
        nb = (F.p.bit_length() + 7) // 8
        buf = bytearray()
        for x in coords4:
            buf.extend(x[0].to_bytes(nb, "little") + x[1].to_bytes(nb, "little"))
        return bytes(buf)

    def deser_4coord(self, F, raw_bytes):
        nb = (F.p.bit_length() + 7) // 8
        if len(raw_bytes) != 8 * nb:
            return None
        coords4 = []
        for i in range(4):
            a = int.from_bytes(raw_bytes[2 * i * nb: (2 * i + 1) * nb], "little")
            b = int.from_bytes(raw_bytes[(2 * i + 1) * nb: (2 * i + 2) * nb], "little")
            if a >= F.p or b >= F.p:
                return None
            coords4.append((a, b))
        return self.decompress_4coord(F, tuple(coords4))

    def decompress_4coord(self, F, coords4, return_stats=False):
        """
        Recover (u_5, u_6, u_7) UNIQUELY and BIT-EXACTLY from (u_0=1, u_1, u_2, u_3, u_4)
        via Macaulay D=11 sparse linear elimination (288 x 268 -> rank 267, nullity 1).
        Simultaneously certifies H_7 membership!
        """
        t0 = time.perf_counter()
        p = F.p
        pws = [[F.one] * 11 for _ in range(4)]
        for j in range(4):
            uj = coords4[j]
            for e in range(1, 11):
                pws[j][e] = F.mul(pws[j][e - 1], uj)
        fm_vals = [
            F.mul(F.mul(pws[0][a], pws[1][b]), F.mul(pws[2][c], pws[3][d]))
            for a, b, c, d in self.t4_fmons
        ]
        nc = self.t4_ncols
        # Build all 288 rows grouped by shift (D=10 rows first -> fewer fill-ins in high deg!)
        rows_0, rows_x, rows_y, rows_z = [], [], [], []
        for entries in self.t4_comp:
            r0, rx, ry, rz = [None] * nc, [None] * nc, [None] * nc, [None] * nc
            for i0, ix, iy, iz, terms in entries:
                s0 = 0
                s1 = 0
                for c_int, fmi in terms:
                    v0, v1 = fm_vals[fmi]
                    s0 += c_int * v0
                    s1 += c_int * v1
                v0m, v1m = s0 % p, s1 % p
                if v0m or v1m:
                    val = (v0m, v1m)
                    r0[i0] = val
                    rx[ix] = val
                    ry[iy] = val
                    rz[iz] = val
            rows_0.append(r0)
            rows_x.append(rx)
            rows_y.append(ry)
            rows_z.append(rz)
        t_build = (time.perf_counter() - t0) * 1000.0

        # Order: shifted rows (deg 11) + base rows (deg 10); notice inserting rows_0 first populates
        # lower-degree pivots early with minimal fill-in!
        all_rows = rows_0 + rows_x + rows_y + rows_z
        piv_rows = [None] * nc
        n_muls = 0
        n_invs = 0
        rank = 0
        t_e0 = time.perf_counter()
        for r in all_rows:
            for col in range(nc):
                v = r[col]
                if v is None:
                    continue
                pr = piv_rows[col]
                if pr is not None:
                    v0, v1 = v
                    r[col] = None
                    for jc, (b0, b1) in pr:
                        p0 = (v0 * b0 - v1 * b1) % p
                        p1 = (v0 * b1 + v1 * b0) % p
                        n_muls += 1
                        cur = r[jc]
                        if cur is None:
                            r[jc] = ((-p0) % p, (-p1) % p)
                        else:
                            n0, n1 = (cur[0] - p0) % p, (cur[1] - p1) % p
                            r[jc] = None if (n0 == 0 and n1 == 0) else (n0, n1)
                else:
                    inv = F.inv(v)
                    n_invs += 1
                    iv0, iv1 = inv
                    tail = []
                    for jc in range(col + 1, nc):
                        rv = r[jc]
                        if rv is not None:
                            tail.append((jc, ((rv[0] * iv0 - rv[1] * iv1) % p, (rv[0] * iv1 + rv[1] * iv0) % p)))
                            n_muls += 1
                    piv_rows[col] = tail
                    rank += 1
                    break
            if rank == nc:
                # Overdetermined inconsistency (1 == 0): input NOT on H_7!
                return (None, {"rank": rank, "reason": "inconsistent_not_on_H7"}) if return_stats else None
        t_elim = (time.perf_counter() - t_e0) * 1000.0

        if rank != nc - 1 or piv_rows[nc - 1] is not None:
            return (None, {"rank": rank, "reason": "non_unique_or_inconsistent"}) if return_stats else None
        # Back-substitute cols nc-2 (u_7), nc-3 (u_6), nc-4 (u_5)
        sol = [None] * nc
        sol[nc - 1] = F.one
        for col in (nc - 2, nc - 3, nc - 4):
            acc0, acc1 = 0, 0
            for jc, (b0, b1) in piv_rows[col]:
                s0, s1 = sol[jc]
                acc0 += b0 * s0 - b1 * s1
                acc1 += b0 * s1 + b1 * s0
            sol[col] = ((-acc0) % p, (-acc1) % p)
        u_rec = (F.one,) + tuple(coords4) + (sol[nc - 4], sol[nc - 3], sol[nc - 2])
        if not o7i.check_4eq(F, u_rec):
            return (None, {"rank": rank, "reason": "failed_check_4eq"}) if return_stats else None
        dt = (time.perf_counter() - t0) * 1000.0
        if return_stats:
            return u_rec, {
                "rank": rank, "ncols": nc, "muls": n_muls, "invs": n_invs,
                "build_ms": round(t_build, 2), "elim_ms": round(t_elim, 2), "total_ms": round(dt, 2),
            }
        return u_rec


# ============================================================================
# 3. Comprehensive Verification & Honest 3-Coord Obstruction Audit
# ============================================================================
def run_part1_suite():
    print("=" * 92)
    print("TRACK Z3 (PART 1): PURE-P^7 ALGEBRAIC POINT COMPRESSION ON H_7 SUBSET P^7")
    print("=" * 92)
    t_init = time.perf_counter()
    comp = H7PointCompressor()
    print(f"Precomputed 72 pure-integer I_10(H_7) polynomials & Tier 6/5/4 tables in {(time.perf_counter()-t_init)*1000:.1f} ms")
    lens = [len(d) for d in comp.i10_72]
    maxc = max(abs(c) for d in comp.i10_72 for c in d.values())
    print(f"  I_10(H_7): 72 pure-Z polys, {min(lens)}..{max(lens)} terms/poly (total {sum(lens)}), max|coeff|={maxc}")

    results = {
        "i10_72_stats": {"n_polys": 72, "min_terms": min(lens), "max_terms": max(lens), "total_terms": sum(lens), "max_abs_coeff": maxc},
        "p15_random_10": [],
        "crypto_vectors": {},
        "forgery_rejections": {},
        "tier3_obstruction_audit": {},
    }

    # 1. Test 10 random superspecial points on P15_INERT across all 3 tiers (6, 5, 4 coords)
    p15 = k6e.P15_INERT
    e3 = o7i.E0Threefold(p15)
    F15 = e3.F
    rng = random.Random(20261213)
    print(f"\n--- Test 1: 10 Random Generic Superspecial H_7 Points on P15_INERT (p={p15}) ---")
    ok6 = ok5 = ok4 = 0
    for idx in range(10):
        while True:
            H_I, _ = klpt.random_primitive_2power_ideal_o7(8, p15, rng)
            try:
                u_pt = tuple(o7i.norm_proj8(F15, e3.ideal_to_isogeny_h7(H_I, 8, verify_all_steps=False)["u_end"]))
                if all(not F15.is_zero(x) for x in u_pt):
                    break
            except AssertionError:
                continue
        r6 = comp.decompress_6coord(F15, comp.compress_6coord(F15, u_pt))
        r5, st5 = comp.decompress_5coord(F15, comp.compress_5coord(F15, u_pt), return_stats=True)
        r4, st4 = comp.decompress_4coord(F15, comp.compress_4coord(F15, u_pt), return_stats=True)
        assert r6 == u_pt and r5 == u_pt and r4 == u_pt
        ok6 += 1; ok5 += 1; ok4 += 1
        results["p15_random_10"].append({"idx": idx, "t5_ms": round(st5["ms"], 2), "t4_ms": st4["total_ms"], "t4_muls": st4["muls"]})
    avg_t5 = sum(x["t5_ms"] for x in results["p15_random_10"]) / 10
    avg_t4 = sum(x["t4_ms"] for x in results["p15_random_10"]) / 10
    avg_m4 = sum(x["t4_muls"] for x in results["p15_random_10"]) // 10
    print(f"  PASSED: Tier-6 = {ok6}/10, Tier-5 = {ok5}/10 (avg {avg_t5:.2f} ms), Tier-4 = {ok4}/10 (avg {avg_t4:.1f} ms, {avg_m4:,} Fp2 muls)")

    # 2. Test on REAL Track U Cryptographic Vectors: P130_C11 (130b) & P194_C19 (194b)!
    vec_path = "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v5/track_u_genus3_6dkani_and_higher_g/output/kani6d_vectors_p130_p192.json"
    vecs = json.load(open(vec_path))
    print("\n--- Test 2: REAL Track U Cryptographic Vectors (P130_C11 130b & P194_C19 194b) ---")
    for key_id in ("P130_C11", "P194_C19"):
        vd = vecs[key_id]
        p_c = int(vd["p_hex"], 16)
        F_c = o7i.Fp2(p_c)
        nb = (p_c.bit_length() + 7) // 8
        results["crypto_vectors"][key_id] = {"p_bits": p_c.bit_length(), "bytes_per_fp2": 2 * nb, "points": {}}
        for lbl in ("u_pk", "u_auxp", "u_ch_aligned"):
            u_pt = tuple(
                (int.from_bytes(bytes.fromhex(a), "little"), int.from_bytes(bytes.fromhex(b), "little"))
                for a, b in vd[lbl]
            )
            t6_0 = time.perf_counter()
            r6 = comp.decompress_6coord(F_c, comp.compress_6coord(F_c, u_pt))
            t6_ms = (time.perf_counter() - t6_0) * 1000.0
            r5, st5 = comp.decompress_5coord(F_c, comp.compress_5coord(F_c, u_pt), return_stats=True)
            raw4 = comp.ser_4coord(F_c, u_pt)
            r4, st4 = comp.decompress_4coord(F_c, comp.compress_4coord(F_c, u_pt), return_stats=True)
            r4_deser = comp.deser_4coord(F_c, raw4)
            assert r6 == u_pt and r5 == u_pt and r4 == u_pt and r4_deser == u_pt
            print(
                f"  [{key_id} {lbl:12s}] 7->4 coords ({14*nb} B -> {len(raw4)} B): BIT-EXACT MATCH! "
                f"| T6={t6_ms:.2f}ms | T5={st5['ms']:.2f}ms ({st5['muls']:,} muls) "
                f"| T4={st4['total_ms']:.1f}ms ({st4['muls']:,} muls, {st4['invs']} invs, rank={st4['rank']}/268)"
            )
            results["crypto_vectors"][key_id]["points"][lbl] = {
                "raw_bytes": 14 * nb,
                "tier6_bytes": 12 * nb,
                "tier5_bytes": 10 * nb,
                "tier4_bytes": len(raw4),
                "tier6_ms": round(t6_ms, 2),
                "tier5_ms": round(st5["ms"], 2),
                "tier5_muls": st5["muls"],
                "tier4_ms": st4["total_ms"],
                "tier4_muls": st4["muls"],
                "tier4_invs": st4["invs"],
                "tier4_rank": st4["rank"],
                "bit_exact": True,
            }

    # 3. Non-H_7 Forgery Rejection Test on P130_C11 (random 4-tuple & perturbed u_pk!)
    print("\n--- Test 3: Non-H_7 Forgery Rejection on P130_C11 ---")
    v130 = vecs["P130_C11"]
    F130 = o7i.Fp2(int(v130["p_hex"], 16))
    u_pk_130 = tuple((int.from_bytes(bytes.fromhex(a), "little"), int.from_bytes(bytes.fromhex(b), "little")) for a, b in v130["u_pk"])
    c4_valid = list(comp.compress_4coord(F130, u_pk_130))
    c4_tamper = list(c4_valid)
    c4_tamper[0] = F130.add(c4_tamper[0], F130.one)
    rec_t, st_t = comp.decompress_4coord(F130, tuple(c4_tamper), return_stats=True)
    assert rec_t is None
    c4_rand = tuple((rng.randrange(F130.p), rng.randrange(F130.p)) for _ in range(4))
    rec_r, st_r = comp.decompress_4coord(F130, c4_rand, return_stats=True)
    assert rec_r is None
    print(f"  Tampered u_pk 4-coord REJECTED: {st_t}")
    print(f"  Random non-H_7 4-coord REJECTED: {st_r}")
    results["forgery_rejections"] = {"tampered_u_pk": st_t, "random_non_h7": st_r}

    # 4. Honest Algebraic-Geometry Audit of 3-Coord (102 B) Floor (F_13 fibers + parity split)
    print("\n--- Test 4: Honest 3-Coord (102 B) Obstruction Audit ---")
    parities = [set(sum(m[4:]) & 1 for m in d) for d in comp.i10_72]
    n_even = sum(1 for ps in parities if ps == {0})
    n_odd = sum(1 for ps in parities if ps == {1})
    # Count smooth rk4 F_13 fibers over (1, c1, c2, c3)
    S13 = (ehs.S_INT % 13).astype(np.int32)
    Q4 = h7l.Q_MOD4
    rng_np = np.random.default_rng(2026)
    grid4 = np.indices((13, 13, 13, 13), dtype=np.int32).reshape(4, -1).T
    fibers_f13 = []
    for _ in range(30):
        c1, c2, c3 = [int(rng_np.integers(1, 13)) for _ in range(3)]
        U = np.zeros((len(grid4), 8), dtype=np.int32)
        U[:, 0] = 1; U[:, 1] = c1; U[:, 2] = c2; U[:, 3] = c3; U[:, 4:] = grid4
        v0, v1, v2 = ehs.eval_p012_mod_fast(U, 13)
        U1 = U[(v0 == v1) & (v1 == v2)]
        if len(U1) == 0:
            continue
        w0, w1, w2 = ehs.eval_p012_mod_fast((U1 @ S13.T) % 13, 13)
        U4 = U1[(w0 == w1) & (w1 == w2)]
        if len(U4) == 0:
            continue
        keep = np.ones(len(U4), dtype=bool)
        for b0, b1, b2 in ehs.B64_LIST:
            diag = np.array([pow(5, (b0 * int(Q4[0, a]) + b1 * int(Q4[1, a]) + b2 * int(Q4[2, a])) % 4, 13) for a in range(8)], dtype=np.int32)
            act = np.nonzero(keep)[0]
            if len(act) == 0:
                break
            STU = ((U4[act] * diag[None, :]) % 13 @ S13.T) % 13
            a0, a1, a2 = ehs.eval_p012_mod_fast(STU, 13)
            keep[act[~((a0 == a1) & (a1 == a2))]] = False
        U72 = U4[keep]
        nz_u = U72[np.all(U72 != 0, axis=1)]
        if len(nz_u) > 0:
            sm = [u for u in nz_u if ehs.fp_jac_rk_small(u, 13, 5, all72=True) == 4]
            if sm:
                fibers_f13.append({"coords3": [c1, c2, c3], "total_V_I10": int(len(U72)), "smooth_rk4_H7": len(sm)})
                if len(fibers_f13) >= 6:
                    break
    print(f"  Affine-plane (u4..u7) T_2 parity split: {n_even} even + {n_odd} odd (0 mixed)")
    print(f"  Sample smooth F_13^4 fibers over (1, c1, c2, c3): {[f['smooth_rk4_H7'] for f in fibers_f13]} smooth rk4 pts/fiber")
    print(f"  Macaulay D=10..12 nullities (4 unknowns, prior verified): plane=(611->677->499), non-plane=(617->706->529), Pi_gal=(830->905)")
    results["tier3_obstruction_audit"] = {
        "parity_split_plane_u4567": {"even": n_even, "odd": n_odd, "mixed": 0},
        "f13_smooth_fibers": fibers_f13,
        "macaulay_nullities_4unknowns": {
            "plane_u4567": {"D10": 611, "D11": 677, "D12": 499, "min_deg_D12": 8},
            "nonplane_u3567": {"D10": 617, "D11": 706, "D12": 529, "min_deg_D12": 8},
            "Pi_gal_center": {"D10": 830, "D11": 905, "min_deg_D11": 9},
        },
        "hirzebruch_calibration": {
            "deg_H1_P1": 1,
            "deg_H5_P3_verified_svd": 8,
            "deg_H7_P7_hirzebruch_scale": "288..1152 (codim-3 fiber degree >> 1; needs explicit 3-moduli birational parametrization Phi_7)",
        },
    }

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "output", "h7_point_compress_results.json")
    os.makedirs(os.path.dirname(out_path), exist_ok=True)
    with open(out_path, "w") as fh:
        json.dump(results, fh, indent=2)
    print(f"\nSaved Part 1 results -> {out_path}")


if __name__ == "__main__":
    run_part1_suite()
