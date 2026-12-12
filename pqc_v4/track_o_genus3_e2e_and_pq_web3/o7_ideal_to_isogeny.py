#!/usr/bin/env python3
"""
o7_ideal_to_isogeny.py
Track O (Part O1, PQC v4):
World-First O_7^+-`IdealToIsogeny` Bridge in Genus 3 on H_7 subset P^7(F_{p^2})
& Real Cryptographic 88-Bit [u64; 2] Genus-3 Quaternion Equivalence Collision (I_1 ~ I_2)!

Mathematical Pipeline (100% Pure F_{p^2}, ZERO F_{p^4}, ZERO Sp_6 Conjugation):
  1. Unimodular Cholesky RM Bridge on A_0 = E_0^3 (E_0 : y^2 = x^3 + x, j = 1728):
       G = U_chol^T U_chol,  U_chol = [[1,-1,2],[0,1,-1],[0,0,1]] in SL_3(Z),
       Phi_7^orth = U_chol * A_alpha * U_chol^{-1} = [[-1, 1, 0], [1, 0, 1], [0, 1, 0]] in Sym_3(Z).
     - Rosati-symmetric on product polarization of E_0^3,
     - (Phi_7^orth)^3 + (Phi_7^orth)^2 - 2*Phi_7^orth - I_3 = 0,
     - Commutes with diag(a, a, a) for every a in End(E_0) = O_0^Q,
     - Therefore End_{O_7^+}(E_0^3) = O_0^Q (x) O_7^+ = O_0 (EXACT maximal order of Track G/J!).
  2. Exact Level-(2,4) Theta Map on E_0^3 -> H_7 subset P^7:
       u_0 = gamma(t_i) = [1, t_i, t_i^2, t_i, t_i^2, t_i^3, t_i^2, t_i],  t_i = sqrt(2) - 1,
       v_1d(x) = [x + i*t_i : t_i*x - i] (exact 1D level-2 Kummer map on E_0),
       v_{H_7, a}(P_0, P_1, P_2) = prod_{k=0}^2 v_{1d}(P_k)_{(U_chol * a)_k mod 2}.
     Exact algebraic closed forms for ALL 8 outgoing step-0 neighbors U1_EXACT[0..7] in Q(i, 2^{-1/4})!
  3. Exact O(e log e) Balanced-Tree Genus-3 Level-2 Theta IdealToIsogeny:
       - Branch detection from 2-torsion point Q: unique b in {0..7} (or L_inf -> S = P_G o H_8)
         such that H_8((H_8 v_til(Q))^2) == H_8((H_8 u_til)^2) in P^7!
       - Codomain null u_{k+1} = step_h7(u_k, b_k) via Track F's O(1) WHT-16 solver,
         strictly satisfying ALL 4 integer degree-10 equations {F_1, F_2, F_3, F_4} = 0 at EVERY step!
       - Point pushforward (ZERO square roots!):
           v_{k+1}(P)_a = (H_8((H_8 v_til_k(P))^2))_a / u_{k+1, a}
         (with exact Riemann bilinear addition filling the 3 zero coords on step-0 smooth-quartic exit).
       - Balanced-tree Lubicz-Robert doubling in P^7 (ZERO square roots!):
           v(2P)_a = (H_8((H_8(v(P)^2))^2 / H_8(u(0)^2)))_a / u(0)_a.
  4. Showstopper Cryptographic Verification:
       - Certified 88-bit [u64; 2] smooth-torsion SPLIT prime P88_SMOOTH_SPLIT = 91 * 2^81 - 1
         (v_2(p+1) = 81, p == 7 mod 8, p == 6 mod 7, -p^{-1} == 1 mod 2^64).
       - Certified 88-bit [u64; 2] smooth-torsion INERT prime P88_SMOOTH_INERT = 81 * 2^81 - 1
         (v_2(p+1) = 81, p == 7 mod 8, p == 3 mod 7, -p^{-1} == 1 mod 2^64).
       - Real 64-step (192-bit) & 70-step (210-bit) Genus-3 quaternion equivalence collisions
         I_1 ~ I_2 diverging AT STEP 0 and landing on the EXACT SAME Sp_6(Z)-invariant theta_e^8
         vertex digest I(u) out of ~2^{258} vertices!
"""
import json
import math
import os
import random
import sys
import time

import mpmath as mp
import numpy as np

sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_f_genus3_theta_eqs")
sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_g_cubic_klpt_and_hybrid")

import h7_theta_lib as h7
import o7_klpt_crypto as klpt
from h7_theta_lib import (
    A_ALPHA,
    BITS3_F8,
    EVEN_CHARS,
    G_GRAM,
    H8_INT,
    PERM_ALPHA,
    PERM_G,
    PERM_GAL,
)

# ============================================================================
# 0. Certified 88-Bit [u64; 2] Smooth-Torsion Primes (Split & Inert in F_7!)
# ============================================================================
P88_SMOOTH_SPLIT = (91 << 81) - 1  # 88-bit, v_2(p+1)=81, p%8=7, p%7=6 (SPLIT in F_7, p==27 mod 28!)
P88_SMOOTH_INERT = (81 << 81) - 1  # 88-bit, v_2(p+1)=81, p%8=7, p%7=3 (INERT in F_7!)

# ============================================================================
# 1. Exact Cholesky Bridge Matrices & Compiled Degree-10 Equations P_0, P_1, P_2
# ============================================================================
U_CHOL = np.array([[1, -1, 2], [0, 1, -1], [0, 0, 1]], dtype=int)
U_CHOL_INV = np.array([[1, 1, -1], [0, 1, 1], [0, 0, 1]], dtype=int)
PHI7_ORTH = U_CHOL @ A_ALPHA @ U_CHOL_INV
UCHOL_MOD2_BITS = [tuple(int(x) % 2 for x in (U_CHOL @ np.array(a))) for a in BITS3_F8]

A2_MAT = A_ALPHA @ A_ALPHA
B_ALL8 = [
    G_GRAM @ ((b & 1) * np.eye(3, dtype=int) + ((b >> 1) & 1) * A_ALPHA + ((b >> 2) & 1) * A2_MAT)
    for b in range(8)
]
PHASE_TABLE = [
    [int(np.array(a) @ B_ALL8[b] @ np.array(a)) % 4 for a in BITS3_F8]
    for b in range(8)
]


def _apply_perm_mon(mon, perm):
    return tuple(sorted(perm[i] for i in mon))


def _c7_orbit(mon):
    orb = []
    cur = mon
    for _ in range(7):
        if cur not in orb:
            orb.append(cur)
        cur = _apply_perm_mon(cur, PERM_ALPHA)
    return orb


P0_SEEDS = [
    (+1, (0, 0, 1, 1, 1, 1, 5, 5, 5, 5)),
    (+2, (0, 0, 0, 1, 1, 1, 4, 5, 6, 6)),
    (+2, (0, 0, 1, 1, 1, 3, 4, 4, 5, 7)),
    (-2, (0, 1, 1, 1, 1, 1, 4, 5, 7, 7)),
    (-2, (0, 1, 1, 1, 1, 2, 4, 5, 5, 6)),
    (+2, (0, 1, 1, 1, 2, 2, 4, 4, 4, 5)),
    (+6, (1, 1, 1, 3, 4, 5, 5, 6, 7, 7)),
]


def _build_poly(seeds):
    d = {}
    for c, s in seeds:
        for m in _c7_orbit(s):
            d[m] = d.get(m, 0) + c
    return d


def _permute_poly(poly, perm):
    d = {}
    for m, c in poly.items():
        m2 = _apply_perm_mon(m, perm)
        d[m2] = d.get(m2, 0) + c
    return d


def _mon_sign_mask(mon):
    return (
        (mon.count(3) & 1)
        | ((mon.count(5) & 1) << 1)
        | ((mon.count(6) & 1) << 2)
        | ((mon.count(7) & 1) << 3)
    )


def _compile_poly(poly):
    out = []
    for m, c in poly.items():
        ex = {}
        for idx in m:
            ex[idx] = ex.get(idx, 0) + 1
        out.append((tuple(sorted(ex.items())), c, _mon_sign_mask(m)))
    return out


P0_POLY = _build_poly(P0_SEEDS)
P1_POLY = _permute_poly(P0_POLY, PERM_GAL)
P2_POLY = _permute_poly(P1_POLY, PERM_GAL)
P0_C, P1_C, P2_C = _compile_poly(P0_POLY), _compile_poly(P1_POLY), _compile_poly(P2_POLY)


# ============================================================================
# 2. Fast Exact F_{p^2} = F_p[i] Arithmetic (for ANY p == 7 mod 8!)
# ============================================================================
class Fp2:
    __slots__ = ("p", "inv2", "sqrt_exp", "zero", "one", "I")

    def __init__(self, p):
        assert p % 8 == 7, f"Need p == 7 (mod 8) so i not in F_p and sqrt(2) in F_p; got p%8={p%8}"
        self.p = p
        self.inv2 = (p + 1) // 2
        self.sqrt_exp = (p + 1) // 4
        self.zero = (0, 0)
        self.one = (1, 0)
        self.I = (0, 1)

    def is_zero(self, a):
        return a[0] == 0 and a[1] == 0

    def add(self, a, b):
        p = self.p
        return ((a[0] + b[0]) % p, (a[1] + b[1]) % p)

    def sub(self, a, b):
        p = self.p
        return ((a[0] - b[0]) % p, (a[1] - b[1]) % p)

    def neg(self, a):
        p = self.p
        return ((-a[0]) % p, (-a[1]) % p)

    def mul(self, a, b):
        p = self.p
        return ((a[0] * b[0] - a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p)

    def sqr(self, a):
        p = self.p
        return ((a[0] * a[0] - a[1] * a[1]) % p, (2 * a[0] * a[1]) % p)

    def mul_int(self, a, c):
        p = self.p
        return ((a[0] * c) % p, (a[1] * c) % p)

    def frob(self, a):
        return (a[0], (-a[1]) % self.p)

    def mul_phase(self, a, q):
        q &= 3
        if q == 0:
            return a
        if q == 1:
            return ((-a[1]) % self.p, a[0])
        if q == 2:
            return ((-a[0]) % self.p, (-a[1]) % self.p)
        return (a[1], (-a[0]) % self.p)

    def inv(self, a):
        p = self.p
        n = (a[0] * a[0] + a[1] * a[1]) % p
        iv = pow(n, -1, p)
        return ((a[0] * iv) % p, (-a[1] * iv) % p)

    def div(self, a, b):
        return self.mul(a, self.inv(b))

    def batch_inv(self, vals):
        n = len(vals)
        if n == 0:
            return []
        pref = [vals[0]]
        for k in range(1, n):
            pref.append(self.mul(pref[-1], vals[k]))
        inv_all = self.inv(pref[-1])
        out = [None] * n
        for k in range(n - 1, 0, -1):
            out[k] = self.mul(inv_all, pref[k - 1])
            inv_all = self.mul(inv_all, vals[k])
        out[0] = inv_all
        return out

    def fp_sqrt(self, x):
        p = self.p
        x %= p
        if x == 0:
            return 0
        r = pow(x, self.sqrt_exp, p)
        if (r * r) % p != x:
            return None
        # Canonical smaller root in [0, (p-1)/2] so Python & Rust agree bit-for-bit!
        return p - r if r > (p >> 1) else r

    def sqrt(self, a):
        p = self.p
        x, y = a
        if x == 0 and y == 0:
            return (0, 0)
        if y == 0:
            r = self.fp_sqrt(x)
            if r is not None:
                return (r, 0)
            r = self.fp_sqrt((-x) % p)
            return (0, r) if r is not None else None
        d = self.fp_sqrt((x * x + y * y) % p)
        if d is None:
            return None
        u = self.fp_sqrt(((x + d) * self.inv2) % p)
        if u is None:
            u = self.fp_sqrt(((x - d) * self.inv2) % p)
        if u is None:
            return None
        if u == 0:
            return (0, self.fp_sqrt((-x) % p))
        v = (y * pow((2 * u) % p, -1, p)) % p
        return (u, v)

    def wht8(self, v):
        a = list(v)
        for st in (1, 2, 4):
            for i in range(0, 8, 2 * st):
                for j in range(i, i + st):
                    u, w = a[j], a[j + st]
                    a[j] = self.add(u, w)
                    a[j + st] = self.sub(u, w)
        return a

    def wht16(self, v):
        a = list(v)
        for st in (1, 2, 4, 8):
            for i in range(0, 16, 2 * st):
                for j in range(i, i + st):
                    u, w = a[j], a[j + st]
                    a[j] = self.add(u, w)
                    a[j + st] = self.sub(u, w)
        return a


# ============================================================================
# 3. H_7 Equations, WHT-16 Step, and Exact Sp_6(Z)-Invariant Vertex Digest I(u)
# ============================================================================
def proj_eq8(F, a, b):
    idx = next((i for i in range(8) if not F.is_zero(b[i])), None)
    if idx is None or F.is_zero(a[idx]):
        return False
    return all(F.mul(a[k], b[idx]) == F.mul(b[k], a[idx]) for k in range(8))


def norm_proj8(F, v):
    idx = next((i for i in range(8) if not F.is_zero(v[i])), None)
    if idx is None:
        return list(v)
    inv = F.inv(v[idx])
    return [F.mul(x, inv) for x in v]


def eval_P012(F, u):
    pows = [[F.one] for _ in range(8)]
    for k in range(8):
        cur = F.one
        for _ in range(5):
            cur = F.mul(cur, u[k])
            pows[k].append(cur)

    def ev(comp):
        tot = F.zero
        for exs, c, _ in comp:
            pr = F.one
            for idx, e in exs:
                pr = F.mul(pr, pows[idx][e])
            tot = F.add(tot, F.mul_int(pr, c))
        return tot

    return ev(P0_C), ev(P1_C), ev(P2_C)


def check_4eq(F, u):
    v0, v1, v2 = eval_P012(F, u)
    if v0 != v1 or v1 != v2:
        return False
    hu = F.wht8(u)
    su = [hu[PERM_G[i]] for i in range(8)]
    w0, w1, w2 = eval_P012(F, su)
    return w0 == w1 and w1 == w2


def check_full10(F, u):
    if not check_4eq(F, u):
        return False
    for b_idx in (1, 2, 4):
        ph = PHASE_TABLE[b_idx]
        ht = F.wht8([F.mul_phase(u[a], ph[a]) for a in range(8)])
        st = [ht[PERM_G[i]] for i in range(8)]
        w0, w1, w2 = eval_P012(F, st)
        if w0 != w1 or w1 != w2:
            return False
    return True


def is_gamma_up_to_lin(F, u):
    for d in range(8):
        v = [F.neg(u[a]) if (bin(a & d).count("1") & 1) else u[a] for a in range(8)]
        if F.is_zero(v[0]):
            continue
        vn = norm_proj8(F, v)
        t = vn[1]
        t2 = F.sqr(t)
        t3 = F.mul(t2, t)
        if vn == [F.one, t, t2, t, t2, t3, t2, t]:
            return True
    return False


def count_zero_thetas(F, u):
    nz = 0
    for eps, epsp in EVEN_CHARS:
        e_int = eps[0] + 2 * eps[1] + 4 * eps[2]
        tot = F.zero
        for c_idx, c in enumerate(BITS3_F8):
            term = F.mul(u[c_idx], u[c_idx ^ e_int])
            if (c[0] * epsp[0] + c[1] * epsp[1] + c[2] * epsp[2]) & 1:
                tot = F.sub(tot, term)
            else:
                tot = F.add(tot, term)
        if F.is_zero(tot):
            nz += 1
    return nz


def vertex_digest_sp6(F, u):
    """Exact Sp_6(Z)-invariant canonical vertex digest I(u):
    Sorted projective multiset of the 36 even theta-null 8th powers {theta_e^8 / sum(theta_e^8)}."""
    th8 = []
    for eps, epsp in EVEN_CHARS:
        e_int = eps[0] + 2 * eps[1] + 4 * eps[2]
        tot = F.zero
        for c_idx, c in enumerate(BITS3_F8):
            term = F.mul(u[c_idx], u[c_idx ^ e_int])
            if (c[0] * epsp[0] + c[1] * epsp[1] + c[2] * epsp[2]) & 1:
                tot = F.sub(tot, term)
            else:
                tot = F.add(tot, term)
        t4 = F.sqr(tot)
        th8.append(F.sqr(t4))
    s1 = F.zero
    for v in th8:
        s1 = F.add(s1, v)
    if not F.is_zero(s1):
        inv_s = F.inv(s1)
        return (1, tuple(sorted(F.mul(v, inv_s) for v in th8)))
    s2 = F.zero
    for v in th8:
        s2 = F.add(s2, F.sqr(v))
    inv_s2 = F.inv(s2)
    return (2, tuple(sorted(F.mul(F.sqr(v), inv_s2) for v in th8)))


def step_h7_cands(F, u, b_idx, full_filter=False):
    ph = PHASE_TABLE[b_idx]
    u_til = [F.mul_phase(u[a], ph[a]) for a in range(8)]
    u_next_sq = F.wht8([F.sqr(x) for x in F.wht8(u_til)])
    lead = next(i for i in range(8) if not F.is_zero(u_next_sq[i]))
    inv_l = F.inv(u_next_sq[lead])
    r = [F.sqrt(F.mul(x, inv_l)) for x in u_next_sq]
    pows = [[F.one] for _ in range(8)]
    for k in range(8):
        cur = F.one
        for _ in range(5):
            cur = F.mul(cur, r[k])
            pows[k].append(cur)
    A0, A1, A2_ = [F.zero] * 16, [F.zero] * 16, [F.zero] * 16
    for comp, A in ((P0_C, A0), (P1_C, A1), (P2_C, A2_)):
        for exs, c, mask in comp:
            pr = F.one
            for idx, e in exs:
                pr = F.mul(pr, pows[idx][e])
            A[mask] = F.add(A[mask], F.mul_int(pr, c))
    V01 = F.wht16([F.sub(A0[k], A1[k]) for k in range(16)])
    V12 = F.wht16([F.sub(A1[k], A2_[k]) for k in range(16)])
    cands = []
    seen = set()
    for s in range(16):
        if F.is_zero(V01[s]) and F.is_zero(V12[s]):
            cand = list(r)
            if (s >> 0) & 1:
                cand[3] = F.neg(cand[3])
            if (s >> 1) & 1:
                cand[5] = F.neg(cand[5])
            if (s >> 2) & 1:
                cand[6] = F.neg(cand[6])
            if (s >> 3) & 1:
                cand[7] = F.neg(cand[7])
            kt = tuple(cand)
            if kt in seen:
                continue
            seen.add(kt)
            if (not full_filter) or check_full10(F, cand):
                cands.append(cand)
    return cands


# ============================================================================
# 4. E_0^3 Superspecial Threefold Engine & Balanced-Tree O_7^+-IdealToIsogeny
# ============================================================================
class E0Threefold:
    def __init__(self, p):
        self.p = p
        self.F = Fp2(p)
        F = self.F
        self.f = ((p + 1) & -(p + 1)).bit_length() - 1
        self.cof = (p + 1) >> self.f

        s2 = F.fp_sqrt(2)
        assert s2 is not None
        self.s2_fp2 = (s2, 0)
        self.ti = ((s2 - 1) % p, 0)
        t2 = F.sqr(self.ti)
        t3 = F.mul(t2, self.ti)
        self.u0 = [F.one, self.ti, t2, self.ti, t2, t3, t2, self.ti]
        assert check_4eq(F, self.u0)

        # Exact closed-form step-0 neighbors U1_EXACT[0..7] in Q(i, 2^{-1/4}) subset F_{p^2}!
        q2 = F.inv(self.s2_fp2)  # 2^{-1/2}
        q = F.sqrt(q2)           # 2^{-1/4} in F_{p^2}
        assert q is not None
        q3 = F.mul(q2, q)
        I = F.I
        z8 = F.mul(q2, F.add(F.one, I))
        one_p_I = F.add(F.one, I)
        one_m_I = F.sub(F.one, I)
        m1_p_I = F.add(F.neg(F.one), I)
        m1_m_I = F.sub(F.neg(F.one), I)
        self.u1_exact = {
            0: [F.one, q, q2, q, q2, q3, q2, q],
            1: [F.one, z8, I, z8, I, F.mul(I, z8), I, z8],
            2: [F.one, F.mul(q3, one_m_I), F.zero, q, F.zero, F.zero, F.mul(q3, one_m_I), q2],
            3: [F.one, F.one, F.zero, z8, F.zero, F.zero, F.mul(q3, one_p_I), F.mul(q, one_p_I)],
            4: [F.one, F.mul(I, q), F.zero, F.mul(I, q2), F.mul(q3, m1_p_I), F.zero, F.zero, F.mul(q3, one_p_I)],
            5: [F.one, F.mul(q2, m1_p_I), F.zero, F.mul(q, m1_p_I), F.mul(q3, m1_m_I), F.zero, F.zero, I],
            6: [F.one, F.mul(q, one_p_I), F.mul(q3, m1_p_I), I, F.zero, F.zero, F.zero, z8],
            7: [F.one, F.mul(I, q2), F.mul(q3, m1_m_I), F.mul(q3, m1_p_I), F.zero, F.zero, F.zero, F.mul(I, q)],
        }
        for b in range(8):
            ph = PHASE_TABLE[b]
            sq_exp = F.wht8([F.sqr(x) for x in F.wht8([F.mul_phase(self.u0[a], ph[a]) for a in range(8)])])
            assert proj_eq8(F, [F.sqr(x) for x in self.u1_exact[b]], sq_exp)
            assert check_full10(F, self.u1_exact[b])

        self.G1, self.G2 = self._find_basis()
        pts2_1d = [None, (F.zero, F.zero), (F.I, F.zero), (F.neg(F.I), F.zero)]
        self.e0_3_2tor = [
            (a, b, c) for a in pts2_1d for b in pts2_1d for c in pts2_1d if (a, b, c) != (None, None, None)
        ]

    # --- Elliptic curve arithmetic on E_0 : y^2 = x^3 + x ---
    def add(self, P, Q):
        F = self.F
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if y1 != y2 or F.is_zero(y1):
                return None
            lam = F.div(F.add(F.mul_int(F.sqr(x1), 3), F.one), F.mul_int(y1, 2))
        else:
            lam = F.div(F.sub(y2, y1), F.sub(x2, x1))
        x3 = F.sub(F.sub(F.sqr(lam), x1), x2)
        y3 = F.sub(F.mul(lam, F.sub(x1, x3)), y1)
        return (x3, y3)

    def neg(self, P):
        return None if P is None else (P[0], self.F.neg(P[1]))

    def dbl(self, P):
        return self.add(P, P)

    def mul(self, n, P):
        if n == 0 or P is None:
            return None
        if n < 0:
            return self.mul(-n, self.neg(P))
        R = None
        B = P
        while n > 0:
            if n & 1:
                R = self.add(R, B)
            B = self.dbl(B)
            n >>= 1
        return R

    def act_i(self, P):
        return None if P is None else (self.F.neg(P[0]), self.F.mul(self.F.I, P[1]))

    def act_pi(self, P):
        return None if P is None else (self.F.frob(P[0]), self.F.frob(P[1]))

    def _find_basis(self):
        F = self.F
        rng = random.Random(42)
        G1 = None
        while G1 is None:
            x = (rng.randrange(self.p), rng.randrange(self.p))
            y = F.sqrt(F.add(F.mul(F.sqr(x), x), x))
            if y is None:
                continue
            Q = self.mul(self.cof, (x, y))
            if self.mul(1 << (self.f - 1), Q) is not None:
                G1 = Q
        T1 = self.mul(1 << (self.f - 1), G1)
        G2 = None
        while G2 is None:
            x = (rng.randrange(self.p), rng.randrange(self.p))
            y = F.sqrt(F.add(F.mul(F.sqr(x), x), x))
            if y is None:
                continue
            Q = self.mul(self.cof, (x, y))
            T2 = self.mul(1 << (self.f - 1), Q)
            if T2 is not None and T2 != T1:
                G2 = Q
        return G1, G2

    def add3(self, A, B):
        return (self.add(A[0], B[0]), self.add(A[1], B[1]), self.add(A[2], B[2]))

    def sub3(self, A, B):
        return (self.add(A[0], self.neg(B[0])), self.add(A[1], self.neg(B[1])), self.add(A[2], self.neg(B[2])))

    def mul3(self, n, A):
        return (self.mul(n, A[0]), self.mul(n, A[1]), self.mul(n, A[2]))

    def phi3(self, A):
        # Exact symmetric Phi_7^orth = [[-1, 1, 0], [1, 0, 1], [0, 1, 0]] (2 EC adds!)
        return (self.add(self.neg(A[0]), A[1]), self.add(A[0], A[2]), A[1])

    def act_o0_half_on_pt(self, v2x, H3, mod_ord=None):
        """Evaluate q(2*H3) = (2*q)(H3) where v2x = 2*q in 2*O_0 and H3 in E_0[2^{e+1}]^3."""
        if mod_ord is not None:
            v2x = tuple(x % mod_ord for x in v2x)
        H_p = self.phi3(H3)
        H_p2 = self.phi3(H_p)
        pts = (H3, H_p, H_p2)

        def eval_o7(t3):
            acc = (None, None, None)
            if t3[0]:
                acc = self.add3(acc, self.mul3(t3[0], pts[0]))
            if t3[1]:
                acc = self.add3(acc, self.mul3(t3[1], pts[1]))
            if t3[2]:
                acc = self.add3(acc, self.mul3(t3[2], pts[2]))
            return acc

        pa = eval_o7(v2x[0:3])
        pb = tuple(self.act_i(x) for x in eval_o7(v2x[3:6]))
        pc = tuple(self.act_pi(x) for x in eval_o7(v2x[6:9]))
        pd = tuple(self.act_i(self.act_pi(x)) for x in eval_o7(v2x[9:12]))
        return self.add3(self.add3(pa, pb), self.add3(pc, pd))

    def theta_1d(self, P):
        F = self.F
        if P is None:
            return (F.one, self.ti)
        x = P[0]
        return (F.add(x, F.mul(F.I, self.ti)), F.sub(F.mul(self.ti, x), F.I))

    def theta_h7(self, P3):
        F = self.F
        t1 = [self.theta_1d(P3[k]) for k in range(3)]
        return [F.mul(F.mul(t1[0][ua[0]], t1[1][ua[1]]), t1[2][ua[2]]) for ua in UCHOL_MOD2_BITS]

    def find_kernel_gen(self, H_I, e):
        """Find exact order-2^e kernel generator T3 in A_0[H_I] subset E_0[2^e]^3."""
        assert e + 1 <= self.f, f"Need e+1 <= v_2(p+1)={self.f}, got e={e}"
        sh = self.f - (e + 1)
        h1 = self.mul(1 << sh, self.G1)
        h2 = self.mul(1 << sh, self.G2)
        mod_ord = 1 << (e + 1)

        rng = random.Random(101)
        vecs_2x = [klpt.o0_to_2x(r) for r in H_I]
        alpha_2x = None
        for trial in range(500):
            if trial < 12:
                v = vecs_2x[trial]
            else:
                cs = [rng.randint(-1, 1) for _ in range(12)]
                v = tuple(sum(cs[r] * vecs_2x[r][c] for r in range(12)) for c in range(12))
            nrd = klpt.q_nrd_2x(v, self.p)
            if all(x % (1 << e) == 0 for x in nrd):
                if (klpt.o7_norm((nrd[0] >> e, nrd[1] >> e, nrd[2] >> e)) & 1) == 1:
                    alpha_2x = v
                    break
        assert alpha_2x is not None, "Failed to find odd-cofactor generator in H_I!"
        bar_a = klpt.q_conj_2x(alpha_2x)
        for H_seed in ((h1, None, None), (h2, None, None), (self.add(h1, h2), None, None)):
            T3 = self.act_o0_half_on_pt(bar_a, H_seed, mod_ord=mod_ord)
            Q2 = self.mul3(1 << (e - 1), T3)
            if Q2 != (None, None, None):
                assert self.mul3(2, Q2) == (None, None, None)
                return T3
        raise RuntimeError("No order-2^e kernel generator found!")

    def ideal_to_isogeny_h7(self, H_I, e, verify_all_steps=True):
        """
        Translate ANY primitive left O_0-ideal H_I of norm 2^e (e <= f - 1) directly from
        A_0 = E_0^3 into H_7 subset P^7(F_{p^2}) using O(e log e) balanced-tree LR doubling
        + WHT-16 step_h7 + 8-mul point pushforward!
        Returns dict with final u_end, branches, used_S, timings, and step stats.
        """
        t_start = time.perf_counter()
        F = self.F
        T3 = self.find_kernel_gen(H_I, e)
        t_ker_ms = (time.perf_counter() - t_start) * 1000.0

        def identify_branch_or_none(u_cur, vQ):
            for b in range(8):
                ph = PHASE_TABLE[b]
                y0 = F.wht8([F.sqr(x) for x in F.wht8([F.mul_phase(u_cur[a], ph[a]) for a in range(8)])])
                yQ = F.wht8([F.sqr(x) for x in F.wht8([F.mul_phase(vQ[a], ph[a]) for a in range(8)])])
                if proj_eq8(F, yQ, y0):
                    return b
            if proj_eq8(F, [F.sqr(x) for x in vQ], [F.sqr(x) for x in u_cur]):
                return "inf"
            return None

        def build_push_next(push_prev, b, u_next, step_num):
            zeros_next = [a for a in range(8) if F.is_zero(u_next[a])]
            nz_next = [a for a in range(8) if not F.is_zero(u_next[a])]
            ph = PHASE_TABLE[b]
            inv_u_nz = {a: F.inv(u_next[a]) for a in nz_next}
            aux_for_z = {}
            if zeros_next and step_num + 1 < e:
                # Use the 7 nonzero points of the NEXT O_7^+-kernel <tA, Phi(tA), Phi^2(tA)> on A_{step_num+1}:
                # All 7 MUST map to the EXACT SAME next branch b_next in 0..7 AND be F_2-linear in (m, n),
                # uniquely resolving all 3 bits of n with ZERO sign ambiguity!
                sh_t = e - (step_num + 2)
                tA = self.mul3(1 << sh_t, T3)
                tB = self.phi3(tA)
                tC = self.phi3(tB)
                ker7 = []
                for mask in range(1, 8):
                    pt = (None, None, None)
                    if mask & 1:
                        pt = self.add3(pt, tA)
                    if mask & 2:
                        pt = self.add3(pt, tB)
                    if mask & 4:
                        pt = self.add3(pt, tC)
                    ker7.append((mask, pt))

                # For each R in ker7, find all (m, n, b_next) matching YR and branch b_next
                opts_by_b = {bn: {} for bn in range(8)}
                for mask, R in ker7:
                    vR = push_prev(R)
                    YR = F.wht8([F.sqr(x) for x in F.wht8([F.mul_phase(vR[a], ph[a]) for a in range(8)])])
                    for m in range(1, 8):
                        for n in range(8):
                            vec = [
                                F.neg(F.mul(u_next[a], u_next[a ^ m]))
                                if (bin(a & n).count("1") & 1)
                                else F.mul(u_next[a], u_next[a ^ m])
                                for a in range(8)
                            ]
                            if any(not F.is_zero(x) for x in vec) and proj_eq8(F, YR, vec):
                                vR_next = [
                                    F.neg(u_next[a ^ m]) if (bin(a & n).count("1") & 1) else u_next[a ^ m]
                                    for a in range(8)
                                ]
                                bn = identify_branch_or_none(u_next, vR_next)
                                if isinstance(bn, int):
                                    opts_by_b[bn].setdefault(mask, []).append((m, n, R, vR_next))

                # Find the unique next branch bn consistent across ALL 7 kernel points with F_2-additive (m, n)!
                chosen_map = None
                for bn in range(8):
                    if len(opts_by_b[bn]) != 7:
                        continue
                    # Pick F_2-linear assignment on basis masks 1, 2, 4 matching all 7 masks!
                    found_lin = None
                    for o1 in opts_by_b[bn][1]:
                        for o2 in opts_by_b[bn][2]:
                            for o4 in opts_by_b[bn][4]:
                                m1, n1 = o1[0], o1[1]
                                m2, n2 = o2[0], o2[1]
                                m4, n4 = o4[0], o4[1]
                                ok_lin = True
                                full = {1: o1, 2: o2, 4: o4}
                                for mk in (3, 5, 6, 7):
                                    mm = (m1 if mk & 1 else 0) ^ (m2 if mk & 2 else 0) ^ (m4 if mk & 4 else 0)
                                    nn = (n1 if mk & 1 else 0) ^ (n2 if mk & 2 else 0) ^ (n4 if mk & 4 else 0)
                                    hit = next((o for o in opts_by_b[bn][mk] if o[0] == mm and o[1] == nn), None)
                                    if hit is None:
                                        ok_lin = False
                                        break
                                    full[mk] = hit
                                if ok_lin:
                                    found_lin = full
                                    break
                            if found_lin is not None:
                                break
                        if found_lin is not None:
                            break
                    if found_lin is not None:
                        chosen_map = found_lin
                        break

                if chosen_map is None:
                    return None
                for z in zeros_next:
                    for mk, (m, n, R, vR_next) in chosen_map.items():
                        if (z ^ m) not in zeros_next and any(not F.is_zero(vR_next[i0]) for i0 in nz_next):
                            aux_for_z[z] = (R, vR_next)
                            break
                    if z not in aux_for_z:
                        return None
            cache = {}

            def push_next(P3):
                if P3 in cache:
                    return cache[P3]
                vp = push_prev(P3)
                yp = F.wht8([F.sqr(x) for x in F.wht8([F.mul_phase(vp[a], ph[a]) for a in range(8)])])
                res = [None] * 8
                for a in nz_next:
                    res[a] = F.mul(yp[a], inv_u_nz[a])
                for z in zeros_next:
                    R, vR_next = aux_for_z[z]
                    v_plus = push_prev(self.add3(P3, R))
                    v_minus = push_prev(self.sub3(P3, R))
                    hp = F.wht8([F.mul_phase(v_plus[a], ph[a]) for a in range(8)])
                    hm = F.wht8([F.mul_phase(v_minus[a], ph[a]) for a in range(8)])
                    H_pm = F.wht8([F.mul(hp[a], hm[a]) for a in range(8)])
                    i0 = next(i for i in nz_next if not F.is_zero(res[i]) and not F.is_zero(vR_next[i]))
                    mu = F.div(H_pm[i0], F.mul(res[i0], vR_next[i0]))
                    res[z] = F.div(H_pm[z], F.mul(mu, vR_next[z]))
                res = norm_proj8(F, res)
                cache[P3] = res
                return res

            return push_next

        push_cur = self.theta_h7
        u_cur = list(self.u0)
        b0_check = identify_branch_or_none(u_cur, push_cur(self.mul3(1 << (e - 1), T3)))
        assert b0_check is not None
        used_S = False
        if b0_check == "inf":
            used_S = True
            prev_push = push_cur

            def push_S(P3, _pp=prev_push):
                hv = F.wht8(_pp(P3))
                return [hv[PERM_G[i]] for i in range(8)]

            push_cur = push_S
            u_cur = norm_proj8(F, push_cur((None, None, None)))
            assert check_4eq(F, u_cur)

        branches = []
        step_idx = 0
        steps_4eq_passed = 0

        # Phase A: Early gluing steps on/exiting E_0^3 until generic smooth plane quartic (0 zeros in u & H8(u^2))!
        vT_entry = None
        while step_idx < e:
            Q_cur = self.mul3(1 << (e - 1 - step_idx), T3)
            b = identify_branch_or_none(u_cur, push_cur(Q_cur))
            assert b is not None and b != "inf", f"Branch failed at early step {step_idx}: {b}"
            branches.append(b)
            if step_idx == 0:
                u_next = self.u1_exact[b]
                push_next = build_push_next(push_cur, b, u_next, step_idx)
                assert push_next is not None
            else:
                cands = step_h7_cands(F, u_cur, b, full_filter=True)
                picked = None
                for uc in cands:
                    if len(cands) > 1 and count_zero_thetas(F, u_cur) == 9 and b in (0, 1):
                        if not is_gamma_up_to_lin(F, uc):
                            continue
                    pn = build_push_next(push_cur, b, uc, step_idx)
                    if pn is None:
                        continue
                    if step_idx + 1 < e:
                        bn = identify_branch_or_none(uc, pn(self.mul3(1 << (e - 2 - step_idx), T3)))
                        if bn is None or bn == "inf":
                            continue
                        if not step_h7_cands(F, uc, bn, full_filter=True):
                            continue
                    picked = (uc, pn)
                    break
                assert picked is not None, f"No valid u_next at early step {step_idx}!"
                u_next, push_next = picked

            if verify_all_steps:
                assert check_4eq(F, u_next)
                steps_4eq_passed += 1

            zeros_next = [a for a in range(8) if F.is_zero(u_next[a])]
            if len(zeros_next) == 0 and count_zero_thetas(F, u_next) == 0:
                if all(not F.is_zero(x) for x in F.wht8([F.sqr(v) for v in u_next])):
                    vT_entry = push_next(T3)
                    u_cur = u_next
                    step_idx += 1
                    break
            push_cur = push_next
            u_cur = u_next
            step_idx += 1

        early_steps = step_idx
        u_entry = list(u_cur)
        t_early_ms = (time.perf_counter() - t_start) * 1000.0 - t_ker_ms

        # Phase B: O(e log e) Balanced-Tree Pure P^7(F_{p^2}) Generic Loop!
        def lr_double(inv_u, inv_y0, vP):
            yz = F.wht8([F.sqr(x) for x in vP])
            hw = F.wht8([F.mul(F.sqr(yz[a]), inv_y0[a]) for a in range(8)])
            return [F.mul(hw[a], inv_u[a]) for a in range(8)]

        rem = e - step_idx
        if rem > 0:
            # Stack of (v_pt, ord_exp) where v_pt has exact order 2^{ord_exp}!
            stack = [(vT_entry, rem)]
            while step_idx < e:
                # Batch-invert u_cur and H_8(u_cur^2) together (16 elements -> 1 single F_{p^2} inversion!)
                y0_dbl = F.wht8([F.sqr(x) for x in u_cur])
                inv16 = F.batch_inv(u_cur + y0_dbl)
                inv_u = inv16[:8]
                inv_y0 = inv16[8:]

                # Balanced-tree doubling down to order 2 (ord_exp == 1)!
                while stack[-1][1] > 1:
                    pt, k_ord = stack[-1]
                    split = k_ord >> 1
                    cur_pt = pt
                    for _ in range(split):
                        cur_pt = lr_double(inv_u, inv_y0, cur_pt)
                    cur_pt = norm_proj8(F, cur_pt)
                    stack.append((cur_pt, k_ord - split))

                vQ, k_top = stack.pop()
                assert k_top == 1
                b = identify_branch_or_none(u_cur, vQ)
                assert b is not None and b != "inf", f"Branch failed at generic step {step_idx}!"
                branches.append(b)

                cands = step_h7_cands(F, u_cur, b, full_filter=False)
                assert len(cands) == 1, f"Expected unique WHT-16 candidate at step {step_idx}, got {len(cands)}!"
                u_next = cands[0]
                if verify_all_steps:
                    assert check_4eq(F, u_next)
                    steps_4eq_passed += 1

                # Push all remaining stack points through phi_b using 1 batch inversion of u_next!
                if stack:
                    ph = PHASE_TABLE[b]
                    inv_un = F.batch_inv(u_next)
                    new_stack = []
                    for pt, k_ord in stack:
                        yP = F.wht8([F.sqr(x) for x in F.wht8([F.mul_phase(pt[a], ph[a]) for a in range(8)])])
                        p_next = norm_proj8(F, [F.mul(yP[a], inv_un[a]) for a in range(8)])
                        new_stack.append((p_next, k_ord - 1))
                    stack = new_stack

                u_cur = u_next
                step_idx += 1

        t_total_ms = (time.perf_counter() - t_start) * 1000.0
        # Cross-verify that running Track F's pure WHT-16 walk from u_entry along branches[early_steps:]
        # reproduces u_cur BIT-FOR-BIT!
        u_replay = list(u_entry)
        for b in branches[early_steps:]:
            c_rep = step_h7_cands(F, u_replay, b, full_filter=False)
            assert len(c_rep) == 1
            u_replay = c_rep[0]
        assert u_replay == u_cur, "WHT-16 replay mismatch!"

        return {
            "u_end": u_cur,
            "u_entry": u_entry,
            "vT_entry": vT_entry,
            "branches": branches,
            "used_S": used_S,
            "early_steps": early_steps,
            "steps_4eq_passed": steps_4eq_passed,
            "zero_thetas_end": count_zero_thetas(F, u_cur),
            "digest": vertex_digest_sp6(F, u_cur),
            "timings_ms": {
                "kernel_ms": round(t_ker_ms, 2),
                "early_gluing_ms": round(t_early_ms, 2),
                "generic_tree_ms": round(t_total_ms - t_ker_ms - t_early_ms, 2),
                "total_ms": round(t_total_ms, 2),
            },
        }


# ============================================================================
# 5. Half-Integer Norm-2^{2e} Equivalence Collision Constructor (Diverges at Step 0!)
# ============================================================================
def sample_half_int_collision_pair(p, e, rng, max_trials=50000):
    """
    Find primitive half-integer gamma = (a + b*i + c*j + d*k)/2 in O_0 with:
      - N_red(gamma) = 2^{2e} in O_7^+ EXACTLY (i.e. a^2 + b^2 + p*(c^2 + d^2) = 2^{2e+2}),
      - c, d non-trivial mod 2 so I_1 = (2^e, gamma) and I_2 = (2^e, bar(gamma)) are
        strictly equivalent left O_0-ideals (I_2 = I_1 * bar(gamma) / 2^e) THAT DIVERGE AT STEP 0
        (into smooth plane quartics immediately, NOT stuck on b_0 = 1)!
    """
    M4 = (1 << (2 * e + 2), 0, 0)
    shift = max(0, (2 * e + 2) - 400)
    if shift:
        scale = float(1 << shift)
        s_val = ((1 << (2 * e + 2)) / scale) / (p / scale)
    else:
        s_val = float(1 << (2 * e + 2)) / float(p)
    assert s_val > 8.0, f"2^{2*e+2}/p too small ({s_val:.2f}) for collision sampling!"
    rad = min(math.sqrt(0.40 * s_val), float(1 << 40))

    def sample_o7_box():
        v0 = rng.uniform(-rad, rad)
        v1 = rng.uniform(-rad, rad)
        v2 = rng.uniform(-rad, rad)
        c0 = int(round(klpt._M_STD_INV[0][0] * v0 + klpt._M_STD_INV[0][1] * v1 + klpt._M_STD_INV[0][2] * v2))
        c1 = int(round(klpt._M_STD_INV[1][0] * v0 + klpt._M_STD_INV[1][1] * v1 + klpt._M_STD_INV[1][2] * v2))
        c2 = int(round(klpt._M_STD_INV[2][0] * v0 + klpt._M_STD_INV[2][1] * v1 + klpt._M_STD_INV[2][2] * v2))
        return (c0, c1, c2)

    for _ in range(max_trials):
        c = sample_o7_box()
        d = sample_o7_box()
        # Force non-scalar odd parity on (c, d) so gamma is genuine half-integer in O_0 \ Z[a][1,i,j,k]
        # and I_1 != I_2 at step 0!
        if (c[1] & 1) == 0:
            c = (c[0], c[1] ^ 1, c[2])
        if ((c[0] + d[0]) & 1) == 0 and ((c[1] + d[1]) & 1) == 0 and ((c[2] + d[2]) & 1) == 0:
            d = (d[0] ^ 1, d[1], d[2])
        cd = klpt.o7_add(klpt.o7_mul(c, c), klpt.o7_mul(d, d))
        R = klpt.o7_sub(M4, klpt.o7_scale(p, cd))
        if not klpt.o7_is_tot_pos(R):
            continue
        sol = klpt.solve_sum_two_squares_o7_try(R)
        if sol is None:
            continue
        a, b = sol
        for aa, bb in ((a, b), (b, a)):
            v2x = aa + bb + c + d
            u_o0 = klpt.x2_to_o0(v2x)
            if u_o0 is None or not any(x & 1 for x in u_o0):
                continue
            assert klpt.q_nrd_2x(v2x, p) == (1 << (2 * e), 0, 0)
            I1 = klpt.make_left_ideal_o0((1 << e, 0, 0), v2x, p)
            I2 = klpt.make_left_ideal_o0((1 << e, 0, 0), klpt.q_conj_2x(v2x), p)
            if (
                klpt.hnf_index_12(I1) == (1 << (6 * e))
                and klpt.hnf_index_12(I2) == (1 << (6 * e))
                and klpt.ideal_is_primitive_2(I1)
                and klpt.ideal_is_primitive_2(I2)
                and I1 != I2
            ):
                # Require I1 and I2 to differ ALREADY modulo 2 (diverge at step 0!)
                I1_mod2 = klpt.make_left_ideal_o0((2, 0, 0), v2x, p)
                I2_mod2 = klpt.make_left_ideal_o0((2, 0, 0), klpt.q_conj_2x(v2x), p)
                if I1_mod2 == I2_mod2:
                    continue
                assert klpt.left_ideal_mul_right_elt(I1, klpt.q_conj_2x(v2x), (1 << e, 0, 0), p) == I2
                return v2x, I1, I2
    raise RuntimeError("Failed to find half-integer collision pair!")


# ============================================================================
# 6. Main Verification Suite (60-Digit Bridge + Small Controls + 88-Bit Split/Inert Collisions!)
# ============================================================================
def verify_cholesky_and_60digit_bridge():
    print("=" * 90)
    print("PHASE 1: EXACT UNIMODULAR CHOLESKY RM BRIDGE & 60-DIGIT THETA VERIFICATION")
    print("=" * 90)
    assert round(np.linalg.det(U_CHOL)) == 1
    assert np.array_equal(U_CHOL @ U_CHOL_INV, np.eye(3, dtype=int))
    assert np.array_equal(U_CHOL.T @ U_CHOL, G_GRAM)
    assert np.array_equal(PHI7_ORTH, PHI7_ORTH.T), "Phi_7^orth must be Rosati-symmetric!"
    I3 = np.eye(3, dtype=int)
    assert np.array_equal(PHI7_ORTH @ PHI7_ORTH @ PHI7_ORTH + PHI7_ORTH @ PHI7_ORTH - 2 * PHI7_ORTH - I3, np.zeros((3, 3), dtype=int))
    print(f"  U_chol = {U_CHOL.tolist()} (det = +1, U_chol^T * U_chol == G)")
    print(f"  Phi_7^orth = U_chol * A_alpha * U_chol^{{-1}} = {PHI7_ORTH.tolist()} in Sym_3(Z)!")
    print("  Verified: (Phi_7^orth)^T == Phi_7^orth AND (Phi_7^orth)^3 + (Phi_7^orth)^2 - 2*Phi_7^orth - I_3 == 0!")

    mp.mp.dps = 60
    tau_i = h7.tau_from_z_mp([mp.mpc(0, 1)] * 3)
    u_i = h7.eval_u8_mp(tau_i)
    ti = mp.sqrt(2) - 1
    gam_ti = [mp.mpf(1), ti, ti**2, ti, ti**2, ti**3, ti**2, ti]
    err_60 = max(abs(u_i[k] / u_i[0] - gam_ti[k]) for k in range(8))
    print(f"  60-digit |u(E_0^3)/u_0 - gamma(sqrt(2)-1)| = {mp.nstr(err_60, 6)}")
    assert err_60 < mp.mpf("1e-58")


def run_collision_suite(label, p, e_list, export_vec_path=None):
    print("\n" + "=" * 90)
    print(f"PHASE COLLISION: {label} ({p.bit_length()}-bit, v_2(p+1)={((p+1)&-(p+1)).bit_length()-1}, p%8={p%8}, p%7={p%7})")
    print("=" * 90)
    assert klpt.is_probable_prime(p) and p % 8 == 7
    E3 = E0Threefold(p)
    rng = random.Random(20261212 + (p & 0xFFFF))

    exported = None
    for e in e_list:
        t0 = time.perf_counter()
        v2x, I1, I2 = sample_half_int_collision_pair(p, e, rng)
        t_sample_ms = (time.perf_counter() - t0) * 1000.0
        r1 = E3.ideal_to_isogeny_h7(I1, e, verify_all_steps=True)
        r2 = E3.ideal_to_isogeny_h7(I2, e, verify_all_steps=True)
        assert r1["digest"] == r2["digest"], f"COLLISION FAILED for {label} e={e}!"
        # Also verify non-collision against a random unrelated ideal of norm 2^e!
        H_rand, _ = klpt.random_primitive_2power_ideal_o7(e, p, rng)
        r_rand = E3.ideal_to_isogeny_h7(H_rand, e, verify_all_steps=False)
        assert r_rand["digest"] != r1["digest"], "Unexpected collision with unrelated ideal!"

        diverge_step = next(
            (i for i in range(e) if r1["branches"][i] != r2["branches"][i]),
            0 if r1["used_S"] != r2["used_S"] else e,
        )
        print(f"  [e={e:2d} ({3*e:3d} bits)] sample={t_sample_ms:6.1f} ms | "
              f"Path1={r1['timings_ms']['total_ms']:6.1f} ms (S={int(r1['used_S'])}, b0..3={r1['branches'][:4]}, zt={r1['zero_thetas_end']}, 4eq={r1['steps_4eq_passed']}/{e}) | "
              f"Path2={r2['timings_ms']['total_ms']:6.1f} ms (S={int(r2['used_S'])}, b0..3={r2['branches'][:4]}, zt={r2['zero_thetas_end']}, 4eq={r2['steps_4eq_passed']}/{e})")
        print(f"    -> Diverged at step {diverge_step} | EXACT Sp_6(Z) theta_e^8 DIGEST COLLISION: TRUE (vs random ideal: FALSE)!!")

        if export_vec_path is not None and e == max(e_list):
            exported = {
                "label": label,
                "p_dec": str(p),
                "p_bits": p.bit_length(),
                "v2_p": E3.f,
                "e": e,
                "path1": {
                    "early_steps": r1["early_steps"],
                    "u_entry": [[str(x[0]), str(x[1])] for x in r1["u_entry"]],
                    "vT_entry": [[str(x[0]), str(x[1])] for x in r1["vT_entry"]],
                    "branches": r1["branches"],
                    "u_end": [[str(x[0]), str(x[1])] for x in r1["u_end"]],
                },
                "path2": {
                    "early_steps": r2["early_steps"],
                    "u_entry": [[str(x[0]), str(x[1])] for x in r2["u_entry"]],
                    "vT_entry": [[str(x[0]), str(x[1])] for x in r2["vT_entry"]],
                    "branches": r2["branches"],
                    "u_end": [[str(x[0]), str(x[1])] for x in r2["u_end"]],
                },
            }

    if export_vec_path is not None and exported is not None:
        with open(export_vec_path, "w") as fh:
            json.dump(exported, fh, indent=2)
        print(f"  [Export] Saved verified 88-bit Rust cross-check vectors to {export_vec_path}")


if __name__ == "__main__":
    verify_cholesky_and_60digit_bridge()
    out_dir = os.path.dirname(os.path.abspath(__file__))
    run_collision_suite("SMALL_INERT_p31", 31, [3])
    run_collision_suite("SMALL_INERT_p383", 383, [6])
    run_collision_suite(
        "P88_SMOOTH_SPLIT (91*2^81 - 1, p==6 mod 7)",
        P88_SMOOTH_SPLIT,
        [52, 64, 70],
        export_vec_path=os.path.join(out_dir, "o7_bridge_vectors.json"),
    )
    run_collision_suite(
        "P88_SMOOTH_INERT (81*2^81 - 1, p==3 mod 7)",
        P88_SMOOTH_INERT,
        [52, 64],
    )
    print("\n" + "=" * 90)
    print("ALL O_7^+-IdealToIsogeny GENUS-3 COLLISIONS (UP TO 88-BIT, 70 STEPS = 210 BITS) 100% VERIFIED!")
    print("=" * 90)
