#!/usr/bin/env python3
"""
kani6d_o7_engine.py
Track U (Part 1, PQC v5): First-Ever 6D-Kani (P^{63}, WHT-64) Engine and
Generalized Brahmagupta-O_7^+-Qlapoti Solver for Genus 3 (H_7).

Mathematical Components:
  1. Generalized Brahmagupta-O_7^+ Qlapoti Solver:
     Given ANY left O_0-ideal H_K of O_7^+-norm nu_K, solves:
       n_1 + n_2 = 2^e  in O_7^+  (n_1, n_2 tot. pos., N(n_1) odd)
     via 12D integer LLL, O_7^+ unit rebalancing (Zero-Unit-Obstruction),
     Z^6 HNF + 6D LLL mod nu, O_7^+[i]-Cornacchia (Voronoi GCD + 6D LLL fallback),
     and Brahmagupta multipliers M = m_1^2 + m_2^2 in {2, 5, 8, 9, 10, 13, 17, 25, 26, 29, 37, 41, 50}.
  2. Exact Full-Order O_0 Action on E_0^3(F_{p^2})[2^f] (using F_{p^4} half-point
     precomputation R_r = ((i+pi)/2)(G_r) once at startup; ZERO F_{p^4} in runtime!).
  3. Exact Algebraic Sp_{12}(F_2) Weil Representation & Bruhat Decomposition in P^{63}:
     Zero-search greedy partial-Hadamard + L*A*U decomposition for arbitrary M in Sp_{12}(F_2).
  4. 6D Level-2 Theta Isogeny in P^{63} (WHT-64):
     - Step 0: Sp_{12}(F_2) gluing transform on product E_0^3 x E_0^3 -> P^{63}
     - Step 1: Gluing step with vanishing dual theta nulls resolved via 6D Riemann addition
     - Steps 2..e: Balanced-tree generic steps with 6-sqrt + 1-inv-per-step algebraic
       propagation + 91-var F_2 linear solve
     - Product Splitting: WHT-64 evaluation of all 2,080 even theta nulls -> exact
       784 vanishing odd-odd nulls -> WHT-4096 336-vs-144 dichotomy -> (u_{C1}, u_{C2}) in P^7 x P^7!
"""
from fractions import Fraction
import math
import random
import sys
import time

sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_f_genus3_theta_eqs")
sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_g_cubic_klpt_and_hybrid")
sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v4/track_o_genus3_e2e_and_pq_web3")

import o7_klpt_crypto as klpt
import o7_ideal_to_isogeny as o7i

_A0_EMB, _A1_EMB, _A2_EMB = klpt.ALPHA_EMB
_A0_EMB2, _A1_EMB2, _A2_EMB2 = _A0_EMB * _A0_EMB, _A1_EMB * _A1_EMB, _A2_EMB * _A2_EMB

# ============================================================================
# 0. Certified Smooth Primes for Genus-3 6D-Kani & Humbert7Sign-2D
# ============================================================================
P13_SPLIT  = (1 << 13) - 1           # 8191: c=1, v2=13, p%8=7, p%7=1 (SPLIT)
P15_INERT  = 5 * (1 << 12) - 1       # 20479: c=5, v2=12, p%8=7, p%7=4 (INERT)
P127_C1    = (1 << 127) - 1          # 127b: c=1, v2=127, p%8=7, p%7=1 (SPLIT), [u64; 2]
P130_C11   = 11 * (1 << 126) - 1     # 130b: c=11, v2=126, p%8=7, p%7=3 (INERT), [u64; 3]
P132_C63   = 63 * (1 << 126) - 1     # 132b: c=63, v2=126, p%8=7, p%7=6 (SPLIT), [u64; 3]
P192_C69   = 69 * (1 << 185) - 1     # 192b: c=69, v2=185, p%8=7, p%7=2 (INERT), p%9=2, [u64; 3]
P194_C19   = 19 * (1 << 189) - 1     # 194b: c=19, v2=189, p%8=7, p%7=4 (INERT), p%9=7, [u64; 4]
P194_C39   = 39 * (1 << 188) - 1     # 194b: c=39, v2=188, p%8=7, p%7=1 (SPLIT), p%9=2, [u64; 4]


# ============================================================================
# 1. Generalized Brahmagupta-O_7^+ Qlapoti Solver (n_1 + n_2 = 2^e in O_7^+)
# ============================================================================
BRAHMA_Z_REPS = {
    2:  [(1, 1)],
    5:  [(2, 1)],
    8:  [(2, 2)],
    9:  [(3, 0)],
    10: [(3, 1)],
    13: [(3, 2)],
    17: [(4, 1)],
    25: [(4, 3), (5, 0)],
    26: [(5, 1)],
    29: [(5, 2)],
    34: [(5, 3)],
    37: [(6, 1)],
    41: [(5, 4)],
    50: [(5, 5), (7, 1)],
    53: [(7, 2)],
    65: [(8, 1), (7, 4)],
    85: [(9, 2), (7, 6)],
    100: [(8, 6)],
}


def _o7_tr_dot(x, y):
    return (3 * x[0] * y[0]
            - x[0] * y[1] - x[1] * y[0]
            + 5 * x[0] * y[2] + 5 * x[2] * y[0]
            + 5 * x[1] * y[1]
            - 4 * x[1] * y[2] - 4 * x[2] * y[1]
            + 13 * x[2] * y[2])


def _hnf_z6_and_solve(a_a, b_a, rhs, nu):
    """
    Exact integer Z^6 solver for the linear congruence in O_7^+:
      a_a * s + b_a * t + nu * q = rhs   (s, t, q in O_7^+ ~= Z^3)
    Constructs the exact 3x9 system over Z, runs integer column/Hermite
    reduction to obtain a particular solution (s0, t0) and a Z^6 basis H6
    of the kernel lattice {(s, t) : a_a*s + b_a*t in (nu)}.
    Returns (part_6, H6_rows) or None if unsolvable!
    """
    # Multiplication matrix in O_7^+: x * (c0, c1, c2) -> 3x3 integer matrix M(x)
    def mul_mat(x):
        e0 = klpt.o7_mul(x, (1, 0, 0))
        e1 = klpt.o7_mul(x, (0, 1, 0))
        e2 = klpt.o7_mul(x, (0, 0, 1))
        return [[e0[r], e1[r], e2[r]] for r in range(3)]

    Ma = mul_mat(a_a)
    Mb = mul_mat(b_a)
    Mnu = mul_mat(nu)
    # Build 3x9 matrix A = [Ma | Mb | Mnu], and track unimodular column transform U (9x9)
    # Only keep rows of U^T: let's do standard extended-GCD column operations on A (3x9)
    # while applying same column operations to U (9x9, initially I_9).
    A = [Ma[r] + Mb[r] + Mnu[r] for r in range(3)]
    U = [[1 if i == j else 0 for j in range(9)] for i in range(9)]  # columns are generators in Z^9

    def col_swap(j1, j2):
        if j1 == j2:
            return
        for r in range(3):
            A[r][j1], A[r][j2] = A[r][j2], A[r][j1]
        for r in range(9):
            U[r][j1], U[r][j2] = U[r][j2], U[r][j1]

    def col_neg(j):
        for r in range(3):
            A[r][j] = -A[r][j]
        for r in range(9):
            U[r][j] = -U[r][j]

    def col_add(dst, src, q):
        # col[dst] -= q * col[src]
        for r in range(3):
            A[r][dst] -= q * A[r][src]
        for r in range(9):
            U[r][dst] -= q * U[r][src]

    for r in range(3):
        while True:
            nz = [(abs(A[r][c]), c) for c in range(r, 9) if A[r][c] != 0]
            if not nz:
                return None
            _, min_c = min(nz)
            col_swap(r, min_c)
            if A[r][r] < 0:
                col_neg(r)
            piv = A[r][r]
            done = True
            for c in range(r + 1, 9):
                if A[r][c] != 0:
                    q = A[r][c] // piv
                    col_add(c, r, q)
                    if A[r][c] != 0:
                        done = False
            if done:
                break

    # Solve lower-triangular 3x3 system A[:, 0:3] * y = rhs
    y = [0, 0, 0]
    for r in range(3):
        rem = rhs[r] - sum(A[r][c] * y[c] for c in range(r))
        if rem % A[r][r] != 0:
            return None
        y[r] = rem // A[r][r]

    part9 = [sum(U[i][c] * y[c] for c in range(3)) for i in range(9)]
    part6 = tuple(part9[:6])
    # Kernel basis columns in Z^6 are U[0:6, 3:9] -> 6 vectors of length 6!
    ker_vecs = [[U[i][c] for i in range(6)] for c in range(3, 9)]
    # HNF of ker_vecs in Z^6 (using standard integer HNF)
    H6 = klpt.hnf_z6(ker_vecs) if hasattr(klpt, "hnf_z6") else _hnf_z6(ker_vecs)
    if len(H6) != 6:
        return None
    return part6, H6


def _hnf_z6(rows):
    ncols = 6
    basis = [None] * ncols
    for raw in rows:
        row = list(raw)
        for c in range(ncols):
            val = row[c]
            if val == 0:
                continue
            if basis[c] is None:
                if val < 0:
                    row = [-x for x in row]
                basis[c] = row
                break
            b = basis[c]
            if b[c] < 0:
                b = [-x for x in b]
            if row[c] < 0:
                row = [-x for x in row]
            while row[c] != 0:
                if row[c] < b[c]:
                    b, row = row, b
                q = row[c] // b[c]
                for j in range(c, ncols):
                    row[j] -= q * b[j]
            for j in range(c + 1, ncols):
                if basis[j] is not None and b[j] != 0:
                    qj = b[j] // basis[j][j]
                    if qj != 0:
                        for t in range(j, ncols):
                            b[t] -= qj * basis[j][t]
            basis[c] = b
    for c in range(ncols):
        if basis[c] is None:
            continue
        piv = basis[c][c]
        for r in range(c):
            if basis[r] is not None and basis[r][c] != 0:
                q = basis[r][c] // piv
                if q != 0:
                    for j in range(c, ncols):
                        basis[r][j] -= q * basis[c][j]
    return [tuple(r) for r in basis if r is not None]


def _gram_z6(u, v):
    return _o7_tr_dot(u[:3], v[:3]) + _o7_tr_dot(u[3:], v[3:])


def _babai_z6_exact_prep(B):
    """Exact Fraction Gram-Schmidt preparation for Babai nearest plane in Z^6."""
    def fdot_frac(u, v):
        return Fraction(
            3 * u[0] * v[0] - u[0] * v[1] - u[1] * v[0] + 5 * u[0] * v[2] + 5 * u[2] * v[0]
            + 5 * u[1] * v[1] - 4 * u[1] * v[2] - 4 * u[2] * v[1] + 13 * u[2] * v[2]
            + 3 * u[3] * v[3] - u[3] * v[4] - u[4] * v[3] + 5 * u[3] * v[5] + 5 * u[5] * v[3]
            + 5 * u[4] * v[4] - 4 * u[4] * v[5] - 4 * u[5] * v[4] + 13 * u[5] * v[5]
        )

    Bf = [[Fraction(x) for x in r] for r in B]
    B_star, B_norm = [], []
    for i in range(6):
        v = Bf[i][:]
        for j in range(i):
            mu = fdot_frac(Bf[i], B_star[j]) / B_norm[j]
            v = [v[k] - mu * B_star[j][k] for k in range(6)]
        B_star.append(v)
        B_norm.append(fdot_frac(v, v))
    W = []
    for i in range(6):
        bs = B_star[i]
        bn = B_norm[i]
        W.append([
            (3 * bs[0] - bs[1] + 5 * bs[2]) / bn,
            (-bs[0] + 5 * bs[1] - 4 * bs[2]) / bn,
            (5 * bs[0] - 4 * bs[1] + 13 * bs[2]) / bn,
            (3 * bs[3] - bs[4] + 5 * bs[5]) / bn,
            (-bs[3] + 5 * bs[4] - 4 * bs[5]) / bn,
            (5 * bs[3] - 4 * bs[4] + 13 * bs[5]) / bn,
        ])
    return W


def _babai_z6_exact(B, W, target):
    """Exact overflow-free Babai nearest plane in Z^6."""
    w = list(target)
    for i in range(5, -1, -1):
        wi = W[i]
        r = w[0] * wi[0] + w[1] * wi[1] + w[2] * wi[2] + w[3] * wi[3] + w[4] * wi[4] + w[5] * wi[5]
        c = (2 * r.numerator + r.denominator) // (2 * r.denominator)
        if c:
            Bi = B[i]
            for k in range(6):
                w[k] -= c * Bi[k]
    return tuple(w)


_Z6_OFFS = None
def _get_z6_offs(limit=1000):
    global _Z6_OFFS
    if _Z6_OFFS is not None:
        return _Z6_OFFS[:limit]
    offs = []
    for d0 in range(-2, 3):
        for d1 in range(-2, 3):
            for d2 in range(-2, 3):
                for d3 in range(-2, 3):
                    for d4 in range(-2, 3):
                        for d5 in range(-2, 3):
                            s1 = abs(d0) + abs(d1) + abs(d2) + abs(d3) + abs(d4) + abs(d5)
                            if s1 <= 4 and max(abs(d0), abs(d1), abs(d2), abs(d3), abs(d4), abs(d5)) <= 2:
                                offs.append((s1, (d0, d1, d2, d3, d4, d5)))
    offs.sort()
    _Z6_OFFS = offs
    return _Z6_OFFS[:limit]


def _o7_approx_emb(x):
    sh = max(0, max(abs(x[0]), abs(x[1]), abs(x[2])).bit_length() - 300)
    s = [float(x[k] >> sh) if sh else float(x[k]) for k in range(3)]
    scale = 2.0 ** sh
    return tuple((s[0] + s[1] * a + s[2] * a * a) * scale for a in klpt.ALPHA_EMB)


def _o7_pow_unit(u, k):
    res = (1, 0, 0)
    if k >= 0:
        for _ in range(k):
            res = klpt.o7_mul(res, u)
    else:
        uinv = klpt.o7_div_exact((1, 0, 0), u)
        for _ in range(-k):
            res = klpt.o7_mul(res, uinv)
    return res


_O7_BRAHMA_MU_LIST = None
def _get_o7_brahma_mu_list():
    """
    Precompute unit-aligned Brahmagupta multipliers mu = m1^2 + m2^2 in O_7^+,
    combining rational multipliers and split-prime O_7^+ elements/products.
    Returns list sorted by ascending norm N(mu) of (nm_mu, emb_mu, mu, [(m1, m2), ...]).
    """
    global _O7_BRAHMA_MU_LIST
    if _O7_BRAHMA_MU_LIST is not None:
        return _O7_BRAHMA_MU_LIST

    unit_sqs = [
        klpt.o7_mul(_o7_pow_unit(klpt.U1, a), _o7_pow_unit(klpt.U2, b))
        for a in range(-2, 3) for b in range(-2, 3)
    ]
    flat_pi = [(p_sm, pi_c, z[0], z[1]) for p_sm, conjs in klpt._SMALL_SPLIT_TABLE for pi_c, z in conjs]
    raw_mu = []
    for M_int in (2, 5, 8, 9, 10, 13, 17, 25, 29):
        reps = [((m1, 0, 0), (m2, 0, 0)) for (m1, m2) in BRAHMA_Z_REPS[M_int]]
        raw_mu.append((M_int ** 3, (M_int, 0, 0), reps))
    for p1, a1, x1, y1 in flat_pi:
        raw_mu.append((p1, a1, [(x1, y1)]))
        for m_o, mx, my in (((2, 0, 0), (1, 0, 0), (1, 0, 0)), ((5, 0, 0), (2, 0, 0), (1, 0, 0))):
            mu_e = klpt.o7_mul(m_o, a1)
            raw_mu.append((klpt.o7_norm(mu_e), mu_e, [klpt.o7i_mul((mx, my), (x1, y1))]))
    for i in range(len(flat_pi)):
        for j in range(i, len(flat_pi)):
            p1, a1, x1, y1 = flat_pi[i]
            p2, a2, x2, y2 = flat_pi[j]
            if p1 * p2 > 4500:
                continue
            raw_mu.append((p1 * p2, klpt.o7_mul(a1, a2), [klpt.o7i_mul((x1, y1), (x2, y2))]))

    seen = {}
    for nm, mu, reps in raw_mu:
        for u in unit_sqs:
            u2 = klpt.o7_mul(u, u)
            mu2 = klpt.o7_mul(mu, u2)
            emb = _o7_approx_emb(mu2)
            if max(emb) > 350:
                continue
            reps2 = [(klpt.o7_mul(u, m1), klpt.o7_mul(u, m2)) for m1, m2 in reps]
            if mu2 not in seen or nm < seen[mu2][0]:
                seen[mu2] = (nm, emb, mu2, reps2)
    _O7_BRAHMA_MU_LIST = sorted(seen.values(), key=lambda x: x[0])
    return _O7_BRAHMA_MU_LIST


def _fast_sos_o7_try(R):
    """Fast prefiltered sum-of-two-squares solver in O_7^+."""
    c0, c1, c2 = R
    while ((c0 | c1 | c2) & 1) == 0:
        c0 >>= 1; c1 >>= 1; c2 >>= 1
    q = klpt.o7_norm((c0, c1, c2))
    while (q & 1) == 0:
        q >>= 1
    if (q & 3) != 1:
        return None
    for ip in (3, 11, 19, 23, 31, 47, 59):
        if q % ip == 0:
            if c0 % ip != 0 or c1 % ip != 0 or c2 % ip != 0:
                return None
    if q % 7 == 0 and q % 49 != 0:
        return None

    z_acc = ((1, 0, 0), (0, 0, 0))
    c0, c1, c2 = R
    while ((c0 | c1 | c2) & 1) == 0:
        c0 >>= 1; c1 >>= 1; c2 >>= 1
        z_acc = klpt.o7i_mul(z_acc, ((1, 0, 0), (1, 0, 0)))
    cur = (c0, c1, c2)
    while cur[0] % 5 == 0 and cur[1] % 5 == 0 and cur[2] % 5 == 0:
        cur = (cur[0] // 5, cur[1] // 5, cur[2] // 5)
        z_acc = klpt.o7i_mul(z_acc, ((2, 0, 0), (1, 0, 0)))
    q_cur = klpt.o7_norm(cur)
    for ip in (3, 11, 19, 23, 31, 47, 59):
        if q_cur % ip == 0:
            ip2 = ip * ip
            while cur[0] % ip == 0 and cur[1] % ip == 0 and cur[2] % ip == 0:
                if cur[0] % ip2 == 0 and cur[1] % ip2 == 0 and cur[2] % ip2 == 0:
                    cur = (cur[0] // ip2, cur[1] // ip2, cur[2] // ip2)
                    q_cur //= (ip2 ** 3)
                    z_acc = klpt.o7i_mul(z_acc, ((ip, 0, 0), (0, 0, 0)))
                else:
                    return None
            if q_cur % ip == 0:
                return None
    if q_cur % 7 == 0:
        while q_cur % 49 == 0:
            nxt = klpt.o7_div_exact(cur, klpt._PI7_SQ)
            if nxt is None:
                break
            cur = nxt
            q_cur //= 49
            z_acc = klpt.o7i_mul(z_acc, (klpt._PI7, (0, 0, 0)))
        if q_cur % 7 == 0:
            return None
    for p_sm, conjs in klpt._SMALL_SPLIT_TABLE:
        while q_cur % p_sm == 0:
            divided = False
            for pi_c, z_c in conjs:
                nxt = klpt.o7_div_exact(cur, pi_c)
                if nxt is not None:
                    cur = nxt
                    q_cur //= p_sm
                    z_acc = klpt.o7i_mul(z_acc, z_c)
                    divided = True
                    break
            if not divided:
                break
    for ip1, sx, sy in ((17, 4, 1), (37, 6, 1), (53, 7, 2), (61, 6, 5), (73, 8, 3), (89, 8, 5), (101, 10, 1)):
        while cur[0] % ip1 == 0 and cur[1] % ip1 == 0 and cur[2] % ip1 == 0:
            cur = (cur[0] // ip1, cur[1] // ip1, cur[2] // ip1)
            q_cur //= (ip1 ** 3)
            z_acc = klpt.o7i_mul(z_acc, ((sx, 0, 0), (sy, 0, 0)))
    if q_cur == 1:
        _, _, u, _ = klpt.o7_factor_tot_pos_unit(cur)
        return klpt.o7_mul(z_acc[0], u), klpt.o7_mul(z_acc[1], u)
    if (q_cur & 3) != 1 or not klpt.is_probable_prime(q_cur):
        return None
    x0, y0 = klpt.solve_sum_two_squares_o7_prime(cur, q_cur)
    z = klpt.o7i_mul(z_acc, (x0, y0))
    return z[0], z[1]


def qlapoti_o7_solve(H_K, norm_K, e, p, max_nu=10, max_alphas=12, max_mu=30, n_offs=800, allow_brahma=True):
    """
    Generalized Brahmagupta-O_7^+ Qlapoti Solver!
    Given left O_0-ideal H_K (Z^{12} HNF) of O_7^+-norm norm_K, solves:
      n1 + n2 = 2^e in O_7^+  (n1, n2 tot. pos., N(n1) odd),
    using exact Fraction Z^6 Babai, linearized Z^6 offsets, and unit-aligned O_7^+ multipliers mu = m1^2 + m2^2.
    """
    vecs_K = [klpt.o0_to_2x(row) for row in H_K]
    G_K = [[klpt.q_gram_entry_2x(vecs_K[i], vecs_K[j], p) for j in range(12)] for i in range(12)]
    red_K = klpt.exact_integer_lll([list(v) for v in vecs_K], G_K)

    cands_nu = []
    def add_cand(v):
        nv = klpt.o7_div_exact(klpt.q_nrd_2x(v, p), norm_K)
        if nv is not None and klpt.o7_is_tot_pos(nv) and (klpt.o7_norm(nv) & 1) == 1:
            nv_bal, _, _, u_unit, _ = klpt.o7_balance_tot_pos(nv)
            cands_nu.append((klpt.o7_tr(nv_bal), v, nv_bal, u_unit))

    for i in range(12):
        add_cand(red_K[i])
    for i in range(8):
        for j in range(i + 1, 8):
            for sgn in (1, -1):
                add_cand(tuple(red_K[i][k] + sgn * red_K[j][k] for k in range(12)))
    cands_nu.sort(key=lambda x: x[0])

    mu_all = _get_o7_brahma_mu_list() if allow_brahma else [(8, (2.0, 2.0, 2.0), (2, 0, 0), [((1, 0, 0), (1, 0, 0))])]
    z6_offs = _get_z6_offs(n_offs)
    rhs0 = (1 << e, 0, 0)

    seen_nu = set()
    nu_tried = 0
    for tr_nu, v_short, nu, u_unit in cands_nu:
        if nu in seen_nu:
            continue
        seen_nu.add(nu)
        nu_tried += 1
        if nu_tried > max_nu:
            break

        nu_emb = _o7_approx_emb(nu)
        qw_scale = [(2.0 ** e) / (nu_emb[j] * nu_emb[j]) for j in range(3)]
        mu_good = []
        for nm_mu, emb_mu, mu, reps in mu_all:
            eff = min(emb_mu[j] * qw_scale[j] for j in range(3))
            if eff >= 0.45:
                mu_good.append((nm_mu, eff, mu, reps))
        mu_good.sort(key=lambda x: (x[0], -x[1]))
        mu_good = mu_good[:max_mu]
        if not mu_good:
            continue

        v_bal = klpt.q_scale_o7_2x(u_unit, v_short)
        H_I = klpt.left_ideal_mul_right_elt(H_K, klpt.q_conj_2x(v_bal), norm_K, p)
        vecs_I = [klpt.o0_to_2x(row) for row in H_I]
        G_I = [[klpt.q_gram_entry_2x(vecs_I[i], vecs_I[j], p) for j in range(12)] for i in range(12)]
        red_I = klpt.exact_integer_lll([list(v) for v in vecs_I], G_I)

        base_a = [a for a in red_I if any(a[6:])]
        alphas = list(base_a)
        for i in range(min(5, len(base_a))):
            for j in range(i + 1, min(5, len(base_a))):
                for sgn in (1, -1):
                    a = tuple(base_a[i][k] + sgn * base_a[j][k] for k in range(12))
                    if any(a[6:]):
                        alphas.append(a)

        for alpha in alphas[:max_alphas]:
            r = klpt.o7_div_exact(klpt.q_nrd_2x(alpha, p), nu)
            a_a = alpha[0:3]
            b_a = alpha[3:6]
            sol0 = _hnf_z6_and_solve(a_a, b_a, rhs0, nu)
            sol_r = _hnf_z6_and_solve(a_a, b_a, r, nu)
            if sol0 is None or sol_r is None:
                continue
            p0, H6 = sol0
            pr, _ = sol_r
            G6 = [[_gram_z6(H6[i], H6[j]) for j in range(6)] for i in range(6)]
            B6 = klpt.exact_integer_lll([list(v) for v in H6], G6)
            W6 = _babai_z6_exact_prep(B6)
            dq = [
                klpt.o7_neg(klpt.o7_div_exact(klpt.o7_add(klpt.o7_mul(a_a, row[:3]), klpt.o7_mul(b_a, row[3:])), nu))
                for row in B6
            ]
            off_dq = [
                tuple(sum(d[j] * B6[j][k] for j in range(6)) for k in range(6))
                + tuple(sum(d[j] * dq[j][k] for j in range(6)) for k in range(3))
                for _, d in z6_offs
            ]

            for nm_mu, eff, mu, reps in mu_good:
                mpr = klpt.o7_mul(mu, pr[:3]) + klpt.o7_mul(mu, pr[3:])
                part6 = tuple(p0[k] - mpr[k] for k in range(6))
                rhs = klpt.o7_sub(rhs0, klpt.o7_mul(mu, r))
                st_b = _babai_z6_exact(B6, W6, part6)
                as_bt_b = klpt.o7_add(klpt.o7_mul(a_a, st_b[:3]), klpt.o7_mul(b_a, st_b[3:]))
                qw_b = klpt.o7_div_exact(klpt.o7_sub(rhs, as_bt_b), nu)
                if qw_b is None:
                    continue
                sh_st = max(0, max(max(abs(x) for x in st_b), max(abs(x) for x in qw_b)).bit_length() - 250)
                mu_e0 = mu[0] + mu[1] * _A0_EMB + mu[2] * _A0_EMB2
                mu_e1 = mu[0] + mu[1] * _A1_EMB + mu[2] * _A1_EMB2
                mu_e2 = mu[0] + mu[1] * _A2_EMB + mu[2] * _A2_EMB2
                inv_sc = 2.0 ** (-sh_st)

                for ds0, ds1, ds2, dt0, dt1, dt2, dq0, dq1, dq2 in off_dq:
                    s0, s1, s2 = st_b[0] + ds0, st_b[1] + ds1, st_b[2] + ds2
                    t0, t1, t2 = st_b[3] + dt0, st_b[4] + dt1, st_b[5] + dt2
                    q0, q1, q2 = qw_b[0] + dq0, qw_b[1] + dq1, qw_b[2] + dq2
                    if sh_st == 0:
                        se0 = s0 + s1 * _A0_EMB + s2 * _A0_EMB2
                        te0 = t0 + t1 * _A0_EMB + t2 * _A0_EMB2
                        if mu_e0 * (q0 + q1 * _A0_EMB + q2 * _A0_EMB2) <= se0 * se0 + te0 * te0:
                            continue
                        se1 = s0 + s1 * _A1_EMB + s2 * _A1_EMB2
                        te1 = t0 + t1 * _A1_EMB + t2 * _A1_EMB2
                        if mu_e1 * (q0 + q1 * _A1_EMB + q2 * _A1_EMB2) <= se1 * se1 + te1 * te1:
                            continue
                        se2 = s0 + s1 * _A2_EMB + s2 * _A2_EMB2
                        te2 = t0 + t1 * _A2_EMB + t2 * _A2_EMB2
                        if mu_e2 * (q0 + q1 * _A2_EMB + q2 * _A2_EMB2) <= se2 * se2 + te2 * te2:
                            continue
                    else:
                        se0 = (s0 * inv_sc) + (s1 * inv_sc) * _A0_EMB + (s2 * inv_sc) * _A0_EMB2
                        te0 = (t0 * inv_sc) + (t1 * inv_sc) * _A0_EMB + (t2 * inv_sc) * _A0_EMB2
                        qe0 = ((q0 * inv_sc) + (q1 * inv_sc) * _A0_EMB + (q2 * inv_sc) * _A0_EMB2) * inv_sc
                        if mu_e0 * qe0 <= se0 * se0 + te0 * te0:
                            continue
                        se1 = (s0 * inv_sc) + (s1 * inv_sc) * _A1_EMB + (s2 * inv_sc) * _A1_EMB2
                        te1 = (t0 * inv_sc) + (t1 * inv_sc) * _A1_EMB + (t2 * inv_sc) * _A1_EMB2
                        qe1 = ((q0 * inv_sc) + (q1 * inv_sc) * _A1_EMB + (q2 * inv_sc) * _A1_EMB2) * inv_sc
                        if mu_e1 * qe1 <= se1 * se1 + te1 * te1:
                            continue
                        se2 = (s0 * inv_sc) + (s1 * inv_sc) * _A2_EMB + (s2 * inv_sc) * _A2_EMB2
                        te2 = (t0 * inv_sc) + (t1 * inv_sc) * _A2_EMB + (t2 * inv_sc) * _A2_EMB2
                        qe2 = ((q0 * inv_sc) + (q1 * inv_sc) * _A2_EMB + (q2 * inv_sc) * _A2_EMB2) * inv_sc
                        if mu_e2 * qe2 <= se2 * se2 + te2 * te2:
                            continue

                    s = (s0, s1, s2)
                    t = (t0, t1, t2)
                    qw = (q0, q1, q2)
                    s2_t2 = klpt.o7_add(klpt.o7_mul(s, s), klpt.o7_mul(t, t))
                    z = klpt.o7_sub(klpt.o7_mul(mu, qw), s2_t2)
                    if not klpt.o7_is_tot_pos(z):
                        continue
                    res = _fast_sos_o7_try(z)
                    if res is None:
                        continue
                    z0, z1 = res
                    perms = (
                        (z0, z1), (klpt.o7_neg(z0), z1), (z0, klpt.o7_neg(z1)), (klpt.o7_neg(z0), klpt.o7_neg(z1)),
                        (z1, z0), (klpt.o7_neg(z1), z0), (z1, klpt.o7_neg(z0)), (klpt.o7_neg(z1), klpt.o7_neg(z0)),
                    )
                    for m1, m2 in reps:
                        for c0, c1 in perms:
                            x1 = klpt.o7_div_exact(klpt.o7_add(klpt.o7_mul(m1, s), klpt.o7_mul(m2, c0)), mu)
                            if x1 is None:
                                continue
                            y1 = klpt.o7_div_exact(klpt.o7_add(klpt.o7_mul(m1, t), klpt.o7_mul(m2, c1)), mu)
                            if y1 is None:
                                continue
                            x2 = klpt.o7_div_exact(klpt.o7_sub(klpt.o7_mul(m2, s), klpt.o7_mul(m1, c0)), mu)
                            if x2 is None:
                                continue
                            y2 = klpt.o7_div_exact(klpt.o7_sub(klpt.o7_mul(m2, t), klpt.o7_mul(m1, c1)), mu)
                            if y2 is None:
                                continue

                            u1n = klpt.o7_quat_to_2x(klpt.o7_mul(x1, nu), klpt.o7_mul(y1, nu), (0, 0, 0), (0, 0, 0))
                            u2n = klpt.o7_quat_to_2x(klpt.o7_mul(x2, nu), klpt.o7_mul(y2, nu), (0, 0, 0), (0, 0, 0))
                            m1a = klpt.q_scale_o7_2x(m1, alpha)
                            m2a = klpt.q_scale_o7_2x(m2, alpha)
                            b1 = tuple(u1n[k] + m1a[k] for k in range(12))
                            b2 = tuple(u2n[k] + m2a[k] for k in range(12))
                            n1 = klpt.o7_div_exact(klpt.q_nrd_2x(b1, p), nu)
                            n2 = klpt.o7_div_exact(klpt.q_nrd_2x(b2, p), nu)
                            assert klpt.o7_add(n1, n2) == rhs0
                            if (klpt.o7_norm(n1) & 1) == 0:
                                continue

                            alpha1_K = klpt.q_div_o7_exact_2x(klpt.q_mul_2x(b1, v_bal, p), nu)
                            alpha2_K = klpt.q_div_o7_exact_2x(klpt.q_mul_2x(b2, v_bal, p), nu)
                            assert alpha1_K is not None and alpha2_K is not None
                            assert klpt.in_hnf_z12(klpt.x2_to_o0(alpha1_K), H_K)
                            assert klpt.in_hnf_z12(klpt.x2_to_o0(alpha2_K), H_K)
                            assert klpt.o7_div_exact(klpt.q_nrd_2x(alpha1_K, p), norm_K) == n1
                            assert klpt.o7_div_exact(klpt.q_nrd_2x(alpha2_K, p), norm_K) == n2
                            theta_2x = klpt.q_div_o7_exact_2x(klpt.q_mul_2x(b2, klpt.q_conj_2x(b1), p), nu)
                            assert klpt.q_nrd_2x(theta_2x, p) == klpt.o7_mul(n1, n2)
                            H_I1 = klpt.left_ideal_mul_right_elt(H_K, klpt.q_conj_2x(alpha1_K), norm_K, p)
                            return {
                                "alpha1_K": alpha1_K,
                                "alpha2_K": alpha2_K,
                                "theta_2x": theta_2x,
                                "H_I1": H_I1,
                                "n1": n1,
                                "n2": n2,
                                "nu": nu,
                                "M": nm_mu,
                                "mu": mu,
                            }
    return None


# ============================================================================
# 2. F_{p^4} Helper (ONLY for startup R_r = ((i+pi)/2)(G_r) precomputation!)
# ============================================================================
class Fp4Ctx:
    def __init__(self, F):
        self.F = F
        self.p = F.p
        delta = None
        for c0 in range(1, 80):
            for c1 in range(1, 80):
                cand = (c0 % self.p, c1 % self.p)
                if F.sqrt(cand) is None:
                    delta = cand
                    break
            if delta is not None:
                break
        assert delta is not None
        self.delta = delta
        self.zero = (F.zero, F.zero)
        self.one = (F.one, F.zero)
        self.w_p = self.pow((F.zero, F.one), self.p)

    def lift(self, a): return (a, self.F.zero)
    def is_zero(self, x): return self.F.is_zero(x[0]) and self.F.is_zero(x[1])
    def add(self, x, y): return (self.F.add(x[0], y[0]), self.F.add(x[1], y[1]))
    def sub(self, x, y): return (self.F.sub(x[0], y[0]), self.F.sub(x[1], y[1]))
    def neg(self, x): return (self.F.neg(x[0]), self.F.neg(x[1]))
    def mul_fp2(self, x, c): return (self.F.mul(x[0], c), self.F.mul(x[1], c))
    def mul_int(self, x, c): return (self.F.mul_int(x[0], c), self.F.mul_int(x[1], c))

    def mul(self, x, y):
        F = self.F
        x0y0 = F.mul(x[0], y[0])
        x1y1 = F.mul(x[1], y[1])
        cross = F.sub(F.sub(F.mul(F.add(x[0], x[1]), F.add(y[0], y[1])), x0y0), x1y1)
        return (F.add(x0y0, F.mul(self.delta, x1y1)), cross)

    def sqr(self, x):
        F = self.F
        return (F.add(F.sqr(x[0]), F.mul(self.delta, F.sqr(x[1]))), F.mul_int(F.mul(x[0], x[1]), 2))

    def inv(self, x):
        F = self.F
        nm = F.sub(F.sqr(x[0]), F.mul(self.delta, F.sqr(x[1])))
        inm = F.inv(nm)
        return (F.mul(x[0], inm), F.neg(F.mul(x[1], inm)))

    def div(self, x, y): return self.mul(x, self.inv(y))

    def pow(self, x, e):
        r = self.one
        b = x
        while e > 0:
            if e & 1:
                r = self.mul(r, b)
            b = self.sqr(b)
            e >>= 1
        return r

    def frob_p(self, x):
        F = self.F
        return self.add((F.frob(x[0]), F.zero), self.mul((F.frob(x[1]), F.zero), self.w_p))

    def sqrt(self, x):
        F = self.F
        if F.is_zero(x[1]):
            s = F.sqrt(x[0])
            if s is not None:
                return (s, F.zero)
            s2 = F.sqrt(F.div(x[0], self.delta))
            assert s2 is not None
            return (F.zero, s2)
        nm = F.sub(F.sqr(x[0]), F.mul(self.delta, F.sqr(x[1])))
        r = F.sqrt(nm)
        if r is None:
            return None
        u = F.mul_int(F.add(x[0], r), F.inv2)
        su = F.sqrt(u)
        if su is None:
            u = F.mul_int(F.sub(x[0], r), F.inv2)
            su = F.sqrt(u)
        if su is None:
            return None
        return (su, F.div(x[1], F.mul_int(su, 2)))

    def ec_dbl(self, P):
        if P is None: return None
        x, y = P
        if self.is_zero(y): return None
        lam = self.div(self.add(self.mul_int(self.sqr(x), 3), self.one), self.mul_int(y, 2))
        x3 = self.sub(self.sqr(lam), self.mul_int(x, 2))
        y3 = self.sub(self.mul(lam, self.sub(x, x3)), y)
        return (x3, y3)

    def ec_add(self, P, Q):
        if P is None: return Q
        if Q is None: return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if self.is_zero(self.add(y1, y2)): return None
            return self.ec_dbl(P)
        lam = self.div(self.sub(y2, y1), self.sub(x2, x1))
        x3 = self.sub(self.sub(self.sqr(lam), x1), x2)
        y3 = self.sub(self.mul(lam, self.sub(x1, x3)), y1)
        return (x3, y3)

    def ec_act_i(self, P):
        return None if P is None else (self.neg(P[0]), self.mul_fp2(P[1], self.F.I))

    def ec_act_pi(self, P):
        return None if P is None else (self.frob_p(P[0]), self.frob_p(P[1]))

    def ec_half(self, P_fp2):
        F = self.F
        x0, y0 = self.lift(P_fp2[0]), self.lift(P_fp2[1])
        s_du = self.sqrt(self.add(self.sqr(x0), self.one))
        assert s_du is not None
        for sgn1 in (1, -1):
            u = self.add(self.mul_int(x0, 2), self.mul_int(s_du, 2 * sgn1))
            s_x = self.sqrt(self.sub(self.sqr(u), self.lift(F.mul_int(F.one, 4))))
            if s_x is None:
                continue
            for sgn2 in (1, -1):
                xh = self.mul_int(self.add(u, s_x if sgn2 == 1 else self.neg(s_x)), F.inv2)
                yh = self.sqrt(self.add(self.mul(self.sqr(xh), xh), xh))
                if yh is None:
                    continue
                for yy in (yh, self.neg(yh)):
                    if self.ec_dbl((xh, yy)) == (x0, y0):
                        return (xh, yy)
        raise RuntimeError("Failed to halve point in E_0(F_{p^4})!")


# ============================================================================
# 3. 6D Level-2 Theta Primitives (WHT-64, Sp_{12}(F_2) Weil Rep, Splitting)
# ============================================================================
def wht_64(F, v):
    a = list(v)
    for step in (1, 2, 4, 8, 16, 32):
        for i in range(0, 64, 2 * step):
            for j in range(i, i + step):
                u, w = a[j], a[j + step]
                a[j] = F.add(u, w)
                a[j + step] = F.sub(u, w)
    return a


def wht_64_partial(F, v, mask_bits):
    """Partial Walsh-Hadamard transform ONLY along coordinates with bit set in mask_bits!"""
    a = list(v)
    for b in range(6):
        if (mask_bits >> b) & 1:
            step = 1 << b
            for i in range(0, 64, 2 * step):
                for j in range(i, i + step):
                    u, w = a[j], a[j + step]
                    a[j] = F.add(u, w)
                    a[j + step] = F.sub(u, w)
    return a


def wht_int_4096(arr):
    """Fast pure-integer 4096-point WHT for the O(4096 log 4096) splitting dichotomy!"""
    a = list(arr)
    for b in range(12):
        step = 1 << b
        for i in range(0, 4096, 2 * step):
            for j in range(i, i + step):
                u, w = a[j], a[j + step]
                a[j] = u + w
                a[j + step] = u - w
    return a


def sqr_64(F, v):
    return [F.sqr(x) for x in v]


def mul_64(F, a, b):
    return [F.mul(a[i], b[i]) for i in range(64)]


def norm_proj_64(F, v):
    idx = next((i for i in range(64) if not F.is_zero(v[i])), None)
    if idx is None:
        return list(v)
    inv = F.inv(v[idx])
    return [F.mul(x, inv) for x in v]


def symp_dot_f2(v, w, g=6):
    s = 0
    for i in range(g):
        s ^= (v[i] & w[g + i]) ^ (v[g + i] & w[i])
    return s & 1


def mat6_mul_f2(a, b):
    return [[sum(a[r][k] & b[k][c] for k in range(6)) & 1 for c in range(6)] for r in range(6)]


def mat6_trans_f2(a):
    return [[a[c][r] for c in range(6)] for r in range(6)]


def mat6_inv_f2(m):
    aug = [[m[r][c] & 1 for c in range(6)] + [1 if r == c else 0 for c in range(6)] for r in range(6)]
    for col in range(6):
        piv = next((r for r in range(col, 6) if aug[r][col] == 1), None)
        if piv is None:
            return None
        aug[col], aug[piv] = aug[piv], aug[col]
        for r in range(6):
            if r != col and aug[r][col] == 1:
                for j in range(12):
                    aug[r][j] ^= aug[col][j]
    return [row[6:] for row in aug]


def build_symp_matrix_for_kernel_6d(k_vecs):
    """Build M_glue in Sp_{12}(F_2) mapping isotropic k_vecs to first 6 coords (0-search!)."""
    g = 6
    for i in range(g):
        for j in range(i + 1, g):
            assert symp_dot_f2(k_vecs[i], k_vecs[j], g) == 0, "6D kernel NOT isotropic!"
    # Solve directly via F_2 linear algebra for each w_i (0 brute-force!)
    w_vecs = []
    for i in range(g):
        # Equations: <k_j, v> == (1 if j==i else 0) for j=0..5, and <w_j, v> == 0 for j < i
        rows = []
        rhs = []
        for j in range(g):
            # symp_dot(k_j, v) = sum_r (k_j[r] v[6+r] + k_j[6+r] v[r])
            row = [k_vecs[j][g + r] for r in range(g)] + [k_vecs[j][r] for r in range(g)]
            rows.append(row)
            rhs.append(1 if j == i else 0)
        for j in range(i):
            row = [w_vecs[j][g + r] for r in range(g)] + [w_vecs[j][r] for r in range(g)]
            rows.append(row)
            rhs.append(0)
        v = _solve_f2_linear_list(rows, rhs, 2 * g)
        assert v is not None
        w_vecs.append(v)

    cols = list(k_vecs) + w_vecs
    Q = [[cols[c][r] for c in range(12)] for r in range(12)]
    # M = Q^{-1} = J Q^T J
    M = [[0] * 12 for _ in range(12)]
    for r in range(6):
        for c in range(6):
            M[r][c] = Q[6 + c][6 + r]
            M[r][6 + c] = Q[c][6 + r]
            M[6 + r][c] = Q[6 + c][r]
            M[6 + r][6 + c] = Q[c][r]
    return M


def _solve_f2_linear_list(rows_in, rhs_in, n_vars):
    rows = [r[:] + [b & 1] for r, b in zip(rows_in, rhs_in)]
    m = len(rows)
    piv_cols = []
    r_idx = 0
    for col in range(n_vars):
        piv = next((r for r in range(r_idx, m) if rows[r][col]), None)
        if piv is None:
            continue
        rows[r_idx], rows[piv] = rows[piv], rows[r_idx]
        pr = rows[r_idx]
        for r in range(m):
            if r != r_idx and rows[r][col]:
                rr = rows[r]
                for c in range(col, n_vars + 1):
                    rr[c] ^= pr[c]
        piv_cols.append((r_idx, col))
        r_idx += 1
    for r in range(r_idx, m):
        if rows[r][n_vars]:
            return None
    x = [0] * n_vars
    for r, col in piv_cols:
        x[col] = rows[r][n_vars]
    return x


def _solve_f2_linear_int(rows_in, n_vars):
    """Fast F_2 solver with arbitrary-size Python int packed bitsets (rows = [(mask, rhs_bit)])."""
    rows = list(rows_in)
    m = len(rows)
    piv_cols = []
    r = 0
    for col in range(n_vars):
        bit = 1 << col
        piv = next((i for i in range(r, m) if (rows[i][0] & bit) != 0), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        pm, pb = rows[r]
        for i in range(m):
            if i != r and (rows[i][0] & bit) != 0:
                rows[i] = (rows[i][0] ^ pm, rows[i][1] ^ pb)
        piv_cols.append((r, col))
        r += 1
        if r == m:
            break
    for i in range(r, m):
        if rows[i][1] != 0:
            return None
    x = 0
    for row_idx, col in piv_cols:
        if rows[row_idx][1] != 0:
            x |= (1 << col)
    return x


def decompose_sp12_f2(m_in):
    """
    Exact ZERO-SEARCH Bruhat/Klingen decomposition of ANY M in Sp_{12}(F_2):
    Selects a partial-Hadamard subset S subset {0..5} (greedy rank basis of [A; C])
    so that H_S * M has invertible upper-left 6x6 block A', then writes:
      H_S * M = L(s1) * A(a_blk) * U(s2)  =>  M = H_S * L(s1) * A(a_blk) * U(s2).
    """
    # Select S subset {0..5} such that swapping rows i and 6+i for i in S makes top 6x6 invertible!
    # Since [A; C] (12x6) has full rank 6, greedily building a row basis choosing row i before 6+i
    # deterministically finds the exact minimal swap set S in 12 F_2 row reductions!
    cur = [row[:] for row in m_in]
    basis_vecs = []
    chosen_S = 0
    # Wait: row i and 6+i can BOTH be needed in the basis?
    # Note: if BOTH row i of A and row i of C are needed to span F_2^6, a simple partial Hadamard H_S
    # cannot include both! That's only when no subset S in {0..63} works (possible if e.g. row 0 of A=0, row 0 of C=0? No, if A's top-left has a 2x2 block of 0s and C has rank 2 there).
    # Actually: for ANY symplectic M, does SOME subset S in {0..63} have rank 6?
    # Let's check! Yes: the Plucker coordinates / Pfaffians of a Lagrangian subspace [A^T | C^T] cannot all vanish,
    # and the standard basis minors of size 6 that avoid choosing BOTH i and 6+i are the 64 diagonal minors!
    # Actually, can ALL 64 diagonal minors vanish? Yes, e.g., if C=0? No, if C=0 then S=0 gives A invertible!
    # What if M = [[0,1,0,0,...],[0,0,0,0,...]]? In Sp_4: [[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]] -> S={0,1} works!
    # What about [[0,1,0,0],[0,0,1,0],[0,0,0,1],[1,0,0,0]]? No! Wait: in Sp_4: M=[[0,1,0,0],[0,0,0,1],[0,0,1,0],[1,0,0,0]] -> A=[[0,1],[0,0]], C=[[0,0],[1,0]] -> swapping row 1 gives [[0,1],[1,0]]!
    # Wait: what if M = [[1,0,0,0],[0,0,1,0], ...]? Wait: let's check S in 0..63 first (at most 64 checks of 6x6!),
    # and if ever needed (for non-diagonal Lagrangian minors), apply 1 U(e_ij) shift before!
    found_s = None
    for s_mask in range(64):
        a_try = [cur[6 + r][:6] if ((s_mask >> r) & 1) else cur[r][:6] for r in range(6)]
        if mat6_inv_f2(a_try) is not None:
            found_s = s_mask
            break

    ops_left = []
    if found_s is not None:
        if found_s != 0:
            ops_left.append(("HS", found_s))
            nxt = [row[:] for row in cur]
            for r in range(6):
                if (found_s >> r) & 1:
                    nxt[r], nxt[6 + r] = cur[6 + r][:], cur[r][:]
            cur = nxt
    else:
        # Rare fallback: apply rank-1 symmetric U(E_ij) or L(E_ij) then S in 0..63
        fixed = False
        for i in range(6):
            for j in range(i, 6):
                sym = [[0] * 6 for _ in range(6)]
                sym[i][j] = sym[j][i] = 1
                # Test U(sym) * cur
                cand = [row[:] for row in cur]
                for r in range(6):
                    for c in range(12):
                        cand[r][c] ^= sum(sym[r][k] & cur[6 + k][c] for k in range(6)) & 1
                for s_mask in range(64):
                    a_try = [cand[6 + r][:6] if ((s_mask >> r) & 1) else cand[r][:6] for r in range(6)]
                    if mat6_inv_f2(a_try) is not None:
                        ops_left.append(("U", sym))
                        if s_mask != 0:
                            ops_left.append(("HS", s_mask))
                            cand2 = [row[:] for row in cand]
                            for r in range(6):
                                if (s_mask >> r) & 1:
                                    cand2[r], cand2[6 + r] = cand[6 + r][:], cand[r][:]
                            cand = cand2
                        cur = cand
                        fixed = True
                        break
                if fixed:
                    break
            if fixed:
                break
        assert fixed, "Failed to decompose Sp_12(F_2) matrix!"

    a_blk = [cur[r][:6] for r in range(6)]
    b_blk = [cur[r][6:] for r in range(6)]
    c_blk = [cur[6 + r][:6] for r in range(6)]
    a_inv = mat6_inv_f2(a_blk)
    assert a_inv is not None
    s1 = mat6_mul_f2(c_blk, a_inv)
    s2 = mat6_mul_f2(a_inv, b_blk)

    ops = []
    for op in reversed(ops_left):
        ops.append(op)
    if any(s1[r][c] for r in range(6) for c in range(6)):
        ops.append(("L", s1))
    if not all(a_blk[r][c] == (1 if r == c else 0) for r in range(6) for c in range(6)):
        ops.append(("A", a_blk))
    if any(s2[r][c] for r in range(6) for c in range(6)):
        ops.append(("U", s2))
    return ops


def apply_weil_op_6d(F, op, vec):
    kind, data = op
    if kind == "HS":
        return wht_64_partial(F, vec, data)
    elif kind == "A":
        at = mat6_trans_f2(data)
        out = [F.zero] * 64
        for y in range(64):
            x = 0
            for r in range(6):
                bit = 0
                for c in range(6):
                    if at[r][c] and ((y >> c) & 1):
                        bit ^= 1
                x |= (bit << r)
            out[y] = vec[x]
        return out
    elif kind == "U":
        out = [F.zero] * 64
        for x in range(64):
            quad = 0
            for r in range(6):
                if ((x >> r) & 1) and data[r][r]:
                    quad += 1
                for c in range(r + 1, 6):
                    if ((x >> r) & 1) and ((x >> c) & 1) and data[r][c]:
                        quad += 2
            q = quad & 3
            v = vec[x]
            if q == 0:
                out[x] = v
            elif q == 1:
                out[x] = (F.neg(v[1])[0] if False else (-v[1]) % F.p, v[0])
            elif q == 2:
                out[x] = F.neg(v)
            else:
                out[x] = (v[1], (-v[0]) % F.p)
        return out
    elif kind == "L":
        return wht_64(F, apply_weil_op_6d(F, ("U", data), wht_64(F, vec)))
    raise ValueError(kind)


def apply_weil_sp12(F, ops, vec):
    cur = list(vec)
    for op in reversed(ops):
        cur = apply_weil_op_6d(F, op, cur)
    return cur


def precompute_u_phases_6d(b_mat):
    ph = [0] * 64
    for x in range(64):
        quad = 0
        for r in range(6):
            if ((x >> r) & 1) and b_mat[r][r]:
                quad += 1
            for c in range(r + 1, 6):
                if ((x >> r) & 1) and ((x >> c) & 1) and b_mat[r][c]:
                    quad += 2
        ph[x] = quad & 3
    return ph


def apply_u_phases_6d(F, ph, vec):
    out = [None] * 64
    p = F.p
    for x in range(64):
        v = vec[x]
        q = ph[x]
        if q == 0:
            out[x] = v
        elif q == 1:
            out[x] = ((-v[1]) % p, v[0])
        elif q == 2:
            out[x] = ((-v[0]) % p, (-v[1]) % p)
        else:
            out[x] = (v[1], (-v[0]) % p)
    return out


# ============================================================================
# 4. Exact 784-Zero Product Splitting in P^{63} (via 64x WHT-64 + WHT-4096!)
# ============================================================================
def find_splitting_sp12(F, null_final):
    """
    Compute ALL 2,080 even theta-null squares in 64 WHT-64 calls, check exact
    784 vanishing odd-odd nulls, separate V_1 U V_2 via WHT-4096 (336 vs 144),
    and return (M_split in Sp_{12}(F_2), n_vanish).
    """
    vanish = []
    z_ind = [0] * 4096
    for a in range(64):
        # Product vector prod[u] = null[u] * null[u ^ a]
        prod = [F.mul(null_final[u], null_final[u ^ a]) for u in range(64)]
        vals = wht_64(F, prod)
        for b in range(64):
            if (bin(a & b).count("1") & 1) != 0:
                continue
            if F.is_zero(vals[b]):
                idx = (a << 6) | b
                vanish.append(idx)
                z_ind[idx] = 1
    n_van = len(vanish)
    if n_van != 784:
        return None, n_van

    # Exact WHT-4096 autocorrelation: c[v] = #{z in Z : z ^ v in Z}!
    fz = wht_int_4096(z_ind)
    conv = wht_int_4096([x * x for x in fz])
    # c[v] = conv[v] // 4096
    special = []
    for v in range(1, 4096):
        assert (conv[v] & 4095) == 0
        cnt = conv[v] >> 12
        if cnt == 336:
            special.append(v)
    if len(special) != 126:
        return None, n_van

    is_spec = [False] * 4096
    for v in special:
        is_spec[v] = True
    v0 = special[0]
    v1_list = [v0]
    v2_list = []
    for w in special[1:]:
        if is_spec[v0 ^ w]:
            v1_list.append(w)
        else:
            v2_list.append(w)
    if len(v1_list) != 63 or len(v2_list) != 63:
        return None, n_van

    def to_bits12(v):
        return [(v >> k) & 1 for k in range(12)]

    def find_symp_basis_6d(sub):
        vecs = [to_bits12(v) for v in sub]
        e1 = vecs[0]
        f1 = next((w for w in vecs if symp_dot_f2(e1, w, 6) == 1), None)
        if f1 is None:
            return None
        perp1 = [w for w in vecs if symp_dot_f2(e1, w, 6) == 0 and symp_dot_f2(f1, w, 6) == 0]
        e2 = perp1[0]
        f2 = next((w for w in perp1 if symp_dot_f2(e2, w, 6) == 1), None)
        if f2 is None:
            return None
        perp2 = [w for w in perp1 if symp_dot_f2(e2, w, 6) == 0 and symp_dot_f2(f2, w, 6) == 0]
        e3 = perp2[0]
        f3 = next((w for w in perp2 if symp_dot_f2(e3, w, 6) == 1), None)
        if f3 is None:
            return None
        return [e1, e2, e3, f1, f2, f3]

    b1 = find_symp_basis_6d(v1_list)
    b2 = find_symp_basis_6d(v2_list)
    if b1 is None or b2 is None:
        return None, n_van

    cols = [b1[0], b1[1], b1[2], b2[0], b2[1], b2[2], b1[3], b1[4], b1[5], b2[3], b2[4], b2[5]]
    Q = [[cols[c][r] for c in range(12)] for r in range(12)]
    M = [[0] * 12 for _ in range(12)]
    for r in range(6):
        for c in range(6):
            M[r][c] = Q[6 + c][6 + r]
            M[r][6 + c] = Q[c][6 + r]
            M[6 + r][c] = Q[6 + c][r]
            M[6 + r][6 + c] = Q[c][r]
    return M, n_van


def extract_product_factors_6d(F, null_split):
    idx0 = next((i for i in range(64) if not F.is_zero(null_split[i])), None)
    if idx0 is None:
        return None
    u1_0 = idx0 & 7
    u2_0 = idx0 >> 3
    th1 = [null_split[u1 + 8 * u2_0] for u1 in range(8)]
    th2 = [null_split[u1_0 + 8 * u2] for u2 in range(8)]
    anchor = null_split[idx0]
    for u1 in range(8):
        for u2 in range(8):
            if F.mul(null_split[u1 + 8 * u2], anchor) != F.mul(th1[u1], th2[u2]):
                return None
    return o7i.norm_proj8(F, th1), o7i.norm_proj8(F, th2)


# ============================================================================
# 5. Main 6D-Kani Engine on E_0^6 & General A_1 x A_2 in P^{63}(F_{p^2})
# ============================================================================
def g3_2tor_bits(F, u_null, v_pt):
    """Find unique (a_sign, b_shift) in {0..7}^2 such that v_pt[c] == (-1)^{c.a_sign} u_null[c ^ b_shift]."""
    for a_sign in range(8):
        for b_shift in range(8):
            vec = [
                F.neg(u_null[c ^ b_shift]) if (bin(c & a_sign).count("1") & 1) else u_null[c ^ b_shift]
                for c in range(8)
            ]
            if o7i.proj_eq8(F, vec, v_pt):
                return (
                    [a_sign & 1, (a_sign >> 1) & 1, (a_sign >> 2) & 1],
                    [b_shift & 1, (b_shift >> 1) & 1, (b_shift >> 2) & 1],
                )
    return None


def _theta6_double_fast(F, inv_null, inv_a, pt):
    y = wht_64(F, sqr_64(F, pt))
    y2_div_a = [F.mul(F.sqr(y[i]), inv_a[i]) for i in range(64)]
    h = wht_64(F, y2_div_a)
    return [F.mul(h[i], inv_null[i]) for i in range(64)]


def _optimal_tree_split_6d(rem):
    if rem <= 1:
        return rem
    if rem == 2:
        return 1
    return (rem * 2 + 2) // 5


def run_generic_6d_kani(F, theta_prod_fn, add_fn, sub_fn, mul_fn, k1_vecs, k_lift_6, e_kani, push_extra=None, verbose=True):
    """
    Generic 6D Level-2 Theta (2^{e_kani})^6-Isogeny Engine in P^{63}(F_{p^2})!
    Supports:
      - Automatic multi-step gluing (if A_dual has zeros in Step 1, Step 2, ...)
      - Balanced-tree doubling + 6-sqrt/1-inv generic steps in P^{63}(F_{p^2})
      - Exact 784-zero product splitting into (u_C1, u_C2) in P^7 x P^7 + pushed extra points!
    """
    if push_extra is None:
        push_extra = []
    m_glue = build_symp_matrix_for_kernel_6d(k1_vecs)
    ops_glue = decompose_sp12_f2(m_glue)

    sym_pairs = [(r, s) for r in range(6) for s in range(r, 6)]
    n_b = len(sym_pairs)  # 21
    zero_pt = sub_fn(k_lift_6[0], k_lift_6[0])

    def step_gluing(prev_push, r_step_pts, step_idx):
        th0 = prev_push(zero_pt)
        a_dual = wht_64(F, sqr_64(F, th0))
        zero_indices = [i for i in range(64) if F.is_zero(a_dual[i])]
        nonzero_indices = [i for i in range(64) if not F.is_zero(a_dual[i])]
        nz_pos = [None] * 64
        for pos, idx in enumerate(nonzero_indices):
            nz_pos[idx] = pos
        n_nz = len(nonzero_indices)
        assert n_nz > 0

        r_combos = [zero_pt] * 64
        u_arr = [None] * 64
        for m in range(1, 64):
            lsb = m & -m
            j = lsb.bit_length() - 1
            r_combos[m] = add_fn(r_combos[m ^ lsb], r_step_pts[j])
            u_arr[m] = wht_64(F, sqr_64(F, prev_push(r_combos[m])))

        s_root_nz = [F.sqrt(a_dual[i]) for i in nonzero_indices]
        assert all(x is not None and not F.is_zero(x) for x in s_root_nz)
        inv_s_nz = F.batch_inv(s_root_nz)
        s_root = [F.zero] * 64
        inv_s_root = [F.zero] * 64
        for pos, idx in enumerate(nonzero_indices):
            s_root[idx] = s_root_nz[pos]
            inv_s_root[idx] = inv_s_nz[pos]

        n_vars = n_nz + n_b + 63
        eq_rows = []
        for m in range(1, 64):
            c_m = None
            for i in nonzero_indices:
                t = i ^ m
                pos_t = nz_pos[t]
                if pos_t is None:
                    continue
                pos_i = nz_pos[i]
                r_val = F.mul(u_arr[m][i], F.mul(inv_s_root[i], inv_s_root[t]))
                if c_m is None:
                    c_m = r_val
                    sig = 0
                elif r_val == c_m:
                    sig = 0
                elif r_val == F.neg(c_m):
                    sig = 1
                else:
                    raise AssertionError(f"Non-sign ratio in 6D gluing step {step_idx} U[{m}] at i={i}!")
                row = (1 << pos_i) ^ (1 << pos_t)
                for b_idx, (r, s) in enumerate(sym_pairs):
                    if r == s:
                        cond = ((m >> r) & 1) and ((i >> r) & 1)
                    else:
                        cond = (((m >> s) & 1) and ((i >> r) & 1)) ^ (((m >> r) & 1) and ((i >> s) & 1))
                    if cond:
                        row ^= (1 << (n_nz + b_idx))
                row |= (1 << (n_nz + n_b + (m - 1)))
                eq_rows.append((row, sig))

        sol = _solve_f2_linear_int(eq_rows, n_vars)
        assert sol is not None, f"6D gluing F_2 linear system unsolvable at step {step_idx}!"
        b_mat = [[0] * 6 for _ in range(6)]
        for b_idx, (r, s) in enumerate(sym_pairs):
            bit = (sol >> (n_nz + b_idx)) & 1
            b_mat[r][s] = b_mat[s][r] = bit
        u_phases = precompute_u_phases_6d(b_mat)

        tilde_a_orig = [F.zero] * 64
        inv_tilde_nz = [F.zero] * 64
        for pos, idx in enumerate(nonzero_indices):
            if (sol >> pos) & 1:
                tilde_a_orig[idx] = F.neg(s_root[idx])
                inv_tilde_nz[idx] = F.neg(inv_s_root[idx])
            else:
                tilde_a_orig[idx] = s_root[idx]
                inv_tilde_nz[idx] = inv_s_root[idx]

        def bm_dot_i(m, i):
            s_bit = 0
            for r in range(6):
                if (i >> r) & 1:
                    bm_r = 0
                    for c in range(6):
                        if b_mat[r][c] and ((m >> c) & 1):
                            bm_r ^= 1
                    s_bit ^= bm_r
            return s_bit

        null_next = norm_proj_64(F, wht_64(F, apply_u_phases_6d(F, u_phases, tilde_a_orig)))
        if verbose:
            print(f"    [6D-Kani] Step {step_idx} gluing done (n_zero_A_dual={len(zero_indices)}/64)")

        cache = {}
        def push_next(pt):
            if pt in cache:
                return cache[pt]
            th_p = prev_push(pt)
            h_p = wht_64(F, sqr_64(F, th_p))
            t_orig = [F.zero] * 64
            for idx in nonzero_indices:
                t_orig[idx] = F.mul(h_p[idx], inv_tilde_nz[idx])
            for z_idx in zero_indices:
                filled = False
                for m in range(1, 64):
                    if nz_pos[z_idx ^ m] is None:
                        continue
                    i0 = next((ii for ii in nonzero_indices if nz_pos[ii ^ m] is not None and not F.is_zero(t_orig[ii])), None)
                    if i0 is None:
                        continue
                    pm = add_fn(pt, r_combos[m])
                    mm = sub_fn(pt, r_combos[m])
                    h_pm = wht_64(F, mul_64(F, prev_push(pm), prev_push(mm)))
                    d0 = F.neg(tilde_a_orig[i0 ^ m]) if bm_dot_i(m, i0) else tilde_a_orig[i0 ^ m]
                    dz = F.neg(tilde_a_orig[z_idx ^ m]) if bm_dot_i(m, z_idx) else tilde_a_orig[z_idx ^ m]
                    mu = F.div(h_pm[i0], F.mul(t_orig[i0], d0))
                    t_orig[z_idx] = F.div(h_pm[z_idx], F.mul(mu, dz))
                    filled = True
                    break
                assert filled, f"Failed to fill zero index {z_idx} in 6D gluing step {step_idx}!"
            res = norm_proj_64(F, wht_64(F, apply_u_phases_6d(F, u_phases, t_orig)))
            cache[pt] = res
            return res

        return null_next, push_next

    base_cache = {}
    def push_base(pt):
        if pt not in base_cache:
            base_cache[pt] = apply_weil_sp12(F, ops_glue, theta_prod_fn(pt))
        return base_cache[pt]

    push_cur = push_base
    glue_step = 0
    null_c = None
    while glue_step < e_kani - 1:
        glue_step += 1
        r_step = [mul_fn(1 << (e_kani - glue_step), K) for K in k_lift_6]
        null_c, push_cur = step_gluing(push_cur, r_step, glue_step)
        a_check = wht_64(F, sqr_64(F, null_c))
        if all(not F.is_zero(x) for x in a_check):
            break

    t_c = [push_cur(pt) for pt in k_lift_6]
    p_c = [push_cur(pt) for pt in push_extra]

    # Steps (glue_step + 1)..e_kani: Balanced-tree generic loop in P^{63}(F_{p^2})!
    stack = [(t_c, e_kani - (glue_step + 1))]
    for s in range(glue_step + 1, e_kani + 1):
        a_cur = wht_64(F, sqr_64(F, null_c))
        assert all(not F.is_zero(x) for x in a_cur), f"Zero dual null at step s={s}!"
        cur_dbls = stack[-1][1]
        if cur_dbls > 0:
            inv128 = F.batch_inv(a_cur + null_c)
            inv_a_cur = inv128[:64]
            inv_null = inv128[64:]
            cur_t = list(stack[-1][0])
            rem = cur_dbls
            while rem > 0:
                k_dbl = _optimal_tree_split_6d(rem)
                for _ in range(k_dbl):
                    cur_t = [_theta6_double_fast(F, inv_null, inv_a_cur, pt) for pt in cur_t]
                cur_t = [norm_proj_64(F, pt) for pt in cur_t]
                rem -= k_dbl
                stack.append((cur_t, rem))
        else:
            inv_a_cur = F.batch_inv(a_cur)

        r_cur, rem_d = stack.pop()
        assert rem_d == 0
        is_last = (s == e_kani)

        # 6-sqrt + 1-inv algebraic propagation!
        u_arr_g = [wht_64(F, sqr_64(F, r_cur[j])) for j in range(6)]
        s_root_g = [F.zero] * 64
        inv_s_root_g = [F.zero] * 64
        s_root_g[0] = F.one
        inv_s_root_g[0] = F.one
        a0 = a_cur[0]
        inv_a0 = inv_a_cur[0]

        u0s = []
        for j in range(6):
            bit = 1 << j
            sr = F.sqrt(F.mul(a_cur[bit], inv_a0))
            assert sr is not None and not F.is_zero(sr), f"Sqrt failed at step s={s}!"
            s_root_g[bit] = sr
            inv_s_root_g[bit] = F.mul(F.mul(sr, a0), inv_a_cur[bit])
            assert not F.is_zero(u_arr_g[j][0])
            u0s.append(u_arr_g[j][0])
        inv_u0s = F.batch_inv(u0s)
        inv_cj = [F.mul(s_root_g[1 << j], inv_u0s[j]) for j in range(6)]

        # Propagate weights 2..6 in increasing popcount order (ZERO sqrts, ZERO invs!)
        by_pop = [[] for _ in range(7)]
        for i in range(64):
            by_pop[bin(i).count("1")].append(i)
        for w in range(2, 7):
            for i in by_pop[w]:
                lsb = i & -i
                j = lsb.bit_length() - 1
                prev = i ^ lsb
                sr = F.mul(F.mul(u_arr_g[j][prev], inv_cj[j]), inv_s_root_g[prev])
                assert F.sqr(sr) == F.mul(a_cur[i], inv_a0), f"Alg prop failed at s={s}, i={i}!"
                s_root_g[i] = sr
                inv_s_root_g[i] = F.mul(F.mul(sr, a0), inv_a_cur[i])

        n_b_g = 36 if is_last else 21
        n_vars_g = 64 + n_b_g + 6
        eq_g = []
        for j in range(6):
            uj = u_arr_g[j]
            bit = 1 << j
            c_j = None
            for i in range(64):
                t = i ^ bit
                if i > t:
                    continue
                inv_pair = F.mul(inv_s_root_g[i], inv_s_root_g[t])
                for idx in (i, t):
                    r_val = F.mul(uj[idx], inv_pair)
                    if c_j is None:
                        c_j = r_val
                        sig = 0
                    elif r_val == c_j:
                        sig = 0
                    elif r_val == F.neg(c_j):
                        sig = 1
                    else:
                        raise AssertionError(f"Non-sign ratio in 6D generic s={s} j={j} idx={idx}!")
                    row = (1 << i) ^ (1 << t)
                    if is_last:
                        for r in range(6):
                            if (idx >> r) & 1:
                                row ^= (1 << (64 + r * 6 + j))
                    else:
                        for b_idx, (r, ss) in enumerate(sym_pairs):
                            if r == ss:
                                cond = (r == j) and ((idx >> r) & 1)
                            else:
                                cond = ((ss == j) and ((idx >> r) & 1)) ^ ((r == j) and ((idx >> ss) & 1))
                            if cond:
                                row ^= (1 << (64 + b_idx))
                    row |= (1 << (64 + n_b_g + j))
                    eq_g.append((row, sig))

        sol_g = _solve_f2_linear_int(eq_g, n_vars_g)
        assert sol_g is not None, f"6D generic F_2 solve failed at step s={s}!"

        tilde_orig = [
            F.neg(s_root_g[i]) if ((sol_g >> i) & 1) else s_root_g[i]
            for i in range(64)
        ]
        inv_tilde_g = [
            F.neg(inv_s_root_g[i]) if ((sol_g >> i) & 1) else inv_s_root_g[i]
            for i in range(64)
        ]

        if is_last:
            null_c = norm_proj_64(F, wht_64(F, tilde_orig))
            p_final = []
            for pt in p_c:
                hp = wht_64(F, sqr_64(F, pt))
                t_orig = [F.mul(hp[i], inv_tilde_g[i]) for i in range(64)]
                p_final.append(norm_proj_64(F, wht_64(F, t_orig)))
            p_c = p_final
            break

        b_mat_g = [[0] * 6 for _ in range(6)]
        for b_idx, (r, ss) in enumerate(sym_pairs):
            bit = (sol_g >> (64 + b_idx)) & 1
            b_mat_g[r][ss] = b_mat_g[ss][r] = bit
        u_ph_g = precompute_u_phases_6d(b_mat_g)
        null_c = norm_proj_64(F, wht_64(F, apply_u_phases_6d(F, u_ph_g, tilde_orig)))

        new_stack = []
        for pts6, rem_old in stack:
            new_pts = []
            for pt in pts6:
                hp = wht_64(F, sqr_64(F, pt))
                t_orig = [F.mul(hp[i], inv_tilde_g[i]) for i in range(64)]
                new_pts.append(norm_proj_64(F, wht_64(F, apply_u_phases_6d(F, u_ph_g, t_orig))))
            new_stack.append((new_pts, rem_old - 1))
        stack = new_stack

        new_p = []
        for pt in p_c:
            hp = wht_64(F, sqr_64(F, pt))
            t_orig = [F.mul(hp[i], inv_tilde_g[i]) for i in range(64)]
            new_p.append(norm_proj_64(F, wht_64(F, apply_u_phases_6d(F, u_ph_g, t_orig))))
        p_c = new_p

    m_split, n_van = find_splitting_sp12(F, null_c)
    if m_split is None:
        return null_c, None, n_van, None, None, [], []
    ops_sp = decompose_sp12_f2(m_split)
    null_sp = norm_proj_64(F, apply_weil_sp12(F, ops_sp, null_c))
    th_c1, th_c2 = extract_product_factors_6d(F, null_sp)
    p_c1, p_c2 = [], []
    for pt in p_c:
        pt_sp = norm_proj_64(F, apply_weil_sp12(F, ops_sp, pt))
        q1, q2 = extract_product_factors_6d(F, pt_sp)
        p_c1.append(q1)
        p_c2.append(q2)
    return null_c, m_split, n_van, th_c1, th_c2, p_c1, p_c2


def o7_mod2_pow3(n):
    """Given n = (c0, c1, c2) in (O_7^+/2)^* = F_8^*, compute s^{-1} = n^3 mod 2 (so s^2 * n == 1 mod 2)."""
    def mul2(a, b):
        r = klpt.o7_mul(a, b)
        return (r[0] & 1, r[1] & 1, r[2] & 1)
    a1 = (n[0] & 1, n[1] & 1, n[2] & 1)
    a2 = mul2(a1, a1)
    return mul2(a2, a1)


def _mat3_inv_f2(m):
    aug = [[m[r][c] & 1 for c in range(3)] + [1 if r == c else 0 for c in range(3)] for r in range(3)]
    for col in range(3):
        piv = next((r for r in range(col, 3) if aug[r][col] == 1), None)
        if piv is None:
            return None
        aug[col], aug[piv] = aug[piv], aug[col]
        for r in range(3):
            if r != col and aug[r][col] == 1:
                for j in range(6):
                    aug[r][j] ^= aug[col][j]
    return [row[3:] for row in aug]


def _mat3_mul_f2(a, b):
    return [[sum(a[r][k] & b[k][c] for k in range(3)) & 1 for c in range(3)] for r in range(3)]


def decompose_sp6_f2(m_in):
    """Exact Bruhat/Klingen decomposition of ANY M in Sp_6(F_2) acting on P^7."""
    cur = [row[:] for row in m_in]
    ops_left = []
    found_s = next(
        (s_mask for s_mask in range(8)
         if _mat3_inv_f2([cur[3 + r][:3] if ((s_mask >> r) & 1) else cur[r][:3] for r in range(3)]) is not None),
        None,
    )
    if found_s is None:
        fixed = False
        for i in range(3):
            for j in range(i, 3):
                sym = [[0] * 3 for _ in range(3)]
                sym[i][j] = sym[j][i] = 1
                cand = [row[:] for row in cur]
                for r in range(3):
                    for c in range(6):
                        cand[r][c] ^= sum(sym[r][k] & cur[3 + k][c] for k in range(3)) & 1
                for s_mask in range(8):
                    a_try = [cand[3 + r][:3] if ((s_mask >> r) & 1) else cand[r][:3] for r in range(3)]
                    if _mat3_inv_f2(a_try) is not None:
                        ops_left.append(("U", sym))
                        if s_mask != 0:
                            ops_left.append(("HS", s_mask))
                            cand2 = [row[:] for row in cand]
                            for r in range(3):
                                if (s_mask >> r) & 1:
                                    cand2[r], cand2[3 + r] = cand[3 + r][:], cand[r][:]
                            cand = cand2
                        cur = cand
                        fixed = True
                        break
                if fixed:
                    break
            if fixed:
                break
        assert fixed, "Failed to decompose Sp_6(F_2) matrix!"
    elif found_s != 0:
        ops_left.append(("HS", found_s))
        nxt = [row[:] for row in cur]
        for r in range(3):
            if (found_s >> r) & 1:
                nxt[r], nxt[3 + r] = cur[3 + r][:], cur[r][:]
        cur = nxt

    a_blk = [cur[r][:3] for r in range(3)]
    b_blk = [cur[r][3:] for r in range(3)]
    c_blk = [cur[3 + r][:3] for r in range(3)]
    a_inv = _mat3_inv_f2(a_blk)
    s1 = _mat3_mul_f2(c_blk, a_inv)
    s2 = _mat3_mul_f2(a_inv, b_blk)
    ops = list(reversed(ops_left))
    if any(s1[r][c] for r in range(3) for c in range(3)):
        ops.append(("L", s1))
    if not all(a_blk[r][c] == (1 if r == c else 0) for r in range(3) for c in range(3)):
        ops.append(("A", a_blk))
    if any(s2[r][c] for r in range(3) for c in range(3)):
        ops.append(("U", s2))
    return ops


def apply_weil_op_3d(F, op, vec):
    kind, data = op
    if kind == "HS":
        a = list(vec)
        for k in range(3):
            if (data >> k) & 1:
                step = 1 << k
                for i in range(0, 8, 2 * step):
                    for j in range(i, i + step):
                        u, v = a[j], a[j + step]
                        a[j] = F.add(u, v)
                        a[j + step] = F.sub(u, v)
        return a
    elif kind == "A":
        at = [[data[c][r] for c in range(3)] for r in range(3)]
        out = [F.zero] * 8
        for y in range(8):
            x = 0
            for r in range(3):
                bit = 0
                for c in range(3):
                    if at[r][c] and ((y >> c) & 1):
                        bit ^= 1
                x |= (bit << r)
            out[y] = vec[x]
        return out
    elif kind == "U":
        out = [F.zero] * 8
        for x in range(8):
            quad = 0
            for r in range(3):
                if ((x >> r) & 1) and data[r][r]:
                    quad += 1
                for c in range(r + 1, 3):
                    if ((x >> r) & 1) and ((x >> c) & 1) and data[r][c]:
                        quad += 2
            q = quad & 3
            v = vec[x]
            if q == 0:
                out[x] = v
            elif q == 1:
                out[x] = ((-v[1]) % F.p, v[0])
            elif q == 2:
                out[x] = F.neg(v)
            else:
                out[x] = (v[1], (-v[0]) % F.p)
        return out
    elif kind == "L":
        return F.wht8(apply_weil_op_3d(F, ("U", data), F.wht8(vec)))
    raise ValueError(kind)


def apply_weil_sp6(F, ops, vec):
    cur = list(vec)
    for op in reversed(ops):
        cur = apply_weil_op_3d(F, op, cur)
    return cur


# ============================================================================
# 6. Kani6DEngine on E_0^3 x E_0^3 (Full Order-2^f Evaluation + Qlapoti)
# ============================================================================
class Kani6DEngine:
    def __init__(self, p):
        self.p = p
        self.E3 = o7i.E0Threefold(p)
        self.F = self.E3.F
        self.F4 = Fp4Ctx(self.F)
        # Precompute R_r = ((i + pi)/2)(G_r) in E_0(F_{p^2})[2^f] ONCE!
        self.H1_4 = self.F4.ec_half(self.E3.G1)
        self.H2_4 = self.F4.ec_half(self.E3.G2)
        self.R1_ij = self._eval_half_ij_from_H(self.H1_4, self.E3.G1)
        self.R2_ij = self._eval_half_ij_from_H(self.H2_4, self.E3.G2)
        sh2 = self.E3.f - 1
        std_b = [self.E3.mul3(1 << sh2, self.act_o0_on_basis((2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0), j)) for j in range(6)]
        self.b_flat_e0 = [m + n for m, n in (g3_2tor_bits(self.F, self.E3.u0, self.E3.theta_h7(pt)) for pt in std_b)]
        self.B_mat_e0 = [[self.b_flat_e0[c][r] for c in range(6)] for r in range(6)]

    def _eval_half_ij_from_H(self, H, G):
        F, F4 = self.F, self.F4
        R = F4.ec_add(F4.ec_act_i(H), F4.ec_act_pi(H))
        assert R is not None and F.is_zero(R[0][1]) and F.is_zero(R[1][1])
        R_fp2 = (R[0][0], R[1][0])
        assert self.E3.dbl(R_fp2) == self.E3.add(self.E3.act_i(G), self.E3.act_pi(G))
        return R_fp2

    def act_o0_on_basis(self, v2x, p_idx):
        """
        Evaluate ANY q in O_0 (2x-form v2x) on the 6-element O_7^+-basis of E_0^3[2^f]:
          p_idx in 0,1,2 -> (G1, 0, 0), Phi(G1, 0, 0), Phi^2(G1, 0, 0)
          p_idx in 3,4,5 -> (G2, 0, 0), Phi(G2, 0, 0), Phi^2(G2, 0, 0).
        """
        E3 = self.E3
        u = klpt.x2_to_o0(v2x)
        assert u is not None
        mod = 1 << E3.f
        u = tuple(x % mod for x in u)

        G = E3.G1 if p_idx < 3 else E3.G2
        R = self.R1_ij if p_idx < 3 else self.R2_ij
        k_phi = p_idx % 3

        def eval_o7_on_G(c3, pt_G):
            # c3[0]*(pt_G,0,0) + c3[1]*(-pt_G,pt_G,0) + c3[2]*(2*pt_G,-pt_G,pt_G)
            x0 = (c3[0] - c3[1] + 2 * c3[2]) % mod
            x1 = (c3[1] - c3[2]) % mod
            x2 = c3[2] % mod
            return (E3.mul(x0, pt_G), E3.mul(x1, pt_G), E3.mul(x2, pt_G))

        pa = eval_o7_on_G(u[0:3], G)
        pb = tuple(E3.act_i(x) for x in eval_o7_on_G(u[3:6], G))
        pc = eval_o7_on_G(u[6:9], R)
        G_p_iR = E3.add(G, E3.act_i(R))
        pd = eval_o7_on_G(u[9:12], G_p_iR)
        res = E3.add3(E3.add3(pa, pb), E3.add3(pc, pd))
        for _ in range(k_phi):
            res = E3.phi3(res)
        return res

    def evaluate_kani_6d_from_e0(self, n1, theta_2x, e_kani, push_A0_pts=None, verbose=True):
        """
        Execute 6D level-2 theta (2^{e_kani})^6-isogeny F : E_0^6 -> A_1 x A_2
        with ker(F) = {(n1*P, theta(P)) : P in E_0^3[2^{e_kani}]}!
        Uses e_kani <= f - 1 (100% F_{p^2}, ZERO F_{p^4}!).
        """
        if push_A0_pts is None:
            push_A0_pts = []
        E3, F = self.E3, self.F
        assert e_kani <= E3.f - 1, f"Use e_kani <= f-1={E3.f-1} for pure F_{{p^2}}!"
        sh = E3.f - (e_kani + 1)

        n1_2x = klpt.o7_quat_to_2x(n1, (0, 0, 0), (0, 0, 0), (0, 0, 0))
        k_lift_6 = []
        for p_idx in range(6):
            a_pt = self.act_o0_on_basis(n1_2x, p_idx)
            b_pt = self.act_o0_on_basis(theta_2x, p_idx)
            if sh > 0:
                a_pt = E3.mul3(1 << sh, a_pt)
                b_pt = E3.mul3(1 << sh, b_pt)
            k_lift_6.append((a_pt, b_pt))

        def add_6(P, Q):
            return (E3.add3(P[0], Q[0]), E3.add3(P[1], Q[1]))

        def sub_6(P, Q):
            return (E3.sub3(P[0], Q[0]), E3.sub3(P[1], Q[1]))

        def mul_6(n, P):
            return (E3.mul3(n, P[0]), E3.mul3(n, P[1]))

        r1_pts = [mul_6(1 << (e_kani - 1), K) for K in k_lift_6]
        k1_pts = [mul_6(2, R) for R in r1_pts]
        k1_vecs = []
        for a_pt, b_pt in k1_pts:
            assert E3.mul3(2, a_pt) == (None, None, None)
            assert E3.mul3(2, b_pt) == (None, None, None)
            va = E3.theta_h7(a_pt)
            vb = E3.theta_h7(b_pt)
            ma, na = g3_2tor_bits(F, E3.u0, va)
            mb, nb = g3_2tor_bits(F, E3.u0, vb)
            k1_vecs.append(ma + mb + na + nb)

        def theta_prod_e0(pt):
            t1 = E3.theta_h7(pt[0])
            t2 = E3.theta_h7(pt[1])
            out = [None] * 64
            for u2 in range(8):
                for u1 in range(8):
                    out[u1 + 8 * u2] = F.mul(t1[u1], t2[u2])
            return out

        push_extra_6 = [(pt, (None, None, None)) for pt in push_A0_pts]
        return run_generic_6d_kani(
            F, theta_prod_e0, add_6, sub_6, mul_6, k1_vecs, k_lift_6, e_kani,
            push_extra=push_extra_6, verbose=verbose
        )

    def align_h7_frame(self, th_c, p_c, extra_pts=()):
        """
        Deterministically align any 6D-Kani split factor (th_c, p_c[:6]) to the
        canonical H_7 quartic frame using the pushed E_0^3[2] O_7^+-basis!
        Returns (th_aligned, ops_sp6, extra_aligned).
        """
        F = self.F
        c_flat = [m + n for m, n in (g3_2tor_bits(F, th_c, pt) for pt in p_c[:6])]
        C_inv = mat6_inv_f2([[c_flat[c][r] for c in range(6)] for r in range(6)])
        assert C_inv is not None
        M6 = mat6_mul_f2(self.B_mat_e0, C_inv)
        ops6 = decompose_sp6_f2(M6)
        th_aligned = o7i.norm_proj8(F, apply_weil_sp6(F, ops6, th_c))
        extra_aligned = [o7i.norm_proj8(F, apply_weil_sp6(F, ops6, pt)) for pt in extra_pts]
        return th_aligned, ops6, extra_aligned

    def evaluate_kani_6d_from_e0_aligned(self, n1, theta_2x, e_kani, push_A0_pts=None, verbose=True):
        """
        Evaluate 6D-Kani from E_0^3 x E_0^3 AND align both split factors onto H_7
        so check_full10(th_c1_aligned) == True and check_full10(th_c2_aligned) == True!
        """
        if push_A0_pts is None:
            push_A0_pts = []
        u_sc = o7_mod2_pow3(n1)
        u_sc_2x = klpt.o7_quat_to_2x(u_sc, (0, 0, 0), (0, 0, 0), (0, 0, 0))
        sh2 = self.E3.f - 1
        b2_scaled = [self.E3.mul3(1 << sh2, self.act_o0_on_basis(u_sc_2x, j)) for j in range(6)]
        all_push = b2_scaled + list(push_A0_pts)
        null_c, m_sp, n_van, th_c1, th_c2, p_c1, p_c2 = self.evaluate_kani_6d_from_e0(
            n1, theta_2x, e_kani, push_A0_pts=all_push, verbose=verbose
        )
        if m_sp is None:
            return None
        th1_a, ops1, ex1 = self.align_h7_frame(th_c1, p_c1[:6], p_c1[6:])
        th2_a, ops2, ex2 = self.align_h7_frame(th_c2, p_c2[:6], p_c2[6:])
        return {
            "null_c": null_c,
            "m_split": m_sp,
            "n_van": n_van,
            "th1_raw": th_c1,
            "th2_raw": th_c2,
            "th1_h7": th1_a,
            "th2_h7": th2_a,
            "ops1": ops1,
            "ops2": ops2,
            "pushed1_h7": ex1,
            "pushed2_h7": ex2,
        }


def sample_2power_ideal_with_qlapoti(e_walk, e_kani, p, rng, nu_cap=0.62, max_tries=60):
    """Sample a random primitive 2^{e_walk}-ideal with verified O_7^+-Qlapoti decomposition."""
    sp = math.sqrt(p)
    norm_K = (1 << e_walk, 0, 0)
    for tries in range(1, max_tries + 1):
        H_K, _ = klpt.random_primitive_2power_ideal_o7(e_walk, p, rng)
        vecs_K = [klpt.o0_to_2x(row) for row in H_K]
        G_K = [[klpt.q_gram_entry_2x(vecs_K[i], vecs_K[j], p) for j in range(12)] for i in range(12)]
        red_K = klpt.exact_integer_lll([list(v) for v in vecs_K], G_K)
        ok = False
        for i in range(12):
            nv = klpt.o7_div_exact(klpt.q_nrd_2x(red_K[i], p), norm_K)
            if nv is not None and klpt.o7_is_tot_pos(nv) and (klpt.o7_norm(nv) & 1) == 1:
                nb, _, _, _, _ = klpt.o7_balance_tot_pos(nv)
                if (klpt.o7_tr(nb) / 3.0) / sp <= nu_cap:
                    ok = True
                    break
        if not ok:
            continue
        qres = qlapoti_o7_solve(H_K, norm_K, e_kani, p, max_nu=8, max_alphas=10, max_mu=30, n_offs=800)
        if qres is not None:
            return H_K, qres, tries
    return None


# ============================================================================
# 7. Verification Suite: Toy (p=8191, p=20479) + Crypto P127_C1 & P130_C11!
# ============================================================================
def run_verification():
    print("=" * 95)
    print("PART 1A: 6D-KANI IN P^{63} (WHT-64) + H_7 FRAME ALIGNMENT + O_7^+-QLAPOTI")
    print("=" * 95)

    for label, p, e_walk, e_kani, nu_cap in [
        ("P13_SPLIT (2^13-1)", P13_SPLIT, 10, 12, None),
        ("P15_INERT (5*2^12-1)", P15_INERT, 10, 11, None),
        ("P127_C1 (2^127-1, 127b)", P127_C1, 120, 126, None),
        ("P130_C11 (11*2^126-1, 130b)", P130_C11, 120, 125, 0.58),
    ]:
        print(f"\n--- Testing {label}: walk e={e_walk}, 6D-Kani e_kani={e_kani} ---")
        k6 = Kani6DEngine(p)
        rng = random.Random(1 if p == P127_C1 else (20261213 + (p & 0xFFFF)))
        norm_I = (1 << e_walk, 0, 0)

        t_q0 = time.perf_counter()
        if nu_cap is None:
            H_I, _ = klpt.random_primitive_2power_ideal_o7(e_walk, p, rng)
            qres = qlapoti_o7_solve(H_I, norm_I, e_kani, p, max_nu=12, max_alphas=15)
            tries = 1
        else:
            sres = sample_2power_ideal_with_qlapoti(e_walk, e_kani, p, rng, nu_cap=nu_cap)
            assert sres is not None, f"Sample Qlapoti failed on {label}!"
            H_I, qres, tries = sres
        t_q_ms = (time.perf_counter() - t_q0) * 1000.0
        assert qres is not None, f"O_7^+-Qlapoti failed on {label}!"
        print(f"  O_7^+-Qlapoti PASS ({t_q_ms:.1f} ms, tries={tries}): N(mu)={qres['M']}, mu={qres['mu']}, tr(nu)={klpt.o7_tr(qres['nu']).bit_length()}b")

        t_w0 = time.perf_counter()
        w_res = k6.E3.ideal_to_isogeny_h7(H_I, e_walk, verify_all_steps=False)
        t_w_ms = (time.perf_counter() - t_w0) * 1000.0
        dig_expected = w_res["digest"]
        print(f"  Direct WHT-16 IdealToIsogeny ({e_walk} steps): {t_w_ms:.1f} ms")

        t_k0 = time.perf_counter()
        kres = k6.evaluate_kani_6d_from_e0_aligned(
            qres["n1"], qres["theta_2x"], e_kani, verbose=True
        )
        t_k_ms = (time.perf_counter() - t_k0) * 1000.0
        assert kres is not None and kres["n_van"] == 784, f"Expected 784 zeros"
        th1_h7, th2_h7 = kres["th1_h7"], kres["th2_h7"]
        assert o7i.check_4eq(k6.F, th1_h7) and o7i.check_full10(k6.F, th1_h7)
        assert o7i.check_4eq(k6.F, th2_h7) and o7i.check_full10(k6.F, th2_h7)
        dig1 = o7i.vertex_digest_sp6(k6.F, th1_h7)
        dig2 = o7i.vertex_digest_sp6(k6.F, th2_h7)
        hit1 = (dig1 == dig_expected)
        hit2 = (dig2 == dig_expected)
        assert hit1 or hit2, "6D-Kani codomain digest mismatch!"
        zt1 = o7i.count_zero_thetas(k6.F, th1_h7)
        zt2 = o7i.count_zero_thetas(k6.F, th2_h7)
        print(f"  >>> {label} 6D-Kani P^{{63}} + H_7 Frame PASS ({t_k_ms:.1f} ms): n_van={kres['n_van']}/2080, check_full10=(True,True), zt=({zt1},{zt2}), Sp_6(Z) match=({hit1}, {hit2})!! <<<")


if __name__ == "__main__":
    run_verification()
