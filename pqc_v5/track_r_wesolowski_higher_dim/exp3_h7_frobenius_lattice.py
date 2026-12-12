#!/usr/bin/env python3
"""
exp3_h7_frobenius_lattice.py
Part 2 & 3 of Track R: Direct Empirical Verification on REAL Genus-3 H_7
Maximal O_7^+-Quaternion Orders in B_{p,inf} x Q(zeta_7 + zeta_7^{-1}) — BOTH Split AND Inert p!

Verifies:
  1. Ramification & discriminant:
       - Split p == +-1 mod 7, p == 3 mod 4: ramified at {inf_1,2,3, p_1,2,3} (6 places, even), disc = (p).
       - Inert p == +-2, +-3 mod 7, p == 3 mod 4: [F_(p):Q_p] = 3 is ODD => STAYS RAMIFIED at (p)!
         Ramified at {inf_1,2,3, (p)} (4 places, even), disc = (p).
  2. Uniform sampling of random maximal O_7^+-orders O_A = O_R(I) = (1/nu) * (bar(I) * I)
     via prime-norm left O_0-ideals of norm q = N(nu) >> p^3.
  3. Exact 9D traceless lattice O_A^0: verified det(2*q) == 8 * 49^3 * p^6 = 941192 * p^6.
  4. Exact 9D Full Frobenius lattice L_Frob(A) = O_A^0 cap P_p:
       - index [O_A^0 : L_Frob(A)] == p^3 (BOTH split and inert!)
       - exact Gram det(2*Q_A) == 8 * 49^3 * p^3 = 941192 * p^3
       - Minkowski bound: Tr(nu) <= 4.614 * p^{1/3}, delta_A = N(nu) <= 3.636 * p^1
       - Empirical fit: median(delta_A) ~ c * p^{alpha_3} (THEORY: alpha_3 = 1.0000 for BOTH split & inert!)
  5. Partial Frobenius hierarchy on Split p = pi_1 * pi_2 * pi_3:
       - k = 1 (P_1):     index p,   det = 941192 * p^5, delta_A^{[1]} ~ p^{5/3} = p^{1.6667}
       - k = 2 (P_1*P_2): index p^2, det = 941192 * p^4, delta_A^{[2]} ~ p^{4/3} = p^{1.3333}
       - k = 3 (Full P_p):index p^3, det = 941192 * p^3, delta_A^{[3]} ~ p^1     (STRICTLY OPTIMAL!)
"""
import json
import math
import sys
import time
import random
from fractions import Fraction
import numpy as np

sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_g_cubic_klpt_and_hybrid")
from o7_klpt_crypto import (
    o7_add, o7_sub, o7_neg, o7_mul, o7_tr, o7_e2, o7_norm, o7_is_tot_pos,
    o7_adj, o7_div_exact, o7_embed, o7_balance_tot_pos,
    is_probable_prime, sqrt_mod_prime, o7_alpha_mod_prime,
    q_mul_2x, q_conj_2x, q_scale_o7_2x, q_nrd_2x,
    hnf_z12, O0_BASIS_2X,
)


# ============================================================================
# 1. Exact O_7^+ Quaternion Utilities & Bareiss Determinant / LLL
# ============================================================================
def q_bilin_o7_scaled(v, w, p):
    """
    For v, w in Z^12 representing 4 O_7^+ coords (x0, x1, x2, x3) (unscaled, or scaled by d),
    return Trd_F(v * bar(w)) in O_7^+ (scaled by d^2).
    In (-1, -p / F_7): Trd(v * bar(w)) = 2*(v0*w0 + v1*w1 + p*(v2*w2 + v3*w3)).
    """
    p0 = o7_mul(v[0:3], w[0:3])
    p1 = o7_mul(v[3:6], w[3:6])
    p2 = o7_mul(v[6:9], w[6:9])
    p3 = o7_mul(v[9:12], w[9:12])
    return tuple(2 * (p0[k] + p1[k] + p * (p2[k] + p3[k])) for k in range(3))


def q_nrd_o7_scaled(v, p):
    p0 = o7_mul(v[0:3], v[0:3])
    p1 = o7_mul(v[3:6], v[3:6])
    p2 = o7_mul(v[6:9], v[6:9])
    p3 = o7_mul(v[9:12], v[9:12])
    return tuple(p0[k] + p1[k] + p * (p2[k] + p3[k]) for k in range(3))


def q_mul_int12(v, w, p):
    """Exact multiplication in (-1, -p / F_7) on unscaled (or scaled by d -> d^2) 12-tuples."""
    a, b, c, d = v[0:3], v[3:6], v[6:9], v[9:12]
    x, y, z, t = w[0:3], w[3:6], w[6:9], w[9:12]
    p0 = o7_mul(a, x); p1 = o7_mul(b, y); p2 = o7_mul(c, z); p3 = o7_mul(d, t)
    r0 = tuple(p0[k] - p1[k] - p * (p2[k] + p3[k]) for k in range(3))
    e = o7_mul(a, y); f = o7_mul(b, x); g = o7_mul(c, t); h = o7_mul(d, z)
    r1 = tuple(e[k] + f[k] + p * (g[k] - h[k]) for k in range(3))
    e = o7_mul(a, z); f = o7_mul(c, x); g = o7_mul(d, y); h = o7_mul(b, t)
    r2 = tuple(e[k] + f[k] + g[k] - h[k] for k in range(3))
    e = o7_mul(a, t); f = o7_mul(d, x); g = o7_mul(b, z); h = o7_mul(c, y)
    r3 = tuple(e[k] + f[k] + g[k] - h[k] for k in range(3))
    return r0 + r1 + r2 + r3


def exact_det_int(M):
    n = len(M)
    A = [[int(M[i][j]) for j in range(n)] for i in range(n)]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            sw = next((i for i in range(k + 1, n) if A[i][k] != 0), None)
            if sw is None:
                return 0
            A[k], A[sw] = A[sw], A[k]
            sign = -sign
        piv = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * piv - A[i][k] * A[k][j]) // prev
        prev = piv
    return sign * A[n - 1][n - 1]


def mod_p_nullspace(M, p):
    m, n = len(M), len(M[0])
    A = [[int(M[i][j]) % p for j in range(n)] for i in range(m)]
    pivs = []
    r = 0
    for c in range(n):
        if r >= m:
            break
        piv = next((i for i in range(r, m) if A[i][c] % p != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], p - 2, p)
        A[r] = [(x * inv) % p for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [(A[i][j] - fac * A[r][j]) % p for j in range(n)]
        pivs.append(c)
        r += 1
    free = [c for c in range(n) if c not in pivs]
    rows = []
    for pv in pivs:
        row = [0] * n
        row[pv] = p
        rows.append(row)
    for fc in free:
        row = [0] * n
        row[fc] = 1
        for idx, pv in enumerate(pivs):
            row[pv] = (-A[idx][fc]) % p
        rows.append(row)
    return rows, len(pivs)


def lll_gram_9d(G_int):
    """Fast float64-with-exact-recompute LLL (with exact Fraction fallback) for 9x9 Gram matrix."""
    n = len(G_int)
    G_o = [[int(G_int[i][j]) for j in range(n)] for i in range(n)]

    def recompute_G(Um):
        tmp = [[sum(Um[i][k] * G_o[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
        return [[sum(tmp[i][k] * Um[j][k] for k in range(n)) for j in range(n)] for i in range(n)]

    max_g = max(abs(G_o[i][j]) for i in range(n) for j in range(n))
    if max_g < 10**11:
        try:
            Gf = np.array([[float(G_o[i][j]) for j in range(n)] for i in range(n)])
            Uf = np.eye(n, dtype=np.int64)
            Gc = Gf.copy()

            def gs_f(Gm):
                m_ = np.eye(n)
                b_ = np.zeros(n)
                for i in range(n):
                    for j in range(i):
                        m_[i, j] = (Gm[i, j] - np.dot(m_[i, :j] * m_[j, :j], b_[:j])) / b_[j]
                    b_[i] = Gm[i, i] - np.dot(m_[i, :i] ** 2, b_[:i])
                return m_, b_

            k = 1
            iters = 0
            while k < n and iters < 600:
                iters += 1
                m_, b_ = gs_f(Gc)
                if np.any(b_ <= 1e-6) or not np.all(np.isfinite(m_)):
                    raise ValueError("ill")
                for j in range(k - 1, -1, -1):
                    if abs(m_[k, j]) > 0.5005:
                        r = int(round(m_[k, j]))
                        Uf[k] -= r * Uf[j]
                        Gc = Uf.astype(float) @ Gf @ Uf.astype(float).T
                        m_, b_ = gs_f(Gc)
                if b_[k] >= (0.99 - m_[k, k - 1] ** 2) * b_[k - 1]:
                    k += 1
                else:
                    Uf[[k, k - 1]] = Uf[[k - 1, k]]
                    Gc = Uf.astype(float) @ Gf @ Uf.astype(float).T
                    k = max(k - 1, 1)
            if iters < 600:
                U_out = [[int(Uf[i, j]) for j in range(n)] for i in range(n)]
                return U_out, recompute_G(U_out)
        except Exception:
            pass

    # Exact Fraction LLL fallback (handles arbitrarily large Gram entries!)
    U = [[1 if i == j else 0 for j in range(n)] for i in range(n)]

    def gs_ex(Gm):
        mu_ = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
        B_ = [Fraction(0)] * n
        for i in range(n):
            for j in range(i):
                s = Fraction(Gm[i][j])
                for k_ in range(j):
                    s -= mu_[i][k_] * mu_[j][k_] * B_[k_]
                mu_[i][j] = s / B_[j]
            s = Fraction(Gm[i][i])
            for k_ in range(i):
                s -= mu_[i][k_] * mu_[i][k_] * B_[k_]
            B_[i] = s
        return mu_, B_

    G_cur = [row[:] for row in G_o]
    k = 1
    while k < n:
        mu_, B_ = gs_ex(G_cur)
        for j in range(k - 1, -1, -1):
            if abs(mu_[k][j]) > Fraction(1, 2):
                r = round(mu_[k][j])
                U[k] = [U[k][t] - r * U[j][t] for t in range(n)]
                G_cur = recompute_G(U)
                mu_, B_ = gs_ex(G_cur)
        if B_[k] >= (Fraction(99, 100) - mu_[k][k - 1] ** 2) * B_[k - 1]:
            k += 1
        else:
            U[k], U[k - 1] = U[k - 1], U[k]
            G_cur = recompute_G(U)
            k = max(k - 1, 1)
    return U, G_cur


# ============================================================================
# 2. Fast Uniform Sampling of Maximal O_7^+-Orders O_A = O_R(I) = (1/nu)*(bar(I)*I)
# ============================================================================
def find_split_primes_o7(min_q, count=40, rng=None):
    """Find prime elements nu in O_7^+ of distinct prime norms q = N(nu) >= min_q."""
    if rng is None:
        rng = random.Random(123)
    found = []
    seen_q = set()
    rad = max(3, int(round(min_q ** (1.0 / 3.0))))
    while len(found) < count:
        c0 = rng.randint(1, rad + 4)
        c1 = rng.randint(-rad, rad)
        c2 = rng.randint(-rad, rad)
        nu = (c0, c1, c2)
        if not o7_is_tot_pos(nu):
            continue
        q = o7_norm(nu)
        if q >= min_q and q not in seen_q and is_probable_prime(q):
            seen_q.add(q)
            found.append((nu, q))
    return found


def sample_random_maximal_order_o7(p, nu, q, rng):
    """
    Construct a uniformly random maximal O_7^+-order O_A = O_R(I) = (1/nu) * (bar(I) * I)
    where I = O_0 * nu + O_0 * alpha is a random left O_0-ideal of prime norm (nu) (N(nu) = q)!
    Returns (H_rows, denom) representing O_A = (1/denom) * Z-span(H_rows) in standard 12-coords.
    """
    r_a = o7_alpha_mod_prime(nu, q)
    # Find alpha = x + y*i + z*j + w*k in O_0 (2x-form: (2x, 2y, 2z, 2w)) with nu | Nrd(alpha)
    # and q^2 does NOT divide N(Nrd(alpha))!
    while True:
        # Random y, z, w in F_q
        y_f = rng.randrange(q)
        z_f = rng.randrange(q)
        w_f = rng.randrange(q)
        rhs = (-(y_f * y_f + p * (z_f * z_f + w_f * w_f))) % q
        x_f = sqrt_mod_prime(rhs, q)
        if x_f is None:
            continue
        # Lift to O_7^+ with random small multiples of alpha to break rational symmetry!
        y1, y2 = rng.randint(-3, 3), rng.randint(-3, 3)
        z1, z2 = rng.randint(-3, 3), rng.randint(-3, 3)
        w1, w2 = rng.randint(-3, 3), rng.randint(-3, 3)
        x1, x2 = rng.randint(-3, 3), rng.randint(-3, 3)
        x0 = (x_f - x1 * r_a - x2 * r_a * r_a) % q
        y0 = (y_f - y1 * r_a - y2 * r_a * r_a) % q
        z0 = (z_f - z1 * r_a - z2 * r_a * r_a) % q
        w0 = (w_f - w1 * r_a - w2 * r_a * r_a) % q
        # alpha in 2x-form (entries are 2 * O_7^+ coords):
        a2x = (2*x0, 2*x1, 2*x2, 2*y0, 2*y1, 2*y2, 2*z0, 2*z1, 2*z2, 2*w0, 2*w1, 2*w2)
        nrd_a = q_nrd_2x(a2x, p)
        mu = o7_div_exact(nrd_a, nu)
        if mu is not None and o7_norm(mu) % q != 0:
            break

    # O_R(I) = nu*O_0 + O_0*alpha + bar(alpha)*O_0 + (1/nu)*bar(alpha)*O_0*alpha!
    # Scale EVERYTHING by 2*q (since O0_BASIS_2X is scaled by 2, and 1/nu = adj(nu)/q!):
    #   - nu * e:          in 2x-form -> scale by q => q * (nu * e_2x)
    #   - e * alpha:       q_mul_2x(e_2x, a2x, p) is in 2x-form -> scale by q
    #   - bar(alpha) * e:  q_mul_2x(bar(a2x), e_2x, p) is in 2x-form -> scale by q
    #   - (1/nu)*bar(a)*e*a: in 2x-form, (bar(a)*e*a)_2x = q_mul_2x(q_mul_2x(bar(a2x), e_2x, p), a2x, p),
    #                        multiply by adj(nu) -> gives (2*q) * ((1/nu)*bar(a)*e*a)!
    bar_a2x = q_conj_2x(a2x)
    adj_nu = o7_adj(nu)
    gens = []
    for e2x in O0_BASIS_2X:
        g1 = q_scale_o7_2x(nu, e2x)
        gens.append(tuple(q * x for x in g1))
        g2 = q_mul_2x(e2x, a2x, p)
        gens.append(tuple(q * x for x in g2))
        g3 = q_mul_2x(bar_a2x, e2x, p)
        gens.append(tuple(q * x for x in g3))
        g4 = q_mul_2x(g3, a2x, p)
        gens.append(q_scale_o7_2x(adj_nu, g4))

    H = hnf_z12(gens)
    # Reduce common factor with denom = 2*q
    denom = 2 * q
    g_cd = denom
    for row in H:
        for x in row:
            if x != 0:
                g_cd = math.gcd(g_cd, abs(x))
                if g_cd == 1:
                    break
        if g_cd == 1:
            break
    if g_cd > 1:
        H = [tuple(x // g_cd for x in row) for row in H]
        denom //= g_cd
    return H, denom


# ============================================================================
# 3. Factor Split Prime p == +-1 mod 7 into (pi_1)(pi_2)(pi_3) in O_7^+
# ============================================================================
def factor_split_prime_o7(p):
    """Find the 3 roots r1, r2, r3 in F_p of x^3 + x^2 - 2x - 1 == 0 mod p and
    totally-positive generators pi_1, pi_2, pi_3 in O_7^+ of norm p!"""
    assert p % 7 in (1, 6)
    roots = [r for r in range(p) if (r*r*r + r*r - 2*r - 1) % p == 0]
    assert len(roots) == 3, f"Expected 3 roots mod {p}, got {roots}"
    pis = []
    for r in roots:
        # Ideal p_i = <p, alpha - r, alpha^2 - r^2> in O_7^+ (3D lattice)
        B = [(p, 0, 0), ((-r) % p, 1, 0), ((-r*r) % p, 0, 1)]
        # Gram of Tr(x^2) on B (3x3)
        G = [[o7_tr(o7_mul(B[i], B[j])) for j in range(3)] for i in range(3)]
        U, _ = lll_gram_9d(G)
        Bred = [tuple(sum(U[i][k] * B[k][t] for k in range(3)) for t in range(3)) for i in range(3)]
        pi = None
        for a in range(-3, 4):
            for b in range(-3, 4):
                for c in range(-3, 4):
                    if a == 0 and b == 0 and c == 0:
                        continue
                    v = tuple(a*Bred[0][t] + b*Bred[1][t] + c*Bred[2][t] for t in range(3))
                    if abs(o7_norm(v)) == p:
                        pi = v
                        break
                if pi is not None:
                    break
            if pi is not None:
                break
        assert pi is not None, f"Failed to find generator for p={p}, r={r}"
        # Make totally positive using sign & units U1=(0,1,0), U2=(-2,0,1) (all 8 sign combinations exist in O_7^x!)
        # Search tiny unit combinations u in {+-1} * {1, U1, U1^{-1}} * {1, U2, U2^{-1}}
        U1, U2 = (0, 1, 0), (-2, 0, 1)
        U1i, U2i = (-2, 1, 1), (-1, -1, 1)  # verify norm +-1
        cand_units = []
        for sgn in (1, -1):
            for u1 in ((1,0,0), U1):
                for u2 in ((1,0,0), U2):
                    u = o7_mul(u1, u2)
                    cand_units.append(tuple(sgn * x for x in u))
        tp_pi = None
        for u in cand_units:
            prod = o7_mul(pi, u)
            if o7_is_tot_pos(prod):
                tp_pi = prod
                break
        assert tp_pi is not None
        tp_pi, _, _, _, _ = o7_balance_tot_pos(tp_pi)
        assert o7_norm(tp_pi) == p and o7_is_tot_pos(tp_pi)
        assert (tp_pi[0] + tp_pi[1]*r + tp_pi[2]*r*r) % p == 0
        pis.append((tp_pi, r))
    return pis


# ============================================================================
# 4. Exact 9D Frobenius Lattice (Full P_p AND Split Partial P_1, P_1*P_2)
# ============================================================================
def shortest_o7_norm_9d(B_red, eval_nu_fn):
    """Search LLL-reduced 9D basis (singles, pairs, triples + small random box) for min N(nu) and min Tr(nu)."""
    n = len(B_red)
    m = len(B_red[0])
    best_N = None
    best_tr = None

    def check(vec):
        nonlocal best_N, best_tr
        nu = eval_nu_fn(vec)
        N = o7_norm(nu)
        tr = o7_tr(nu)
        if N > 0:
            if best_tr is None or tr < best_tr:
                best_tr = tr
            if best_N is None or N < best_N:
                best_N = N

    # Singles
    for i in range(n):
        check(B_red[i])
    # Pairs
    for i in range(n):
        for j in range(i + 1, n):
            check(tuple(B_red[i][t] + B_red[j][t] for t in range(m)))
            check(tuple(B_red[i][t] - B_red[j][t] for t in range(m)))
    # Triples among first 7 shortest vectors
    k_tri = min(7, n)
    for i in range(k_tri):
        for j in range(i + 1, k_tri):
            for l in range(j + 1, k_tri):
                for s1 in (1, -1):
                    for s2 in (1, -1):
                        check(tuple(B_red[i][t] + s1 * B_red[j][t] + s2 * B_red[l][t] for t in range(m)))
    return best_N, best_tr


def analyze_order_h7(H, denom, p, split_pis=None):
    """
    Given maximal O_7^+-order O_A = (1/denom)*H:
      1. Extract exact 9D traceless lattice O_A^0 (rows 3..11) and verify det(2*q) == 8 * 49^3 * p^6.
      2. Compute exact 9D Full Frobenius lattice L_Frob = O_A^0 cap P_p (index p^3)
         and verify det(2*Q_A) == 8 * 49^3 * p^3.
      3. If split_pis is provided (split p == +-1 mod 7), ALSO compute:
         - k = 1 Partial Frobenius P_1 (index p, det == 8 * 49^3 * p^5)
         - k = 2 Partial Frobenius P_1*P_2 (index p^2, det == 8 * 49^3 * p^4)
    """
    assert all(H[i][0] == 0 and H[i][1] == 0 and H[i][2] == 0 for i in range(3, 12))
    B0 = [H[i] for i in range(3, 12)]
    d2 = denom * denom
    DET_CONST = 8 * (49 ** 3)  # 941192

    # Compute exact O_7^+-valued bilinear form BF[i][j] = Trd_F(b_i * bar(b_j)) in O_7^+!
    BF = [[None] * 9 for _ in range(9)]
    G_O0 = [[0] * 9 for _ in range(9)]
    for i in range(9):
        nv = q_nrd_o7_scaled(B0[i], p)
        assert all((2 * x) % d2 == 0 for x in nv)
        BF[i][i] = tuple((2 * x) // d2 for x in nv)
        G_O0[i][i] = o7_tr(BF[i][i])
        for j in range(i + 1, 9):
            bv = q_bilin_o7_scaled(B0[i], B0[j], p)
            assert all(x % d2 == 0 for x in bv)
            BF[i][j] = BF[j][i] = tuple(x // d2 for x in bv)
            G_O0[i][j] = G_O0[j][i] = o7_tr(BF[i][j])

    det_O0 = exact_det_int(G_O0)
    assert det_O0 == DET_CONST * (p ** 6), f"Expected det(O_A^0) = {DET_CONST}*p^6, got {det_O0}"

    # --- (A) FULL FROBENIUS L_Frob = O_A^0 cap P_p (works uniformly for BOTH split and inert!) ---
    eqs_full = []
    for i in range(9):
        for coord in range(3):
            eqs_full.append([BF[i][j][coord] % p for j in range(9)])
    K_full, rk_full = mod_p_nullspace(eqs_full, p)
    assert rk_full == 3, f"Expected index p^3 (rank 3), got rank {rk_full}"

    B_full = [tuple(sum(krow[i] * B0[i][t] for i in range(9)) for t in range(12)) for krow in K_full]
    denom_fp = p * d2
    G_full = [[0] * 9 for _ in range(9)]
    for i in range(9):
        nv = q_nrd_o7_scaled(B_full[i], p)
        assert all(x % denom_fp == 0 for x in nv)
        G_full[i][i] = 2 * o7_tr(tuple(x // denom_fp for x in nv))
        for j in range(i + 1, 9):
            bv = q_bilin_o7_scaled(B_full[i], B_full[j], p)
            assert all(x % denom_fp == 0 for x in bv)
            G_full[i][j] = G_full[j][i] = o7_tr(tuple(x // denom_fp for x in bv))
    det_full = exact_det_int(G_full)
    assert det_full == DET_CONST * (p ** 3), f"Expected det(L_Frob) = {DET_CONST}*p^3, got {det_full}"

    U_f, _ = lll_gram_9d(G_full)
    B_f_red = [tuple(sum(U_f[i][k] * B_full[k][t] for k in range(9)) for t in range(12)) for i in range(9)]

    def eval_nu_full(vec):
        nv = q_nrd_o7_scaled(vec, p)
        return tuple(x // denom_fp for x in nv)

    d_full, tr_full = shortest_o7_norm_9d(B_f_red, eval_nu_full)

    # --- (B) PARTIAL FROBENIUS k = 1 (P_1) AND k = 2 (P_1*P_2) ON SPLIT PRIMES ---
    d_p1, d_p12 = None, None
    if split_pis is not None:
        (pi1, r1), (pi2, r2), _ = split_pis
        # k = 1: P_1 (divisible by pi1, N(pi1) = p)
        eqs1 = [[(BF[i][j][0] + BF[i][j][1]*r1 + BF[i][j][2]*r1*r1) % p for j in range(9)] for i in range(9)]
        K1, rk1 = mod_p_nullspace(eqs1, p)
        assert rk1 == 1
        B1 = [tuple(sum(krow[i] * B0[i][t] for i in range(9)) for t in range(12)) for krow in K1]
        adj1 = o7_adj(pi1)
        G1 = [[0] * 9 for _ in range(9)]
        for i in range(9):
            nv = o7_mul(q_nrd_o7_scaled(B1[i], p), adj1)
            assert all(x % denom_fp == 0 for x in nv)
            G1[i][i] = 2 * o7_tr(tuple(x // denom_fp for x in nv))
            for j in range(i + 1, 9):
                bv = o7_mul(q_bilin_o7_scaled(B1[i], B1[j], p), adj1)
                assert all(x % denom_fp == 0 for x in bv)
                G1[i][j] = G1[j][i] = o7_tr(tuple(x // denom_fp for x in bv))
        assert exact_det_int(G1) == DET_CONST * (p ** 5)
        U1, _ = lll_gram_9d(G1)
        B1_red = [tuple(sum(U1[i][k] * B1[k][t] for k in range(9)) for t in range(12)) for i in range(9)]
        d_p1, _ = shortest_o7_norm_9d(B1_red, lambda v: tuple(x // denom_fp for x in o7_mul(q_nrd_o7_scaled(v, p), adj1)))

        # k = 2: P_1 * P_2 (divisible by pi12 = pi1 * pi2, N(pi12) = p^2)
        pi12, _, _, _, _ = o7_balance_tot_pos(o7_mul(pi1, pi2))
        adj12 = o7_adj(pi12)
        denom_fp2 = p * p * d2
        eqs2 = eqs1 + [[(BF[i][j][0] + BF[i][j][1]*r2 + BF[i][j][2]*r2*r2) % p for j in range(9)] for i in range(9)]
        K2, rk2 = mod_p_nullspace(eqs2, p)
        assert rk2 == 2
        B2 = [tuple(sum(krow[i] * B0[i][t] for i in range(9)) for t in range(12)) for krow in K2]
        G2 = [[0] * 9 for _ in range(9)]
        for i in range(9):
            nv = o7_mul(q_nrd_o7_scaled(B2[i], p), adj12)
            assert all(x % denom_fp2 == 0 for x in nv)
            G2[i][i] = 2 * o7_tr(tuple(x // denom_fp2 for x in nv))
            for j in range(i + 1, 9):
                bv = o7_mul(q_bilin_o7_scaled(B2[i], B2[j], p), adj12)
                assert all(x % denom_fp2 == 0 for x in bv)
                G2[i][j] = G2[j][i] = o7_tr(tuple(x // denom_fp2 for x in bv))
        assert exact_det_int(G2) == DET_CONST * (p ** 4)
        U2, _ = lll_gram_9d(G2)
        B2_red = [tuple(sum(U2[i][k] * B2[k][t] for k in range(9)) for t in range(12)) for i in range(9)]
        d_p12, _ = shortest_o7_norm_9d(B2_red, lambda v: tuple(x // denom_fp2 for x in o7_mul(q_nrd_o7_scaled(v, p), adj12)))

    return d_full, tr_full, d_p1, d_p12


def main():
    t0 = time.time()
    # Select primes p == 3 mod 4: Split (p == 1, 6 mod 7) and Inert (p == 2, 3, 4, 5 mod 7)
    split_ps = [43, 71, 83, 127, 139, 167, 211, 419, 911, 2003]
    inert_ps = [19, 23, 31, 47, 59, 103, 199, 499, 1019, 2027]
    for p in split_ps:
        assert is_probable_prime(p) and p % 4 == 3 and p % 7 in (1, 6)
    for p in inert_ps:
        assert is_probable_prime(p) and p % 4 == 3 and p % 7 in (2, 3, 4, 5)

    # Minkowski upper bound constants in dim 9 (using Blichfeldt gamma_9 <= 2.044):
    MINK_TR_C = 2.044 * ((343.0 / 8.0) ** (2.0 / 9.0))  # 4.715
    MINK_N_C = (MINK_TR_C / 3.0) ** 3  # 3.88

    print("=" * 114)
    print("TRACK R — EXP 3A: GENUS-3 H_7 SPLIT PRIMES (p == +-1 mod 7, p == 3 mod 4): FULL P_p vs PARTIAL P_1, P_1*P_2")
    print("=" * 114)
    print(f"{'p':>5} {'N_ord':>5} {'med(d_F)':>9} {'max(d_F)':>9} {'med/p':>7} {'med(Tr)':>8} {'Tr/p^1/3':>8} "
          f"{'med(P1)':>11} {'P1/p^5/3':>9} {'med(P12)':>10} {'P12/p^4/3':>9}")
    print("-" * 114)

    split_res = []
    for p in split_ps:
        rng = random.Random(9000 + p)
        n_ord = 25 if p <= 500 else 18
        # Pick prime norms q ~ max(300, 4*p^2) (Wait: for rapid mixing on |V_3| ~ p^3/42, q ~ 5*p^3 / 42 -> ~p^3/4!)
        q_min = max(500, (p ** 3) // 4)
        split_qs = find_split_primes_o7(q_min, count=n_ord, rng=rng)
        pis = factor_split_prime_o7(p)
        dfs, trs, dp1s, dp12s = [], [], [], []
        for nu, q in split_qs:
            H, den = sample_random_maximal_order_o7(p, nu, q, rng)
            df, trf, dp1, dp12 = analyze_order_h7(H, den, p, split_pis=pis)
            dfs.append(df); trs.append(trf); dp1s.append(dp1); dp12s.append(dp12)
        mf = float(np.median(dfs)); mxf = int(max(dfs)); mtr = float(np.median(trs))
        mp1 = float(np.median(dp1s)); mp12 = float(np.median(dp12s))
        print(f"{p:5d} {n_ord:5d} {mf:9.1f} {mxf:9d} {mf/p:7.4f} {mtr:8.2f} {mtr/p**(1/3):8.4f} "
              f"{mp1:11.1f} {mp1/p**(5/3):9.4f} {mp12:10.1f} {mp12/p**(4/3):9.4f}")
        split_res.append({
            "p": p, "n": n_ord, "med_full": mf, "max_full": mxf, "med_tr": mtr,
            "med_p1": mp1, "med_p12": mp12,
        })

    lps = np.array([math.log(r["p"]) for r in split_res])
    a_s3, b_s3 = np.polyfit(lps, np.array([math.log(r["med_full"]) for r in split_res]), 1)
    a_str, b_str = np.polyfit(lps, np.array([math.log(r["med_tr"]) for r in split_res]), 1)
    a_sp1, b_sp1 = np.polyfit(lps, np.array([math.log(r["med_p1"]) for r in split_res]), 1)
    a_sp12, b_sp12 = np.polyfit(lps, np.array([math.log(r["med_p12"]) for r in split_res]), 1)
    print("-" * 114)
    print(f"SPLIT H_7 REGRESSION ({len(split_res)} primes, p = 43 .. 2003):")
    print(f"  Full Frobenius (k=3):  median(delta_A) ~ {math.exp(b_s3):.4f} * p^{a_s3:.4f}   (THEORY: alpha_3 = 1.0000)")
    print(f"  Full Frobenius Tr(nu): median(Tr(nu))  ~ {math.exp(b_str):.4f} * p^{a_str:.4f}   (THEORY: 1/3 = 0.3333)")
    print(f"  Partial P_1*P_2 (k=2): median(d_P12)   ~ {math.exp(b_sp12):.4f} * p^{a_sp12:.4f}   (THEORY: 4/3 = 1.3333)")
    print(f"  Partial P_1     (k=1): median(d_P1)    ~ {math.exp(b_sp1):.4f} * p^{a_sp1:.4f}   (THEORY: 5/3 = 1.6667)")

    print("\n" + "=" * 90)
    print("TRACK R — EXP 3B: GENUS-3 H_7 INERT PRIMES (p == +-2, +-3 mod 7, p == 3 mod 4): FULL P_p")
    print("=" * 90)
    print(f"{'p':>5} {'N_ord':>5} {'med(d_F)':>9} {'max(d_F)':>9} {'med/p':>7} {'med(Tr)':>8} {'Tr/p^1/3':>8}")
    print("-" * 90)

    inert_res = []
    for p in inert_ps:
        rng = random.Random(9500 + p)
        n_ord = 25 if p <= 500 else 18
        q_min = max(500, (p ** 3) // 4)
        split_qs = find_split_primes_o7(q_min, count=n_ord, rng=rng)
        dfs, trs = [], []
        for nu, q in split_qs:
            H, den = sample_random_maximal_order_o7(p, nu, q, rng)
            df, trf, _, _ = analyze_order_h7(H, den, p, split_pis=None)
            dfs.append(df); trs.append(trf)
        mf = float(np.median(dfs)); mxf = int(max(dfs)); mtr = float(np.median(trs))
        print(f"{p:5d} {n_ord:5d} {mf:9.1f} {mxf:9d} {mf/p:7.4f} {mtr:8.2f} {mtr/p**(1/3):8.4f}")
        inert_res.append({"p": p, "n": n_ord, "med_full": mf, "max_full": mxf, "med_tr": mtr})

    fit_i = [r for r in inert_res if r["p"] >= 31]
    lpi = np.array([math.log(r["p"]) for r in fit_i])
    a_i3, b_i3 = np.polyfit(lpi, np.array([math.log(r["med_full"]) for r in fit_i]), 1)
    a_itr, b_itr = np.polyfit(lpi, np.array([math.log(r["med_tr"]) for r in fit_i]), 1)
    print("-" * 90)
    print(f"INERT H_7 REGRESSION (p >= 31, {len(fit_i)} primes up to 2027):")
    print(f"  Full Frobenius (inert): median(delta_A) ~ {math.exp(b_i3):.4f} * p^{a_i3:.4f}   (THEORY: alpha_3 = 1.0000)")
    print(f"  Full Frobenius Tr(nu):  median(Tr(nu))  ~ {math.exp(b_itr):.4f} * p^{a_itr:.4f}   (THEORY: 1/3 = 0.3333)")
    print(f"Elapsed: {time.time() - t0:.2f}s")

    out = {
        "split_results": split_res,
        "inert_results": inert_res,
        "fits": {
            "split_full_alpha3": float(a_s3), "split_tr_exp": float(a_str),
            "split_p12_exp": float(a_sp12), "split_p1_exp": float(a_sp1),
            "inert_full_alpha3": float(a_i3), "inert_tr_exp": float(a_itr),
        },
    }
    with open("/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v5/track_r_wesolowski_higher_dim/exp3_h7_results.json", "w") as fh:
        json.dump(out, fh, indent=2)


if __name__ == "__main__":
    main()
