#!/usr/bin/env python3
"""
verify_prop24_inert.py

Self-contained (zero external dependencies) exact algebraic and numerical verification
for Proposition 2.4 (Inert H_5 orientation-swap trap) across inert primes
p in {3, 7, 13, 17, 23, 37, 43}.

Verifies across ALL A_5-orbits of P^1(F_{p^2}):
  1. Ambient Icosian order O_ico (rank 8) and traceless O_ico^0 (rank 6) under
     unrescaled q(x) = Tr_{F_5/Q}(nrd_{F_5}(x)):
       det(2q | O_ico)   = 5^4 = 625,   covol(O_ico,   sqrt(q)) = 25/16 = 1.5625
       det(2q | O_ico^0) = 4*5^3 = 500, covol(O_ico^0, sqrt(q)) = 5^(3/2)/4
  2. Eichler order O_0(p) (rank 8, index p^2 in O_ico) and O_0(p)^0 (rank 6, index p^2 in O_ico^0):
       det(2q | O_0(p))   = 625 * p^4,  covol(sqrt(q)) = (25/16) * p^2
       det(2q | O_0(p)^0) = 500 * p^4,  covol(sqrt(q)) = (5^(3/2)/4) * p^2
  3. True Atkin-Lehner Frobenius lattice L_Frob(A_x) = O_0(p)^0 cap P_p
     (rank 6, index p^2 in O_0(p)^0 and index p^4 in O_ico^0):
       unrescaled 2q:            det(2q)   = 500 * p^8, covol(sqrt(q))   = (5^(3/2)/4) * p^4
       rescaled   2Q_A = (2/p)q: det(2Q_A) = 500 * p^2, covol(sqrt(Q_A)) = (5^(3/2)/4) * p
       Hermite (gamma_6 = (64/3)^(1/6)) + AM-GM upper bound: delta_0^{[w_p]} <= 5 * 48^(-1/3) * p^(2/3)
  4. Naive oriented Frobenius connecting ideal J_{x->y} = {alpha in O_ico : M(bar(alpha)) x || y}
     with y = M(j+k) x^p (rank 8, index p^2 in O_ico, unrescaled q, O_x * J_{x->y} * O_y subset J_{x->y}):
       det(2q | J_{x->y}) = 625 * p^4,  covol(J_{x->y}, sqrt(q)) = (25/16) * p^2
       Hermite (gamma_8 = 2) + AM-GM upper bound: delta_naive <= (5/4) * p = 1.25 * p
  5. Traceless slice J_{x->y} cap O_ico^0 (rank 6, index p^2 in O_ico^0, unrescaled q):
       det(2q) = 500 * p^4, covol(sqrt(q)) = (5^(3/2)/4) * p^2 (NOT p^3!)
       Hermite (gamma_6) + AM-GM upper bound: delta_naive_tr0 <= 5 * 48^(-1/3) * p^(4/3)
  6. Galois-conjugation normalizer g_sigma = j+k: g_sigma O_ico g_sigma^{-1} = sigma(O_ico),
     and hit-count dichotomy for M(bar(alpha)) x || M(j+k) x^p (<= 2 generic, <= p+1 special).
"""
import math
import random
from fractions import Fraction


# ============================================================================
# 1. Exact arithmetic in F_5 = Q(phi), phi^2 + phi - 1 = 0, and B = (-1,-1/F_5)
#    (Note: replacing phi by 1 - phi_pos matches phi_pos^2 - phi_pos - 1 = 0;
#    same ring O_5 = Z[(1+sqrt(5))/2].)
# ============================================================================
def f_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def f_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def f_neg(x):
    return (-x[0], -x[1])


def f_mul(x, y):
    return (x[0] * y[0] + x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])


def f_conj(x):
    return (x[0] - x[1], -x[1])


def f_norm_i(a, b):
    return a * a - a * b - b * b


def f_tr_i(a, b):
    return 2 * a - b


def q_mul(x, y):
    x0, x1, x2, x3 = x
    y0, y1, y2, y3 = y
    r0 = f_sub(f_sub(f_sub(f_mul(x0, y0), f_mul(x1, y1)), f_mul(x2, y2)), f_mul(x3, y3))
    r1 = f_sub(f_add(f_add(f_mul(x0, y1), f_mul(x1, y0)), f_mul(x2, y3)), f_mul(x3, y2))
    r2 = f_add(f_sub(f_add(f_mul(x0, y2), f_mul(x2, y0)), f_mul(x1, y3)), f_mul(x3, y1))
    r3 = f_sub(f_add(f_add(f_mul(x0, y3), f_mul(x3, y0)), f_mul(x1, y2)), f_mul(x2, y1))
    return (r0, r1, r2, r3)


def q_nrd(x):
    return f_add(f_add(f_mul(x[0], x[0]), f_mul(x[1], x[1])), f_add(f_mul(x[2], x[2]), f_mul(x[3], x[3])))


def generate_icosian_units():
    Z = (Fraction(0), Fraction(0))
    O = (Fraction(1), Fraction(0))
    H = (Fraction(1, 2), Fraction(0))
    e_i = (Z, O, Z, Z)
    e_h = (H, H, H, H)
    e_p = ((Fraction(0), Fraction(1, 2)), (Fraction(1, 2), Fraction(1, 2)), H, Z)
    assert q_nrd(e_i) == O and q_nrd(e_h) == O and q_nrd(e_p) == O
    gens = [e_i, e_h, e_p]
    group = {(O, Z, Z, Z)}
    frontier = [(O, Z, Z, Z)]
    while frontier:
        cur = frontier.pop()
        for g in gens:
            nxt = q_mul(cur, g)
            if nxt not in group:
                group.add(nxt)
                frontier.append(nxt)
    assert len(group) == 120
    return list(group)


def build_icosian_bases():
    """Return 2x-scaled integer Z-bases for O_ico (rank 8) and O_ico^0 (rank 6)."""
    def mul_phi_8(v):
        out = []
        for k in range(0, 8, 2):
            out.extend([v[k + 1], v[k] - v[k + 1]])
        return tuple(out)

    b4 = [
        (2, 0, 0, 0, 0, 0, 0, 0),
        (0, 0, 2, 0, 0, 0, 0, 0),
        (1, 0, 1, 0, 1, 0, 1, 0),
        (0, 1, 1, 1, 1, 0, 0, 0),
    ]
    B_ico = [x for v in b4 for x in (v, mul_phi_8(v))]
    K0 = [
        [0, 0, 1, 0, 0, 0, 0, 0],
        [0, 0, 0, 1, 0, 0, 0, 0],
        [-1, 0, 0, 0, 2, 0, 0, 0],
        [0, -1, 0, 0, 0, 2, 0, 0],
        [0, -1, 0, 0, 0, 1, 1, 0],
        [-1, 0, 0, 0, 1, 1, 0, 1],
    ]
    V0 = [tuple(sum(K0[i][k] * B_ico[k][t] for k in range(8)) for t in range(8)) for i in range(6)]
    assert all(v[0] == 0 and v[1] == 0 for v in V0)
    return B_ico, V0


def nrd_2x_ico(v):
    s0, s1 = 0, 0
    for k in range(0, 8, 2):
        a, b = int(v[k]), int(v[k + 1])
        s0 += a * a + b * b
        s1 += 2 * a * b - b * b
    return (s0, s1)


def bilin_2x_ico(v, w):
    s0, s1 = 0, 0
    for k in range(0, 8, 2):
        a0, a1, b0, b1 = int(v[k]), int(v[k + 1]), int(w[k]), int(w[k + 1])
        s0 += a0 * b0 + a1 * b1
        s1 += a0 * b1 + a1 * b0 - a1 * b1
    return (2 * s0, 2 * s1)


def gram_2q_from_2x_basis(B):
    """Exact integer Gram matrix of 2*q(x) = 2*Tr_{F_5/Q}(nrd(x)) for 2x-scaled basis B."""
    n = len(B)
    G = [[0] * n for _ in range(n)]
    for i in range(n):
        n0, n1 = nrd_2x_ico(B[i])
        t = f_tr_i(n0, n1)
        assert t % 2 == 0
        G[i][i] = t // 2
        for j in range(i + 1, n):
            b0, b1 = bilin_2x_ico(B[i], B[j])
            t = f_tr_i(b0, b1)
            assert t % 4 == 0
            G[i][j] = G[j][i] = t // 4
    return G


# ============================================================================
# 2. Exact linear algebra, LLL, Bareiss determinant, and Fincke-Pohst
# ============================================================================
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


def lll_gram_exact(G_int):
    """Exact Fraction LLL on a small (dim <= 8) positive-definite integer Gram matrix."""
    n = len(G_int)
    G_o = [[int(G_int[i][j]) for j in range(n)] for i in range(n)]
    U = [[1 if i == j else 0 for j in range(n)] for i in range(n)]

    def recompute_G(Um):
        tmp = [[sum(Um[i][k] * G_o[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
        return [[sum(tmp[i][k] * Um[j][k] for k in range(n)) for j in range(n)] for i in range(n)]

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


def shortest_o5_norm_exact(B_red, G_red, eval_nu_fn):
    """Exact Fincke-Pohst enumeration using O_5 unit rebalancing bound Tr(nu) <= sqrt(5 * N(nu))."""
    n = len(G_red)
    best_N = None
    best_tr = None

    def check_vec(vec):
        nonlocal best_N, best_tr
        nu = eval_nu_fn(vec)
        N = f_norm_i(nu[0], nu[1])
        tr = f_tr_i(nu[0], nu[1])
        if N > 0:
            if best_tr is None or tr < best_tr:
                best_tr = tr
            if best_N is None or N < best_N:
                best_N = N

    for i in range(n):
        check_vec(B_red[i])
    for i in range(n):
        for j in range(i + 1, n):
            check_vec(tuple(B_red[i][t] + B_red[j][t] for t in range(len(B_red[0]))))
            check_vec(tuple(B_red[i][t] - B_red[j][t] for t in range(len(B_red[0]))))

    # Gram-Schmidt of G_red in float (G_red is 2*Tr)
    mu = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    b = [0.0] * n
    for i in range(n):
        for j in range(i):
            s = float(G_red[i][j])
            for k in range(j):
                s -= mu[i][k] * mu[j][k] * b[k]
            mu[i][j] = s / b[j]
        s = float(G_red[i][i])
        for k in range(i):
            s -= mu[i][k] * mu[i][k] * b[k]
        b[i] = s
    Bn = [x / 2.0 for x in b]

    SQRT5 = math.sqrt(5.0)
    bound_tr = [SQRT5 * math.sqrt(float(best_N)) + 1e-6]
    c_vec = [0] * n

    def rec(level, partial):
        nonlocal best_N, best_tr
        if level < 0:
            for x in c_vec:
                if x != 0:
                    if x < 0:
                        return
                    break
            else:
                return
            vec = tuple(sum(c_vec[i] * B_red[i][t] for i in range(n)) for t in range(len(B_red[0])))
            nu = eval_nu_fn(vec)
            N = f_norm_i(nu[0], nu[1])
            tr = f_tr_i(nu[0], nu[1])
            if N > 0:
                if tr < best_tr:
                    best_tr = tr
                if N < best_N:
                    best_N = N
                    new_b = SQRT5 * math.sqrt(float(best_N)) + 1e-6
                    if new_b < bound_tr[0]:
                        bound_tr[0] = new_b
            return
        rem = bound_tr[0] - partial
        if rem < -1e-9:
            return
        center = 0.0
        for j in range(level + 1, n):
            center -= mu[j][level] * c_vec[j]
        rad = math.sqrt(max(0.0, rem / Bn[level]))
        lo = math.ceil(center - rad - 1e-9)
        hi = math.floor(center + rad + 1e-9)
        for val in range(lo, hi + 1):
            c_vec[level] = val
            diff = val - center
            rec(level - 1, partial + Bn[level] * diff * diff)
        c_vec[level] = 0

    rec(n - 1, 0.0)
    return best_N, best_tr


def median(vals):
    s = sorted(vals)
    m = len(s)
    return float(s[m // 2]) if m % 2 == 1 else 0.5 * (s[m // 2 - 1] + s[m // 2])


# ============================================================================
# 3. F_{p^2} = O_5 / (p) for inert primes p == 2, 3 mod 5
# ============================================================================
class Fp2Inert:
    def __init__(self, p):
        assert p % 5 in (2, 3)
        self.p = p

    def add(self, x, y):
        return ((x[0] + y[0]) % self.p, (x[1] + y[1]) % self.p)

    def sub(self, x, y):
        return ((x[0] - y[0]) % self.p, (x[1] - y[1]) % self.p)

    def neg(self, x):
        return ((-x[0]) % self.p, (-x[1]) % self.p)

    def mul(self, x, y):
        p = self.p
        return ((x[0] * y[0] + x[1] * y[1]) % p, (x[0] * y[1] + x[1] * y[0] - x[1] * y[1]) % p)

    def frob(self, x):
        return ((x[0] - x[1]) % self.p, (-x[1]) % self.p)

    def inv(self, x):
        p = self.p
        n = (x[0] * x[0] - x[0] * x[1] - x[1] * x[1]) % p
        in_ = pow(n, p - 2, p)
        return (((x[0] - x[1]) * in_) % p, (-x[1] * in_) % p)

    def from_frac_f(self, fval):
        p = self.p
        a = (fval[0].numerator * pow(fval[0].denominator, p - 2, p)) % p
        b = (fval[1].numerator * pow(fval[1].denominator, p - 2, p)) % p
        return (a, b)

    def q_to_mat2(self, x, a, b):
        c0 = self.from_frac_f(x[0])
        c1 = self.from_frac_f(x[1])
        c2 = self.from_frac_f(x[2])
        c3 = self.from_frac_f(x[3])
        m00 = self.add(self.add(c0, self.mul(c1, a)), self.mul(c3, b))
        m01 = self.sub(self.sub(self.mul(c1, b), c2), self.mul(c3, a))
        m10 = self.sub(self.add(self.mul(c1, b), c2), self.mul(c3, a))
        m11 = self.sub(self.sub(c0, self.mul(c1, a)), self.mul(c3, b))
        return (m00, m01, m10, m11)

    def mat_mul(self, A, B):
        return (
            self.add(self.mul(A[0], B[0]), self.mul(A[1], B[2])),
            self.add(self.mul(A[0], B[1]), self.mul(A[1], B[3])),
            self.add(self.mul(A[2], B[0]), self.mul(A[3], B[2])),
            self.add(self.mul(A[2], B[1]), self.mul(A[3], B[3])),
        )

    def mat_frob(self, A):
        return tuple(self.frob(c) for c in A)

    def mat_act_p1(self, M, pt):
        m00, m01, m10, m11 = M
        x, y = pt
        nx = self.add(self.mul(m00, x), self.mul(m01, y))
        ny = self.add(self.mul(m10, x), self.mul(m11, y))
        if nx == (0, 0):
            return ((0, 0), (1, 0))
        inv_x = self.inv(nx)
        return ((1, 0), self.mul(ny, inv_x))


def find_ab_fp(p):
    for x in range(p):
        rem = (-1 - x * x) % p
        for y in range(p):
            if (y * y) % p == rem:
                return (x, 0), (y, 0)
    raise RuntimeError(f"No a^2 + b^2 = -1 mod {p}")


def verify_prime(p, units120, B_ico, V0):
    FI = Fp2Inert(p)
    aI, bI = find_ab_fp(p)
    Z0, O0 = (Fraction(0), Fraction(0)), (Fraction(1), Fraction(0))
    M_g = FI.q_to_mat2((Z0, Z0, O0, O0), aI, bI)  # M(j+k)

    # Check M(j+k)^2 = -2 I and F_p-rationality
    assert all(c[1] == 0 for c in M_g)
    neg2 = ((-2) % p, 0)
    assert FI.mat_mul(M_g, M_g) == (neg2, (0, 0), (0, 0), neg2)

    b6_mats = []
    b6_bar_mats = []
    for v in V0:
        qv = tuple((Fraction(v[2 * t], 2), Fraction(v[2 * t + 1], 2)) for t in range(4))
        qb = tuple((Fraction(-v[2 * t], 2), Fraction(-v[2 * t + 1], 2)) for t in range(4))
        b6_mats.append(FI.q_to_mat2(qv, aI, bI))
        b6_bar_mats.append(FI.q_to_mat2(qb, aI, bI))

    b8_mats = []
    b8_bar_mats = []
    for v in B_ico:
        qv = tuple((Fraction(v[2 * t], 2), Fraction(v[2 * t + 1], 2)) for t in range(4))
        qb = tuple((Fraction(v[2 * t] * (1 if t == 0 else -1), 2),
                    Fraction(v[2 * t + 1] * (1 if t == 0 else -1), 2)) for t in range(4))
        b8_mats.append(FI.q_to_mat2(qv, aI, bI))
        b8_bar_mats.append(FI.q_to_mat2(qb, aI, bI))

    # Full enumeration of P^1(F_{p^2}) / A_5
    unit_mats = [FI.q_to_mat2(u, aI, bI) for u in units120]
    pts = [((0, 0), (1, 0))] + [((1, 0), (c0, c1)) for c0 in range(p) for c1 in range(p)]
    pt_to_orb = {}
    orbs = []
    for pt in pts:
        if pt in pt_to_orb:
            continue
        oid = len(orbs)
        orb = {FI.mat_act_p1(M, pt) for M in unit_mats}
        for qpt in orb:
            pt_to_orb[qpt] = oid
        orbs.append(list(orb))
    mass = sum(Fraction(len(o), 60) for o in orbs)
    assert mass == Fraction(p * p + 1, 60)

    MINK_WP = 5.0 * (48.0 ** (-1.0 / 3.0)) * (p ** (2.0 / 3.0))
    MINK_NAIVE_8D = 1.25 * p
    MINK_NAIVE_6D = 5.0 * (48.0 ** (-1.0 / 3.0)) * (p ** (4.0 / 3.0))

    deltas_wp = []
    deltas_n8 = []
    deltas_n6 = []

    for orb in orbs:
        pt = orb[0]
        x0, x1 = pt
        pt_y = FI.mat_act_p1(M_g, (FI.frob(x0), FI.frob(x1)))
        y0, y1 = pt_y

        # (1) O_0(p) (rank 8, index p^2 in O_ico)
        eqs = [[0] * 8 for _ in range(2)]
        for k in range(8):
            m00, m01, m10, m11 = b8_mats[k]
            mx0 = FI.add(FI.mul(m00, x0), FI.mul(m01, x1))
            mx1 = FI.add(FI.mul(m10, x0), FI.mul(m11, x1))
            val = FI.sub(FI.mul(x1, mx0), FI.mul(x0, mx1))
            eqs[0][k], eqs[1][k] = val[0], val[1]
        K, rk = mod_p_nullspace(eqs, p)
        assert rk == 2
        B_o0p = [tuple(sum(krow[i] * B_ico[i][t] for i in range(8)) for t in range(8)) for krow in K]
        assert exact_det_int(gram_2q_from_2x_basis(B_o0p)) == 625 * (p ** 4)

        # (2) O_0(p)^0 (rank 6, index p^2 in O_ico^0)
        eqs = [[0] * 6 for _ in range(2)]
        for k in range(6):
            m00, m01, m10, m11 = b6_mats[k]
            mx0 = FI.add(FI.mul(m00, x0), FI.mul(m01, x1))
            mx1 = FI.add(FI.mul(m10, x0), FI.mul(m11, x1))
            val = FI.sub(FI.mul(x1, mx0), FI.mul(x0, mx1))
            eqs[0][k], eqs[1][k] = val[0], val[1]
        K, rk = mod_p_nullspace(eqs, p)
        assert rk == 2
        B_o0p0 = [tuple(sum(krow[i] * V0[i][t] for i in range(6)) for t in range(8)) for krow in K]
        assert exact_det_int(gram_2q_from_2x_basis(B_o0p0)) == 500 * (p ** 4)

        # (3) L_Frob(A_x) = O_0(p)^0 cap P_p (rank 6, index p^4 in O_ico^0, index p^2 in O_0(p)^0)
        eqs = [[0] * 6 for _ in range(4)]
        for k in range(6):
            m00, m01, m10, m11 = b6_mats[k]
            mx0 = FI.add(FI.mul(m00, x0), FI.mul(m01, x1))
            mx1 = FI.add(FI.mul(m10, x0), FI.mul(m11, x1))
            eqs[0][k], eqs[1][k], eqs[2][k], eqs[3][k] = mx0[0], mx0[1], mx1[0], mx1[1]
        K, rk = mod_p_nullspace(eqs, p)
        assert rk == 4
        B_wp = [tuple(sum(krow[i] * V0[i][t] for i in range(6)) for t in range(8)) for krow in K]
        G_wp_q = gram_2q_from_2x_basis(B_wp)
        assert exact_det_int(G_wp_q) == 500 * (p ** 8)
        assert all(G_wp_q[i][j] % p == 0 for i in range(6) for j in range(6))
        G_wp_QA = [[G_wp_q[i][j] // p for j in range(6)] for i in range(6)]
        assert exact_det_int(G_wp_QA) == 500 * (p ** 2)

        U, G_red = lll_gram_exact(G_wp_QA)
        B_red = [tuple(sum(U[i][k] * B_wp[k][t] for k in range(6)) for t in range(8)) for i in range(6)]
        d_wp, _ = shortest_o5_norm_exact(
            B_red, G_red,
            lambda vec: (nrd_2x_ico(vec)[0] // (4 * p), nrd_2x_ico(vec)[1] // (4 * p)),
        )
        assert d_wp <= MINK_WP + 1e-6
        deltas_wp.append(d_wp)

        # (4) J_{x->y} (rank 8, index p^2 in O_ico, unrescaled q)
        eqs = [[0] * 8 for _ in range(2)]
        for k in range(8):
            m00, m01, m10, m11 = b8_bar_mats[k]
            mx0 = FI.add(FI.mul(m00, x0), FI.mul(m01, x1))
            mx1 = FI.add(FI.mul(m10, x0), FI.mul(m11, x1))
            val = FI.sub(FI.mul(y1, mx0), FI.mul(y0, mx1))
            eqs[0][k], eqs[1][k] = val[0], val[1]
        K, rk = mod_p_nullspace(eqs, p)
        assert rk == 2
        B_n8 = [tuple(sum(krow[i] * B_ico[i][t] for i in range(8)) for t in range(8)) for krow in K]
        G_n8 = gram_2q_from_2x_basis(B_n8)
        assert exact_det_int(G_n8) == 625 * (p ** 4)

        U, G_red = lll_gram_exact(G_n8)
        B_red = [tuple(sum(U[i][k] * B_n8[k][t] for k in range(8)) for t in range(8)) for i in range(8)]
        d_n8, _ = shortest_o5_norm_exact(
            B_red, G_red,
            lambda vec: (nrd_2x_ico(vec)[0] // 4, nrd_2x_ico(vec)[1] // 4),
        )
        assert d_n8 <= MINK_NAIVE_8D + 1e-6
        deltas_n8.append(d_n8)

        # (5) J_{x->y} cap O_ico^0 (rank 6, index p^2 in O_ico^0, unrescaled q)
        eqs = [[0] * 6 for _ in range(2)]
        for k in range(6):
            m00, m01, m10, m11 = b6_bar_mats[k]
            mx0 = FI.add(FI.mul(m00, x0), FI.mul(m01, x1))
            mx1 = FI.add(FI.mul(m10, x0), FI.mul(m11, x1))
            val = FI.sub(FI.mul(y1, mx0), FI.mul(y0, mx1))
            eqs[0][k], eqs[1][k] = val[0], val[1]
        K, rk = mod_p_nullspace(eqs, p)
        assert rk == 2
        B_n6 = [tuple(sum(krow[i] * V0[i][t] for i in range(6)) for t in range(8)) for krow in K]
        G_n6 = gram_2q_from_2x_basis(B_n6)
        assert exact_det_int(G_n6) == 500 * (p ** 4)

        U, G_red = lll_gram_exact(G_n6)
        B_red = [tuple(sum(U[i][k] * B_n6[k][t] for k in range(6)) for t in range(8)) for i in range(6)]
        d_n6, _ = shortest_o5_norm_exact(
            B_red, G_red,
            lambda vec: (nrd_2x_ico(vec)[0] // 4, nrd_2x_ico(vec)[1] // 4),
        )
        assert d_n6 <= MINK_NAIVE_6D + 1e-6
        deltas_n6.append(d_n6)

    # Check hit counts for T x = x^p
    inv_neg2 = (pow((-2) % p, p - 2, p), 0)
    M_ginv = tuple(FI.mul(inv_neg2, c) for c in M_g)
    rng = random.Random(2026 + p)
    cands = [v for v in B_ico]
    for _ in range(80):
        coeffs = [rng.randint(-2, 2) for _ in range(8)]
        v = tuple(sum(coeffs[i] * B_ico[i][t] for i in range(8)) for t in range(8))
        if any(v):
            cands.append(v)
    max_gen, max_spc = 0, 0
    for v in cands:
        n0, n1 = nrd_2x_ico(v)
        if (n0 // 4) % p == 0 and (n1 // 4) % p == 0:
            continue
        qb = tuple((Fraction(v[2 * t] * (1 if t == 0 else -1), 2),
                    Fraction(v[2 * t + 1] * (1 if t == 0 else -1), 2)) for t in range(4))
        T = FI.mat_mul(M_ginv, FI.q_to_mat2(qb, aI, bI))
        TpT = FI.mat_mul(FI.mat_frob(T), T)
        is_scalar = (TpT[1] == (0, 0) and TpT[2] == (0, 0) and TpT[0] == TpT[3])
        hits = sum(1 for pt in pts if FI.mat_act_p1(T, pt) == (FI.frob(pt[0]), FI.frob(pt[1])))
        if is_scalar:
            max_spc = max(max_spc, hits)
            assert hits <= p + 1
        else:
            max_gen = max(max_gen, hits)
            assert hits <= 2

    return {
        "p": p,
        "orbs": len(orbs),
        "med_wp": median(deltas_wp),
        "max_wp": max(deltas_wp),
        "mink_wp": MINK_WP,
        "med_n8": median(deltas_n8),
        "max_n8": max(deltas_n8),
        "mink_n8": MINK_NAIVE_8D,
        "med_n6": median(deltas_n6),
        "max_n6": max(deltas_n6),
        "mink_n6": MINK_NAIVE_6D,
        "max_gen": max_gen,
        "max_spc": max_spc,
    }


def main():
    units120 = generate_icosian_units()
    B_ico, V0 = build_icosian_bases()

    # Verify g_sigma = j+k satisfies g_sigma * O_ico * g_sigma^{-1} = sigma(O_ico)
    Z = (Fraction(0), Fraction(0))
    O = (Fraction(1), Fraction(0))
    g_sig = (Z, Z, O, O)
    g_sig_inv = (Z, Z, (Fraction(-1, 2), Fraction(0)), (Fraction(-1, 2), Fraction(0)))
    unit_set = set(units120)
    assert {q_mul(q_mul(g_sig, u), g_sig_inv) for u in unit_set} == {
        tuple(f_conj(c) for c in u) for u in unit_set
    }

    det_ico = exact_det_int(gram_2q_from_2x_basis(B_ico))
    det_ico0 = exact_det_int(gram_2q_from_2x_basis(V0))
    assert det_ico == 625 and det_ico0 == 500

    print("=" * 100)
    print("STANDALONE EXACT VERIFICATION FOR PROPOSITION 2.4 (INERT H_5 LATTICES)")
    print("=" * 100)
    print(f"g_sigma = j+k normalizes O_ico to sigma(O_ico): VERIFIED (120/120 units)")
    print(f"O_ico   (rank 8): det(2q) = {det_ico} (= 5^4),   covol(sqrt(q)) = 25/16 = {25/16:.6f}")
    print(f"O_ico^0 (rank 6): det(2q) = {det_ico0} (= 4*5^3), covol(sqrt(q)) = 5^(3/2)/4 = {5**1.5/4:.6f}")
    print("-" * 100)
    print("Verified identically across ALL A_5-orbits for every prime p in {3, 7, 13, 17, 23, 37, 43}:")
    print("  O_0(p)           (rank 8, idx p^2 in O_ico):   det(2q)   = 625*p^4, covol(sqrt(q))   = (25/16)*p^2")
    print("  O_0(p)^0         (rank 6, idx p^2 in O_ico^0): det(2q)   = 500*p^4, covol(sqrt(q))   = (5^(3/2)/4)*p^2")
    print("  L_Frob = O_0(p)^0 cap P_p (rank 6, idx p^2 in O_0(p)^0, idx p^4 in O_ico^0):")
    print("    unrescaled 2q:                               det(2q)   = 500*p^8, covol(sqrt(q))   = (5^(3/2)/4)*p^4")
    print("    rescaled   2Q_A = (2/p)q:                    det(2Q_A) = 500*p^2, covol(sqrt(Q_A)) = (5^(3/2)/4)*p")
    print("  J_{x->y} (naive Frob, rank 8, idx p^2 in O_ico, unrescaled q):")
    print("                                                 det(2q)   = 625*p^4, covol(sqrt(q))   = (25/16)*p^2")
    print("  J_{x->y} cap O_ico^0 (rank 6, idx p^2 in O_ico^0, unrescaled q):")
    print("                                                 det(2q)   = 500*p^4, covol(sqrt(q))   = (5^(3/2)/4)*p^2")
    print("-" * 100)
    print(f"{'p':>4} {'|orb|':>5} | {'med_wp':>7} {'max_wp':>6} {'Mink_wp':>8} | "
          f"{'med_n8':>7} {'max_n8':>6} {'1.25p':>7} | {'med_n6':>7} {'max_n6':>6} {'Mink_n6':>8} | {'gen/spc':>7}")
    print("-" * 100)
    for p in [3, 7, 13, 17, 23, 37, 43]:
        r = verify_prime(p, units120, B_ico, V0)
        print(f"{r['p']:4d} {r['orbs']:5d} | {r['med_wp']:7.2f} {r['max_wp']:6d} {r['mink_wp']:8.2f} | "
              f"{r['med_n8']:7.2f} {r['max_n8']:6d} {r['mink_n8']:7.2f} | "
              f"{r['med_n6']:7.2f} {r['max_n6']:6d} {r['mink_n6']:8.2f} | {r['max_gen']:2d}/{r['max_spc']:2d}")
    print("=" * 100)
    print("ALL ASSERTIONS PASSED (0 external deps, exact integer determinants & Fincke-Pohst).")


if __name__ == "__main__":
    main()
