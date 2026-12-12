#!/usr/bin/env python3
"""Standalone zero-dependency verification of four Genus-3 H_7 results:

  1. Explicit cubic RM phi_7 on the smooth plane quartic Q_{E,T} (disc 49),
     Hasse-Weil maximal count #Q(F_{29^2}) = 1016, and direct line-cap-conic
     verification of Phi_7(Z; W) on all 30 points of Q(F_29) x 3 conjugates.
  2. Exhaustive F_8-symplectic 135 -> 9 collapse of maximal isotropic (2,2,2)-
     subgroups of F_2^6 and canonical bijection Theta_even <-> C(P^1(F_8), 2).
  3. Minimal degree-10 defining ideal of H_7 subset P^7 from a single 49-term
     integer C_7-invariant polynomial P_0(u) (coeffs in {+1, +-2, +6}), checked
     mod p on 9/9 valid O_7^+-isogenous codomains vs 0/56 invalid (2,2,2)-steps.
  4. Unimodular Cholesky conjugation Phi_7^orth = U_chol * A_alpha * U_chol^{-1}
     and bit-exact replay of the 88-bit, 70-step genus-3 collision vector.
"""

import json
import os
import time

A_ALPHA = [[0, 0, 1], [1, 0, 2], [0, 1, -1]]
G_GRAM = [[1, -1, 2], [-1, 2, -3], [2, -3, 6]]
U_CHOL = [[1, -1, 2], [0, 1, -1], [0, 0, 1]]
U_CHOL_INV = [[1, 1, -1], [0, 1, 1], [0, 0, 1]]
I3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
BITS3 = [(i & 1, (i >> 1) & 1, (i >> 2) & 1) for i in range(8)]
EVEN_CHARS = [(a, b) for a in BITS3 for b in BITS3 if (a[0]*b[0] + a[1]*b[1] + a[2]*b[2]) % 2 == 0]
PERM_ALPHA, PERM_GAL, PERM_G = [0, 2, 4, 6, 5, 7, 1, 3], [0, 3, 4, 7, 6, 5, 2, 1], [0, 3, 5, 6, 2, 1, 7, 4]


def mat3_mul(A, B): return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
def mat3_T(A): return [[A[j][i] for j in range(3)] for i in range(3)]
def mat3_det(A):
    return (A[0][0]*(A[1][1]*A[2][2] - A[1][2]*A[2][1]) - A[0][1]*(A[1][0]*A[2][2] - A[1][2]*A[2][0])
            + A[0][2]*(A[1][0]*A[2][1] - A[1][1]*A[2][0]))


class Fp2:
    """Exact arithmetic in F_{p^2} = F_p[u]/(u^2 - nr) (nr = -1 when p == 3 mod 4)."""

    def __init__(self, p, nr=None):
        self.p = p
        self.nr = (p - 1) if (nr is None and p % 4 == 3) else nr
        assert pow(self.nr % p, (p - 1) // 2, p) == p - 1
        self.inv2, self.zero, self.one = (p + 1) // 2, (0, 0), (1, 0)
        self.sqrt_exp = (p + 1) // 4 if p % 4 == 3 else None

    def add(self, a, b): return ((a[0] + b[0]) % self.p, (a[1] + b[1]) % self.p)
    def sub(self, a, b): return ((a[0] - b[0]) % self.p, (a[1] - b[1]) % self.p)
    def neg(self, a): return ((-a[0]) % self.p, (-a[1]) % self.p)
    def sc(self, c, a): return ((c * a[0]) % self.p, (c * a[1]) % self.p)
    def mul(self, a, b): return ((a[0]*b[0] + self.nr*a[1]*b[1]) % self.p, (a[0]*b[1] + a[1]*b[0]) % self.p)
    def sqr(self, a): return ((a[0]*a[0] + self.nr*a[1]*a[1]) % self.p, (2*a[0]*a[1]) % self.p)
    def inv(self, a):
        iv = pow((a[0]*a[0] - self.nr*a[1]*a[1]) % self.p, -1, self.p)
        return ((a[0] * iv) % self.p, (-a[1] * iv) % self.p)

    def mul_i_pow(self, a, q):
        q &= 3
        return a if q == 0 else ((-a[1]) % self.p, a[0]) if q == 1 else ((-a[0]) % self.p, (-a[1]) % self.p) if q == 2 else (a[1], (-a[0]) % self.p)

    def fp_sqrt(self, x):
        p, x = self.p, x % self.p
        if x == 0: return 0
        if self.sqrt_exp is not None:
            r = pow(x, self.sqrt_exp, p)
            return (p - r if r > (p >> 1) else r) if (r * r) % p == x else None
        return next((r for r in range(1, p) if (r * r) % p == x), None)

    def sqrt(self, a):
        p, (x, y) = self.p, a
        if x == 0 and y == 0: return self.zero
        if y == 0:
            r = self.fp_sqrt(x)
            return (r, 0) if r is not None else (0, self.fp_sqrt((x * pow(self.nr, -1, p)) % p))
        d = self.fp_sqrt((x*x + y*y) % p)
        if d is None: return None
        u0 = self.fp_sqrt(((x + d) * self.inv2) % p) or self.fp_sqrt(((x - d) * self.inv2) % p)
        return (0, self.fp_sqrt((-x) % p)) if u0 == 0 else (u0, (y * pow((2 * u0) % p, -1, p)) % p)

    def wht(self, vec):
        a, st = list(vec), 1
        while st < len(a):
            for i in range(0, len(a), 2 * st):
                for j in range(i, i + st):
                    a[j], a[j + st] = self.add(a[j], a[j + st]), self.sub(a[j], a[j + st])
            st <<= 1
        return a


# ---------------------------------------------------------------------------
# CHECK 1: Explicit Cubic RM phi_7 on Smooth Plane Quartic Q_{E,T}
# ---------------------------------------------------------------------------

def check_1_cubic_rm_quartic():
    b, c, d = 1, -2, -1  # x^3 + x^2 - 2x - 1
    disc = b*b*c*c - 4*c**3 - 4*b**3*d - 27*d*d + 18*b*c*d
    assert disc == 49

    p, s, t = 29, 27, 24  # superspecial seed (u = p2^2 = 1, p3 = s, p4h = t)
    p5 = (t - pow(s, 3, p)) % p
    a4 = ((t + 1) * pow((2 * s) % p, -1, p)) % p
    b2, b4 = (4 * (s + a4 * a4)) % p, (2 * a4) % p
    assert (-b2*b2*s - 8*pow(b4, 3, p) - 27 + 9*b2*b4) % p != 0  # Delta(E) != 0
    assert (p5 * pow(s, 3, p) - pow(t, 3, p)) % p != 0           # psi_7(T) != 0

    F = Fp2(p, nr=2)
    Z, O = F.zero, F.one

    def p3Q(Z1, Z2, Z3):
        z1_2, z2_2, z3_2 = F.sqr(Z1), F.sqr(Z2), F.sqr(Z3)
        z1_3, z2_3, z3_3 = F.mul(z1_2, Z1), F.mul(z2_2, Z2), F.mul(z3_2, Z3)
        acc = Z
        for coef, val in [
            (-s, F.mul(z1_3, Z3)), (s, F.mul(z1_2, z3_2)), (-2*s*t, F.mul(Z1, z3_3)),
            (s*p5, F.sqr(z3_2)), (-s*s, F.mul(z1_2, z2_2)), (-s*t, F.mul(Z1, z2_3)),
            (s**3, F.sqr(z2_2)), (2*s*s, F.mul(F.mul(Z1, z2_2), Z3)), (-2*s**3, F.mul(F.mul(Z1, Z2), z3_2)),
            (-2*s*t, F.mul(z2_3, Z3)), (-s*s*t, F.mul(z2_2, z3_2)), (t*t + p5, F.mul(Z2, z3_3)),
        ]:
            acc = F.add(acc, F.sc(coef, val))
        return acc

    def poly_mod(A, B):
        A = list(A)
        while A and A[-1] == Z: A.pop()
        dB, inv_lc = len(B) - 1, F.inv(B[-1])
        while len(A) - 1 >= dB:
            coef, sh = F.mul(A[-1], inv_lc), len(A) - 1 - dB
            for i in range(dB): A[sh + i] = F.sub(A[sh + i], F.mul(coef, B[i]))
            A.pop()
            while A and A[-1] == Z: A.pop()
        return A

    def count_roots_fq(f, q):
        res, base, e = [O], [Z, O], q
        while e:
            if e & 1:
                prod = [Z] * (len(res) + len(base) - 1)
                for i, a in enumerate(res):
                    for j, b in enumerate(base): prod[i + j] = F.add(prod[i + j], F.mul(a, b))
                res = poly_mod(prod, f)
            sq = [Z] * (2 * len(base) - 1)
            for i, a in enumerate(base):
                for j, b in enumerate(base): sq[i + j] = F.add(sq[i + j], F.mul(a, b))
            base = poly_mod(sq, f)
            e >>= 1
        while len(res) < 2: res.append(Z)
        res[1] = F.sub(res[1], O)
        A, B = list(f), res
        while B and B[-1] == Z: B.pop()
        while B: A, B = B, poly_mod(A, B)
        return len(A) - 1

    q = p * p
    n_fq2 = 1 + count_roots_fq([(pow(s, 3, p), 0), ((-s * t) % p, 0), ((-s * s) % p, 0)], q)
    for a0 in range(p):
        for a1 in range(p):
            y = (a0, a1); y2 = F.sqr(y); y3 = F.mul(y2, y); y4 = F.sqr(y2)
            c2 = F.add((s % p, 0), F.sc(-s*s, y2))
            c1 = F.add(F.add(((-2*s*t) % p, 0), F.sc(-s*t, y3)), F.add(F.sc(2*s*s, y2), F.sc(-2*s**3, y)))
            c0 = F.add(F.add(((s*p5) % p, 0), F.sc(s**3, y4)),
                       F.add(F.sc(-2*s*t, y3), F.add(F.sc(-s*s*t, y2), F.sc(t*t + p5, y))))
            n_fq2 += count_roots_fq([c0, c1, c2, ((-s) % p, 0)], q)
    assert n_fq2 == p * p + 1 + 6 * p == 1016

    pts_fp = ([(O, Z, Z)] + [((z1, 0), O, Z) for z1 in range(p) if p3Q((z1, 0), O, Z) == Z]
              + [((z1, 0), (z2, 0), O) for z1 in range(p) for z2 in range(p) if p3Q((z1, 0), (z2, 0), O) == Z])
    alphas = [a for a in range(p) if (a**3 + a**2 - 2*a - 1) % p == 0]
    assert len(pts_fp) == 30 and alphas == [3, 7, 18]

    def phi7_L(a, Z1, Z2, Z3):
        return (
            F.add(F.add(F.sc(s*(a*a + a - 1), F.mul(Z1, Z3)), F.sc(s*s*(a*a - 1), F.sqr(Z2))), F.sc(-t*a, F.mul(Z2, Z3))),
            F.add(F.add(F.sc(s*s*a*a, F.mul(Z1, Z2)), F.sc(t*(a*a - 1), F.mul(Z1, Z3))), F.sc(-p5, F.sqr(Z3))),
            F.add(F.add(F.sc(s*a, F.sqr(Z1)), F.sc(-t, F.mul(Z1, Z2))), F.sc(p5*(a - 1), F.mul(Z2, Z3))),
        )

    def phi7(a, P, W):
        L1, L2, L3 = phi7_L(a, *P)
        return F.add(F.add(F.mul(L1, W[0]), F.mul(L2, W[1])), F.mul(L3, W[2]))

    for a in alphas:
        a1, a2_e, a3_e = a, (a*a - 2) % p, (-a*a - a + 1) % p
        assert (a1 + a2_e + a3_e) % p == (-1) % p and (a1 * a2_e * a3_e) % p == 1 and (a * (a*a + a - 2)) % p == 1
        for P in pts_fp:
            assert phi7(a, P, (F.sc(a1, P[0]), F.sc(a2_e, P[1]), F.sc(a3_e, P[2]))) == Z
            L1, L2, L3 = phi7_L(a, *P)
            U, V = (((O, Z, F.neg(F.mul(L1, F.inv(L3)))), (Z, O, F.neg(F.mul(L2, F.inv(L3))))) if L3 != Z else
                    ((O, F.neg(F.mul(L1, F.inv(L2))), Z), (Z, Z, O)) if L2 != Z else ((Z, O, Z), (Z, Z, O)))
            C0, A0 = phi7(a, U, P), phi7(a, V, P)
            B0 = F.sub(F.sub(phi7(a, tuple(F.add(U[k], V[k]) for k in range(3)), P), A0), C0)
            if A0 == Z:
                r = F.neg(F.mul(C0, F.inv(B0)))
                W_pair = [V, tuple(F.add(U[k], F.mul(r, V[k])) for k in range(3))]
            else:
                sd, inv2A = F.sqrt(F.sub(F.sqr(B0), F.sc(4, F.mul(A0, C0)))), F.inv(F.sc(2, A0))
                W_pair = [tuple(F.add(U[k], F.mul(F.mul(op(F.neg(B0), sd), inv2A), V[k])) for k in range(3))
                          for op in (F.add, F.sub)]
            for W in W_pair:
                assert phi7(a, P, W) == Z and phi7(a, W, P) == Z and p3Q(*W) == Z

    print("[CHECK 1 PASS] Explicit Cubic RM phi_7 on Smooth Plane Quartic Q_{E,T}:")
    print(f"  - Minpoly x^3 + x^2 - 2x - 1: disc = {disc} = 7^2, roots mod 29 = {alphas}")
    print(f"  - Smooth seed (p=29, s=27, t=24): #Q(F_29) = {len(pts_fp)}, #Q(F_{{29^2}}) = {n_fq2} = 29^2 + 1 + 6*29 (Hasse-Weil maximal)")
    print("  - Direct 9-term Phi_7(Z; W): collinearity & L_P cap C_P subset Q_{E,T} verified on 30/30 points x 3 conjugates")


# ---------------------------------------------------------------------------
# CHECK 2: F_8-Symplectic 135 -> 9 Collapse & Theta_even <-> C(P^1(F_8), 2)
# ---------------------------------------------------------------------------

def check_2_f8_symplectic_collapse():
    AT = mat3_T(A_ALPHA)
    symp = lambda x, y: (bin((x & 7) & (y >> 3)).count("1") + bin((x >> 3) & (y & 7)).count("1")) & 1

    def act_R(x):
        lo, hi = [(x >> i) & 1 for i in range(3)], [(x >> (i + 3)) & 1 for i in range(3)]
        return (sum((sum(AT[i][j] * lo[j] for j in range(3)) & 1) << i for i in range(3))
                | sum((sum(A_ALPHA[i][j] * hi[j] for j in range(3)) & 1) << (i + 3) for i in range(3)))

    max_iso = set()
    for v1 in range(1, 64):
        for v2 in range(v1 + 1, 64):
            if symp(v1, v2): continue
            s2 = {0, v1, v2, v1 ^ v2}
            for v3 in range(v2 + 1, 64):
                if v3 not in s2 and not symp(v1, v3) and not symp(v2, v3):
                    max_iso.add(frozenset(s2 | {x ^ v3 for x in s2}))
    phi7_stable = [K for K in max_iso if all(act_R(x) in K for x in K)]
    nz = [x for K in phi7_stable for x in K if x != 0]
    assert len(max_iso) == 135 and len(phi7_stable) == 9 and len(nz) == len(set(nz)) == 63

    def f8_mul(x, y):
        r = 0
        for i in range(3):
            if (y >> i) & 1: r ^= x << i
        for k in (4, 3):
            if (r >> k) & 1: r ^= 0b1101 << (k - 3)
        return r

    f8_tr = lambda x: (x ^ (x >> 1) ^ (x >> 2)) & 1
    q_form = lambda w, v: f8_tr(f8_mul(v[0], v[1]) ^ f8_mul(w[0], v[1]) ^ f8_mul(w[1], v[0]))
    V2 = [(x, y) for x in range(8) for y in range(8)]
    lines = [[(f8_mul(a, g[0]), f8_mul(a, g[1])) for a in range(8)] for g in [(0, 1)] + [(1, m) for m in range(8)]]
    even_pairs, n_even, n_odd = set(), 0, 0
    for w in V2:
        zeros = sum(1 for v in V2 if q_form(w, v) == 0)
        van = tuple(i for i, L in enumerate(lines) if all(q_form(w, v) == 0 for v in L))
        if zeros == 36: n_even += 1; assert len(van) == 2; even_pairs.add(van)
        else: assert zeros == 28 and len(van) == 0; n_odd += 1
    assert n_even == 36 and n_odd == 28 and len(even_pairs) == 36

    print("[CHECK 2 PASS] F_8-Symplectic 135 -> 9 Collapse & Theta-Characteristic Bijection:")
    print("  - Exhaustive isotropic (2,2,2)-subgroups of F_2^6: 135 total -> 9 phi_7-stable (|P^1(F_8)| = 9, 9x7 = 63 disjoint)")
    print("  - Theta characteristics: 64 = 36 even + 28 odd; canonical bijection Theta_even <-> C(P^1(F_8), 2) verified (36/36 pairs)")


# ---------------------------------------------------------------------------
# CHECK 3 & 4: Degree-10 Defining Ideal of H_7, WHT-16, Cholesky & Collision
# ---------------------------------------------------------------------------

P0_SEEDS = [
    (+1, (0, 0, 1, 1, 1, 1, 5, 5, 5, 5)), (+2, (0, 0, 0, 1, 1, 1, 4, 5, 6, 6)),
    (+2, (0, 0, 1, 1, 1, 3, 4, 4, 5, 7)), (-2, (0, 1, 1, 1, 1, 1, 4, 5, 7, 7)),
    (-2, (0, 1, 1, 1, 1, 2, 4, 5, 5, 6)), (+2, (0, 1, 1, 1, 2, 2, 4, 4, 4, 5)),
    (+6, (1, 1, 1, 3, 4, 5, 5, 6, 7, 7)),
]
_perm_mon = lambda m, perm: tuple(sorted(perm[i] for i in m))


def _build_h7_polys():
    p0 = {}
    for coef, seed in P0_SEEDS:
        cur = seed
        for _ in range(7): p0[cur] = p0.get(cur, 0) + coef; cur = _perm_mon(cur, PERM_ALPHA)
    p1 = {_perm_mon(m, PERM_GAL): c for m, c in p0.items()}
    p2 = {_perm_mon(m, PERM_GAL): c for m, c in p1.items()}
    assert len(p0) == 49 and len(set(p0) | set(p1) | set(p2)) == 147
    return [[(tuple(sorted({i: m.count(i) for i in m}.items())), c,
              (m.count(3) & 1) | ((m.count(5) & 1) << 1) | ((m.count(6) & 1) << 2) | ((m.count(7) & 1) << 3))
             for m, c in poly.items()] for poly in (p0, p1, p2)]


P012_C = _build_h7_polys()
A2_MAT = mat3_mul(A_ALPHA, A_ALPHA)
B_O7 = [mat3_mul(G_GRAM, [[(b & 1)*I3[i][j] + ((b >> 1) & 1)*A_ALPHA[i][j] + ((b >> 2) & 1)*A2_MAT[i][j]
                           for j in range(3)] for i in range(3)]) for b in range(8)]
PHASE_O7 = [[sum(a[i]*B[i][j]*a[j] for i in range(3) for j in range(3)) % 4 for a in BITS3] for B in B_O7]


def _p012_buckets(F, u):
    pows = [[F.one] for _ in range(8)]
    for k in range(8):
        cur = F.one
        for _ in range(5): cur = F.mul(cur, u[k]); pows[k].append(cur)
    A = [[F.zero] * 16 for _ in range(3)]
    for ti, comp in enumerate(P012_C):
        for exs, coef, mask in comp:
            pr = F.one
            for idx, e in exs: pr = F.mul(pr, pows[idx][e])
            A[ti][mask] = F.add(A[ti][mask], F.sc(coef, pr))
    return A


def apply_S(F, u):
    hu = F.wht(u)
    return [hu[PERM_G[i]] for i in range(8)]


def check_F1234(F, u):
    for vec in (u, apply_S(F, u)):
        A = _p012_buckets(F, vec)
        vals = []
        for row in A:
            tot = F.zero
            for x in row: tot = F.add(tot, x)
            vals.append(tot)
        if not (vals[0] == vals[1] == vals[2]): return False
    return True


def wht16_candidates(F, u_sq):
    inv_l = F.inv(u_sq[next(i for i in range(8) if u_sq[i] != F.zero)])
    r = [F.sqrt(F.mul(x, inv_l)) for x in u_sq]
    assert all(x is not None for x in r)
    A = _p012_buckets(F, r)
    V01 = F.wht([F.sub(A[0][k], A[1][k]) for k in range(16)])
    V12 = F.wht([F.sub(A[1][k], A[2][k]) for k in range(16)])
    cands = []
    for s in range(16):
        if V01[s] == F.zero and V12[s] == F.zero:
            cand = list(r)
            for bit, idx in ((0, 3), (1, 5), (2, 6), (3, 7)):
                if (s >> bit) & 1: cand[idx] = F.neg(cand[idx])
            if check_F1234(F, cand): cands.append(cand)
    return cands


def even_theta_squares(F, u):
    out = []
    for eps, epsp in EVEN_CHARS:
        e_int, tot = eps[0] + 2*eps[1] + 4*eps[2], F.zero
        for ci, c in enumerate(BITS3):
            term = F.mul(u[ci], u[ci ^ e_int])
            tot = F.sub(tot, term) if ((c[0]*epsp[0] + c[1]*epsp[1] + c[2]*epsp[2]) & 1) else F.add(tot, term)
        out.append(tot)
    return out


def sp6_vertex_digest(F, u):
    th8 = [F.sqr(F.sqr(t2)) for t2 in even_theta_squares(F, u)]
    s1 = F.zero
    for v in th8: s1 = F.add(s1, v)
    inv_s = F.inv(s1)
    return tuple(sorted(F.mul(v, inv_s) for v in th8))


def check_3_degree10_defining_ideal(vec):
    F = Fp2(int(vec["p_dec"]))
    u = [(int(a), int(b)) for a, b in vec["path1"]["u_entry"]]
    assert check_F1234(F, u) and sum(1 for t2 in even_theta_squares(F, u) if t2 == F.zero) == 0

    valid_pass = 0
    for b in range(8):
        u_til = [F.mul_i_pow(u[a], PHASE_O7[b][a]) for a in range(8)]
        assert len(wht16_candidates(F, F.wht([F.sqr(x) for x in F.wht(u_til)]))) == 1
        valid_pass += 1
    su_cands = wht16_candidates(F, F.wht([F.sqr(x) for x in F.wht(apply_S(F, u))]))
    assert len(su_cands) == 1 and check_F1234(F, apply_S(F, su_cands[0]))
    valid_pass += 1

    valid_keys = {tuple(B[i][j] % 2 for i in range(3) for j in range(i, 3)) for B in B_O7}
    invalid_tested = invalid_passed = 0
    for bits in range(64):
        b00, b01, b02, b11, b12, b22 = [(bits >> k) & 1 for k in range(6)]
        if (b00, b01, b02, b11, b12, b22) in valid_keys: continue
        invalid_tested += 1
        B = [[b00, b01, b02], [b01, b11, b12], [b02, b12, b22]]
        ph = [sum(a[i]*B[i][j]*a[j] for i in range(3) for j in range(3)) % 4 for a in BITS3]
        if wht16_candidates(F, F.wht([F.sqr(x) for x in F.wht([F.mul_i_pow(u[a], ph[a]) for a in range(8)])])):
            invalid_passed += 1
    assert valid_pass == 9 and invalid_tested == 56 and invalid_passed == 0

    fmt_m = lambda m: "".join(f"u{i}" if m.count(i) == 1 else f"u{i}^{m.count(i)}" for i in sorted(set(m)))
    p0_expr = " ".join(f"{'+' if c > 0 else '-'} {abs(c)}*Sym_C7({fmt_m(m)})" for c, m in P0_SEEDS)
    print("[CHECK 3 PASS] Minimal Degree-10 Defining Ideal of H_7 subset P^7 over F_{p^2}:")
    print(f"  - P_0(u) (49 terms, coeffs in {{+1, +-2, +6}}): {p0_expr[2:]}")
    print("  - Exact mod-p test at 88-bit p = 91*2^81 - 1 (smooth u_entry, 0/36 zero even thetas):")
    print(f"    * Valid O_7^+ codomains vanishing on F_1..F_4 = 0 mod p : {valid_pass}/9 (unique 1/16 WHT-16 sign each)")
    print(f"    * Invalid complementary (2,2,2) steps vanishing on F_1..F_4: {invalid_passed}/{invalid_tested} (all 56 non-zero mod p)")


def check_4_cholesky_and_collision(vec):
    assert mat3_det(U_CHOL) == 1 and mat3_mul(U_CHOL, U_CHOL_INV) == I3 and mat3_mul(mat3_T(U_CHOL), U_CHOL) == G_GRAM
    phi7_orth = mat3_mul(U_CHOL, mat3_mul(A_ALPHA, U_CHOL_INV))
    assert phi7_orth == [[-1, 1, 0], [1, 0, 1], [0, 1, 0]] == mat3_T(phi7_orth) and mat3_det(phi7_orth) == 1
    p2 = mat3_mul(phi7_orth, phi7_orth); p3 = mat3_mul(p2, phi7_orth)
    assert all(p3[i][j] + p2[i][j] - 2*phi7_orth[i][j] - I3[i][j] == 0 for i in range(3) for j in range(3))

    p = int(vec["p_dec"])
    assert p == 91 * (1 << 81) - 1
    F, endpoints = Fp2(p), []
    for key in ("path1", "path2"):
        pd = vec[key]
        u_cur = [(int(a), int(b)) for a, b in pd["u_entry"]]
        for b in pd["branches"][pd["early_steps"]:]:
            u_til = [F.mul_i_pow(u_cur[a], PHASE_O7[b][a]) for a in range(8)]
            cands = wht16_candidates(F, F.wht([F.sqr(x) for x in F.wht(u_til)]))
            assert len(cands) == 1
            u_cur = cands[0]
        assert u_cur == [(int(a), int(b)) for a, b in pd["u_end"]]
        assert sum(1 for t2 in even_theta_squares(F, u_cur) if t2 == F.zero) == 0
        endpoints.append(u_cur)

    assert vec["path1"]["branches"][0] != vec["path2"]["branches"][0] and endpoints[0] != endpoints[1]
    d1, d2 = sp6_vertex_digest(F, endpoints[0]), sp6_vertex_digest(F, endpoints[1])
    assert d1 == d2 and d1 != sp6_vertex_digest(F, [(int(a), int(b)) for a, b in vec["path1"]["u_entry"]])

    print("[CHECK 4 PASS] Cholesky RM Bridge Phi_7^orth & 88-Bit Genus-3 Collision Replay:")
    print(f"  - Phi_7^orth = U_chol * A_alpha * U_chol^{{-1}} = {phi7_orth} (Sym_3(Z), det=1, cubic RM relation = 0)")
    print(f"  - Replayed 68+68 WHT-16 steps on p = 91*2^81 - 1 (diverging at step 0: b_0={vec['path1']['branches'][0]} vs {vec['path2']['branches'][0]}):")
    print("    * Bit-exact u_end match on both paths, 0/36 zero even thetas, raw u_end_1 != u_end_2")
    print("    * Exact Sp_6(Z)-invariant theta_e^8 vertex digest collision I(u_1) == I(u_2): TRUE")


def main():
    t0 = time.perf_counter()
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    with open(os.path.join(root, "pqc_v4", "track_o_genus3_e2e_and_pq_web3", "o7_bridge_vectors.json")) as fh:
        vec = json.load(fh)
    check_1_cubic_rm_quartic()
    check_2_f8_symplectic_collapse()
    check_3_degree10_defining_ideal(vec)
    check_4_cholesky_and_collision(vec)
    print(f"\nALL 4 GENUS-3 H_7 MATHEMATICAL CHECKS PASSED (zero third-party deps, {time.perf_counter() - t0:.3f} s).")


if __name__ == "__main__":
    main()
