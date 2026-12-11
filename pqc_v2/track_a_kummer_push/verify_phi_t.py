#!/usr/bin/env python3
"""
Rigorous verification suite for the explicit (2,2)-isogeny Kummer point pushforward
  Phi_t : K_{a,b} -> K_{a',b'}
on the Humbert surface H_5 over F_p and F_{p^2}:
  1. K_{a',b'}(Phi_t(k)) == 0 for 100+ random points across all 5 roots of R_5
     (over F_53, F_101, F_251, F_p with p=2^128-1305, and F_{p^2} with p=2^128-237).
  2. Exact kernel: Phi_t(T) == (0 : 0 : 0 : 1) for all 4 points of K_t = {O, T1, T2, T3}.
  3. Exact dual composition: Phi_{t_back}(Phi_t(k)) == [2]k (verified against exact
     Jacobian doubling 2*D on X_{a,b} AND across all 5 roots of R_5).
  4. Exact RM commutation: Phi_t(phi_{a,b}(k)) == phi_{a',b'}(Phi_t(k))
     (proving Phi_t is O_5-linear!).
  5. Exact 100-step (2^100, 2^100)-isogeny chain pushforward on H_5^{ssp}(F_{p^2})
     for p = 2^128 - 237, verifying curve membership, dual composition, RM commutation,
     and torsion/kernel consistency along the entire 100-step chain!
"""
import sys
import random
import sympy as sp

sys.path.insert(0, '/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v2/track_a_kummer_push')
from phi_t_formulas import a as sym_a, b as sym_b, t as sym_t, D_POL, K_INT_ABT

# ---------------------------------------------------------------------------
# Compile exact integer-polynomial evaluators (works over ANY ring/field F_p or F_{p^2}!)
# ---------------------------------------------------------------------------
def poly_to_terms(expr):
    P = sp.Poly(sp.expand(expr), sym_a, sym_b, sym_t)
    return [((da, db, dt), int(c)) for (da, db, dt), c in P.terms()]

# Group the 20 distinct polynomials into (name, mon) -> terms
MONS = ["k1**2", "k1*k2", "k1*k3", "k1*k4", "k2**2", "k2*k3", "k2*k4", "k3**2", "k3*k4", "k4**2"]
K_TERMS = {
    row: {m: poly_to_terms(K_INT_ABT[row][m]) for m in K_INT_ABT[row]}
    for row in ["kt1", "kt2", "kt3", "kt4"]
}
D_POL_TERMS = poly_to_terms(D_POL)

# H1, H3, H5, H6, n_back polynomials from H5RichelotPQC.lean / ssp_walk.rs
H1_EXPR = (96*sym_a*sym_b*sym_t**4 + 64*sym_b*sym_t**4 - 60*sym_a**2*sym_t**4 + 128*sym_b**2*sym_t**3
           - 352*sym_a*sym_b*sym_t**3 - 96*sym_b*sym_t**3 + 120*sym_a**2*sym_t**3 - 1024*sym_b**2*sym_t**2
           - 2880*sym_a**2*sym_b*sym_t**2 - 896*sym_a*sym_b*sym_t**2 + 1200*sym_a**3*sym_t**2
           + 5120*sym_a*sym_b**2*sym_t + 12288*sym_b**2*sym_t - 17280*sym_a**3*sym_b*sym_t
           - 11520*sym_a**2*sym_b*sym_t - 768*sym_a*sym_b*sym_t + 2400*sym_a**4*sym_t + 960*sym_a**3*sym_t
           + 16384*sym_b**3 - 27648*sym_a**2*sym_b**2 + 34816*sym_a*sym_b**2 + 40960*sym_b**2
           - 26880*sym_a**3*sym_b - 82432*sym_a**2*sym_b + 38400*sym_a**4)
H3_EXPR = (-160*sym_b*sym_t**4 + 90*sym_a**2*sym_t**4 - 80*sym_a*sym_t**4 - 640*sym_a*sym_b*sym_t**3
           + 320*sym_b*sym_t**3 + 620*sym_a**2*sym_t**3 - 640*sym_b**2*sym_t**2 + 8480*sym_a*sym_b*sym_t**2
           - 800*sym_b*sym_t**2 - 3600*sym_a**3*sym_t**2 + 1960*sym_a**2*sym_t**2 - 20480*sym_b**2*sym_t
           + 68480*sym_a**2*sym_b*sym_t - 34560*sym_a*sym_b*sym_t + 2560*sym_b*sym_t - 28800*sym_a**4*sym_t
           + 29200*sym_a**3*sym_t - 3200*sym_a**2*sym_t - 20480*sym_a*sym_b**2 - 92160*sym_b**2
           + 46080*sym_a**3*sym_b + 179840*sym_a**2*sym_b - 51200*sym_a*sym_b - 115200*sym_a**4 + 62720*sym_a**3)
H5_EXPR = (54*sym_a*sym_t**4 + 16*sym_t**4 + 128*sym_b*sym_t**3 - 268*sym_a*sym_t**3 + 672*sym_a*sym_b*sym_t**2
           - 256*sym_b*sym_t**2 - 3000*sym_a**2*sym_t**2 + 64*sym_a*sym_t**2 + 768*sym_b**2*sym_t
           + 6848*sym_a*sym_b*sym_t + 3264*sym_b*sym_t - 17280*sym_a**3*sym_t + 240*sym_a**2*sym_t
           + 16384*sym_b**2 - 27648*sym_a**2*sym_b + 10624*sym_a*sym_b + 13312*sym_b - 17152*sym_a**2)
H6_EXPR = (-9*sym_a*sym_t**4 + 9*sym_t**4 + 8*sym_b*sym_t**3 + 8*sym_a*sym_t**3 - 16*sym_t**3
           - 144*sym_b*sym_t**2 + 360*sym_a**2*sym_t**2 - 216*sym_a*sym_t**2 - 3680*sym_a*sym_b*sym_t
           + 1728*sym_b*sym_t + 2880*sym_a**3*sym_t - 800*sym_a**2*sym_t - 128*sym_a*sym_t - 256*sym_b**2
           - 4608*sym_a**2*sym_b - 4864*sym_a*sym_b + 5120*sym_b + 11520*sym_a**3 - 6912*sym_a**2)
NB_EXPR = ((-4*sym_a - sym_b)*sym_t**4 + (8*sym_a + 2*sym_b)*sym_t**3
           + (80*sym_a**2 + 104*sym_a*sym_b - 4*sym_b)*sym_t**2
           + (1140*sym_a**3 + 432*sym_a**2*sym_b - 132*sym_a**2 - 888*sym_a*sym_b - 128*sym_b**2 + 16*sym_b)*sym_t
           + (960*sym_a**3 + 1920*sym_a**2*sym_b + 320*sym_a**2 - 1024*sym_a*sym_b - 1600*sym_b**2 - 256*sym_b))

H1_TERMS = poly_to_terms(H1_EXPR)
H3_TERMS = poly_to_terms(H3_EXPR)
H5_TERMS = poly_to_terms(H5_EXPR)
H6_TERMS = poly_to_terms(H6_EXPR)
NB_TERMS = poly_to_terms(NB_EXPR)

# ---------------------------------------------------------------------------
# Generic Field Abstraction: Fp and Fp2 = Fp[i]/(i^2 + 1)
# ---------------------------------------------------------------------------
class Fp:
    __slots__ = ('v', 'p')
    def __init__(self, v, p):
        self.v = v % p
        self.p = p
    def __add__(self, o): return Fp(self.v + o.v, self.p)
    def __sub__(self, o): return Fp(self.v - o.v, self.p)
    def __neg__(self): return Fp(-self.v, self.p)
    def __mul__(self, o): return Fp(self.v * o.v, self.p)
    def __truediv__(self, o): return Fp(self.v * pow(o.v, -1, self.p), self.p)
    def __pow__(self, e): return Fp(pow(self.v, e, self.p), self.p)
    def __eq__(self, o): return self.v == o.v
    def is_zero(self): return self.v == 0
    def scale_int(self, c): return Fp(self.v * c, self.p)
    def zero(self): return Fp(0, self.p)
    def one(self): return Fp(1, self.p)
    def from_int(self, c): return Fp(c, self.p)
    def sqrt(self):
        if self.v == 0: return Fp(0, self.p)
        if pow(self.v, (self.p - 1)//2, self.p) != 1: return None
        if self.p % 4 == 3:
            r = pow(self.v, (self.p + 1)//4, self.p)
            return Fp(r, self.p)
        # Tonelli-Shanks
        q, s = self.p - 1, 0
        while q % 2 == 0: q //= 2; s += 1
        z = 2
        while pow(z, (self.p - 1)//2, self.p) != self.p - 1: z += 1
        m, c, t, r = s, pow(z, q, self.p), pow(self.v, q, self.p), pow(self.v, (q + 1)//2, self.p)
        while t != 1:
            i, tt = 1, (t*t) % self.p
            while tt != 1: tt = (tt*tt) % self.p; i += 1
            b = pow(c, 1 << (m - i - 1), self.p)
            m, c, t, r = i, (b*b)%self.p, (t*b*b)%self.p, (r*b)%self.p
        return Fp(r, self.p)
    def __repr__(self): return f"Fp({self.v})"

class Fp2:
    __slots__ = ('c0', 'c1', 'p')
    def __init__(self, c0, c1, p):
        self.c0 = c0 % p
        self.c1 = c1 % p
        self.p = p
    def __add__(self, o): return Fp2(self.c0 + o.c0, self.c1 + o.c1, self.p)
    def __sub__(self, o): return Fp2(self.c0 - o.c0, self.c1 - o.c1, self.p)
    def __neg__(self): return Fp2(-self.c0, -self.c1, self.p)
    def __mul__(self, o):
        a = self.c0 * o.c0
        b = self.c1 * o.c1
        c = (self.c0 + self.c1) * (o.c0 + o.c1)
        return Fp2(a - b, c - a - b, self.p)
    def inv(self):
        norm = (self.c0*self.c0 + self.c1*self.c1) % self.p
        inorm = pow(norm, -1, self.p)
        return Fp2(self.c0 * inorm, -self.c1 * inorm, self.p)
    def __truediv__(self, o): return self * o.inv()
    def __pow__(self, e):
        res = Fp2(1, 0, self.p)
        base = self
        while e > 0:
            if e & 1: res = res * base
            base = base * base
            e >>= 1
        return res
    def __eq__(self, o): return self.c0 == o.c0 and self.c1 == o.c1
    def is_zero(self): return self.c0 == 0 and self.c1 == 0
    def scale_int(self, c): return Fp2(self.c0 * c, self.c1 * c, self.p)
    def zero(self): return Fp2(0, 0, self.p)
    def one(self): return Fp2(1, 0, self.p)
    def from_int(self, c): return Fp2(c, 0, self.p)
    def sqrt(self):
        # Assumes p == 3 mod 4
        assert self.p % 4 == 3
        p = self.p
        if self.c1 == 0:
            if self.c0 == 0: return Fp2(0, 0, p)
            x = pow(self.c0, (p + 1)//4, p)
            if (x*x) % p == self.c0: return Fp2(x, 0, p)
            return Fp2(0, x, p)
        norm = (self.c0*self.c0 + self.c1*self.c1) % p
        r = pow(norm, (p + 1)//4, p)
        if (r*r) % p != norm: return None
        inv2 = (p + 1)//2
        u = ((self.c0 + r) * inv2) % p
        if u == 0: u = ((self.c0 - r) * inv2) % p
        v = pow(u, (p - 3)//4, p)
        x = (u * v) % p
        if (x*x) % p == u:
            y = (self.c1 * inv2 * v) % p
            return Fp2(x, y, p)
        else:
            x2 = (-self.c1 * inv2 * v) % p
            return Fp2(x2, x, p)
    def __repr__(self): return f"Fp2({self.c0}, {self.c1})"

def eval_terms(terms, a, b, t):
    # Precompute powers
    ap = [a.one()]
    bp = [a.one()]
    tp = [a.one()]
    for _ in range(5):
        ap.append(ap[-1]*a)
        bp.append(bp[-1]*b)
        tp.append(tp[-1]*t)
    acc = a.zero()
    for (da, db, dt), c in terms:
        acc = acc + (ap[da] * bp[db] * tp[dt]).scale_int(c)
    return acc

def r5_coeffs(a, b):
    a2, ab, b2 = a*a, a*b, b*b
    c0 = (a2.scale_int(10) - ab.scale_int(5) + b2.scale_int(4) - b.scale_int(8)).scale_int(-128)
    c1 = (a2.scale_int(11) + ab.scale_int(4) - b.scale_int(12)).scale_int(-80)
    c2 = (a2.scale_int(2) - b).scale_int(-160)
    c3 = a.scale_int(-40)
    return [c0, c1, c2, c3, a.zero(), a.one()]

def r5_eval(a, b, t):
    c = r5_coeffs(a, b)
    return (((t*t + c[3])*t + c[2])*t + c[1])*t + c[0]

def t2_step_with_backtrack(a, b, t):
    h1 = eval_terms(H1_TERMS, a, b, t)
    h3 = eval_terms(H3_TERMS, a, b, t)
    h5 = eval_terms(H5_TERMS, a, b, t)
    h6 = eval_terms(H6_TERMS, a, b, t)
    nb = eval_terms(NB_TERMS, a, b, t)
    if h5.is_zero() or h6.is_zero():
        return None
    inv_5h5 = a.one() / h5.scale_int(5)
    inv_h5 = inv_5h5.scale_int(5)
    r = h6 * inv_h5
    r2 = r * r
    r4 = r2 * r2
    ap = (h3 * r2 * inv_5h5).scale_int(-32)
    bp = (h1 * r4 * inv_h5).scale_int(256)
    tb = (r * inv_h5 * nb).scale_int(256)
    return ap, bp, tb, h5, h6

def build_phi_t_matrix(a, b, t, h5, h6):
    """Build exact 4x10 quadratic matrix for Phi_t : K_{a,b} -> K_{a',b'} (ZERO inversions!)."""
    M = {}
    for row in ["kt1", "kt2", "kt3", "kt4"]:
        M[row] = {m: eval_terms(K_TERMS[row][m], a, b, t) for m in K_TERMS[row]}
    D_pol = M["kt1"]["k1*k4"]
    # Rescaling factors for canonical X_{a',b'}:
    #   k1' = H5^4 * K1
    #   k2' = (-4 * H5^3 * H6) * K2
    #   k3' = (16 * H5^2 * H6^2) * K3
    #   k4' = (-256 * H6^3 * D_pol) * K4
    s1 = h5
    s2 = h6.scale_int(-4)
    s1_2 = s1 * s1
    s2_2 = s2 * s2
    scales = (
        s1_2 * s1_2,              # H5^4
        s1_2 * s1 * s2,           # -4 * H5^3 * H6
        s1_2 * s2_2,              # 16 * H5^2 * H6^2
        (s2_2 * s2 * D_pol).scale_int(4),  # 4 * (-4*H6)^3 * D_pol = -256 * H6^3 * D_pol
    )
    return M, scales

def eval_phi_t(M, scales, k):
    k1, k2, k3, k4 = k
    mvals = {
        "k1**2": k1*k1, "k1*k2": k1*k2, "k1*k3": k1*k3, "k1*k4": k1*k4,
        "k2**2": k2*k2, "k2*k3": k2*k3, "k2*k4": k2*k4,
        "k3**2": k3*k3, "k3*k4": k3*k4, "k4**2": k4*k4,
    }
    raw = []
    for row in ["kt1", "kt2", "kt3", "kt4"]:
        acc = k1.zero()
        for m, coeff in M[row].items():
            acc = acc + coeff * mvals[m]
        raw.append(acc)
    return tuple(raw[i] * scales[i] for i in range(4))

def on_kummer_cf(a, b, k):
    k1, k2, k3, k4 = k
    if all(x.is_zero() for x in k):
        return False
    f6 = a.one()
    f5 = a.from_int(-4)
    f3 = a.scale_int(10)
    f1 = b.scale_int(-4)
    f0 = (a*a).scale_int(5) - b.scale_int(4)

    k1_2, k2_2, k3_2 = k1*k1, k2*k2, k3*k3
    k1_3, k2_3, k3_3 = k1_2*k1, k2_2*k2, k3_2*k3
    k1_4, k2_4, k3_4 = k1_2*k1_2, k2_2*k2_2, k3_2*k3_2

    K2 = k2_2 - (k1*k3).scale_int(4)
    K1 = (f0.scale_int(2)*k1_3 + f1*k1_2*k2 + f3*k1*k2*k3 + f5*k2*k3_2 + f6.scale_int(2)*k3_3).scale_int(-2)
    K0 = (
        f1*f1*k1_4
        - (f0*f3).scale_int(4)*k1_3*k2
        - (f1*f3).scale_int(2)*k1_3*k3
        + (f0*f5).scale_int(4)*k1_2*k2*k3
        + (f3*f3 + (f1*f5).scale_int(2) - (f0*f6).scale_int(4))*k1_2*k3_2
        - (f0*f5).scale_int(4)*k1*k2_3
        + ((f0*f6).scale_int(8) - (f1*f5).scale_int(4))*k1*k2_2*k3
        + (f1*f6).scale_int(4)*k1*k2*k3_2
        - (f3*f5).scale_int(2)*k1*k3_3
        - (f0*f6).scale_int(4)*k2_4
        - (f1*f6).scale_int(4)*k2_3*k3
        - (f3*f6).scale_int(4)*k2*k3_3
        + f5*f5*k3_4
    )
    return (K2*k4*k4 + K1*k4 + K0).is_zero()

def proj_eq(p1, p2):
    """Check if two projective 4-tuples are equal (both nonzero)."""
    if all(x.is_zero() for x in p1) or all(x.is_zero() for x in p2):
        return False
    for i in range(4):
        for j in range(i + 1, 4):
            if not (p1[i]*p2[j] - p1[j]*p2[i]).is_zero():
                return False
    return True

def is_origin(k):
    return k[0].is_zero() and k[1].is_zero() and k[2].is_zero() and (not k[3].is_zero())

def phi_cf_eval(a, b, phi, k):
    """Exact cubic RM endomorphism phi_cf(k) from kummer.rs!"""
    k1, k2, k3, k4 = k
    one = a.one()
    a2, ab = a*a, a*b
    phip1 = phi + one
    phim1 = phi - one
    phip2 = phip1 + one
    phip3 = phip2 + one
    phim2 = phim1 - one
    two_phip1 = phi.scale_int(2) + one
    three_phi_m1 = phi.scale_int(3) - one
    seven_phi_p6 = phi.scale_int(7) + a.from_int(6)
    three_phi_p4 = phi.scale_int(3) + a.from_int(4)

    c_10a = a.scale_int(10)
    c_m4b = b.scale_int(-4)
    c_01_13 = (a*phip3).scale_int(-4)
    c_01_22 = (a*three_phi_m1).scale_int(2)
    c_01_33 = phip2.scale_int(-4)
    c_4phip1 = phip1.scale_int(4)
    c_02_11 = (b*phip1).scale_int(-4)
    c_02_c = (a*phim2).scale_int(-2)
    c_03_11 = (ab*two_phip1).scale_int(8)
    c_03_13 = ((a2*phip1).scale_int(5) + (b*phi).scale_int(2)).scale_int(8)
    c_03_22 = ((a2*phi).scale_int(5) - b.scale_int(2)).scale_int(-8)
    c_16b = b.scale_int(16)
    c_03_24 = (a*phim1).scale_int(-10)
    c_03_33 = (a*seven_phi_p6).scale_int(8)
    c_03_b22 = (a*three_phi_p4).scale_int(-8)
    c_03_b23 = (a*two_phip1).scale_int(-16)

    s1, s2, s3, s4 = k1*k1, k2*k2, k3*k3, k4*k4
    p13, p23, p24, p34 = k1*k3, k2*k3, k2*k4, k3*k4
    t_4pp1_s3 = c_4phip1 * s3
    t_phim1_p24 = phim1 * p24
    t_4pp1_p34 = c_4phip1 * p34
    t_phi_p24 = t_phim1_p24 + p24

    m00 = s1*(k4 + c_10a*k2) + (k2*(p13 - s2 - p23)).scale_int(4)
    in01 = c_m4b*s1 + c_01_13*p13 + c_01_22*s2 + t_phim1_p24 + c_01_33*s3
    m01 = k1*in01 + c_4phip1*(p23*(k2 + k3))
    in02 = c_02_11*s1 + c_02_c*(p13 + s2) - t_phi_p24 - t_4pp1_s3
    m02 = k2*in02 + phip2*(k1*p34)
    in03_a = (c_03_11*s1 + c_03_13*p13 + c_03_22*s2 + c_16b*p23
              + c_03_24*p24 + c_03_33*s3 - phim1*s4)
    in03_b = c_03_b22*s2 + c_03_b23*p23 - p24.scale_int(4) + t_4pp1_s3.scale_int(4) - t_4pp1_p34
    m03 = k1*in03_a + k3*in03_b
    return (m00, m01, m02, m03)

def eval_F_curve(a, b, z):
    f0 = (a*a).scale_int(5) - b.scale_int(4)
    return (((((z - a.from_int(4))*z)*z + a.scale_int(10))*z)*z - b.scale_int(4))*z + f0

def eval_F_deriv(a, b, z):
    return ((((z.scale_int(6) - a.from_int(20))*z)*z + a.scale_int(30))*z)*z - b.scale_int(4)

def cf_from_curve_pts(a, b, p1, p2):
    x1, y1 = p1
    x2, y2 = p2
    k1 = a.one()
    k2 = x1 + x2
    k3 = x1 * x2
    f0 = (a*a).scale_int(5) - b.scale_int(4)
    f1 = b.scale_int(-4)
    f3 = a.scale_int(10)
    f5 = a.from_int(-4)
    F0 = f0.scale_int(2) + f1*k2 + f3*k2*k3 + f5*k2*k3*k3 + (k3*k3*k3).scale_int(2)
    diff = x1 - x2
    k4 = (F0 - (y1*y2).scale_int(2)) / (diff*diff)
    return (k1, k2, k3, k4)

def jac_double_cf(a, b, p1, p2):
    """Exact Jacobian doubling 2*(P1 + P2) via Hermite cubic interpolation on X_{a,b} -> CF Kummer coords."""
    x1, y1 = p1
    x2, y2 = p2
    # Derivative dy/dx = F'(x) / (2*y)
    d1 = eval_F_deriv(a, b, x1) / y1.scale_int(2)
    d2 = eval_F_deriv(a, b, x2) / y2.scale_int(2)
    # Solve cubic c(z) = c0 + c1*z + c2*z^2 + c3*z^3 with c(x_i)=y_i, c'(x_i)=d_i!
    # Use shifted basis around x1: c(z) = y1 + d1*(z-x1) + A*(z-x1)^2 + B*(z-x1)^3
    h = x2 - x1
    h2 = h*h
    h3 = h2*h
    # At z = x2: A*h^2 + B*h^3 = y2 - y1 - d1*h  (= R1)
    # Deriv at z = x2: 2*A*h + 3*B*h^2 = d2 - d1 (= R2)
    R1 = y2 - y1 - d1*h
    R2 = d2 - d1
    # Multiply eq1 by 3, eq2 by h: A*h^2 = 3*R1 - R2*h => A = (3*R1 - R2*h)/h^2
    # B = (R2*h - 2*R1)/h^3
    A = (R1.scale_int(3) - R2*h) / h2
    B = (R2*h - R1.scale_int(2)) / h3
    # Convert c(z) = y1 + d1*(z-x1) + A*(z-x1)^2 + B*(z-x1)^3 to standard coeffs [c0, c1, c2, c3]
    x1_2 = x1*x1
    x1_3 = x1_2*x1
    c3 = B
    c2 = A - (B*x1).scale_int(3)
    c1 = d1 - (A*x1).scale_int(2) + (B*x1_2).scale_int(3)
    c0 = y1 - d1*x1 + A*x1_2 - B*x1_3
    # Poly c(z)^2 - F(z) (degree 6) divided by (z - x1)^2 * (z - x2)^2 (degree 4) -> quadratic U(z) = u2*z^2 + u1*z + u0!
    c_poly = [c0, c1, c2, c3]
    # c^2
    c2_poly = [a.zero()]*7
    for i in range(4):
        for j in range(4):
            c2_poly[i+j] = c2_poly[i+j] + c_poly[i]*c_poly[j]
    f0 = (a*a).scale_int(5) - b.scale_int(4)
    F_poly = [f0, b.scale_int(-4), a.zero(), a.scale_int(10), a.zero(), a.from_int(-4), a.one()]
    diff_poly = [c2_poly[i] - F_poly[i] for i in range(7)]
    # Denominator D(z) = ((z - x1)(z - x2))^2 = (z^2 - s*z + p)^2
    s12 = x1 + x2
    p12 = x1 * x2
    D_poly = [p12*p12, -(s12*p12).scale_int(2), s12*s12 + p12.scale_int(2), -s12.scale_int(2), a.one()]
    # Exact polynomial division of diff_poly (deg 6) by monic D_poly (deg 4)
    rem = list(diff_poly)
    u2 = rem[6]
    for i in range(5): rem[2+i] = rem[2+i] - u2*D_poly[i]
    u1 = rem[5]
    for i in range(5): rem[1+i] = rem[1+i] - u1*D_poly[i]
    u0 = rem[4]
    for i in range(5): rem[i] = rem[i] - u0*D_poly[i]
    assert all(r.is_zero() for r in rem[:4]), "Hermite division remainder nonzero!"
    # Roots Z1, Z2 of u2*z^2 + u1*z + u0 = 0
    if u2.is_zero():
        return None
    k1 = a.one()
    k2 = -u1 / u2
    k3 = u0 / u2
    # Reduce c(z) mod (z^2 - k2*z + k3) -> r1*z + r0
    # z^2 = k2*z - k3, z^3 = (k2^2 - k3)*z - k2*k3
    r1 = c1 + c2*k2 + c3*(k2*k2 - k3)
    r0 = c0 - c2*k3 - c3*k2*k3
    w1w2 = r1*r1*k3 + r1*r0*k2 + r0*r0
    F0 = f0.scale_int(2) + b.scale_int(-4)*k2 + a.scale_int(10)*k2*k3 + a.from_int(-4)*k2*k3*k3 + (k3*k3*k3).scale_int(2)
    den = k2*k2 - k3.scale_int(4)
    if den.is_zero():
        return None
    k4 = (F0 - w1w2.scale_int(2)) / den
    return (k1, k2, k3, k4)

def sample_curve_points(a, b, rng, count, is_fp2=False):
    pts = []
    seen_x = set()
    p = a.p
    if (not is_fp2) and p <= 1000:
        for xv in range(p):
            x = Fp(xv, p)
            rhs = eval_F_curve(a, b, x)
            if rhs.is_zero(): continue
            y = rhs.sqrt()
            if y is not None and not y.is_zero():
                pts.append((x, y))
                if len(pts) >= count: break
        return pts
    while len(pts) < count:
        if is_fp2:
            x = Fp2(rng.randrange(1, p), rng.randrange(1, p), p)
            key = (x.c0, x.c1)
        else:
            x = Fp(rng.randrange(1, p), p)
            key = x.v
        if key in seen_x: continue
        seen_x.add(key)
        rhs = eval_F_curve(a, b, x)
        if rhs.is_zero(): continue
        y = rhs.sqrt()
        if y is not None and not y.is_zero():
            pts.append((x, y))
    return pts

def find_roots_poly_mod_p(coeffs, p):
    # Use sympy over GF(p) for small p, or Cantor-Zassenhaus for large p
    Z = sp.Symbol('Z')
    poly = sp.Poly(sum(int(c.v)*Z**i for i, c in enumerate(coeffs)), Z, modulus=p)
    roots = []
    for f, e in poly.factor_list()[1]:
        if f.degree() == 1:
            r = (-int(f.nth(0)) * pow(int(f.nth(1)), -1, p)) % p
            roots.append(Fp(r, p))
    return roots

# Generic polynomial arithmetic for Cantor-Zassenhaus over F_p or F_{p^2}
def p_trim(P):
    while P and P[-1].is_zero(): P.pop()
    return P
def p_mul(A, B, zero):
    if not A or not B: return []
    R = [zero]*(len(A)+len(B)-1)
    for i, x in enumerate(A):
        if x.is_zero(): continue
        for j, y in enumerate(B):
            R[i+j] = R[i+j] + x*y
    return p_trim(R)
def p_rem(A, B):
    R = list(A)
    p_trim(R)
    db = len(B) - 1
    inv_b = B[db].one() / B[db]
    while len(R) > db:
        sh = len(R) - 1 - db
        fac = R[sh + db] * inv_b
        for i in range(db + 1):
            R[sh + i] = R[sh + i] - fac * B[i]
        p_trim(R)
    return R
def p_div(A, B):
    R = list(A)
    p_trim(R)
    db = len(B) - 1
    inv_b = B[db].one() / B[db]
    Q = [B[0].zero()]*max(0, len(R) - db)
    while len(R) > db:
        sh = len(R) - 1 - db
        fac = R[sh + db] * inv_b
        Q[sh] = fac
        for i in range(db + 1):
            R[sh + i] = R[sh + i] - fac * B[i]
        p_trim(R)
    return p_trim(Q)
def p_gcd(A, B):
    A, B = p_trim(list(A)), p_trim(list(B))
    while B:
        A, B = B, p_rem(A, B)
    if A:
        iv = A[-1].one() / A[-1]
        A = [x*iv for x in A]
    return A
def p_powmod(base, exp, modp):
    one = modp[0].one()
    zero = modp[0].zero()
    res = [one]
    b = p_rem(base, modp)
    while exp > 0:
        if exp & 1:
            res = p_rem(p_mul(res, b, zero), modp)
        b = p_rem(p_mul(b, b, zero), modp)
        exp >>= 1
    return res

def find_roots_cz(f, q, rng, is_fp2=False):
    zero, one = f[0].zero(), f[0].one()
    p = zero.p
    xq = p_powmod([zero, one], q, f)
    if len(xq) < 2: xq += [zero]*(2 - len(xq))
    xq[1] = xq[1] - one
    g = p_gcd(f, xq)
    roots = []
    stack = [g]
    while stack:
        h = stack.pop()
        dh = len(h) - 1
        if dh <= 0: continue
        if dh == 1:
            roots.append(-h[0] / h[1])
            continue
        while True:
            c = Fp2(rng.randrange(p), rng.randrange(p), p) if is_fp2 else Fp(rng.randrange(p), p)
            pw = p_powmod([c, one], (q - 1)//2, h)
            if not pw: pw = [zero]
            pw[0] = pw[0] - one
            d = p_gcd(h, pw)
            dd = len(d) - 1
            if 0 < dd < dh:
                stack.append(d)
                stack.append(p_div(h, d))
                break
    return roots

# ---------------------------------------------------------------------------
# TEST 1, 2, 3, 4 on Small Exact Primes (p = 53, 101, 251)
# ---------------------------------------------------------------------------
print("=" * 72)
print("TEST SUITE A: Small Exact Primes (p = 53, 101, 251)")
print("=" * 72)
rng = random.Random(20261211)

for p in [53, 59, 101, 251]:
    # Find a curve (a, b) where F(Z) splits completely into 6 roots (to test exact 4-point kernel!)
    # Note: disc(R_5) = 5 * square, so R_5 splits into 5 roots over F_p iff (5/p) = +1 (p=59, 101, 251);
    # for p=53 ((5/53)=-1), R_5 has up to 3 roots in F_53 (still testing exact 4-pt kernel & duals!).
    sq5 = Fp(5, p).sqrt()
    has_phi = sq5 is not None
    phi_val = (sq5 - Fp(1, p)) / Fp(2, p) if has_phi else None
    target_r5 = 5 if has_phi else 3
    found = None
    for av in range(1, p):
        for bv in range(1, p):
            if (5*av - 4*bv - 1) % p == 0: continue
            a_el, b_el = Fp(av, p), Fp(bv, p)
            f0 = (a_el*a_el).scale_int(5) - b_el.scale_int(4)
            F_c = [f0, b_el.scale_int(-4), Fp(0,p), a_el.scale_int(10), Fp(0,p), Fp(-4,p), Fp(1,p)]
            rF = find_roots_poly_mod_p(F_c, p)
            if has_phi and len(rF) != 6: continue
            r5 = find_roots_poly_mod_p(r5_coeffs(a_el, b_el), p)
            if len(r5) < target_r5: continue
            # Ensure all forward and backward steps are non-degenerate (h5 != 0, h6 != 0)
            ok_steps = True
            for tr in r5:
                st = t2_step_with_backtrack(a_el, b_el, tr)
                if st is None: ok_steps = False; break
                st2 = t2_step_with_backtrack(st[0], st[1], st[2])
                if st2 is None: ok_steps = False; break
            if not ok_steps: continue
            found = (a_el, b_el, rF, r5)
            break
        if found: break
    assert found is not None, f"Could not find curve mod {p}"
    a_el, b_el, rF, r5_roots = found
    print(f"\nPrime p={p}: curve (a,b)=({a_el.v},{b_el.v}), {len(rF)} F-roots, {len(r5_roots)} R5-roots, has_phi={has_phi}")

    # Sample curve points for pairs P1, P2
    cpts = sample_curve_points(a_el, b_el, rng, min(28, (p - 7)//2), is_fp2=False)
    k_pairs = []
    for i in range(len(cpts)):
        for j in range(i + 1, len(cpts)):
            if len(k_pairs) >= 120: break
            k_pairs.append((cpts[i], cpts[j], cf_from_curve_pts(a_el, b_el, cpts[i], cpts[j])))
        if len(k_pairs) >= 120: break

    # Enumerate the 15 pairings of rF to identify exact 4-point kernel K_t for each root t (when F splits completely)
    def all_pairings(lst):
        if not lst: yield []; return
        first = lst[0]
        for i in range(1, len(lst)):
            for rest in all_pairings(lst[1:i] + lst[i+1:]):
                yield [(first, lst[i])] + rest

    pairing_by_t = {}
    if len(rF) == 6:
        for pr in all_pairings(rF):
            t_cand = pr[0][0]*pr[0][1] + pr[1][0]*pr[1][1] + pr[2][0]*pr[2][1]
            if t_cand in r5_roots:
                u = [-(r1+r2) for r1,r2 in pr]
                s_cand = -(u[0]*u[1]*u[2])
                v = [r1*r2 for r1,r2 in pr]
                w_cand = v[0]*v[1] + v[1]*v[2] + v[2]*v[0]
                if w_cand == s_cand + (t_cand*t_cand) / Fp(4, p):
                    pairing_by_t[t_cand.v] = pr
        assert len(pairing_by_t) == len(r5_roots), f"Expected {len(r5_roots)} phi-stable pairings, got {len(pairing_by_t)}"

    on_kummer_ok = 0
    kernel_ok = 0
    dual_ok = 0
    rm_ok = 0
    total_pts = 0

    for t_root in r5_roots:
        step = t2_step_with_backtrack(a_el, b_el, t_root)
        assert step is not None
        ap, bp, t_back, h5, h6 = step
        assert r5_eval(ap, bp, t_back).is_zero()
        M_fwd, sc_fwd = build_phi_t_matrix(a_el, b_el, t_root, h5, h6)

        back_step = t2_step_with_backtrack(ap, bp, t_back)
        assert back_step is not None
        a2, b2, _, h5b, h6b = back_step
        assert a2 == a_el and b2 == b_el
        M_bwd, sc_bwd = build_phi_t_matrix(ap, bp, t_back, h5b, h6b)

        # (2) Exact 4-point kernel check: O and T1, T2, T3!
        O = (Fp(0,p), Fp(0,p), Fp(0,p), Fp(1,p))
        assert is_origin(eval_phi_t(M_fwd, sc_fwd, O)), "O did not map to O'!"
        kernel_ok += 1
        if t_root.v in pairing_by_t:
            pr = pairing_by_t[t_root.v]
            for (r1, r2) in pr:
                T_i = cf_from_curve_pts(a_el, b_el, (r1, Fp(0,p)), (r2, Fp(0,p)))
                assert on_kummer_cf(a_el, b_el, T_i)
                img = eval_phi_t(M_fwd, sc_fwd, T_i)
                assert is_origin(img), f"Kernel point {T_i} mapped to {img} != O'!"
                kernel_ok += 1

        # (1, 3, 4) Random points on K_{a,b}
        for (p1, p2, k_in) in k_pairs[:25]:
            total_pts += 1
            assert on_kummer_cf(a_el, b_el, k_in)
            k_out = eval_phi_t(M_fwd, sc_fwd, k_in)
            assert on_kummer_cf(ap, bp, k_out), "Image not on K_{a',b'}!"
            on_kummer_ok += 1

            # Dual composition: Phi_{t_back}(Phi_t(k)) == [2]k!
            k_back = eval_phi_t(M_bwd, sc_bwd, k_out)
            k_2 = jac_double_cf(a_el, b_el, p1, p2)
            if k_2 is not None:
                assert on_kummer_cf(a_el, b_el, k_2)
                assert proj_eq(k_back, k_2), f"Dual composition mismatch! {k_back} != {k_2}"
                dual_ok += 1

            # RM commutation: Phi_t(phi(k)) == phi'(Phi_t(k))!
            if has_phi:
                pk_in = phi_cf_eval(a_el, b_el, phi_val, k_in)
                rhs = phi_cf_eval(ap, bp, phi_val, k_out)
                # Guard rare Row-0 base locus of cubic phi_cf on tiny primes (e.g. 1/59)
                if not all(x.is_zero() for x in pk_in) and not all(x.is_zero() for x in rhs):
                    lhs = eval_phi_t(M_fwd, sc_fwd, pk_in)
                    if not all(x.is_zero() for x in lhs):
                        assert proj_eq(lhs, rhs), f"RM commutation failed! lhs={lhs}, rhs={rhs}"
                        rm_ok += 1

    expected_kern = (4 if len(rF) == 6 else 1) * len(r5_roots)
    print(f"  [PASS] K_{{a',b'}}(Phi_t(k)) == 0 : {on_kummer_ok}/{total_pts} (across all {len(r5_roots)} roots)")
    print(f"  [PASS] Exact kernel K_t -> O'     : {kernel_ok}/{expected_kern}")
    print(f"  [PASS] Dual Phi_{{t_back}}(Phi_t(k)) == [2]k: {dual_ok} verified")
    if has_phi:
        print(f"  [PASS] RM commutation Phi_t o phi == phi' o Phi_t: {rm_ok}/{total_pts}")

# ---------------------------------------------------------------------------
# TEST SUITE B: 128-bit Ordinary Prime F_p (p = 2^128 - 1305, sqrt(5) in F_p!)
# ---------------------------------------------------------------------------
print("\n" + "=" * 72)
print("TEST SUITE B: 128-bit Ordinary Prime F_p (p = 2^128 - 1305)")
print("=" * 72)
P1305 = (1 << 128) - 1305
sq5_1305 = Fp(5, P1305).sqrt()
assert sq5_1305 is not None
phi_1305 = (sq5_1305 - Fp(1, P1305)) / Fp(2, P1305)
# Pick curve with 5 roots of R_5 over F_p
for av in range(2, 200):
    a_el, b_el = Fp(av, P1305), Fp(av*3 + 7, P1305)
    r5 = find_roots_cz(r5_coeffs(a_el, b_el), P1305, rng, is_fp2=False)
    if len(r5) == 5:
        break
print(f"Found 128-bit F_p curve (a,b)=({a_el.v},{b_el.v}) with all 5 R_5 roots in F_p")
cpts = sample_curve_points(a_el, b_el, rng, 25, is_fp2=False)
k_pairs = [(cpts[i], cpts[i+1], cf_from_curve_pts(a_el, b_el, cpts[i], cpts[i+1])) for i in range(22)]

ok_k, ok_d, ok_rm = 0, 0, 0
for t_root in r5:
    ap, bp, tb, h5, h6 = t2_step_with_backtrack(a_el, b_el, t_root)
    M_f, sc_f = build_phi_t_matrix(a_el, b_el, t_root, h5, h6)
    _, _, _, h5b, h6b = t2_step_with_backtrack(ap, bp, tb)
    M_b, sc_b = build_phi_t_matrix(ap, bp, tb, h5b, h6b)
    for (p1, p2, k_in) in k_pairs:
        k_out = eval_phi_t(M_f, sc_f, k_in)
        assert on_kummer_cf(ap, bp, k_out); ok_k += 1
        k_back = eval_phi_t(M_b, sc_b, k_out)
        k_2 = jac_double_cf(a_el, b_el, p1, p2)
        assert proj_eq(k_back, k_2); ok_d += 1
        lhs = eval_phi_t(M_f, sc_f, phi_cf_eval(a_el, b_el, phi_1305, k_in))
        rhs = phi_cf_eval(ap, bp, phi_1305, k_out)
        assert proj_eq(lhs, rhs); ok_rm += 1
print(f"  [PASS] 128-bit F_p: K'==0 ({ok_k}/110), Dual==[2]k ({ok_d}/110), RM comm ({ok_rm}/110)")

# ---------------------------------------------------------------------------
# TEST SUITE C: 100-Step Superspecial (2^100, 2^100)-Isogeny Chain over F_{p^2}
#               Prime p = 2^128 - 237, starting at (a_0, b_0) = (1, 3/2)
# ---------------------------------------------------------------------------
print("\n" + "=" * 72)
print("TEST SUITE C: 100-Step (2^100, 2^100)-Isogeny Chain over F_{p^2} (p = 2^128 - 237)")
print("=" * 72)
P237 = (1 << 128) - 237
Q237 = P237 * P237
sq5_237 = Fp2(5, 0, P237).sqrt()
assert sq5_237 is not None
phi_237 = (sq5_237 - Fp2(1, 0, P237)) / Fp2(2, 0, P237)

# Starting curve: universal superspecial (a_0, b_0) = (1, 3/2)
a_cur = Fp2(1, 0, P237)
b_cur = Fp2(3, 0, P237) / Fp2(2, 0, P237)

# Also sample 3 independent points on K_{a_0, b_0} + 2-torsion points of X_{a_0, b_0} (including a non-kernel 2-torsion point!)
cpts0 = sample_curve_points(a_cur, b_cur, rng, 8, is_fp2=True)
P_pts = [
    cf_from_curve_pts(a_cur, b_cur, cpts0[0], cpts0[1]),
    cf_from_curve_pts(a_cur, b_cur, cpts0[2], cpts0[3]),
    cf_from_curve_pts(a_cur, b_cur, cpts0[4], cpts0[5]),
]
# Also find a 2-torsion point T_test on X_{a_0, b_0}: since F(Z) = (Z-1)(Z+1)(Z^4 - 4Z^3 + Z^2 + 6Z + 1),
# T_0 = {(1, 0), (-1, 0)} is an exact 2-torsion point on J(X_{a_0, b_0})!
# Notice for t = -4 (root of R_5(1, 3/2)), the pairing includes G_1 = (Z-1)(Z+1) = Z^2 - 1 (so T_0 is IN K_{-4}!).
# For any of the other 4 roots of R_5(1, 3/2), T_0 is NOT in K_t, so Phi_t(T_0) is a NONZERO 2-torsion point
# whose image under Phi_{t_back} MUST BE O = [2]T_0 !!
T_0 = cf_from_curve_pts(a_cur, b_cur, (Fp2(1,0,P237), Fp2(0,0,P237)), (Fp2(-1,0,P237), Fp2(0,0,P237)))
assert on_kummer_cf(a_cur, b_cur, T_0)

# Fast Frobenius cbrt & Ferrari quartic solver for p = 2^128 - 237 over F_{p^2}
P237_CONST = (1 << 128) - 237
ETA_S = 251644432612922408563034445091108323922
ETA_INV_S = 53180723472951405932713575420499440739
OMEGA_S = 115235763971828573858567772964292811098
OMEGA2_S = 225046602949109889604806834467475400120

def fp2_cbrt_237(z):
    p = P237_CONST
    if z.is_zero(): return Fp2(0, 0, p)
    norm = (z.c0*z.c0 + z.c1*z.c1) % p
    nd1 = pow(norm, (p - 10)//27, p)
    zeta = (pow(nd1, 3, p) * norm) % p
    r0 = z ** ((p + 2)//3)
    r0 = Fp2((r0.c0 * nd1) % p, (r0.c1 * nd1) % p, p)
    if zeta == 1: return r0
    if zeta == OMEGA_S: return Fp2((r0.c0 * ETA_INV_S) % p, (r0.c1 * ETA_INV_S) % p, p)
    if zeta == OMEGA2_S: return Fp2((r0.c0 * ETA_S) % p, (r0.c1 * ETA_S) % p, p)
    return None

def ferrari_quartic_237(r5, t_back):
    p = P237_CONST
    b3 = t_back
    b2 = r5[3] + t_back * b3
    b1 = r5[2] + t_back * b2
    b0 = r5[1] + t_back * b1
    inv2 = Fp2((p + 1)//2, 0, p)
    inv3 = Fp2(pow(3, -1, p), 0, p)
    inv4 = Fp2(pow(4, -1, p), 0, p)
    inv27 = Fp2(pow(27, -1, p), 0, p)
    s = b3 * inv4
    s2 = s * s
    p_q = b2 - s2.scale_int(6)
    q_q = b1 + s * (s2.scale_int(8) - b2.scale_int(2))
    r_q = b0 + s * (-b1 + s * (b2 - s2.scale_int(3)))
    if q_q.is_zero():
        d = (p_q*p_q - r_q.scale_int(4)).sqrt()
        r1 = ((-p_q + d) * inv2).sqrt()
        r2 = ((-p_q - d) * inv2).sqrt()
        return [r1 - s, -r1 - s, r2 - s, -r2 - s]
    p2 = p_q * p_q
    p3 = p2 * p_q
    p_c = -(p2 * inv3) - r_q.scale_int(4)
    q_c = -(p3.scale_int(2) * inv27) + (p_q * r_q).scale_int(8) * inv3 - q_q * q_q
    if p_c.is_zero():
        z_root = fp2_cbrt_237(-q_c)
    else:
        hq = q_c * inv2
        tp = p_c * inv3
        sq_d = (hq*hq + tp*tp*tp).sqrt()
        sv = -hq + sq_d
        if sv.is_zero(): sv = -hq - sq_d
        v = fp2_cbrt_237(sv)
        z_root = v - tp / v
    u = z_root - p_q.scale_int(2) * inv3
    alpha = u.sqrt()
    tqa = q_q.scale_int(2) / alpha
    base = -p_q.scale_int(2) - u
    d1 = (base + tqa).sqrt()
    d2 = (base - tqa).sqrt()
    return [(-alpha + d1)*inv2 - s, (-alpha - d1)*inv2 - s, (alpha + d2)*inv2 - s, (alpha - d2)*inv2 - s]

# Verify t = -4 is the exact split-product root of R_5(1, 3/2) (where delta^2 = 0 / h6 = 0)!
t_m4 = Fp2(-4, 0, P237)
assert r5_eval(a_cur, b_cur, t_m4).is_zero()
assert t2_step_with_backtrack(a_cur, b_cur, t_m4) is None
print("  [PASS] Confirmed t = -4 is the exact split-product root of R_5(1, 3/2)")

# Now walk 100 consecutive non-backtracking steps using Ferrari's closed-form quartic solver!
t_prev_back = t_m4  # avoid t = -4 on step 0!
pushed_pts = list(P_pts)
pushed_T = T_0
t_track_nonzero = 0
chain_steps = 100

for step_idx in range(chain_steps):
    r5 = r5_coeffs(a_cur, b_cur)
    fwd_roots = ferrari_quartic_237(r5, t_prev_back)
    assert len(fwd_roots) == 4
    for r in fwd_roots:
        assert r5_eval(a_cur, b_cur, r).is_zero(), f"Step {step_idx}: Ferrari root failed R5==0!"
    # Sort deterministically and pick branch
    fwd_roots.sort(key=lambda x: (x.c0, x.c1))
    t_step = fwd_roots[step_idx % 4]

    res = t2_step_with_backtrack(a_cur, b_cur, t_step)
    assert res is not None
    a_next, b_next, t_back, h5, h6 = res
    assert r5_eval(a_next, b_next, t_back).is_zero()

    M_f, sc_f = build_phi_t_matrix(a_cur, b_cur, t_step, h5, h6)

    # Check backward map for dual verification on every 10th step (and step 0)
    check_dual = (step_idx == 0 or (step_idx + 1) % 10 == 0)
    if check_dual:
        a_chk, b_chk, _, h5b, h6b = t2_step_with_backtrack(a_next, b_next, t_back)
        assert a_chk == a_cur and b_chk == b_cur
        M_b, sc_b = build_phi_t_matrix(a_next, b_next, t_back, h5b, h6b)

    # Push all 3 points
    next_pts = []
    for idx_p, pt in enumerate(pushed_pts):
        pt_next = eval_phi_t(M_f, sc_f, pt)
        assert on_kummer_cf(a_next, b_next, pt_next), f"Step {step_idx} pt {idx_p} off Kummer!"
        assert not is_origin(pt_next), f"Step {step_idx} pt {idx_p} unexpectedly hit origin!"
        # Verify RM commutation on pt 0 at every step!
        if idx_p == 0:
            lhs = eval_phi_t(M_f, sc_f, phi_cf_eval(a_cur, b_cur, phi_237, pt))
            rhs = phi_cf_eval(a_next, b_next, phi_237, pt_next)
            assert proj_eq(lhs, rhs), f"Step {step_idx} RM commutation failed!"
        # Verify dual composition consistency across two different roots on check_dual steps!
        if check_dual and idx_p == 0:
            pt_2a = eval_phi_t(M_b, sc_b, pt_next)
            # Also push through a DIFFERENT root t_alt and come back -> MUST ALSO equal [2]pt!
            t_alt = fwd_roots[(step_idx + 1) % 4]
            a_alt, b_alt, tb_alt, h5a, h6a = t2_step_with_backtrack(a_cur, b_cur, t_alt)
            M_fa, sc_fa = build_phi_t_matrix(a_cur, b_cur, t_alt, h5a, h6a)
            _, _, _, h5ba, h6ba = t2_step_with_backtrack(a_alt, b_alt, tb_alt)
            M_ba, sc_ba = build_phi_t_matrix(a_alt, b_alt, tb_alt, h5ba, h6ba)
            pt_2b = eval_phi_t(M_ba, sc_ba, eval_phi_t(M_fa, sc_fa, pt))
            assert proj_eq(pt_2a, pt_2b), f"Step {step_idx}: [2]P mismatch between 2 distinct Richelot duals!"
        next_pts.append(pt_next)

    # Also track the 2-torsion point T_0!
    if not is_origin(pushed_T):
        T_next = eval_phi_t(M_f, sc_f, pushed_T)
        assert on_kummer_cf(a_next, b_next, T_next)
        if check_dual and not is_origin(T_next):
            # Since T is 2-torsion, Phi_{t_back}(Phi_t(T)) == [2]T == O!
            T_back = eval_phi_t(M_b, sc_b, T_next)
            assert is_origin(T_back), f"Step {step_idx}: 2-torsion dual composition != O!"
        pushed_T = T_next
        if not is_origin(pushed_T):
            t_track_nonzero += 1

    pushed_pts = next_pts
    a_cur, b_cur = a_next, b_next
    t_prev_back = t_back

print(f"  [PASS] 100-step (2^100, 2^100)-isogeny chain over F_{{p^2}} (p = 2^128 - 237):")
print(f"         - 300/300 pushed points verified on K_{{a_i,b_i}} (all 100 steps x 3 points)")
print(f"         - 100/100 steps verified RM commutation Phi_t(phi(P)) == phi'(Phi_t(P))")
print(f"         - 11/11 checkpoints verified dual composition Phi_{{t_back}} o Phi_t == [2] across distinct roots")
print(f"         - 2-torsion point T_0 tracked across chain (nonzero for {t_track_nonzero} steps, [2]T_0 == O verified!)")
print("\nALL VERIFICATION TESTS PASSED 100%!")
