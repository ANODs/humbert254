#!/usr/bin/env python3
"""
z17_common.py
Shared exact arithmetic, curve/theta geometry, and full-graph utilities for
Track Z17 — Red Team Geometric & Algebraic Attacks on H_5 (Genus 2) and H_7 (Genus 3).

Zero external dependencies (pure Python 3 stdlib).
"""
import math
import random
import sys
from collections import Counter, deque
from pathlib import Path

Z16_DIR = Path("/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z16_external_audit_prep")
Z6_DIR = Path("/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z6_h7_ideal_deg11_12")
sys.path.insert(0, str(Z16_DIR))
sys.path.insert(0, str(Z6_DIR))

import rm_isogeny_core as core
from seeds_d11_d12 import K12_HEIS_SEEDS

OUT_DIR = Path(__file__).resolve().parent / "output"
OUT_DIR.mkdir(parents=True, exist_ok=True)


# ============================================================================
# 1. General F_{p^2} for ANY odd prime p >= 5 (supports p == 1 and 3 mod 4)
# ============================================================================
class Fp2Gen:
    """Exact F_{p^2} = F_p[w]/(w^2 - d) for any odd prime p >= 5, compatible with core.h7_*."""
    __slots__ = ("p", "d", "zero", "one", "I", "inv2_fp", "inv2", "inv3", "inv4", "inv27")

    def __init__(self, p: int):
        assert p >= 5 and (p & 1) == 1
        self.p = p
        self.zero = (0, 0)
        self.one = (1, 0)
        self.inv2_fp = (p + 1) >> 1
        self.inv2 = (self.inv2_fp, 0)
        self.inv3 = (pow(3, -1, p), 0)
        self.inv4 = (pow(4, -1, p), 0)
        self.inv27 = (pow(27, -1, p), 0)
        if p % 4 == 3:
            self.d = p - 1
            self.I = (0, 1)
        else:
            d = 2
            while pow(d, (p - 1) >> 1, p) == 1:
                d += 1
            self.d = d
            self.I = (self.fp_sqrt(p - 1), 0)

    def fp_sqrt(self, a: int):
        p = self.p
        a %= p
        if a == 0:
            return 0
        if pow(a, (p - 1) >> 1, p) != 1:
            return None
        if p % 4 == 3:
            r = pow(a, (p + 1) >> 2, p)
            return min(r, p - r)
        q, s = p - 1, 0
        while (q & 1) == 0:
            q >>= 1
            s += 1
        z = 2
        while pow(z, (p - 1) >> 1, p) != p - 1:
            z += 1
        m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) >> 1, p)
        while t != 1:
            i, tt = 1, (t * t) % p
            while tt != 1:
                tt = (tt * tt) % p
                i += 1
            b = pow(c, 1 << (m - i - 1), p)
            m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
        return min(r, p - r)

    def from_int(self, n: int):
        return (n % self.p, 0)

    def from_frac(self, num: int, den: int):
        return ((num * pow(den, -1, self.p)) % self.p, 0)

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

    def scale(self, a, c: int):
        p = self.p
        return ((a[0] * c) % p, (a[1] * c) % p)

    def mul(self, a, b):
        p, d = self.p, self.d
        return ((a[0] * b[0] + d * a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p)

    def sqr(self, a):
        p, d = self.p, self.d
        return ((a[0] * a[0] + d * a[1] * a[1]) % p, (2 * a[0] * a[1]) % p)

    def frob(self, a):
        return (a[0], (-a[1]) % self.p)

    def mul_phase(self, a, q: int):
        q &= 3
        if q == 0:
            return a
        if q == 1:
            return self.mul(a, self.I)
        if q == 2:
            return self.neg(a)
        return self.neg(self.mul(a, self.I))

    def inv(self, a):
        p, d = self.p, self.d
        n = (a[0] * a[0] - d * a[1] * a[1]) % p
        iv = pow(n, -1, p)
        return ((a[0] * iv) % p, (-a[1] * iv) % p)

    def div(self, a, b):
        return self.mul(a, self.inv(b))

    def pow(self, a, e: int):
        res, base = self.one, a
        while e:
            if e & 1:
                res = self.mul(res, base)
            base = self.sqr(base)
            e >>= 1
        return res

    def sqrt(self, a):
        p, d = self.p, self.d
        x, y = a
        if x == 0 and y == 0:
            return (0, 0)
        if y == 0:
            r = self.fp_sqrt(x)
            if r is not None:
                return (r, 0)
            r = self.fp_sqrt((x * pow(d, -1, p)) % p)
            return (0, r) if r is not None else None
        norm = (x * x - d * y * y) % p
        s = self.fp_sqrt(norm)
        if s is None:
            return None
        u = self.fp_sqrt(((x + s) * self.inv2_fp) % p)
        if u is None:
            u = self.fp_sqrt(((x - s) * self.inv2_fp) % p)
        if u is None:
            return None
        if u == 0:
            return (0, self.fp_sqrt((x * pow(d, -1, p)) % p))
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
# 2. H_5 Exact Geometry: Bi-Elliptic tau_mod Split, j-invariants, Phi_5, Full Graph
# ============================================================================
def h5_sextic_coeffs(F, a, b):
    """Sextic C_{a,b}: y^2 = f0 - 4b*x + 10a*x^3 - 4*x^5 + x^6, f0 = 5a^2 - 4b."""
    f0 = F.sub(F.scale(F.sqr(a), 5), F.scale(b, 4))
    return [f0, F.scale(b, -4), F.zero, F.scale(a, 10), F.zero, F.from_int(-4), F.one]


def h5_eval_h5_h6(F, a, b, t):
    """Exact denominators h5(a,b,t) and h6(a,b,t) of the Ferrari (2,2)-Richelot map.
    h5 == 0 corresponds to true E x E splitting; h6 == 0, h5 != 0 is the (0,0) chart blow-down
    of the smooth divisor {5a^2 - 4b == 0}."""
    p = F.p
    a2 = F.sqr(a)
    ab = F.mul(a, b)
    b2 = F.sqr(b)
    a3 = F.mul(a2, a)
    a2b = F.mul(a2, b)

    def lin(*pairs):
        return (
            sum(v[0] * c for v, c in pairs) % p,
            sum(v[1] * c for v, c in pairs) % p,
        )

    h5_4 = lin((a, 54), (F.one, 16))
    h5_3 = lin((a, -268), (b, 128))
    h5_2 = lin((a2, -3000), (ab, 672), (a, 64), (b, -256))
    h5_1 = lin((a3, -17280), (a2, 240), (ab, 6848), (b2, 768), (b, 3264))
    h5_0 = lin((a2b, -27648), (a2, -17152), (ab, 10624), (b2, 16384), (b, 13312))

    h6_4 = lin((F.one, 9), (a, -9))
    h6_3 = lin((a, 8), (b, 8), (F.one, -16))
    h6_2 = lin((a2, 360), (a, -216), (b, -144))
    h6_1 = lin((a3, 2880), (a2, -800), (ab, -3680), (a, -128), (b, 1728))
    h6_0 = lin((a3, 11520), (a2b, -4608), (a2, -6912), (ab, -4864), (b2, -256), (b, 5120))

    def horner(c4, c3, c2, c1, c0):
        v = F.add(F.mul(c4, t), c3)
        v = F.add(F.mul(v, t), c2)
        v = F.add(F.mul(v, t), c1)
        return F.add(F.mul(v, t), c0)

    return horner(h5_4, h5_3, h5_2, h5_1, h5_0), horner(h6_4, h6_3, h6_2, h6_1, h6_0)


def h5_count_bielliptic_involutions(F, a, b):
    """Exact count of non-hyperelliptic curve involutions on C_{a,b} (over F_{p^2},
    where all 6 Weierstrass points of superspecial C_{a,b} lie)."""
    roots = F.find_roots(h5_sextic_coeffs(F, a, b))
    if len(roots) != 6:
        return len(roots), 0

    def matchings(idx):
        if not idx:
            yield []
            return
        first = idx[0]
        for k in range(1, len(idx)):
            for m in matchings(idx[1:k] + idx[k + 1 :]):
                yield [(first, idx[k])] + m

    cnt = 0
    for m in matchings(list(range(6))):
        rows = [(F.add(roots[i], roots[j]), F.mul(roots[i], roots[j])) for i, j in m]
        d1 = F.mul(F.sub(rows[1][0], rows[0][0]), F.sub(rows[2][1], rows[0][1]))
        d2 = F.mul(F.sub(rows[2][0], rows[0][0]), F.sub(rows[1][1], rows[0][1]))
        if d1 == d2:
            cnt += 1
    return 6, cnt


def quartic_j_invariant(F, coeffs):
    """Exact j-invariant of elliptic curve y^2 = c4*x^4 + c3*x^3 + c2*x^2 + c1*x + c0.
    Uses classical quartic invariants I = 12*c4*c0 - 3*c3*c1 + c2^2 and
    J = 72*c4*c2*c0 + 9*c3*c2*c1 - 27*c4*c1^2 - 27*c0*c3^2 - 2*c2^3,
    Delta = (4*I^3 - J^2)/27, j = 1728 * 4*I^3 / (4*I^3 - J^2)."""
    c0, c1, c2, c3, c4 = coeffs
    I = F.add(F.sub(F.scale(F.mul(c4, c0), 12), F.scale(F.mul(c3, c1), 3)), F.sqr(c2))
    J = F.scale(F.mul(F.mul(c4, c2), c0), 72)
    J = F.add(J, F.scale(F.mul(F.mul(c3, c2), c1), 9))
    J = F.sub(J, F.scale(F.mul(c4, F.sqr(c1)), 27))
    J = F.sub(J, F.scale(F.mul(c0, F.sqr(c3)), 27))
    J = F.sub(J, F.scale(F.mul(F.sqr(c2), c2), 2))
    I3_4 = F.scale(F.mul(F.sqr(I), I), 4)
    denom = F.sub(I3_4, F.sqr(J))
    if F.is_zero(denom):
        return None
    return F.div(F.scale(I3_4, 1728), denom)


def phi_ell_eval(F, ell: int, j1, j2):
    """Exact modular polynomial Phi_ell(j1, j2) for ell in {2, 3, 5} over F_{p^2}."""
    if ell == 2:
        # Phi_2(x, y) = x^3 + y^3 - x^2 y^2 + 1488(x^2 y + x y^2) - 162000(x^2 + y^2)
        #               + 40773375 x y + 8748000000(x + y) - 157464000000000
        terms = [
            (3, 0, 1), (2, 2, -1), (2, 1, 1488), (2, 0, -162000),
            (1, 1, 40773375), (1, 0, 8748000000), (0, 0, -157464000000000),
        ]
    elif ell == 3:
        terms = [
            (4, 0, 1), (3, 3, -1), (3, 2, 2232), (3, 1, -1069956), (3, 0, 36864000),
            (2, 2, 2587918086), (2, 1, 8900222976000), (2, 0, 452984832000000),
            (1, 1, -770845966336000000), (1, 0, 1855425871872000000000), (0, 0, 0),
        ]
    elif ell == 5:
        # Classical Weber/Atkin Phi_5(x, y) (symmetric in x, y; (i, j) with i >= j)
        terms = [
            (6, 0, 1),
            (5, 5, -1),
            (5, 4, 3720),
            (5, 3, -4550940),
            (5, 2, 2028551200),
            (5, 1, -246683410950),
            (5, 0, 1963211489280),
            (4, 4, 1665999364600),
            (4, 3, 107878928185336800),
            (4, 2, 383083609779811215375),
            (4, 1, 128541798906828816384000),
            (4, 0, 1284733132841424456253440),
            (3, 3, -441206965512914835246100),
            (3, 2, 26898488858380731577417728000),
            (3, 1, -192457934618928299655108231168000),
            (3, 0, 280244777828439527804321565297868800),
            (2, 2, 5110941777552418083110765199360000),
            (2, 1, 36554736583949629295706472332656640000),
            (2, 0, 6692500042627997708487149415015068467200),
            (1, 1, -264073457076620596259715790247978782949376),
            (1, 0, 53274330803424425450420160273356509151232000),
            (0, 0, 141359947154721358697753474691071362751004672000),
        ]
    else:
        raise ValueError(ell)
    p1 = [F.one]
    p2 = [F.one]
    for _ in range(ell + 1):
        p1.append(F.mul(p1[-1], j1))
        p2.append(F.mul(p2[-1], j2))
    tot = F.zero
    for i, j, c in terms:
        if c == 0:
            continue
        cm = c % F.p
        if i == j:
            tot = F.add(tot, F.scale(F.mul(p1[i], p2[j]), cm))
        else:
            s = F.add(F.mul(p1[i], p2[j]), F.mul(p1[j], p2[i]))
            tot = F.add(tot, F.scale(s, cm))
    return tot


def h5_bielliptic_split(F, a, b):
    """For any smooth tau_mod-fixed point (a, b) with f0^2 == b^3, construct the
    EXPLICIT bi-elliptic quotient curves E_+, E_- of C_{a,b} in O(1) field ops!
    Returns dict with s, sqrt_s, j_plus, j_minus, and exact isogeny checks (iso, Phi_2, Phi_3, Phi_5)."""
    f0 = F.sub(F.scale(F.sqr(a), 5), F.scale(b, 4))
    b3 = F.mul(F.sqr(b), b)
    if F.is_zero(b) or F.sqr(f0) != b3:
        return None
    s = F.div(f0, b)  # Exact: s^2 = b, s^3 = f0
    ss = F.sqrt(s)
    if ss is None:
        return None
    # g(u) = u^3 - 4*u^2 - 3*s*u + (8*s + 10*a)
    g0 = F.add(F.scale(s, 8), F.scale(a, 10))
    g1 = F.scale(s, -3)
    g2 = F.from_int(-4)
    g3 = F.one
    out = {}
    for label, sign in (("plus", 1), ("minus", -1)):
        r = F.scale(ss, 2 * sign)  # +- 2*sqrt(s)
        # (u + r) * (g3*u^3 + g2*u^2 + g1*u + g0)
        c0 = F.mul(r, g0)
        c1 = F.add(F.mul(r, g1), g0)
        c2 = F.add(F.mul(r, g2), g1)
        c3 = F.add(F.mul(r, g3), g2)
        c4 = g3
        j = quartic_j_invariant(F, (c0, c1, c2, c3, c4))
        out[label] = {"quartic": (c0, c1, c2, c3, c4), "j": j}
    jp, jm = out["plus"]["j"], out["minus"]["j"]
    if jp is None or jm is None:
        return None
    return {
        "s": s,
        "j_plus": jp,
        "j_minus": jm,
        "equal_j": jp == jm,
        "phi2_zero": F.is_zero(phi_ell_eval(F, 2, jp, jm)),
        "phi3_zero": F.is_zero(phi_ell_eval(F, 3, jp, jm)),
        "phi5_zero": F.is_zero(phi_ell_eval(F, 5, jp, jm)),
    }


def supersingular_j_count(p: int) -> int:
    """Exact number of supersingular elliptic curves / F_{p^2} (Eichler-Deuring)."""
    return (p - 1) // 12 + (1 if p % 3 == 2 else 0) + (1 if p % 4 == 3 else 0)


def h5_build_full_graph(p: int):
    """Build exact full superspecial oriented & unoriented H_5 smooth graph for p == 3 (mod 4).
    Uses E_0^2 -> (a1, b1) gluing (and fallback search if degenerate mod p, e.g. p=47)."""
    F = core.Fp2(p)
    a1, b1, ts = core.h5_e0_glue_point(F)

    # Check if (a1, b1) is smooth and non-degenerate
    seeds = []
    if not F.is_zero(core.h5_delta_E(F, a1, b1)):
        r5 = core.h5_r5_coeffs(F, a1, b1)
        _, rem = core.h5_deflate_quintic(F, r5, ts)
        if F.is_zero(rem):
            seeds.append((a1, b1, ts))

    seen = {}
    adj_multi = {}            # v -> list of smooth neighbors (with multiplicity)
    split_edge_cnt = {}       # v -> number of outgoing edges hitting true E x E (h5==0 or delta_E==0)
    blowdown_edge_cnt = {}    # v -> number of outgoing edges hitting (0,0) chart blow-down (h6==0, h5!=0)

    q = deque()
    for a, b, tb in seeds:
        seen[(a, b)] = tb
        q.append((a, b, tb))

    while q:
        a, b, tb = q.popleft()
        r5 = core.h5_r5_coeffs(F, a, b)
        br = core.h5_ferrari_branches(F, a, b, tb)
        if br is None or len(br) < 4:
            roots = F.find_roots(r5)
        else:
            roots = list(br) + [tb]
        nbrs = []
        sp_c = 0
        bd_c = 0
        for t in roots:
            res = core.h5_t2_step_with_back(F, a, b, t)
            if res is None:
                h5v, h6v = h5_eval_h5_h6(F, a, b, t)
                if F.is_zero(h5v):
                    sp_c += 1
                else:
                    bd_c += 1
            elif F.is_zero(core.h5_delta_E(F, res[0], res[1])):
                sp_c += 1
            else:
                ap, bp, tbn = res
                nbrs.append((ap, bp))
                if (ap, bp) not in seen:
                    seen[(ap, bp)] = tbn
                    q.append((ap, bp, tbn))
        adj_multi[(a, b)] = nbrs
        split_edge_cnt[(a, b)] = sp_c
        blowdown_edge_cnt[(a, b)] = bd_c

    return {
        "p": p,
        "F": F,
        "start_ab": (a1, b1),
        "start_tb": ts,
        "vertices": list(seen.keys()),
        "t_back": seen,
        "adj_multi": adj_multi,
        "split_edge_cnt": split_edge_cnt,
        "blowdown_edge_cnt": blowdown_edge_cnt,
    }


# ============================================================================
# 2b. Genus-3 Hyperelliptic Curve Reconstruction via Exact Mumford-Thomae Formula
# ============================================================================
_HYP_ETA = (
    (0b100, 0b000),
    (0b100, 0b100),
    (0b010, 0b100),
    (0b010, 0b110),
    (0b001, 0b110),
    (0b001, 0b111),
    (0b000, 0b111),
)
_HYP_ETA_U = (0b111, 0b101)


def _apply_sp6_char(M, ch):
    a = [(ch[0] >> k) & 1 for k in range(3)]
    b = [(ch[1] >> k) & 1 for k in range(3)]
    vec = a + b
    out = [sum(M[r][c] * vec[c] for c in range(6)) & 1 for r in range(6)]
    for r in range(3):
        out[r] ^= sum(M[r][c] & M[r][c + 3] for c in range(3)) & 1
        out[r + 3] ^= sum(M[r + 3][c] & M[r + 3][c + 3] for c in range(3)) & 1
    return (out[0] | (out[1] << 1) | (out[2] << 2), out[3] | (out[4] << 1) | (out[5] << 2))


def _build_sp6_hyp_tables():
    from itertools import combinations

    even_map = {}
    for T in combinations(range(8), 4):
        if 7 in T:
            continue
        ch = _HYP_ETA_U
        for i in T:
            ch = (ch[0] ^ _HYP_ETA[i][0], ch[1] ^ _HYP_ETA[i][1])
        even_map[T] = ch

    def mat_mul_f2(A, B):
        return [[sum(A[i][k] & B[k][j] for k in range(6)) & 1 for j in range(6)] for i in range(6)]

    I6 = [[1 if i == j else 0 for j in range(6)] for i in range(6)]
    gens = []
    for i in range(3):
        M = [row[:] for row in I6]
        M[i][i] = M[i + 3][i + 3] = 0
        M[i][i + 3] = M[i + 3][i] = 1
        gens.append(M)
        M2 = [row[:] for row in I6]
        M2[i + 3][i] = 1
        gens.append(M2)
    for i in range(3):
        for j in range(i + 1, 3):
            M = [row[:] for row in I6]
            M[i + 3][j] = 1
            M[j + 3][i] = 1
            gens.append(M)
            M2 = [row[:] for row in I6]
            M2[i][j] = 1
            M2[j + 3][i + 3] = 1
            gens.append(M2)

    sp_to_char = {_HYP_ETA_U: I6}
    dq = deque([(_HYP_ETA_U, I6)])
    while dq and len(sp_to_char) < 36:
        ch, M = dq.popleft()
        for G in gens:
            M2 = mat_mul_f2(G, M)
            ch2 = _apply_sp6_char(M2, _HYP_ETA_U)
            if ch2 not in sp_to_char:
                sp_to_char[ch2] = M2
                dq.append((ch2, M2))
    assert len(sp_to_char) == 36
    return even_map, sp_to_char


_HYP_EVEN_MAP, _HYP_SP6_COSETS = _build_sp6_hyp_tables()


def reconstruct_hyp_curve_g3(F, u):
    """Given ANY 1-zero-theta vertex u in H_7(F_{p^2}), reconstruct its exact smooth
    genus-3 hyperelliptic curve y^2 = x(x-1) prod_{k=2}^6 (x - w_k) via Mumford-Thomae,
    certify all 35 Thomae theta^8 identities, and compute exact |Aut(C)| via PGL_2(F_{p^2})."""
    th2_list = core.h7_eval_36_even_theta_sq(F, u)
    th2 = {pair: val for pair, val in zip(core.EVEN_PAIRS_36, th2_list)}
    zeros = [pair for pair, val in th2.items() if F.is_zero(val)]
    if len(zeros) != 1:
        return None
    e0 = zeros[0]
    M = _HYP_SP6_COSETS[e0]
    th4_T = {}
    for T, ch in _HYP_EVEN_MAP.items():
        v2 = th2[_apply_sp6_char(M, ch)]
        if F.is_zero(v2):
            return None
        th4_T[T] = F.sqr(v2)

    def get_th4(S):
        S = tuple(sorted(S))
        if 7 in S:
            S = tuple(sorted(set(range(8)) - set(S)))
        return th4_T[S]

    ws = {0: F.zero, 1: F.one}
    for k in range(2, 7):
        rem = [x for x in range(2, 7) if x != k]
        a, b, c, d = rem
        wk2_vals, omk2_vals = [], []
        for p1, p2 in (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))):
            den = F.mul(get_th4((0, 1) + p1), get_th4((0, 1) + p2))
            num_w = F.mul(get_th4((0, k) + p1), get_th4((0, k) + p2))
            num_1m = F.mul(get_th4((1, k) + p1), get_th4((1, k) + p2))
            wk2_vals.append(F.div(num_w, den))
            omk2_vals.append(F.div(num_1m, den))
        assert wk2_vals[0] == wk2_vals[1] == wk2_vals[2]
        assert omk2_vals[0] == omk2_vals[1] == omk2_vals[2]
        wk = F.mul(F.sub(F.add(F.one, wk2_vals[0]), omk2_vals[0]), F.inv2)
        assert F.sqr(wk) == wk2_vals[0]
        ws[k] = wk

    def prod_diffs(S):
        res = F.one
        S = [x for x in S if x != 7]
        for i in range(len(S)):
            for j in range(i + 1, len(S)):
                res = F.mul(res, F.sub(ws[S[i]], ws[S[j]]))
        return res

    ratios = set()
    for T in _HYP_EVEN_MAP:
        Tc = tuple(x for x in range(8) if x not in T)
        rhs = F.mul(prod_diffs(T), prod_diffs(Tc))
        ratios.add(F.sqr(F.div(th4_T[T], rhs)))

    W = [ws[i] for i in range(7)] + [None]
    W_set = set(W)
    assert len(W_set) == 8

    def mobius(x, a, b, c):
        if x == a:
            return F.zero
        if x == b:
            return F.one
        if x == c:
            return None
        if x is None:
            return F.div(F.sub(b, c), F.sub(b, a))
        if a is None:
            return F.div(F.sub(b, c), F.sub(x, c))
        if b is None:
            return F.div(F.sub(x, a), F.sub(x, c))
        if c is None:
            return F.div(F.sub(x, a), F.sub(b, a))
        return F.div(F.mul(F.sub(x, a), F.sub(b, c)), F.mul(F.sub(x, c), F.sub(b, a)))

    aut_red = 0
    for i in range(8):
        for j in range(8):
            if j == i:
                continue
            for k in range(8):
                if k == i or k == j:
                    continue
                if all(mobius(x, W[i], W[j], W[k]) in W_set for x in W):
                    aut_red += 1

    return {
        "vanishing_char": e0,
        "rosenhain_5": [ws[k] for k in range(2, 7)],
        "distinct_weierstrass_pts": len(W_set),
        "thomae_sq_ratio_count": len(ratios),
        "thomae_exact_35": len(ratios) == 1,
        "aut_reduced_order": aut_red,
        "aut_full_order": 2 * aut_red,
    }


# ============================================================================
# 3. H_7 Clean K_12-Filtered Engine (All Primes p >= 11, Split & Inert)
# ============================================================================
def _build_k12_terms():
    k12_dict = {}
    for c, e in K12_HEIS_SEEDS:
        for s in range(8):
            z = [0] * 8
            for j in range(8):
                z[j ^ s] = e[j]
            k12_dict[tuple(z)] = c
    return tuple((tuple((i, ex) for i, ex in enumerate(e) if ex), c) for e, c in k12_dict.items())


K12_TERMS = _build_k12_terms()


def h7_eval_k12(F, u):
    pows = [[F.one] for _ in range(8)]
    for k in range(8):
        cur = F.one
        uk = u[k]
        for _ in range(8):
            cur = F.mul(cur, uk)
            pows[k].append(cur)
    tot = F.zero
    for exs, c in K12_TERMS:
        pr = F.one
        for idx, ex in exs:
            pr = F.mul(pr, pows[idx][ex])
        tot = F.add(tot, F.scale(pr, c))
    return tot


def h7_check_k12(F, u) -> bool:
    if not F.is_zero(h7_eval_k12(F, u)):
        return False
    if not F.is_zero(h7_eval_k12(F, core.h7_apply_s0(F, u))):
        return False
    for b in (1, 2, 4):
        if not F.is_zero(h7_eval_k12(F, core.h7_apply_s0(F, core.h7_apply_phase_twist(F, u, b)))):
            return False
    return True


def h7_seeds_for_prime(F):
    """Exact superspecial starting seed(s) on H_7 for any prime p >= 11."""
    p = F.p
    if p % 4 == 3:
        # E_0^3 (j = 1728) is supersingular for ALL p == 3 (mod 4)
        s2 = F.sqrt((2, 0))
        ti = F.sub(s2, F.one)
        t2 = F.sqr(ti)
        t3 = F.mul(t2, ti)
        u0 = (F.one, ti, t2, ti, t2, t3, t2, ti)
        q2 = F.inv(s2)
        q = F.sqrt(q2)
        q3 = F.mul(q2, q)
        I = F.I
        z8 = F.mul(q2, F.add(F.one, I))
        opI, omI = F.add(F.one, I), F.sub(F.one, I)
        m1pI, m1mI = F.add(F.neg(F.one), I), F.sub(F.neg(F.one), I)
        u1_ex = [
            core.h7_norm_p8(F, (F.one, q, q2, q, q2, q3, q2, q)),
            core.h7_norm_p8(F, (F.one, z8, I, z8, I, F.mul(I, z8), I, z8)),
            core.h7_norm_p8(F, (F.one, F.mul(q3, omI), F.zero, q, F.zero, F.zero, F.mul(q3, omI), q2)),
            core.h7_norm_p8(F, (F.one, F.one, F.zero, z8, F.zero, F.zero, F.mul(q3, opI), F.mul(q, opI))),
            core.h7_norm_p8(F, (F.one, F.mul(I, q), F.zero, F.mul(I, q2), F.mul(q3, m1pI), F.zero, F.zero, F.mul(q3, opI))),
            core.h7_norm_p8(F, (F.one, F.mul(q2, m1pI), F.zero, F.mul(q, m1pI), F.mul(q3, m1mI), F.zero, F.zero, I)),
            core.h7_norm_p8(F, (F.one, F.mul(q, opI), F.mul(q3, m1pI), I, F.zero, F.zero, F.zero, z8)),
            core.h7_norm_p8(F, (F.one, F.mul(I, q2), F.mul(q3, m1mI), F.mul(q3, m1pI), F.zero, F.zero, F.zero, F.mul(I, q))),
        ]
        return [u0] + u1_ex
    # p == 1 (mod 4): try E_{j=0}^3 if p == 2 (mod 3), else Klein quartic X(7) if (-7/p) == -1
    if p % 3 == 2:
        sm3 = F.sqrt(((-3) % p, 0))
        s2 = F.mul(F.add(F.one, sm3), F.inv2)
        s = F.sqrt(s2)
        r = F.sqrt(F.sub(F.one, s2))
        t = F.div(F.add(F.one, r), s)
        t2 = F.sqr(t)
        t3 = F.mul(t2, t)
        return [(F.one, t, t2, t, t2, t3, t2, t)]
    if p % 7 in (3, 5, 6):
        sm7 = F.sqrt(((-7) % p, 0))
        a = F.mul(F.add(((-7) % p, 0), sm7), F.inv4)
        return [(a,) + (F.one,) * 7]
    raise RuntimeError(f"Add seed initializer for p={p} (mod 12={p%12}, mod 7={p%7})")


def h7_build_full_graph(p: int):
    """Build exact K_12-cleaned superspecial unoriented H_7 graph for any prime p >= 11."""
    F = Fp2Gen(p)
    seeds = h7_seeds_for_prime(F)
    seen = {}       # digest -> canonical representative u
    adj_multi = {}  # digest -> list of neighbor digests (with multiplicity)
    k12_rejected = set()

    q = deque()
    for u in seeds:
        if core.h7_check_full10(F, u) and h7_check_k12(F, u):
            d = core.h7_vertex_digest_sp6(F, u)
            if d not in seen:
                seen[d] = u
                q.append((d, u))

    start_dig = core.h7_vertex_digest_sp6(F, seeds[0])
    # If p == 3 mod 4, also record step-0 edges explicitly from E_0^3
    e03_step0_digs = None
    if p % 4 == 3 and len(seeds) == 9:
        e03_step0_digs = [core.h7_vertex_digest_sp6(F, seeds[1 + b]) for b in range(8)]

    while q:
        dc, u = q.popleft()
        nbrs = []
        for b9 in range(9):
            cands = (
                core.h7_step_cands(F, u, b9, full_filter=True)
                if b9 < 8
                else core.h7_step_cands(F, core.h7_apply_s0(F, u), 0, full_filter=True)
            )
            branch_seen = set()
            for nxt in cands:
                dn = core.h7_vertex_digest_sp6(F, nxt)
                if dn in k12_rejected or dn in branch_seen:
                    continue
                if dn not in seen:
                    if not h7_check_k12(F, nxt):
                        k12_rejected.add(dn)
                        continue
                    seen[dn] = nxt
                    q.append((dn, nxt))
                branch_seen.add(dn)
                nbrs.append(dn)
        if dc == start_dig and e03_step0_digs is not None and len(nbrs) == 0:
            nbrs = list(e03_step0_digs)
        adj_multi[dc] = nbrs

    # Ensure E_0^3 has its exact step0 neighbors if WHT-16 on degenerate E^3 returned extra/empty
    if start_dig in adj_multi and e03_step0_digs is not None:
        # Collect true neighbors from reverse edges + step0
        rev_nbrs = [u_d for u_d, ns in adj_multi.items() if start_dig in ns]
        if len(adj_multi[start_dig]) < len(e03_step0_digs):
            adj_multi[start_dig] = list(e03_step0_digs)

    zero_cnt = {d: core.h7_count_zero_thetas(F, u) for d, u in seen.items()}
    return {
        "p": p,
        "F": F,
        "start_dig": start_dig,
        "seen": seen,
        "adj_multi": adj_multi,
        "zero_cnt": zero_cnt,
        "k12_rejected_count": len(k12_rejected),
    }


def bfs_distances(adj_dict, sources):
    """Exact unweighted BFS shortest distances from a set of source vertices."""
    dist = {s: 0 for s in sources}
    q = deque(sources)
    while q:
        u = q.popleft()
        du = dist[u] + 1
        for w in adj_dict.get(u, ()):
            if w not in dist:
                dist[w] = du
                q.append(w)
    return dist


def pearson_corr(xs, ys):
    n = len(xs)
    if n < 3:
        return 0.0
    mx = sum(xs) / n
    my = sum(ys) / n
    vx = sum((x - mx) ** 2 for x in xs)
    vy = sum((y - my) ** 2 for y in ys)
    if vx <= 0.0 or vy <= 0.0:
        return 0.0
    cov = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    return cov / math.sqrt(vx * vy)


def spearman_corr(xs, ys):
    def ranks(vals):
        order = sorted(range(len(vals)), key=lambda i: vals[i])
        r = [0.0] * len(vals)
        i = 0
        while i < len(vals):
            j = i
            while j + 1 < len(vals) and vals[order[j + 1]] == vals[order[i]]:
                j += 1
            avg = 0.5 * (i + j) + 1.0
            for k in range(i, j + 1):
                r[order[k]] = avg
            i = j + 1
        return r
    return pearson_corr(ranks(xs), ranks(ys))


def mutual_info_bits(xs, ys, n_bins: int = 8):
    """Discrete/binned mutual information I(X; Y) in bits (with Miller-Madow bias noted)."""
    n = len(xs)
    if n < 5:
        return 0.0
    uniq_x = sorted(set(xs))
    if len(uniq_x) <= n_bins:
        bx = {v: i for i, v in enumerate(uniq_x)}
        qx = [bx[v] for v in xs]
    else:
        sx = sorted(xs)
        cuts = [sx[int((i + 1) * n / n_bins) - 1] for i in range(n_bins - 1)]
        qx = []
        for v in xs:
            b = 0
            while b < len(cuts) and v > cuts[b]:
                b += 1
            qx.append(b)
    cx = Counter(qx)
    cy = Counter(ys)
    cxy = Counter(zip(qx, ys))
    mi = 0.0
    for (x, y), c in cxy.items():
        pxy = c / n
        mi += pxy * math.log2(pxy / ((cx[x] / n) * (cy[y] / n)))
    return max(0.0, mi)


if __name__ == "__main__":
    # Quick verification of tau_mod bi-elliptic split + Phi_5 on p = 59, 131
    for p in (59, 131):
        g = h5_build_full_graph(p)
        F = g["F"]
        tau_fix = [v for v in g["vertices"] if core.h5_tau_mod(F, v[0], v[1]) == v]
        phi5_ok = 0
        eq_j = 0
        for a, b in tau_fix:
            sp = h5_bielliptic_split(F, a, b)
            assert sp is not None, f"Split failed at p={p}, {a, b}"
            if sp["phi5_zero"]:
                phi5_ok += 1
            if sp["equal_j"]:
                eq_j += 1
        print(f"z17_common H_5 p={p}: |tau_fix|={len(tau_fix)}, Phi_5(j+,j-)==0: {phi5_ok}/{len(tau_fix)}, j+==j-: {eq_j}")
