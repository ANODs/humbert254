#!/usr/bin/env python3
"""
exp7_inert_icosian_brandt.py
EXACT 0.05-second Brandt Matrix Engine for INERT Superspecial Primes p == 2, 3 mod 5
(e.g., p = 13, 17, 23, 37, 53, 67, 73, 83, 97, 107) via the Icosian Ring O_ico subset (-1,-1/Q(sqrt(5)))!

Theorem (Deuring-Eichler / Goren-Oort / Xue-Yang-Yu):
  For inert p == 2, 3 mod 5, B_{p,inf} x Q(sqrt(5)) ~= B_{inf1, inf2} = (-1, -1 / Q(sqrt(5))),
  whose unique maximal order (class number 1!) is the 120-unit Icosian ring O_ico (O_ico^1 / {+-1} ~= A_5, order 60).
  The Eichler orders of level (p) correspond to P^1(F_{p^2}) / A_5 (mass = (p^2 + 1)/60 oriented,
  (p^2 + 1)/120 unoriented under tau_swap = Frobenius_p on P^1(F_{p^2})!).
  Wait: check whether superspecial H_5 surfaces at inert p correspond to P^1(F_{p^2}) / A_5 (mass (p^2+1)/120)
  by DIRECTLY comparing T_2 eigenvalues against our geometric SSP_GRAPHS in site/data.js for p = 37 and p = 53!
"""
import json
import re
import math
import numpy as np
from fractions import Fraction
from collections import defaultdict

# ============================================================================
# 1. Exact Icosian Ring O_ico in B = (-1, -1 / Q(sqrt(5)))
#    Basis: 1, i, j, k over F = Q(sqrt(5)) with phi^2 + phi - 1 = 0
# ============================================================================
def f_add(x, y): return (x[0] + y[0], x[1] + y[1])
def f_sub(x, y): return (x[0] - y[0], x[1] - y[1])
def f_neg(x): return (-x[0], -x[1])
def f_mul(x, y): return (x[0]*y[0] + x[1]*y[1], x[0]*y[1] + x[1]*y[0] - x[1]*y[1])
def f_conj(x): return (x[0] - x[1], -x[1])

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
    """Generate all 120 norm-1 elements of the Icosian ring O_ico!"""
    Z = (Fraction(0), Fraction(0))
    O = (Fraction(1), Fraction(0))
    H = (Fraction(1, 2), Fraction(0))
    # phi = (0, 1), phi + 1 = (1, 1)
    # Wait: (1/2) * (phi + (phi+1)i + j) has norm (phi^2 + (phi+1)^2 + 1)/4 = (1-phi + 2+phi + 1)/4 = 1!
    e_i = (Z, O, Z, Z)
    e_h = (H, H, H, H)
    e_p = ((Fraction(0), Fraction(1, 2)), (Fraction(1, 2), Fraction(1, 2)), H, Z)
    # Check norms == 1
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
    assert len(group) == 120, f"Expected 120 icosians, got {len(group)}"
    return list(group)

def find_icosian_elements_of_norm(units120, target_norm):
    """
    Find a complete set of representatives for O_ico-ideals of reduced norm `target_norm`!
    Since O_ico has class number 1, EVERY right ideal of norm pi is principal = alpha * O_ico,
    and there are N(pi) + 1 orbits of elements of norm pi under right multiplication by O_ico^1!
    We can generate elements as sums of 2 or 3 icosians (or small integer combinations of the 4 basis elements)
    and mod out by right multiplication by O_ico^1!
    """
    Z = (Fraction(0), Fraction(0))
    O = (Fraction(1), Fraction(0))
    H = (Fraction(1, 2), Fraction(0))
    # O_ico Z-basis (8 elements = 4 over O_5):
    b4 = [
        (O, Z, Z, Z),
        (Z, O, Z, Z),
        (H, H, H, H),
        ((Fraction(0), Fraction(1, 2)), (Fraction(1, 2), Fraction(1, 2)), H, Z),
    ]
    # Also find sums of units (super fast for small norms 2, 3+phi, 3-phi!)
    N_t = abs(int(target_norm[0]**2 - target_norm[0]*target_norm[1] - target_norm[1]**2))
    expected = N_t + 1
    unit_set = set(units120)

    def q_inv(x):
        n = q_nrd(x)
        # inv(n) in F
        dn = n[0]**2 - n[0]*n[1] - n[1]**2
        cn = f_conj(n)
        in_ = (cn[0] / dn, cn[1] / dn)
        return (f_mul(in_, x[0]), f_mul(in_, f_neg(x[1])), f_mul(in_, f_neg(x[2])), f_mul(in_, f_neg(x[3])))

    reps = []
    def add_cand(x):
        if q_nrd(x) != target_norm:
            return
        # Check if x = rep * u for some existing rep and u in units120
        for r in reps:
            u = q_mul(q_inv(r), x)
            if u in unit_set:
                return
        reps.append(x)

    # For norm 2 (N=4), 3+phi (N=5), 3-phi (N=11): check combinations of units & phi*units!
    phi_f = (Fraction(0), Fraction(1))
    phi_units = [tuple(f_mul(phi_f, c) for c in u) for u in units120]
    pool = units120 + phi_units
    # Sums of 2 elements in pool
    for u in units120:
        for v in pool:
            s = tuple(f_add(u[t], v[t]) for t in range(4))
            add_cand(s)
            if len(reps) == expected:
                return reps
    # Sums of 3 elements (for norm 3-phi, 4+phi: Tr(3-phi)=7, sum of 3 units can reach trace 7!)
    # Better: u1 + u2 + u3 where u1 = 1 (or any u1), or 2*u1 + v!
    for u in units120[:40]:
        u2 = tuple((2*c[0], 2*c[1]) for c in u)
        for v in pool:
            s = tuple(f_add(u2[t], v[t]) for t in range(4))
            add_cand(s)
            if len(reps) == expected:
                return reps
    for u in units120:
        for v in units120:
            s0 = tuple(f_add(u[t], v[t]) for t in range(4))
            for w in units120[:20]:
                s = tuple(f_add(s0[t], w[t]) for t in range(4))
                add_cand(s)
                if len(reps) == expected:
                    return reps
    assert len(reps) == expected, f"Found {len(reps)} != {expected} for {target_norm}"
    return reps


# ============================================================================
# 2. Embedding O_ico -> M_2(F_{p^2}) for inert prime p == 2, 3 mod 5!
# ============================================================================
class Fp2Inert:
    """F_{p^2} = F_p[phi] / (phi^2 + phi - 1) for p == 2, 3 mod 5 (5 is non-square mod p!)."""
    def __init__(self, p):
        assert p % 5 in (2, 3)
        self.p = p

    def add(self, x, y): return ((x[0] + y[0]) % self.p, (x[1] + y[1]) % self.p)
    def sub(self, x, y): return ((x[0] - y[0]) % self.p, (x[1] - y[1]) % self.p)
    def neg(self, x): return ((-x[0]) % self.p, (-x[1]) % self.p)
    def mul(self, x, y):
        p = self.p
        return ((x[0]*y[0] + x[1]*y[1]) % p, (x[0]*y[1] + x[1]*y[0] - x[1]*y[1]) % p)
    def frob(self, x):
        # phi^p = -1 - phi => (a + b*phi)^p = (a - b) - b*phi!
        return ((x[0] - x[1]) % self.p, (-x[1]) % self.p)
    def inv(self, x):
        p = self.p
        n = (x[0]*x[0] - x[0]*x[1] - x[1]*x[1]) % p
        in_ = pow(n, p - 2, p)
        return (((x[0] - x[1]) * in_) % p, (-x[1] * in_) % p)
    def from_frac_f(self, fval):
        p = self.p
        a = (fval[0].numerator * pow(fval[0].denominator, p - 2, p)) % p
        b = (fval[1].numerator * pow(fval[1].denominator, p - 2, p)) % p
        return (a, b)

    def find_split_matrix_embedding(self):
        """
        Find a, b in F_{p^2} with a^2 + b^2 == -1 in F_{p^2}!
        Then B = (-1, -1) embeds into M_2(F_{p^2}) via:
          i -> [[a, b], [b, -a]],  j -> [[0, -1], [1, 0]],  k = i*j -> [[b, -a], [-a, -b]]!
        Check: i^2 = (a^2+b^2)I = -I, j^2 = -I, i*j = -j*i!
        """
        p = self.p
        neg1 = (p - 1, 0)
        for a0 in range(p):
            for a1 in range(p):
                a = (a0, a1)
                a2 = self.mul(a, a)
                rem = self.sub(neg1, a2)
                # Check if rem is a square in F_{p^2}
                q = p * p
                if rem == (0, 0):
                    return a, (0, 0)
                # Power (q-1)/2
                if self.pow(rem, (q - 1) // 2) == (1, 0):
                    # Find sqrt in F_{p^2} (brute force tiny p or Tonelli!)
                    for b0 in range(p):
                        for b1 in range(p):
                            b = (b0, b1)
                            if self.mul(b, b) == rem:
                                return a, b
        raise RuntimeError("No embedding found")

    def pow(self, x, e):
        res = (1, 0)
        b = x
        while e > 0:
            if e & 1: res = self.mul(res, b)
            b = self.mul(b, b)
            e >>= 1
        return res

    def q_to_mat2(self, x, a, b):
        """Map quaternion x in (-1, -1 / F) to 2x2 matrix over F_{p^2}."""
        c0 = self.from_frac_f(x[0])
        c1 = self.from_frac_f(x[1])
        c2 = self.from_frac_f(x[2])
        c3 = self.from_frac_f(x[3])
        # c0*[[1,0],[0,1]] + c1*[[a,b],[b,-a]] + c2*[[0,-1],[1,0]] + c3*[[b,-a],[-a,-b]]
        m00 = self.add(self.add(c0, self.mul(c1, a)), self.mul(c3, b))
        m01 = self.sub(self.sub(self.mul(c1, b), c2), self.mul(c3, a))
        m10 = self.sub(self.add(self.mul(c1, b), c2), self.mul(c3, a))
        m11 = self.sub(self.sub(c0, self.mul(c1, a)), self.mul(c3, b))
        return (m00, m01, m10, m11)

    def mat_act_p1(self, M, pt):
        """Act by 2x2 matrix M on P^1(F_{p^2}) where pt = (1, z) or (0, 1) (inf)."""
        m00, m01, m10, m11 = M
        x, y = pt
        nx = self.add(self.mul(m00, x), self.mul(m01, y))
        ny = self.add(self.mul(m10, x), self.mul(m11, y))
        if nx == (0, 0):
            return ((0, 0), (1, 0))
        inv_x = self.inv(nx)
        return ((1, 0), self.mul(ny, inv_x))


def build_inert_brandt(p, units120, reps_dict):
    F = Fp2Inert(p)
    a, b = F.find_split_matrix_embedding()
    # Notice: if we pick a, b in F_{p^2} with a^p = a, b^p = -b? Wait: we want Galois conjugation tau_swap
    # on B_F to act cleanly on M_2(F_{p^2})! Since q_galois(phi) = phi^p, the matrix M(sigma(x)) is
    # conjugate to Frob(M(x))! Let's check exact orbits of A_5 = O_ico^1 / {+-1} on P^1(F_{p^2})!
    unit_mats = [F.q_to_mat2(u, a, b) for u in units120]

    # All p^2 + 1 points of P^1(F_{p^2})
    pts = [((0, 0), (1, 0))] + [((1, 0), (c0, c1)) for c0 in range(p) for c1 in range(p)]
    pt_to_orb = {}
    orbits = []
    for pt in pts:
        if pt in pt_to_orb:
            continue
        oid = len(orbits)
        orb = set()
        for M in unit_mats:
            orb.add(F.mat_act_p1(M, pt))
        for qpt in orb:
            pt_to_orb[qpt] = oid
        orbits.append(list(orb))

    n = len(orbits)
    # Eichler mass check: sum_orb (|orb| / 60) == (p^2 + 1) / 60!
    mass = sum(Fraction(len(o), 60) for o in orbits)
    assert mass == Fraction(p * p + 1, 60)

    # Compute exact Brandt matrices B(pi) on orbits!
    # Wait: for each orbit rep pt, its neighbors under T_pi are the orbits of M(alpha) * pt for alpha in reps_pi!
    # Wait: verify left vs right action! Since M(u*alpha) = M(u)*M(alpha), left-multiplying by u preserves orbit of M(alpha)*pt!
    # Wait: we need right-invariance under O_ico^1 on pt: M(alpha) * (M(u) * pt) = M(alpha * u) * pt!
    # Since {alpha * O_ico^1} is a union of right cosets (actually LEFT cosets O_ico^1 * alpha permute under right multiplication by u?
    # Wait: if reps are LEFT cosets O_ico^1 \ {norm = pi}, then right-multiplying by u permutes the set of left cosets!
    # Our `find_icosian_elements_of_norm` modded out by RIGHT multiplication (alpha * u), so taking CONJUGATES (bar(alpha)) gives LEFT cosets!
    mats = {}
    for name, reps in reps_dict.items():
        # Use bar(alpha) so set of reps is invariant under right multiplication by u (mod left multiplication by O_ico^1)!
        rep_mats = [F.q_to_mat2((r[0], f_neg(r[1]), f_neg(r[2]), f_neg(r[3])), a, b) for r in reps]
        Bmat = np.zeros((n, n), dtype=int)
        for oid, orb in enumerate(orbits):
            pt = orb[0]
            for M in rep_mats:
                nxt = F.mat_act_p1(M, pt)
                Bmat[oid, pt_to_orb[nxt]] += 1
        mats[name] = Bmat

    return n, orbits, mats


if __name__ == "__main__":
    units120 = generate_icosian_units()
    print(f"Generated exact Icosian unit group O_ico^1: |O_ico^1| = {len(units120)} (A_5 order 60)")
    reps_dict = {
        "T_2":     find_icosian_elements_of_norm(units120, (Fraction(2), Fraction(0))),
        "T_pi5":   find_icosian_elements_of_norm(units120, (Fraction(3), Fraction(1))),
        "T_pi11":  find_icosian_elements_of_norm(units120, (Fraction(3), Fraction(-1))),
        "T_bar11": find_icosian_elements_of_norm(units120, (Fraction(4), Fraction(1))),
    }
    print("Representative counts:", {k: len(v) for k, v in reps_dict.items()})

    # Load site/data.js for p = 37 and p = 53 to cross-check!
    with open("/Users/tim/Documents/GitHub/BTC/research/humbert254/site/data.js") as fh:
        txt = fh.read()
    m = re.search(r"export const SSP_GRAPHS = (\{.*\});", txt, re.S)
    ssp_data = json.loads(m.group(1))

    for p in [13, 17, 23, 37, 53]:
        n, orbits, mats = build_inert_brandt(p, units120, reps_dict)
        # Check commutativity!
        c25 = np.array_equal(mats["T_2"] @ mats["T_pi5"], mats["T_pi5"] @ mats["T_2"])
        c211 = np.array_equal(mats["T_2"] @ mats["T_pi11"], mats["T_pi11"] @ mats["T_2"])
        c511 = np.array_equal(mats["T_pi5"] @ mats["T_pi11"], mats["T_pi11"] @ mats["T_pi5"])
        print(f"\n=== INERT PRIME p = {p} (Icosian Eichler level (p), mass = (p^2+1)/60 = {Fraction(p*p+1,60)}) ===")
        print(f"  |Cls(O_0(p))| = {n} oriented classes | [B2,B5]={c25}, [B2,B11]={c211}, [B5,B11]={c511}")
        for name, deg, ram in [("T_2", 5, 4.0), ("T_pi5", 6, 2*math.sqrt(5)), ("T_pi11", 12, 2*math.sqrt(11))]:
            eigs = np.sort(np.abs(np.linalg.eigvals(mats[name].astype(float))))[::-1]
            print(f"  {name:7s} (deg={deg:2d}, Ram={ram:.4f}): lam2 = {eigs[1]:.4f} ({'RAMANUJAN!' if eigs[1] <= ram + 1e-6 else 'EXCESS!'}) | top5={[round(float(x),3) for x in eigs[:5]]}")
        if str(p) in ssp_data:
            g = ssp_data[str(p)]
            nv = g["numVertices"]
            A_geo = np.zeros((nv, nv), dtype=float)
            for u, nbrs in enumerate(g["adj"]):
                for v in nbrs:
                    A_geo[u, v] += 1.0
            eigs_geo = np.sort(np.abs(np.linalg.eigvals(A_geo)))[::-1]
            print(f"  [Compare site/data.js p={p}]: |V_smooth|={nv}, geo T_2 lam2={eigs_geo[1]:.4f} (top5={[round(float(x),3) for x in eigs_geo[:5]]})")
