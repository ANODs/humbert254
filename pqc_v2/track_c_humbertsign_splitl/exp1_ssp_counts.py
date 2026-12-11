#!/usr/bin/env python3
"""
exp1_ssp_counts.py
Verify exact superspecial H_5 graph vertex counts, split-locus vertices,
Eichler mass formula, and tau_mod behavior across primes p = 13..107.
"""
import json
import re
import numpy as np
from collections import deque

# ---------------- F_{p^2} arithmetic ----------------
class Fp2Ctx:
    def __init__(self, p):
        self.p = p
        # Find non-square d mod p
        if p % 4 == 3:
            self.d = p - 1
        else:
            for d in range(2, p):
                if pow(d, (p - 1) // 2, p) == p - 1:
                    self.d = d
                    break

    def add(self, x, y):
        return ((x[0] + y[0]) % self.p, (x[1] + y[1]) % self.p)

    def sub(self, x, y):
        return ((x[0] - y[0]) % self.p, (x[1] - y[1]) % self.p)

    def neg(self, x):
        return ((-x[0]) % self.p, (-x[1]) % self.p)

    def mul(self, x, y):
        p, d = self.p, self.d
        return ((x[0] * y[0] + d * x[1] * y[1]) % p, (x[0] * y[1] + x[1] * y[0]) % p)

    def scale(self, x, k):
        p = self.p
        return ((x[0] * k) % p, (x[1] * k) % p)

    def inv(self, x):
        p, d = self.p, self.d
        n = (x[0] * x[0] - d * x[1] * x[1]) % p
        if n == 0:
            raise ZeroDivisionError
        in_ = pow(n, p - 2, p)
        return ((x[0] * in_) % p, (-x[1] * in_) % p)

    def pow(self, x, e):
        res = (1, 0)
        b = x
        while e > 0:
            if e & 1:
                res = self.mul(res, b)
            b = self.mul(b, b)
            e >>= 1
        return res

    def from_int(self, k):
        return (k % self.p, 0)

    def is_zero(self, x):
        return x[0] == 0 and x[1] == 0

    def poly_trim(self, f):
        f = list(f)
        while f and self.is_zero(f[-1]):
            f.pop()
        return f

    def poly_mul(self, a, b):
        if not a or not b:
            return []
        res = [(0, 0)] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            if self.is_zero(x):
                continue
            for j, y in enumerate(b):
                res[i + j] = self.add(res[i + j], self.mul(x, y))
        return self.poly_trim(res)

    def poly_rem(self, a, b):
        r = self.poly_trim(a)
        b = self.poly_trim(b)
        db = len(b) - 1
        inv_b = self.inv(b[-1])
        while len(r) > db:
            sh = len(r) - 1 - db
            fac = self.mul(r[-1], inv_b)
            for i in range(db + 1):
                r[sh + i] = self.sub(r[sh + i], self.mul(fac, b[i]))
            r = self.poly_trim(r)
        return r

    def poly_gcd(self, a, b):
        a = self.poly_trim(a)
        b = self.poly_trim(b)
        while b:
            a, b = b, self.poly_rem(a, b)
        if a:
            inv_l = self.inv(a[-1])
            a = [self.mul(c, inv_l) for c in a]
        return a

    def poly_powmod(self, base, e, modp):
        res = [(1, 0)]
        b = self.poly_rem(base, modp)
        while e > 0:
            if e & 1:
                res = self.poly_rem(self.poly_mul(res, b), modp)
            b = self.poly_rem(self.poly_mul(b, b), modp)
            e >>= 1
        return res

    def find_roots(self, f):
        """Find all roots of f in F_{p^2} with multiplicity (Cantor-Zassenhaus)."""
        f = self.poly_trim(f)
        if len(f) <= 1:
            return []
        q = self.p * self.p
        roots = []
        # Extract roots repeatedly to preserve multiplicity
        cur = list(f)
        while len(cur) > 1:
            xq = self.poly_powmod([(0, 0), (1, 0)], q, cur)
            if len(xq) < 2:
                xq += [(0, 0)] * (2 - len(xq))
            xq[1] = self.sub(xq[1], (1, 0))
            g = self.poly_gcd(cur, xq)
            if len(g) <= 1:
                break
            # Factor square-free g
            stack = [g]
            seed = 1
            found = []
            while stack:
                h = stack.pop()
                dh = len(h) - 1
                if dh == 0:
                    continue
                if dh == 1:
                    r = self.neg(self.mul(h[0], self.inv(h[1])))
                    found.append(r)
                    continue
                while True:
                    seed = (seed * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
                    c = (seed % self.p, (seed >> 32) % self.p)
                    pw = self.poly_powmod([c, (1, 0)], (q - 1) // 2, h)
                    if not pw:
                        pw = [(0, 0)]
                    pw[0] = self.sub(pw[0], (1, 0))
                    d = self.poly_gcd(h, pw)
                    dd = len(d) - 1
                    if 0 < dd < dh:
                        # Quotient h / d
                        rem = list(h)
                        quo = [(0, 0)] * (dh - dd + 1)
                        inv_d = self.inv(d[-1])
                        for sh in range(dh - dd, -1, -1):
                            if len(rem) > sh + dd:
                                fac = self.mul(rem[sh + dd], inv_d)
                                quo[sh] = fac
                                for i in range(dd + 1):
                                    rem[sh + i] = self.sub(rem[sh + i], self.mul(fac, d[i]))
                                rem = self.poly_trim(rem)
                        stack.append(d)
                        stack.append(self.poly_trim(quo))
                        break
            for r in found:
                roots.append(r)
                # Divide cur by (t - r)
                new_cur = [(0, 0)] * (len(cur) - 1)
                acc = cur[-1]
                new_cur[-1] = acc
                for i in range(len(cur) - 3, -1, -1):
                    acc = self.add(cur[i + 1], self.mul(acc, r))
                    new_cur[i] = acc
                cur = self.poly_trim(new_cur)
        return roots


def r5_coeffs(F, a, b):
    a2 = F.mul(a, a)
    ab = F.mul(a, b)
    b2 = F.mul(b, b)
    c0 = F.scale(F.sub(F.add(F.sub(F.scale(a2, 10), F.scale(ab, 5)), F.scale(b2, 4)), F.scale(b, 8)), -128)
    c1 = F.scale(F.sub(F.add(F.scale(a2, 11), F.scale(ab, 4)), F.scale(b, 12)), -80)
    c2 = F.scale(F.sub(F.scale(a2, 2), b), -160)
    c3 = F.scale(a, -40)
    return [c0, c1, c2, c3, (0, 0), (1, 0)]


def delta_E(F, a, b):
    a2 = F.mul(a, a)
    a3 = F.mul(a2, a)
    a4 = F.mul(a2, a2)
    a5 = F.mul(a4, a)
    b2 = F.mul(b, b)
    b3 = F.mul(b2, b)
    # 27a^5 - 25a^4 - 45a^3 b + 40a^2 b + 20 a b^2 - b^3 - 16 b^2
    res = F.scale(a5, 27)
    res = F.add(res, F.scale(a4, -25))
    res = F.add(res, F.scale(F.mul(a3, b), -45))
    res = F.add(res, F.scale(F.mul(a2, b), 40))
    res = F.add(res, F.scale(F.mul(a, b2), 20))
    res = F.add(res, F.scale(b3, -1))
    res = F.add(res, F.scale(b2, -16))
    return res


def tau_mod(F, a, b):
    f0 = F.sub(F.scale(F.mul(a, a), 5), F.scale(b, 4))
    if F.is_zero(b) or F.is_zero(f0):
        return None
    ib = F.inv(b)
    r = F.mul(f0, ib)
    r2 = F.mul(r, r)
    r4 = F.mul(r2, r2)
    return (F.mul(F.mul(a, r2), ib), F.mul(r4, ib))


def canon_ab(F, a, b):
    tm = tau_mod(F, a, b)
    if tm is None:
        return (a, b)
    return min((a, b), tm)


def t2_step(F, a, b, t):
    a2 = F.mul(a, a)
    ab = F.mul(a, b)
    b2 = F.mul(b, b)
    a3 = F.mul(a2, a)
    a2b = F.mul(a2, b)
    ab2 = F.mul(a, b2)
    b3 = F.mul(b2, b)
    a4 = F.mul(a2, a2)
    a3b = F.mul(a3, b)
    a2b2 = F.mul(a2, b2)

    def lin(terms):
        s = (0, 0)
        for v, c in terms:
            s = F.add(s, F.scale(v, c))
        return s

    h1_4 = lin([(a2, -60), (ab, 96), (b, 64)])
    h1_3 = lin([(a2, 120), (ab, -352), (b2, 128), (b, -96)])
    h1_2 = lin([(a3, 1200), (a2b, -2880), (ab, -896), (b2, -1024)])
    h1_1 = lin([(a4, 2400), (a3b, -17280), (a3, 960), (a2b, -11520), (ab2, 5120), (ab, -768), (b2, 12288)])
    h1_0 = lin([(a4, 38400), (a3b, -26880), (a2b2, -27648), (a2b, -82432), (ab2, 34816), (b3, 16384), (b2, 40960)])

    h3_4 = lin([(a2, 90), (a, -80), (b, -160)])
    h3_3 = lin([(a2, 620), (ab, -640), (b, 320)])
    h3_2 = lin([(a3, -3600), (a2, 1960), (ab, 8480), (b2, -640), (b, -800)])
    h3_1 = lin([(a4, -28800), (a3, 29200), (a2b, 68480), (a2, -3200), (ab, -34560), (b2, -20480), (b, 2560)])
    h3_0 = lin([(a4, -115200), (a3b, 46080), (a3, 62720), (a2b, 179840), (ab2, -20480), (ab, -51200), (b2, -92160)])

    h5_4 = lin([(a, 54), ((1, 0), 16)])
    h5_3 = lin([(a, -268), (b, 128)])
    h5_2 = lin([(a2, -3000), (ab, 672), (a, 64), (b, -256)])
    h5_1 = lin([(a3, -17280), (a2, 240), (ab, 6848), (b2, 768), (b, 3264)])
    h5_0 = lin([(a2b, -27648), (a2, -17152), (ab, 10624), (b2, 16384), (b, 13312)])

    h6_4 = lin([((1, 0), 9), (a, -9)])
    h6_3 = lin([(a, 8), (b, 8), ((1, 0), -16)])
    h6_2 = lin([(a2, 360), (a, -216), (b, -144)])
    h6_1 = lin([(a3, 2880), (a2, -800), (ab, -3680), (a, -128), (b, 1728)])
    h6_0 = lin([(a3, 11520), (a2b, -4608), (a2, -6912), (ab, -4864), (b2, -256), (b, 5120)])

    def horner(c4, c3, c2, c1, c0):
        v = F.add(F.mul(c4, t), c3)
        v = F.add(F.mul(v, t), c2)
        v = F.add(F.mul(v, t), c1)
        return F.add(F.mul(v, t), c0)

    h1 = horner(h1_4, h1_3, h1_2, h1_1, h1_0)
    h3 = horner(h3_4, h3_3, h3_2, h3_1, h3_0)
    h5 = horner(h5_4, h5_3, h5_2, h5_1, h5_0)
    h6 = horner(h6_4, h6_3, h6_2, h6_1, h6_0)

    if F.is_zero(h5) or F.is_zero(h6):
        return None
    inv_5h5 = F.inv(F.scale(h5, 5))
    inv_h5 = F.scale(inv_5h5, 5)
    r = F.mul(h6, inv_h5)
    r2 = F.mul(r, r)
    r4 = F.mul(r2, r2)
    ap = F.scale(F.mul(F.mul(h3, r2), inv_5h5), -32)
    bp = F.scale(F.mul(F.mul(h1, r4), inv_h5), 256)
    return (ap, bp)


def build_ssp_graph(p, quotient_tau=True):
    F = Fp2Ctx(p)
    # Seed (1, 3/2) is superspecial when p == 2, 3, 4 mod 5 (for Y^2=X^5-1: superspecial iff p != 1 mod 5!).
    # Wait: when p == 1 mod 5, Y^2 = X^5 - 1 is ORDINARY! Let's check!
    seeds = []
    if p % 5 != 1:
        seeds.append((F.from_int(1), F.from_int((3 * pow(2, p - 2, p)) % p)))
    else:
        # Find a superspecial curve directly? Or use data.js for p=61, or find via E x E split locus!
        # Wait: for any p, D_split(a, b) = 0 has supersingular E x E points!
        # Even better: check small rational/F_p^2 points or load from data.js for p=61!
        pass

    if not seeds:
        return None

    start = canon_ab(F, *seeds[0]) if quotient_tau else seeds[0]
    visited = {start: 0}
    verts = [start]
    adj = []
    split_counts = []
    q = deque([0])
    while q:
        u = q.popleft()
        a, b = verts[u]
        r5 = r5_coeffs(F, a, b)
        roots = F.find_roots(r5)
        nbrs = []
        sp = 0
        for t in roots:
            nxt = t2_step(F, a, b, t)
            if nxt is None:
                sp += 1
                continue
            ap, bp = nxt
            if F.is_zero(delta_E(F, ap, bp)):
                sp += 1
                continue
            key = canon_ab(F, ap, bp) if quotient_tau else (ap, bp)
            if key not in visited:
                visited[key] = len(verts)
                verts.append(key)
                q.append(visited[key])
            nbrs.append(visited[key])
        adj.append(nbrs)
        split_counts.append(sp)
    return F, verts, adj, split_counts


def is_prime(n):
    return n > 1 and all(n % d != 0 for d in range(2, int(n**0.5) + 1))


if __name__ == "__main__":
    primes = [p for p in range(13, 110) if is_prime(p) and p % 5 != 1]
    print(f"{'p':>4} {'mod5':>4} {'kind':>6} {'|V_H5|':>7} {'|V_ab|':>7} {'fixed':>5} {'splits':>6} {'mass_th':>9} {'ratio':>7} {'lam2':>7}")
    for p in primes:
        res_q = build_ssp_graph(p, quotient_tau=True)
        res_u = build_ssp_graph(p, quotient_tau=False)
        if res_q is None:
            continue
        F, verts_q, adj_q, sp_q = res_q
        _, verts_u, _, _ = res_u
        n_q = len(verts_q)
        n_u = len(verts_u)
        n_fixed = sum(1 for a, b in verts_q if tau_mod(F, a, b) == (a, b))
        kind = "split" if p % 5 in (1, 4) else "inert"
        # Theoretical Eichler mass (without split boundary)
        if kind == "split":
            mass_th = (p - 1) ** 2 / 120.0
        else:
            mass_th = (p * p - 1) / 120.0
        # Compute adjacency matrix spectral gap
        A = np.zeros((n_q, n_q), dtype=float)
        for u, nbrs in enumerate(adj_q):
            for v in nbrs:
                A[u, v] += 1.0
        eigs = np.sort(np.abs(np.linalg.eigvals(A)))[::-1]
        lam2 = eigs[1] if len(eigs) > 1 else 0.0
        print(f"{p:4d} {p%5:4d} {kind:>6} {n_q:7d} {n_u:7d} {n_fixed:5d} {sum(sp_q):6d} {mass_th:9.3f} {n_q/mass_th:7.3f} {lam2:7.4f}")
