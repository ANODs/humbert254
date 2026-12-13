#!/usr/bin/env python3
"""
rm_isogeny_core.py
Self-contained, zero-dependency (Python 3 stdlib only) arithmetic and isogeny
graph engine for:
  1. Superspecial Humbert Surface H_5 (g=2, RM by O_5 = Z[(1+sqrt(5))/2]):
     - Exact F_{p^2} = F_p[i] arithmetic (p == 3 mod 4, p == 1 or 4 mod 5)
     - Exact gluing E_0^2 -> (a_1, b_1) = (-7744/9261, 234256/194481), t_split = 176/147
     - Exact (2,2)-Richelot step t2_step_with_back, R_5(t) quintic, Ferrari quartic
       solver, Cantor-Zassenhaus quintic root finder (for hint-free attack from A_pk),
       modular involution tau_mod, and split-locus discriminant Delta_E(a, b).
  2. Superspecial Hilbert Modular Threefold H_7 (g=3, RM by O_7^+ = Z[2cos(2pi/7)]):
     - Exact F_{p^2} = F_p[i] arithmetic (p == 7 mod 8 so sqrt(2) in F_p, i not in F_p)
     - Exact E_0^3 theta-null u_0 = gamma(sqrt(2)-1) and all 8 closed-form step-0
       neighbors U1_EXACT[0..7]
     - Exact degree-10 defining equations P_0, P_1, P_2 (check_4eq, check_full10),
       36 even theta-null squares, Sp_6(Z)-invariant canonical vertex digest, and
       O(1) WHT-16 sign-resolution (2,2,2)-isogeny step (all 9 neighbors).

Part of Track Z16 (External Cryptanalysis Challenge Suite & Hostile Security Audit).
"""
import hashlib
import random

# ============================================================================
# 0. Primality Certification (Deterministic < 2^64 + 64-round Miller-Rabin)
# ============================================================================
def is_probable_prime(n: int, rounds: int = 64) -> bool:
    if n < 2:
        return False
    small_primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
    for sp in small_primes:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    # Deterministic bases for n < 3,317,044,064,679,887,385,961,981 (> 2^81)
    bases = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
    if n >= (1 << 64):
        rng = random.Random(0x5A16A0D17 ^ n)
        while len(bases) < rounds:
            bases.append(rng.randrange(43, n - 2))
    for a in bases:
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def find_prime_for_h5(bits: int) -> int:
    """Find a deterministic prime of exact bit-length `bits` with p == 3 (mod 4),
    p == 1 or 4 (mod 5) (split in O_5), and p == 2 (mod 9) for 0-loop cbrt."""
    assert bits >= 8
    lo = 1 << (bits - 1)
    # Start near lo + 2^(bits-4) to avoid degenerate boundary primes
    start = lo + (lo >> 4)
    # Align to 3 mod 4
    cand = start + ((3 - (start % 4)) % 4)
    while cand < (1 << bits):
        if cand > 11 and (cand % 5 in (1, 4)) and (cand % 9 == 2) and is_probable_prime(cand):
            return cand
        cand += 4
    raise RuntimeError(f"No H_5 prime found for {bits} bits")


def find_prime_for_h7(bits: int, inert: bool = True) -> int:
    """Find a deterministic prime of exact bit-length `bits` with p == 7 (mod 8)
    (so E_0^3 has i not in F_p, sqrt(2) in F_p), and p inert (mod 7 in {2,3,4,5})
    or split (mod 7 in {1,6}) in O_7^+."""
    assert bits >= 8
    lo = 1 << (bits - 1)
    start = lo + (lo >> 4)
    cand = start + ((7 - (start % 8)) % 8)
    valid_mod7 = (2, 3, 4, 5) if inert else (1, 6)
    while cand < (1 << bits):
        if cand > 13 and (cand % 7 in valid_mod7) and is_probable_prime(cand):
            return cand
        cand += 8
    raise RuntimeError(f"No H_7 prime found for {bits} bits")


# ============================================================================
# 1. Exact F_{p^2} = F_p[i] Field Arithmetic (p == 3 mod 4)
# ============================================================================
class Fp2:
    __slots__ = (
        "p", "inv2_fp", "inv2", "inv3", "inv4", "inv27", "sqrt_exp",
        "zero", "one", "I", "omega", "omega2",
        "cbrt_mode", "cbrt_exp", "cbrt_tbl", "cbrt_fp_exp", "cbrt_fp2_exp",
        "cbrt_q", "cbrt_s", "cbrt_c",
    )

    def __init__(self, p: int):
        assert p % 4 == 3, f"Requires p == 3 (mod 4), got p % 4 = {p % 4}"
        self.p = p
        self.inv2_fp = (p + 1) >> 1
        self.inv2 = (self.inv2_fp, 0)
        self.inv3 = (pow(3, -1, p), 0)
        self.inv4 = (pow(4, -1, p), 0)
        self.inv27 = (pow(27, -1, p), 0)
        self.sqrt_exp = (p + 1) >> 2
        self.zero = (0, 0)
        self.one = (1, 0)
        self.I = (0, 1)

        sm3 = self.sqrt(((-3) % p, 0))
        self.omega = self.mul(self.add(((-1) % p, 0), sm3), self.inv2)
        self.omega2 = self.sqr(self.omega)

        # Configure fast cbrt across all p == 3 (mod 4)
        if p % 9 == 2:
            self.cbrt_mode = "0loop_2mod9"
            self.cbrt_exp = (2 * p - 4) // 9
        elif p % 9 == 5:
            m = (p * p - 1) // 3
            self.cbrt_mode = "direct_inv3_mod_m"
            self.cbrt_exp = (m + 1) // 3 if m % 3 == 2 else (2 * m + 1) // 3
        elif p % 3 == 1:
            t = p - 1
            v3 = 0
            while t % 3 == 0:
                t //= 3
                v3 += 1
            if v3 <= 4:
                self.cbrt_mode = "norm_tbl"
                order3 = 3 ** v3
                z = None
                for g in range(2, 200):
                    cand = pow(g, t, p)
                    if pow(cand, order3 // 3, p) != 1:
                        z = cand
                        break
                z_sub = pow(z, 3, p)
                self.cbrt_fp_exp = (t + 1) // 3 if t % 3 == 2 else (2 * t + 1) // 3
                self.cbrt_tbl = {
                    pow(z_sub, k, p): pow(z, (order3 - k) % order3, p)
                    for k in range(order3 // 3)
                }
                self.cbrt_fp2_exp = (p + 2) // 3
            else:
                self.cbrt_mode = "amm"
                self._init_amm()
        else:
            self.cbrt_mode = "amm"
            self._init_amm()

    def _init_amm(self):
        p = self.p
        q = p * p - 1
        s = 0
        while q % 3 == 0:
            q //= 3
            s += 1
        self.cbrt_q, self.cbrt_s = q, s
        for c0 in range(2, 200):
            for c1 in range(0, 10):
                cand = (c0 % p, c1 % p)
                if cand != (0, 0) and self.pow(cand, (p * p - 1) // 3) != self.one:
                    self.cbrt_c = self.pow(cand, q)
                    return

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
        p = self.p
        return ((a[0] * b[0] - a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p)

    def sqr(self, a):
        p = self.p
        return (((a[0] + a[1]) * (a[0] - a[1])) % p, (2 * a[0] * a[1]) % p)

    def frob(self, a):
        return (a[0], (-a[1]) % self.p)

    def mul_phase(self, a, q: int):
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

    def pow(self, a, e: int):
        res, base = self.one, a
        while e:
            if e & 1:
                res = self.mul(res, base)
            base = self.sqr(base)
            e >>= 1
        return res

    def fp_sqrt(self, x: int):
        p = self.p
        x %= p
        if x == 0:
            return 0
        r = pow(x, self.sqrt_exp, p)
        if (r * r) % p != x:
            return None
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
        norm = (x * x + y * y) % p
        d = self.fp_sqrt(norm)
        if d is None:
            return None
        u = self.fp_sqrt(((x + d) * self.inv2_fp) % p)
        if u is None:
            u = self.fp_sqrt(((x - d) * self.inv2_fp) % p)
        if u is None:
            return None
        if u == 0:
            return (0, self.fp_sqrt((-x) % p))
        v = (y * pow((2 * u) % p, -1, p)) % p
        return (u, v)

    def cbrt(self, a):
        if a[0] == 0 and a[1] == 0:
            return (0, 0)
        if self.cbrt_mode == "0loop_2mod9":
            base = self.mul(self.frob(a), self.sqr(a))
            r = self.mul(a, self.pow(base, self.cbrt_exp))
            return r if self.mul(self.sqr(r), r) == a else None
        if self.cbrt_mode == "direct_inv3_mod_m":
            r = self.pow(a, self.cbrt_exp)
            return r if self.mul(self.sqr(r), r) == a else None
        if self.cbrt_mode == "norm_tbl":
            p = self.p
            na = (a[0] * a[0] + a[1] * a[1]) % p
            u = pow(na, p - 2, p)
            r_fp = pow(u, self.cbrt_fp_exp, p)
            err = (pow(r_fp, 3, p) * na) % p
            corr = self.cbrt_tbl.get(err)
            if corr is None:
                return None
            u_cbrt = (r_fp * corr) % p
            ap = self.pow(a, self.cbrt_fp2_exp)
            r = ((ap[0] * u_cbrt) % p, (ap[1] * u_cbrt) % p)
            return r if self.mul(self.sqr(r), r) == a else None
        # AMM fallback
        p = self.p
        if self.pow(a, (p * p - 1) // 3) != self.one:
            return None
        q, s, c = self.cbrt_q, self.cbrt_s, self.cbrt_c
        if q % 3 == 1:
            r = self.pow(a, (2 * q + 1) // 3)
            t = self.pow(a, 2 * q)
        else:
            r = self.pow(a, (q + 1) // 3)
            t = self.pow(a, q)
        m = s
        while t != self.one:
            i = 0
            tt = t
            while tt != self.one:
                tt = self.mul(self.sqr(tt), tt)
                i += 1
            b = self.pow(c, 3 ** (m - i - 1))
            b3 = self.mul(self.sqr(b), b)
            t1 = self.mul(t, b3)
            if self.pow(t1, 3 ** (i - 1)) == self.one:
                r = self.mul(r, b)
                t = t1
            else:
                r = self.mul(r, self.sqr(b))
                t = self.mul(t1, b3)
            c = b3
            m = i
        return r if self.mul(self.sqr(r), r) == a else None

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

    # --- Polynomial arithmetic & Cantor-Zassenhaus over F_{p^2}[t] ---
    def _poly_trim(self, P):
        P = list(P)
        while len(P) > 1 and P[-1] == (0, 0):
            P.pop()
        return P

    def _poly_monic(self, P):
        P = self._poly_trim(P)
        if P[-1] == (0, 0):
            return P
        iv = self.inv(P[-1])
        return [self.mul(c, iv) for c in P]

    def _poly_mul_mod(self, A, B, M):
        n = len(M) - 1
        out = [(0, 0)] * (len(A) + len(B) - 1)
        for i, ai in enumerate(A):
            if ai == (0, 0):
                continue
            for j, bj in enumerate(B):
                if bj != (0, 0):
                    out[i + j] = self.add(out[i + j], self.mul(ai, bj))
        for k in range(len(out) - 1, n - 1, -1):
            c = out[k]
            if c != (0, 0):
                for j in range(n):
                    out[k - n + j] = self.sub(out[k - n + j], self.mul(c, M[j]))
                out[k] = (0, 0)
        return self._poly_trim(out[:n])

    def _poly_pow_mod(self, base, e: int, M):
        res = [self.one]
        cur = self._poly_trim(base)
        while e:
            if e & 1:
                res = self._poly_mul_mod(res, cur, M)
            cur = self._poly_mul_mod(cur, cur, M)
            e >>= 1
        return res

    def _poly_gcd(self, A, B):
        A = self._poly_trim(A)
        B = self._poly_trim(B)
        while not (len(B) == 1 and B[0] == (0, 0)):
            B = self._poly_monic(B)
            # Remainder of A / B
            R = list(A)
            db = len(B) - 1
            for k in range(len(R) - 1, db - 1, -1):
                c = R[k]
                if c != (0, 0):
                    for j in range(db + 1):
                        R[k - db + j] = self.sub(R[k - db + j], self.mul(c, B[j]))
            A, B = B, self._poly_trim(R)
        return self._poly_monic(A)

    def _poly_div_exact(self, A, B):
        A = list(A)
        B = self._poly_monic(B)
        db = len(B) - 1
        da = len(A) - 1
        Q = [(0, 0)] * (da - db + 1)
        for k in range(da, db - 1, -1):
            c = A[k]
            Q[k - db] = c
            if c != (0, 0):
                for j in range(db + 1):
                    A[k - db + j] = self.sub(A[k - db + j], self.mul(c, B[j]))
        return self._poly_trim(Q)

    def find_roots(self, P, seed: int = 12345):
        """Find all distinct F_{p^2}-roots of polynomial P (returns sorted list)."""
        P = self._poly_monic(P)
        roots = []
        if P[0] == (0, 0):
            roots.append((0, 0))
            while len(P) > 1 and P[0] == (0, 0):
                P = P[1:]
        if len(P) <= 1:
            return sorted(set(roots))
        # Restrict to linear factors via gcd(P, t^{p^2} - t)
        tp2 = self._poly_pow_mod([(0, 0), self.one], self.p * self.p, P)
        # Subtract t
        if len(tp2) < 2:
            tp2 = tp2 + [(0, 0)] * (2 - len(tp2))
        tp2[1] = self.sub(tp2[1], self.one)
        g = self._poly_gcd(P, tp2)
        if len(g) <= 1:
            return sorted(set(roots))

        rng = random.Random(seed)
        exp = (self.p * self.p - 1) >> 1
        stack = [g]
        while stack:
            f = stack.pop()
            deg = len(f) - 1
            if deg == 0:
                continue
            if deg == 1:
                roots.append(self.neg(f[0]))
                continue
            if deg == 2:
                # t^2 + b t + c = 0
                b, c = f[1], f[0]
                disc = self.sub(self.sqr(b), self.scale(c, 4))
                sd = self.sqrt(disc)
                if sd is not None:
                    r1 = self.mul(self.add(self.neg(b), sd), self.inv2)
                    r2 = self.mul(self.sub(self.neg(b), sd), self.inv2)
                    roots.append(r1)
                    if r2 != r1:
                        roots.append(r2)
                continue
            while True:
                alpha = (rng.randrange(self.p), rng.randrange(self.p))
                h = self._poly_pow_mod([alpha, self.one], exp, f)
                h[0] = self.sub(h[0], self.one)
                d = self._poly_gcd(f, h)
                if 0 < len(d) - 1 < deg:
                    stack.append(d)
                    stack.append(self._poly_div_exact(f, d))
                    break
        return sorted(set(roots))


# ============================================================================
# 2. Humbert Surface H_5 (Genus 2, O_5-RM) — Exact Ferrari (2,2)-Isogeny Engine
# ============================================================================
def h5_e0_glue_point(F: Fp2):
    """Exact closed-form O_5-linear gluing (2,2)-isogeny Psi_glue: E_0^2 -> (a_1, b_1)
    with exact rational backtracking root t_split = 176/147 back to E_0^2."""
    a1 = F.from_frac(-7744, 9261)
    b1 = F.from_frac(234256, 194481)
    t_split = F.from_frac(176, 147)
    return a1, b1, t_split


def h5_delta_E(F: Fp2, a, b):
    """Exact curve discriminant factor Delta_E(a, b) on X_{a,b} (vanishes on split locus E x E)."""
    a2 = F.sqr(a)
    a3 = F.mul(a2, a)
    a4 = F.sqr(a2)
    a5 = F.mul(a4, a)
    b2 = F.sqr(b)
    b3 = F.mul(b2, b)
    res = F.scale(a5, 27)
    res = F.add(res, F.scale(a4, -25))
    res = F.add(res, F.scale(F.mul(a3, b), -45))
    res = F.add(res, F.scale(F.mul(a2, b), 40))
    res = F.add(res, F.scale(F.mul(a, b2), 20))
    res = F.add(res, F.scale(b3, -1))
    res = F.add(res, F.scale(b2, -16))
    return res


def h5_tau_mod(F: Fp2, a, b):
    """Exact modular involution tau_mod(a, b) = (a f_0^2 / b^3, f_0^4 / b^5), f_0 = 5a^2 - 4b."""
    f0 = F.sub(F.scale(F.sqr(a), 5), F.scale(b, 4))
    if F.is_zero(b) or F.is_zero(f0):
        return None
    ib = F.inv(b)
    r = F.mul(f0, ib)
    r2 = F.sqr(r)
    r4 = F.sqr(r2)
    return (F.mul(F.mul(a, r2), ib), F.mul(r4, ib))


def h5_canon_ab(F: Fp2, a, b):
    """Canonical unoriented H_5 = M_{O_5} / <tau_mod> representative."""
    tm = h5_tau_mod(F, a, b)
    if tm is None:
        return (a, b)
    return (a, b) if (a, b) <= tm else tm


def h5_r5_coeffs(F: Fp2, a, b):
    """Monic quintic R_5(t; a, b) whose 5 roots index the 5 outgoing O_5-(2,2)-isogenies."""
    a2 = F.sqr(a)
    ab = F.mul(a, b)
    b2 = F.sqr(b)
    r0 = F.scale(
        F.sub(F.add(F.sub(F.scale(a2, 10), F.scale(ab, 5)), F.scale(b2, 4)), F.scale(b, 8)),
        -128,
    )
    r1 = F.scale(F.sub(F.add(F.scale(a2, 11), F.scale(ab, 4)), F.scale(b, 12)), -80)
    r2 = F.scale(F.sub(F.scale(a2, 2), b), -160)
    r3 = F.scale(a, -40)
    return [r0, r1, r2, r3, F.zero, F.one]


def h5_deflate_quintic(F: Fp2, r5, t_back):
    c3 = t_back
    c2 = F.add(F.sqr(t_back), r5[3])
    c1 = F.add(F.mul(t_back, c2), r5[2])
    c0 = F.add(F.mul(t_back, c1), r5[1])
    rem = F.add(F.mul(t_back, c0), r5[0])
    return (c0, c1, c2, c3), rem


def h5_solve_quartic_ferrari(F: Fp2, c):
    c0, c1, c2, c3 = c
    s = F.mul(c3, F.inv4)
    s2 = F.sqr(s)
    s3 = F.mul(s2, s)
    s4 = F.sqr(s2)

    p_ = F.sub(c2, F.scale(s2, 6))
    q_ = F.add(F.sub(c1, F.scale(F.mul(c2, s), 2)), F.scale(s3, 8))
    r_ = F.sub(F.add(F.sub(c0, F.mul(c1, s)), F.mul(c2, s2)), F.scale(s4, 3))

    if F.is_zero(q_):
        disc = F.sub(F.sqr(p_), F.scale(r_, 4))
        d = F.sqrt(disc)
        if d is None:
            return None
        neg_p = F.neg(p_)
        z1 = F.mul(F.add(neg_p, d), F.inv2)
        z2 = F.mul(F.sub(neg_p, d), F.inv2)
        u1 = F.sqrt(z1)
        u2 = F.sqrt(z2)
        if u1 is None or u2 is None:
            return None
        roots = [F.sub(u1, s), F.sub(F.neg(u1), s), F.sub(u2, s), F.sub(F.neg(u2), s)]
    else:
        p2 = F.sqr(p_)
        pr = F.mul(p_, r_)
        p_c = F.neg(F.mul(F.add(p2, F.scale(r_, 12)), F.inv3))
        q_c = F.neg(
            F.mul(
                F.add(F.sub(F.scale(F.mul(p_, p2), 2), F.scale(pr, 72)), F.scale(F.sqr(q_), 27)),
                F.inv27,
            )
        )
        shift_u = F.neg(F.mul(F.scale(p_, 2), F.inv3))
        if F.is_zero(p_c):
            if F.is_zero(q_c):
                u1, u2 = shift_u, shift_u
            else:
                big_a = F.cbrt(F.neg(q_c))
                if big_a is None:
                    return None
                u1 = F.add(big_a, shift_u)
                u2 = F.add(F.mul(F.omega, big_a), shift_u)
        else:
            half_qc = F.mul(q_c, F.inv2)
            third_pc = F.mul(p_c, F.inv3)
            d_c = F.add(F.sqr(half_qc), F.mul(F.sqr(third_pc), third_pc))
            sd = F.sqrt(d_c)
            if sd is None:
                return None
            s_plus = F.add(F.neg(half_qc), sd)
            if F.is_zero(s_plus):
                s_plus = F.sub(F.neg(half_qc), sd)
            big_a = F.cbrt(s_plus)
            if big_a is None or F.is_zero(big_a):
                return None
            big_b = F.mul(F.neg(third_pc), F.inv(big_a))
            u1 = F.add(F.add(big_a, big_b), shift_u)
            u2 = F.add(F.add(F.mul(F.omega, big_a), F.mul(F.omega2, big_b)), shift_u)
        w1 = F.sqrt(u1)
        w2 = F.sqrt(u2)
        if w1 is None or w2 is None or F.is_zero(w1) or F.is_zero(w2):
            return None
        w3 = F.mul(F.neg(q_), F.inv(F.mul(w1, w2)))
        y1 = F.mul(F.add(F.add(w1, w2), w3), F.inv2)
        y2 = F.mul(F.sub(F.sub(w1, w2), w3), F.inv2)
        y3 = F.mul(F.sub(F.sub(w2, w1), w3), F.inv2)
        y4 = F.mul(F.sub(F.sub(w3, w1), w2), F.inv2)
        roots = [F.sub(y1, s), F.sub(y2, s), F.sub(y3, s), F.sub(y4, s)]
    roots.sort()
    return roots


def h5_ferrari_branches(F: Fp2, a, b, t_back):
    r5 = h5_r5_coeffs(F, a, b)
    q4, rem = h5_deflate_quintic(F, r5, t_back)
    if not F.is_zero(rem):
        return None
    roots = h5_solve_quartic_ferrari(F, q4)
    if roots is not None:
        return roots
    # Fallback to exact CZ if degenerate quartic resolvent occurs on small primes
    all_r = F.find_roots(r5)
    return [r for r in all_r if r != t_back]


def h5_t2_step_with_back(F: Fp2, a, b, t):
    """Exact single-pass Horner (2,2)-Richelot step + dual backtracking root (1 inversion)."""
    p = F.p
    a2 = F.sqr(a)
    ab = F.mul(a, b)
    b2 = F.sqr(b)
    a3 = F.mul(a2, a)
    a2b = F.mul(a2, b)
    ab2 = F.mul(a, b2)
    b3 = F.mul(b2, b)
    a4 = F.sqr(a2)
    a3b = F.mul(a3, b)
    a2b2 = F.mul(a2, b2)

    def lin(*pairs):
        r0 = 0
        r1 = 0
        for v, c in pairs:
            r0 += v[0] * c
            r1 += v[1] * c
        return (r0 % p, r1 % p)

    h1_4 = lin((a2, -60), (ab, 96), (b, 64))
    h1_3 = lin((a2, 120), (ab, -352), (b2, 128), (b, -96))
    h1_2 = lin((a3, 1200), (a2b, -2880), (ab, -896), (b2, -1024))
    h1_1 = lin((a4, 2400), (a3b, -17280), (a3, 960), (a2b, -11520), (ab2, 5120), (ab, -768), (b2, 12288))
    h1_0 = lin((a4, 38400), (a3b, -26880), (a2b2, -27648), (a2b, -82432), (ab2, 34816), (b3, 16384), (b2, 40960))

    h3_4 = lin((a2, 90), (a, -80), (b, -160))
    h3_3 = lin((a2, 620), (ab, -640), (b, 320))
    h3_2 = lin((a3, -3600), (a2, 1960), (ab, 8480), (b2, -640), (b, -800))
    h3_1 = lin((a4, -28800), (a3, 29200), (a2b, 68480), (a2, -3200), (ab, -34560), (b2, -20480), (b, 2560))
    h3_0 = lin((a4, -115200), (a3b, 46080), (a3, 62720), (a2b, 179840), (ab2, -20480), (ab, -51200), (b2, -92160))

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

    q_4 = lin((a, -4), (b, -1))
    q_3 = F.neg(F.scale(q_4, 2))
    q_2 = lin((a2, 80), (ab, 104), (b, -4))
    q_1 = lin((a3, 1140), (a2b, 432), (a2, -132), (ab, -888), (b2, -128), (b, 16))
    q_0 = lin((a3, 960), (a2b, 1920), (a2, 320), (ab, -1024), (b2, -1600), (b, -256))

    def horner(c4, c3, c2, c1, c0):
        v = F.add(F.mul(c4, t), c3)
        v = F.add(F.mul(v, t), c2)
        v = F.add(F.mul(v, t), c1)
        return F.add(F.mul(v, t), c0)

    h1 = horner(h1_4, h1_3, h1_2, h1_1, h1_0)
    h3 = horner(h3_4, h3_3, h3_2, h3_1, h3_0)
    h5 = horner(h5_4, h5_3, h5_2, h5_1, h5_0)
    h6 = horner(h6_4, h6_3, h6_2, h6_1, h6_0)
    qt = horner(q_4, q_3, q_2, q_1, q_0)

    if F.is_zero(h5) or F.is_zero(h6):
        return None
    inv_5h5 = F.inv(F.scale(h5, 5))
    inv_h5 = F.scale(inv_5h5, 5)
    r = F.mul(h6, inv_h5)
    r2 = F.sqr(r)
    r4 = F.sqr(r2)
    a_next = F.scale(F.mul(F.mul(h3, r2), inv_5h5), -32)
    b_next = F.scale(F.mul(F.mul(h1, r4), inv_h5), 256)
    t_back = F.scale(F.mul(F.mul(qt, r), inv_h5), 256)
    return a_next, b_next, t_back


def h5_walk_from_e0(F: Fp2, steps):
    """Execute a deterministic non-backtracking Ferrari (2,2)-walk starting from
    E_0^2 -> (a_1, b_1) (step 0 = Psi_glue), followed by branch indices steps[0..L-1] in {0,1,2,3}.
    Returns (a_end, b_end, t_back_end, split_hits)."""
    a, b, tb = h5_e0_glue_point(F)
    split_hits = 0
    for idx in steps:
        branches = h5_ferrari_branches(F, a, b, tb)
        if branches is None or len(branches) <= idx:
            return None
        res = h5_t2_step_with_back(F, a, b, branches[idx])
        if res is None:
            split_hits += 1
            return None
        a, b, tb = res
        if F.is_zero(h5_delta_E(F, a, b)):
            split_hits += 1
            return None
    return a, b, tb, split_hits


def h5_path_commitment(p: int, steps) -> str:
    """Deterministic SHA-256 commitment of a secret H_5 Ferrari walk from E_0^2."""
    payload = f"H5-FERRARI-PATH-V1|p={p}|glue=E0xE0->(-7744/9261,234256/194481)|steps={','.join(map(str, steps))}"
    return hashlib.sha256(payload.encode("ascii")).hexdigest()


# ============================================================================
# 3. Hilbert Modular Threefold H_7 (Genus 3, O_7^+-RM) — Exact WHT-16 Engine
# ============================================================================
PERM_ALPHA = (0, 2, 4, 6, 5, 7, 1, 3)
PERM_GAL = (0, 3, 4, 7, 6, 5, 2, 1)
PERM_G = (0, 3, 5, 6, 2, 1, 7, 4)

PHASE_TABLE = (
    (0, 0, 0, 0, 0, 0, 0, 0),
    (0, 1, 2, 1, 2, 3, 2, 1),
    (0, 3, 1, 0, 2, 3, 3, 0),
    (0, 0, 3, 1, 0, 2, 1, 1),
    (0, 2, 2, 2, 3, 1, 1, 1),
    (0, 3, 0, 3, 1, 0, 3, 2),
    (0, 1, 3, 2, 1, 0, 0, 1),
    (0, 2, 1, 3, 3, 3, 2, 2),
)

# Exact 49-term degree-10 integer polynomials P_0, P_1, P_2 (identical to theta_h7.rs)
def _build_h7_polys():
    seeds = (
        (+1, (0, 0, 1, 1, 1, 1, 5, 5, 5, 5)),
        (+2, (0, 0, 0, 1, 1, 1, 4, 5, 6, 6)),
        (+2, (0, 0, 1, 1, 1, 3, 4, 4, 5, 7)),
        (-2, (0, 1, 1, 1, 1, 1, 4, 5, 7, 7)),
        (-2, (0, 1, 1, 1, 1, 2, 4, 5, 5, 6)),
        (+2, (0, 1, 1, 1, 2, 2, 4, 4, 4, 5)),
        (+6, (1, 1, 1, 3, 4, 5, 5, 6, 7, 7)),
    )

    def perm_mon(mon, perm):
        return tuple(sorted(perm[i] for i in mon))

    p0 = {}
    for c, s in seeds:
        cur = s
        for _ in range(7):
            p0[cur] = p0.get(cur, 0) + c
            cur = perm_mon(cur, PERM_ALPHA)
    p1 = {perm_mon(m, PERM_GAL): c for m, c in p0.items()}
    p2 = {perm_mon(m, PERM_GAL): c for m, c in p1.items()}

    def compile_p(poly):
        out = []
        for m, c in poly.items():
            ex = {}
            for idx in m:
                ex[idx] = ex.get(idx, 0) + 1
            mask = (
                (m.count(3) & 1)
                | ((m.count(5) & 1) << 1)
                | ((m.count(6) & 1) << 2)
                | ((m.count(7) & 1) << 3)
            )
            out.append((tuple(sorted(ex.items())), c, mask))
        return tuple(out)

    return compile_p(p0), compile_p(p1), compile_p(p2)


P0_C, P1_C, P2_C = _build_h7_polys()
EVEN_PAIRS_36 = tuple(
    (eps, epsp)
    for eps in range(8)
    for epsp in range(8)
    if (bin(eps & epsp).count("1") & 1) == 0
)
assert len(EVEN_PAIRS_36) == 36


def h7_norm_p8(F: Fp2, u):
    for x in u:
        if x != (0, 0):
            iv = F.inv(x)
            return tuple(F.mul(v, iv) for v in u)
    return tuple(u)


def h7_apply_s0(F: Fp2, u):
    hu = F.wht8(u)
    return tuple(hu[PERM_G[i]] for i in range(8))


def h7_apply_phase_twist(F: Fp2, u, b: int):
    ph = PHASE_TABLE[b & 7]
    return tuple(F.mul_phase(u[a], ph[a]) for a in range(8))


def h7_eval_p012(F: Fp2, u):
    pows = [[F.one] for _ in range(8)]
    for k in range(8):
        cur = F.one
        uk = u[k]
        for _ in range(5):
            cur = F.mul(cur, uk)
            pows[k].append(cur)

    def ev(comp):
        tot = F.zero
        for exs, c, _ in comp:
            pr = F.one
            for idx, e in exs:
                pr = F.mul(pr, pows[idx][e])
            tot = F.add(tot, F.scale(pr, c))
        return tot

    return ev(P0_C), ev(P1_C), ev(P2_C)


def h7_check_4eq(F: Fp2, u) -> bool:
    v0, v1, v2 = h7_eval_p012(F, u)
    if v0 != v1 or v1 != v2:
        return False
    su = h7_apply_s0(F, u)
    w0, w1, w2 = h7_eval_p012(F, su)
    return w0 == w1 and w1 == w2


def h7_check_full10(F: Fp2, u) -> bool:
    if not h7_check_4eq(F, u):
        return False
    for b_idx in (1, 2, 4):
        tu = h7_apply_phase_twist(F, u, b_idx)
        stu = h7_apply_s0(F, tu)
        w0, w1, w2 = h7_eval_p012(F, stu)
        if w0 != w1 or w1 != w2:
            return False
    return True


def h7_eval_36_even_theta_sq(F: Fp2, u):
    out = []
    for eps in range(8):
        prod = [F.mul(u[c], u[c ^ eps]) for c in range(8)]
        h = F.wht8(prod)
        for epsp in range(8):
            if (bin(eps & epsp).count("1") & 1) == 0:
                out.append(h[epsp])
    return out


def h7_count_zero_thetas(F: Fp2, u) -> int:
    return sum(1 for v in h7_eval_36_even_theta_sq(F, u) if v == (0, 0))


def h7_vertex_digest_sp6(F: Fp2, u):
    """Exact Sp_6(Z)-invariant canonical vertex digest: sorted projective 36 even theta_e^8."""
    th2 = h7_eval_36_even_theta_sq(F, u)
    th8 = [F.sqr(F.sqr(v)) for v in th2]
    s1 = F.zero
    for v in th8:
        s1 = F.add(s1, v)
    if not F.is_zero(s1):
        iv = F.inv(s1)
        return (1, tuple(sorted(F.mul(v, iv) for v in th8)))
    s2 = F.zero
    for v in th8:
        s2 = F.add(s2, F.sqr(v))
    if not F.is_zero(s2):
        iv2 = F.inv(s2)
        return (2, tuple(sorted(F.mul(F.sqr(v), iv2) for v in th8)))
    # Exact fallback if both power sums cancel mod small p: canonical min over nonzero anchors
    nz = sorted(set(v for v in th8 if not F.is_zero(v)))
    if not nz:
        return (0, tuple(th8))
    best = None
    for anchor in nz:
        iv = F.inv(anchor)
        cand = tuple(sorted(F.mul(v, iv) for v in th8))
        if best is None or cand < best:
            best = cand
    return (0, best)


def h7_e03_start_and_step0(F: Fp2):
    """Exact E_0^3 theta-null u_0 = gamma(sqrt(2)-1) and all 8 closed-form step-0
    neighbors U1_EXACT[0..7] over F_{p^2} (requires p == 7 mod 8)."""
    assert F.p % 8 == 7, f"H_7 E_0^3 requires p == 7 (mod 8), got {F.p % 8}"
    s2 = F.fp_sqrt(2)
    assert s2 is not None
    s2_fp2 = (s2, 0)
    ti = ((s2 - 1) % F.p, 0)
    t2 = F.sqr(ti)
    t3 = F.mul(t2, ti)
    u0 = (F.one, ti, t2, ti, t2, t3, t2, ti)

    q2 = F.inv(s2_fp2)
    q = F.sqrt(q2)
    assert q is not None
    q3 = F.mul(q2, q)
    I = F.I
    z8 = F.mul(q2, F.add(F.one, I))
    one_p_I = F.add(F.one, I)
    one_m_I = F.sub(F.one, I)
    m1_p_I = F.add(F.neg(F.one), I)
    m1_m_I = F.sub(F.neg(F.one), I)
    u1_exact = {
        0: h7_norm_p8(F, (F.one, q, q2, q, q2, q3, q2, q)),
        1: h7_norm_p8(F, (F.one, z8, I, z8, I, F.mul(I, z8), I, z8)),
        2: h7_norm_p8(F, (F.one, F.mul(q3, one_m_I), F.zero, q, F.zero, F.zero, F.mul(q3, one_m_I), q2)),
        3: h7_norm_p8(F, (F.one, F.one, F.zero, z8, F.zero, F.zero, F.mul(q3, one_p_I), F.mul(q, one_p_I))),
        4: h7_norm_p8(F, (F.one, F.mul(I, q), F.zero, F.mul(I, q2), F.mul(q3, m1_p_I), F.zero, F.zero, F.mul(q3, one_p_I))),
        5: h7_norm_p8(F, (F.one, F.mul(q2, m1_p_I), F.zero, F.mul(q, m1_p_I), F.mul(q3, m1_m_I), F.zero, F.zero, I)),
        6: h7_norm_p8(F, (F.one, F.mul(q, one_p_I), F.mul(q3, m1_p_I), I, F.zero, F.zero, F.zero, z8)),
        7: h7_norm_p8(F, (F.one, F.mul(I, q2), F.mul(q3, m1_m_I), F.mul(q3, m1_p_I), F.zero, F.zero, F.zero, F.mul(I, q))),
    }
    return u0, u1_exact


def h7_step_cands(F: Fp2, u, b: int, full_filter: bool = True):
    """Exact O(1) WHT-16 sign-resolution (2,2,2)-isogeny step for branch b in 0..7."""
    u_til = h7_apply_phase_twist(F, u, b)
    hu = F.wht8(u_til)
    u_next_sq = F.wht8([F.sqr(x) for x in hu])
    lead = next((i for i in range(8) if u_next_sq[i] != (0, 0)), None)
    if lead is None:
        return []
    inv_l = F.inv(u_next_sq[lead])
    r = []
    for x in u_next_sq:
        sr = F.sqrt(F.mul(x, inv_l))
        if sr is None:
            return []
        r.append(sr)

    pows = [[F.one] for _ in range(8)]
    for k in range(8):
        cur = F.one
        rk = r[k]
        for _ in range(5):
            cur = F.mul(cur, rk)
            pows[k].append(cur)

    A0, A1, A2 = [F.zero] * 16, [F.zero] * 16, [F.zero] * 16
    for comp, A in ((P0_C, A0), (P1_C, A1), (P2_C, A2)):
        for exs, c, mask in comp:
            pr = F.one
            for idx, e in exs:
                pr = F.mul(pr, pows[idx][e])
            A[mask] = F.add(A[mask], F.scale(pr, c))

    V01 = F.wht16([F.sub(A0[k], A1[k]) for k in range(16)])
    V12 = F.wht16([F.sub(A1[k], A2[k]) for k in range(16)])

    hits = [s for s in range(16) if V01[s] == (0, 0) and V12[s] == (0, 0)]
    cands = []
    seen = set()
    for s in hits:
        cand = list(r)
        if s & 1:
            cand[3] = F.neg(cand[3])
        if s & 2:
            cand[5] = F.neg(cand[5])
        if s & 4:
            cand[6] = F.neg(cand[6])
        if s & 8:
            cand[7] = F.neg(cand[7])
        kt = h7_norm_p8(F, cand)
        if kt in seen:
            continue
        seen.add(kt)
        if (not full_filter) or (len(hits) == 1) or h7_check_full10(F, kt):
            cands.append(kt)
    return cands


def h7_step_first9(F: Fp2, u, b9: int, full_filter: bool = True):
    """All 9 outgoing O_7^+-(2,2,2)-isogenies from smooth u in H_7:
    b9 in 0..7 -> step_h7(u, b9); b9 == 8 -> step_h7(S_0(u), 0)."""
    if 0 <= b9 < 8:
        cands = h7_step_cands(F, u, b9, full_filter=full_filter)
        return cands[0] if cands else None
    if b9 == 8:
        su = h7_apply_s0(F, u)
        cands = h7_step_cands(F, su, 0, full_filter=full_filter)
        return cands[0] if cands else None
    return None


def h7_neighbors_with_digests(F: Fp2, u, exclude_digest=None):
    """Return sorted list of (digest, u_next, b9) across all 9 outgoing steps from smooth u,
    optionally excluding backtracking digest."""
    out = []
    for b9 in range(9):
        nxt = h7_step_first9(F, u, b9, full_filter=True)
        if nxt is None:
            continue
        dig = h7_vertex_digest_sp6(F, nxt)
        if exclude_digest is not None and dig == exclude_digest:
            continue
        out.append((dig, nxt, b9))
    out.sort(key=lambda item: item[0])
    return out


def h7_walk_from_e03(F: Fp2, step0_exit: int, steps):
    """Execute a real WHT-16 (2,2,2)-walk on H_7 starting from E_0^3:
      - Step 0: U1_EXACT[step0_exit] (step0_exit in {2..7} exits E^3 cleanly)
      - Step 1..L: b_k in {0..7} via h7_step_first9(F, u, b_k) (forward non-backtracking
        branches in the canonical frame, since L_inf = b9=8 is the backtracking dual!).
    Verifies check_4eq and check_full10 at every step."""
    assert step0_exit in (2, 3, 4, 5, 6, 7), "step0_exit must exit E^3 (in 2..7)"
    u0, u1_exact = h7_e03_start_and_step0(F)
    u = u1_exact[step0_exit]
    assert h7_check_4eq(F, u) and h7_check_full10(F, u)
    for b in steps:
        assert 0 <= b < 8
        nxt = h7_step_first9(F, u, b, full_filter=True)
        if nxt is None:
            return None
        u = nxt
    assert h7_check_4eq(F, u) and h7_check_full10(F, u)
    return u


def h7_path_commitment(p: int, step0_exit: int, steps) -> str:
    """Deterministic SHA-256 commitment of a secret H_7 WHT-16 walk from E_0^3."""
    payload = f"H7-WHT16-WALK-V1|p={p}|start=E0^3|step0={step0_exit}|steps={','.join(map(str, steps))}"
    return hashlib.sha256(payload.encode("ascii")).hexdigest()


if __name__ == "__main__":
    # Quick self-test
    for p in (31, 59, 32831, 115 * (1 << 129) - 1, 3 * (1 << 206) - 1, 5 * (1 << 248) - 1):
        F = Fp2(p)
        res = h5_walk_from_e0(F, [0, 1, 2, 3, 1, 0])
        assert res is not None, f"H5 walk failed for p={p}"
    for p in (23, 31, 47, 11 * (1 << 126) - 1, 19 * (1 << 189) - 1):
        F = Fp2(p)
        u = h7_walk_from_e03(F, 2, [3, 5, 1, 6, 2])
        assert u is not None and h7_check_full10(F, u), f"H7 walk failed for p={p}"
        assert h7_count_zero_thetas(F, u) == 0 or p < 60
    print("rm_isogeny_core.py self-test PASSED on all H_5 (31..251b) & H_7 (23..194b) primes!")
