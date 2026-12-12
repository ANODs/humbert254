#!/usr/bin/env python3
"""
Mathematical prototype for HumbertSign-2D (Track K):
  1. Test 8D LLL short ideal I_resp ~ bar(I_sk) * H_com_ch and prime q_aux = 2^e - q_resp.
  2. Test constructing left O_pk-ideal I_aux of odd prime O_5-norm q_aux.
  3. Test the FULL 4D-Kani verification isogeny:
       F_ver : X_ch x X_aux -> X_pk x X'_aux
     end-to-end on toy p = 20479 (v_2 = 12) and verify:
       - Step 1 gluing on X_ch x X_aux (using H5Jacobian Mumford + L_{CF->Th})
       - Generic steps 2..e_ver 100% in F_{p^2} (ZERO F_{p^4}!)
       - Exact 36 vanishing odd-odd theta nulls on B_{e_ver}
       - Codomain factor A_1 has j_1(A_1) == j_1(X_pk)!!
"""
import math
import random
import sys
import time

sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v2/track_d_humbertsign_signer")
sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_e_humbertsign_e2e")
sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_i_h5_multiblock_sign")

import o5_klpt_crypto as klpt
import signing_klpt_o5 as sk_mod
import o5_ideal_to_isogeny as e2
import kani4d_o5_eval as k4
import humbertsign_151bit_e2e as hs151


def o5_sigma_max(x):
    s5 = math.sqrt(5.0)
    s1 = x[0] + x[1] * ((-1.0 + s5) / 2.0)
    s2 = x[0] + x[1] * ((-1.0 - s5) / 2.0)
    return max(s1, s2), min(s1, s2)


def o5_inv_mod_2e(val, mod):
    """Exact inverse of an odd-norm element val = (a, b) in O_5 / mod*O_5 (mod = 2^e)."""
    a, b = val[0] % mod, val[1] % mod
    # (a + b*phi) * ((a - b) - b*phi) = a^2 - a*b - b^2 = N(val) (odd!)
    nm = (a * a - a * b - b * b) % mod
    inv_nm = pow(nm, -1, mod)
    return (((a - b) * inv_nm) % mod, ((-b) * inv_nm) % mod)


def find_short_resp_and_aux_prime(lat_J, norm_J, e_target, p):
    """
    Given integral left O_pk-ideal lat_J = (H_J, den_J) of O_5-norm norm_J:
      Run ONE 8D integer LLL on lat_J, find short gamma in lat_J with odd totally-positive
      q_resp = nrd(gamma) / norm_J < 2^{e_target} such that q_aux = 2^{e_target} - q_resp
      is totally positive in O_5^+ and has odd prime rational norm N(q_aux)!
    """
    H_J, den_J = lat_J
    vecs = [klpt.o0_to_2x(row) for row in H_J]
    G = [[klpt.q_gram_entry_2x(vecs[i], vecs[j], p) for j in range(8)] for i in range(8)]
    red, _ = klpt.exact_integer_lll([list(v) for v in vecs], G)
    red = [tuple(v) for v in red]

    norm_den = klpt.o5_scale(den_J * den_J, norm_J)
    pow2e = (1 << e_target, 0)

    cands = []
    seen = set()

    def try_vec(v):
        n_v = klpt.q_nrd_2x(v, p)
        q_raw = klpt.o5_div_exact(n_v, norm_den)
        if q_raw is None or not klpt.o5_is_tot_pos(q_raw):
            return
        if (klpt.o5_norm(q_raw) & 1) == 0:
            return
        q_bal, k_u2 = klpt.o5_balance_tot_pos(q_raw)
        if q_bal in seen:
            return
        seen.add(q_bal)
        q_aux = klpt.o5_sub(pow2e, q_bal)
        if not klpt.o5_is_tot_pos(q_aux):
            return
        qa_rat = klpt.o5_norm(q_aux)
        if qa_rat < 3 or (qa_rat & 1) == 0 or qa_rat == p or qa_rat == 5:
            return
        if klpt.is_probable_prime(qa_rat) and math.gcd(q_aux[1], qa_rat) == 1:
            u_unit = klpt.o5_pow((1, 1), k_u2) if k_u2 >= 0 else klpt.o5_pow((0, 1), -k_u2)
            v_bal = klpt.q_scale_o5_2x(u_unit, v)
            cands.append((klpt.o5_tr(q_bal), v_bal, q_bal, q_aux, qa_rat))

    for i in range(8):
        try_vec(red[i])
    for i in range(8):
        for j in range(i + 1, 8):
            for sgn in (1, -1):
                try_vec(tuple(red[i][k] + sgn * red[j][k] for k in range(8)))
    for i in range(8):
        for j in range(i + 1, 8):
            for m in range(j + 1, 8):
                for s1 in (1, -1):
                    for s2 in (1, -1):
                        try_vec(tuple(red[i][k] + s1 * red[j][k] + s2 * red[m][k] for k in range(8)))
    if not cands:
        for i in range(6):
            for j in range(i + 1, 6):
                for m in range(j + 1, 6):
                    for n in range(m + 1, 6):
                        for s1 in (1, -1):
                            for s2 in (1, -1):
                                for s3 in (1, -1):
                                    try_vec(tuple(red[i][k] + s1 * red[j][k] + s2 * red[m][k] + s3 * red[n][k] for k in range(8)))
    if not cands:
        return None
    cands.sort(key=lambda x: x[0])
    _, v_bal, q_resp, q_aux, qa_rat = cands[0]
    return {
        "gamma_2x": v_bal,
        "denom": den_J,
        "q_resp": q_resp,
        "q_aux": q_aux,
        "q_aux_rat": qa_rat,
        "n_cands": len(cands),
    }


def make_left_ideal_of_prime_norm_in_order(O_lat, q_o5, q_rat, p, rng):
    H_O, den_O = O_lat
    phi_q = (-q_o5[0] * pow(q_o5[1], -1, q_rat)) % q_rat
    assert (phi_q * phi_q + phi_q - 1) % q_rat == 0

    def o5_mod_q(val):
        return (val[0] + val[1] * phi_q) % q_rat

    def tonelli_shanks(n, q):
        n %= q
        if n == 0:
            return 0
        if pow(n, (q - 1) // 2, q) != 1:
            return None
        if q % 4 == 3:
            return pow(n, (q + 1) // 4, q)
        s = 0
        d = q - 1
        while (d & 1) == 0:
            d >>= 1
            s += 1
        z = 2
        while pow(z, (q - 1) // 2, q) != q - 1:
            z += 1
        c = pow(z, d, q)
        r = pow(n, (d + 1) // 2, q)
        t = pow(n, d, q)
        m = s
        while t != 1:
            i = 1
            tmp = (t * t) % q
            while tmp != 1:
                tmp = (tmp * tmp) % q
                i += 1
            b = pow(c, 1 << (m - i - 1), q)
            r = (r * b) % q
            c = (b * b) % q
            t = (t * c) % q
            m = i
        return r

    O_2x = [klpt.o0_to_2x(row) for row in H_O]
    delta_2x = None
    for _ in range(100):
        c1 = [rng.randrange(q_rat) for _ in range(8)]
        c2 = [rng.randrange(q_rat) for _ in range(8)]
        x = tuple(sum(c1[i] * O_2x[i][k] for i in range(8)) for k in range(8))
        y = tuple(sum(c2[i] * O_2x[i][k] for i in range(8)) for k in range(8))
        nx = o5_mod_q(klpt.q_nrd_2x(x, p))
        ny = o5_mod_q(klpt.q_nrd_2x(y, p))
        xpy = tuple(x[k] + y[k] for k in range(8))
        nxy = (o5_mod_q(klpt.q_nrd_2x(xpy, p)) - nx - ny) % q_rat
        if nx == 0:
            delta_2x = x
            break
        disc = (nxy * nxy - 4 * nx * ny) % q_rat
        sd = tonelli_shanks(disc, q_rat)
        if sd is None:
            continue
        u = ((-nxy + sd) * pow(2 * nx, -1, q_rat)) % q_rat
        cand = tuple((u * x[k] + y[k]) for k in range(8))
        if o5_mod_q(klpt.q_nrd_2x(cand, p)) == 0:
            delta_2x = cand
            break
    assert delta_2x is not None

    rows = []
    for row in H_O:
        v_q = klpt.q_scale_o5_2x(q_o5, klpt.o0_to_2x(row))
        rows.append(tuple(c * den_O for c in klpt.x2_to_o0(v_q)))
    for row in H_O:
        prod = klpt.q_mul_2x(klpt.o0_to_2x(row), delta_2x, p)
        rows.append(klpt.x2_to_o0(prod))
    lat_Iaux = sk_mod.lat_normalize(klpt.hnf_z8(rows), den_O * den_O)
    idx_O = klpt.hnf_index(H_O)
    idx_I = klpt.hnf_index(lat_Iaux[0])
    assert idx_I * (den_O ** 8) == idx_O * (lat_Iaux[1] ** 8) * (q_rat * q_rat)
    return lat_Iaux


def mat4_inv_fp2(F, M):
    aug = [list(M[i]) + [F.one if i == j else F.zero for j in range(4)] for i in range(4)]
    for col in range(4):
        piv = next((r for r in range(col, 4) if not F.is_zero(aug[r][col])), None)
        if piv is None:
            return None
        aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = F.inv(aug[col][col])
        for j in range(8):
            aug[col][j] = F.mul(aug[col][j], inv_p)
        for r in range(4):
            if r != col and not F.is_zero(aug[r][col]):
                fac = aug[r][col]
                for j in range(8):
                    aug[r][j] = F.sub(aug[r][j], F.mul(fac, aug[col][j]))
    return [row[4:] for row in aug]


def build_g2_theta_map_from_rosenhain(F, th4_null, ros):
    """
    Given a genus-2 curve specified by its level-2 theta null th4_null and Rosenhain (lam, mu, nu),
    construct an odd-degree Jacobian J(y^2 = x(x-1)(x-lam)(x-mu)(x-nu)) AND the exact 16-point
    projective map L_{CF->Th} (or direct Mumford -> level-2 theta map)!
    Wait: even simpler! On the Rosenhain model y^2 = x(x-1)(x-lam)(x-mu)(x-nu):
      The 6 Weierstrass points are [0, 1, lam, mu, nu, inf], and the odd characteristics G2_ODDS
      correspond directly to them!
      Wait: for ANY degree <= 2 divisor D = (u(x), v(x)) on the Rosenhain model, we have standard
      Cassels-Flynn coordinates for f_5(x) = x(x-1)(x-lam)(x-mu)(x-nu) = x^5 + f4 x^4 + f3 x^3 + f2 x^2 + f1 x!
    """
    lam, mu, nu = ros
    f5 = k4.poly_from_rosenhain(F, lam, mu, nu)  # degree 5 monic: [0, f1, f2, f3, f4, 1]
    assert len(f5) == 6 and F.is_zero(f5[0]) and f5[5] == F.one
    roots5 = [F.zero, F.one, lam, mu, nu]

    # Build standard odd-degree Jacobian (directly on y^2 = f5(x)!)
    class RosJac:
        def __init__(self):
            self.F = F
            self.g5 = f5
            self.roots5 = roots5
            self.id = ([F.one], [F.zero])

        def _trim(self, P):
            P = list(P)
            while len(P) > 1 and F.is_zero(P[-1]): P.pop()
            return P
        def _pmul(self, A, B):
            res = [F.zero] * (len(A) + len(B) - 1)
            for i, ai in enumerate(A):
                if F.is_zero(ai): continue
                for j, bj in enumerate(B):
                    res[i + j] = F.add(res[i + j], F.mul(ai, bj))
            return self._trim(res)
        def _padd(self, A, B):
            res = [F.zero] * max(len(A), len(B))
            for i, x in enumerate(A): res[i] = F.add(res[i], x)
            for i, x in enumerate(B): res[i] = F.add(res[i], x)
            return self._trim(res)
        def _psub(self, A, B):
            return self._padd(A, [F.neg(x) for x in B])
        def _pdivmod(self, A, B):
            A, B = self._trim(A), self._trim(B)
            if len(A) < len(B): return [F.zero], A
            q = [F.zero] * (len(A) - len(B) + 1)
            inv_l = F.inv(B[-1])
            for i in range(len(A) - len(B), -1, -1):
                c = F.mul(A[i + len(B) - 1], inv_l)
                q[i] = c
                for j in range(len(B)): A[i + j] = F.sub(A[i + j], F.mul(c, B[j]))
            return self._trim(q), self._trim(A)
        def _pxgcd(self, A, B):
            r0, r1 = self._trim(A), self._trim(B)
            s0, s1 = [F.one], [F.zero]
            t0, t1 = [F.zero], [F.one]
            while not (len(r1) == 1 and F.is_zero(r1[0])):
                q, r2 = self._pdivmod(r0, r1)
                s2 = self._psub(s0, self._pmul(q, s1))
                t2 = self._psub(t0, self._pmul(q, t1))
                r0, r1, s0, s1, t0, t1 = r1, r2, s1, s2, t1, t2
            inv_l = F.inv(r0[-1])
            return [F.mul(x, inv_l) for x in r0], [F.mul(x, inv_l) for x in s0], [F.mul(x, inv_l) for x in t0]
        def add(self, D1, D2):
            u1, v1 = D1; u2, v2 = D2
            d1, e1, e2_ = self._pxgcd(u1, u2)
            d, c1, c2 = self._pxgcd(d1, self._padd(v1, v2))
            s1 = self._pmul(c1, e1); s2 = self._pmul(c1, e2_); s3 = c2
            u = self._pdivmod(self._pmul(u1, u2), self._pmul(d, d))[0]
            v_num = self._padd(
                self._padd(self._pmul(self._pmul(s1, u1), v2), self._pmul(self._pmul(s2, u2), v1)),
                self._pmul(s3, self._padd(self._pmul(v1, v2), self.g5))
            )
            v = self._pdivmod(self._pdivmod(v_num, d)[0], u)[1]
            while len(u) - 1 > 2:
                u_new = self._pdivmod(self._psub(self.g5, self._pmul(v, v)), u)[0]
                inv_l = F.inv(u_new[-1])
                u_new = [F.mul(x, inv_l) for x in u_new]
                v_new = self._pdivmod([F.neg(x) for x in v], u_new)[1]
                u, v = u_new, v_new
            inv_l = F.inv(u[-1])
            return ([F.mul(x, inv_l) for x in u], v)
        def neg(self, D):
            return (D[0], self._trim([F.neg(x) for x in D[1]]))
        def sub(self, D1, D2):
            return self.add(D1, self.neg(D2))
        def dbl(self, D):
            return self.add(D, D)
        def mul(self, n, D):
            if n == 0: return self.id
            if n < 0: return self.mul(-n, self.neg(D))
            R = self.id; B = D
            while n > 0:
                if n & 1: R = self.add(R, B)
                B = self.dbl(B); n >>= 1
            return R

        def mumford_to_cf5(self, D):
            """Exact Cassels-Flynn coordinates (k1, k2, k3, k4) for odd-degree y^2 = f5(x)!"""
            # For f(x) = f5 x^5 + f4 x^4 + f3 x^3 + f2 x^2 + f1 x + f0 (f6=0, f5=1, f0=0):
            # Generic degree-2 divisor u(x) = x^2 - s*x + p, v(x) = v1*x + v0:
            #   k1 = 1, k2 = s, k3 = p
            #   k4 = (F0(s, p) - 2*y1*y2) / (s^2 - 4p)  (or homogeneous: multiply by disc = s^2 - 4p?
            #   WAIT: for deg-5 f(x), Cassels-Flynn Kummer has:
            #     k1 = 1, k2 = s, k3 = p,
            #     k4 = (f1*s + 2*f2*p + f3*s*p + 2*f4*p^2 + f5*s*p^2 - 2*y1*y2) / ... NO!
            #   Standard Cassels-Flynn (1996, Ch. 3) for deg-5 (f6=0, f0=0):
            #     k1 = 1, k2 = x1 + x2 = s, k3 = x1*x2 = p
            #     k4 = (F0(x1, x2) - 2*y1*y2) / (x1 - x2)^2!
            #   Wait: check degree-1 divisor (x1, y1) + (inf) => x2 -> inf!
            #     Divide by x2: (k1, k2, k3, k4) -> (0, 1, x1, x1^2)!
            #   Check origin (deg 0): (0, 0, 0, 1)!
            #   Check F0(s, p) for f6=0, f0=0, f5=1:
            #     F0 = 2*f0 + f1*(x1+x2) + 2*f2*(x1*x2) + f3*(x1+x2)*(x1*x2) + 2*f4*(x1*x2)^2 + f5*(x1+x2)*(x1*x2)^2
            #        = f1*s + 2*f2*p + f3*s*p + 2*f4*p^2 + s*p^2!
            #   AND notice: (x1 - x2)^2 * k4 = F0 - 2*y1*y2, where y1*y2 = v1^2*p + v1*v0*s + v0^2!
            #   So homogeneous (k1, k2, k3, k4) = (disc, s*disc, p*disc, F0 - 2*y1*y2)!
            #   Wait: check what happens at x1 = x2 (disc = 0) -> we divide (F0 - 2*y1*y2) by (x1 - x2)^2 cleanly:
            #   For deg-2 u = x^2 + u1*x + u0: s = -u1, p = u0,
            #     v(x)^2 = f5(x) mod u(x) => F0 - 2*y1*y2 is ALWAYS divisible by s^2 - 4p!
            #     Let's compute the exact polynomial formula WITHOUT dividing by disc!
            #     Wait: at x1 = x2, k1=1, k2=s, k3=p, k4 = (F0 - 2*y1*y2)/(s^2 - 4p):
            #     Substitute s = -u1, p = u0, f5(x) = q(x)*u(x) + v(x)^2!
            #     For deg-5 f5(x) = (x^3 + q2*x^2 + q1*x + q0)*(x^2 - s*x + p) + (v1*x + v0)^2:
            #     At x1, x2: y1^2 = v(x1)^2, y2^2 = v(x2)^2.
            #     WAIT: for ALL 2-torsion points (ri, rj) with ri != rj, disc = (ri - rj)^2 != 0!
            #     For generic order-2^e points, disc != 0!
            u, v = D
            deg = len(u) - 1
            if deg == 0:
                return (F.zero, F.zero, F.zero, F.one)
            if deg == 1:
                x1 = F.neg(u[0])
                return (F.zero, F.one, x1, F.sqr(x1))
            s = F.neg(u[1]); p_ = u[0]
            v0 = v[0] if len(v) > 0 else F.zero
            v1 = v[1] if len(v) > 1 else F.zero
            p2 = F.sqr(p_)
            F0 = F.add(
                F.add(F.mul(f5[1], s), F.scale(F.mul(f5[2], p_), 2)),
                F.add(F.add(F.mul(f5[3], F.mul(s, p_)), F.scale(F.mul(f5[4], p2), 2)), F.mul(s, p2))
            )
            y1y2 = F.add(F.add(F.mul(F.sqr(v1), p_), F.mul(F.mul(v1, v0), s)), F.sqr(v0))
            disc = F.sub(F.sqr(s), F.scale(p_, 4))
            return (disc, F.mul(s, disc), F.mul(p_, disc), F.sub(F0, F.scale(y1y2, 2)))

        def cf5_to_mumford(self, k, twist_delta=None):
            """Lift generic Cassels-Flynn k = (k1, k2, k3, k4) on odd-deg Rosenhain curve to +-D!"""
            k1, k2, k3, k4 = k
            if F.is_zero(k1) and F.is_zero(k2) and F.is_zero(k3):
                return self.id
            if F.is_zero(k1):
                # deg 1: (0, 1, x1, x1^2)
                x1 = F.div(k3, k2)
                # y1^2 = f5(x1)
                val = F.zero
                for c in reversed(f5):
                    val = F.add(F.mul(val, x1), c)
                y1 = F.sqrt(val)
                if y1 is None:
                    return None
                return ([F.neg(x1), F.one], self._trim([y1]))
            inv_k1 = F.inv(k1)
            s = F.mul(k2, inv_k1)
            p_ = F.mul(k3, inv_k1)
            u_poly = [p_, F.neg(s), F.one]
            p2 = F.sqr(p_)
            F0 = F.add(
                F.add(F.mul(f5[1], s), F.scale(F.mul(f5[2], p_), 2)),
                F.add(F.add(F.mul(f5[3], F.mul(s, p_)), F.scale(F.mul(f5[4], p2), 2)), F.mul(s, p2))
            )
            disc = F.sub(F.sqr(s), F.scale(p_, 4))
            target_y1y2 = F.mul(F.sub(F0, F.mul(disc, F.mul(k4, inv_k1))), F.inv2)
            # v(x)^2 == f5(x) mod u(x) => v1^2*(s*x - p) + 2*v1*v0*x + v0^2 == g1*x + g0
            rem = self._pdivmod(f5, u_poly)[1]
            g0 = rem[0] if len(rem) > 0 else F.zero
            g1 = rem[1] if len(rem) > 1 else F.zero
            # v0^2 - v1^2*p = g0, 2*v1*v0 + v1^2*s = g1
            # y1*y2 = v1^2*p + v1*v0*s + v0^2 = 2*v1^2*p + g0 + s*(g1 - v1^2*s)/2
            # => 2*(target_y1y2 - g0) - s*g1 = v1^2*(4*p - s^2) = -disc * v1^2!
            numer = F.sub(F.scale(F.sub(target_y1y2, g0), 2), F.mul(s, g1))
            denom = F.neg(disc)
            v1_sq = F.div(numer, denom)
            v1 = F.sqrt(v1_sq)
            if v1 is None:
                return None
            if F.is_zero(v1):
                v0 = F.sqrt(g0)
                if v0 is None: return None
            else:
                v0 = F.div(F.sub(g1, F.mul(s, v1_sq)), F.scale(v1, 2))
            return (u_poly, self._trim([v0, v1]))

    rjac = RosJac()

    # Build 16 matching pairs (th_pt, cf5_pt) using G2_ODDS <-> [0, 1, lam, mu, nu, inf]!
    def heis2(a_bits, b_bits, vec4):
        out = [None] * 4
        for u in range(4):
            val = vec4[u ^ a_bits]
            if bin(b_bits & u).count("1") & 1:
                val = F.neg(val)
            out[u] = val
        return tuple(out)

    pairs_16 = [(th4_null, (F.zero, F.zero, F.zero, F.one))]
    for m in range(6):
        for n in range(m + 1, 6):
            ca = k4.G2_ODDS[m][0] ^ k4.G2_ODDS[n][0]
            cb = k4.G2_ODDS[m][1] ^ k4.G2_ODDS[n][1]
            if n == 5:
                # {roots5[m], inf} -> deg-1 divisor
                cf_pt = rjac.mumford_to_cf5(([F.neg(roots5[m]), F.one], [F.zero]))
            else:
                ri, rj = roots5[m], roots5[n]
                cf_pt = rjac.mumford_to_cf5(([F.mul(ri, rj), F.neg(F.add(ri, rj)), F.one], [F.zero]))
            pairs_16.append((heis2(ca, cb, th4_null), cf_pt))

    def mat4_vec(M, v):
        return tuple(
            F.add(F.add(F.mul(M[r][0], v[0]), F.mul(M[r][1], v[1])),
                  F.add(F.mul(M[r][2], v[2]), F.mul(M[r][3], v[3])))
            for r in range(4)
        )
    def mat4_mul(A, B):
        return [[
            F.add(F.add(F.mul(A[r][0], B[0][c]), F.mul(A[r][1], B[1][c])),
                  F.add(F.mul(A[r][2], B[2][c]), F.mul(A[r][3], B[3][c])))
            for c in range(4)
        ] for r in range(4)]
    def proj_eq4(u, v):
        idx = next((i for i in range(4) if not F.is_zero(u[i])), None)
        if idx is None or F.is_zero(v[idx]): return False
        return all(F.mul(u[j], v[idx]) == F.mul(v[j], u[idx]) for j in range(4))

    L_th_to_cf = None
    for i1 in range(1, 16):
        for i2 in range(i1 + 1, 16):
            for i3 in range(i2 + 1, 16):
                idxs4 = [0, i1, i2, i3]
                M_th = [[pairs_16[c][0][r] for c in idxs4] for r in range(4)]
                inv_th = mat4_inv_fp2(F, M_th)
                if inv_th is None: continue
                M_cf = [[pairs_16[c][1][r] for c in idxs4] for r in range(4)]
                inv_cf = mat4_inv_fp2(F, M_cf)
                if inv_cf is None: continue
                for i4 in range(1, 16):
                    if i4 in idxs4: continue
                    c_th = mat4_vec(inv_th, pairs_16[i4][0])
                    c_cf = mat4_vec(inv_cf, pairs_16[i4][1])
                    if any(F.is_zero(x) for x in c_th) or any(F.is_zero(x) for x in c_cf): continue
                    D = [F.div(c_cf[k], c_th[k]) for k in range(4)]
                    cand_L = mat4_mul([[F.mul(M_cf[r][c], D[c]) for c in range(4)] for r in range(4)], inv_th)
                    if all(proj_eq4(mat4_vec(cand_L, thp), cfp) for thp, cfp in pairs_16):
                        L_th_to_cf = cand_L
                        break
                if L_th_to_cf is not None: break
            if L_th_to_cf is not None: break
        if L_th_to_cf is not None: break
    assert L_th_to_cf is not None, "Failed to find 16-point L_{Th->CF5}!"
    L_cf_to_th = mat4_inv_fp2(F, L_th_to_cf)
    return rjac, L_th_to_cf, L_cf_to_th


def run_generic_4d_kani_product(F, th_A, jac_A, L_cf2th_A, th_B, jac_B, L_cf2th_B, K_lift_4, e_ver):
    """
    Execute the EXACT e_ver-step 4D level-2 theta (2^{e_ver})^4-isogeny:
      F_ver : A x B -> B_{e_ver}
    purely in F_{p^2} (ZERO F_{p^4}!), given:
      - th_A, th_B: genus-2 level-2 theta nulls in P^3(F_{p^2})
      - jac_A, jac_B: RosJac / H5Jacobian instances (for step-1 gluing addition P +- R_m!)
      - L_cf2th_A, L_cf2th_B: 4x4 matrices mapping cf5 -> level-2 theta
      - K_lift_4: 4 order-2^{e_ver+1} kernel generators [(DA_r, DB_r)] on J(A) x J(B),
                  such that 2 * K_lift_4 generates ker(F_ver) of order 2^{e_ver}!
    Returns (null_final, M_split, n_vanish, th_C1, th_C2).
    """
    def mat4_vec(M, v):
        return tuple(
            F.add(F.add(F.mul(M[r][0], v[0]), F.mul(M[r][1], v[1])),
                  F.add(F.mul(M[r][2], v[2]), F.mul(M[r][3], v[3])))
            for r in range(4)
        )

    def theta_prod(pt_pair):
        DA, DB = pt_pair
        tA = th_A if DA == jac_A.id else mat4_vec(L_cf2th_A, jac_A.mumford_to_cf5(DA))
        tB = th_B if DB == jac_B.id else mat4_vec(L_cf2th_B, jac_B.mumford_to_cf5(DB))
        out = [None] * 16
        for u2 in range(4):
            for u1 in range(4):
                out[u1 + 4 * u2] = F.mul(tA[u1], tB[u2])
        return tuple(out)

    def add_ab(P, Q):
        return (jac_A.add(P[0], Q[0]), jac_B.add(P[1], Q[1]))
    def sub_ab(P, Q):
        return (jac_A.sub(P[0], Q[0]), jac_B.sub(P[1], Q[1]))
    def mul_ab(n, P):
        return (jac_A.mul(n, P[0]), jac_B.mul(n, P[1]))

    # Step 0: Determine the F_2^8 symplectic coordinates of order-2 kernel K1 = 2^{e_ver} * K_lift_4!
    def g2_2tor_bits(th_null, th_pt):
        # Find unique (a, b) in {0..3}^2 such that heis2(a, b, th_null) == proj th_pt!
        def proj_eq4(u, v):
            idx = next((i for i in range(4) if not F.is_zero(u[i])), None)
            if idx is None or F.is_zero(v[idx]): return False
            return all(F.mul(u[j], v[idx]) == F.mul(v[j], u[idx]) for j in range(4))
        for a in range(4):
            for b in range(4):
                cand = [None] * 4
                for u in range(4):
                    val = th_null[u ^ b]
                    if bin(a & u).count("1") & 1: val = F.neg(val)
                    cand[u] = val
                if proj_eq4(cand, th_pt):
                    return [a & 1, (a >> 1) & 1], [b & 1, (b >> 1) & 1]
        raise AssertionError("2-torsion point did not match any Heisenberg translate!")

    K1_ab = [mul_ab(1 << e_ver, K) for K in K_lift_4]
    K1_vecs = []
    for DA, DB in K1_ab:
        assert jac_A.dbl(DA) == jac_A.id and jac_B.dbl(DB) == jac_B.id
        tA = th_A if DA == jac_A.id else mat4_vec(L_cf2th_A, jac_A.mumford_to_cf5(DA))
        tB = th_B if DB == jac_B.id else mat4_vec(L_cf2th_B, jac_B.mumford_to_cf5(DB))
        aA, bA = g2_2tor_bits(th_A, tA)
        aB, bB = g2_2tor_bits(th_B, tB)
        K1_vecs.append(aA + aB + bA + bB)

    M_glue = k4.build_symp_matrix_for_kernel(K1_vecs)
    ops_M_glue = k4.decompose_sp8_f2(M_glue)

    def _theta4_double_fast(inv_null, inv_A, P):
        y = k4.hadamard_16(F, k4.sqr_16(F, P))
        y2_div_A = tuple(F.mul(F.sqr(y[i]), inv_A[i]) for i in range(16))
        h = k4.hadamard_16(F, y2_div_A)
        return tuple(F.mul(h[i], inv_null[i]) for i in range(16))

    def step_gluing(push_fn, R_ab, eval_ab):
        O_ab = (jac_A.id, jac_B.id)
        th0 = push_fn(O_ab)
        A = k4.hadamard_16(F, k4.sqr_16(F, th0))
        zero_indices = [i for i in range(16) if F.is_zero(A[i])]
        nonzero_indices = [i for i in range(16) if not F.is_zero(A[i])]
        nz_pos = {idx: k for k, idx in enumerate(nonzero_indices)}
        n_nz = len(nonzero_indices)

        U = {}
        R_combos = {0: O_ab}
        for m in range(1, 16):
            lsb = m & -m
            j = lsb.bit_length() - 1
            R_combos[m] = add_ab(R_combos[m ^ lsb], R_ab[j])
            U[m] = k4.hadamard_16(F, k4.sqr_16(F, push_fn(R_combos[m])))

        s_root = {i: F.sqrt(A[i]) for i in nonzero_indices}
        sym_pairs = [(r, s) for r in range(4) for s in range(r, 4)]
        n_B = len(sym_pairs)
        n_vars = n_nz + n_B + 15
        eq_rows, eq_rhs = [], []
        for m in range(1, 16):
            c_m = None
            for i in nonzero_indices:
                t = i ^ m
                if t not in nz_pos: continue
                r_val = F.div(U[m][i], F.mul(s_root[i], s_root[t]))
                if c_m is None: c_m = r_val; sig = 0
                elif r_val == c_m: sig = 0
                elif r_val == F.neg(c_m): sig = 1
                else: raise AssertionError(f"Non-sign ratio in Verifier gluing U[{m}] at i={i}!")
                row = [0] * n_vars
                row[nz_pos[i]] ^= 1
                row[nz_pos[t]] ^= 1
                for b_idx, (r, s) in enumerate(sym_pairs):
                    if r == s:
                        if ((m >> r) & 1) and ((i >> r) & 1): row[n_nz + b_idx] ^= 1
                    else:
                        if (((m >> s) & 1) and ((i >> r) & 1)) ^ (((m >> r) & 1) and ((i >> s) & 1)):
                            row[n_nz + b_idx] ^= 1
                row[n_nz + n_B + (m - 1)] = 1
                eq_rows.append(row); eq_rhs.append(sig)
        sol = k4.solve_f2_linear(eq_rows, eq_rhs, n_vars)
        assert sol is not None
        x_bits = sol[:n_nz]
        B_bits = sol[n_nz:n_nz + n_B]
        B_mat = [[0] * 4 for _ in range(4)]
        for b_idx, (r, s) in enumerate(sym_pairs):
            B_mat[r][s] = B_mat[s][r] = B_bits[b_idx]
        tilde_a_orig = tuple(
            F.zero if i not in nz_pos else (F.neg(s_root[i]) if x_bits[nz_pos[i]] else s_root[i])
            for i in range(16)
        )
        inv_tilde_nz = {i: F.inv(tilde_a_orig[i]) for i in nonzero_indices}

        def bm_dot_i(m, i):
            s_bit = 0
            for r in range(4):
                if (i >> r) & 1:
                    bm_r = 0
                    for c in range(4):
                        if B_mat[r][c] and ((m >> c) & 1): bm_r ^= 1
                    s_bit ^= bm_r
            return s_bit

        tilde_a_al = k4.apply_weil_op(F, 'U', B_mat, tilde_a_orig)
        null_next = k4.norm_proj_16(F, k4.hadamard_16(F, tilde_a_al))

        def push_one(P):
            thP = push_fn(P)
            hP = k4.hadamard_16(F, k4.sqr_16(F, thP))
            t_orig = [None] * 16
            for i in nonzero_indices:
                t_orig[i] = F.mul(hP[i], inv_tilde_nz[i])
            for z_idx in zero_indices:
                filled = False
                for m in range(1, 16):
                    if (z_idx ^ m) not in nz_pos: continue
                    anchors = [i0 for i0 in nonzero_indices if (i0 ^ m) in nz_pos and not F.is_zero(t_orig[i0])]
                    if not anchors: continue
                    Pm = add_ab(P, R_combos[m])
                    Mm = sub_ab(P, R_combos[m])
                    h_pm = k4.hadamard_16(F, k4.mul_16(F, push_fn(Pm), push_fn(Mm)))
                    def denom_at(idx):
                        v = tilde_a_orig[idx ^ m]
                        return F.neg(v) if bm_dot_i(m, idx) else v
                    i0 = anchors[0]
                    mu = F.div(h_pm[i0], F.mul(t_orig[i0], denom_at(i0)))
                    t_orig[z_idx] = F.div(h_pm[z_idx], F.mul(mu, denom_at(z_idx)))
                    filled = True
                    break
                assert filled
            return k4.norm_proj_16(F, k4.hadamard_16(F, k4.apply_weil_op(F, 'U', B_mat, tuple(t_orig))))

        return null_next, [push_one(P) for P in eval_ab], len(zero_indices), push_one

    def step_generic(null_k, R_k, eval_pts, is_last_step=False):
        A = k4.hadamard_16(F, k4.sqr_16(F, null_k))
        assert all(not F.is_zero(x) for x in A), "Zero dual null at generic step!"
        s_root = [F.sqrt(A[i]) for i in range(16)]
        b_pairs = [(r, s) for r in range(4) for s in range(4)] if is_last_step else [(r, s) for r in range(4) for s in range(r, 4)]
        n_B = len(b_pairs)
        n_vars = 16 + n_B + 4
        eq_rows, eq_rhs = [], []
        U = [k4.hadamard_16(F, k4.sqr_16(F, R_k[j])) for j in range(4)]
        for j in range(4):
            bit = 1 << j
            c_j = None
            for i in range(16):
                t = i ^ bit
                r_val = F.div(U[j][i], F.mul(s_root[i], s_root[t]))
                if c_j is None: c_j = r_val; sig = 0
                elif r_val == c_j: sig = 0
                elif r_val == F.neg(c_j): sig = 1
                else: raise AssertionError(f"Non-sign ratio in Verifier generic step U[{j}] at i={i}!")
                row = [0] * n_vars
                row[i] ^= 1; row[t] ^= 1
                if is_last_step:
                    for r in range(4):
                        if (i >> r) & 1: row[16 + r * 4 + j] ^= 1
                else:
                    for b_idx, (r, s) in enumerate(b_pairs):
                        if r == s:
                            if r == j and ((i >> r) & 1): row[16 + b_idx] ^= 1
                        else:
                            if ((s == j) and ((i >> r) & 1)) ^ ((r == j) and ((i >> s) & 1)):
                                row[16 + b_idx] ^= 1
                row[16 + n_B + j] = 1
                eq_rows.append(row); eq_rhs.append(sig)
        sol = k4.solve_f2_linear(eq_rows, eq_rhs, n_vars)
        assert sol is not None
        x_bits = sol[:16]
        B_bits = sol[16:16 + n_B]
        B_mat = [[0] * 4 for _ in range(4)]
        if is_last_step:
            for r in range(4):
                for s in range(4): B_mat[r][s] = B_bits[r * 4 + s]
        else:
            for b_idx, (r, s) in enumerate(b_pairs):
                B_mat[r][s] = B_mat[s][r] = B_bits[b_idx]
        tilde_a_orig = tuple(F.neg(s_root[i]) if x_bits[i] else s_root[i] for i in range(16))
        inv_tilde = k4.batch_inv(F, tilde_a_orig)
        if is_last_step:
            return k4.norm_proj_16(F, k4.hadamard_16(F, tilde_a_orig)), []
        tilde_a_al = k4.apply_weil_op(F, 'U', B_mat, tilde_a_orig)
        null_next = k4.norm_proj_16(F, k4.hadamard_16(F, tilde_a_al))
        pushed = []
        for P in eval_pts:
            hP = k4.hadamard_16(F, k4.sqr_16(F, P))
            t_orig = tuple(F.mul(hP[i], inv_tilde[i]) for i in range(16))
            pushed.append(k4.norm_proj_16(F, k4.hadamard_16(F, k4.apply_weil_op(F, 'U', B_mat, t_orig))))
        return null_next, pushed

    # Run step 1 (gluing) + steps 2..e_ver (balanced-tree generic)!
    push_fn = lambda P: k4.apply_weil_sp8(F, ops_M_glue, theta_prod(P))
    R1 = [mul_ab(1 << (e_ver - 1), K) for K in K_lift_4]
    null_c, T_c, n_zero_1, _ = step_gluing(push_fn, R1, K_lift_4)
    print(f"    [4D-Kani Verifier] Step 1 gluing done (n_zero={n_zero_1})")

    stack = [(T_c, e_ver - 2)]
    for s in range(2, e_ver + 1):
        A_cur = k4.hadamard_16(F, k4.sqr_16(F, null_c))
        assert all(not F.is_zero(x) for x in A_cur), f"Zero dual null at step s={s}!"
        cur_T, cur_dbls = stack[-1]
        if cur_dbls > 0:
            inv_null = k4.batch_inv(F, null_c)
            inv_A = k4.batch_inv(F, A_cur)
            while cur_dbls > 0:
                half = (cur_dbls + 1) // 2
                nxt_T = list(cur_T)
                for _ in range(half):
                    nxt_T = [_theta4_double_fast(inv_null, inv_A, pt) for pt in nxt_T]
                nxt_T = [k4.norm_proj_16(F, pt) for pt in nxt_T]
                cur_T = nxt_T
                cur_dbls -= half
                stack.append((cur_T, cur_dbls))
        R_cur, rem_d = stack.pop()
        assert rem_d == 0
        flat_stack = []
        for pts4, _ in stack:
            flat_stack.extend(pts4)
        is_final = (s == e_ver)
        null_c, pushed = step_generic(null_c, R_cur, flat_stack, is_last_step=is_final)
        new_stack = []
        for idx_st, (_, d_old) in enumerate(stack):
            new_stack.append((pushed[4 * idx_st: 4 * (idx_st + 1)], d_old - 1))
        stack = new_stack

    M_split, n_vanish = k4.find_splitting_sp8(F, null_c)
    if M_split is None:
        return null_c, None, n_vanish, None, None
    ops_split = k4.decompose_sp8_f2(M_split)
    null_split = k4.norm_proj_16(F, k4.apply_weil_sp8(F, ops_split, null_c))
    th_C1, th_C2 = k4.extract_product_factors(F, null_split)
    return null_c, M_split, n_vanish, th_C1, th_C2


def test_toy_kani_ver_diamond():
    print("=== Test 1: FULL HumbertSign-2D Kani Verification Diamond on Toy p=20479 ===")
    p = 20479  # 5 * 2^12 - 1, v_2 = 12
    surf = e2.E0Surface(p)
    F = k4.patch_fp2_fast_cbrt(surf.F)
    kani = k4.Kani4DEngine(surf)
    rng = random.Random(42)

    # 1. KeyGen: I_sk (norm 2^10) -> X_pk
    while True:
        I_sk = e2.random_glue_2power_ideal(10, p, surf, rng)
        qres_sk = k4.qlapoti_o5_solve(I_sk, (1 << 10, 0), surf.f, p)
        if qres_sk is not None:
            break
    w_sk = surf.ideal_to_isogeny_walk(I_sk, 10)
    a_pk, b_pk = w_sk["endpoint"]
    j1_pk = k4.igusa_j1_from_poly(F, k4.h5_sextic_coeffs(F, a_pk, b_pk))
    O_pk = sk_mod.right_order_of_o0_ideal(I_sk, (1 << 10, 0), p)

    # 2. Target X_ch via random H_ch (norm 2^10)
    while True:
        H_ch = e2.random_glue_2power_ideal(10, p, surf, rng)
        qres_ch = k4.qlapoti_o5_solve(H_ch, (1 << 10, 0), surf.f, p)
        if qres_ch is not None:
            break
    w_ch = surf.ideal_to_isogeny_walk(H_ch, 10)
    a_ch, b_ch = w_ch["endpoint"]
    j1_ch = k4.igusa_j1_from_poly(F, k4.h5_sextic_coeffs(F, a_ch, b_ch))
    print(f"  X_pk = {a_pk}, {b_pk} | X_ch = {a_ch}, {b_ch}")

    # 3. Form exact integral left O_pk-ideal J = bar(I_sk) * H_ch (norm 2^20; strip any 2-factors!)
    lat_J = sk_mod.lat_mul(sk_mod.lat_conj((I_sk, 1)), (H_ch, 1), p)
    norm_J = (1 << 20, 0)
    strip_m = 0
    while sk_mod.lat_subset(lat_J, sk_mod.lat_scale_int(2, O_pk)):
        lat_J = sk_mod.lat_normalize(lat_J[0], lat_J[1] * 2)
        norm_J = klpt.o5_div_exact(norm_J, (4, 0))
        strip_m += 1
    print(f"  J stripped 2^{strip_m}, norm_J = {norm_J}")

    e_ver = 10  # e_ver + 1 = 11 <= 12 = v_2(p+1)
    sres = find_short_resp_and_aux_prime(lat_J, norm_J, e_ver, p)
    assert sres is not None, "Short resp failed on toy!"
    q_resp = sres["q_resp"]
    q_aux = sres["q_aux"]
    gamma_2x = sres["gamma_2x"]
    den_J = sres["denom"]
    print(f"  Short q_resp={q_resp}, q_aux={q_aux} (sum={klpt.o5_add(q_resp, q_aux)} == 2^{e_ver})")

    # Build I_resp = lat_J * bar(gamma) / norm_J (exact left O_pk-ideal of norm q_resp!)
    rows_resp = []
    for row in lat_J[0]:
        prod = klpt.q_mul_2x(klpt.o0_to_2x(row), klpt.q_conj_2x(gamma_2x), p)
        rows_resp.append(klpt.x2_to_o0(prod))
    lat_Iresp = sk_mod.lat_normalize(klpt.hnf_z8(rows_resp), den_J * den_J * norm_J[0])

    # Build I_aux of prime norm q_aux (left O_pk-ideal)
    lat_Iaux = make_left_ideal_of_prime_norm_in_order(O_pk, q_aux, sres["q_aux_rat"], p, rng)

    # Form H_aux_0 = I_sk * I_aux (left O_0-ideal of norm 2^10 * q_aux) and solve Qlapoti on H_aux_0!
    lat_Haux0 = sk_mod.lat_mul((I_sk, 1), lat_Iaux, p)
    assert lat_Haux0[1] == 1
    H_aux_0 = lat_Haux0[0]
    norm_Haux0 = klpt.o5_scale(1 << 10, q_aux)
    qres_aux = k4.qlapoti_o5_solve(H_aux_0, norm_Haux0, surf.f, p)
    assert qres_aux is not None, "Qlapoti failed on H_aux_0!"

    # Verify exact ideal identity:
    #   I_sk * I_resp == H_ch * (bar(gamma) / (2^{10 - strip_m}))!
    # Check: J = bar(I_sk) * H_ch / 2^{strip_m}, norm_J = 2^{20 - 2*strip_m}.
    #   I_sk * I_resp = I_sk * (bar(I_sk) * H_ch / 2^{strip_m}) * bar(gamma) / 2^{20 - 2*strip_m}
    #                 = 2^{10} * H_ch * bar(gamma) / 2^{20 - strip_m}
    #                 = H_ch * bar(gamma) / 2^{10 - strip_m}!
    lat_Hresp0 = sk_mod.lat_mul((I_sk, 1), lat_Iresp, p)
    assert lat_Hresp0[1] == 1
    H_resp_0 = lat_Hresp0[0]
    scale_g = (1 << (10 - strip_m)) * den_J
    H_ch_g = klpt.left_ideal_mul_right_elt(H_ch, klpt.q_conj_2x(gamma_2x), (scale_g, 0), p)
    assert H_resp_0 == H_ch_g, "Ideal identity I_sk * I_resp == H_ch * bar(gamma) / 2^{10-m} FAILED!"
    print("  EXACT ideal identity verified: I_sk * I_resp == H_ch * bar(gamma) / 2^{10-m}!")

    # NOW! Compute the EXACT action of phi_resp and phi_aux on X_pk[2^{e_ver+1}]!
    # Look at our 3 ideals from A_0:
    #   I_sk:   phi_{I_sk}   o bar(alpha1_sk)  = phi_{I_sk_1}  o [2^10]           (odd n_sk)
    #   H_ch:   phi_{H_ch}   o bar(alpha1_ch)  = phi_{I_ch_1}  o [2^10]           (odd n_ch)
    #   H_aux0: phi_{H_aux0} o bar(alpha1_aux) = phi_{I_aux_1} o [2^10 * q_aux]   (odd n_aux)
    # AND:
    #   phi_{I_resp} o phi_{I_sk} = phi_{H_resp_0}
    #   phi_{H_ch} o bar(gamma / scale_g) = ... wait: let's check the EXACT bar/div relation!
    #   H_resp_0 = H_ch * (bar(gamma) / scale_g)   where gamma_actual = gamma_2x / den_J, scale = 2^{10-m}.
    #   Let beta_resp = gamma_actual * 2^{strip_m} / 2^10? No, keep exact integer elements!
    #   Check: for ANY Q in A_0,
    #     H_resp_0 * Q = 0  <=>  H_ch * (bar(gamma_actual) * Q / 2^{10-m}) = 0!
    #   More precisely, multiply on the RIGHT by gamma_actual:
    #     H_resp_0 * gamma_actual = H_ch * (bar(gamma_actual)*gamma_actual / 2^{10-m})
    #                             = H_ch * (2^{20 - 2m} * q_resp / 2^{10-m}) = H_ch * (2^{10-m} * q_resp)!
    #   So as isogenies A_0 -> X_ch:
    #     phi_{H_resp_0} o [2^{10-m}] = phi_{H_ch} o bar(gamma_actual)   (Wait: check degrees!)
    #     deg(phi_{H_resp_0} o [2^{10-m}]) = (2^10 * q_resp) * 2^{20-2m} = 2^{30-2m} * q_resp
    #     deg(phi_{H_ch} o bar(gamma_actual)) = 2^10 * (2^{20-2m} * q_resp) = 2^{30-2m} * q_resp!!
    #     EXACT DEGREE MATCH!!
    #
    #   Now substitute phi_{H_ch} = phi_{I_ch_1} o [2^10] o bar(alpha1_ch)^{-1}
    #                             = phi_{I_ch_1} o alpha1_ch / n_ch! (Check: alpha1_ch * bar(alpha1_ch) = 2^10 * n_ch!)
    #   WAIT A SECOND! CHECK THAT 1-LINE FORMULA!!
    #     phi_{H_ch} o bar(alpha1_ch) = phi_{I_ch_1} o [2^10]
    #     Multiply on right by alpha1_ch (note bar(alpha1_ch) * alpha1_ch = 2^10 * n_ch!):
    #     phi_{H_ch} o [2^10 * n_ch] = phi_{I_ch_1} o [2^10] o alpha1_ch
    #     Cancel [2^10]:
    #       phi_{H_ch} o [n_ch] == phi_{I_ch_1} o alpha1_ch!!
    #   CHECK DEGREES:
    #     deg(phi_{H_ch} o [n_ch]) = 2^10 * n_ch^2
    #     deg(phi_{I_ch_1} o alpha1_ch) = n_ch * (2^10 * n_ch) = 2^10 * n_ch^2!!  EXACT!!
    #
    #   DO THE EXACT SAME THING FOR ALL THREE!!
    #     (1) phi_{I_sk}   o [n_sk]  = phi_{I_sk_1}  o alpha1_sk
    #     (2) phi_{H_ch}   o [n_ch]  = phi_{I_ch_1}  o alpha1_ch
    #     (3) phi_{H_aux0} o [n_aux] = phi_{I_aux_1} o alpha1_aux
    #
    #   NOW APPLY TO ANY P = phi_{I_sk}(Q) in X_pk (for Q in A_0):
    #     (A) phi_{I_resp}(phi_{I_sk}(Q)) = phi_{H_resp_0}(Q)
    #         Multiply Q by [2^{10-m} * n_ch]:
    #         phi_{I_resp}(phi_{I_sk}([2^{10-m} * n_ch] Q))
    #           = phi_{H_resp_0}([2^{10-m} * n_ch] Q)
    #           = phi_{H_ch}(bar(gamma_actual)([n_ch] Q))
    #           = phi_{I_ch_1}(alpha1_ch * bar(gamma_actual) (Q))!!
    #     (B) phi_{I_aux}(phi_{I_sk}(Q)) = phi_{H_aux0}(Q)
    #         Multiply Q by [n_aux]:
    #         phi_{I_aux}(phi_{I_sk}([n_aux] Q))
    #           = phi_{H_aux0}([n_aux] Q)
    #           = phi_{I_aux_1}(alpha1_aux (Q))!!
    #
    #   HOLD EVERYTHING!! LOOK AT (A) AND (B) WHEN Q = bar(alpha1_sk)(R) FOR R IN A_0[2^{e_ver+1}]!!
    #     First, let's check phi_{I_sk}(bar(alpha1_sk)(R)) = phi_{I_sk_1}([2^10] R) — oops, that kills 2^10 torsion!
    #     INSTEAD, DON'T substitute Q = bar(alpha1_sk)(R) — just evaluate on R = phi_{I_sk}(Q) for Q in A_0[2^{e_ver + 11}]?
    #     NO! Even better: we ONLY have 2^f torsion on A_0, and 2^{10} kills 10 bits if we go through I_sk!
    #     HOW DO WE AVOID LOSING 2^{10} TORSION?!
    #     Use: alpha1_sk * bar(alpha1_sk) = 2^{10} * n_sk, so I_sk_1 = I_sk * bar(alpha1_sk) / 2^{10} has ODD norm n_sk!
    #     So `Q = alpha1_sk(R) / 2^{10}` IS IN A_0 (wait: no, alpha1_sk is in I_sk so phi_{I_sk}(alpha1_sk(R)) = 0? No, bar(alpha1_sk) kills I_sk?
    #     CHECK: I_sk * bar(alpha1_sk) = 2^{10} * I_sk_1!
    #     So for ANY R in A_0[2^{e+1}], Q_pt = alpha1_ch * bar(gamma_actual) * alpha1_sk?
    #     WAIT A SECOND! Look at the PRODUCT:
    #       alpha1_ch * bar(gamma_actual) * alpha1_sk   AND   alpha1_aux * alpha1_sk!!
    #     BOTH ARE DIVISIBLE BY 2^{10} IN O_0!!
    #     CHECK THAT!!
    #       Since alpha1_sk in I_sk and gamma_actual in J = bar(I_sk) * H_ch / 2^m:
    #       bar(gamma_actual) in bar(H_ch) * I_sk / 2^m,
    #       AND alpha1_ch in H_ch => alpha1_ch * bar(gamma_actual) in H_ch * bar(H_ch) * I_sk / 2^m = 2^{10-m} * I_sk!!
    #       Wait: check bar(alpha1_sk) instead of alpha1_sk:
    #       I_sk * bar(alpha1_sk) = 2^{10} * I_sk_1 subset 2^{10} * O_0!!
    #       SO (alpha1_ch * bar(gamma_actual)) * bar(alpha1_sk) IS DIVISIBLE BY 2^{10 - m} * 2^{10} = 2^{20 - m} IN O_0!!
    #     AND FOR alpha1_aux * bar(alpha1_sk):
    #       alpha1_aux in H_aux_0 = I_sk * I_aux subset I_sk!
    #       So alpha1_aux * bar(alpha1_sk) in I_sk * bar(alpha1_sk) = 2^{10} * I_sk_1 subset 2^{10} * O_0!!
    #       SO alpha1_aux * bar(alpha1_sk) IS DIVISIBLE BY 2^{10} IN O_0!!
    #
    #   OH!! MY!! GOD!! CHECK THE EXACT QUOTIENTS IN O_0 RIGHT NOW!!
    alpha1_sk, n_sk = qres_sk["alpha1_K"], qres_sk["n1"]
    alpha1_ch, n_ch = qres_ch["alpha1_K"], qres_ch["n1"]
    alpha1_aux, n_aux = qres_aux["alpha1_K"], qres_aux["n1"]

    # mu_ch  = (alpha1_ch * bar(gamma_actual) * bar(alpha1_sk)) / 2^{20 - m}  in O_0!!
    num_ch = klpt.q_mul_2x(klpt.q_mul_2x(alpha1_ch, klpt.q_conj_2x(gamma_2x), p), klpt.q_conj_2x(alpha1_sk), p)
    div_ch = (1 << (20 - strip_m)) * den_J
    mu_ch = klpt.q_div_o5_exact_2x(num_ch, (div_ch, 0))
    assert mu_ch is not None and klpt.x2_to_o0(mu_ch) is not None, "mu_ch not in O_0!"

    # mu_aux = (alpha1_aux * bar(alpha1_sk)) / 2^{10}  in O_0!!
    num_aux = klpt.q_mul_2x(alpha1_aux, klpt.q_conj_2x(alpha1_sk), p)
    mu_aux = klpt.q_div_o5_exact_2x(num_aux, (1 << 10, 0))
    assert mu_aux is not None and klpt.x2_to_o0(mu_aux) is not None, "mu_aux not in O_0!"

    # CHECK EXACT NORMS OF mu_ch AND mu_aux!!
    # nrd(mu_ch)  = (2^10 * n_ch) * (2^{20-2m} * q_resp) * (2^10 * n_sk) / 2^{40-2m} = n_ch * n_sk * q_resp!
    # nrd(mu_aux) = (2^10 * q_aux * n_aux) * (2^10 * n_sk) / 2^{20}                  = n_aux * n_sk * q_aux!
    assert klpt.q_nrd_2x(mu_ch, p) == klpt.o5_mul(klpt.o5_mul(n_ch, n_sk), q_resp)
    assert klpt.q_nrd_2x(mu_aux, p) == klpt.o5_mul(klpt.o5_mul(n_aux, n_sk), q_aux)
    print("  MIRACLE VERIFIED!! mu_ch, mu_aux in O_0 with ZERO 2-torsion loss:")
    print(f"    nrd(mu_ch)  == n_ch * n_sk * q_resp  (EXACT!)")
    print(f"    nrd(mu_aux) == n_aux * n_sk * q_aux  (EXACT!)")

    # NOW! Check the exact kernel generators on A_0[2^{e_ver+1}]:
    # Substitute Q = bar(alpha1_sk)(R) / 2^{10} (so phi_{I_sk}(Q) = phi_{I_sk_1}(R)!!):
    #   (A) phi_{I_resp}(phi_{I_sk_1}(R)) = phi_{I_ch_1}( [n_ch^{-1}] * mu_ch(R) )
    #   (B) phi_{I_aux} (phi_{I_sk_1}(R)) = phi_{I_aux_1}( [n_aux^{-1}] * mu_aux(R) )
    # Wait: check signs / n_ch^{-1} vs n_aux^{-1} mod 2^{e_ver + 1}:
    mod_lift = 1 << (e_ver + 1)
    inv_n_ch = o5_inv_mod_2e(n_ch, mod_lift)
    inv_n_aux = o5_inv_mod_2e(n_aux, mod_lift)
    mu_ch_scaled = klpt.q_scale_o5_2x(inv_n_ch, mu_ch)
    mu_aux_scaled = klpt.q_scale_o5_2x(inv_n_aux, mu_aux)

    # Compute the 4 kernel preimages on A_0[2^{e_ver+1}] + 3 sum points for Mumford sign alignment!
    sh = surf.f - (e_ver + 1)
    U_pts = []
    V_pts = []
    for p_idx in range(4):
        u_pt = kani.act_o0_on_basis(mu_ch_scaled, p_idx)
        v_pt = kani.act_o0_on_basis(mu_aux_scaled, p_idx)
        if sh > 0:
            u_pt = (surf.mul(1 << sh, u_pt[0]), surf.mul(1 << sh, u_pt[1]))
            v_pt = (surf.mul(1 << sh, v_pt[0]), surf.mul(1 << sh, v_pt[1]))
        U_pts.append(u_pt)
        V_pts.append(v_pt)
    # Add 3 sum points (U0+U1, U0+U2, U0+U3) and (V0+V1, V0+V2, V0+V3) for exact Mumford sign alignment!
    for j in (1, 2, 3):
        U_pts.append((surf.add(U_pts[0][0], U_pts[j][0]), surf.add(U_pts[0][1], U_pts[j][1])))
        V_pts.append((surf.add(V_pts[0][0], V_pts[j][0]), surf.add(V_pts[0][1], V_pts[j][1])))

    # Evaluate H_ch and H_aux_0 via 4D-Kani pushing U_pts and V_pts!
    kres_ch = kani.evaluate_kani_4d(n_ch, qres_ch["theta_2x"], surf.f, U_pts)
    kres_aux = kani.evaluate_kani_4d(n_aux, qres_aux["theta_2x"], surf.f, V_pts)

    # Identify which factor of kres_ch is X_ch (via j1_ch) and which factor of kres_aux is X_aux!
    # Wait: in evaluate_kani_4d, BOTH A_1 and A_2 are pushed; remember in Kani:
    #   F(P, 0) = (phi_1(P), -psi_2(P)) where A_1 = cod(phi_1), A_2 = cod(psi_2)!
    #   Let's check j1 on kres_ch to be 100% sure we pick the phi_1 factor (same side on kres_aux too?
    #   WAIT: find_splitting_sp8 can swap (A_1, A_2) arbitrarily!
    #   How do we know which factor of kres_aux is A_1 = cod(phi_{I_aux_1}) vs A_2 = cod(phi_{I_aux_2})?
    #   CHECK THE WEIL PAIRING / NORM!
    #     On A_1 = cod(phi_1), e(phi_1(P), phi_1(Q)) = e(P, Q)^{n1}!
    #     On A_2 = cod(psi_2), e(psi_2(P), psi_2(Q)) = e(P, Q)^{n2} = e(P, Q)^{-n1}!
    #   WAIT A SECOND!! Remember: in Qlapoti, I_1 ~ I_2 ~ H_aux_0 so A_1 ~= A_2 (BOTH ARE X_aux!!)!
    #   WAIT A MINUTE!! IS A_1 ~= A_2 IN QLAPOTI?!
    #   YES!! I_1 = K * bar(b_1)/nu and I_2 = K * bar(b_2)/nu are BOTH equivalent to K, so A_1 ~= A_2 = X_aux!
    #   Wait: on A_1, the pushed map is phi_1 (degree n_1), and on A_2, the pushed map is -psi_2 (degree n_2 = 2^f - n_1 == -n_1 mod 2^f)!
    #   Because n_2 == -n_1 (mod 2^{e_ver+1}), pushing through A_2 gives the WRONG sign (-n_1 instead of +n_1) on the Weil pairing,
    #   so K1_vecs will ONLY be isotropic for the RIGHT factor (A_1 vs A_2)!!
    #   Let's check BOTH (c_idx, a_idx) in {0, 1} x {0, 1} and see which one is isotropic + splits to X_pk!!
    def lift_7_to_4_divisors(th_null, th_pts7):
        ros = k4.g2_theta_to_rosenhain(F, th_null)
        rjac, L_th2cf, L_cf2th = build_g2_theta_map_from_rosenhain(F, th_null, ros)
        def mat4_vec(M, v):
            return tuple(
                F.add(F.add(F.mul(M[r][0], v[0]), F.mul(M[r][1], v[1])),
                      F.add(F.mul(M[r][2], v[2]), F.mul(M[r][3], v[3])))
                for r in range(4)
            )
        def proj_eq4(u, v):
            idx = next((i for i in range(4) if not F.is_zero(u[i])), None)
            if idx is None or F.is_zero(v[idx]): return False
            return all(F.mul(u[j], v[idx]) == F.mul(v[j], u[idx]) for j in range(4))

        cf_pts = [mat4_vec(L_th2cf, tp) for tp in th_pts7]
        D0 = rjac.cf5_to_mumford(cf_pts[0])
        if D0 is None:
            return None  # curve is on quadratic twist (Frobenius +p); handle below!
        Ds = [D0]
        for j_idx, sum_cf in ((1, cf_pts[4]), (2, cf_pts[5]), (3, cf_pts[6])):
            Dj = rjac.cf5_to_mumford(cf_pts[j_idx])
            if Dj is None:
                return None
            if proj_eq4(rjac.mumford_to_cf5(rjac.add(D0, Dj)), sum_cf):
                Ds.append(Dj)
            elif proj_eq4(rjac.mumford_to_cf5(rjac.add(D0, rjac.neg(Dj))), sum_cf):
                Ds.append(rjac.neg(Dj))
            else:
                raise AssertionError(f"Sign consistency failed for D_{j_idx}!")
        return rjac, L_cf2th, Ds

    # Wait: what if X_ch or X_aux has Frobenius +p (so torsion lives on quadratic twist y^2 = delta * f5(x))?
    # Let's check! On Rosenhain y^2 = delta * f5(x), scaling y by sqrt(delta) in F_{p^4} just multiplies y1*y2 by delta,
    # leaving cf5_to_mumford identical except multiplying v1_sq by 1/delta! Let's support twist_delta cleanly!
    def lift_7_twist_safe(th_null, th_pts7):
        res = lift_7_to_4_divisors(th_null, th_pts7)
        if res is not None:
            return res
        # Use quadratic twist delta = kani.F4.delta: y^2 = delta * f5(x)
        # Map x -> x, y_tw -> y / sqrt(delta): g5_tw = delta * f5(x) -> wait: Cantor wants MONIC g5!
        # Substitute x' = delta * x: delta^5 * y^2 = delta^6 * f5(x) = x'^5 + delta*f4*x'^4 + ... (MONIC!)
        ros = k4.g2_theta_to_rosenhain(F, th_null)
        delta = kani.F4.delta
        # Easy! Just build twisted RosJac with u_scale = delta!
        lam, mu, nu = ros
        f5_orig = k4.poly_from_rosenhain(F, lam, mu, nu)
        # x' = delta * x => y'^2 = delta^5 * delta * f5(x'/delta) = x'^5 + delta*f4*x'^4 + delta^2*f3*x'^3 + delta^3*f2*x'^2 + delta^4*f1*x'
        # Here y' = delta^3 * y_tw = delta^3 * y / sqrt(delta), so y1*y2 = y1'*y2' / delta^5!
        d_pows = [F.one]
        for _ in range(6): d_pows.append(F.mul(d_pows[-1], delta))
        g5_tw = [F.mul(f5_orig[k], d_pows[5 - k]) for k in range(6)]
        # Build rjac with g5_tw and map cf5 <-> twisted Mumford!
        rjac_base, L_th2cf, L_cf2th = build_g2_theta_map_from_rosenhain(F, th_null, ros)
        class TwistedRosJac(type(rjac_base)):
            def __init__(self):
                self.F = F
                self.g5 = g5_tw
                self.id = ([F.one], [F.zero])
            def mumford_to_cf5(self, D):
                u, v = D
                deg = len(u) - 1
                if deg == 0: return (F.zero, F.zero, F.zero, F.one)
                if deg == 1:
                    x1 = F.div(F.neg(u[0]), delta)
                    return (F.zero, F.one, x1, F.sqr(x1))
                s_tw = F.neg(u[1]); p_tw = u[0]
                s = F.div(s_tw, delta); p_ = F.div(p_tw, d_pows[2])
                v0 = v[0] if len(v) > 0 else F.zero
                v1 = v[1] if len(v) > 1 else F.zero
                y1y2_tw = F.add(F.add(F.mul(F.sqr(v1), p_tw), F.mul(F.mul(v1, v0), s_tw)), F.sqr(v0))
                y1y2 = F.div(y1y2_tw, d_pows[5])
                p2 = F.sqr(p_)
                F0 = F.add(
                    F.add(F.mul(f5_orig[1], s), F.scale(F.mul(f5_orig[2], p_), 2)),
                    F.add(F.add(F.mul(f5_orig[3], F.mul(s, p_)), F.scale(F.mul(f5_orig[4], p2), 2)), F.mul(s, p2))
                )
                disc = F.sub(F.sqr(s), F.scale(p_, 4))
                return (disc, F.mul(s, disc), F.mul(p_, disc), F.sub(F0, F.scale(y1y2, 2)))
            def cf5_to_mumford(self, k):
                k1, k2, k3, k4_ = k
                if F.is_zero(k1) and F.is_zero(k2) and F.is_zero(k3): return self.id
                inv_k1 = F.inv(k1)
                s = F.mul(k2, inv_k1); p_ = F.mul(k3, inv_k1)
                s_tw = F.mul(s, delta); p_tw = F.mul(p_, d_pows[2])
                u_poly = [p_tw, F.neg(s_tw), F.one]
                p2 = F.sqr(p_)
                F0 = F.add(
                    F.add(F.mul(f5_orig[1], s), F.scale(F.mul(f5_orig[2], p_), 2)),
                    F.add(F.add(F.mul(f5_orig[3], F.mul(s, p_)), F.scale(F.mul(f5_orig[4], p2), 2)), F.mul(s, p2))
                )
                disc = F.sub(F.sqr(s), F.scale(p_, 4))
                y1y2 = F.mul(F.sub(F0, F.mul(disc, F.mul(k4_, inv_k1))), F.inv2)
                target_y1y2_tw = F.mul(y1y2, d_pows[5])
                rem = self._pdivmod(g5_tw, u_poly)[1]
                g0 = rem[0] if len(rem) > 0 else F.zero
                g1 = rem[1] if len(rem) > 1 else F.zero
                disc_tw = F.sub(F.sqr(s_tw), F.scale(p_tw, 4))
                numer = F.sub(F.scale(F.sub(target_y1y2_tw, g0), 2), F.mul(s_tw, g1))
                v1_sq = F.div(numer, F.neg(disc_tw))
                v1 = F.sqrt(v1_sq)
                if v1 is None: return None
                v0 = F.sqrt(g0) if F.is_zero(v1) else F.div(F.sub(g1, F.mul(s_tw, v1_sq)), F.scale(v1, 2))
                return (u_poly, self._trim([v0, v1]))

        tjac = TwistedRosJac()
        def mat4_vec(M, v):
            return tuple(
                F.add(F.add(F.mul(M[r][0], v[0]), F.mul(M[r][1], v[1])),
                      F.add(F.mul(M[r][2], v[2]), F.mul(M[r][3], v[3])))
                for r in range(4)
            )
        def proj_eq4(u, v):
            idx = next((i for i in range(4) if not F.is_zero(u[i])), None)
            if idx is None or F.is_zero(v[idx]): return False
            return all(F.mul(u[j], v[idx]) == F.mul(v[j], u[idx]) for j in range(4))
        cf_pts = [mat4_vec(L_th2cf, tp) for tp in th_pts7]
        D0 = tjac.cf5_to_mumford(cf_pts[0])
        assert D0 is not None, "Failed on BOTH untwisted and twisted Rosenhain model!"
        Ds = [D0]
        for j_idx, sum_cf in ((1, cf_pts[4]), (2, cf_pts[5]), (3, cf_pts[6])):
            Dj = tjac.cf5_to_mumford(cf_pts[j_idx])
            if proj_eq4(tjac.mumford_to_cf5(tjac.add(D0, Dj)), sum_cf):
                Ds.append(Dj)
            elif proj_eq4(tjac.mumford_to_cf5(tjac.add(D0, tjac.neg(Dj))), sum_cf):
                Ds.append(tjac.neg(Dj))
            else:
                raise AssertionError(f"Twisted sign consistency failed for D_{j_idx}!")
        return tjac, L_cf2th, Ds

    # Try combinations of (ch_side, aux_side) in {(A1, A1), (A1, A2), (A2, A1), (A2, A2)}:
    # Exactly the matching pair (phi_1, phi_1) or (psi_2, psi_2) has isotropic kernel AND splits to X_pk!
    ch_sides = [(kres_ch["th_A1"], kres_ch["pts_A1"]), (kres_ch["th_A2"], kres_ch["pts_A2"])]
    aux_sides = [(kres_aux["th_A1"], kres_aux["pts_A1"]), (kres_aux["th_A2"], kres_aux["pts_A2"])]
    found_ver = False
    for ci, (th_c, pts_c) in enumerate(ch_sides):
        rjac_c, L_c, Ds_c = lift_7_twist_safe(th_c, pts_c)
        for ai, (th_a, pts_a) in enumerate(aux_sides):
            rjac_a, L_a, Ds_a = lift_7_twist_safe(th_a, pts_a)
            K_lift_4 = [(Ds_c[r], Ds_a[r]) for r in range(4)]
            try:
                _, M_sp, n_van, th_C1, th_C2 = run_generic_4d_kani_product(
                    F, th_c, rjac_c, L_c, th_a, rjac_a, L_a, K_lift_4, e_ver
                )
            except AssertionError as exc:
                print(f"    (side ci={ci}, ai={ai}): skipped ({exc})")
                continue
            print(f"    (side ci={ci}, ai={ai}): n_vanish={n_van}")
            if M_sp is not None:
                j1_1 = k4.igusa_j1_from_poly(F, k4.poly_from_rosenhain(F, *k4.g2_theta_to_rosenhain(F, th_C1)))
                j1_2 = k4.igusa_j1_from_poly(F, k4.poly_from_rosenhain(F, *k4.g2_theta_to_rosenhain(F, th_C2)))
                match_pk = (j1_1 == j1_pk) or (j1_2 == j1_pk)
                print(f"    >>> SPLIT SUCCESS! j1_1==j1_pk: {j1_1==j1_pk}, j1_2==j1_pk: {j1_2==j1_pk} <<<")
                if match_pk:
                    found_ver = True
                    break
        if found_ver:
            break
    assert found_ver, "4D-Kani verification diamond FAILED to recover X_pk!"
    print("  >>> TOY HUMBERTSIGN-2D 4D-KANI VERIFICATION DIAMOND 100% PASSED!! <<<")


def test_p151_short_resp_stats():
    print("\n=== Test 2: Short Response Ideal & Prime q_aux on P151_C5 ===")
    p = k4.P151_C5
    rng = random.Random(20261212)
    surf = e2.E0Surface(p)
    I_sk = e2.random_glue_2power_ideal(144, p, surf, rng)
    H_com_ch = e2.random_glue_2power_ideal(144, p, surf, rng)
    O_pk = sk_mod.right_order_of_o0_ideal(I_sk, (1 << 144, 0), p)
    lat_J = sk_mod.lat_mul(sk_mod.lat_conj((I_sk, 1)), (H_com_ch, 1), p)
    norm_J = (1 << 288, 0)
    while sk_mod.lat_subset(lat_J, sk_mod.lat_scale_int(2, O_pk)):
        lat_J = sk_mod.lat_normalize(lat_J[0], lat_J[1] * 2)
        norm_J = klpt.o5_div_exact(norm_J, (4, 0))
    for e_try in (80, 84, 88, 92):
        t0 = time.perf_counter()
        res = find_short_resp_and_aux_prime(lat_J, norm_J, e_try, p)
        if res is not None:
            smax, _ = o5_sigma_max(res["q_resp"])
            print(f"  e={e_try}: FOUND! q_resp bits~{math.log2(smax):.1f}, "
                  f"q_aux_rat bits={res['q_aux_rat'].bit_length()}, n_cands={res['n_cands']}, "
                  f"LLL+search={(time.perf_counter()-t0)*1000:.1f} ms")
            t1 = time.perf_counter()
            make_left_ideal_of_prime_norm_in_order(O_pk, res["q_aux"], res["q_aux_rat"], p, rng)
            print(f"    Built left O_pk-ideal I_aux in {(time.perf_counter()-t1)*1000:.1f} ms!")
            break
        else:
            print(f"  e={e_try}: no prime q_aux found ({(time.perf_counter()-t0)*1000:.1f} ms)")


if __name__ == "__main__":
    test_toy_kani_ver_diamond()
    test_p151_short_resp_stats()
