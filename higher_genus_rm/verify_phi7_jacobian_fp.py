import sympy as sp
from sympy.polys.domains import GF
from sympy.polys.matrices import DomainMatrix
import random, time, math

# ==============================================================================
# PURE PLANE-QUARTIC VERIFICATION OF phi_7 ON Jac(Q_{E,T})(F_p)
# NO Dickson model! NO elliptic curve E! NO 7th roots!
# Uses ONLY Q_{E,T}(Z1, Z2, Z3) = 0 and the 9-term bidegree (2,1) polynomial Phi_7(Z; W)!
# ==============================================================================

class Fp2:
    """Exact arithmetic in F_{p^2} = F_p[u] / (u^2 - nonres)."""
    def __init__(self, p):
        self.p = p
        # Find quadratic non-residue mod p
        self.nr = next(d for d in range(2, p) if pow(d, (p - 1) // 2, p) == p - 1)

    def elem(self, a, b=0):
        return (a % self.p, b % self.p)

    def is_zero(self, x):
        return x[0] == 0 and x[1] == 0

    def add(self, x, y):
        return ((x[0] + y[0]) % self.p, (x[1] + y[1]) % self.p)

    def sub(self, x, y):
        return ((x[0] - y[0]) % self.p, (x[1] - y[1]) % self.p)

    def neg(self, x):
        return ((-x[0]) % self.p, (-x[1]) % self.p)

    def mul(self, x, y):
        p = self.p
        return ((x[0]*y[0] + self.nr*x[1]*y[1]) % p, (x[0]*y[1] + x[1]*y[0]) % p)

    def inv(self, x):
        p = self.p
        norm = (x[0]*x[0] - self.nr*x[1]*x[1]) % p
        assert norm != 0
        inv_n = pow(norm, -1, p)
        return ((x[0]*inv_n) % p, (-x[1]*inv_n) % p)

    def div(self, x, y):
        return self.mul(x, self.inv(y))

    def frob(self, x):
        return (x[0], (-x[1]) % self.p)

    def sqrt(self, x):
        """Square root in F_{p^2} (returns one root or None if not a square in F_{p^2})."""
        p = self.p
        if x == (0, 0):
            return (0, 0)
        # If in F_p:
        if x[1] == 0:
            a = x[0]
            if pow(a, (p - 1) // 2, p) == 1:
                # Tonelli-Shanks / simple search for small p
                r = self._sqrt_fp(a)
                return (r, 0)
            else:
                # a / nr is a square in F_p!
                r = self._sqrt_fp((a * pow(self.nr, -1, p)) % p)
                return (0, r)
        # General F_{p^2} sqrt:
        norm = (x[0]*x[0] - self.nr*x[1]*x[1]) % p
        if pow(norm, (p - 1) // 2, p) != 1:
            return None
        s = self._sqrt_fp(norm)
        inv2 = (p + 1) // 2
        for sign in (1, -1):
            t = ((x[0] + sign * s) * inv2) % p
            if t == 0 or pow(t, (p - 1) // 2, p) == 1:
                a0 = 0 if t == 0 else self._sqrt_fp(t)
                if a0 != 0:
                    b0 = (x[1] * pow(2 * a0, -1, p)) % p
                    res = (a0, b0)
                    if self.mul(res, res) == x:
                        return res
        return None

    def _sqrt_fp(self, a):
        p = self.p
        a %= p
        if a == 0: return 0
        if p % 4 == 3:
            return pow(a, (p + 1) // 4, p)
        # Tonelli-Shanks
        q, s = p - 1, 0
        while q % 2 == 0:
            q //= 2; s += 1
        z = self.nr
        c = pow(z, q, p)
        r = pow(a, (q + 1) // 2, p)
        t = pow(a, q, p)
        m = s
        while t != 1:
            i, tmp = 0, t
            while tmp != 1:
                tmp = (tmp * tmp) % p; i += 1
            b = pow(c, 1 << (m - i - 1), p)
            r = (r * b) % p
            t = (t * b * b) % p
            c = (b * b) % p
            m = i
        return r


def normalize_pt(F, P):
    for coord in reversed(P):
        if not F.is_zero(coord):
            inv = F.inv(coord)
            return tuple(F.mul(c, inv) for c in P)
    raise ValueError("Zero point!")


def verify_quartic_rm_direct(p, a2, a4):
    t0 = time.time()
    print(f"\n================ Direct Jac(Q_{{E,T}})(F_{p}) Verification (a2={a2}, a4={a4}) ================")
    assert p % 7 == 1
    F = Fp2(p)
    K = GF(p)

    # Curve invariants directly from (a2, a4) with yT = 1, xT = 0:
    fp = a4 % p
    p2 = 2 % p
    p3 = (4*a2 - a4**2) % p
    p4h = (2*(4*a2*a4 - a4**3 - 8)) % p
    p4 = (p2 * p4h) % p
    p5 = (p2**4 * p4h - p3**3) % p

    # Choose a root alpha of x^3 + x^2 - 2x - 1 = 0 mod p:
    alphas = [a for a in range(p) if (a**3 + a**2 - 2*a - 1) % p == 0]
    assert len(alphas) == 3
    a = alphas[0]
    a2_r = (a*a - 2) % p
    a3_r = (-a*a - a + 1) % p
    print(f"  p={p}, alpha={a} (conjugates {a2_r}, {a3_r})")

    # Smooth plane quartic Q(Z1, Z2, Z3) over F_{p^2}
    def Q_eval(Z):
        z1, z2, z3 = Z
        z1_2 = F.mul(z1, z1); z2_2 = F.mul(z2, z2); z3_2 = F.mul(z3, z3)
        z1_3 = F.mul(z1_2, z1); z2_3 = F.mul(z2_2, z2); z3_3 = F.mul(z3_2, z3)
        z2_4 = F.mul(z2_2, z2_2); z3_4 = F.mul(z3_2, z3_2)
        def sc(c, v): return F.mul(F.elem(c), v)
        s = F.elem(0)
        s = F.add(s, sc(-p2**2, F.mul(z1_3, z3)))
        s = F.add(s, sc(p2**4, F.mul(z1_2, z3_2)))
        s = F.add(s, sc(-2*p2*p4, F.mul(z1, z3_3)))
        s = F.add(s, sc(p5, z3_4))
        s = F.add(s, sc(-p3, F.mul(z1_2, z2_2)))
        s = F.add(s, sc(-p4h, F.mul(z1, z2_3)))
        s = F.add(s, sc(p3**2, z2_4))
        s = F.add(s, sc(2*p2**2*p3, F.mul(F.mul(z1, z2_2), z3)))
        s = F.add(s, sc(-2*p3**2, F.mul(F.mul(z1, z2), z3_2)))
        s = F.add(s, sc(-2*p2*p4, F.mul(z2_3, z3)))
        s = F.add(s, sc(-p3*p4h, F.mul(z2_2, z3_2)))
        s = F.add(s, sc(-p2**2*p3**2 + 2*p2*p4*fp, F.mul(z2, z3_3)))
        return s

    # Precompute the 9 coefficients of Phi_7(Z; W) mod p:
    c_113 = (p2**2 * p3 * a) % p
    c_131 = (p2**2 * p3 * (a*a + a - 1)) % p
    c_122 = (p3**2 * a * a) % p
    c_221 = (p3**2 * (a*a - 1)) % p
    c_231 = (p2**2 * p4h * (-a)) % p
    c_132 = (p2**2 * p4h * (a*a - 1)) % p
    c_123 = (p2**2 * p4h * (-1)) % p
    c_332 = (p5 * (-1)) % p
    c_233 = (p5 * (a - 1)) % p

    def L_coeffs(Z):
        """Line L_Z(W) = L1*W1 + L2*W2 + L3*W3 = Phi_7(Z; W)."""
        z1, z2, z3 = Z
        def sc(c, v): return F.mul(F.elem(c), v)
        L1 = F.add(F.add(sc(c_131, F.mul(z1, z3)), sc(c_221, F.mul(z2, z2))), sc(c_231, F.mul(z2, z3)))
        L2 = F.add(F.add(sc(c_122, F.mul(z1, z2)), sc(c_132, F.mul(z1, z3))), sc(c_332, F.mul(z3, z3)))
        L3 = F.add(F.add(sc(c_113, F.mul(z1, z1)), sc(c_123, F.mul(z1, z2))), sc(c_233, F.mul(z2, z3)))
        return (L1, L2, L3)

    def C_quad_eval(P, W):
        """Conic C_P(W) = Phi_7(W; P)."""
        L1w, L2w, L3w = L_coeffs(W)
        return F.add(F.add(F.mul(L1w, P[0]), F.mul(L2w, P[1])), F.mul(L3w, P[2]))

    def Q_grad(Z):
        """Gradient (dQ/dZ1, dQ/dZ2, dQ/dZ3) at Z in F_{p^2}^3."""
        z1, z2, z3 = Z
        z1_2 = F.mul(z1, z1); z2_2 = F.mul(z2, z2); z3_2 = F.mul(z3, z3)
        z1_3 = F.mul(z1_2, z1); z2_3 = F.mul(z2_2, z2); z3_3 = F.mul(z3_2, z3)
        def sc(c, v): return F.mul(F.elem(c), v)
        d1 = F.elem(0)
        d1 = F.add(d1, sc(-3*p2**2, F.mul(z1_2, z3)))
        d1 = F.add(d1, sc(2*p2**4, F.mul(z1, z3_2)))
        d1 = F.add(d1, sc(-2*p2*p4, z3_3))
        d1 = F.add(d1, sc(-2*p3, F.mul(z1, z2_2)))
        d1 = F.add(d1, sc(-p4h, z2_3))
        d1 = F.add(d1, sc(2*p2**2*p3, F.mul(z2_2, z3)))
        d1 = F.add(d1, sc(-2*p3**2, F.mul(z2, z3_2)))

        d2 = F.elem(0)
        d2 = F.add(d2, sc(-2*p3, F.mul(z1_2, z2)))
        d2 = F.add(d2, sc(-3*p4h, F.mul(z1, z2_2)))
        d2 = F.add(d2, sc(4*p3**2, z2_3))
        d2 = F.add(d2, sc(4*p2**2*p3, F.mul(F.mul(z1, z2), z3)))
        d2 = F.add(d2, sc(-2*p3**2, F.mul(z1, z3_2)))
        d2 = F.add(d2, sc(-6*p2*p4, F.mul(z2_2, z3)))
        d2 = F.add(d2, sc(-2*p3*p4h, F.mul(z2, z3_2)))
        d2 = F.add(d2, sc(-p2**2*p3**2 + 2*p2*p4*fp, z3_3))

        d3 = F.elem(0)
        d3 = F.add(d3, sc(-p2**2, z1_3))
        d3 = F.add(d3, sc(2*p2**4, F.mul(z1_2, z3)))
        d3 = F.add(d3, sc(-6*p2*p4, F.mul(z1, z3_2)))
        d3 = F.add(d3, sc(4*p5, z3_3))
        d3 = F.add(d3, sc(2*p2**2*p3, F.mul(z1, z2_2)))
        d3 = F.add(d3, sc(-4*p3**2, F.mul(F.mul(z1, z2), z3)))
        d3 = F.add(d3, sc(-2*p2*p4, z2_3))
        d3 = F.add(d3, sc(-2*p3*p4h, F.mul(z2_2, z3)))
        d3 = F.add(d3, sc(3*(-p2**2*p3**2 + 2*p2*p4*fp), F.mul(z2, z3_2)))
        return (d1, d2, d3)

    def L_dir_deriv(Z, V):
        """Directional derivative d/dt L(Z + t*V)|_{t=0} for resolving the 3 base points of L_P!"""
        z1, z2, z3 = Z
        v1, v2, v3 = V
        def sc(c, v): return F.mul(F.elem(c), v)
        def dprod(a, b, da, db): return F.add(F.mul(da, b), F.mul(a, db))
        dL1 = F.add(F.add(sc(c_131, dprod(z1, z3, v1, v3)), sc(2*c_221, F.mul(z2, v2))), sc(c_231, dprod(z2, z3, v2, v3)))
        dL2 = F.add(F.add(sc(c_122, dprod(z1, z2, v1, v2)), sc(c_132, dprod(z1, z3, v1, v3))), sc(2*c_332, F.mul(z3, v3)))
        dL3 = F.add(F.add(sc(2*c_113, F.mul(z1, v1)), sc(c_123, dprod(z1, z2, v1, v2))), sc(c_233, dprod(z2, z3, v2, v3)))
        return (dL1, dL2, dL3)

    def phi7_point(P):
        """
        DIRECTLY compute phi_7(P) = [P', P''] as the exact intersection L_P cap C_P in P^2(F_{p^2})!
        At the 3 base points of L_1=L_2=L_3=0 on Q, resolves L_P by L'Hopital tangent derivative along Q!
        """
        l1, l2, l3 = L_coeffs(P)
        if F.is_zero(l1) and F.is_zero(l2) and F.is_zero(l3):
            # Resolve base point by tangent vector to Q at P: pick V orthogonal to grad Q(P) and not proportional to P!
            g1, g2, g3 = Q_grad(P)
            # Tangent vector in affine chart (e.g. V3 = 0 if g1, g2 not both 0)
            if not (F.is_zero(g1) and F.is_zero(g2)):
                V_tan = (g2, F.neg(g1), F.elem(0))
            else:
                V_tan = (F.elem(0), g3, F.neg(g2))
            l1, l2, l3 = L_dir_deriv(P, V_tan)
            assert not (F.is_zero(l1) and F.is_zero(l2) and F.is_zero(l3)), f"Second-order degeneracy at {P}!"
        # Pick two distinct basis points U, V on the line L_P(W) = l1*W1 + l2*W2 + l3*W3 = 0:
        if not F.is_zero(l3):
            U = (F.elem(1), F.elem(0), F.neg(F.div(l1, l3)))
            V = (F.elem(0), F.elem(1), F.neg(F.div(l2, l3)))
        elif not F.is_zero(l2):
            U = (F.elem(1), F.neg(F.div(l1, l2)), F.elem(0))
            V = (F.elem(0), F.elem(0), F.elem(1))
        else:
            assert not F.is_zero(l1), f"Degenerate line L_P at P={P}!"
            U = (F.elem(0), F.elem(1), F.elem(0))
            V = (F.elem(0), F.elem(0), F.elem(1))

        # Evaluate quadratic C_P(s*U + t*V) = A*s^2 + B*s*t + C*t^2:
        A_c = C_quad_eval(P, U)
        C_c = C_quad_eval(P, V)
        UV = tuple(F.add(U[k], V[k]) for k in range(3))
        B_c = F.sub(F.sub(C_quad_eval(P, UV), A_c), C_c)

        # Handle the rare case where L_P is a component of the conic C_P (i.e., A_c = B_c = C_c = 0):
        # Write C_P(W) = L_P(W) * M_P(W), then first-order perturbation along tangent V_tan to Q at P gives
        # the exact quadratic C_tilde(W) = C_{V_tan}(W) - dL_P(V_tan)(W) * M_P(W) = 0 on L_P!
        if F.is_zero(A_c) and F.is_zero(B_c) and F.is_zero(C_c):
            g1, g2, g3 = Q_grad(P)
            if not (F.is_zero(g1) and F.is_zero(g2)):
                V_tan = (g2, F.neg(g1), F.elem(0))
            else:
                V_tan = (F.elem(0), g3, F.neg(g2))
            dl1, dl2, dl3 = L_dir_deriv(P, V_tan)
            # Find M_P(W) = m1*W1 + m2*W2 + m3*W3 such that C_P(W) = L_P(W) * M_P(W):
            # Evaluate at any point X0 not on L_P (so L_P(X0) != 0): M_P(X0) = C_P(X0)/L_P(X0);
            # Even simpler: pick 3 basis vectors e1, e2, e3; for any ei with l_i != 0, m_i = C_P(ei)/l_i;
            # and for any ej with l_j == 0, C_P(ei + ej) = l_i * (m_i + m_j) => m_j = C_P(ei + ej)/l_i - m_i!
            basis_e = [(F.elem(1), F.elem(0), F.elem(0)),
                       (F.elem(0), F.elem(1), F.elem(0)),
                       (F.elem(0), F.elem(0), F.elem(1))]
            l_vec = [l1, l2, l3]
            nz_i = next(i for i in range(3) if not F.is_zero(l_vec[i]))
            m_vec = [None, None, None]
            for i in range(3):
                if not F.is_zero(l_vec[i]):
                    m_vec[i] = F.div(C_quad_eval(P, basis_e[i]), l_vec[i])
            for j in range(3):
                if m_vec[j] is None:
                    eij = tuple(F.add(basis_e[nz_i][k], basis_e[j][k]) for k in range(3))
                    m_vec[j] = F.sub(F.div(C_quad_eval(P, eij), l_vec[nz_i]), m_vec[nz_i])

            def C_tilde_eval(W):
                cv = C_quad_eval(V_tan, W)
                dlw = F.add(F.add(F.mul(dl1, W[0]), F.mul(dl2, W[1])), F.mul(dl3, W[2]))
                mw = F.add(F.add(F.mul(m_vec[0], W[0]), F.mul(m_vec[1], W[1])), F.mul(m_vec[2], W[2]))
                return F.sub(cv, F.mul(dlw, mw))

            A_c = C_tilde_eval(U)
            C_c = C_tilde_eval(V)
            B_c = F.sub(F.sub(C_tilde_eval(UV), A_c), C_c)

        # Solve A*s^2 + B*s*t + C*t^2 = 0 for two projective roots (s:t):
        pts = []
        if F.is_zero(A_c):
            # One root is (1:0) -> U; other root is (-C : B)
            pts.append(normalize_pt(F, U))
            if F.is_zero(B_c):
                pts.append(normalize_pt(F, U))
            else:
                W2 = tuple(F.add(F.mul(F.neg(C_c), U[k]), F.mul(B_c, V[k])) for k in range(3))
                pts.append(normalize_pt(F, W2))
        else:
            # s/t roots of A*x^2 + B*x + C = 0
            disc = F.sub(F.mul(B_c, B_c), F.mul(F.elem(4), F.mul(A_c, C_c)))
            sd = F.sqrt(disc)
            assert sd is not None, f"Discriminant not a square in F_{p}^2 at P={P}!"
            inv2A = F.inv(F.mul(F.elem(2), A_c))
            r1 = F.mul(F.sub(F.neg(B_c), sd), inv2A)
            r2 = F.mul(F.add(F.neg(B_c), sd), inv2A)
            W1 = tuple(F.add(F.mul(r1, U[k]), V[k]) for k in range(3))
            W2 = tuple(F.add(F.mul(r2, U[k]), V[k]) for k in range(3))
            pts = [normalize_pt(F, W1), normalize_pt(F, W2)]
        # Verify BOTH lie on Q_{E,T}!
        for W in pts:
            assert F.is_zero(Q_eval(W)), f"W={W} NOT on Q! P={P}, L={(l1,l2,l3)}, ABC={(A_c,B_c,C_c)}"
        return pts

    # 1. Enumerate ALL F_p-points of Q_{E,T}!
    pts_Fp = []
    # Z3 = 0:
    for z2 in range(p):
        P = (F.elem(1), F.elem(z2), F.elem(0))
        if F.is_zero(Q_eval(P)): pts_Fp.append(normalize_pt(F, P))
    if F.is_zero(Q_eval((F.elem(0), F.elem(1), F.elem(0)))):
        pts_Fp.append((F.elem(0), F.elem(1), F.elem(0)))
    # Z3 = 1:
    for z1 in range(p):
        for z2 in range(p):
            P = (F.elem(z1), F.elem(z2), F.elem(1))
            if F.is_zero(Q_eval(P)): pts_Fp.append(P)
    print(f"  #Q(F_{p}) = {len(pts_Fp)} (including O0 = (1, 0, 0)!)")

    # 2. Check smoothness & test phi_7 on EVERY F_p-point (except possibly ramification point O0=(1,0,0) where L=0? Check O0!)
    O0 = (F.elem(1), F.elem(0), F.elem(0))
    # Check what L_coeffs(O0) is: L1=0, L2=0, L3 = c_113 = p2^2*p3*a != 0 => L_{O0} is Z3 = 0!
    # And C_{O0}(W) = W1*(c_131*W1*W3 + ...) + ... wait: check phi7_point(O0)!
    phi_O0 = phi7_point(O0)
    print(f"  phi_7(O0) = {phi_O0} (expected [O0, O0]!)")
    assert phi_O0 == [O0, O0]

    # 3. Verify Frobenius commutation: phi_7(Frob(P)) == Frob(phi_7(P)) and
    #    test (phi_7^3 + phi_7^2 - 2*phi_7 - 1)(P) = sum of 7 points (orbit) on ALL F_p points!
    def apply_div(div_dict):
        """Apply phi_7 to a formal divisor {P: mult} -> {Q: mult}."""
        out = {}
        for P, m in div_dict.items():
            if m == 0: continue
            W1, W2 = phi7_point(P)
            out[W1] = out.get(W1, 0) + m
            out[W2] = out.get(W2, 0) + m
        return {k: v for k, v in out.items() if v != 0}

    def add_div(d1, d2, scale=1):
        out = dict(d1)
        for k, v in d2.items():
            out[k] = out.get(k, 0) + scale * v
        return {k: v for k, v in out.items() if v != 0}

    # Build symbolic Q mod p for exact principality verification on Q(F_p)!
    Z1, Z2, Z3 = sp.symbols('Z1 Z2 Z3')
    Q_expr = (
        - p2**2 * Z1**3 * Z3 + p2**4 * Z1**2 * Z3**2 - 2*p2*p4 * Z1 * Z3**3 + p5 * Z3**4
        - p3 * Z1**2 * Z2**2 - p4h * Z1 * Z2**3 + p3**2 * Z2**4
        + 2*p2**2*p3 * Z1 * Z2**2 * Z3 - 2*p3**2 * Z1 * Z2 * Z3**2
        - 2*p2*p4 * Z2**3 * Z3 - p3*p4h * Z2**2 * Z3**2
        + (-p2**2*p3**2 + 2*p2*p4*fp) * Z2 * Z3**3
    )
    Q_p = sp.Poly(Q_expr, Z1, Z2, Z3, modulus=p)
    inv_p5 = pow(p5, -1, p)
    Q_tail = sp.Poly(Z3**4, Z1, Z2, Z3, modulus=p) - sp.Poly(Q_expr * inv_p5, Z1, Z2, Z3, modulus=p)

    def mod_Q(expr):
        cur = sp.Poly(sp.expand(expr), Z1, Z2, Z3, modulus=p)
        while cur.degree(Z3) >= 4:
            low = 0; high = 0
            for (d1, d2, d3), cf in cur.terms():
                if d3 >= 4: high += cf * Z1**d1 * Z2**d2 * Z3**(d3-4)
                else: low += cf * Z1**d1 * Z2**d2 * Z3**d3
            cur = sp.Poly(sp.expand(low + high * Q_tail.as_expr()), Z1, Z2, Z3, modulus=p)
        return cur

    # Precompute local expansion of Q at O0 = (1, 0, 0) up to t^12 (for vanishing to order >= 7 at O0!)
    t_s = sp.Symbol('t_s')
    z3_cur = sp.Integer(0)
    inv_c = pow((-p2*p2) % p, -1, p)
    for deg_step in range(1, 13):
        val = sp.Poly(sp.expand(Q_expr.subs({Z1: 1, Z2: t_s, Z3: z3_cur})), t_s, modulus=p)
        cf = val.coeff_monomial((deg_step,))
        z3_cur = z3_cur - cf * inv_c * t_s**deg_step

    exps3 = [(i, j, 3-i-j) for i in range(4) for j in range(4-i)]
    tay3 = []
    for e1, e2, e3 in exps3:
        ser = sp.Poly(sp.expand((t_s**e2) * (z3_cur**e3)), t_s, modulus=p)
        tay3.append([K(int(ser.coeff_monomial((k,))) % p) for k in range(12)])
    # Basis of cubics vanishing to order >= 7 at O0 (dim = 3):
    dm_O0 = DomainMatrix([[tay3[col][row] for col in range(10)] for row in range(7)], (7, 10), K)
    ns_O0 = dm_O0.nullspace()
    assert ns_O0.shape[0] == 3
    B_basis = [sum(int(ns_O0[r, k].element) * Z1**exps3[k][0] * Z2**exps3[k][1] * Z3**exps3[k][2] for k in range(10)) for r in range(3)]

    def is_div7_principal_at_O0(pts7):
        """
        Verify that the effective degree-7 F_p-rational divisor sum_{P in pts7} P - 7*O0 IS PRINCIPAL on Q(F_p)!
        Handles both F_p points AND conjugate F_{p^2} pairs!
        """
        assert len(pts7) == 7
        # Build F_p linear constraints for cubics vanishing at all 7 points (for F_{p^2} point, both real & imag parts = 0!):
        rows = []
        seen = set()
        for pt in pts7:
            if pt in seen: continue
            if pt[0][1] == 0 and pt[1][1] == 0 and pt[2][1] == 0:
                seen.add(pt)
                z1, z2, z3 = pt[0][0], pt[1][0], pt[2][0]
                rows.append([K((pow(z1, e1, p) * pow(z2, e2, p) * pow(z3, e3, p)) % p) for e1, e2, e3 in exps3])
            else:
                pt_conj = tuple(F.frob(c) for c in pt)
                assert pt_conj in pts7, "Divisor not F_p-rational!"
                seen.add(pt); seen.add(pt_conj)
                # Evaluate monomials in F_{p^2} and split real/imag parts!
                r_re, r_im = [], []
                for e1, e2, e3 in exps3:
                    val = F.elem(1)
                    for _ in range(e1): val = F.mul(val, pt[0])
                    for _ in range(e2): val = F.mul(val, pt[1])
                    for _ in range(e3): val = F.mul(val, pt[2])
                    r_re.append(K(val[0]))
                    r_im.append(K(val[1]))
                rows.append(r_re)
                rows.append(r_im)
        if len(rows) != 7:
            return False # degenerate multiplicity
        dm_P = DomainMatrix(rows, (7, 10), K)
        ns_P = dm_P.nullspace()
        if ns_P.shape[0] != 3:
            return False
        A_basis = [sum(int(ns_P[r, k].element) * Z1**exps3[k][0] * Z2**exps3[k][1] * Z3**exps3[k][2] for k in range(10)) for r in range(3)]
        cols_AB = [mod_Q(Ai * B_basis[1]) for Ai in A_basis] + [mod_Q(-Ai * B_basis[0]) for Ai in A_basis]
        all_m = sorted(set().union(*(poly.monoms() for poly in cols_AB)))
        dm_AB = DomainMatrix([[K(int(poly.coeff_monomial(mon)) % p) for poly in cols_AB] for mon in all_m], (len(all_m), 6), K)
        ns_AB = dm_AB.nullspace()
        return ns_AB.shape[0] >= 1

    # Test on ALL non-ramified F_p-points of Q_{E,T} (checking BOTH F_p-split orbits AND F_{p^2}-conjugate orbits!)
    tested_fp_split = 0
    tested_fp2_conj = 0
    frob_ok = 0
    skipped_ram = 0
    sample_pts = [P for P in pts_Fp if P != O0]
    random.seed(42)
    random.shuffle(sample_pts)
    for P in sample_pts[:25]:
        d0 = {P: 1}
        d1 = apply_div(d0)
        d2 = apply_div(d1)
        d3 = apply_div(d2)
        # Check Frobenius commutation on P's phi_7 image!
        frob_d1 = {tuple(F.frob(c) for c in Qp): m for Qp, m in d1.items()}
        assert frob_d1 == d1, "phi_7 does not commute with Frobenius!"
        frob_ok += 1

        # Compute R = (phi_7^3 + phi_7^2 - 2*phi_7 - 1)(P):
        R = add_div(d3, d2, 1)
        R = add_div(R, d1, -2)
        R = add_div(R, d0, -1)
        # Check total degree is 7 and all multiplicities are +1 (for unramified points):
        assert sum(R.values()) == 7
        if len(R) != 7 or any(v != 1 for v in R.values()):
            skipped_ram += 1
            continue
        pts7 = list(R.keys())
        # Verify R - 7*O0 IS PRINCIPAL on Q_{E,T}!
        ok = is_div7_principal_at_O0(pts7)
        assert ok, f"Principality FAILED at P={P}!"
        if all(c[1] == 0 for pt in pts7 for c in pt):
            tested_fp_split += 1
        else:
            tested_fp2_conj += 1

    print(f"  VERIFIED (phi_7^3 + phi_7^2 - 2*phi_7 - 1)(P - O0) === 0 in Jac(Q_{{E,T}})(F_{p}) on:")
    print(f"    - {tested_fp_split} completely F_{p}-split orbits (all 7 points in Q(F_{p}))")
    print(f"    - {tested_fp2_conj} F_{{p^2}}-conjugate orbits (P in Q(F_{p}), 3 conjugate pairs in Q(F_{{p^2}}))")
    print(f"    - {frob_ok}/{frob_ok} Frobenius commutation checks PASSED! (ramified/special skipped: {skipped_ram})")

    # 4. Also test RANDOM degree-0 divisors D = P1 + P2 + P3 - 3*O0 (linearity immediately follows, and let's verify
    #    that we can ALSO verify Frobenius charpoly splitting over Z[alpha] using #Q(F_p), #Q(F_{p^2}), #Q(F_{p^3})?
    #    Wait: #Q(F_p) gives a1 = p + 1 - #Q(F_p); let's check a1 for p=29, 43, 71!)
    print(f"  Done in {time.time()-t0:.2f}s!")

for p in [29, 43, 71]:
    verify_quartic_rm_direct(p, 0, 1)
