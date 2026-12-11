import mpmath as mp
import sympy as sp
from fractions import Fraction

mp.mp.dps = 80

# Given a quartic CM field K = Q(eta) with eta^2 = -(u + v*sqrt(5))/2 (or -(A + B*sqrt(5))/2)
# Let's construct O_K, its inverse different, check principal polarizations xi with xi*O_K = D_K^{-1},
# build symplectic basis, compute Omega, theta constants, Rosenhain, Clebsch, and exact (t, s), (a, b) on H_5!

def analyze_cm_field(name, A_int, B_int):
    """
    K = Q(eta), eta^4 + A_int * eta^2 + B_int = 0.
    Disc of quadratic in eta^2: A_int^2 - 4*B_int = 5 * c^2.
    So eta^2 = (-A_int +/- c*sqrt(5)) / 2.
    """
    disc_q = A_int*A_int - 4*B_int
    assert disc_q > 0 and disc_q % 5 == 0
    c = int(round((disc_q // 5)**0.5))
    assert 5*c*c == disc_q
    print(f"\n================ {name}: x^4 + {A_int}x^2 + {B_int} (c={c}, B={B_int}) ================")

    # Embeddings phi1, phi2:
    sq5 = mp.sqrt(5)
    # eta1^2 = (-A_int + c*sq5)/2 < 0, eta2^2 = (-A_int - c*sq5)/2 < 0
    # Wait: for K = Q(eta), K^+ = Q(sqrt(5)) with w = (1+sqrt(5))/2.
    # Let's find an integral basis of O_K!
    # We know O_{K^+} = Z[w] where w = (1+sqrt(5))/2.
    # Since eta^2 = (-A_int + c*sqrt(5))/2 = (-A_int - c)/2 + c*w (check parity: A_int and c have same parity since A_int^2 - 5c^2 = 4B_int!)
    assert (A_int - c) % 2 == 0
    # Check if O_K = Z[w, eta] or Z[w, (1+eta)/2] or Z[w, (w+eta)/2]!
    # Test all half-shifts (r + s*w + eta)/2 to see if its minpoly over O_{K^+} is integral!
    # Minpoly of (alpha + eta)/2 over O_{K^+} is X^2 - alpha X + (alpha^2 - eta^2)/4 = 0.
    # So (alpha + eta)/2 is integral iff alpha^2 == eta^2 (mod 4 O_{K^+})!
    u0 = (-A_int - c) // 2
    v0 = c # eta^2 = u0 + v0*w
    # Note w^2 = 1 + w. For alpha = r + s*w: alpha^2 = (r^2 + s^2) + (2rs + s^2)*w.
    half_alpha = None
    for r in range(4):
        for s in range(4):
            a2_0 = r*r + s*s
            a2_1 = 2*r*s + s*s
            if (a2_0 - u0) % 4 == 0 and (a2_1 - v0) % 4 == 0:
                half_alpha = (r, s)
                break
        if half_alpha: break

    # Represent elements of K as (c0, c1, c2, c3) in basis B_K:
    # If half_alpha is None: B_K = [1, w, eta, w*eta]
    # Else: theta = (r + s*w + eta)/2, B_K = [1, w, theta, w*theta]
    w1 = (1 + sq5) / 2
    w2 = (1 - sq5) / 2
    e1 = mp.mpc(0, mp.sqrt((A_int - c*sq5) / 2))
    e2 = mp.mpc(0, mp.sqrt((A_int + c*sq5) / 2))

    # Exact arithmetic in Q(w, eta) represented as 4-tuple of Fractions in [1, w, eta, w*eta]:
    # w^2 = 1 + w, eta^2 = u0 + v0*w
    def mul_K(x, y):
        x0, x1, x2, x3 = x
        y0, y1, y2, y3 = y
        # (x0 + x1 w) + (x2 + x3 w) eta
        def mul_kp(a0, a1, b0, b1):
            return (a0*b0 + a1*b1, a0*b1 + a1*b0 + a1*b1)
        p00 = mul_kp(x0, x1, y0, y1)
        p11 = mul_kp(x2, x3, y2, y3)
        p11_e2 = mul_kp(p11[0], p11[1], Fraction(u0), Fraction(v0))
        p01 = mul_kp(x0, x1, y2, y3)
        p10 = mul_kp(x2, x3, y0, y1)
        return (p00[0] + p11_e2[0], p00[1] + p11_e2[1], p01[0] + p10[0], p01[1] + p10[1])

    def conj_K(x):
        return (x[0], x[1], -x[2], -x[3])

    def tr_K(x):
        # Tr_{K/Q}(x0 + x1*w + ...) = 2 * Tr_{K^+/Q}(x0 + x1*w) = 2 * (2*x0 + x1)
        return 4*x[0] + 2*x[1]

    if half_alpha is None:
        basis = [
            (Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
            (Fraction(0), Fraction(1), Fraction(0), Fraction(0)),
            (Fraction(0), Fraction(0), Fraction(1), Fraction(0)),
            (Fraction(0), Fraction(0), Fraction(0), Fraction(1)),
        ]
        print("  O_K basis = [1, w, eta, w*eta]")
    else:
        r, s = half_alpha
        th = (Fraction(r, 2), Fraction(s, 2), Fraction(1, 2), Fraction(0))
        wth = mul_K((Fraction(0), Fraction(1), Fraction(0), Fraction(0)), th)
        basis = [
            (Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
            (Fraction(0), Fraction(1), Fraction(0), Fraction(0)),
            th,
            wth,
        ]
        print(f"  O_K basis = [1, w, ({r}+{s}w+eta)/2, w*theta]")

    # Compute discriminant of this order = det(Tr(b_i * b_j))!
    Tmat = sp.Matrix(4, 4, lambda i, j: sp.Rational(tr_K(mul_K(basis[i], basis[j]))))
    disc_O = int(Tmat.det())
    print(f"  disc(O) = {disc_O} = {sp.factorint(abs(disc_O))}")

    # Find ALL totally imaginary xi in K with xi*O_K = D_K^{-1}!
    # Actually: Tr(xi * b_i * conj(b_j)) is a 4x4 skew-symmetric matrix E_ij!
    # We want E_ij in Z and det(E) = 1 (Pfaffian = +/-1)!
    # Since xi is purely imaginary, xi = (0, 0, p0, p1) in [1, w, eta, w*eta]!
    # More specifically, for O_K, D_K^{-1} = (1 / (sqrt(5) * (2*eta))) * O_K (or similar)!
    # Let's compute the dual basis of O_K wrt Tr(x*y), and find xi = (0, 0, p0, p1) such that E_ij in Z and det(E) = 1!
    # Note: E(x, y) = Tr(xi * conj(x) * y) = Tr(xi * (a0 + a1*w - (a2 + a3*w)*eta)(b0 + b1*w + (b2 + b3*w)*eta))
    # Let xi = (0, 0, xi0, xi1) with xi0, xi1 rational:
    # We need Tr(xi * b_i * conj(b_j)) to be integer for all i, j, and det = 1!
    xi0_s, xi1_s = sp.symbols('xi0 xi1')
    def eval_E(xi0_v, xi1_v):
        xi = (Fraction(0), Fraction(0), xi0_v, xi1_v)
        return [[tr_K(mul_K(xi, mul_K(conj_K(basis[i]), basis[j]))) for j in range(4)] for i in range(4)]

    # Express E_ij as linear combo of xi0, xi1:
    E_10 = eval_E(Fraction(1), Fraction(0))
    E_01 = eval_E(Fraction(0), Fraction(1))
    # For xi to give integral E, xi is in the dual lattice of pure-imag part of O_K * conj(O_K).
    # In fact, xi = u / (sqrt(5) * eta) * (something), where u in O_{K^+} is a unit!
    # Wait: 1/(sqrt(5)*eta) = (1 - 2w)/(5) * eta / eta^2 ...
    # Let's just compute xi_base = 1 / (sqrt(5) * 2*eta) = (2w - 1) / (10 * eta) -> wait:
    # Invert sqrt(5)*eta in K!
    def inv_K(x):
        # Solve mul_K(x, y) == (1, 0, 0, 0) via 4x4 rational system
        cols = [mul_K(x, (Fraction(1 if k==0 else 0), Fraction(1 if k==1 else 0), Fraction(1 if k==2 else 0), Fraction(1 if k==3 else 0))) for k in range(4)]
        M = sp.Matrix(4, 4, lambda i, j: sp.Rational(cols[j][i]))
        sol = M.LUsolve(sp.Matrix([1, 0, 0, 0]))
        return tuple(Fraction(sol[i].p, sol[i].q) for i in range(4))

    # Different of K^+: sqrt(5) = 2w - 1. Different of K/K^+: 2*eta (if O_K = O_{K^+}[eta]) or eta (if half-shifted)!
    diff_K = mul_K((Fraction(-1), Fraction(2), Fraction(0), Fraction(0)), (Fraction(0), Fraction(0), Fraction(1 if half_alpha else 2), Fraction(0)))
    xi_0 = inv_K(diff_K)
    # Try multiplying xi_0 by units +/- w^k (k in -4..4) to find one with Im(phi_i(xi)) > 0 and det(E) = 1!
    def embed(x):
        v1 = x[0] + x[1]*w1 + (x[2] + x[3]*w1)*e1
        v2 = x[0] + x[1]*w2 + (x[2] + x[3]*w2)*e2
        return (v1, v2)

    w_el = (Fraction(0), Fraction(1), Fraction(0), Fraction(0))
    winv_el = (Fraction(-1), Fraction(1), Fraction(0), Fraction(0)) # w*(w-1) = 1!

    good_xi = None
    for sgn in (1, -1):
        cur = (Fraction(sgn), Fraction(0), Fraction(0), Fraction(0))
        for k in range(-4, 5):
            # u = sgn * w^k
            u = (Fraction(sgn), Fraction(0), Fraction(0), Fraction(0))
            step = w_el if k >= 0 else winv_el
            for _ in range(abs(k)): u = mul_K(u, step)
            xi = mul_K(u, xi_0)
            # Check xi is purely imaginary (xi[0]==0, xi[1]==0)
            if xi[0] != 0 or xi[1] != 0: continue
            E = [[tr_K(mul_K(xi, mul_K(conj_K(basis[i]), basis[j]))) for j in range(4)] for i in range(4)]
            if all(e.denominator == 1 for row in E for e in row):
                detE = int(sp.Matrix(4, 4, lambda i, j: int(E[i][j])).det())
                if detE == 1:
                    # Check Im(phi_1(xi)) and Im(phi_2(xi))!
                    # Choose CM type signs s1, s2 in {+1, -1} so Im(phi_i(xi)) > 0!
                    v1, v2 = embed(xi)
                    s1 = 1 if mp.im(v1) > 0 else -1
                    s2 = 1 if mp.im(v2) > 0 else -1
                    good_xi = (xi, E, s1, s2, k, sgn)
                    break
        if good_xi: break

    if not good_xi:
        print("  Could not find principal polarization on O_K directly (try non-principal ideal class?)")
        return

    xi, E, s1, s2, k, sgn = good_xi
    print(f"  Found principal polarization! xi = {sgn}*w^{k}/diff, CM type signs=({s1},{s2})")
    E_int = [[int(x) for x in row] for row in E]

    # Symplectic basis reduction of 4x4 unimodular skew-symmetric integer matrix E_int!
    # Standard Darboux / Gram-Schmidt over Z:
    # We want S * E * S^T = J = [[0, I], [-I, 0]] (rows of S are the symplectic basis in terms of `basis`).
    # Actually let's build rows of S greedily (exact integer arithmetic):
    B_cur = [[1 if i==j else 0 for j in range(4)] for i in range(4)]
    def pair(u, v):
        return sum(u[i]*E_int[i][j]*v[j] for i in range(4) for j in range(4))
    # Find (a1, b1) with pair(a1, b1) = 1:
    # First vector a1 = e_0; compute g_j = pair(a1, e_j), use extended gcd to combine into b1 with pair(a1, b1) = 1!
    # Simpler: try small combinations or exact gcd!
    a1 = B_cur[0]
    gs = [pair(a1, B_cur[j]) for j in range(1, 4)]
    # Find integer combo of B_cur[1..3] giving pair = 1:
    def egcd_list(vals):
        # Returns (g, coeffs) with sum(c_i * v_i) = g
        if len(vals) == 1:
            return (abs(vals[0]), [1 if vals[0] >= 0 else -1])
        g_rest, c_rest = egcd_list(vals[1:])
        x, y, g = sp.gcdex(vals[0], g_rest)
        return (int(g), [int(x)] + [int(y)*c for c in c_rest])
    g, cs = egcd_list(gs)
    assert g == 1
    b1 = [sum(cs[k]*B_cur[k+1][j] for k in range(3)) for j in range(4)]
    assert pair(a1, b1) == 1
    # Project remaining vectors orthogonal to span(a1, b1):
    # v_orth = v - pair(v, b1)*a1 + pair(v, a1)*b1
    rem = []
    for v in B_cur:
        pvb = pair(v, b1); pva = pair(v, a1)
        vo = [v[j] - pvb*a1[j] + pva*b1[j] for j in range(4)]
        if any(vo): rem.append(vo)
    # Find Z-basis of rank-2 lattice spanned by `rem` via HNF (SymPy)!
    M_rem = sp.Matrix(rem)
    # Pick 2 independent vectors with pair == +/-1!
    # Use sympy hermite_normal_form on M_rem.T -> columns are Z-basis!
    from sympy.matrices.normalforms import hermite_normal_form
    H = hermite_normal_form(M_rem.T)
    cols_nz = [[int(H[r, c]) for r in range(4)] for c in range(H.cols) if any(H[r, c] != 0 for r in range(4))]
    assert len(cols_nz) == 2
    a2, b2 = cols_nz[0], cols_nz[1]
    p2 = pair(a2, b2)
    assert abs(p2) == 1
    if p2 == -1: b2 = [-x for x in b2]
    # Now symplectic basis is [a1, a2, b1, b2] with E(a_i, b_j) = delta_ij, E(a_i, a_j) = E(b_i, b_j) = 0!
    symp = [a1, a2, b1, b2]
    # Verify!
    for i in range(4):
        for j in range(4):
            exp = 1 if (i < 2 and j == i+2) else (-1 if (j < 2 and i == j+2) else 0)
            assert pair(symp[i], symp[j]) == exp

    # Convert symp basis vectors to elements of K and embed via Phi = (s1*phi1, s2*phi2)!
    def embed_Phi(vec):
        # vec is integer combo of `basis`
        el = [Fraction(0)]*4
        for idx, coeff in enumerate(vec):
            for k in range(4): el[k] += coeff * basis[idx][k]
        v1 = el[0] + el[1]*w1 + (el[2] + el[3]*w1)*(s1*e1)
        v2 = el[0] + el[1]*w2 + (el[2] + el[3]*w2)*(s2*e2)
        return (v1, v2)

    cols_Phi = [embed_Phi(v) for v in symp]
    # Note: in Riemann bilinear relations, E(x, y) = Tr(xi*conj(x)*y) -> Omega_1 = [Phi(a1), Phi(a2)], Omega_2 = [Phi(b1), Phi(b2)]
    # Check which of Omega_1^{-1} Omega_2 or Omega_2^{-1} Omega_1 has positive definite Im(tau)!
    O1 = mp.matrix([[cols_Phi[0][0], cols_Phi[1][0]], [cols_Phi[0][1], cols_Phi[1][1]]])
    O2 = mp.matrix([[cols_Phi[2][0], cols_Phi[3][0]], [cols_Phi[2][1], cols_Phi[3][1]]])
    tau = O1**-1 * O2
    if mp.im(tau[0,0]) < 0:
        tau = -tau
    # Check symmetry and positive definiteness of Im(tau)!
    sym_err = abs(tau[0,1] - tau[1,0])
    im00, im01, im11 = mp.im(tau[0,0]), mp.im(tau[0,1]), mp.im(tau[1,1])
    det_im = im00*im11 - im01*im01
    print(f"  Period matrix tau: sym_err={float(sym_err):.2e}, Im(tau00)={float(im00):.4f}, det(Im)={float(det_im):.4f}")
    assert sym_err < mp.mpf('1e-50') and im00 > 0 and det_im > 0

    # Reduce tau slightly via Sp_4(Z) if det(Im) is small so theta series converges super fast!
    # Wait: even better, do standard LLL/Siegel reduction steps on tau:
    for _ in range(30):
        # 1. Translate Re(tau) into [-1/2, 1/2]:
        for i in range(2):
            for j in range(2):
                k_int = int(mp.nint(mp.re(tau[i,j])))
                tau[i,j] -= k_int
        # 2. Minkowski reduce Im(tau) via GL_2(Z):
        y00, y01, y11 = mp.im(tau[0,0]), mp.im(tau[0,1]), mp.im(tau[1,1])
        if y11 < y00:
            # swap 0 <-> 1
            tau = mp.matrix([[tau[1,1], tau[0,1]], [tau[1,0], tau[0,0]]])
            continue
        m = int(mp.nint(y01 / y00))
        if m != 0:
            U = mp.matrix([[1, 0], [-m, 1]])
            tau = U * tau * U.T
            continue
        # 3. Check |tau[0,0]| < 1 or |det(tau)| < 1:
        if abs(tau[0,0]) < mp.mpf('0.999'):
            # Apply S_1 on first coordinate: tau -> [[ -1/t00, t01/t00 ], [ t01/t00, t11 - t01^2/t00 ]]
            t00, t01, t11 = tau[0,0], tau[0,1], tau[1,1]
            tau = mp.matrix([[-1/t00, t01/t00], [t01/t00, t11 - t01*t01/t00]])
            continue
        if abs(tau[0,0]*tau[1,1] - tau[0,1]**2) < mp.mpf('0.999'):
            tau = -tau**-1
            continue
        break
    im00, im01, im11 = mp.im(tau[0,0]), mp.im(tau[0,1]), mp.im(tau[1,1])
    print(f"  Siegel-reduced tau: Im(t00)={float(im00):.4f}, Im(t11)={float(im11):.4f}, det(Im)={float(im00*im11-im01**2):.4f}")

    # Evaluate the 10 even theta constants theta[a; b](0, tau)!
    # theta[a; b](0, tau) = sum_{n in Z^2} exp(i*pi * (n + a/2)^T tau (n + a/2) + 2*i*pi * (n + a/2)^T (b/2))
    # Even characteristics: a1*b1 + a2*b2 == 0 mod 2!
    B_sum = 10
    ipi = mp.mpc(0, mp.pi)
    def theta_const(a1, a2, b1, b2):
        s = mp.mpc(0)
        for n1 in range(-B_sum, B_sum + 1):
            v1 = n1 + mp.mpf(a1) / 2
            for n2 in range(-B_sum, B_sum + 1):
                v2 = n2 + mp.mpf(a2) / 2
                q = v1*v1*tau[0,0] + 2*v1*v2*tau[0,1] + v2*v2*tau[1,1]
                lin = v1*b1 + v2*b2
                s += mp.exp(ipi * (q + lin))
        return s

    # Compute the 10 even theta constants using standard Dupont/Gaudry numbering (indices 0..9):
    # Specifically, Rosenhain invariants via Thomae's formulas (van Wamelen 1999 / Dupont 2006 / Mumford):
    # th[a1,a2,b1,b2]
    th = {}
    for a1 in (0, 1):
        for a2 in (0, 1):
            for b1 in (0, 1):
                for b2 in (0, 1):
                    if (a1*b1 + a2*b2) % 2 == 0:
                        th[(a1,a2,b1,b2)] = theta_const(a1,a2,b1,b2)

    # Check if any even theta constant vanishes (split Jacobian!)
    min_th = min(abs(v) for v in th.values())
    print(f"  min |theta_even| = {float(min_th):.4e}")
    if min_th < mp.mpf('1e-20'):
        print("  Split Jacobian (theta vanishes)!")
        return

    # Standard Mumford/Dupont Thomae formula for Rosenhain (lam, mu, nu):
    #   lam = (th[0,0,0,0] * th[0,0,1,0])^2 / (th[0,0,0,1] * th[0,0,1,1])^2  (Wait: check standard ordering!)
    # Let's use the exact formula from Dupont (2006) Prop 6.2 / Streng (2010) Thm 1.3:
    #   e1 = (th[1,1,0,0]*th[1,0,0,0]) / (th[0,1,0,0]*th[0,0,0,0]) ...
    # Even cleaner: USE OUR OWN VERIFIED GAUDRY FORMULA FROM FUNDAMENTAL THETAS (a, b, c, d) at 2*tau!
    # At 2*tau (or directly): the 4 fundamental theta constants at 2*tau are:
    #   t0 = theta[0,0; 0,0](0, 2*tau), t1 = theta[0,1; 0,0](0, 2*tau),
    #   t2 = theta[1,0; 0,0](0, 2*tau), t3 = theta[1,1; 0,0](0, 2*tau)!
    # Wait: even simpler! By Thomae (Streng 2010 / van Wamelen 1999 eq. (1)):
    #   lam = (th[0,0,0,0]*th[1,0,0,0])^2 / (th[0,0,0,1]*th[1,0,0,1])^2  (no: let's check!)
    # Wait: let's compute the 4 fundamental thetas at 2*tau, which we ALREADY VERIFIED to 128-bit precision!
    tau2 = 2 * tau
    def th2(a1, a2):
        s = mp.mpc(0)
        for n1 in range(-B_sum, B_sum + 1):
            v1 = n1 + mp.mpf(a1) / 2
            for n2 in range(-B_sum, B_sum + 1):
                v2 = n2 + mp.mpf(a2) / 2
                q = v1*v1*tau2[0,0] + 2*v1*v2*tau2[0,1] + v2*v2*tau2[1,1]
                s += mp.exp(ipi * q)
        return s

    a0, b0, c0, d0 = th2(0,0), th2(0,1), th2(1,0), th2(1,1)
    # Our VERIFIED exact Gaudry formula:
    A2 = a0*a0 + b0*b0 + c0*c0 + d0*d0
    B2 = a0*a0 + b0*b0 - c0*c0 - d0*d0
    C2 = a0*a0 - b0*b0 + c0*c0 - d0*d0
    D2 = a0*a0 - b0*b0 - c0*c0 + d0*d0
    lam = (A2 * C2) / (B2 * D2)
    ef = (a0*b0 - c0*d0) / (a0*b0 + c0*d0)
    mu = (C2 / D2) * ef
    nu = (A2 / B2) * ef

    # Compute Clebsch A, B, C, D of x(x-1)(x-lam)(x-mu)(x-nu)!
    f4 = -(1 + lam + mu + nu)
    f3 = lam + mu + nu + lam*mu + lam*nu + mu*nu
    f2 = -(lam*mu + lam*nu + mu*nu + lam*mu*nu)
    f1 = lam*mu*nu
    Acl = (-20*f1 + 8*f2*f4 - 3*f3**2) / 60
    Bcl = (-100*f1*f2*f4 + 100*f1*f3**2 - 20*f1*f3*f4**2 - 20*f2**2*f3 + 28*f2**2*f4**2 - 16*f2*f3**2*f4 + 3*f3**4) / 11250
    Ccl = (10000*f1**2*f2*f4 - 10000*f1**2*f3**2 + 11000*f1**2*f3*f4**2 - 3600*f1**2*f4**4 + 11000*f1*f2**2*f3 - 10400*f1*f2**2*f4**2 - 5500*f1*f2*f3**2*f4 + 4240*f1*f2*f3*f4**3 + 1800*f1*f3**4 - 1140*f1*f3**3*f4**2 - 3600*f2**4 + 4240*f2**3*f3*f4 + 256*f2**3*f4**3 - 1140*f2**2*f3**3 - 1348*f2**2*f3**2*f4**2 + 648*f2*f3**4*f4 - 81*f3**6) / 10125000
    Dcl = (lam*mu*nu*(lam-1)*(mu-1)*(nu-1)*(lam-mu)*(lam-nu)*(mu-nu))**2

    r1 = Acl**2 / Bcl
    r2 = Acl**3 / Ccl
    r3 = Acl**5 / Dcl
    print(f"  r1 = A^2/B = {mp.nstr(r1, 25)}")
    print(f"  r2 = A^3/C = {mp.nstr(r2, 25)}")
    print(f"  r3 = A^5/D = {mp.nstr(r3, 25)}")

    # Apply our EXACT 3-line H_5 inverse map to recover (t, s) AND (a, b)!!
    qa = 1600 - 224*r1
    qb = -1200 + 368*r1
    qc = 225 - 294*r1
    sq = mp.sqrt(qb*qb - 4*qa*qc)
    for sgn_t in (1, -1):
        t = (-qb + sgn_t*sq) / (2*qa)
        At = mp.mpf(5)/3 * (3 - 8*t)
        C6 = -mp.mpf(2)/81 * (1024*t**3 + 8528*t**2 - 15048*t + 3969)
        G5 = 20*t**2 - 45*t + 27
        s = (At**3 / r2 - C6) / (-mp.mpf(128)/9)
        err = abs(12800000 * (G5 - s)**2 * r3 / At**5 - 1)
        if err < mp.mpf('1e-30'):
            print(f"  *** ON H_5 VERIFIED TO {float(err):.1e}!! ***")
            print(f"    t = {mp.nstr(t, 35)}")
            print(f"    s = {mp.nstr(s, 35)}")
            # Recognize t and s as exact rationals via mp.identify / continued fractions!
            if abs(mp.im(t)) < mp.mpf('1e-40') and abs(mp.im(s)) < mp.mpf('1e-40'):
                # Continued fraction approximation
                ft = Fraction(float(mp.re(t))).limit_denominator(10**9)
                fs = Fraction(float(mp.re(s))).limit_denominator(10**9)
                # Verify to 50 digits!
                err_t = abs(mp.re(t) - mp.mpf(ft.numerator)/ft.denominator)
                err_s = abs(mp.re(s) - mp.mpf(fs.numerator)/fs.denominator)
                print(f"    Rational approx: t = {ft} (err={float(err_t):.1e}), s = {fs} (err={float(err_s):.1e})")
                # Solve for a: t^3 * a^2 - s*a + (4t - 5)^2 = 0!
                disc_a = s**2 - 4 * t**3 * (4*t - 5)**2
                a1_val = (s + mp.sqrt(disc_a)) / (2 * t**3)
                a2_val = (s - mp.sqrt(disc_a)) / (2 * t**3)
                print(f"    disc_a = {mp.nstr(disc_a, 25)}")
                print(f"    a1 = {mp.nstr(a1_val, 30)}")
                print(f"    a2 = {mp.nstr(a2_val, 30)}")

# Run on ALL small non-cyclic D4 AND cyclic C4 (non-zeta5) quartic CM fields over Q(sqrt(5))!!
analyze_cm_field("D4 [5, 7, 11]", 7, 11)
analyze_cm_field("D4 [5, 9, 19]", 9, 19)
analyze_cm_field("D4 [5, 11, 29]", 11, 29)
analyze_cm_field("D4 [5, 13, 41]", 13, 41)
analyze_cm_field("C4 [5, 65, 845]", 65, 845)
analyze_cm_field("C4 [5, 85, 1445]", 85, 1445)
analyze_cm_field("D4 [5, 15, 45]", 15, 45)
analyze_cm_field("D4 [5, 10, 20]", 10, 20)
