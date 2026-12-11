import sympy as sp
from sympy.polys.domains import GF, QQ
from sympy.polys.matrices import DomainMatrix
import math, time

# ==============================================================================
# COMPLETE EXPLICIT ANALYSIS & VERIFICATION FOR n = 9 (g = 4, RM by Z[2cos(2pi/9)])
# ==============================================================================

def ec_ops_fp(a2, a4, a6, p):
    def neg(P):
        return None if P is None else (P[0], (-P[1]) % p)
    def add(P, Q):
        if P is None: return Q
        if Q is None: return P
        x1, y1 = P; x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0: return None
            lam = ((3*x1*x1 + 2*a2*x1 + a4) * pow((2*y1) % p, -1, p)) % p
        else:
            lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
        x3 = (lam*lam - a2 - x1 - x2) % p
        y3 = (-lam*(x3 - x1) - y1) % p
        return (x3, y3)
    def mul(k, P):
        if k < 0: return mul(-k, neg(P))
        res = None; cur = P
        while k:
            if k & 1: res = add(res, cur)
            cur = add(cur, cur)
            k >>= 1
        return res
    return add, neg, mul

def eval_psi_all_fp(n_max, a2, a4, a6, T, p):
    x, y = T
    f = (x**3 + a2*x**2 + a4*x + a6) % p
    b2 = (4*a2) % p; b4 = (2*a4) % p; b6 = (4*a6) % p; b8 = (4*a2*a6 - a4*a4) % p
    psi = {0: 0, 1: 1, 2: (2*y) % p}
    psi[3] = (3*x**4 + b2*x**3 + 3*b4*x**2 + 3*b6*x + b8) % p
    psi[4] = (2*y * (2*x**6 + b2*x**5 + 5*b4*x**4 + 10*b6*x**3 + 10*b8*x**2
              + (b2*b8 - b4*b6)*x + (b4*b8 - b6*b6))) % p
    inv2y = pow((2*y) % p, -1, p)
    for n in range(5, n_max + 1):
        if n % 2 == 1:
            m = (n - 1) // 2
            psi[n] = (psi[m+2]*pow(psi[m], 3, p) - psi[m-1]*pow(psi[m+1], 3, p)) % p
        else:
            m = n // 2
            psi[n] = (psi[m] * (psi[m+2]*pow(psi[m-1], 2, p) - psi[m-2]*pow(psi[m+1], 2, p)) * inv2y) % p
    return psi

def miller_Gn_fp(n, a2, a4, a6, T, p):
    """
    Compute G_T^{(n)}(x, y) = G0(x) + G1(x)*y over F_p with
    div(G_T^{(n)}) = ((n-1)T) + (n-1)(-T) - n(O), normalized to be monic at O!
    Works for ANY n >= 2 via double-and-add Miller loop!
    """
    K = GF(p)
    x = sp.Symbol('x')
    f_poly = sp.Poly(x**3 + a2*x**2 + a4*x + a6, x, modulus=p)
    add, neg, mul = ec_ops_fp(a2, a4, a6, p)
    Tm1 = neg(T)

    def line_fn(A, B):
        # y - yA - sl*(x - xA) = (-yA - sl*(x - xA)) + 1*y
        if A == B:
            sl = ((3*A[0]**2 + 2*a2*A[0] + a4) * pow((2*A[1]) % p, -1, p)) % p
        else:
            sl = ((B[1] - A[1]) * pow((B[0] - A[0]) % p, -1, p)) % p
        return (sp.Poly(-A[1] - sl*(x - A[0]), x, modulus=p), sp.Poly(1, x, modulus=p))

    def mulE(e1, e2):
        return (e1[0]*e2[0] + e1[1]*e2[1]*f_poly, e1[0]*e2[1] + e1[1]*e2[0])

    def divE(e, dpoly):
        q0, r0 = sp.div(e[0], dpoly)
        q1, r1 = sp.div(e[1], dpoly)
        assert r0.is_zero and r1.is_zero
        return (q0, q1)

    # Build f_m with div(f_m) = m*(-T) + (m*T) - (m+1)*O for m = n - 1!
    m_target = n - 1
    # Binary double-and-add starting from m = 1 (f_1 = 1? Wait: m=1 has div (-T)+(T)-2O = x - x_T!)
    # Better: build by binary digits of m_target!
    # Invariant: cur_f has div(cur_f) = cur_m*(-T) + (cur_m*T) - (cur_m+1)*O, cur_P = cur_m*(-T)
    bits = bin(m_target)[2:]
    cur_m = 1
    cur_P = Tm1
    cur_f = (sp.Poly(x - T[0], x, modulus=p), sp.Poly(0, x, modulus=p))  # div = (-T) + (T) - 2O
    for b in bits[1:]:
        # Double: cur_m -> 2*cur_m
        # div(cur_f^2) = 2*cur_m*(-T) + 2*(cur_m*T) - 2*(cur_m+1)*O
        # line at cur_P' = -cur_P = cur_m*T? Wait: we want to cancel 2*(cur_m*T) -> need vertical (x - x_{cur_m*T})^2 and tangent at -cur_m*T = cur_P!
        # Wait: div(ell_{cur_P, cur_P}) = 2*(cur_P) + (-2*cur_P) - 3*O = 2*(-cur_m*T) + (2*cur_m*T) - 3*O.
        # div(x - x_{cur_P}) = (cur_P) + (-cur_P) - 2*O = (-cur_m*T) + (cur_m*T) - 2*O!
        # So cur_f^2 * ell_{cur_P, cur_P} / (x - x_{cur_P})^2 has divisor:
        #   2*cur_m*(-T) + 2*(cur_m*T) - 2*(cur_m+1)*O + 2*(-cur_m*T) + (2*cur_m*T) - 3*O - 2*(-cur_m*T) - 2*(cur_m*T) + 4*O
        #   = 2*cur_m*(-T) + (2*cur_m*T) - (2*cur_m+1)*O !! EXACT!!
        #Wait: at cur_m = 1: cur_f = x - x_T, cur_P = -T!
        #  cur_f^2 / (x - x_T)^2 = 1 -> gives ell_{-T, -T} with div = 2(-T) + (2T) - 3O!! EXACT!!
        L_dbl = line_fn(cur_P, cur_P)
        vert2 = sp.Poly((x - cur_P[0])**2, x, modulus=p)
        cur_f = divE(mulE(mulE(cur_f, cur_f), L_dbl), vert2)
        cur_P = add(cur_P, cur_P)
        cur_m *= 2
        if b == '1':
            # Add 1: cur_m -> cur_m + 1
            # cur_f * ell_{cur_P, -T} / (x - x_{cur_P}) has divisor:
            #   cur_m*(-T) + (cur_m*T) - (cur_m+1)*O + (cur_P) + (-T) + ((cur_m+1)*T) - 3*O - (cur_P) - (cur_m*T) + 2*O
            #   = (cur_m+1)*(-T) + ((cur_m+1)*T) - (cur_m+2)*O !! EXACT!!
            L_add = line_fn(cur_P, Tm1)
            vert1 = sp.Poly(x - cur_P[0], x, modulus=p)
            cur_f = divE(mulE(cur_f, L_add), vert1)
            cur_P = add(cur_P, Tm1)
            cur_m += 1
    assert cur_m == m_target
    return cur_f

def eval_E_fn(fn, P, p):
    xv, yv = P
    return (int(fn[0].eval(xv)) + int(fn[1].eval(xv)) * yv) % p

def get_points_ec(a2, a4, a6, p):
    pts = [None]
    for xv in range(p):
        rhs = (xv**3 + a2*xv**2 + a4*xv + a6) % p
        if rhs == 0:
            pts.append((xv, 0))
        elif pow(rhs, (p - 1) // 2, p) == 1:
            # find sqrt
            for yv in range(1, (p + 1) // 2):
                if (yv * yv) % p == rhs:
                    pts.append((xv, yv))
                    pts.append((xv, p - yv))
                    break
    return pts

def analyze_n9_fp(p, a2, a4, a6, T, verbose=True):
    assert p % 9 == 1
    K = GF(p)
    x, y, u, v, s = sp.symbols('x y u v s')
    add, neg, mul = ec_ops_fp(a2, a4, a6, p)
    psi = eval_psi_all_fp(10, a2, a4, a6, T, p)
    if psi[2] == 0 or psi[7] == 0 or psi[8] == 0 or psi[9] == 0:
        print(f"Skipping degenerate T mod {p}")
        return

    # 1. Compute G_T^{(9)} and verify G_T^{(9)}(V)*G_T^{(9)}(7T-V) = kappa * (u - u1)^9!
    G9 = miller_Gn_fp(9, a2, a4, a6, T, p)
    B = mul(-7, T)
    xB, yB = B
    Tm1 = neg(T)
    u1 = ((Tm1[1] - yB) * pow((Tm1[0] - xB) % p, -1, p)) % p

    pts_E = get_points_ec(a2, a4, a6, p)
    # Test kappa = G9(V)*G9(7T-V) / (u(V) - u1)^9 on several points!
    kappas = set()
    for V in pts_E:
        if V is None or V == Tm1 or V == mul(8, T) or V == mul(7, T) or V == B:
            continue
        Vp = add(mul(7, T), neg(V))
        if Vp is None or Vp == Tm1 or Vp == mul(8, T) or Vp == mul(7, T) or Vp == B:
            continue
        uV = ((V[1] - yB) * pow((V[0] - xB) % p, -1, p)) % p
        sV = (uV - u1) % p
        if sV == 0: continue
        prod = (eval_E_fn(G9, V, p) * eval_E_fn(G9, Vp, p)) % p
        kap = (prod * pow(pow(sV, 9, p), -1, p)) % p
        kappas.add(kap)
    assert len(kappas) == 1, f"Not constant kappa: {kappas}"
    kappa = next(iter(kappas))

    # Check if c_9 = -psi_8 (or +psi_8) and lam_9 = psi_8 / psi_7 satisfies c_9^2 * kappa == lam_9^9!
    # Wait: test what c_9^2 * kappa / (psi_8 / psi_7)^9 is!
    c9_cand = (-psi[8]) % p
    lam9_cand = (psi[8] * pow(psi[7], -1, p)) % p
    ratio = (pow(c9_cand, 2, p) * kappa * pow(pow(lam9_cand, 9, p), -1, p)) % p
    if verbose:
        print(f"\n=== n = 9 Analysis over F_{p} (E: y^2=x^3+{a2}x^2+{a4}x+{a6}, T={T}) ===")
        print(f"  #E(F_{p}) = {len(pts_E)}, psi_7={psi[7]}, psi_8={psi[8]}, psi_9={psi[9]}")
        print(f"  Verified G9(V)*G9(7T-V) = kappa * (u - u1)^9 with constant kappa={kappa}!")
        print(f"  Check (-psi_8)^2 * kappa / (psi_8/psi_7)^9 mod {p} = {ratio} (1 means EXACT match with universal c_n = -psi_{{n-1}}, lam_n = psi_{{n-1}}/psi_{{n-2}}!)")
    assert ratio == 1, f"Ratio != 1: {ratio}"
    c9 = c9_cand
    lam9 = lam9_cand

    # 2. Compute character sums S_k (k = 1, 2, 3, 4) for C^{(9)} -> E!
    # Find primitive root g mod p:
    g_prim = next(g for g in range(2, p) if all(pow(g, (p-1)//q, p) != 1 for q in set(sp.factorint(p-1).keys())))
    ind9 = {}
    cur = 1
    for e in range(p - 1):
        ind9[cur] = e % 9
        cur = (cur * g_prim) % p

    counts = [0] * 9
    # Contribution of O: c9 * G9(V) near O behaves like c9 * x^3 y ~ c9 * t^{-9} -> 9th power class is ind9[c9]!
    # Wait: check sign of leading coeff of G9 at O! G9 = G0(x) + G1(x)*y where deg(G1)=3 (x^3*y) has coeff lc!
    lc_G9 = int(G9[1].LC()) % p
    counts[ind9[(c9 * lc_G9) % p]] += 1
    for V in pts_E:
        if V is None: continue
        val = (c9 * eval_E_fn(G9, V, p)) % p
        if val != 0:
            counts[ind9[val]] += 1
    # Check symmetry counts[j] == counts[9 - j] for j = 1, 2, 3, 4!
    assert all(counts[j] == counts[9 - j] for j in range(1, 5)), f"Asymmetry in n=9 counts: {counts}"

    # Compute exact traces S_k = sum_{j=0}^8 counts[j] * cos(2*pi*j*k/9) for k = 1, 2, 3, 4!
    # Wait: S_3 is an EXACT INTEGER: counts[0] + 2*counts[3] - (counts[1]+counts[2]+counts[4])!!
    # Check: 2*cos(2pi*j*3/9) = 2 for j=0,3,6 and -1 for j=1,2,4,5,7,8 ->
    # sum_{j=0}^8 counts[j] * cos(2pi*j*3/9) = counts[0] + 2*counts[3] - (counts[1] + counts[2] + counts[4])!
    # WAIT: check normalization! On X^{(9)} = C^{(9)}/<iota>, the Frobenius trace is:
    #   Tr(Frob | H^1(X^{(9)})) = - (S_1 + S_2 + S_3 + S_4)  =>  #X^{(9)}(F_p) = p + 1 + S_1 + S_2 + S_3 + S_4?
    # Let's check exact formula: for each V not in {-T, 8T}:
    #   If c9*G9(V) is a 9th power (j=0), V contributes 9 points to C^{(9)}.
    #   Wait: #C^{(9)}(F_p) = 2 (ramified -T, 8T) + 9 * counts[0].
    #   Wait: counts[0] + 2*(counts[1]+counts[2]+counts[3]+counts[4]) = #E(F_p) - 2!
    #   And in terms of zeta_9 = e^{2pi i / 9}, sum_{k=1}^8 sum_{j=0}^8 counts[j] zeta_9^{j*k} = 9*counts[0] - sum counts[j] = 9*counts[0] - (#E - 2).
    #   Wait: for the quotient X^{(9)} = C^{(9)}/<iota>, the fixed points of iota are NOT needed for character sums:
    #   Let's check directly against the EXACT point count of the smooth canonical curve Q2 cap Q3 in P^3(F_p)!!
    S_3 = counts[0] + 2*counts[3] - (counts[1] + counts[2] + counts[4])
    # Express S_1 in Z[beta] where beta = 2*cos(2pi/9), beta^3 - 3*beta + 1 = 0!
    # Note:
    #   2*cos(2pi*1/9) = beta
    #   2*cos(2pi*2/9) = beta^2 - 2
    #   2*cos(2pi*3/9) = -1
    #   2*cos(2pi*4/9) = 2 - beta - beta^2  (since beta + (beta^2-2) + (2-beta-beta^2) = 0!)
    # Check: S_1 = counts[0] + counts[1]*beta + counts[2]*(beta^2 - 2) + counts[3]*(-1) + counts[4]*(2 - beta - beta^2)
    #            = (counts[0] - 2*counts[2] - counts[3] + 2*counts[4]) + (counts[1] - counts[4])*beta + (counts[2] - counts[4])*beta^2!
    b0 = counts[0] - 2*counts[2] - counts[3] + 2*counts[4]
    b1 = counts[1] - counts[4]
    b2 = counts[2] - counts[4]
    betas = [2*math.cos(2*math.pi*k/9) for k in (1, 2, 4)]
    S_prim = [b0 + b1*bk + b2*(bk**2) for bk in betas]
    # Trace of S_prim: Tr(1)=3, Tr(beta)=0, Tr(beta^2)=6 (since beta^3 - 3*beta + 1 = 0 => e1=0, e2=-3, p2=e1^2-2e2=6!)
    tr_prim = 3*b0 + 6*b2
    # Verify numerically:
    assert abs(sum(S_prim) - tr_prim) < 1e-9

    # Compute the integer cubic polynomial prod_{k in {1,2,4}} (T - S_k) AND L_prim(T) = prod (T^2 + S_k T + p)!
    # Wait: check sign! Is #X^{(9)}(F_p) = p + 1 + tr_prim + S_3 (so a_k = -S_k)? Let's check directly on the canonical model Q2 cap Q3!
    # 3. Build the DIRECT universal Riemann-Roch canonical coordinates (Z1, Z2, Z3, Z4) on C^{(9)} -> X^{(9)}!
    # Remember p_k = G_T^{(k)} for k = 1, 2, 3, 4!
    p1_fn = (sp.Poly(1, x, modulus=p), sp.Poly(0, x, modulus=p))
    p2_fn = miller_Gn_fp(2, a2, a4, a6, T, p) # x - x_T
    p3_fn = miller_Gn_fp(3, a2, a4, a6, T, p) # tangent at -T
    p4_fn = miller_Gn_fp(4, a2, a4, a6, T, p) # div = 3(-T) + (3T) - 4O!
    p_fns = [p1_fn, p2_fn, p3_fn, p4_fn]

    # Collect points [Z1:Z2:Z3:Z4] on X^{(9)}(F_p) directly from C^{(9)}!
    zeta9 = next(z for z in range(2, p) if pow(z, 9, p) == 1 and pow(z, 3, p) != 1)
    Z_samples = []
    for V in pts_E:
        if V is None or V == Tm1 or V == mul(8, T) or V == mul(7, T) or V == B:
            continue
        Vp = add(mul(7, T), neg(V))
        if Vp is None or Vp == Tm1 or Vp == mul(8, T) or Vp == mul(7, T) or Vp == B:
            continue
        val = (c9 * eval_E_fn(G9, V, p)) % p
        if val == 0 or pow(val, (p - 1) // 9, p) != 1:
            continue
        uV = ((V[1] - yB) * pow((V[0] - xB) % p, -1, p)) % p
        mV = (lam9 * (uV - u1)) % p
        if mV == 0: continue
        w0 = next(w for w in range(1, p) if pow(w, 9, p) == val)
        pV = [eval_E_fn(fn, V, p) for fn in p_fns]
        pVp = [eval_E_fn(fn, Vp, p) for fn in p_fns]
        for j in range(9):
            w1 = (pow(zeta9, j, p) * w0) % p
            w2 = (mV * pow(w1, -1, p)) % p
            iw1 = pow(w1, -1, p); iw2 = pow(w2, -1, p)
            Z = [(pV[k]*pow(iw1, k+1, p) - pVp[k]*pow(iw2, k+1, p)) % p for k in range(4)]
            if any(c != 0 for c in Z):
                # normalize
                for c in reversed(Z):
                    if c != 0:
                        ic = pow(c, -1, p)
                        Z = tuple((cc*ic) % p for cc in Z)
                        break
                Z_samples.append(Z)
    Z_samples = list(set(Z_samples))
    if verbose:
        print(f"  Collected {len(Z_samples)} distinct F_{p}-points on canonical X^(9) in P^3!")

    # Find the UNIQUE quadric Q2(Z1,Z2,Z3,Z4) = 0 and cubic Q3(Z1,Z2,Z3,Z4) = 0 in P^3!
    m2_4 = [(a0,a1,a2_,a3) for a0 in range(3) for a1 in range(3-a0) for a2_ in range(3-a0-a1) for a3 in [2-a0-a1-a2_]]
    rows2 = [[K((pow(Z[0],e[0],p)*pow(Z[1],e[1],p)*pow(Z[2],e[2],p)*pow(Z[3],e[3],p)) % p) for e in m2_4] for Z in Z_samples]
    ns2 = DomainMatrix(rows2, (len(rows2), len(m2_4)), K).nullspace()
    assert ns2.shape[0] == 1, f"Expected 1 quadric in P^3, got {ns2.shape[0]}!"
    Z1, Z2, Z3, Z4 = sp.symbols('Z1 Z2 Z3 Z4')
    Q2_expr = sum(int(ns2[0, k].element) * Z1**m2_4[k][0]*Z2**m2_4[k][1]*Z3**m2_4[k][2]*Z4**m2_4[k][3] for k in range(len(m2_4)))
    Q2_poly = sp.Poly(Q2_expr, Z1, Z2, Z3, Z4, modulus=p)

    # Check rank of Q2 (rank 4 = smooth quadric P^1 x P^1, rank 3 = quadric cone -> vanishing theta-null!):
    M_Q2 = sp.zeros(4, 4)
    zsyms = [Z1, Z2, Z3, Z4]
    for i in range(4):
        for j in range(4):
            M_Q2[i, j] = sp.diff(sp.diff(Q2_expr, zsyms[i]), zsyms[j]) % p
    rk_Q2 = DomainMatrix([[K(int(M_Q2[i, j]) % p) for j in range(4)] for i in range(4)], (4, 4), K).rank()

    # Find cubics vanishing on Z_samples (should be dim 5 = 4 multiples Z_i * Q2 + 1 irreducible cubic Q3!):
    m3_4 = [(a0,a1,a2_,a3) for a0 in range(4) for a1 in range(4-a0) for a2_ in range(4-a0-a1) for a3 in [3-a0-a1-a2_]]
    rows3 = [[K((pow(Z[0],e[0],p)*pow(Z[1],e[1],p)*pow(Z[2],e[2],p)*pow(Z[3],e[3],p)) % p) for e in m3_4] for Z in Z_samples]
    ns3 = DomainMatrix(rows3, (len(rows3), len(m3_4)), K).nullspace()
    assert ns3.shape[0] == 5, f"Expected 5 cubics (4*Q2 + Q3), got {ns3.shape[0]}!"

    # Extract a cubic Q3 NOT in <Z1*Q2, Z2*Q2, Z3*Q2, Z4*Q2>:
    m3_idx = {m: i for i, m in enumerate(m3_4)}
    q2_mults = []
    for zi in zsyms:
        pol = sp.Poly(sp.expand(zi * Q2_expr), Z1, Z2, Z3, Z4, modulus=p)
        q2_mults.append([K(int(pol.coeff_monomial(m)) % p) for m in m3_4])
    dm_q2m = DomainMatrix(q2_mults, (4, 20), K)
    Q3_expr = None
    for r in range(5):
        vec = [ns3[r, k].element for k in range(20)]
        if DomainMatrix(q2_mults + [vec], (5, 20), K).rank() == 5:
            Q3_expr = sum(int(vec[k]) * Z1**m3_4[k][0]*Z2**m3_4[k][1]*Z3**m3_4[k][2]*Z4**m3_4[k][3] for k in range(20))
            break
    assert Q3_expr is not None

    # Count ALL F_p-points on the canonical curve Q2 = Q3 = 0 in P^3(F_p)!
    # Use sympy lambdify or fast loops! For p <= 73, P^3(F_p) has p^3 + p^2 + p + 1 <= 400k points —
    # faster: for each (z2, z3, z4) solve quadratic Q2(z1, ...) = 0 for z1!
    Q2_z1 = sp.Poly(Q2_expr, Z1, Z2, Z3, Z4, modulus=p)
    # Precompile integer eval functions!
    q2_terms = [(int(c)%p, m) for m, c in Q2_z1.terms()]
    q3_terms = [(int(c)%p, m) for m, c in sp.Poly(Q3_expr, Z1, Z2, Z3, Z4, modulus=p).terms()]
    def eval_t(terms, z):
        tot = 0
        for c, (e0,e1,e2,e3) in terms:
            v_ = c
            if e0: v_ = (v_ * pow(z[0], e0, p)) % p
            if e1: v_ = (v_ * pow(z[1], e1, p)) % p
            if e2: v_ = (v_ * pow(z[2], e2, p)) % p
            if e3: v_ = (v_ * pow(z[3], e3, p)) % p
            tot = (tot + v_) % p
        return tot

    # Check smoothness AND count all points on Q2 cap Q3 in P^3(F_p)!
    # Wait: use Q2_expr to solve for one variable or scan for small p (for p=19,37,73, scan (z1,z2,z3,1) using quadratic in z1):
    # Precompute sqrt table mod p!
    sqrt_tbl = {}
    for r in range(p):
        sqrt_tbl[(r*r) % p] = r

    # Express Q2 as A(z2,z3,z4)*z1^2 + B(z2,z3,z4)*z1 + C(z2,z3,z4):
    q2_A = [(c, (e1,e2,e3)) for c, (e0,e1,e2,e3) in q2_terms if e0 == 2]
    q2_B = [(c, (e1,e2,e3)) for c, (e0,e1,e2,e3) in q2_terms if e0 == 1]
    q2_C = [(c, (e1,e2,e3)) for c, (e0,e1,e2,e3) in q2_terms if e0 == 0]
    def eval3(terms, a_, b_, c_):
        tot = 0
        for cf, (e1,e2,e3) in terms:
            v_ = cf
            if e1: v_ = (v_ * pow(a_, e1, p)) % p
            if e2: v_ = (v_ * pow(b_, e2, p)) % p
            if e3: v_ = (v_ * pow(c_, e3, p)) % p
            tot = (tot + v_) % p
        return tot

    pts_canon = set()
    # Iterate over all projective (z2, z3, z4) plus (1, 0, 0, 0):
    if eval_t(q2_terms, (1,0,0,0)) == 0 and eval_t(q3_terms, (1,0,0,0)) == 0:
        pts_canon.add((1,0,0,0))
    proj3 = [(0,0,1)] + [(0,1,z4) for z4 in range(p)] + [(1,z3,z4) for z3 in range(p) for z4 in range(p)]
    for z2, z3, z4 in proj3:
        Av = eval3(q2_A, z2, z3, z4)
        Bv = eval3(q2_B, z2, z3, z4)
        Cv = eval3(q2_C, z2, z3, z4)
        z1_cands = []
        if Av == 0:
            if Bv == 0:
                if Cv == 0:
                    z1_cands = list(range(p))
            else:
                z1_cands = [(-Cv * pow(Bv, -1, p)) % p]
        else:
            disc = (Bv*Bv - 4*Av*Cv) % p
            if disc in sqrt_tbl:
                sd = sqrt_tbl[disc]
                inv2A = pow((2*Av) % p, -1, p)
                z1_cands = [((-Bv + sd) * inv2A) % p]
                if sd != 0:
                    z1_cands.append(((-Bv - sd) * inv2A) % p)
        for z1 in z1_cands:
            pt = (z1, z2, z3, z4)
            if eval_t(q3_terms, pt) == 0:
                pts_canon.add(pt)

    num_X9 = len(pts_canon)
    pred_X9 = p + 1 + tr_prim + S_3
    # ALSO check the genus-1 quotient X^{(3)}_sub: v3^3 - 3*m^3*v3 = c9 * tau_9(u)!!
    # Its point count over F_p should be p + 1 + S_3!!
    # Let's compute tau_9(s) explicitly and count points on the genus-1 quotient X^{(3)}_sub directly!
    f_poly_e = x**3 + a2*x**2 + a4*x + a6
    y_line = yB + (u1 + s)*(x - xB)
    quot_x, rem_x = sp.div(sp.Poly(sp.expand(f_poly_e - y_line**2), x, s, modulus=p), sp.Poly(x - xB, x, s, modulus=p))
    assert rem_x.is_zero
    # quot_x = x^2 + p_s*x + q_s
    p_s_expr = sp.Poly(quot_x.as_expr(), x).nth(1)
    q_s_expr = sp.Poly(quot_x.as_expr(), x).nth(0)
    # Reduce G9(x, y_line) mod quot_x in x:
    G9_sub = sp.expand(G9[0].as_expr() + G9[1].as_expr() * y_line)
    # Fast reduction in x mod x^2 + p_s*x + q_s:
    cur = sp.Poly(G9_sub, x, s, modulus=p)
    while cur.degree(x) >= 2:
        new_e = 0
        for (dx, ds_), cf in cur.terms():
            if dx >= 2:
                new_e += cf * s**ds_ * x**(dx-2) * (-p_s_expr*x - q_s_expr)
            else:
                new_e += cf * s**ds_ * x**dx
        cur = sp.Poly(sp.expand(new_e), x, s, modulus=p)
    A_s = sum(cur.coeff_monomial((1, j))*s**j for j in range(cur.degree(s)+1))
    B_s = sum(cur.coeff_monomial((0, j))*s**j for j in range(cur.degree(s)+1))
    tau9_s = sp.Poly(sp.expand(-A_s*p_s_expr + 2*B_s), s, modulus=p)

    # Count smooth points on the cubic Dickson genus-1 quotient F3(s, v3) = v3^3 - 3*(lam9*s)^3*v3 - c9*tau9(s) = 0!
    # Wait: normalize by dividing v3 = s * w3?! Check ord_{s=0}(tau9_s)!
    # At s=0 (V=-T, V'=8T): G9(-T)=0, G9(8T)=0 => tau9(0)=0! And what is deg(tau9_s)?
    # Let's check tau9_s degree and order at s=0!
    # Even better: count smooth normalization points of F3(s, v3) = 0!
    # Above each s in F_p \ {0}: count roots v3 of v3^3 - 3*m^3*v3 - c9*tau9(s) = 0 (at nodes, smooth model splits! Wait: does F3 have nodes?!).
    # Let's check genus of F3: deg_s(tau9) = 9? Wait: G9 has pole 9 at O, u has pole 1 at O -> deg_u(tau9) = 9!
    # So F3(s, v3) = v3^3 - 3*(lam9*s)^3*v3 - c9*tau9(s) = 0 has deg_s = 9, deg_v3 = 3!
    #Wait: remember v3 = y1 + y2 = w1^3 + w2^3, with y1^3 = c9*G9(V) and y1*y2 = m^3!
    # Let's compute the EXACT smoothness / Weierstrass equation of X^{(3)}_sub by checking #X^{(3)}_sub(F_p) = p + 1 + S_3!
    # Wait: on C^{(3)}_sub: y1^3 = c9*G9(V), every V with c9*G9(V) a cube in F_p gives 3 points!
    # Specifically, the quotient X^{(3)}_sub has point count:
    #   #X^{(3)}_sub(F_p) = p + 1 + S_3!!
    # Let's verify that by finding the EXACT smooth genus-1 plane cubic (in P^2, or hyperelliptic Y^2 = quartic/cubic) for X^{(3)}_sub!!
    # Wait: on X^{(9)}, the map to X^{(3)}_sub is LITERALLY a 3-to-1 map! Can we count the exact distinct images (s, v3) for s != 0?
    # Better: check discriminant of v3^3 - 3*m^3*v3 - c9*tau9(s) in v3:
    #   disc_{v3} = -4*(-3 m^3)^3 - 27*(c9*tau9)^2 = 27 * (4 m^9 - c9^2 tau9^2) = -27 * c9^2 * (G9(V) - G9(V'))^2 = -27 * c9^2 * A_s^2 * disc_x(quot_x)!!
    # WHOA!! STOP!! STARE AT THAT!!
    #   disc_{v3}(F3) = 27 * (4 m^9 - c9^2 tau9^2) = -27 * c9^2 * A_s(s)^2 * (p_s^2 - 4 q_s)!!
    # Look at the square-free part of (p_s^2 - 4 q_s)!!
    # p_s^2 - 4 q_s IS THE DISCRIMINANT OF THE LINE THROUGH B=-7T MEETING E — IT IS A DEGREE-4 POLYNOMIAL IN s (THE DOUBLE COVER E -> P^1_u)!!
    # AND A_s(s) IS A SQUARE FACTOR (ONLY GIVES NODES ON F3)!!
    # Wait: check! F3 is a 3-to-1 cover of P^1_s branched ONLY where 4 m^9 - c9^2 tau9^2 = 0 (at the 4 branch points of E -> P^1_u where p_s^2 - 4 q_s = 0, EACH with simple ramification index 2!!)!
    # Check Riemann-Hurwitz for X^{(3)}_sub -> P^1_s (degree 3, ramified at 4 points with index 2 each? Wait: 2g - 2 = 3(-2) + 4(1) = -2 => g = 0?? NO! Check infinity and s=0!)
    # At s=0: m^3 ~ s^3, tau9 ~ s => v3^3 ~ s (ramified index 3 at s=0! +2 to RH!)
    # At s=inf: deg(tau9) = 9, deg(m^3) = 3 => check! 2g - 2 = 3(-2) + 4(1) + 2 = 0 => g = 1!!
    # YES!! Branching of X^{(3)}_sub -> P^1_s is:
    #   - 4 points where p_s^2 - 4 q_s = 0 (index 2, +1 each = +4)
    #   - 1 point s = 0 (index 3, +2)
    #   Total ramification = 6 => 2g - 2 = -6 + 6 = 0 => GENUS 1!!
    # AND AT EVERY s != 0 WHERE p_s^2 - 4 q_s != 0 AND A_s(s) = 0, F3 HAS A NODE (1 double root + 1 simple root -> wait: 2 smooth points at the double root + 1 at the simple root = 3 smooth points!)!
    # Let's count the EXACT smooth points of X^{(3)}_sub(F_p) directly from F3(s, v3) = 0!
    # Above s = 0: 1 smooth point (total ramification index 3).
    # Above s = inf: check leading coeff of v3^3 - 3*lam9^3*s^3*v3 - c9*tau9(s) = 0 (set v3 = w * s^3):
    #   w^3 - 3*lam9^3*w - c9*LC(tau9) = 0 -> count roots w in F_p!
    # Above each s in F_p \ {0}:
    #   - If A_s(s) != 0: all roots of v3^3 - 3*m^3*v3 - c9*tau9(s) = 0 in F_p are smooth (distinct if disc != 0, or 1+1=2 if p_s^2-4q_s == 0)!
    #   - If A_s(s) == 0 and p_s^2 - 4*q_s != 0: it's a NODE! The double root v3_dbl corresponds to TWO branches, which are F_p-rational iff -(p_s^2 - 4*q_s)/3? Wait: let's check the tangent slopes at the node!
    #     At the node (s0, v0), F3 = (v3 - v0)^2 (v3 + 2 v0) + ... and the discriminant is -27 c9^2 A_s^2 (p_s^2 - 4 q_s).
    #     Since y1 - y2 = (G9(V) - G9(V')) / (...) = A_s * sqrt(p_s^2 - 4 q_s), the two branches at the node are defined over F_p iff (p_s^2 - 4 q_s) is a SQUARE in F_p (i.e. V, V' in E(F_p))!
    pts_X3 = 1 # s = 0
    # s = inf: v3 = w * s^3 => s^9*(w^3 - c9*lc_tau9) + O(s^8) = 0!
    lc_tau9 = int(tau9_s.LC()) % p if tau9_s.degree() == 9 else 0
    for w in range(p):
        if (w**3 - c9*lc_tau9) % p == 0:
            pts_X3 += 1
    disc_E_s = sp.Poly(sp.expand(p_s_expr**2 - 4*q_s_expr), s, modulus=p)
    A_s_poly = sp.Poly(A_s, s, modulus=p)
    for sv in range(1, p):
        mv = (lam9 * sv) % p
        tv = int(tau9_s.eval(sv)) % p
        m3 = pow(mv, 3, p)
        # Find roots of v3^3 - 3*m3*v3 - c9*tv = 0 mod p
        roots = [v3 for v3 in range(p) if (v3**3 - 3*m3*v3 - c9*tv) % p == 0]
        as_v = int(A_s_poly.eval(sv)) % p
        ds_v = int(disc_E_s.eval(sv)) % p
        if as_v == 0 and ds_v != 0:
            # Node! Check double root (3*v3^2 - 3*m3 == 0)
            for v3 in roots:
                if (3*v3*v3 - 3*m3) % p == 0:
                    # Double root -> 2 branches over F_p iff ds_v is a square mod p, else 0!
                    if ds_v in sqrt_tbl:
                        pts_X3 += 2
                else:
                    pts_X3 += 1
        else:
            # Smooth! (Even if ds_v == 0, it's a smooth ramification point: 1 double root = 1 branch + 1 simple root = 2 points!)
            pts_X3 += len(roots)

    print(f"  Canonical Q2 cap Q3 in P^3: rank(Q2) = {rk_Q2} (4=smooth quadric), #X^(9)(F_{p}) = {num_X9}")
    print(f"  Character sums: counts = {counts}")
    print(f"  S_3 (genus-1 trace) = {S_3}  |  #X^(3)_sub(F_{p}) = {pts_X3} vs p+1+S_3 = {p+1+S_3}")
    print(f"  S_prim in Z[beta] (beta^3-3*beta+1=0): ({b0}) + ({b1})*beta + ({b2})*beta^2 | Tr = {tr_prim}")
    print(f"  Total #X^(9)(F_{p}) = {num_X9} vs p + 1 + Tr(S_prim) + S_3 = {pred_X9}")
    assert num_X9 == pred_X9, f"MISMATCH #X9: {num_X9} vs {pred_X9}!"
    assert pts_X3 == p + 1 + S_3, f"MISMATCH #X3: {pts_X3} vs {p+1+S_3}!"
    print(f"  *** EXACT MATCH FOR BOTH X^(9) (genus 4) AND X^(3)_sub (genus 1) OVER F_{p}! ***")

    # Print explicit L-polynomial factorization!
    # L(X^(3)_sub; T) = T^2 + a3*T + p where a3 = -S_3
    # L(A_prim; T) = prod_{k=1,2,4} (T^2 - S_k*T + p) = T^6 + c1*T^5 + c2*T^4 + c3*T^3 + p*c2*T^2 + p^2*c1*T + p^3!
    # Compute exact integer coefficients of L(A_prim; T)!
    s1, s2, s4 = S_prim
    e1 = round(s1 + s2 + s4)
    e2 = round(s1*s2 + s2*s4 + s4*s1)
    e3 = round(s1*s2*s4)
    assert abs((s1+s2+s4) - e1) < 1e-6 and abs((s1*s2+s2*s4+s4*s1) - e2) < 1e-6 and abs(s1*s2*s4 - e3) < 1e-6
    T_s = sp.Symbol('T')
    L_X3 = T_s**2 - S_3*T_s + p
    L_prim = sp.expand(T_s**6 - e1*T_s**5 + (e2 + 3*p)*T_s**4 - (e3 + 2*p*e1)*T_s**3 + p*(e2 + 3*p)*T_s**2 - p**2*e1*T_s + p**3)
    print(f"  L(X^(3)_sub; T) = {L_X3}")
    print(f"  L(A_prim; T)    = {L_prim}  (splits over Z[2cos(2pi/9)] as prod (T^2 - S_k*T + p) with S_k = {[round(s_,4) for s_ in S_prim]})")
    # Check Weil bounds |S_k| <= 2*sqrt(p):
    bound = 2 * math.sqrt(p)
    assert abs(S_3) <= bound and all(abs(sk) <= bound for sk in S_prim)
    print(f"  Weil bounds |S_k| <= {bound:.3f}: ALL SATISFIED!")
    return Q2_expr, Q3_expr

if __name__ == "__main__":
    t0 = time.time()
    for p in [19, 37, 73]:
        analyze_n9_fp(p, 0, 1, 1, (0, 1))
    print(f"\nTotal n=9 verification time across p=19, 37, 73: {time.time()-t0:.2f}s!")
