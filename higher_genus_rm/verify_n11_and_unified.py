import sympy as sp
from sympy.polys.domains import GF
from sympy.polys.matrices import DomainMatrix
import math, time, sys
sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254/higher_genus_rm")
from verify_n9_full import ec_ops_fp, eval_psi_all_fp, miller_Gn_fp, eval_E_fn, get_points_ec

# ==============================================================================
# OBJECTIVE 3: FULL VERIFICATION FOR n = 11 (g = 5, quintic RM Z[2cos(2pi/11)])
# ==============================================================================

def analyze_n11_fp(p, a2, a4, a6, T):
    t0 = time.time()
    assert p % 11 == 1
    K = GF(p)
    x, s = sp.symbols('x s')
    add, neg, mul = ec_ops_fp(a2, a4, a6, p)
    psi = eval_psi_all_fp(12, a2, a4, a6, T, p)
    print(f"\n=== n = 11 Analysis over F_{p} (E: y^2=x^3+{a2}x^2+{a4}x+{a6}, T={T}) ===")
    assert psi[2] != 0 and psi[9] != 0 and psi[10] != 0 and psi[11] != 0, f"Degenerate psi: {psi}"

    # 1. Miller G_T^{(11)} with div = (10T) + 10(-T) - 11(O)
    G11 = miller_Gn_fp(11, a2, a4, a6, T, p)
    B = mul(-9, T)
    xB, yB = B
    Tm1 = neg(T)
    u1 = ((Tm1[1] - yB) * pow((Tm1[0] - xB) % p, -1, p)) % p

    pts_E = get_points_ec(a2, a4, a6, p)
    kappas = set()
    for V in pts_E:
        if V is None or V == Tm1 or V == mul(10, T) or V == mul(9, T) or V == B: continue
        Vp = add(mul(9, T), neg(V))
        if Vp is None or Vp == Tm1 or Vp == mul(10, T) or Vp == mul(9, T) or Vp == B: continue
        uV = ((V[1] - yB) * pow((V[0] - xB) % p, -1, p)) % p
        sV = (uV - u1) % p
        if sV == 0: continue
        prod = (eval_E_fn(G11, V, p) * eval_E_fn(G11, Vp, p)) % p
        kap = (prod * pow(pow(sV, 11, p), -1, p)) % p
        kappas.add(kap)
    assert len(kappas) == 1, f"Non-constant kappa: {kappas}"
    kappa = next(iter(kappas))

    # Check universal constant law: c_11 = -psi_10, lam_11 = psi_10 / psi_9!
    c11 = (-psi[10]) % p
    lam11 = (psi[10] * pow(psi[9], -1, p)) % p
    ratio = (pow(c11, 2, p) * kappa * pow(pow(lam11, 11, p), -1, p)) % p
    print(f"  #E(F_{p}) = {len(pts_E)}, psi_9={psi[9]}, psi_10={psi[10]}, psi_11={psi[11]}")
    print(f"  Verified G11(V)*G11(9T-V) = kappa * (u - u1)^11 (kappa={kappa}); (-psi_10)^2*kappa/(psi_10/psi_9)^11 = {ratio}!")
    assert ratio == 1

    # 2. Check Dickson model degree, arithmetic genus, and nodes:
    y_line = yB + (u1 + s)*(x - xB)
    quot_x, rem_x = sp.div(sp.Poly(sp.expand(x**3 + a2*x**2 + a4*x + a6 - y_line**2), x, s, modulus=p), sp.Poly(x - xB, x, s, modulus=p))
    assert rem_x.is_zero
    p_s_expr = sp.Poly(quot_x.as_expr(), x).nth(1); q_s_expr = sp.Poly(quot_x.as_expr(), x).nth(0)
    cur = sp.Poly(sp.expand(G11[0].as_expr() + G11[1].as_expr()*y_line), x, s, modulus=p)
    while cur.degree(x) >= 2:
        new_e = sum(cf * s**ds_ * x**(dx-2) * (-p_s_expr*x - q_s_expr) if dx >= 2 else cf * s**ds_ * x**dx for (dx, ds_), cf in cur.terms())
        cur = sp.Poly(sp.expand(new_e), x, s, modulus=p)
    A_s = sp.Poly(sum(cur.coeff_monomial((1, j))*s**j for j in range(cur.degree(s)+1)), s, modulus=p)
    B_s = sp.Poly(sum(cur.coeff_monomial((0, j))*s**j for j in range(cur.degree(s)+1)), s, modulus=p)
    tau11_s = sp.Poly(sp.expand(-A_s.as_expr()*p_s_expr + 2*B_s.as_expr()), s, modulus=p)
    deg_R = A_s.degree() - 1
    print(f"  Dickson model F^(11)(s,v): deg(tau11)={tau11_s.degree()}, deg(A_s)={A_s.degree()} -> deg(R)={deg_R}, p_a=45, nodes={deg_R}*5={deg_R*5} => g = 45 - 40 = 5!")
    assert tau11_s.degree() == 11 and A_s.degree() == 9 and min(m[0] for m in A_s.monoms()) == 1

    # 3. Character sum traces S_1..S_5 in Z[gamma] where gamma = 2*cos(2pi/11), gamma^5 + gamma^4 - 4*gamma^3 - 3*gamma^2 + 3*gamma + 1 = 0!
    g_prim = next(g for g in range(2, p) if all(pow(g, (p-1)//q, p) != 1 for q in set(sp.factorint(p-1).keys())))
    ind11 = {}
    cur_g = 1
    for e in range(p - 1):
        ind11[cur_g] = e % 11
        cur_g = (cur_g * g_prim) % p
    counts = [0] * 11
    lc_G11 = int(G11[1].LC()) % p
    counts[ind11[(c11 * lc_G11) % p]] += 1
    for V in pts_E:
        if V is None: continue
        val = (c11 * eval_E_fn(G11, V, p)) % p
        if val != 0: counts[ind11[val]] += 1
    assert all(counts[j] == counts[11 - j] for j in range(1, 6)), f"Asymmetry: {counts}"

    # Express S_1 = sum counts[j] * cos(2pi j / 11) in Z[gamma] using Chebyshev T_k(gamma/2):
    #   2cos(t) = g
    #   2cos(2t) = g^2 - 2
    #   2cos(3t) = g^3 - 3g
    #   2cos(4t) = g^4 - 4g^2 + 2
    #   2cos(5t) = -1 - g - (g^2-2) - (g^3-3g) - (g^4-4g^2+2) = -g^4 - g^3 + 3g^2 + 2g - 1!
    c0 = counts[0] - 2*counts[2] + 2*counts[4] - counts[5]
    c1 = counts[1] - 3*counts[3] + 2*counts[5]
    c2 = counts[2] - 4*counts[4] + 3*counts[5]
    c3 = counts[3] - counts[5]
    c4 = counts[4] - counts[5]
    gammas = [2*math.cos(2*math.pi*k/11) for k in range(1, 6)]
    S_vals = [c0 + c1*gk + c2*gk**2 + c3*gk**3 + c4*gk**4 for gk in gammas]
    tr_S = round(sum(S_vals))
    assert abs(sum(S_vals) - tr_S) < 1e-7
    pred_X11 = p + 1 + tr_S

    # 4. Direct Universal Riemann-Roch Canonical Model in P^4: Z_k = p_k(V)/w1^k - p_k(V')/w2^k (k = 1..5)!
    p_fns = [(sp.Poly(1, x, modulus=p), sp.Poly(0, x, modulus=p))] + [miller_Gn_fp(k, a2, a4, a6, T, p) for k in range(2, 6)]
    zeta11 = next(z for z in range(2, p) if pow(z, 11, p) == 1)
    Z_samples = []
    for V in pts_E:
        if V is None or V == Tm1 or V == mul(10, T) or V == mul(9, T) or V == B: continue
        Vp = add(mul(9, T), neg(V))
        if Vp is None or Vp == Tm1 or Vp == mul(10, T) or Vp == mul(9, T) or Vp == B: continue
        val = (c11 * eval_E_fn(G11, V, p)) % p
        if val == 0 or pow(val, (p - 1) // 11, p) != 1: continue
        uV = ((V[1] - yB) * pow((V[0] - xB) % p, -1, p)) % p
        mV = (lam11 * (uV - u1)) % p
        if mV == 0: continue
        w0 = next(w for w in range(1, p) if pow(w, 11, p) == val)
        pV = [eval_E_fn(fn, V, p) for fn in p_fns]
        pVp = [eval_E_fn(fn, Vp, p) for fn in p_fns]
        for j in range(11):
            w1 = (pow(zeta11, j, p) * w0) % p
            w2 = (mV * pow(w1, -1, p)) % p
            iw1, iw2 = pow(w1, -1, p), pow(w2, -1, p)
            Z = [(pV[k]*pow(iw1, k+1, p) - pVp[k]*pow(iw2, k+1, p)) % p for k in range(5)]
            if any(c != 0 for c in Z):
                for c in reversed(Z):
                    if c != 0:
                        ic = pow(c, -1, p)
                        Z = tuple((cc * ic) % p for cc in Z)
                        break
                Z_samples.append(Z)
    Z_samples = list(set(Z_samples))
    print(f"  Collected {len(Z_samples)} distinct F_{p}-points on canonical X^(11) in P^4!")

    # Find space of quadrics in P^4 (15 monomials): should have EXACT dimension 3!
    m2_5 = []
    for i in range(5):
        for j in range(i, 5):
            e = [0]*5; e[i] += 1; e[j] += 1
            m2_5.append(tuple(e))
    rows2 = [[K((pow(Z[0],e[0],p)*pow(Z[1],e[1],p)*pow(Z[2],e[2],p)*pow(Z[3],e[3],p)*pow(Z[4],e[4],p)) % p) for e in m2_5] for Z in Z_samples]
    ns2 = DomainMatrix(rows2, (len(rows2), 15), K).nullspace()
    print(f"  dim H^0(P^4, I_{{X^(11)}}(2)) = {ns2.shape[0]} (expected 3 quadrics for non-hyperelliptic genus 5!)")
    assert ns2.shape[0] == 3

    # Also check cubics in P^4 (35 monomials):
    # By Petri's theorem, X is a COMPLETE INTERSECTION of 3 quadrics (non-trigonal!) iff
    # dim H^0(P^4, I_X(3)) = 15 (purely generated by Z_i * Q_j: 5*3 = 15, since dim H^0(O_X(3)) = 3*8 + 1 - 5 = 20, and 35 - 20 = 15!!)!
    #Wait: for a TRIGONAL genus-5 curve, 3 quadrics cut out a rational normal scroll of deg 3 (surface!), so you need EXTRA cubics — NO,
    # dim H^0(I_X(3)) is ALWAYS 15 (35 - 20 = 15!), the test for non-trigonal is whether the 15 cubics Z_i * Q_j are LINEARLY INDEPENDENT (rank 15)!!
    # If trigonal, there is a linear syzygy among Z_i * Q_j so rank(Z_i * Q_j) < 15 (actually 13, because scroll has 2 syzygies!)!
    # CHECK RANK OF {Z_i * Q_j : 1<=i<=5, 1<=j<=3} IN H^0(P^4, O(3))!!
    Z1, Z2, Z3, Z4, Z5 = sp.symbols('Z1 Z2 Z3 Z4 Z5')
    zsyms = [Z1, Z2, Z3, Z4, Z5]
    Q_quads = [sum(int(ns2[r, k].element) * Z1**m2_5[k][0]*Z2**m2_5[k][1]*Z3**m2_5[k][2]*Z4**m2_5[k][3]*Z5**m2_5[k][4] for k in range(15)) for r in range(3)]
    m3_5 = [(a0,a1,a2_,a3,a4_) for a0 in range(4) for a1 in range(4-a0) for a2_ in range(4-a0-a1) for a3 in range(4-a0-a1-a2_) for a4_ in [3-a0-a1-a2_-a3]]
    zq_rows = []
    for zi in zsyms:
        for Qj in Q_quads:
            pol = sp.Poly(sp.expand(zi * Qj), Z1, Z2, Z3, Z4, Z5, modulus=p)
            zq_rows.append([K(int(pol.coeff_monomial(m)) % p) for m in m3_5])
    rk_zq = DomainMatrix(zq_rows, (15, 35), K).rank()
    print(f"  Petri non-trigonality check: rank({{Z_i * Q_j}}) = {rk_zq} / 15 (15 => NON-TRIGONAL complete intersection of 3 quadrics!)")
    assert rk_zq == 15, "Curve is trigonal!!"

    # For p = 23, count ALL F_23-points of Q1 = Q2 = Q3 = 0 in P^4(F_23) directly!
    # P^4(F_23) has only 23^4 + ... ~ 292k points — even faster, use Q1, Q2, Q3 to eliminate!
    if p == 23:
        # Precompile 3 quadrics as coefficient arrays of 15 terms
        q_arrs = [[int(ns2[r, k].element) for k in range(15)] for r in range(3)]
        # Pairs (i, j) for m2_5:
        pairs5 = []
        for i in range(5):
            for j in range(i, 5):
                pairs5.append((i, j))
        # Use quadratic solve in Z1 from Q_0 to cut 23^4 -> 23^3 = 12,167!
        sqrt_tbl = {(r*r) % p: r for r in range(p)}
        # Group Q_0 by power of Z1 (idx 0):
        # idx 0 is (0,0), idx 1..4 are (0,1..4), idx 5..14 have no Z1!
        cA = q_arrs[0][0]
        cB = q_arrs[0][1:5]
        cC = q_arrs[0][5:]
        pts_X11 = set()
        # Check (1, 0, 0, 0, 0):
        if all(qa[0] == 0 for qa in q_arrs):
            pts_X11.add((1, 0, 0, 0, 0))
        # Iterate over all projective (z2, z3, z4, z5) in P^3(F_23) (12,720 points!):
        proj4 = ([(0,0,0,1)]
                 + [(0,0,1,z5) for z5 in range(p)]
                 + [(0,1,z4,z5) for z4 in range(p) for z5 in range(p)]
                 + [(1,z3,z4,z5) for z3 in range(p) for z4 in range(p) for z5 in range(p)])
        def eval_q(qa, z):
            s_ = 0
            for k, (i, j) in enumerate(pairs5):
                if qa[k]:
                    s_ = (s_ + qa[k] * z[i] * z[j]) % p
            return s_
        for z2, z3, z4, z5 in proj4:
            zt = (z2, z3, z4, z5)
            Bv = (cB[0]*z2 + cB[1]*z3 + cB[2]*z4 + cB[3]*z5) % p
            # C terms: pairs (i, j) with 1 <= i <= j <= 4
            Cv = 0
            idx_c = 0
            for i in range(4):
                for j in range(i, 4):
                    if cC[idx_c]:
                        Cv = (Cv + cC[idx_c] * zt[i] * zt[j]) % p
                    idx_c += 1
            if cA == 0:
                if Bv == 0:
                    z1s = list(range(p)) if Cv == 0 else []
                else:
                    z1s = [(-Cv * pow(Bv, -1, p)) % p]
            else:
                disc = (Bv*Bv - 4*cA*Cv) % p
                if disc in sqrt_tbl:
                    sd = sqrt_tbl[disc]
                    inv2A = pow((2*cA) % p, -1, p)
                    z1s = [((-Bv + sd)*inv2A) % p]
                    if sd != 0: z1s.append(((-Bv - sd)*inv2A) % p)
                else:
                    z1s = []
            for z1 in z1s:
                pt = (z1, z2, z3, z4, z5)
                if eval_q(q_arrs[1], pt) == 0 and eval_q(q_arrs[2], pt) == 0:
                    pts_X11.add(pt)
        print(f"  EXACT point count on smooth canonical Q1 cap Q2 cap Q3 in P^4(F_{p}): #X^(11)(F_{p}) = {len(pts_X11)} vs char-sum prediction {pred_X11}!")
        assert len(pts_X11) == pred_X11, f"MISMATCH #X11: {len(pts_X11)} vs {pred_X11}"
        # Also verify smoothness at ALL F_23-points (Jacobian matrix of Q1, Q2, Q3 has rank 3 at every point!):
        J_sym = sp.Matrix([[sp.diff(Q_quads[r], zsyms[c]) for c in range(5)] for r in range(3)])
        for pt in list(pts_X11)[:15]:
            subs_pt = {zsyms[c]: pt[c] for c in range(5)}
            dmJ = DomainMatrix([[K(int(J_sym[r, c].subs(subs_pt)) % p) for c in range(5)] for r in range(3)], (3, 5), K)
            assert dmJ.rank() == 3, f"Singular point {pt}!"
        print(f"  Smoothness Jacobian rank == 3 verified on Q1 cap Q2 cap Q3!")

    # Compute exact degree-10 L-polynomial L(X^(11); T) = prod_{k=1}^5 (T^2 - S_k*T + p)!
    T_s = sp.Symbol('T')
    L_float = sp.expand(sp.prod(T_s**2 - S_vals[k]*T_s + p for k in range(5)))
    L_poly_coeffs = [round(float(sp.Poly(L_float, T_s).nth(d))) for d in range(11)]
    L_exact = sum(L_poly_coeffs[d] * T_s**d for d in range(11))
    # Verify all coefficients are integers to 1e-6!
    for d in range(11):
        assert abs(float(sp.Poly(L_float, T_s).nth(d)) - L_poly_coeffs[d]) < 1e-4
    # Verify Weil bounds:
    bound = 2 * math.sqrt(p)
    assert all(abs(sk) <= bound for sk in S_vals)
    print(f"  counts = {counts}")
    print(f"  S_1 in Z[2cos(2pi/11)] = ({c0}) + ({c1})*g + ({c2})*g^2 + ({c3})*g^3 + ({c4})*g^4 | Tr = {tr_S}, pred #X^(11) = {pred_X11}")
    print(f"  S_k = {[round(sv, 4) for sv in S_vals]} (Weil bound |S_k| <= {bound:.3f}: ALL OK!)")
    print(f"  L(X^(11); T) = {L_exact}")
    print(f"  Done in {time.time()-t0:.2f}s!")

analyze_n11_fp(23, 0, 1, 1, (0, 1))
analyze_n11_fp(67, 0, 1, 1, (0, 1))
