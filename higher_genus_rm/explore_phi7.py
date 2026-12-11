import sympy as sp
from sympy.polys.domains import GF, QQ
from sympy.polys.matrices import DomainMatrix
import sys
sys.path.insert(0, "/Users/tim/.gemini/antigravity/brain/5822a9d2-4210-4d86-8c9a-edf06511afaa/scratch")
from test_fp_counts import ec_ops_fp, get_points_ec, compute_GT_fp, eval_E_elem
from test_a7_identity import eval_psi_fp

def explore_phi7_direct(p, a2, a4, a6, T):
    print(f"=== Exploring direct phi_7 correspondence on Q_{{E,T}} over F_{p} (a2={a2}, a4={a4}, a6={a6}) ===")
    K = GF(p)
    pts_E = get_points_ec(a2, a4, a6, p)
    add, neg, mul = ec_ops_fp(a2, a4, a6, p)
    psiT = {n: eval_psi_fp(n, a2, a4, a6, T, p) for n in range(1, 8)}
    p2, p3, p4, p5, p6 = psiT[2], psiT[3], psiT[4], psiT[5], psiT[6]
    p4h = (p4 * pow(p2, -1, p)) % p
    c_val = (-p6) % p
    lam_val = (p6 * pow(p5, -1, p)) % p
    B = mul(-5, T)
    xB, yB = B
    negT = neg(T)
    u1 = ((negT[1] - yB) * pow((negT[0] - xB) % p, -1, p)) % p
    fp_T = (3*T[0]**2 + 2*a2*T[0] + a4) % p
    G_T = compute_GT_fp(a2, a4, a6, T, p)

    # Primitive 7th root of unity in F_p
    zeta = next(z for z in range(2, p) if pow(z, 7, p) == 1)
    a1 = (zeta + pow(zeta, -1, p)) % p
    a2_r = (pow(zeta, 2, p) + pow(zeta, -2, p)) % p
    a3_r = (pow(zeta, 3, p) + pow(zeta, -3, p)) % p
    th = (pow(zeta, -1, p) - zeta) % p  # note: zeta^-1 - zeta = -beta_1
    g1 = 1
    g2 = a1
    g3 = (a1*a1 - 1) % p

    def Q_eval(Z):
        z1, z2, z3 = Z
        return (
            - p2**2 * z1**3 * z3 + p2**4 * z1**2 * z3**2 - 2*p2*p4 * z1 * z3**3 + p5 * z3**4
            - p3 * z1**2 * z2**2 - p4h * z1 * z2**3 + p3**2 * z2**4
            + 2*p2**2*p3 * z1 * z2**2 * z3 - 2*p3**2 * z1 * z2 * z3**2
            - 2*p2*p4 * z2**3 * z3 - p3*p4h * z2**2 * z3**2
            + (-p2**2*p3**2 + 2*p2*p4*fp_T) * z2 * z3**3
        ) % p

    # Collect sample points (Z, S, W', W'') on C!
    samples = []
    for V in pts_E:
        if V is None or V == negT or V == mul(6, T) or V == mul(5, T) or V == B:
            continue
        Vp = add(mul(5, T), neg(V))
        if Vp is None or Vp == negT or Vp == mul(6, T) or Vp == mul(5, T) or Vp == B:
            continue
        val = (c_val * eval_E_elem(G_T, V, p)) % p
        if val == 0 or pow(val, (p-1)//7, p) != 1:
            continue
        u_V = ((V[1] - yB) * pow((V[0] - xB) % p, -1, p)) % p
        s_V = (u_V - u1) % p
        m_V = (lam_val * s_V) % p
        if m_V == 0: continue
        # Find one 7th root w1
        w1 = next(w for w in range(1, p) if pow(w, 7, p) == val)
        w2 = (m_V * pow(w1, -1, p)) % p

        def pk_val(P):
            xp, yp = P
            return (1, (xp - T[0]) % p, (2*T[1]*(yp + T[1]) + fp_T*(xp - T[0])) % p)

        pV = pk_val(V)
        pVp = pk_val(Vp)
        inv_w1 = pow(w1, -1, p)
        inv_w2 = pow(w2, -1, p)
        A = [(pV[k] * pow(inv_w1, k+1, p)) % p for k in range(3)]
        Bv = [(pVp[k] * pow(inv_w2, k+1, p)) % p for k in range(3)]
        Z = [(A[k] - Bv[k]) % p for k in range(3)]
        S = [(A[k] + Bv[k]) % p for k in range(3)]
        assert Q_eval(Z) == 0
        # W' and W''
        Wp = [(pow(zeta, -(k+1), p) * A[k] - pow(zeta, k+1, p) * Bv[k]) % p for k in range(3)]
        Wpp = [(pow(zeta, k+1, p) * A[k] - pow(zeta, -(k+1), p) * Bv[k]) % p for k in range(3)]
        assert Q_eval(Wp) == 0 and Q_eval(Wpp) == 0
        # Verify Wp + Wpp = [a1*Z1, a2*Z2, a3*Z3]
        assert Wp[0] + Wpp[0] == (a1 * Z[0]) % p or (Wp[0] + Wpp[0] - a1 * Z[0]) % p == 0
        assert (Wp[1] + Wpp[1] - a2_r * Z[1]) % p == 0
        assert (Wp[2] + Wpp[2] - a3_r * Z[2]) % p == 0
        # Verify Wp - Wpp = th * [g1*S1, g2*S2, g3*S3]
        assert (Wp[0] - Wpp[0] - th * g1 * S[0]) % p == 0
        assert (Wp[1] - Wpp[1] - th * g2 * S[1]) % p == 0
        assert (Wp[2] - Wpp[2] - th * g3 * S[2]) % p == 0
        samples.append((Z, S, Wp, Wpp, m_V))

    print(f"Collected {len(samples)} exact sample points on Q(F_{p}) with exact (Z, S, W', W'')!")

    # Test 1: Find lowest-degree polynomial relation for S_i / S_j as rational functions of (Z1, Z2, Z3)!
    # Specifically, look for homogeneous degree d polynomials H1(Z), H2(Z), H3(Z) such that
    # [S1 : S2 : S3] = [H1(Z) : H2(Z) : H3(Z)], i.e., S1*H2(Z) - S2*H1(Z) = 0 etc.!
    # Even simpler: search for degree-d homogeneous (H1, H2, H3) satisfying S2*H1 - S1*H2 = 0 and S3*H1 - S1*H3 = 0!
    for d in range(1, 6):
        mons = [(i, j, d-i-j) for i in range(d+1) for j in range(d+1-i)]
        nm = len(mons)
        # unknowns: 3*nm (H1, H2, H3)
        rows = []
        for Z, S, _, _, _ in samples[:min(len(samples), 3*nm + 20)]:
            mvals = [pow(Z[0], e0, p) * pow(Z[1], e1, p) * pow(Z[2], e2, p) % p for e0, e1, e2 in mons]
            # S2*H1 - S1*H2 = 0
            r1 = [K((S[1] * v) % p) for v in mvals] + [K((-S[0] * v) % p) for v in mvals] + [K(0)] * nm
            # S3*H1 - S1*H3 = 0
            r2 = [K((S[2] * v) % p) for v in mvals] + [K(0)] * nm + [K((-S[0] * v) % p) for v in mvals]
            rows.append(r1)
            rows.append(r2)
        dm = DomainMatrix(rows, (len(rows), 3*nm), K)
        ns = dm.nullspace()
        print(f"  deg {d}: nullspace dim for [S1:S2:S3] = [H1:H2:H3] is {ns.shape[0]} (nm={nm})")

    # Test 2: Find lowest-degree polynomial relation for S_k^2 / Z_1^2 (or S_i*S_j as rational function of Z)!
    # Specifically, for fixed deg d, look for a SINGLE denominator D(Z) of deg d-2 and numerators N_ij(Z) of deg d
    # such that S_i * S_j * D(Z) = N_ij(Z) (Wait: S_k has same weight/homogeneity as Z_k? YES! Wait: check scaling!)
    # Under (w1, w2) -> (t*w1, t*w2)?? No, Z1, Z2, Z3 are homogeneous of degree 1 in Omega!
    # Wait: S_k = A_k + B_k has the EXACT SAME scaling as Z_k = A_k - B_k!
    # Wait: if you scale Z -> lam * Z, does S scale by lam? YES! Because S_k / Z_1 is a function on C (anti-invariant under iota),
    # so (S_i * S_j) / (Z_a * Z_b) is a function on Q (invariant under iota), homogeneous of degree 0 in (Z1, Z2, Z3)!
    print("\n--- Testing S_i * S_j * D(Z) = N_ij(Z) (quadratic forms in S over Q(Z)) ---")
    # Test S1^2 * D(Z) = N11(Z) where deg(D) = d - 2, deg(N11) = d:
    for d in range(2, 7):
        monsN = [(i, j, d-i-j) for i in range(d+1) for j in range(d+1-i)]
        monsD = [(i, j, d-2-i-j) for i in range(d-1) for j in range(d-1-i)]
        nN, nD = len(monsN), len(monsD)
        rows = []
        for Z, S, _, _, _ in samples[:min(len(samples), nN + nD + 20)]:
            mN = [pow(Z[0], e0, p) * pow(Z[1], e1, p) * pow(Z[2], e2, p) % p for e0, e1, e2 in monsN]
            mD = [pow(Z[0], e0, p) * pow(Z[1], e1, p) * pow(Z[2], e2, p) % p for e0, e1, e2 in monsD]
            s1_2 = (S[0] * S[0]) % p
            rows.append([K(v) for v in mN] + [K((-s1_2 * v) % p) for v in mD])
        dm = DomainMatrix(rows, (len(rows), nN + nD), K)
        ns = dm.nullspace()
        print(f"  deg(N)={d}, deg(D)={d-2}: nullspace dim for S1^2 = N11(Z)/D(Z) is {ns.shape[0]}")

    # Test 3: Check the OTHER TWO intersection points of the line L_P = join(R(P), U(P)) with Q_{E,T}!
    print("\n--- Checking quartic Q(R(P) + tau * U(P)) = 0 along line L_P ---")
    tau = sp.Symbol('tau')
    for idx in range(min(3, len(samples))):
        Z, S, Wp, Wpp, m_V = samples[idx]
        W_tau = [(a1*Z[0] + tau*g1*S[0]), (a2_r*Z[1] + tau*g2*S[1]), (a3_r*Z[2] + tau*g3*S[2])]
        q_tau = sp.Poly(sp.expand(
            - p2**2 * W_tau[0]**3 * W_tau[2] + p2**4 * W_tau[0]**2 * W_tau[2]**2 - 2*p2*p4 * W_tau[0] * W_tau[2]**3 + p5 * W_tau[2]**4
            - p3 * W_tau[0]**2 * W_tau[1]**2 - p4h * W_tau[0] * W_tau[1]**3 + p3**2 * W_tau[1]**4
            + 2*p2**2*p3 * W_tau[0] * W_tau[1]**2 * W_tau[2] - 2*p3**2 * W_tau[0] * W_tau[1] * W_tau[2]**2
            - 2*p2*p4 * W_tau[1]**3 * W_tau[2] - p3*p4h * W_tau[1]**2 * W_tau[2]**2
            + (-p2**2*p3**2 + 2*p2*p4*fp_T) * W_tau[1] * W_tau[2]**3
        ), tau, modulus=p)
        th2 = (a1*a1 - 4) % p
        quot_tau, rem_tau = sp.div(q_tau, sp.Poly(tau**2 - th2, tau, modulus=p))
        print(f"  Sample {idx}: rem mod (tau^2 - (alpha^2-4)) = {rem_tau.as_expr()}, residual quadratic = {quot_tau.as_expr()}")

    # Test 4: DIRECTLY search for low-bidegree (dZ, dW) polynomials F(Z, W) vanishing on Gamma_{phi_7} (all pairs (Z, W') and (Z, W''))!
    print("\n--- Searching for low-bidegree equations F(Z, W) = 0 of Gamma_{phi_7} in P^2 x P^2 ---")
    pairs = []
    for Z, S, Wp, Wpp, _ in samples:
        pairs.append((Z, Wp))
        pairs.append((Z, Wpp))
    for dZ in range(1, 4):
        for dW in range(1, 4):
            mZ = [(i, j, dZ-i-j) for i in range(dZ+1) for j in range(dZ+1-i)]
            mW = [(i, j, dW-i-j) for i in range(dW+1) for j in range(dW+1-i)]
            nc = len(mZ) * len(mW)
            if len(pairs) < nc + 5:
                continue
            rows = []
            for Z, W in pairs[:nc + 30]:
                vZ = [pow(Z[0], e0, p) * pow(Z[1], e1, p) * pow(Z[2], e2, p) % p for e0, e1, e2 in mZ]
                vW = [pow(W[0], e0, p) * pow(W[1], e1, p) * pow(W[2], e2, p) % p for e0, e1, e2 in mW]
                rows.append([K((a*b) % p) for a in vZ for b in vW])
            dm = DomainMatrix(rows, (len(rows), nc), K)
            ns = dm.nullspace()
            if ns.shape[0] > 0:
                print(f"  bideg ({dZ}, {dW}): {ns.shape[0]} vanishing equations (out of {nc} mons)!")

explore_phi7_direct(197, 0, 1, 1, (0, 1))
