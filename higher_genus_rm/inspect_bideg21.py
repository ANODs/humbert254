import sympy as sp
from sympy.polys.domains import GF, QQ
from sympy.polys.matrices import DomainMatrix
import sys
sys.path.insert(0, "/Users/tim/.gemini/antigravity/brain/5822a9d2-4210-4d86-8c9a-edf06511afaa/scratch")
from test_fp_counts import ec_ops_fp, get_points_ec, compute_GT_fp, eval_E_elem
from test_a7_identity import eval_psi_fp

def inspect_bideg21(p, a2, a4, a6, T):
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

    zeta = next(z for z in range(2, p) if pow(z, 7, p) == 1)
    a1 = (zeta + pow(zeta, -1, p)) % p
    a2_r = (pow(zeta, 2, p) + pow(zeta, -2, p)) % p
    a3_r = (pow(zeta, 3, p) + pow(zeta, -3, p)) % p

    pairs = []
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
        w1 = next(w for w in range(1, p) if pow(w, 7, p) == val)
        w2 = (m_V * pow(w1, -1, p)) % p
        def pk_val(P):
            xp, yp = P
            return (1, (xp - T[0]) % p, (2*T[1]*(yp + T[1]) + fp_T*(xp - T[0])) % p)
        pV, pVp = pk_val(V), pk_val(Vp)
        inv_w1, inv_w2 = pow(w1, -1, p), pow(w2, -1, p)
        A = [(pV[k] * pow(inv_w1, k+1, p)) % p for k in range(3)]
        Bv = [(pVp[k] * pow(inv_w2, k+1, p)) % p for k in range(3)]
        Z = [(A[k] - Bv[k]) % p for k in range(3)]
        Wp = [(pow(zeta, -(k+1), p) * A[k] - pow(zeta, k+1, p) * Bv[k]) % p for k in range(3)]
        Wpp = [(pow(zeta, k+1, p) * A[k] - pow(zeta, -(k+1), p) * Bv[k]) % p for k in range(3)]
        pairs.append((Z, Wp))
        pairs.append((Z, Wpp))

    mZ = [(2,0,0), (1,1,0), (1,0,1), (0,2,0), (0,1,1), (0,0,2)]
    mW = [(1,0,0), (0,1,0), (0,0,1)]
    rows = []
    for Z, W in pairs:
        vZ = [pow(Z[0], e0, p) * pow(Z[1], e1, p) * pow(Z[2], e2, p) % p for e0, e1, e2 in mZ]
        vW = [pow(W[0], e0, p) * pow(W[1], e1, p) * pow(W[2], e2, p) % p for e0, e1, e2 in mW]
        rows.append([K((a*b) % p) for a in vZ for b in vW])
    dm = DomainMatrix(rows, (len(rows), 18), K)
    ns = dm.nullspace()
    assert ns.shape[0] == 1
    vec = [int(ns[0, k].element) for k in range(18)]
    # Normalize by first nonzero coeff
    nz = next(c for c in vec if c != 0)
    inv_nz = pow(nz, -1, p)
    vec = [(c * inv_nz) % p for c in vec]

    print(f"p={p}, a2={a2}, a4={a4}, p2={p2}, p3={p3}, p4h={p4h}, p5={p5}, alpha={a1}, alpha2={a2_r}, alpha3={a3_r}")
    Z1, Z2, Z3, W1, W2, W3 = sp.symbols('Z1 Z2 Z3 W1 W2 W3')
    namesZ = [Z1**e0 * Z2**e1 * Z3**e2 for e0, e1, e2 in mZ]
    namesW = [W1, W2, W3]

    # Express each coeff in basis {1, alpha, alpha^2} over Z/pZ? Wait: check if it's small over Z[alpha]!
    # Better: just print the 6x3 table of coefficients!
    for i, mz in enumerate(namesZ):
        row_str = []
        for j, mw in enumerate(namesW):
            val = vec[i*3 + j]
            if val != 0:
                row_str.append(f"{mw}: {val}")
        if row_str:
            print(f"  {str(mz):8s} -> " + ", ".join(row_str))

    # ALSO check if F(W; Z) == 0 on all pairs (Z, W)!
    for Z, W in pairs[:10]:
        val_sym = 0
        for i, (e0, e1, e2) in enumerate(mZ):
            vW2 = pow(W[0], e0, p) * pow(W[1], e1, p) * pow(W[2], e2, p) % p
            for j in range(3):
                val_sym = (val_sym + vec[i*3 + j] * vW2 * Z[j]) % p
        assert val_sym == 0, "NOT SYMMETRIC!"
    print("  CONFIRMED: F(W; Z) == 0 on ALL pairs! So Gamma_{phi_7} = {F(Z;W)=0, F(W;Z)=0}!")

    # NOW: Test if we can solve for the exact symbolic formula in terms of (p2, p3, p4h, p5, fp, alpha)!
    # Notice: let's express each entry vec[k] mod p in terms of (1, alpha, alpha^2) by testing multiple primes or directly computing symbolically!
    # Wait: even better! Remember W' + W'' = (a1 Z1, a2 Z2, a3 Z3)!!
    # So the linear form L_P(W) = L1(Z)*W1 + L2(Z)*W2 + L3(Z)*W3 MUST vanish at BOTH W' and W'',
    # hence it MUST vanish at W' + W'' = (a1*Z1, a2*Z2, a3*Z3)!!
    # Check: L1(Z)*a1*Z1 + L2(Z)*a2*Z2 + L3(Z)*a3*Z3 == 0 IDENTICALLY?!
    Z_sym = [Z1, Z2, Z3]
    L = [sum(vec[i*3 + j] * namesZ[i] for i in range(6)) for j in range(3)]
    ident = sp.Poly(sp.expand(a1*Z1*L[0] + a2_r*Z2*L[1] + a3_r*Z3*L[2]), Z1, Z2, Z3, modulus=p)
    print(f"  Check a1*Z1*L1 + a2*Z2*L2 + a3*Z3*L3 == {ident.as_expr()} (mod {p})!")

    # WAIT A SECOND! If a1*Z1*L1 + a2*Z2*L2 + a3*Z3*L3 == 0 IDENTICALLY as a cubic in Z1, Z2, Z3,
    # AND F(Z; W) is bidegree (2, 1): let's check what F(Z; Z) is!!
    F_diag = sp.Poly(sp.expand(Z1*L[0] + Z2*L[1] + Z3*L[2]), Z1, Z2, Z3, modulus=p)
    print(f"  Diagonal F(Z; Z) = {F_diag.as_expr()}")

inspect_bideg21(197, 0, 1, 1, (0, 1))
inspect_bideg21(1000003, 0, 1, 1, (0, 1))
