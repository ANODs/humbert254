import sympy as sp
from sympy.polys.domains import GF, QQ
from sympy.polys.matrices import DomainMatrix
import sys
sys.path.insert(0, "/Users/tim/.gemini/antigravity/brain/5822a9d2-4210-4d86-8c9a-edf06511afaa/scratch")
from test_fp_counts import ec_ops_fp, get_points_ec, compute_GT_fp, eval_E_elem
from test_a7_identity import eval_psi_fp

def get_bideg21_over_Zalpha(a2, a4, a6, T, p=491):
    # Note: 491 % 7 == 1! Wait: 491 = 70*7 + 1, is 491 prime? Let's use p=29, 43, 71, 113, 197, 211, 239, 281, 337, 379, 421, 449, 463, 491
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

    # All 3 roots of x^3 + x^2 - 2x - 1 = 0 mod p
    zeta = next(z for z in range(2, p) if pow(z, 7, p) == 1)
    # Use all 3 roots a1, a2_r, a3_r (corresponding to zeta, zeta^2, zeta^3)
    roots_z = [zeta, pow(zeta, 2, p), pow(zeta, 3, p)]
    mZ = [(2,0,0), (1,1,0), (1,0,1), (0,2,0), (0,1,1), (0,0,2)]
    mW = [(1,0,0), (0,1,0), (0,0,1)]

    # Collect (A, Bv, Z) samples once
    base_pts = []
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
        base_pts.append((A, Bv, Z))

    vecs_by_root = []
    alphas = []
    for zt in roots_z:
        al = (zt + pow(zt, -1, p)) % p
        alphas.append(al)
        rows = []
        for A, Bv, Z in base_pts[:25]:
            Wp = [(pow(zt, -(k+1), p) * A[k] - pow(zt, k+1, p) * Bv[k]) % p for k in range(3)]
            Wpp = [(pow(zt, k+1, p) * A[k] - pow(zt, -(k+1), p) * Bv[k]) % p for k in range(3)]
            vZ = [pow(Z[0], e0, p) * pow(Z[1], e1, p) * pow(Z[2], e2, p) % p for e0, e1, e2 in mZ]
            for W in (Wp, Wpp):
                vW = [W[0], W[1], W[2]]
                rows.append([K((a*b) % p) for a in vZ for b in vW])
        dm = DomainMatrix(rows, (len(rows), 18), K)
        ns = dm.nullspace()
        assert ns.shape[0] == 1
        vec = [int(ns[0, k].element) for k in range(18)]
        # Normalize so coeff of Z1^2*W3 (index 0*3 + 2 = 2) is 1!
        inv0 = pow(vec[2], -1, p)
        vec = [(c * inv0) % p for c in vec]
        vecs_by_root.append(vec)

    # Interpolate each coeff as c0 + c1*alpha + c2*alpha^2 mod p using Vandermonde on alphas!
    Vmat = sp.Matrix([[1, al, (al*al) % p] for al in alphas])
    Vinv = Vmat.inv_mod(p)

    # Scale by p2^2? Wait: let's see what rational numbers c0, c1, c2 are!
    # In Q_{E,T}, Z1^3 Z3 has coeff -p2^2, Z1^2 Z2^2 has coeff -p3, Z2^4 has p3^2, etc.
    # Let's check with p = 1009 (1009 = 144*7 + 1, prime!) so small integers / rationals are unmistakable!
    def to_signed(x):
        return x - p if x > p // 2 else x

    names = []
    for e0, e1, e2 in mZ:
        for wj in range(1, 4):
            names.append(f"Z1^{e0} Z2^{e1} Z3^{e2} W{wj}")

    print(f"\n=== Curve a2={a2}, a4={a4} (p={p}) | p2={p2}, p3={to_signed(p3)}, p4h={to_signed(p4h)}, p5={to_signed(p5)} ===")
    # Also multiply by p2^2 (or p2^4? let's test)
    res_poly = {}
    for idx in range(18):
        vals = sp.Matrix([vecs_by_root[r][idx] for r in range(3)])
        abc = [int(x) % p for x in (Vinv * vals)]
        if any(x != 0 for x in abc):
            res_poly[names[idx]] = abc
            # Try rational reconstruction for small denom
            def rat_rec(v):
                for d in range(1, 200):
                    num = (v * d) % p
                    if num > p // 2: num -= p
                    if abs(num) < 4000:
                        return sp.Rational(num, d)
                return f"({to_signed(v)} mod {p})"
            print(f"  {names[idx]:18s} : {[rat_rec(x) for x in abc]}")

# Check 1009 is prime and 1009 % 7 == 1
assert sp.isprime(1009) and 1009 % 7 == 1
get_bideg21_over_Zalpha(0, 1, 1, (0, 1), p=1009)
get_bideg21_over_Zalpha(1, 0, 1, (0, 1), p=1009)
get_bideg21_over_Zalpha(-1, 0, 1, (0, 1), p=1009)
get_bideg21_over_Zalpha(1, 1, 1, (0, 1), p=1009)
