import sys, json, random, time, math
import sympy as sp
from fractions import Fraction

sys.path.insert(0, '/Users/tim/.gemini/antigravity/brain/f13a8663-245e-4d6d-b0ff-d2fe5cb8b67d/scratch/track1_kummer')
from step3_symbolic_M import HyperellipticJacDeg6, poly_eval, jac_to_kummer, proj_norm, nullspace_mod_p, poly_mul, poly_divmod, poly_xgcd
from symbolic_M_ab import M_ab, a as a_s, b as b_s, phi as phi_s, k1, k2, k3, k4
from obj2_scan_cm65_127bit import mul_OK65, conj_OK65, lll_4x4_fast, sqrt_mod

def hadamard(P, p):
    x, y, z, t = P
    t1 = (x + y) % p; t2 = (x - y) % p
    t3 = (z + t) % p; t4 = (z - t) % p
    return ((t1 + t3) % p, (t1 - t3) % p, (t2 + t4) % p, (t2 - t4) % p)

def mat_mul(A, B, p):
    return [[sum(A[i][k]*B[k][j] for k in range(4)) % p for j in range(4)] for i in range(4)]

def mat_vec(A, v, p):
    return tuple(sum(A[i][j]*v[j] for j in range(4)) % p for i in range(4))

def mat_inv(A, p):
    M = [list(A[i]) + [1 if i==j else 0 for j in range(4)] for i in range(4)]
    for c in range(4):
        piv = next(i for i in range(c, 4) if M[i][c] % p != 0)
        M[c], M[piv] = M[piv], M[c]
        inv = pow(M[c][c], -1, p)
        M[c] = [(x*inv)%p for x in M[c]]
        for i in range(4):
            if i != c and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [(M[i][j] - fac*M[c][j])%p for j in range(8)]
    return [row[4:] for row in M]

def poly_roots_cz(f, p, rng):
    def poly_monic(a):
        while a and a[-1] % p == 0: a.pop()
        if not a: return []
        inv = pow(a[-1], -1, p)
        return [(x * inv) % p for x in a]
    def poly_powmod(base, exp, modp):
        res = [1]; cur = base
        while exp:
            if exp & 1: _, res = poly_divmod(poly_mul(res, cur, p), modp, p)
            exp >>= 1
            if exp: _, cur = poly_divmod(poly_mul(cur, cur, p), modp, p)
        return res
    xp = poly_powmod([0, 1], p, f)
    xpmx = list(xp)
    if len(xpmx) < 2: xpmx += [0]*(2 - len(xpmx))
    xpmx[1] = (xpmx[1] - 1) % p
    while xpmx and xpmx[-1] == 0: xpmx.pop()
    g = f if not xpmx else poly_xgcd(f, xpmx, p)[0]
    if len(g) - 1 < len(f) - 1: return []
    roots = []
    stack = [poly_monic(g)]
    while stack:
        h = stack.pop()
        dh = len(h) - 1
        if dh == 0: continue
        if dh == 1: roots.append((-h[0]) % p); continue
        while True:
            c = rng.randrange(0, p)
            t = poly_powmod([c, 1], (p - 1) // 2, h)
            if not t: continue
            t[0] = (t[0] - 1) % p
            while t and t[-1] == 0: t.pop()
            if not t: continue
            d, _, _ = poly_xgcd(h, t, p)
            if 0 < len(d) - 1 < dh:
                q, _ = poly_divmod(h, d, p)
                stack.append(poly_monic(d)); stack.append(poly_monic(q))
                break
    return sorted(roots)

def fast_row0_phi(av, bv, phiv, k, p):
    """Exact direct cubic Row 0 of M_ab(k) mod p (with Row 3 fallback if Row 0 vanishes)."""
    k1v, k2v, k3v, k4v = k
    # Evaluate Row 0 directly (ultra-sparse 30 terms!)
    k1_2 = (k1v*k1v) % p; k2_2 = (k2v*k2v) % p; k3_2 = (k3v*k3v) % p; k4_2 = (k4v*k4v) % p
    k1k2 = (k1v*k2v) % p; k1k3 = (k1v*k3v) % p; k2k3 = (k2v*k3v) % p
    k2k4 = (k2v*k4v) % p; k3k4 = (k3v*k4v) % p
    m0 = (k1_2*(k4v + 10*av*k2v) + 4*k2v*(k1k3 - k2_2 - k2k3)) % p
    m1 = (k1v*(-4*bv*k1_2 - 4*av*(phiv+3)*k1k3 + 2*av*(3*phiv-1)*k2_2 + (phiv-1)*k2k4 - 4*(phiv+2)*k3_2)
          + 4*(phiv+1)*k2k3*(k2v + k3v)) % p
    m2 = (k2v*(-4*bv*(phiv+1)*k1_2 - 2*av*(phiv-2)*(k1k3 + k2_2) - phiv*k2k4 - 4*(phiv+1)*k3_2)
          + (phiv+2)*k1k3*k4v) % p
    m3 = (k1v*(8*av*bv*(2*phiv+1)*k1_2 + 8*(5*av*av*(phiv+1) + 2*bv*phiv)*k1k3
               - 8*(5*av*av*phiv - 2*bv)*k2_2 + 16*bv*k2k3 - 10*av*(phiv-1)*k2k4
               + 8*av*(7*phiv+6)*k3_2 + (1-phiv)*k4_2)
          + k3v*(-8*av*(3*phiv+4)*k2_2 - 16*av*(2*phiv+1)*k2k3 - 4*k2k4
                 + 16*(phiv+1)*k3_2 - 4*(phiv+1)*k3k4)) % p
    if (m0, m1, m2, m3) != (0, 0, 0, 0):
        return (m0, m1, m2, m3)
    # Fallback to sympy eval of Row 3
    return tuple(int(M_ab[3][j].subs({a_s: av, b_s: bv, phi_s: phiv, k1: k1v, k2: k2v, k3: k3v, k4: k4v})) % p for j in range(4))

def gauss_reduce_2d(v1, v2):
    """Exact Gauss 2D lattice basis reduction."""
    def norm2(v): return v[0]*v[0] + v[1]*v[1]
    def dot(u, v): return u[0]*v[0] + u[1]*v[1]
    if norm2(v2) < norm2(v1): v1, v2 = v2, v1
    while True:
        # round(dot(v1, v2) / norm2(v1))
        n1 = norm2(v1)
        d = dot(v1, v2)
        mu = (2*d + n1) // (2*n1) if d >= 0 else -((-2*d + n1) // (2*n1))
        v2 = (v2[0] - mu*v1[0], v2[1] - mu*v1[1])
        if norm2(v2) >= norm2(v1):
            break
        v1, v2 = v2, v1
    return v1, v2

def certify_candidate(c):
    t0 = time.time()
    p = (1 << 127) - c
    assert sp.isprime(p)
    print(f"\n=====================================================================")
    print(f"CERTIFYING CANDIDATE c = {c}  =>  p = 2^127 - {c} = {p}")
    print(f"  p.bit_length() = {p.bit_length()}, p mod 4 = {p%4}, p mod 5 = {p%5}")

    # 1. Exact CM65 Weil number pi1
    s5 = sqrt_mod(5, p); inv2 = (p+1)>>1; rw = ((1+s5)*inv2)%p
    reta = sqrt_mod((-39+13*rw)%p, p); rth = ((rw+reta)*inv2)%p; rwth = (rw*rth)%p
    r2_w = (1-rw)%p; r2_th = (-rw+rw*rth)%p; r2_wth = (1-rth)%p
    id1 = pow((rw-r2_w)%p, -1, p)
    c1_2 = (-(rth-r2_th)*id1)%p; c0_2 = (-rw*c1_2 - rth)%p
    c1_3 = (-(rwth-r2_wth)*id1)%p; c0_3 = (-rw*c1_3 - rwth)%p
    Bred = lll_4x4_fast([[p,0,0,0],[0,p,0,0],[c0_2,c1_2,1,0],[c0_3,c1_3,0,1]])
    pi1 = next(tuple(r) for r in Bred if mul_OK65(tuple(r), conj_OK65(tuple(r))) == (p,0,0,0))
    c_pi = conj_OK65(pi1)
    u_w = pi1[0] + c_pi[0]
    v_w = pi1[1] + c_pi[1]
    Np = (p+1-u_w)**2 - (p+1-u_w)*v_w - v_w**2
    Nm = (p+1+u_w)**2 + (p+1+u_w)*v_w - v_w**2
    assert Np % 16 == 0 and Nm % 16 == 0
    qp, qm = Np // 16, Nm // 16
    assert sp.isprime(qp) and sp.isprime(qm)
    print(f"  Np = 16 * qp (qp bits={qp.bit_length()}, prime=True)")
    print(f"  Nm = 16 * qm (qm bits={qm.bit_length()}, prime=True)")

    # 2. Curve parameters (a, b) = (247/250, 84669/100000) mod p
    av = (247 * pow(250, -1, p)) % p
    bv = (84669 * pow(100000, -1, p)) % p
    # Two choices of phi in F_p satisfying phi^2 + phi - 1 == 0 mod p:
    phiv_1 = ((s5 - 1) * inv2) % p
    phiv_2 = ((-s5 - 1) * inv2) % p
    assert (phiv_1*phiv_1 + phiv_1 - 1) % p == 0
    assert (phiv_2*phiv_2 + phiv_2 - 1) % p == 0
    Fz = [(5*av*av - 4*bv)%p, (-4*bv)%p, 0, (10*av)%p, 0, (-4)%p, 1]

    rng = random.Random(20261211)
    roots = poly_roots_cz(Fz, p, rng)
    assert len(roots) == 6, f"Expected 6 roots, got {len(roots)}!"
    print(f"  6 F_p-rational Weierstrass roots verified!")

    # 3. Construct exact isomorphism T: K_{E,T} -> K_can!
    J = HyperellipticJacDeg6(Fz, p)
    pts = []
    while len(pts) < 10:
        z = rng.randrange(1, p)
        y = sqrt_mod(poly_eval(Fz, z, p), p)
        if y is not None and y != 0:
            pts.append((z, y))
    sample_Ds = [J.add(J.point_minus_inf_minus(*pts[i]), J.point_minus_inf_plus(*pts[j]))
                 for i in range(len(pts)) for j in range(i+1, len(pts))]
    def two_tors(i, j): return J.add(J.point_minus_inf_minus(roots[i], 0), J.point_minus_inf_plus(roots[j], 0))
    def find_T(T_div):
        rows = []
        for D in sample_Ds[:12]:
            kP = proj_norm(jac_to_kummer(D, Fz, p), p)
            kPT = proj_norm(jac_to_kummer(J.add(D, T_div), Fz, p), p)
            piv = next(i for i in range(4) if kPT[i] != 0)
            for j in range(4):
                if j == piv: continue
                row = [0]*16
                for col in range(4):
                    row[j*4+col] = (kPT[piv]*kP[col]) % p
                    row[piv*4+col] = (-kPT[j]*kP[col]) % p
                rows.append(row)
        basis = nullspace_mod_p(rows, 16, p)
        assert len(basis) == 1
        M = [basis[0][i*4:(i+1)*4] for i in range(4)]
        M2 = mat_mul(M, M, p)
        s_root = sqrt_mod(M2[0][0], p)
        assert s_root is not None
        inv_s = pow(s_root, -1, p)
        return [[(x*inv_s)%p for x in row] for row in M]

    M1 = find_T(two_tors(0, 1))
    M2 = find_T(two_tors(2, 3))
    MS1 = find_T(two_tors(0, 2))
    MS2 = find_T(two_tors(0, 4))
    assert mat_mul(M1, M2, p) == mat_mul(M2, M1, p)

    rows_U = []
    for s1, s2 in [(1,1), (1,-1), (-1,1), (-1,-1)]:
        eqs = []
        for r_i in range(4):
            eqs.append([(M1[c][r_i] - (s1 if c==r_i else 0)) % p for c in range(4)])
            eqs.append([(M2[c][r_i] - (s2 if c==r_i else 0)) % p for c in range(4)])
        ns = nullspace_mod_p(eqs, 4, p)
        assert len(ns) == 1
        rows_U.append(ns[0])
    U_inv = mat_inv(rows_U, p)
    P1 = mat_mul(mat_mul(rows_U, MS1, p), U_inv, p)
    P2 = mat_mul(mat_mul(rows_U, MS2, p), U_inv, p)
    lam0 = 1; lam3 = P1[0][3]; lam2 = P2[0][2]; lam1 = (lam3 * pow(P2[1][3], -1, p)) % p

    T_mat = None
    for sgn1 in (1, -1):
        for sgn2 in (1, -1):
            for sgn3 in (1, -1):
                lams = [lam0, (sgn1*lam1)%p, (sgn2*lam2)%p, (sgn3*lam3)%p]
                U_sc = [[(lams[i]*rows_U[i][j])%p for j in range(4)] for i in range(4)]
                H_mat = [[1,1,1,1],[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]]
                T_cand = mat_mul(H_mat, U_sc, p)
                O_cand = mat_vec(T_cand, (0, 0, 0, 1), p)
                if 0 in O_cand: continue
                dual_cand = hadamard(tuple((x*x)%p for x in O_cand), p)
                if 0 in dual_cand: continue
                inv_d = [pow(x, -1, p) for x in dual_cand]
                inv_o = [pow(x, -1, p) for x in O_cand]
                def dbl_c(P):
                    u = hadamard(tuple((x*x)%p for x in P), p)
                    v = tuple((u[i]*u[i]*inv_d[i])%p for i in range(4))
                    w = hadamard(v, p)
                    return tuple((w[i]*inv_o[i])%p for i in range(4))
                ok = True
                for idx in range(5):
                    D1 = sample_Ds[idx]
                    P1c = mat_vec(T_cand, jac_to_kummer(D1, Fz, p), p)
                    P2e = proj_norm(mat_vec(T_cand, jac_to_kummer(J.add(D1, D1), Fz, p), p), p)
                    if proj_norm(dbl_c(P1c), p) != P2e: ok = False; break
                if ok:
                    T_mat = T_cand; O_can = O_cand; dual_sq = dual_cand
                    inv_dual = inv_d; inv_O = inv_o
                    break
            if T_mat: break
        if T_mat: break
    assert T_mat is not None
    T_inv = mat_inv(T_mat, p)
    O_norm = proj_norm(O_can, p)
    print(f"  K_can isomorphism T verified! O_can = {O_can}")

    # Fast Kummer arithmetic on K_can!
    def kcan_dbl(P):
        u = hadamard(tuple((x*x)%p for x in P), p)
        v = tuple((u[i]*u[i]*inv_dual[i])%p for i in range(4))
        w = hadamard(v, p)
        return tuple((w[i]*inv_O[i])%p for i in range(4))

    def kcan_dadd_aff(P, Q, inv_PmQ):
        uP = hadamard(tuple((x*x)%p for x in P), p)
        uQ = hadamard(tuple((x*x)%p for x in Q), p)
        v = tuple((uP[i]*uQ[i]*inv_dual[i])%p for i in range(4))
        w = hadamard(v, p)
        return tuple((w[i]*inv_PmQ[i])%p for i in range(4))

    def kcan_smul(m, P):
        if m == 0: return O_can
        if m == 1: return P
        inv_P = [pow(x, -1, p) for x in P]
        R0 = O_can
        R1 = P
        for bit in bin(m)[2:]:
            if bit == '0':
                R1 = kcan_dadd_aff(R0, R1, inv_P)
                R0 = kcan_dbl(R0)
            else:
                R0 = kcan_dadd_aff(R0, R1, inv_P)
                R1 = kcan_dbl(R1)
        return R0

    # 4. Identify EXACT order N of X_{a,b} vs N' of twist X'_{a,b} directly on K_can!
    P0_k = proj_norm(jac_to_kummer(sample_Ds[0], Fz, p), p)
    P0 = proj_norm(mat_vec(T_mat, P0_k, p), p)
    rNp = proj_norm(kcan_smul(Np, P0), p)
    rNm = proj_norm(kcan_smul(Nm, P0), p)
    print(f"  [Np]P0 == O? {rNp == O_norm},  [Nm]P0 == O? {rNm == O_norm}")
    assert (rNp == O_norm) != (rNm == O_norm)
    if rNp == O_norm:
        N_curve, q_curve, N_twist, q_twist = Np, qp, Nm, qm
        # pi + bar(pi) = u_w + v_w*w, so (p + 1 - u_w) - v_w*w = 0 on J(F_p)!
        # Note w = (1 + sqrt(5))/2 = 1 + phi (where phi = (-1+sqrt(5))/2 satisfies phi^2+phi-1=0)!
        # Wait: u_w + v_w*w = u_w + v_w*(1 + phi) = (u_w + v_w) + v_w*phi!
        u_phi = u_w + v_w
        v_phi = v_w
    else:
        N_curve, q_curve, N_twist, q_twist = Nm, qm, Np, qp
        u_phi = -(u_w + v_w)
        v_phi = -v_w

    print(f"  *** CERTIFIED EXACT GROUP ORDERS ***")
    print(f"      #Jac(X)(F_p)  = N  = 16 * q  (q  = {q_curve.bit_length()}-bit prime)")
    print(f"      #Jac(X')(F_p) = N' = 16 * q' (q' = {q_twist.bit_length()}-bit prime)")

    # 5. Construct exact prime-order base point G = [16]P0 and verify [q]G = O, G != O!
    G = proj_norm(kcan_smul(16, P0), p)
    assert G != O_norm
    assert proj_norm(kcan_smul(q_curve, G), p) == O_norm
    print(f"  Base point G = [16]P0 verified: G != O and [q]G == O!")

    # 6. Verify exact cubic RM phi(G) == [lambda]G and pick the exact sign of phi in F_p!
    # From (p + 1 - u_phi)P - v_phi*phi(P) = 0 on J(F_p):
    #   lambda_cand = (p + 1 - u_phi) * inv(v_phi) mod q  (or its conjugate -1 - lambda_cand mod q!)
    lam_1 = ((p + 1 - u_phi) * pow(v_phi % q_curve, -1, q_curve)) % q_curve
    lam_2 = (-1 - lam_1) % q_curve
    assert (lam_1*lam_1 + lam_1 - 1) % q_curve == 0
    assert (lam_2*lam_2 + lam_2 - 1) % q_curve == 0

    G_k = proj_norm(mat_vec(T_inv, G, p), p)
    phi1_G = proj_norm(mat_vec(T_mat, fast_row0_phi(av, bv, phiv_1, G_k, p), p), p)
    phi2_G = proj_norm(mat_vec(T_mat, fast_row0_phi(av, bv, phiv_2, G_k, p), p), p)
    lam1_G = proj_norm(kcan_smul(lam_1, G), p)
    lam2_G = proj_norm(kcan_smul(lam_2, G), p)

    # Check which (phiv, lam) pair matches!
    matched_phi = None
    for pname, pv, pG in [("phi_1", phiv_1, phi1_G), ("phi_2", phiv_2, phi2_G)]:
        for lname, lv, lG in [("lam_1", lam_1, lam1_G), ("lam_2", lam_2, lam2_G)]:
            if pG == lG:
                print(f"  EXACT EIGENVECTOR VERIFIED: {pname}(G) == [{lname}]G on K_can!")
                if matched_phi is None:
                    matched_phi = (pv, lv)
    assert matched_phi is not None, "phi(G) did not match [lambda]G!"
    phi_chosen, lam_chosen = matched_phi

    # Also double-check on a second random point G2 = [16]P1 and verify phi(P+Q) linearity!
    P1_k = proj_norm(jac_to_kummer(sample_Ds[3], Fz, p), p)
    G2 = proj_norm(kcan_smul(16, proj_norm(mat_vec(T_mat, P1_k, p), p)), p)
    assert G2 != O_norm and proj_norm(kcan_smul(q_curve, G2), p) == O_norm
    G2_k = proj_norm(mat_vec(T_inv, G2, p), p)
    phi_G2 = proj_norm(mat_vec(T_mat, fast_row0_phi(av, bv, phi_chosen, G2_k, p), p), p)
    assert phi_G2 == proj_norm(kcan_smul(lam_chosen, G2), p)
    print(f"  Second independent base point G2 verified: [q]G2 == O and phi(G2) == [lambda]G2!")

    # Also verify a TWIST point G_tw on the quadratic twist X'_{a,b} directly on K_can!
    # Pick z such that Fz(z) is a NON-SQUARE mod p -> degree-2 divisor with u(Z) = Z^2 + ...?
    # Even simpler: pick quadratic twist d_tw (non-square mod p) and construct a degree-2 divisor on d_tw * Y^2 = Fz(Z)!
    # A point on K_can with random (x1, x2) where u(Z) = Z^2 - s1*Z + s2 has Fz(Z) mod u(Z) = d_tw * v(Z)^2!
    # Simpler: pick two points (z1, sqrt(Fz(z1)/d_tw)), (z2, sqrt(Fz(z2)/d_tw)) on the twist J_tw = HyperellipticJacDeg6(d_tw*Fz, p) ->
    # Wait: d_tw * Fz is non-monic, OR just pick a random K_can point by solving K_can quartic?
    # Even cleaner: find a random point on the Cassels-Flynn Kummer K_{E,T} with k1=1, random k2, k3 and solve quadratic K2*k4^2 + K1*k4 + K0 = 0!
    # Half of all F_p-points on K_{E,T} lift to J(F_p) and half lift to J'(F_p)!!
    f0, f1, _, f3, _, f5, _ = Fz
    tw_verified = False
    for _ in range(50):
        k2v = rng.randrange(1, p); k3v = rng.randrange(1, p); k1v = 1
        K2 = (k2v*k2v - 4*k3v) % p
        K1 = (-2*(2*f0 + f1*k2v + f3*k2v*k3v + f5*k2v*k3v*k3v + 2*k3v**3)) % p
        K0 = (f1*f1 - 4*f0*f3*k2v - 2*f1*f3*k3v + 4*f0*f5*k2v*k3v + (f3*f3 + 2*f1*f5 - 4*f0)*k3v*k3v
              - 4*f0*f5*k2v**3 + (8*f0 - 4*f1*f5)*k2v*k2v*k3v + 4*f1*k2v*k3v*k3v - 2*f3*f5*k3v**3
              - 4*f0*k2v**4 - 4*f1*k2v**3*k3v - 4*f3*k2v*k3v**3 + f5*f5*k3v**4) % p
        disc_k = (K1*K1 - 4*K2*K0) % p
        sq_k = sqrt_mod(disc_k, p)
        if sq_k is None or K2 == 0: continue
        k4v = ((-K1 + sq_k) * pow((2*K2)%p, -1, p)) % p
        Ptw = proj_norm(mat_vec(T_mat, (1, k2v, k3v, k4v), p), p)
        if proj_norm(kcan_smul(N_twist, Ptw), p) == O_norm and proj_norm(kcan_smul(N_curve, Ptw), p) != O_norm:
            Gtw = proj_norm(kcan_smul(16, Ptw), p)
            assert Gtw != O_norm and proj_norm(kcan_smul(q_twist, Gtw), p) == O_norm
            print(f"  TWIST VERIFIED DIRECTLY ON K_can: found P_tw in J'(F_p), [N']P_tw == O, G_tw = [16]P_tw has exact prime order q'!")
            tw_verified = True
            break
    assert tw_verified

    # 7. Gauss-reduced 2D GLV lattice basis (b1, b2) for x0 + x1*lam == 0 mod q!
    b1, b2 = gauss_reduce_2d((q_curve, 0), (-lam_chosen, 1))
    assert (b1[0] + b1[1]*lam_chosen) % q_curve == 0
    assert (b2[0] + b2[1]*lam_chosen) % q_curve == 0
    assert abs(b1[0]*b2[1] - b1[1]*b2[0]) == q_curve
    print(f"  Gauss-reduced 2D GLV basis:")
    print(f"    b1 = {b1} (bits: {abs(b1[0]).bit_length()}, {abs(b1[1]).bit_length()})")
    print(f"    b2 = {b2} (bits: {abs(b2[0]).bit_length()}, {abs(b2[1]).bit_length()})")

    # Verify 100 random Babai decompositions!
    det = b1[0]*b2[1] - b1[1]*b2[0]
    max_half_bits = 0
    for _ in range(100):
        k_rand = rng.randrange(1, q_curve)
        # Solve k_rand*(1, 0) = alpha*b1 + beta*b2 => alpha = k_rand*b2[1]/det, beta = -k_rand*b1[1]/det
        def rdiv(num, den):
            if den < 0: num, den = -num, -den
            return (2*num + den) // (2*den) if num >= 0 else -((-2*num + den) // (2*den))
        c1 = rdiv(k_rand * b2[1], det)
        c2 = rdiv(-k_rand * b1[1], det)
        k0 = k_rand - c1*b1[0] - c2*b2[0]
        k1v = -c1*b1[1] - c2*b2[1]
        assert (k0 + k1v*lam_chosen - k_rand) % q_curve == 0
        max_half_bits = max(max_half_bits, abs(k0).bit_length(), abs(k1v).bit_length())
    print(f"  100 random Babai decompositions verified! Max half-scalar bit-length = {max_half_bits} bits!")

    # 8. Security checks: embedding degree (MOV/Frey-Ruck) for d <= 200!
    cur_p = 1
    for d in range(1, 201):
        cur_p = (cur_p * p) % q_curve
        assert cur_p != 1, f"Small embedding degree d={d}!"
    cur_pt = 1
    for d in range(1, 201):
        cur_pt = (cur_pt * p) % q_twist
        assert cur_pt != 1, f"Small twist embedding degree d={d}!"
    print(f"  MOV / Frey-Ruck security verified: embedding degree > 200 on BOTH curve and twist!")
    print(f"  Certification completed in {time.time()-t0:.2f}s!")

    return {
        "name": "Humbert254",
        "construction": "Exact C4 quartic CM over Q(sqrt(5)) with Aut(X) = {+/-1}, K = Q[x]/(x^4 + 65x^2 + 845), disc(O_K) = 5^3 * 13^2 = 21125",
        "prime": {
            "c_crandall": c,
            "formula": f"2^127 - {c}",
            "p": str(p),
            "p_hex": hex(p),
            "bit_length": p.bit_length(),
            "p_mod_4": p % 4,
            "p_mod_5": p % 5,
        },
        "curve_ab": {
            "a_rational": "247/250",
            "b_rational": "84669/100000",
            "a": str(av),
            "b": str(bv),
            "phi": str(phi_chosen),
            "F_Z_coeffs_low_to_high": [str(x) for x in Fz],
            "weierstrass_roots": [str(x) for x in roots],
        },
        "kummer_can": {
            "O_can": [str(x) for x in O_can],
            "dual_sq": [str(x) for x in dual_sq],
            "T_mat": [[str(x) for x in row] for row in T_mat],
            "T_inv": [[str(x) for x in row] for row in T_inv],
        },
        "group_order": {
            "N": str(N_curve),
            "cofactor_h": 16,
            "q": str(q_curve),
            "q_hex": hex(q_curve),
            "q_bits": q_curve.bit_length(),
            "N_twist": str(N_twist),
            "cofactor_h_twist": 16,
            "q_twist": str(q_twist),
            "q_twist_bits": q_twist.bit_length(),
            "frobenius_pi_OK65": list(pi1),
            "trace_u_phi": str(u_phi),
            "trace_v_phi": str(v_phi),
            "trace_relation": "(p + 1 - u_phi)P - v_phi*phi(P) = O (up to phi <-> -1-phi)",
        },
        "glv": {
            "lambda": str(lam_chosen),
            "lambda_hex": hex(lam_chosen),
            "babai_b1": [str(b1[0]), str(b1[1])],
            "babai_b2": [str(b2[0]), str(b2[1])],
            "max_half_scalar_bits": max_half_bits,
        },
        "base_point": {
            "G_can": [str(x) for x in G],
            "G_cf": [str(x) for x in G_k],
            "order": str(q_curve),
            "verified_qG_eq_O": True,
            "verified_phiG_eq_lambdaG": True,
        },
        "security": {
            "automorphism_group": "{+/-1} (order 2, no extra roots of unity)",
            "embedding_degree_gt_200": True,
            "twist_embedding_degree_gt_200": True,
            "rho_security_bits_curve": round(math.log2(q_curve) / 2, 2),
            "rho_security_bits_twist": round(math.log2(q_twist) / 2, 2),
        }
    }

res1 = certify_candidate(14261539)
res2 = certify_candidate(14420319)

# Choose the one with 251-bit prime on the curve itself (or smaller c if tied)!
best = res1 if res1["group_order"]["q_bits"] >= res2["group_order"]["q_bits"] else res2
print(f"\nSELECTED PRIMARY CURVE: p = 2^127 - {best['prime']['c_crandall']} (q={best['group_order']['q_bits']}b, q'={best['group_order']['q_twist_bits']}b)")

with open('/Users/tim/Documents/GitHub/BTC/research/humbert254/curve_gen/humbert254_params.json', 'w') as f:
    json.dump(best, f, indent=2)
with open('/Users/tim/Documents/GitHub/BTC/research/humbert254/curve_gen/humbert254_alt_params.json', 'w') as f:
    json.dump(res2 if best is res1 else res1, f, indent=2)
print("Saved humbert254_params.json and humbert254_alt_params.json!")
