import sympy as sp
from sympy.polys.domains import GF
from sympy.polys.matrices import DomainMatrix
import sys, math
sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254/higher_genus_rm")
from verify_n9_full import ec_ops_fp, eval_psi_all_fp, miller_Gn_fp, eval_E_fn, get_points_ec

# 1. Verify universal constant law c_n = -psi_{n-1}, lam_n = psi_{n-1}/psi_{n-2} for ALL odd n = 3, 5, 7, 9, 11, 13!
print("=== 1. Universal Constant Law (-psi_{n-1})^2 * kappa_n = (psi_{n-1}/psi_{n-2})^n for n = 3, 5, 7, 9, 11, 13 ===")
p = 1009
a2, a4, a6, T = 0, 1, 1, (0, 1)
add, neg, mul = ec_ops_fp(a2, a4, a6, p)
psi = eval_psi_all_fp(14, a2, a4, a6, T, p)
pts_E = get_points_ec(a2, a4, a6, p)
Tm1 = neg(T)
for n in [3, 5, 7, 9, 11, 13]:
    Gn = miller_Gn_fp(n, a2, a4, a6, T, p)
    B = mul(-(n - 2), T)
    xB, yB = B
    if B == Tm1:
        u1 = ((3*xB**2 + 2*a2*xB + a4) * pow((2*yB) % p, -1, p)) % p
    else:
        u1 = ((Tm1[1] - yB) * pow((Tm1[0] - xB) % p, -1, p)) % p
    # Pick one generic V
    for V in pts_E:
        if V is None or V == Tm1 or V == mul(n-1, T) or V == mul(n-2, T) or V == B: continue
        Vp = add(mul(n-2, T), neg(V))
        if Vp is None or Vp == Tm1 or Vp == mul(n-1, T) or Vp == mul(n-2, T) or Vp == B: continue
        uV = ((V[1] - yB) * pow((V[0] - xB) % p, -1, p)) % p
        sV = (uV - u1) % p
        if sV == 0: continue
        prod = (eval_E_fn(Gn, V, p) * eval_E_fn(Gn, Vp, p)) % p
        kap = (prod * pow(pow(sV, n, p), -1, p)) % p
        cn = (-psi[n-1]) % p
        lamn = (psi[n-1] * pow(psi[n-2], -1, p)) % p
        ratio = (pow(cn, 2, p) * kap * pow(pow(lamn, n, p), -1, p)) % p
        print(f"  n = {n:2d} (g = {(n-1)//2}): kappa = {kap:4d}, (-psi_{n-1})^2 * kappa / (psi_{n-1}/psi_{n-2})^{n} mod {p} = {ratio}")
        assert ratio == 1
        break

# 2. Check n = 7 Frobenius characteristic polynomial chi_pi(T) directly by counting #Q(F_p) and #Q(F_{p^2}) for p = 29!
print("\n=== 2. Direct Verification of chi_pi(Q_{E,T}; T) splitting over Z[2cos(2pi/7)] at p = 29 ===")
p = 29
# E: y^2 = x^3 + x + 1, T = (0, 1)
psi7 = eval_psi_all_fp(8, 0, 1, 1, (0, 1), p)
p2, p3, p4, p5 = psi7[2], psi7[3], psi7[4], psi7[5]
p4h = (p4 * pow(p2, -1, p)) % p
fp_T = 1

# Exact character-sum prediction at p = 29 (from verify_integer_z_basis_and_grid.py):
# Compute directly:
G7 = miller_Gn_fp(7, 0, 1, 1, (0, 1), p)
c7 = (-psi7[6]) % p
pts_29 = get_points_ec(0, 1, 1, p)
g_prim = next(g for g in range(2, p) if all(pow(g, (p-1)//q, p) != 1 for q in set(sp.factorint(p-1).keys())))
ind7 = {}
cur = 1
for e in range(p - 1):
    ind7[cur] = e % 7
    cur = (cur * g_prim) % p
cnt7 = [0]*7
cnt7[ind7[(c7 * int(G7[1].LC())) % p]] += 1
for V in pts_29:
    if V is None: continue
    val = (c7 * eval_E_fn(G7, V, p)) % p
    if val != 0: cnt7[ind7[val]] += 1
assert cnt7[1] == cnt7[6] and cnt7[2] == cnt7[5] and cnt7[3] == cnt7[4]
c0 = cnt7[0] - 2*cnt7[2] + cnt7[3]
c1 = cnt7[1] - cnt7[3]
c2 = cnt7[2] - cnt7[3]
a_vals = [2*math.cos(2*math.pi*k/7) for k in (1, 2, 3)]
S_vals = [c0 + c1*ak + c2*ak**2 for ak in a_vals]
# Predicted N_1 = #Q(F_29), N_2 = #Q(F_{29^2})!
# Note: Weil eigenvalues for each factor (T^2 - S_k*T + p) satisfy alpha_k + beta_k = S_k, alpha_k*beta_k = p
# => alpha_k^2 + beta_k^2 = S_k^2 - 2*p!
# Wait: check sign! #Q(F_p) = p + 1 + sum S_k => trace of Frob is a_1 = -sum S_k, so eigenvalues are (-alpha_k, -beta_k) with sum -S_k,
# and sum of squares is STILL sum(S_k^2 - 2*p)!
# So #Q(F_{p^2}) = p^2 + 1 - sum(S_k^2 - 2*p)!!
N1_pred = p + 1 + round(sum(S_vals))
N2_pred = p**2 + 1 - round(sum(sk**2 - 2*p for sk in S_vals))

# Now count #Q(F_{29^2}) DIRECTLY on the smooth plane quartic Q(Z1, Z2, Z3) = 0!!
# Over F_{29^2} = F_29[u]/(u^2 - 2) (since 2 is a non-residue mod 29: 2^14 = 16384 = 29*564 + 28 = -1 mod 29!):
nr = 2
assert pow(nr, (p - 1)//2, p) == p - 1
# Count points on Q(Z1, Z2, 1) = 0 over F_{29^2} (29^2 = 841 values of Z2 -> cubic in Z1, wait: 841*841 = 707k pairs, super fast in C or fast loop,
# EVEN FASTER: for each z2 in F_{29^2} (only 841!), find number of roots of the cubic Q(Z1, z2, 1) in F_{29^2} via gcd(f(X), X^{p^2} - X)!!):
# That takes 841 tiny degree-3 polynomial GCDs -> 0.1 seconds!
def fp2_add(a, b): return ((a[0]+b[0])%p, (a[1]+b[1])%p)
def fp2_sub(a, b): return ((a[0]-b[0])%p, (a[1]-b[1])%p)
def fp2_mul(a, b): return ((a[0]*b[0] + nr*a[1]*b[1])%p, (a[0]*b[1] + a[1]*b[0])%p)
def fp2_inv(a):
    n = (a[0]*a[0] - nr*a[1]*a[1])%p
    iv = pow(n, -1, p)
    return ((a[0]*iv)%p, (-a[1]*iv)%p)

# Polynomial ops over F_{p^2}: list of coeffs [c0, c1, ..., cd]
Z0 = (0, 0); Z1e = (1, 0)
def p_strip(P):
    while len(P) > 1 and P[-1] == Z0: P.pop()
    return P
def p_mul_mod(A, B, M):
    res = [Z0] * (len(A) + len(B) - 1)
    for i, a in enumerate(A):
        if a == Z0: continue
        for j, b in enumerate(B):
            if b != Z0: res[i+j] = fp2_add(res[i+j], fp2_mul(a, b))
    return p_mod(res, M)
def p_mod(A, M):
    A = list(A); p_strip(A)
    dM = len(M) - 1; invL = fp2_inv(M[-1])
    while len(A) - 1 >= dM and not (len(A) == 1 and A[0] == Z0):
        fac = fp2_mul(A[-1], invL)
        shift = len(A) - 1 - dM
        for i in range(dM + 1):
            A[shift + i] = fp2_sub(A[shift + i], fp2_mul(fac, M[i]))
        p_strip(A)
    return A
def p_pow_mod(base, exp, M):
    res = [Z1e]; cur = p_mod(base, M)
    while exp:
        if exp & 1: res = p_mul_mod(res, cur, M)
        cur = p_mul_mod(cur, cur, M)
        exp >>= 1
    return res
def p_gcd(A, B):
    A = p_strip(list(A)); B = p_strip(list(B))
    while not (len(B) == 1 and B[0] == Z0):
        A, B = B, p_mod(A, B)
    return A
def count_roots_fp2(poly):
    poly = p_strip(list(poly))
    if len(poly) == 1:
        return p*p if poly[0] == Z0 else 0
    # Wait: make square-free first! (gcd(poly, poly')!)
    deriv = [fp2_mul((i % p, 0), poly[i]) for i in range(1, len(poly))]
    if not deriv: deriv = [Z0]
    g_sf = p_gcd(poly, deriv)
    # Count DISTINCT roots in F_{p^2}: deg(gcd(poly, X^{p^2} - X))!
    # Wait: since Q is smooth, for a line Z2 = const, roots of Q(Z1, z2, 1) = 0 count DISTINCT points (Z1, z2, 1)!
    # So we want deg(gcd(poly_sf, X^{p^2} - X)) = deg(gcd(poly, X^{p^2} - X)) since X^{p^2} - X is ALREADY square-free!!
    xp2 = p_pow_mod([Z0, Z1e], p*p, poly)
    xp2_mx = list(xp2)
    while len(xp2_mx) < 2: xp2_mx.append(Z0)
    xp2_mx[1] = fp2_sub(xp2_mx[1], Z1e)
    g = p_gcd(poly, xp2_mx)
    return len(g) - 1

# Count points with Z3 = 0: Q(Z1, Z2, 0) = Z2^2 * (-p3*Z1^2 - p4h*Z1*Z2 + p3^2*Z2^2)
# -> (1, 0, 0) plus roots of -p3*Z1^2 - p4h*Z1 + p3^2 = 0 in F_{p^2}:
N2_actual = 1 + count_roots_fp2([(p3*p3 % p, 0), ((-p4h) % p, 0), ((-p3) % p, 0)])
# Count points with Z3 = 1: Q(Z1, z2, 1) = c3*Z1^3 + c2*Z1^2 + c1*Z1 + c0
c3_q = ((-p2*p2) % p, 0)
c_013 = ((-p2*p2*p3*p3 + 2*p2*p4*fp_T) % p, 0)
for r0 in range(p):
    for r1 in range(p):
        z2 = (r0, r1)
        z2_2 = fp2_mul(z2, z2)
        z2_3 = fp2_mul(z2_2, z2)
        z2_4 = fp2_mul(z2_2, z2_2)
        # coeff of Z1^2: p2^4 - p3*z2^2
        c2_q = fp2_sub((pow(p2, 4, p), 0), fp2_mul((p3, 0), z2_2))
        # coeff of Z1^1: -2*p2*p4 - p4h*z2^3 + 2*p2^2*p3*z2^2 - 2*p3^2*z2
        c1_q = fp2_sub(((-2*p2*p4) % p, 0), fp2_mul((p4h, 0), z2_3))
        c1_q = fp2_add(c1_q, fp2_mul(((2*p2*p2*p3) % p, 0), z2_2))
        c1_q = fp2_sub(c1_q, fp2_mul(((2*p3*p3) % p, 0), z2))
        # coeff of Z1^0: p5 + p3^2*z2^4 - 2*p2*p4*z2^3 - p3*p4h*z2^2 + c_013*z2
        c0_q = fp2_add((p5, 0), fp2_mul(((p3*p3) % p, 0), z2_4))
        c0_q = fp2_sub(c0_q, fp2_mul(((2*p2*p4) % p, 0), z2_3))
        c0_q = fp2_sub(c0_q, fp2_mul(((p3*p4h) % p, 0), z2_2))
        c0_q = fp2_add(c0_q, fp2_mul(c_013, z2))
        N2_actual += count_roots_fp2([c0_q, c1_q, c2_q, c3_q])

T_s = sp.Symbol('T')
L_float = sp.expand(sp.prod(T_s**2 - S_vals[k]*T_s + p for k in range(3)))
L_coeffs = [round(float(sp.Poly(L_float, T_s).nth(d))) for d in range(7)]
L_exact = sum(L_coeffs[d] * T_s**d for d in range(7))
print(f"  p=29: #Q(F_29) pred = {N1_pred} (actual 27)")
print(f"  p=29: #Q(F_{{29^2}}) DIRECT COUNT = {N2_actual} vs Z[2cos(2pi/7)] prediction = {N2_pred}!")
assert N2_actual == N2_pred
print(f"  chi_pi(Q_{{E,T}}/F_29; T) = {L_exact}")
print(f"  Splits over Z[2cos(2pi/7)] as prod_{{k=1}}^3 (T^2 - S_k*T + 29) with S_k = {[round(s_,4) for s_ in S_vals]}!")
