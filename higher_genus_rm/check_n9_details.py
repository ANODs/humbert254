import sympy as sp
from sympy.polys.domains import GF
from sympy.polys.matrices import DomainMatrix
import sys, time
sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254/higher_genus_rm")
from verify_n9_full import ec_ops_fp, eval_psi_all_fp, miller_Gn_fp, eval_E_fn, get_points_ec

def count_X3_ET(p, a2, a4, a6, T):
    """Count #X^{(3)}_{E, T}(F_p) via cubic character sum on C^{(3)}: w^3 = c_3 G_T^{(3)}(V)."""
    assert p % 3 == 1
    pts_E = get_points_ec(a2, a4, a6, p)
    psi = eval_psi_all_fp(4, a2, a4, a6, T, p)
    if psi[2] == 0 or psi[3] == 0:
        return None
    G3 = miller_Gn_fp(3, a2, a4, a6, T, p)
    c3 = (-psi[2]) % p
    g_prim = next(g for g in range(2, p) if all(pow(g, (p-1)//q, p) != 1 for q in set(sp.factorint(p-1).keys())))
    ind3 = {}
    cur = 1
    for e in range(p - 1):
        ind3[cur] = e % 3
        cur = (cur * g_prim) % p
    cnt = [0, 0, 0]
    lc_G3 = int(G3[1].LC()) % p
    cnt[ind3[(c3 * lc_G3) % p]] += 1
    for V in pts_E:
        if V is None: continue
        val = (c3 * eval_E_fn(G3, V, p)) % p
        if val != 0:
            cnt[ind3[val]] += 1
    assert cnt[1] == cnt[2]
    S = cnt[0] - cnt[1]
    return p + 1 + S

print("=== 1. Comparing X^(3)_sub inside X^(9)_{E,T} vs X^(3)_{E, k*T} ===")
for p in [19, 37, 73, 109, 127]:
    a2, a4, a6, T = 0, 1, 1, (0, 1)
    add, neg, mul = ec_ops_fp(a2, a4, a6, p)
    # Compute #X^(3)_sub from n=9 counts:
    pts_E = get_points_ec(a2, a4, a6, p)
    psi = eval_psi_all_fp(10, a2, a4, a6, T, p)
    if psi[7] == 0 or psi[8] == 0 or psi[9] == 0: continue
    G9 = miller_Gn_fp(9, a2, a4, a6, T, p)
    c9 = (-psi[8]) % p
    g_prim = next(g for g in range(2, p) if all(pow(g, (p-1)//q, p) != 1 for q in set(sp.factorint(p-1).keys())))
    ind9 = {}
    cur = 1
    for e in range(p - 1):
        ind9[cur] = e % 9
        cur = (cur * g_prim) % p
    cnt9 = [0]*9
    cnt9[ind9[(c9 * int(G9[1].LC())) % p]] += 1
    for V in pts_E:
        if V is None: continue
        val = (c9 * eval_E_fn(G9, V, p)) % p
        if val != 0: cnt9[ind9[val]] += 1
    S3_sub = cnt9[0] + 2*cnt9[3] - (cnt9[1] + cnt9[2] + cnt9[4])
    n_sub = p + 1 + S3_sub
    n_X3_T  = count_X3_ET(p, a2, a4, a6, T)
    n_X3_2T = count_X3_ET(p, a2, a4, a6, mul(2, T))
    n_X3_3T = count_X3_ET(p, a2, a4, a6, mul(3, T))
    print(f"  p={p:3d}: #X^(3)_sub = {n_sub:3d} | #X^(3)_{{E,T}} = {n_X3_T} | #X^(3)_{{E,2T}} = {n_X3_2T} | #X^(3)_{{E,3T}} = {n_X3_3T} | #E = {len(pts_E)}")

print("\n=== 2. Inspecting the EXACT quadric Q2(Z1,Z2,Z3,Z4) = 0 for n = 9! ===")
# Check Q2 on several curves mod p = 1009? Wait: 1009 % 9 == 1! (1009 = 112*9 + 1!)
p = 1009
assert sp.isprime(p) and p % 9 == 1
K = GF(p)
Z1, Z2, Z3, Z4 = sp.symbols('Z1 Z2 Z3 Z4')
m2_4 = [(a0,a1,a2_,a3) for a0 in range(3) for a1 in range(3-a0) for a2_ in range(3-a0-a1) for a3 in [2-a0-a1-a2_]]
for a2, a4 in [(0, 1), (1, 0), (-1, 0), (1, 1)]:
    a6 = 1; T = (0, 1)
    add, neg, mul = ec_ops_fp(a2, a4, a6, p)
    psi = eval_psi_all_fp(10, a2, a4, a6, T, p)
    G9 = miller_Gn_fp(9, a2, a4, a6, T, p)
    c9 = (-psi[8]) % p
    lam9 = (psi[8] * pow(psi[7], -1, p)) % p
    B = mul(-7, T); xB, yB = B; Tm1 = neg(T)
    u1 = ((Tm1[1] - yB) * pow((Tm1[0] - xB) % p, -1, p)) % p
    x = sp.Symbol('x')
    p_fns = [(sp.Poly(1, x, modulus=p), sp.Poly(0, x, modulus=p)),
             miller_Gn_fp(2, a2, a4, a6, T, p),
             miller_Gn_fp(3, a2, a4, a6, T, p),
             miller_Gn_fp(4, a2, a4, a6, T, p)]
    # Scale p3 by 2*yT=2 and p4 by something? Let's check raw monic Miller functions first!
    zeta9 = next(z for z in range(2, p) if pow(z, 9, p) == 1 and pow(z, 3, p) != 1)
    pts_E = get_points_ec(a2, a4, a6, p)
    Z_s = []
    for V in pts_E:
        if V is None or V == Tm1 or V == mul(8, T) or V == mul(7, T) or V == B: continue
        Vp = add(mul(7, T), neg(V))
        if Vp is None or Vp == Tm1 or Vp == mul(8, T) or Vp == mul(7, T) or Vp == B: continue
        val = (c9 * eval_E_fn(G9, V, p)) % p
        if val == 0 or pow(val, (p-1)//9, p) != 1: continue
        uV = ((V[1] - yB) * pow((V[0] - xB) % p, -1, p)) % p
        mV = (lam9 * (uV - u1)) % p
        if mV == 0: continue
        w0 = next(w for w in range(1, p) if pow(w, 9, p) == val)
        pV = [eval_E_fn(fn, V, p) for fn in p_fns]
        pVp = [eval_E_fn(fn, Vp, p) for fn in p_fns]
        for j in range(9):
            w1 = (pow(zeta9, j, p) * w0) % p; w2 = (mV * pow(w1, -1, p)) % p
            iw1, iw2 = pow(w1, -1, p), pow(w2, -1, p)
            Z = [(pV[k]*pow(iw1, k+1, p) - pVp[k]*pow(iw2, k+1, p)) % p for k in range(4)]
            Z_s.append(Z)
        if len(Z_s) >= 25: break
    rows2 = [[K((pow(Z[0],e[0],p)*pow(Z[1],e[1],p)*pow(Z[2],e[2],p)*pow(Z[3],e[3],p)) % p) for e in m2_4] for Z in Z_s]
    ns2 = DomainMatrix(rows2, (len(rows2), len(m2_4)), K).nullspace()
    assert ns2.shape[0] == 1
    vec = [int(ns2[0, k].element) for k in range(len(m2_4))]
    nz = next(c for c in vec if c != 0); inv = pow(nz, -1, p)
    def sgn(v): return v - p if v > p//2 else v
    terms = [(m2_4[k], sgn((vec[k]*inv)%p)) for k in range(len(m2_4)) if vec[k] != 0]
    print(f"  a2={a2:2d}, a4={a4:2d} (p3={sgn(psi[3])}, p4={sgn(psi[4])}): Q2 has {len(terms)} terms:")
    for mon, cv in terms:
        rat = next((sp.Rational(sgn((cv*d)%p), d) for d in range(1, 50) if abs(sgn((cv*d)%p)) < 200), cv)
        print(f"    Z^{mon}: {rat}")

print("\n=== 3. Checking Dickson model arithmetic genus & nodes for n = 9 ===")
# F^(9)(s, v) = D_9(v, lam9*s) - c9*tau9(s) = 0
# Let's check deg_s(tau9) = 9, deg_v(D_9) = 9, Newton polygon / total degree, and number of nodes!
p = 1009; a2, a4, a6, T = 0, 1, 1, (0, 1)
add, neg, mul = ec_ops_fp(a2, a4, a6, p)
psi = eval_psi_all_fp(10, a2, a4, a6, T, p)
G9 = miller_Gn_fp(9, a2, a4, a6, T, p)
c9 = (-psi[8]) % p; lam9 = (psi[8] * pow(psi[7], -1, p)) % p
B = mul(-7, T); xB, yB = B; Tm1 = neg(T)
u1 = ((Tm1[1] - yB) * pow((Tm1[0] - xB) % p, -1, p)) % p
x, s, v = sp.symbols('x s v')
y_line = yB + (u1 + s)*(x - xB)
quot_x, _ = sp.div(sp.Poly(sp.expand(x**3 + a2*x**2 + a4*x + a6 - y_line**2), x, s, modulus=p), sp.Poly(x - xB, x, s, modulus=p))
p_s_expr = sp.Poly(quot_x.as_expr(), x).nth(1); q_s_expr = sp.Poly(quot_x.as_expr(), x).nth(0)
cur = sp.Poly(sp.expand(G9[0].as_expr() + G9[1].as_expr()*y_line), x, s, modulus=p)
while cur.degree(x) >= 2:
    new_e = sum(cf * s**ds_ * x**(dx-2) * (-p_s_expr*x - q_s_expr) if dx >= 2 else cf * s**ds_ * x**dx for (dx, ds_), cf in cur.terms())
    cur = sp.Poly(sp.expand(new_e), x, s, modulus=p)
A_s = sp.Poly(sum(cur.coeff_monomial((1, j))*s**j for j in range(cur.degree(s)+1)), s, modulus=p)
B_s = sp.Poly(sum(cur.coeff_monomial((0, j))*s**j for j in range(cur.degree(s)+1)), s, modulus=p)
tau9_s = sp.Poly(sp.expand(-A_s.as_expr()*p_s_expr + 2*B_s.as_expr()), s, modulus=p)
print(f"  deg(tau9_s) = {tau9_s.degree()}, deg(A_s) = {A_s.degree()}, ord_{{s=0}}(A_s) = {min(m[0] for m in A_s.monoms())}")
# Note: A_s(s) has degree 7 (s * R_6(s))! Wait: for n=5, deg(A_s)=3 (2 nodes); for n=7, deg(A_s)=5 (s * R_4(s) -> 4*3=12 nodes)!
# For n=9: A_s = s * R_6(s) has 6 nonzero roots s_i, and above EACH s_i there are (n-1)/2 = 4 double roots of D_9(v, m) - c9*tau9 = 0!
# Wait: 6 * 4 = 24 nodes!!
# CHECK GENUS FORMULA:
#   p_a(plane degree 9) = (9-1)*(9-2)/2 = 28!
#   Wait: 28 - 24 = 4 = g(X^(9))!!
#   HOLD EVERYTHING!! CHECK GENERAL ODD n = 2g + 1:
#     Plane degree of F^(n)(s, v) = D_n(v, m) - c_n * tau_n(s) is n = 2g + 1!
#     Arithmetic genus p_a = (n - 1)(n - 2)/2 = 2g(2g - 1)/2 = g(2g - 1)!!
#     Degree of R(s) = A_s(s)/s is n - 3 = 2g - 2!
#     Number of double roots of D_n(v, m) above each root of R(s) is (n - 1)/2 = g!
#     Total number of ordinary double points (nodes) = (2g - 2) * g = 2g(g - 1)!!
#     Geometric genus = p_a - #nodes = g(2g - 1) - 2g(g - 1) = g!!
# Check:
#   n=3 (g=1): p_a = 1, nodes = 0, g = 1!
#   n=5 (g=2): p_a = 6, nodes = 4, g = 2!
#   n=7 (g=3): p_a = 15, nodes = 12, g = 3!
#   n=9 (g=4): p_a = 28, nodes = 24, g = 4!
#   n=11 (g=5): p_a = 45, nodes = 40, g = 5!
print(f"  For n=9 (g=4): plane deg=9, p_a = 28, R(s) = A_s/s has deg {A_s.degree()-1} -> {A_s.degree()-1} * 4 = {(A_s.degree()-1)*4} nodes => g = 28 - 24 = 4!")
