import sympy as sp
from sympy.polys.domains import GF, QQ
from sympy.polys.matrices import DomainMatrix
import time

t0 = time.time()
p2, p3, p4h, a = sp.symbols('p2 p3 p4h a')
Z1, Z2, Z3, W1, W2, W3 = sp.symbols('Z1 Z2 Z3 W1 W2 W3')
p4 = p2 * p4h
p5 = p2**4 * p4h - p3**3

def p3Q(z1, z2, z3):
    return sp.expand(
        p3 * (
            - p2**2 * z1**3 * z3 + p2**4 * z1**2 * z3**2 - 2 * p2 * p4 * z1 * z3**3 + p5 * z3**4
            - p3 * z1**2 * z2**2 - p4h * z1 * z2**3 + p3**2 * z2**4
            + 2 * p2**2 * p3 * z1 * z2**2 * z3 - 2 * p3**2 * z1 * z2 * z3**2
            - 2 * p2 * p4 * z2**3 * z3 - p3 * p4h * z2**2 * z3**2
        ) + p2**2 * (p4h**2 + p5) * z2 * z3**3
    )

def A1_poly(z1, z2, z3):
    U = p2**2 * z1 * z3 + p3 * z2**2
    return sp.expand(
        p2**4 * p3 * p4h * z1**2 * U
        + p2**4 * p3 * p4h**2 * z1 * z2**3
        - p3 * p5 * U**2
        + 2 * p2**2 * p3 * p4h * p5 * z2**3 * z3
        - p2**2 * p5**2 * z2 * z3**3
    )

def Phi7(z1, z2, z3, w1, w2, w3):
    return sp.expand(
        p2**2 * p3 * (a * z1**2 * w3 + (a**2 + a - 1) * z1 * z3 * w1)
        + p3**2 * (a**2 * z1 * z2 * w2 + (a**2 - 1) * z2**2 * w1)
        + p2**2 * p4h * (-a * z2 * z3 * w1 + (a**2 - 1) * z1 * z3 * w2 - z1 * z2 * w3)
        + p5 * (-z3**2 * w2 + (a - 1) * z2 * z3 * w3)
    )

# Remember weight homogeneity:
#   wt(p2)=3, wt(p3)=8, wt(p4h)=12, wt(Z1)=wt(W1)=0, wt(Z2)=wt(W2)=-4, wt(Z3)=wt(W3)=-6!
#   wt(LHS) = wt(A1) + wt(p3Q) = 32 + 8 = 40. wt(Phi7) = 8.
#   So wt(B1) = 32!
#   For any monomial m = Z1^a Z2^b Z3^c W1^d W2^e W3^f, its coefficient c_m(p2, p3, p4h) has
#   EXACT weight W_m = 32 + 4*(b+e) + 6*(c+f)!
#   And every monomial p2^i * p3^j * p4h^k of weight W_m satisfies 3*i + 8*j + 12*k = W_m (and i even -> p2^2!).
#   Even better: set p2 = 1 and interpolate c_m(1, s, h) as a polynomial of deg <= 5 in s and <= 4 in h,
#   then restore the UNIQUE power of p2 by weight 3*i = W_m - 8*j - 12*k!!

p = 1000133; K = GF(p)
zeta = next(z for z in range(2, p) if pow(z, 7, p) == 1)
alphas = [(pow(zeta, k, p) + pow(zeta, -k, p)) % p for k in (1, 2, 3)]
Vmat = sp.Matrix([[1, al, (al*al)%p] for al in alphas])
Vinv = Vmat.inv_mod(p)

def mons_deg(d): return [(i, j, d-i-j) for i in range(d+1) for j in range(d+1-i)]
m4, m3, m2 = mons_deg(4), mons_deg(3), mons_deg(2)
m23 = [(z0,z1,z2,w0,w1,w2) for (z0,z1,z2) in m2 for (w0,w1,w2) in m3]
all_m44 = [(a1,b1,c1,d1,e1,f1) for (a1,b1,c1) in m4 for (d1,e1,f1) in m4]
m44_idx = {m: idx for idx, m in enumerate(all_m44)}
def poly_to_col(poly):
    col = [K(0)]*len(all_m44)
    for mon, cf in poly.terms(): col[m44_idx[mon]] = K(int(cf)%p)
    return col

def solve_B_mod_p(s_val, h_val):
    sols = []
    for av in alphas:
        subs_t = {p2: 1, p3: s_val, p4h: h_val, a: av}
        LHS = sp.Poly(sp.expand((A1_poly(Z1,Z2,Z3)*p3Q(W1,W2,W3) - A1_poly(W1,W2,W3)*p3Q(Z1,Z2,Z3)).subs(subs_t)), Z1,Z2,Z3,W1,W2,W3, modulus=p)
        FZW = sp.Poly(sp.expand(Phi7(Z1,Z2,Z3,W1,W2,W3).subs(subs_t)), Z1,Z2,Z3,W1,W2,W3, modulus=p)
        FWZ = sp.Poly(sp.expand(Phi7(W1,W2,W3,Z1,Z2,Z3).subs(subs_t)), Z1,Z2,Z3,W1,W2,W3, modulus=p)
        cols = []
        for z0,z1,z2,w0,w1,w2 in m23:
            term = FZW * sp.Poly(Z1**z0*Z2**z1*Z3**z2*W1**w0*W2**w1*W3**w2, Z1,Z2,Z3,W1,W2,W3, modulus=p) \
                 - FWZ * sp.Poly(W1**z0*W2**z1*W3**z2*Z1**w0*Z2**w1*Z3**w2, Z1,Z2,Z3,W1,W2,W3, modulus=p)
            cols.append(poly_to_col(term))
        rhs_col = poly_to_col(LHS)
        dm_aug = DomainMatrix([[cols[c][r] for c in range(60)] + [rhs_col[r]] for r in range(len(all_m44))], (len(all_m44), 61), K)
        rref, pivs = dm_aug.rref()
        assert 60 not in pivs
        sol = [0] * 60
        for r_idx, c_idx in enumerate(pivs):
            sol[c_idx] = int(rref[r_idx, 60].element)
        sols.append((pivs, sol))
    assert sols[0][0] == sols[1][0] == sols[2][0]
    res = []
    for c_idx in range(60):
        vals = sp.Matrix([sols[r][1][c_idx] for r in range(3)])
        abc = [int(x) % p for x in (Vinv * vals)]
        res.append(abc)
    return res

# Sample on grid s in [2..9] (deg_s <= 7), h in [1..5] (deg_h <= 4), ensuring p5 = h - s^3 != 0 everywhere!
s_pts = [2, 3, 4, 5, 6, 7, 8, 9]
h_pts = [1, 2, 3, 4, 5]
grid = {}
for sv in s_pts:
    for hv in h_pts:
        grid[(sv, hv)] = solve_B_mod_p(sv, hv)
print(f"Sampled 35 (s, h) grid points in {time.time()-t0:.2f}s!")

# Interpolate bivariate polynomial in (s, h) of deg <= 6 in s, <= 4 in h!
sh_mons = [(j, k) for j in range(len(s_pts)) for k in range(len(h_pts))]
M_interp = sp.Matrix([[pow(sv, j, p) * pow(hv, k, p) % p for (j, k) in sh_mons] for sv in s_pts for hv in h_pts])
M_inv = M_interp.inv_mod(p)

def sgn(x): return x - p if x > p//2 else x

B1_expr = sp.Integer(0)
nonzero_mons = 0
for c_idx, mon in enumerate(m23):
    z0, z1, z2, w0, w1, w2 = mon
    W_m = 32 + 4*(z1 + w1) + 6*(z2 + w2)
    cf_expr = sp.Integer(0)
    for r in range(3):
        vec = sp.Matrix([grid[(sv, hv)][c_idx][r] for sv in s_pts for hv in h_pts])
        coeffs = [sgn(int(x) % p) for x in (M_inv * vec)]
        for (j, k), cv in zip(sh_mons, coeffs):
            if cv != 0:
                rem_w = W_m - 8*j - 12*k
                assert rem_w >= 0 and rem_w % 3 == 0, f"Bad weight for {mon}, j={j}, k={k}, rem_w={rem_w}, cv={cv}"
                i_p2 = rem_w // 3
                cf_expr += cv * (a**r) * (p2**i_p2) * (p3**j) * (p4h**k)
    if cf_expr != 0:
        nonzero_mons += 1
        B1_expr += cf_expr * (Z1**z0 * Z2**z1 * Z3**z2 * W1**w0 * W2**w1 * W3**w2)

print(f"Reconstructed exact symbolic B1(Z; W) with {nonzero_mons} bideg-(2,3) monomials in {time.time()-t0:.2f}s!")

# NOW VERIFY THE EXACT UNIVERSAL POLYNOMIAL IDENTITY OVER Z[p2, p3, p4h, a, Z, W] / (a^3 + a^2 - 2a - 1)!!
print("Verifying exact universal identity over Z[p2, p3, p4h, a]/(a^3+a^2-2a-1)...")
B1_swapped = B1_expr.subs({Z1: W1, Z2: W2, Z3: W3, W1: Z1, W2: Z2, W3: Z3}, simultaneous=True)
diff_expr = sp.expand(
    A1_poly(Z1, Z2, Z3) * p3Q(W1, W2, W3) - A1_poly(W1, W2, W3) * p3Q(Z1, Z2, Z3)
    - (B1_expr * Phi7(Z1, Z2, Z3, W1, W2, W3) - B1_swapped * Phi7(W1, W2, W3, Z1, Z2, Z3))
)
poly_a = sp.Poly(diff_expr, a)
_, rem_a = sp.div(poly_a, sp.Poly(a**3 + a**2 - 2*a - 1, a))
print(f"Remainder mod (a^3 + a^2 - 2*a - 1) = {rem_a.as_expr()} (elapsed {time.time()-t0:.2f}s)")
assert rem_a.as_expr() == 0
print("*** 100% EXACT UNIVERSAL RING IDENTITY PROVED OVER Z[p2, p3, p4h, a]/(a^3+a^2-2a-1)!! ***")

# Save B1_expr in a clean form (grouped by Z,W monomials) for Lean 4!
with open("/Users/tim/Documents/GitHub/BTC/research/humbert254/higher_genus_rm/B1_exact.txt", "w") as fp:
    fp.write(str(B1_expr))
print("Saved exact B1(Z; W) to B1_exact.txt! Length:", len(str(B1_expr)), "chars")
