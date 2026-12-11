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

# First: check the 6-dim nullspace of M (so we know which 6 monomials of B(Z;W) we can set to 0!).
# Notice: the 6 trivial syzygies are M_k(Z, W) * Phi7(W; Z) where M_k(Z, W) is a bideg-(1, 1) symmetric polynomial in (Z, W)!!
# Wait: Phi7(W; Z) has bideg (1, 2), times symmetric bideg-(1, 1) (6 symmetric monomials: Z1W1, Z2W2, Z3W3, Z1W2+Z2W1, Z1W3+Z3W1, Z2W3+Z3W2!)
# gives bideg (2, 3), and M_sym(Z, W)*Phi7(W; Z)*Phi7(Z; W) - M_sym(W, Z)*Phi7(Z; W)*Phi7(W; Z) == 0!!
# THAT'S ALL 6 DIMENSIONS OF THE NULLSPACE!!
# So we can pick ANY 6 pivot monomials of B(Z; W) to set to ZERO, making B(Z; W) UNIQUELY DETERMINED!!
# Let's solve symbolically over QQ(p2, p3, p4h)[a]/(a^3+a^2-2a-1) using exact interpolation at p2=1, p3=s, p4h=h,
# OR directly by DomainMatrix over QQ(s, h) with the 3 alpha components (1, a, a^2) -> 54*3 = 162 linear vars?!
# Even faster: solve over GF(p) at (s, h) and check degrees in (s, h) first (takes 0.5s)!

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

def solve_B_mod_p(p2v, p3v, p4hv):
    # Solve for each of the 3 alpha roots, setting the 6 non-pivot columns (found once) to 0!
    sols = []
    for av in alphas:
        subs_t = {p2: p2v, p3: p3v, p4h: p4hv, a: av}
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
    # Ensure same pivots across all 3 roots
    assert sols[0][0] == sols[1][0] == sols[2][0]
    # Interpolate each of 60 entries in {1, a, a^2}
    res = {}
    for c_idx in range(60):
        vals = sp.Matrix([sols[r][1][c_idx] for r in range(3)])
        abc = [int(x) % p for x in (Vinv * vals)]
        if any(x != 0 for x in abc):
            res[m23[c_idx]] = abc
    return res

# Wait: check with (p2=1, p3=1, p4h=2) and (p2=1, p3=1, p4h=3) and (p2=1, p3=2, p4h=3)!
# Wait: does the weight of LHS = A1 * p3Q equal 32 + 8 = 40, and Phi7 has weight 24 (check: p2^2*p3*Z1^2*W3 has 6+8-6=8! Wait: p5*Z3^2*W2 has 24-12-4=8!
# YES! Phi7 has weight 8! So B(Z; W) has weight 40 - 8 = 32!!
# Wait: check how many nonzero terms B has!
res1 = solve_B_mod_p(1, 1, 2)
print(f"(p2=1, p3=1, p4h=2): B(Z; W) has {len(res1)} nonzero bideg-(2,3) monomials ({time.time()-t0:.2f}s)!")
def sgn(x): return x - p if x > p//2 else x
for mon, abc in list(res1.items())[:25]:
    print(f"  {mon}: {[sgn(x) for x in abc]}")
