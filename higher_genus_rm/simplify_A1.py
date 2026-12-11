import sympy as sp
from sympy.polys.domains import QQ, GF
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

# Look at A1(Z) + p2^4 * p4h * p3Q(Z)!!
S_simple = sp.expand(A1_poly(Z1, Z2, Z3) + p2**4 * p4h * p3Q(Z1, Z2, Z3))
print("A1(Z) + p2^4*p4h*p3Q(Z) terms:")
for m, cf in sp.Poly(S_simple, Z1, Z2, Z3).terms():
    print(f"  Z^{m}: {sp.factor(cf)}")

# ALSO check if A1(Z) is ACTUALLY in the 3D invariant space at p2 = 2, p3 = 5, p4h = 7 mod p=1000133!
p = 1000133; K = GF(p)
zeta = next(z for z in range(2, p) if pow(z, 7, p) == 1)
av = (zeta + pow(zeta, -1, p)) % p
subs_t = {p2: 2, p3: 5, p4h: 7, a: av}

# Solve A1(Z)*p3Q(W) - A1(W)*p3Q(Z) == B(Z;W)*Phi7(Z;W) - B(W;Z)*Phi7(W;Z) for B(Z; W) of bidegree (2, 3)!
# Wait: B(Z;W) has bidegree (2, 3) -> 6 * 10 = 60 unknowns!
# Let's check with a single linear solve over GF(p) that a solution EXISTS!
def mons_deg(d): return [(i, j, d-i-j) for i in range(d+1) for j in range(d+1-i)]
m4, m3, m2 = mons_deg(4), mons_deg(3), mons_deg(2)
all_m44 = [(a1,b1,c1,d1,e1,f1) for (a1,b1,c1) in m4 for (d1,e1,f1) in m4]
m44_idx = {m: idx for idx, m in enumerate(all_m44)}
def poly_to_col(poly):
    col = [K(0)]*len(all_m44)
    for mon, cf in poly.terms(): col[m44_idx[mon]] = K(int(cf)%p)
    return col

LHS = sp.Poly(sp.expand((A1_poly(Z1,Z2,Z3)*p3Q(W1,W2,W3) - A1_poly(W1,W2,W3)*p3Q(Z1,Z2,Z3)).subs(subs_t)), Z1,Z2,Z3,W1,W2,W3, modulus=p)
FZW = sp.Poly(sp.expand(Phi7(Z1,Z2,Z3,W1,W2,W3).subs(subs_t)), Z1,Z2,Z3,W1,W2,W3, modulus=p)
FWZ = sp.Poly(sp.expand(Phi7(W1,W2,W3,Z1,Z2,Z3).subs(subs_t)), Z1,Z2,Z3,W1,W2,W3, modulus=p)

# Columns: for each bideg-(2,3) monomial M(Z,W), add M(Z,W)*FZW - M(W,Z)*FWZ! (ONLY 60 COLUMNS!!)
cols = []
for z0,z1,z2 in m2:
    for w0,w1,w2 in m3:
        term = FZW * sp.Poly(Z1**z0*Z2**z1*Z3**z2*W1**w0*W2**w1*W3**w2, Z1,Z2,Z3,W1,W2,W3, modulus=p) \
             - FWZ * sp.Poly(W1**z0*W2**z1*W3**z2*Z1**w0*Z2**w1*Z3**w2, Z1,Z2,Z3,W1,W2,W3, modulus=p)
        cols.append(poly_to_col(term))
rhs_col = poly_to_col(LHS)
# Check if rhs_col is in column space of cols!
dm_mat = DomainMatrix([[cols[c][r] for c in range(60)] for r in range(len(all_m44))], (len(all_m44), 60), K)
dm_aug = DomainMatrix([[cols[c][r] for c in range(60)] + [rhs_col[r]] for r in range(len(all_m44))], (len(all_m44), 61), K)
rk1, rk2 = dm_mat.rank(), dm_aug.rank()
print(f"\nTest at (p2=2, p3=5, p4h=7): rank(M)={rk1}, rank([M|LHS])={rk2} -> EXACT SOLUTION EXISTS? {rk1 == rk2} ({time.time()-t0:.2f}s)!")

# Wait: notice rk1 < 60 (because of trivial syzygy FZW*FWZ - FWZ*FZW = 0, wait: what is 60 - rk1?)
print(f"  Nullspace dim of M (freedom in B): {60 - rk1}")
# Solve for B and check how many nonzero terms B has!
# Better: find the SPARSEST B (or solve using A1 + p2^4*p4h*p3Q = S_simple, wait: S_simple is EVEN SIMPLER — notice
# S_simple(Z) = p3^3 * (something)!! CHECK THAT IN THE PRINT ABOVE!)
