import sympy as sp
from sympy.polys.domains import GF
from sympy.polys.matrices import DomainMatrix
import time

t0 = time.time()
p = 1009
K = GF(p)
a2v, a4v = 3, 7
fpv = a4v
p2v = 2
p3v = (4*a2v - a4v**2) % p
p4hv = (2*(4*a2v*a4v - a4v**3 - 8)) % p
p4v = (p2v * p4hv) % p
p5v = (p2v**4 * p4hv - p3v**3) % p
zeta = next(z for z in range(2, p) if pow(z, 7, p) == 1)
av = (zeta + pow(zeta, -1, p)) % p

Z1, Z2, Z3, W1, W2, W3 = sp.symbols('Z1 Z2 Z3 W1 W2 W3')
def Q_poly(z1, z2, z3):
    return (
        - p2v**2 * z1**3 * z3 + p2v**4 * z1**2 * z3**2 - 2*p2v*p4v * z1 * z3**3 + p5v * z3**4
        - p3v * z1**2 * z2**2 - p4hv * z1 * z2**3 + p3v**2 * z2**4
        + 2*p2v**2*p3v * z1 * z2**2 * z3 - 2*p3v**2 * z1 * z2 * z3**2
        - 2*p2v*p4v * z2**3 * z3 - p3v*p4hv * z2**2 * z3**2
        + (-p2v**2*p3v**2 + 2*p2v*p4v*fpv) * z2 * z3**3
    )

def F_poly(z1, z2, z3, w1, w2, w3):
    return (
        p2v**2 * p3v * (av * z1**2 * w3 + (av**2 + av - 1) * z1 * z3 * w1)
        + p3v**2 * (av**2 * z1 * z2 * w2 + (av**2 - 1) * z2**2 * w1)
        + p2v**2 * p4hv * (-av * z2 * z3 * w1 + (av**2 - 1) * z1 * z3 * w2 - z1 * z2 * w3)
        + p5v * (-z3**2 * w2 + (av - 1) * z2 * z3 * w3)
    )

# Check what bidegree (dZ, 4) syzygy holds:
# A(Z) * Q(W) = B(Z; W) * F(Z; W) + C(Z; W) * F(W; Z) + D(Z; W) * Q(Z)
# For dZ = 4:
#   A(Z) has deg 4 (15 mons), wait: Q(W) has bideg (0, 4), so A(Z)*Q(W) has bideg (4, 4)!
#   B(Z; W) has bideg (2, 3) (6*10 = 60 mons)
#   C(Z; W) has bideg (3, 2) (10*6 = 60 mons)
#   D(Z; W) has bideg (0, 4) (15 mons -> just a scalar * Q(W)?? Wait: D(Z; W) has bideg (0, 4) so D(W)*Q(Z)!)
# Wait: check dZ = 4 FIRST! Even check dZ = 2 or 3? No, Q(Z) has deg 4 in Z, so dZ must be >= 4!
#Wait: COULD A(Z) be a CONSTANT (dZ = 4, A(Z) = something of deg 4, OR even dZ = 4 with A(Z) = L_k(Z)^2, OR A(Z) = Z_1^4)?!
# Let's check the dimension of solutions at bideg (4, 4)!!
QZ = sp.Poly(sp.expand(Q_poly(Z1, Z2, Z3)), Z1, Z2, Z3, W1, W2, W3, modulus=p)
QW = sp.Poly(sp.expand(Q_poly(W1, W2, W3)), Z1, Z2, Z3, W1, W2, W3, modulus=p)
FZW = sp.Poly(sp.expand(F_poly(Z1, Z2, Z3, W1, W2, W3)), Z1, Z2, Z3, W1, W2, W3, modulus=p)
FWZ = sp.Poly(sp.expand(F_poly(W1, W2, W3, Z1, Z2, Z3)), Z1, Z2, Z3, W1, W2, W3, modulus=p)

def mons_deg(d):
    return [(i, j, d-i-j) for i in range(d+1) for j in range(d+1-i)]

m4 = mons_deg(4); m3 = mons_deg(3); m2 = mons_deg(2); m1 = mons_deg(1)
# Columns:
#   A_i(Z)*Q(W) : 15 cols (for m4 in Z)
#   D_j(W)*Q(Z) : 15 cols (for m4 in W)
#   B_{ij}(Z,W)*F(Z;W) : 6*10 = 60 cols (m2 in Z, m3 in W)
#   C_{ij}(Z,W)*F(W;Z) : 10*6 = 60 cols (m3 in Z, m2 in W)
# Total cols = 150, rows = 15*15 = 225!
all_m44 = [(ez0, ez1, ez2, ew0, ew1, ew2) for (ez0, ez1, ez2) in m4 for (ew0, ew1, ew2) in m4]
m44_idx = {m: idx for idx, m in enumerate(all_m44)}

def poly_to_col(poly):
    col = [K(0)] * len(all_m44)
    for mon, cf in poly.terms():
        col[m44_idx[mon]] = K(int(cf) % p)
    return col

cols = []
for e0, e1, e2 in m4:
    cols.append(poly_to_col(QW * sp.Poly(Z1**e0*Z2**e1*Z3**e2, Z1, Z2, Z3, W1, W2, W3, modulus=p)))
for e0, e1, e2 in m4:
    cols.append(poly_to_col(QZ * sp.Poly(W1**e0*W2**e1*W3**e2, Z1, Z2, Z3, W1, W2, W3, modulus=p)))
for z0, z1, z2 in m2:
    for w0, w1, w2 in m3:
        cols.append(poly_to_col(FZW * sp.Poly(Z1**z0*Z2**z1*Z3**z2*W1**w0*W2**w1*W3**w2, Z1, Z2, Z3, W1, W2, W3, modulus=p)))
for z0, z1, z2 in m3:
    for w0, w1, w2 in m2:
        cols.append(poly_to_col(FWZ * sp.Poly(Z1**z0*Z2**z1*Z3**z2*W1**w0*W2**w1*W3**w2, Z1, Z2, Z3, W1, W2, W3, modulus=p)))

dm = DomainMatrix([[cols[c][r] for c in range(len(cols))] for r in range(len(all_m44))], (len(all_m44), len(cols)), K)
ns = dm.nullspace()
print(f"Bidegree (4, 4) syzygy nullspace dim = {ns.shape[0]} (trivial syzygies: QZ*QW=QW*QZ (1) + FZW*FWZ - FWZ*FZW (1) = 2!) ({time.time()-t0:.2f}s)")
# Check which nullspace vectors have NONZERO A(Z) (not proportional to Q(Z))!
for r in range(ns.shape[0]):
    vecA = [int(ns[r, c].element) for c in range(15)]
    vecD = [int(ns[r, 15+c].element) for c in range(15)]
    A_poly = sp.Poly(sum(vecA[i]*Z1**m4[i][0]*Z2**m4[i][1]*Z3**m4[i][2] for i in range(15)), Z1, Z2, Z3, modulus=p)
    D_poly = sp.Poly(sum(vecD[i]*W1**m4[i][0]*W2**m4[i][1]*W3**m4[i][2] for i in range(15)), W1, W2, W3, modulus=p)
    print(f"  sol {r}: A(Z) has {len(A_poly.terms())} terms, D(W) has {len(D_poly.terms())} terms")
    if len(A_poly.terms()) <= 6:
        print(f"     A(Z) = {A_poly.as_expr()}")
        print(f"     D(W) = {D_poly.as_expr()}")
