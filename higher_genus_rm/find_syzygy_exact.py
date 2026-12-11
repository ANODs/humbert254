import sympy as sp
from sympy.polys.domains import QQ
from sympy.polys.matrices import DomainMatrix
import time

t0 = time.time()
# Work with p2 = 1, p3 = 1, p4h = h => p4 = h, p5 = h - 1, 2*fp = h + 1!
# Wait: check weights!
#   wt(p2)=1, wt(p3)=3, wt(p4h)=4, wt(p5)=9, wt(fp)=2?
#   Check p5 = p2^4*p4h - p3^3: wt(p2^4*p4h) = 4+4 = 8 != 9?
#   Correct Weierstrass weights (from n7_disc_exact_proof.py):
#     wt(yT)=3, wt(a2)=2, wt(a4)=4, wt(fp)=4
#     wt(p2)=3, wt(p3)=8, wt(p4h)=12, wt(p4)=15, wt(p5)=24!
#     Check: p2^4*p4h has wt 12+12=24, p3^3 has wt 24! 2*fp*p3 has wt 4+8=12 = wt(p4h) = wt(p2^4)!
#     And in Q: wt(Z1)=0, wt(Z2)=-2, wt(Z3)=-6 (so Z1^3*Z3 has wt -6, *p2^2 gives 0; Z1^2*Z2^2 has wt -4, *p3 gives +4? Wait:
#     wt(p2^2 Z1^3 Z3) = 6 + 3*w1 + w3; wt(p3 Z1^2 Z2^2) = 8 + 2*w1 + 2*w2; wt(p4h Z1 Z2^3) = 12 + w1 + 3*w2; wt(p3^2 Z2^4) = 16 + 4*w2!
#     So w2 - w1 = -4, w3 - w1 = -6 => set w1 = 0, w2 = -4, w3 = -6!
#     Check EVERY term of Q:
#       p2^2 Z1^3 Z3: 6-6=0; p2^4 Z1^2 Z3^2: 12-12=0; p2*p4 Z1 Z3^3: 18-18=0; p5 Z3^4: 24-24=0;
#       p3 Z1^2 Z2^2: 8-8=0; p4h Z1 Z2^3: 12-12=0; p3^2 Z2^4: 16-16=0! ALL WEIGHT 0!!
#     AND look: we can scale Z2 -> (p3/p2^2) Z2? Wait: even better, scale (p2, p3, p4h) -> (1, 1, h)
#     and restore (p2, p3, p4h) uniquely by homogeneity in (p2, p3, p4h) with wt(p2^4)=wt(p4h)=12, wt(p3)=8!
#     Wait: there are TWO independent scalings:
#       (1) Weierstrass scaling: (p2, p3, p4h, Z1, Z2, Z3) -> (l^3 p2, l^8 p3, l^12 p4h, Z1, l^-4 Z2, l^-6 Z3)
#       (2) Projective scaling of Z!
#     Wait: setting p2=1, p3=1 leaves h = p4h/p2^4? NO: wt(p4h) = 12 = wt(p2^4), while wt(p3^3) = 24 = wt(p2^8)!
#     So there are TWO dimensionless invariants? No: p2^4 has wt 12, p4h has wt 12, p3 has wt 8 ->
#     ONE dimensionless ratio h = p4h / p2^4 AND ONE ratio k = p3^3 / p2^12?? No, wt(p3^3)=24 = wt(p2^8),
#     so setting p2=1, p3=1 DOES fix both scalings? Wait: (l^3, l^8) = (1, 1) fixes l=1, AND we can rescale Z2 -> c*Z2, Z3 -> d*Z3!
#     Wait: scale Z2 -> (p2^2 / p3) * Z2 (then p3 Z1^2 Z2^2 -> p2^4 Z1^2 Z2^2, p3^2 Z2^4 -> p2^4 Z2^4!),
#     and scale Z3 -> Z3 (Wait: p5/p2^4 = p4h - p3^3/p2^4)!
#     SO THERE ARE TWO DIMENSIONLESS PARAMETERS: (p3, p4h) at p2 = 1! (Not one! Because scaling Z only has 2 free scales (Z2, Z3) and Q has 3 params (p2, p3, p4h)!)
#     Let's check: set p2 = 1, p3 = s, p4h = h! (Or rescale Z2 -> Z2/s? Then p3=1, p2=1, wait: check Z2^4 term: p3^2 Z2^4 -> s^2 * (Z2/s)^4 = Z2^4 / s^2!
#     If instead Z2 -> a*Z2, Z3 -> b*Z3:
#       Z1^3 Z3: -p2^2 b
#       Z1^2 Z2^2: -p3 a^2
#       Z2^4: p3^2 a^4
#       Z1^2 Z3^2: p2^4 b^2
#     Pick a = 1/sqrt(p3) (Wait: rational! Pick b = p2^2, a = p3 -> no, just keep (p3, p4h) at p2 = 1, or better:
#     keep p2=1, p3=1, p4h=h? NO! If we set p2=1, p3=s, p4h=h, we have a 2-parameter family (s, h)!
#     WAIT: we can STILL scale Z2 -> s^{-1/2}? No, just set p2 = 1 and let s = p3, h = p4h!)
#     Even better: check if (p2=1, p3=1, p4h=h) ALREADY gives the structure of A1(Z) and A2(Z) in 0.5 seconds!

a, h = sp.symbols('a h')
Z1, Z2, Z3, W1, W2, W3 = sp.symbols('Z1 Z2 Z3 W1 W2 W3')
K_f = sp.QQ[a, h] # wait: better work over QQ(h) with a reduced mod a^3+a^2-2a-1!
# Even faster: solve over QQ(h) at a = root of a^3+a^2-2a-1 by working in GF(p) or directly with SymPy Poly over QQ(h)[a]/(a^3+a^2-2a-1)!
# Actually, we ALREADY know A1(Z) and A2(Z) are INDEPENDENT of a!!
# WAIT A SECOND!! Let's check for p2=1, p3=s, p4h=h (2 parameters) over GF(1000003) at a few (s, h) values,
# to instantly read off the exact symbolic polynomials A1(Z) and A2(Z) in (p2, p3, p4h)!!

from sympy.polys.domains import GF
p = 1000003 # 1000003 % 7 == 1! Wait: 1000003 = 7*142857 + 4 -> NOT 1 mod 7! Pick p = 1000033 (1000033 = 7*142861 + 6 -> no), find prime > 1000000 with p % 7 == 1:
p = next(q for q in range(1000000, 1001000) if q % 7 == 1 and sp.isprime(q))
K = GF(p)
zeta = next(z for z in range(2, p) if pow(z, 7, p) == 1)
av = (zeta + pow(zeta, -1, p)) % p
print(f"Using prime p={p}, alpha={av}")

def get_3d_space(p2v, p3v, p4hv):
    p4v = (p2v * p4hv) % p
    p5v = (pow(p2v, 4, p) * p4hv - pow(p3v, 3, p)) % p
    # 2*p2*p4*fp - p2^2*p3^2 = p2^2*(p4h^2 + p5)/p3
    c_013 = (p2v**2 * (p4hv**2 + p5v) * pow(p3v, -1, p)) % p
    def Q_poly(z1, z2, z3):
        return (-p2v**2*z1**3*z3 + p2v**4*z1**2*z3**2 - 2*p2v*p4v*z1*z3**3 + p5v*z3**4
                - p3v*z1**2*z2**2 - p4hv*z1*z2**3 + p3v**2*z2**4
                + 2*p2v**2*p3v*z1*z2**2*z3 - 2*p3v**2*z1*z2*z3**2
                - 2*p2v*p4v*z2**3*z3 - p3v*p4hv*z2**2*z3**2 + c_013*z2*z3**3)
    def F_poly(z1, z2, z3, w1, w2, w3):
        return (p2v**2*p3v*(av*z1**2*w3 + (av**2+av-1)*z1*z3*w1)
                + p3v**2*(av**2*z1*z2*w2 + (av**2-1)*z2**2*w1)
                + p2v**2*p4hv*(-av*z2*z3*w1 + (av**2-1)*z1*z3*w2 - z1*z2*w3)
                + p5v*(-z3**2*w2 + (av-1)*z2*z3*w3))
    QZ = sp.Poly(sp.expand(Q_poly(Z1,Z2,Z3)), Z1,Z2,Z3,W1,W2,W3, modulus=p)
    QW = sp.Poly(sp.expand(Q_poly(W1,W2,W3)), Z1,Z2,Z3,W1,W2,W3, modulus=p)
    FZW = sp.Poly(sp.expand(F_poly(Z1,Z2,Z3,W1,W2,W3)), Z1,Z2,Z3,W1,W2,W3, modulus=p)
    FWZ = sp.Poly(sp.expand(F_poly(W1,W2,W3,Z1,Z2,Z3)), Z1,Z2,Z3,W1,W2,W3, modulus=p)
    def mons_deg(d): return [(i, j, d-i-j) for i in range(d+1) for j in range(d+1-i)]
    m4, m3, m2 = mons_deg(4), mons_deg(3), mons_deg(2)
    all_m44 = [(a,b,c,d,e,f) for (a,b,c) in m4 for (d,e,f) in m4]
    m44_idx = {m: idx for idx, m in enumerate(all_m44)}
    def poly_to_col(poly):
        col = [K(0)]*len(all_m44)
        for mon, cf in poly.terms(): col[m44_idx[mon]] = K(int(cf)%p)
        return col
    cols = []
    for e0,e1,e2 in m4: cols.append(poly_to_col(QW*sp.Poly(Z1**e0*Z2**e1*Z3**e2, Z1,Z2,Z3,W1,W2,W3, modulus=p)))
    for e0,e1,e2 in m4: cols.append(poly_to_col(QZ*sp.Poly(W1**e0*W2**e1*W3**e2, Z1,Z2,Z3,W1,W2,W3, modulus=p)))
    for z0,z1,z2 in m2:
        for w0,w1,w2 in m3: cols.append(poly_to_col(FZW*sp.Poly(Z1**z0*Z2**z1*Z3**z2*W1**w0*W2**w1*W3**w2, Z1,Z2,Z3,W1,W2,W3, modulus=p)))
    for z0,z1,z2 in m3:
        for w0,w1,w2 in m2: cols.append(poly_to_col(FWZ*sp.Poly(Z1**z0*Z2**z1*Z3**z2*W1**w0*W2**w1*W3**w2, Z1,Z2,Z3,W1,W2,W3, modulus=p)))
    dm = DomainMatrix([[cols[c][r] for c in range(len(cols))] for r in range(len(all_m44))], (len(all_m44), len(cols)), K)
    ns = dm.nullspace()
    A_rows = [[ns[r, c].element for c in range(15)] for r in range(ns.shape[0]) if any(ns[r, c].element != K(0) for c in range(15))]
    rref_A, pivs = DomainMatrix(A_rows, (len(A_rows), 15), K).rref()
    # Look at the 3 basis vectors in m4 order (reversed: Z1^4 first? Let's print by monomial!):
    # Check if there is a vector in span(A) with ZERO Z1^4, ZERO Z3^4, ZERO Z2^2*Z3^2! (That's RREF[1]!)
    # Let's print RREF[1] scaled so Z1^3*Z3 has coeff p2^2*p3^2 (or p2^2*p3)!
    row1 = [int(rref_A[1, c].element) for c in range(15)]
    idx_301 = m4.index((3, 0, 1))
    inv = pow(row1[idx_301], -1, p)
    scale = (p2v**2 * p3v**2 * inv) % p
    def sgn(x): return x - p if x > p//2 else x
    print(f"\n(p2={p2v}, p3={p3v}, p4h={p4hv}, p5={sgn(p5v)}) -> RREF[1] * (p2^2*p3^2 / c_301):")
    for c in range(15):
        if row1[c] != 0:
            print(f"  {m4[c]}: {sgn((row1[c]*scale)%p)}")

for p2v, p3v, p4hv in [(1, 1, 2), (1, 1, 3), (1, 1, 5), (1, 2, 3), (1, 3, 2)]:
    get_3d_space(p2v, p3v, p4hv)
