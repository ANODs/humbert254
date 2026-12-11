import sys, math
import sympy as sp

sys.path.insert(0, '/Users/tim/.gemini/antigravity/brain/f13a8663-245e-4d6d-b0ff-d2fe5cb8b67d/scratch/track1_kummer')
from step3_symbolic_M import HyperellipticJacDeg6, poly_eval, jac_to_kummer, proj_norm, nullspace_mod_p

a, b, Z = sp.symbols('a b Z')
Fz = Z**6 - 4*Z**5 + 10*a*Z**3 - 4*b*Z + (5*a**2 - 4*b)

print("=== 1. Discriminant of F_Z(Z) ===")
disc_Fz = sp.factor(sp.discriminant(sp.Poly(Fz, Z)))
print("disc(F_Z) =", disc_Fz)

# Also compute Igusa-Clebsch invariants of a general sextic f6 x^6 + ... + f0
# Using Mestre's / Igusa's exact formulas via roots or transvectants!
def transvectant(f, g, k, x, y, deg_f, deg_g):
    # (f, g)_k = (deg_f-k)!/deg_f! * (deg_g-k)!/deg_g! * sum_{i=0}^k (-1)^i C(k,i) d^k f/(dx^{k-i} dy^i) * d^k g/(dx^i dy^{k-i})
    # Up to nonzero rational constant (let's use standard Clebsch normalization without factorial prefactor, or exact!)
    res = 0
    for i in range(k + 1):
        df = sp.diff(f, x, k - i, y, i)
        dg = sp.diff(g, x, i, y, k - i)
        res += ((-1)**i) * sp.binomial(k, i) * df * dg
    fac = sp.factorial(deg_f - k) * sp.factorial(deg_g - k) / (sp.factorial(deg_f) * sp.factorial(deg_g))
    return sp.expand(fac * res)

x, y = sp.symbols('x y')
F_hom = sp.expand(y**6 * Fz.subs(Z, x / y))
# Clebsch invariants A, B, C, D of binary sextic F:
# A = (F, F)_6
# i = (F, F)_4 (degree 4)
# B = (i, i)_4
# j = (F, i)_4 (degree 2)
# C = (i, j^2)_4
# D = (j, j)_2  (or Delta = (F, i)_? Wait: Clebsch D = (j, j)_2 is degree 6? No! Let's check weights!)
# deg(F) = 6 (weight 1 in coeffs)
# A = (F, F)_6 -> deg 2 in coeffs
# i = (F, F)_4 -> deg 2 in coeffs, binary quartic
# B = (i, i)_4 -> deg 4 in coeffs
# j = (F, i)_4 -> deg 3 in coeffs, binary quadratic
# C = (i, j^2)_4 -> deg 2 + 6 = 8? Wait: Clebsch C has degree 6 in coeffs: (j, j)_2 has deg 6!
# Wait: A (deg 2), B (deg 4), C (deg 6), D (deg 10)!
# Let's compute A, B, C_6 = (j, j)_2, and check standard Igusa-Clebsch I2, I4, I6, I10!
A_cl = sp.factor(transvectant(F_hom, F_hom, 6, x, y, 6, 6))
i_cov = transvectant(F_hom, F_hom, 4, x, y, 6, 6)
B_cl = sp.factor(transvectant(i_cov, i_cov, 4, x, y, 4, 4))
j_cov = transvectant(F_hom, i_cov, 4, x, y, 6, 4)
C_cl = sp.factor(transvectant(j_cov, j_cov, 2, x, y, 2, 2))
print("\n=== 2. Clebsch Invariants of F_Z ===")
print("A (deg 2) =", A_cl)
print("B (deg 4) =", B_cl)
print("C (deg 6) =", C_cl)
print("disc (deg 10) =", disc_Fz)
