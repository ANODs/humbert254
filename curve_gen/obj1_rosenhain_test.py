import sys
sys.path.insert(0, '/Users/tim/.gemini/antigravity/brain/f13a8663-245e-4d6d-b0ff-d2fe5cb8b67d/scratch/track1_kummer')
from step8_verify_kcan import sqrt_mod_p, hadamard

# From step8_verify_kcan.py on p=61, a=1, b=32:
# Let's check what O_can and roots are by importing/computing directly!
p = 61
av, bv = 1, 32
Fz = [(5*av*av - 4*bv)%p, (-4*bv)%p, 0, (10*av)%p, 0, (-4)%p, 1]
def peval(f, x, p):
    r = 0
    for c in reversed(f): r = (r*x + c) % p
    return r

roots = [z for z in range(p) if peval(Fz, z, p) == 0]
print("p=61 roots:", roots)

# Compute Clebsch invariants of any monic/general sextic f = [f0, f1, f2, f3, f4, f5, f6] mod p!
# Using exact formulas for Clebsch A, B, C, D of f(x) = sum f_i x^i (deg 5 or 6):
# Wait: let's compute exact Clebsch A, B, C, D via SymPy ONCE for a general sextic [f0..f6], save as pure python!
import sympy as sp
f0,f1,f2,f3,f4,f5,f6, x, y = sp.symbols('f0 f1 f2 f3 f4 f5 f6 x y')
F = f6*x**6 + f5*x**5*y + f4*x**4*y**2 + f3*x**3*y**3 + f2*x**2*y**4 + f1*x*y**5 + f0*y**6
def tv(f, g, k, df, dg):
    res = 0
    for i in range(k+1):
        res += ((-1)**i) * sp.binomial(k, i) * sp.diff(f, x, k-i, y, i) * sp.diff(g, x, i, y, k-i)
    fac = sp.factorial(df - k) * sp.factorial(dg - k) / (sp.factorial(df) * sp.factorial(dg))
    return sp.expand(fac * res)

A_g = tv(F, F, 6, 6, 6)
i_g = tv(F, F, 4, 6, 6)
B_g = tv(i_g, i_g, 4, 4, 4)
j_g = tv(F, i_g, 4, 6, 4)
C_g = tv(j_g, j_g, 2, 2, 2)

# For Rosenhain f(x) = x(x-1)(x-l)(x-m)(x-n) (f6=0, f5=1, f0=0):
l, m, n = sp.symbols('l m n')
F_ros = sp.Poly(x*(x-1)*(x-l)*(x-m)*(x-n), x)
cs = [F_ros.nth(i) for i in range(7)]
subs_ros = dict(zip([f0,f1,f2,f3,f4,f5,f6], cs))

A_ros = sp.expand(A_g.subs(subs_ros))
B_ros = sp.expand(B_g.subs(subs_ros))
C_ros = sp.expand(C_g.subs(subs_ros))
# Discriminant of x(x-1)(x-l)(x-m)(x-n) as binary sextic (with root at inf):
D_ros = (l*m*n*(l-1)*(m-1)*(n-1)*(l-m)*(l-n)*(m-n))**2

print("A_ros terms:", len(sp.Add.make_args(A_ros)))
print("B_ros terms:", len(sp.Add.make_args(B_ros)))
print("C_ros terms:", len(sp.Add.make_args(C_ros)))

# Test on p=61 curve! Send roots[0]->inf, roots[1]->0, roots[2]->1 via Mobius!
r = roots
def mob(z):
    # (z - r[1])/(z - r[0]) * (r[2] - r[0])/(r[2] - r[1])
    num = ((z - r[1]) * (r[2] - r[0])) % p
    den = ((z - r[0]) * (r[2] - r[1])) % p
    return (num * pow(den, -1, p)) % p

lv, mv, nv = mob(r[3]), mob(r[4]), mob(r[5])
print("p=61 Rosenhain (l, m, n) =", (lv, mv, nv))

# Evaluate Clebsch A, B, C, D of Rosenhain mod p!
def ev_rat_mod(expr, subs_d, p):
    val = expr.subs(subs_d)
    num, den = sp.fraction(sp.together(val))
    return (int(num) * pow(int(den), -1, p)) % p

Ar = ev_rat_mod(A_ros, {l: lv, m: mv, n: nv}, p)
Br = ev_rat_mod(B_ros, {l: lv, m: mv, n: nv}, p)
Cr = ev_rat_mod(C_ros, {l: lv, m: mv, n: nv}, p)
Dr = int(D_ros.subs({l: lv, m: mv, n: nv})) % p

# Compare ratios with clebsch_ab_mod(1, 32, 61)!
inv3, inv9, inv81 = pow(3,-1,p), pow(9,-1,p), pow(81,-1,p)
A_ab = (5 * inv3 * (3*av*av - 8*bv)) % p
B_ab = (2 * inv9 * (147*av**4 - 184*av**2*bv + 112*bv**2)) % p
C_ab = (-2 * inv81 * (3969*av**6 + 14400*av**5 - 15048*av**4*bv - 23040*av**3*bv + 8528*av**2*bv**2 + 576*av*bv**3 + 9216*av*bv**2 + 1024*bv**3)) % p
G_ab = (27*av**5 - 25*av**4 - 45*av**3*bv + 40*av**2*bv + 20*av*bv**2 - bv**3 - 16*bv**2) % p
D_ab = (12800000 * G_ab * G_ab) % p

print("Ratio A^2/B: Ros =", (Ar*Ar*pow(Br,-1,p))%p, " vs ab =", (A_ab*A_ab*pow(B_ab,-1,p))%p)
print("Ratio A^3/C: Ros =", (pow(Ar,3,p)*pow(Cr,-1,p))%p, " vs ab =", (pow(A_ab,3,p)*pow(C_ab,-1,p))%p)
print("Ratio A^5/D: Ros =", (pow(Ar,5,p)*pow(Dr,-1,p))%p, " vs ab =", (pow(A_ab,5,p)*pow(D_ab,-1,p))%p)
