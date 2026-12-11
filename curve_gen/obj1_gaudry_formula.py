import sympy as sp

p = 61
av, bv = 1, 32
Fz = [(5*av*av - 4*bv)%p, (-4*bv)%p, 0, (10*av)%p, 0, (-4)%p, 1]
def peval(f, x, p):
    r = 0
    for c in reversed(f): r = (r*x + c) % p
    return r

def hadamard(P, p):
    x, y, z, t = P
    return ((x+y+z+t)%p, (x+y-z-t)%p, (x-y+z-t)%p, (x-y-z+t)%p)

def sqrt_mod(a, p):
    a %= p
    if a == 0: return 0
    if pow(a, (p-1)//2, p) != 1: return None
    for x in range(1, p):
        if (x*x) % p == a: return x

O_can = (26, 10, 58, 32)
a0, b0, c0, d0 = O_can
A2, B2, C2, D2 = hadamard(tuple((x*x)%p for x in O_can), p)
print(f"O_can = {O_can}")
print(f"(A^2, B^2, C^2, D^2) = {(A2, B2, C2, D2)}")
print("Legendre of A2,B2,C2,D2:", [pow(x, (p-1)//2, p) for x in (A2, B2, C2, D2)])
prod_ABCD2 = (A2 * B2 * C2 * D2) % p
print("Legendre of A2*B2*C2*D2:", pow(prod_ABCD2, (p-1)//2, p))

# Compute exact Clebsch ratios of our (1, 32) curve mod 61!
inv3, inv9, inv81 = pow(3,-1,p), pow(9,-1,p), pow(81,-1,p)
A_ab = (5 * inv3 * (3*av*av - 8*bv)) % p
B_ab = (2 * inv9 * (147*av**4 - 184*av**2*bv + 112*bv**2)) % p
C_ab = (-2 * inv81 * (3969*av**6 + 14400*av**5 - 15048*av**4*bv - 23040*av**3*bv + 8528*av**2*bv**2 + 576*av*bv**3 + 9216*av*bv**2 + 1024*bv**3)) % p
G_ab = (27*av**5 - 25*av**4 - 45*av**3*bv + 40*av**2*bv + 20*av*bv**2 - bv**3 - 16*bv**2) % p
D_ab = (12800000 * G_ab * G_ab) % p
target_ratios = (
    (A_ab*A_ab * pow(B_ab, -1, p)) % p,
    (pow(A_ab, 3, p) * pow(C_ab, -1, p)) % p,
    (pow(A_ab, 5, p) * pow(D_ab, -1, p)) % p,
)
print("Target Clebsch ratios (A^2/B, A^3/C, A^5/D) =", target_ratios)

# Compute Clebsch invariants of any Rosenhain (l, m, n) mod p directly from coefficients of x(x-1)(x-l)(x-m)(x-n)!
# Let's build fast exact Clebsch A, B, C, D of a quintic f5*x^5 + f4*x^4 + f3*x^3 + f2*x^2 + f1*x + f0 (f6=0):
f0,f1,f2,f3,f4,f5, x, y = sp.symbols('f0 f1 f2 f3 f4 f5 x y')
F = f5*x**5*y + f4*x**4*y**2 + f3*x**3*y**3 + f2*x**2*y**4 + f1*x*y**5 + f0*y**6
def tv(f, g, k, df, dg):
    res = 0
    for i in range(k+1):
        res += ((-1)**i) * sp.binomial(k, i) * sp.diff(f, x, k-i, y, i) * sp.diff(g, x, i, y, k-i)
    fac = sp.factorial(df - k) * sp.factorial(dg - k) / (sp.factorial(df) * sp.factorial(dg))
    return sp.expand(fac * res)

A_q = tv(F, F, 6, 6, 6)
i_q = tv(F, F, 4, 6, 6)
B_q = tv(i_q, i_q, 4, 4, 4)
j_q = tv(F, i_q, 4, 6, 4)
C_q = tv(j_q, j_q, 2, 2, 2)

# Clear denominators for fast integer eval:
# Check denominators of A_q, B_q, C_q!
print("A_q =", A_q)
print("B_q denom:", sp.fraction(sp.together(B_q))[1])
print("C_q denom:", sp.fraction(sp.together(C_q))[1])

# Make lambdas with integer coefficients (scaled by 15, 225, 3375 or whatever denom is):
def make_mod_fn(expr):
    num, den = sp.fraction(sp.together(expr))
    den = int(den)
    poly = sp.Poly(num, f0, f1, f2, f3, f4, f5)
    terms = [(int(c), m) for m, c in poly.terms()]
    def fn(cs, p):
        s = 0
        for c, (e0,e1,e2,e3,e4,e5) in terms:
            t = c % p
            if e0: t = (t * pow(cs[0], e0, p)) % p
            if e1: t = (t * pow(cs[1], e1, p)) % p
            if e2: t = (t * pow(cs[2], e2, p)) % p
            if e3: t = (t * pow(cs[3], e3, p)) % p
            if e4: t = (t * pow(cs[4], e4, p)) % p
            if e5: t = (t * pow(cs[5], e5, p)) % p
            s = (s + t) % p
        return (s * pow(den, -1, p)) % p
    return fn

fnA = make_mod_fn(A_q)
fnB = make_mod_fn(B_q)
fnC = make_mod_fn(C_q)

def rosenhain_ratios(l, m, n, p):
    # x(x-1)(x-l)(x-m)(x-n)
    # = x * (x^4 - (1+l+m+n)x^3 + (l+m+n+lm+ln+mn)x^2 - (lm+ln+mn+lmn)x + lmn)
    f0 = 0
    f5 = 1
    f4 = -(1 + l + m + n) % p
    f3 = (l + m + n + l*m + l*n + m*n) % p
    f2 = -(l*m + l*n + m*n + l*m*n) % p
    f1 = (l*m*n) % p
    cs = (f0, f1, f2, f3, f4, f5)
    A = fnA(cs, p); B = fnB(cs, p); C = fnC(cs, p)
    D = pow((l*m*n*(l-1)*(m-1)*(n-1)*(l-m)*(l-n)*(m-n)) % p, 2, p)
    if 0 in (A, B, C, D): return None
    return ((A*A*pow(B,-1,p))%p, (pow(A,3,p)*pow(C,-1,p))%p, (pow(A,5,p)*pow(D,-1,p))%p)

# Test Gaudry's formula!
# In Gaudry (2007) / BCHL (2013):
#   e0/f0 = (A*B + C*D) / (A*B - C*D)  or permutations of (A,B,C,D) / (a,b,c,d)!
# Since A2*B2*C2*D2 is a square mod 61, let R = sqrt(A2*B2*C2*D2)!
# Notice (A*B + C*D)/(A*B - C*D) = (A2*B2 + C2*D2 + 2*R) / (A2*B2 - C2*D2) !
R = sqrt_mod(prod_ABCD2, p)
print("R = sqrt(A2*B2*C2*D2) =", R)

# Try all 3 pairings of {A,B,C,D} and all permutations of (a0,b0,c0,d0) for lambda = a*c/(b*d), mu = c*e/(d*f), nu = a*e/(b*f):
import itertools
pairings = [
    ("AB,CD", (A2*B2)%p, (C2*D2)%p),
    ("AC,BD", (A2*C2)%p, (B2*D2)%p),
    ("AD,BC", (A2*D2)%p, (B2*C2)%p),
]
for pname, P1, P2 in pairings:
    if (P1 - P2) % p == 0: continue
    for sgn in (1, -1):
        ef = ((P1 + P2 + 2*sgn*R) * pow((P1 - P2) % p, -1, p)) % p
        for perm in itertools.permutations((a0, b0, c0, d0)):
            pa, pb, pc, pd = perm
            lam = (pa * pc * pow((pb * pd)%p, -1, p)) % p
            mu  = (pc * ef * pow(pd, -1, p)) % p
            nu  = (pa * ef * pow(pb, -1, p)) % p
            if len({0, 1, lam, mu, nu}) < 5: continue
            rr = rosenhain_ratios(lam, mu, nu, p)
            if rr == target_ratios:
                print(f"MATCH! pairing={pname}, sgn={sgn}, perm={perm} -> (lam,mu,nu)={(lam,mu,nu)}")
                break
        else:
            continue
        break
