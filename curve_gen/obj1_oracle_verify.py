import json, sympy as sp

# 1. Generate exact integer formulas for Clebsch A, B, C of quintic x*(x-1)*(x-l)*(x-m)*(x-n)
f0,f1,f2,f3,f4,f5, x, y = sp.symbols('f0 f1 f2 f3 f4 f5 x y')
F = f5*x**5*y + f4*x**4*y**2 + f3*x**3*y**3 + f2*x**2*y**4 + f1*x*y**5 + f0*y**6
def tv(f, g, k, df, dg):
    res = 0
    for i in range(k+1):
        res += ((-1)**i) * sp.binomial(k, i) * sp.diff(f, x, k-i, y, i) * sp.diff(g, x, i, y, k-i)
    fac = sp.factorial(df - k) * sp.factorial(dg - k) / (sp.factorial(df) * sp.factorial(dg))
    return sp.expand(fac * res)

A_q = tv(F, F, 6, 6, 6).subs({f0: 0, f5: 1})
i_q = tv(F, F, 4, 6, 6).subs({f0: 0, f5: 1})
B_q = tv(i_q, i_q, 4, 4, 4)
j_q = tv(F.subs({f0: 0, f5: 1}), i_q, 4, 6, 4)
C_q = tv(j_q, j_q, 2, 2, 2)

for name, expr in [('A', A_q), ('B', B_q), ('C', C_q)]:
    num, den = sp.fraction(sp.together(expr))
    print(f"{name}_num (denom={den}) =", sp.expand(num))

# Verify the COMPLETE pipeline: O_can -> (lam, mu, nu) -> Clebsch (A,B,C,D) -> 3-line H_5 oracle on params_128bit.json!
with open('/Users/tim/.gemini/antigravity/brain/f13a8663-245e-4d6d-b0ff-d2fe5cb8b67d/scratch/track1_kummer/params_128bit.json') as f:
    d = json.load(f)

p = int(d['p'])
a0, b0, c0, d0 = [int(x) for x in d['O_can']]
A2, B2, C2, D2 = [int(x) for x in d['dual_sq']]

lam = (A2 * C2 * pow((B2 * D2) % p, -1, p)) % p
ef  = ((a0*b0 - c0*d0) * pow((a0*b0 + c0*d0) % p, -1, p)) % p
mu  = (C2 * ef * pow(D2, -1, p)) % p
nu  = (A2 * ef * pow(B2, -1, p)) % p

f4v = -(1 + lam + mu + nu) % p
f3v = (lam + mu + nu + lam*mu + lam*nu + mu*nu) % p
f2v = -(lam*mu + lam*nu + mu*nu + lam*mu*nu) % p
f1v = (lam*mu*nu) % p

def ev(expr):
    num, den = sp.fraction(sp.together(expr))
    return (int(num.subs({f1: f1v, f2: f2v, f3: f3v, f4: f4v})) * pow(int(den), -1, p)) % p

Av, Bv, Cv = ev(A_q), ev(B_q), ev(C_q)
Dv = pow((lam*mu*nu*(lam-1)*(mu-1)*(nu-1)*(lam-mu)*(lam-nu)*(mu-nu)) % p, 2, p)

r1 = (Av * Av * pow(Bv, -1, p)) % p
r2 = (pow(Av, 3, p) * pow(Cv, -1, p)) % p
r3 = (pow(Av, 5, p) * pow(Dv, -1, p)) % p

# 3-line H_5 oracle:
# 25*(8t-3)^2 - 2*r1*(112t^2 - 184t + 147) == 0 mod p
# => (1600 - 224*r1)*t^2 + (-1200 + 368*r1)*t + (225 - 294*r1) == 0
qa = (1600 - 224*r1) % p
qb = (-1200 + 368*r1) % p
qc = (225 - 294*r1) % p
disc_q = (qb*qb - 4*qa*qc) % p
assert pow(disc_q, (p-1)//2, p) == 1, "disc_q not square!"
sq = pow(disc_q, (p+1)//4, p)
inv2a = pow((2*qa)%p, -1, p)
inv3 = pow(3, -1, p); inv9 = pow(9, -1, p); inv81 = pow(81, -1, p)
inv_m128_9 = pow((-128*inv9)%p, -1, p)

hit = False
for sgn in (1, -1):
    t = ((-qb + sgn*sq) * inv2a) % p
    At = (5 * inv3 * (3 - 8*t)) % p
    C6 = (-2 * inv81 * (1024*pow(t,3,p) + 8528*pow(t,2,p) - 15048*t + 3969)) % p
    G5 = (20*t*t - 45*t + 27) % p
    s = ((pow(At, 3, p) * pow(r2, -1, p) - C6) * inv_m128_9) % p
    lhs = (12800000 * pow(G5 - s, 2, p) * r3) % p
    rhs = pow(At, 5, p)
    if lhs == rhs:
        hit = True
        print(f"ORACLE VERIFIED 100% ON 128-BIT CURVE! t={t}, s={s}")
assert hit
