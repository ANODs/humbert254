import json, itertools

with open('/Users/tim/.gemini/antigravity/brain/f13a8663-245e-4d6d-b0ff-d2fe5cb8b67d/scratch/track1_kummer/params_128bit.json') as f:
    d = json.load(f)

p = int(d['p'])
a, b, c, dd = [int(x) for x in d['O_can']]
A2, B2, C2, D2 = [int(x) for x in d['dual_sq']]
roots = [int(x) for x in d['roots']]

lam_target = (A2 * C2 * pow((B2 * D2) % p, -1, p)) % p

# Find ALL Rosenhain triples (lam, mu, nu) with lam == lam_target!
for r0, r1, r2, r3, r4, r5 in itertools.permutations(roots):
    def mob(z):
        return ((z - r1)*(r2 - r0) * pow(((z - r0)*(r2 - r1))%p, -1, p)) % p
    if mob(r3) == lam_target:
        mu, nu = mob(r4), mob(r5)
        # Check mu / nu !
        ratio = (mu * pow(nu, -1, p)) % p
        # Check if ratio == (C2*B2)/(D2*A2) or (C2*A2)/(D2*B2) or (B2*C2)/(A2*D2)!
        if ratio == (C2 * B2 * pow((D2 * A2) % p, -1, p)) % p:
            ef = (mu * D2 * pow(C2, -1, p)) % p
            print("FOUND! mu/nu = (C2*B2)/(D2*A2), so mu = C2/D2 * ef, nu = A2/B2 * ef!")
            print("  ef =", ef)
            # Check what ef is in terms of a,b,c,dd and A2,B2,C2,D2!
            # Remember Gaudry (2007) / BCHL (2013):
            #   ef = (a*b + c*d) / (a*b - c*d)  or  (a*c + b*d)/(a*c - b*d)  or  (a*d + b*c)/(a*d - b*c)
            #   OR with sqrt(a*b*c*d)!!
            def sqrt_p(x):
                x %= p
                return pow(x, (p+1)//4, p) if pow(x, (p-1)//2, p) == 1 else None
            # Check (x + y)/(x - y) for (a*b, c*d), (a*c, b*d), (a*d, b*c) and squared versions!
            pairs = [
                ("ab,cd", (a*b)%p, (c*dd)%p),
                ("ac,bd", (a*c)%p, (b*dd)%p),
                ("ad,bc", (a*dd)%p, (b*c)%p),
                ("a2b2,c2d2", (a*a*b*b)%p, (c*c*dd*dd)%p),
                ("a2c2,b2d2", (a*a*c*c)%p, (b*b*dd*dd)%p),
                ("a2d2,b2c2", (a*a*dd*dd)%p, (b*b*c*c)%p),
                ("a2+b2,c2+d2", (a*a+b*b)%p, (c*c+dd*dd)%p),
                ("A2B2,C2D2", (A2*B2)%p, (C2*D2)%p),
                ("A2C2,B2D2", (A2*C2)%p, (B2*D2)%p),
                ("A2D2,B2C2", (A2*D2)%p, (B2*C2)%p),
            ]
            for nm, x1, x2 in pairs:
                for val_name, v in [
                    (f"({nm}: + / -)", ((x1+x2)*pow((x1-x2)%p,-1,p))%p),
                    (f"({nm}: - / +)", ((x1-x2)*pow((x1+x2)%p,-1,p))%p),
                ]:
                    if v == ef or (v * ef) % p == 1 or v == (-ef) % p:
                        print("  EXACT MATCH:", val_name, "eq ef?", v == ef, "eq 1/ef?", (v*ef)%p==1)
            # Also check ef + 1/ef = (x^2 + y^2) / (x^2 - y^2) etc!
            ef_sum = (ef + pow(ef, -1, p)) % p
            print("  ef + 1/ef =", ef_sum)
            # Check quadratic eq for ef: (a*b + c*d) / (a*b - c*d) etc with sqrt(a), sqrt(b), sqrt(c), sqrt(d)!
            sa, sb, sc, sd = [sqrt_p(x) for x in (a, b, c, dd)]
            for s1 in (1, -1):
                for s2 in (1, -1):
                    for s3 in (1, -1):
                        pa, pb, pc, pd = sa, (s1*sb)%p, (s2*sc)%p, (s3*sd)%p
                        for nm, x1, x2 in [("ab,cd",(pa*pb)%p,(pc*pd)%p),("ac,bd",(pa*pc)%p,(pb*pd)%p),("ad,bc",(pa*pd)%p,(pb*pc)%p)]:
                            v1 = ((x1+x2)*pow((x1-x2)%p,-1,p))%p
                            if v1 == ef or (v1*ef)%p == 1:
                                print(f"  SQRT MATCH! {nm} signs=({s1},{s2},{s3}): (x1+x2)/(x1-x2) == {'ef' if v1==ef else '1/ef'}!!")
            break
