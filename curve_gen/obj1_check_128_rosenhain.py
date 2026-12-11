import json, itertools

with open('/Users/tim/.gemini/antigravity/brain/f13a8663-245e-4d6d-b0ff-d2fe5cb8b67d/scratch/track1_kummer/params_128bit.json') as f:
    d = json.load(f)

p = int(d['p'])
O = [int(x) for x in d['O_can']]
D2 = [int(x) for x in d['dual_sq']]
roots = [int(x) for x in d['roots']]

print("Legendre(O_can)  =", [1 if pow(x, (p-1)//2, p) == 1 else -1 for x in O])
print("Legendre(dual_sq)=", [1 if pow(x, (p-1)//2, p) == 1 else -1 for x in D2])

# Compute all 120 Rosenhain values lambda = (r3-r1)(r2-r0) / ((r3-r0)(r2-r1)) mod p
lams = set()
for r0, r1, r2, r3 in itertools.permutations(roots, 4):
    val = ((r3 - r1)*(r2 - r0) * pow(((r3 - r0)*(r2 - r1))%p, -1, p)) % p
    lams.add(val)

print(f"Distinct cross-ratios of 6 roots: {len(lams)}")

# Check Gaudry's formulas:
# 1) (x*y)/(z*w) of O:
for perm in itertools.permutations(range(4)):
    i, j, k, l = perm
    val = (O[i]*O[j]*pow((O[k]*O[l])%p, -1, p)) % p
    if val in lams: print(f"  O[{i}]*O[{j}]/(O[{k}]*O[{l}]) IN LAMS!")
    val2 = (D2[i]*D2[j]*pow((D2[k]*D2[l])%p, -1, p)) % p
    if val2 in lams: print(f"  D2[{i}]*D2[{j}]/(D2[{k}]*D2[{l}]) IN LAMS!")

# 2) What about the 3 Gaudry cross-ratios of the Kummer quartic / Rosenhain from (A^2, B^2, C^2, D^2) and (a0, b0, c0, d0)?
# Remember Gaudry (2007) Section 3.1 / Thomae:
#   e_num / e_den = (a0*c0 + b0*d0) / (a0*c0 - b0*d0) !!
#   AND lambda = (a0*c0)/(b0*d0) ... wait: in Gaudry (2007), the DUAL Kummer has (A, B, C, D) = sqrt(D2)!
#   Notice Legendre(dual_sq) above! Let's see if all 4 D2 have the SAME Legendre symbol (so A:B:C:D IS rational in P^3(F_p))!
#   Also check (D2[i]+D2[j])/(D2[i]-D2[j]) and (O[i]*O[j] + O[k]*O[l])/(O[i]*O[j] - O[k]*O[l])!
for perm in itertools.permutations(range(4)):
    i, j, k, l = perm
    num = (O[i]*O[j] + O[k]*O[l]) % p
    den = (O[i]*O[j] - O[k]*O[l]) % p
    if den != 0 and (num * pow(den, -1, p)) % p in lams:
        print(f"  (O[{i}]O[{j}]+O[{k}]O[{l}])/(O[{i}]O[{j}]-O[{k}]O[{l}]) IN LAMS!")
    num2 = (O[i]*O[i]*O[j]*O[j] + O[k]*O[k]*O[l]*O[l]) % p
    den2 = (O[i]*O[i]*O[j]*O[j] - O[k]*O[k]*O[l]*O[l]) % p
    if den2 != 0 and (num2 * pow(den2, -1, p)) % p in lams:
        print(f"  (O^2...+) IN LAMS!")

# 3) Check sqrt of A2/B2, C2/D2 if they have same Legendre!
def sqrt_p(x):
    x %= p
    if pow(x, (p-1)//2, p) != 1: return None
    return pow(x, (p+1)//4, p) # p = 3 mod 4!

# Check products O[i]*O[j]*O[k]*O[l] and D2[i]*D2[j]*D2[k]*D2[l]
s_O = sqrt_p((O[0]*O[1]*O[2]*O[3]) % p)
s_D = sqrt_p((D2[0]*D2[1]*D2[2]*D2[3]) % p)
print("sqrt(prod O) exists?", s_O is not None, "sqrt(prod D2) exists?", s_D is not None)

# Check Gaudry (2007) / BCHL (2013) EXACT Rosenhain formula:
# In BCHL (2013) Section 2.2:
#   Given (a,b,c,d) = O, (A^2, B^2, C^2, D^2) = D2:
#   Wait: BCHL uses:
#     e = (A*B + C*D), f = (A*B - C*D)? No, if A,B,C,D are in F_p up to common factor:
#     Let's scale D2 by a non-square if all 4 are non-squares!
if all(pow(x, (p-1)//2, p) == 1 for x in D2) or all(pow(x, (p-1)//2, p) != 1 for x in D2):
    sc = 1 if pow(D2[0], (p-1)//2, p) == 1 else 2
    while pow((D2[0]*sc)%p, (p-1)//2, p) != 1: sc += 1
    ABCD = [sqrt_p((x*sc)%p) for x in D2]
    print("A,B,C,D ALL exist projectively over F_p!")
    for perm in itertools.permutations(range(4)):
        i, j, k, l = perm
        val = (ABCD[i]*ABCD[j]*pow((ABCD[k]*ABCD[l])%p, -1, p)) % p
        if val in lams: print(f"  ABCD[{i}]*ABCD[{j}]/(ABCD[{k}]*ABCD[{l}]) IN LAMS!")
        num = (ABCD[i]*ABCD[j] + ABCD[k]*ABCD[l]) % p
        den = (ABCD[i]*ABCD[j] - ABCD[k]*ABCD[l]) % p
        if den != 0 and (num * pow(den, -1, p)) % p in lams:
            print(f"  (ABCD[{i}]ABCD[{j}]+ABCD[{k}]ABCD[{l}])/(...) IN LAMS!")
        # Also (A*C + B*D)/(A*C - B*D) * ...
        # Wait: in Gaudry (2007) p. 6:
        #   lambda = (a*c)/(b*d) ? No, lambda = (A*C)/(B*D) for the 2-isogenous curve!
        #   What about e/f = (A*B + C*D)/(A*B - C*D) -> mu = (c*e)/(d*f)?
        for sgn in (1, -1):
            # Test (a*c)/(b*d) etc with sqrt(O_i) if O has uniform Legendre:
            pass
# Also test uniform Legendre on O!
if all(pow(x, (p-1)//2, p) == 1 for x in O) or all(pow(x, (p-1)//2, p) != 1 for x in O):
    sc = 1
    while pow((O[0]*sc)%p, (p-1)//2, p) != 1: sc += 1
    sqO = [sqrt_p((x*sc)%p) for x in O]
    print("sqrt(O) ALL exist projectively over F_p!")
    for perm in itertools.permutations(range(4)):
        i, j, k, l = perm
        val = (sqO[i]*sqO[j]*pow((sqO[k]*sqO[l])%p, -1, p)) % p
        if val in lams: print(f"  sqO[{i}]*sqO[{j}]/(sqO[{k}]*sqO[{l}]) IN LAMS!")

# Wait: what about the EXACT formula for the 6 roots from the Kummer quartic / theta constants (Gaudry 2007 eq (2)-(3))?
# Let's check (O[i]^2*O[j]^2 - O[k]^2*O[l]^2) ratios or (A^2 B^2 - C^2 D^2)!
for i, j, k, l in itertools.permutations(range(4)):
    # Check (D2[i]*D2[j] - D2[k]*D2[l]) / (D2[i]*D2[k] - D2[j]*D2[l])
    num = (D2[i]*D2[j] - D2[k]*D2[l]) % p
    den = (D2[i]*D2[k] - D2[j]*D2[l]) % p
    if den != 0 and (num * pow(den, -1, p)) % p in lams:
        print(f"  (D2[{i}]D2[{j}]-D2[{k}]D2[{l}])/(D2[{i}]D2[{k}]-D2[{j}]D2[{l}]) IN LAMS!")
    num2 = (O[i]*O[j] - O[k]*O[l]) % p
    den2 = (O[i]*O[k] - O[j]*O[l]) % p
    if den2 != 0 and (num2 * pow(den2, -1, p)) % p in lams:
        print(f"  (O[{i}]O[{j}]-O[{k}]O[{l}])/(O[{i}]O[{k}]-O[{j}]O[{l}]) IN LAMS!")
    # Check (O[i]^2 - O[j]^2)/(O[k]^2 - O[l]^2) etc:
    num3 = (O[i]*O[i] - O[j]*O[j]) % p
    den3 = (O[k]*O[k] - O[l]*O[l]) % p
    if den3 != 0 and (num3 * pow(den3, -1, p)) % p in lams:
        print(f"  (O[{i}]^2-O[{j}]^2)/(O[{k}]^2-O[{l}]^2) IN LAMS!")
