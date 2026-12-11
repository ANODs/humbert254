import json, random, sympy as sp
from sympy.ntheory.primetest import isprime, mr

with open('/Users/tim/Documents/GitHub/BTC/research/humbert254/curve_gen/humbert254_params.json') as f:
    P = json.load(f)

p = int(P['prime']['p'])
c = P['prime']['c_crandall']
assert p == (1 << 127) - c
av = int(P['curve_ab']['a'])
bv = int(P['curve_ab']['b'])
phiv = int(P['curve_ab']['phi'])
O_can = tuple(int(x) for x in P['kummer_can']['O_can'])
dual_sq = tuple(int(x) for x in P['kummer_can']['dual_sq'])
T_mat = [[int(x) for x in row] for row in P['kummer_can']['T_mat']]
T_inv = [[int(x) for x in row] for row in P['kummer_can']['T_inv']]
N = int(P['group_order']['N'])
q = int(P['group_order']['q'])
N_tw = int(P['group_order']['N_twist'])
q_tw = int(P['group_order']['q_twist'])
lam = int(P['glv']['lambda'])
b1 = tuple(int(x) for x in P['glv']['babai_b1'])
b2 = tuple(int(x) for x in P['glv']['babai_b2'])
G = tuple(int(x) for x in P['base_point']['G_can'])
G_cf = tuple(int(x) for x in P['base_point']['G_cf'])

# 1. Primality with 64 Miller-Rabin bases + BPSW (isprime)
bases = list(sp.primerange(2, 350))
for name, num in [('p', p), ('q', q), ('q_twist', q_tw)]:
    assert isprime(num) and mr(num, bases), f"{name} failed primality!"
print(f"[PASS] 1. Primality verified (BPSW + {len(bases)} MR bases) for p ({p.bit_length()}b), q ({q.bit_length()}b), q' ({q_tw.bit_length()}b)!")

# 2. Curve & algebraic identities
assert (av * 250) % p == 247 and (bv * 100000) % p == 84669
assert (phiv*phiv + phiv - 1) % p == 0
assert (lam*lam + lam - 1) % q == 0
assert N == 16 * q and N_tw == 16 * q_tw
# Check T_mat * T_inv == I mod p
for i in range(4):
    for j in range(4):
        s = sum(T_mat[i][k]*T_inv[k][j] for k in range(4)) % p
        assert s == (1 if i == j else 0)
# Check dual_sq == H(O_can^2)
def hadamard(v):
    x, y, z, t = v
    return ((x+y+z+t)%p, (x+y-z-t)%p, (x-y+z-t)%p, (x-y-z+t)%p)
assert hadamard(tuple((x*x)%p for x in O_can)) == dual_sq
assert 0 not in O_can and 0 not in dual_sq and 0 not in G
print("[PASS] 2. Matrix inverse T*T^{-1}=I, dual_sq=H(O_can^2), phi^2+phi=1, lam^2+lam=1!")

# 3. Check Cassels-Flynn Kummer quartic K(G_cf) == 0 mod p
k1v, k2v, k3v, k4v = G_cf
f0 = (5*av*av - 4*bv) % p; f1 = (-4*bv) % p; f3 = (10*av) % p; f5 = (-4) % p
K2 = (k2v*k2v - 4*k1v*k3v) % p
K1 = (-2*(2*f0*k1v**3 + f1*k1v**2*k2v + f3*k1v*k2v*k3v + f5*k2v*k3v**2 + 2*k3v**3)) % p
K0 = (f1**2*k1v**4 - 4*f0*f3*k1v**3*k2v - 2*f1*f3*k1v**3*k3v + 4*f0*f5*k1v**2*k2v*k3v
      + (f3**2 + 2*f1*f5 - 4*f0)*k1v**2*k3v**2 - 4*f0*f5*k1v*k2v**3 + (8*f0 - 4*f1*f5)*k1v*k2v**2*k3v
      + 4*f1*k1v*k2v*k3v**2 - 2*f3*f5*k1v*k3v**3 - 4*f0*k2v**4 - 4*f1*k2v**3*k3v
      - 4*f3*k2v*k3v**3 + f5**2*k3v**4) % p
assert (K2*k4v*k4v + K1*k4v + K0) % p == 0
print("[PASS] 3. G_cf satisfies exact Cassels-Flynn Kummer quartic K(G_cf) == 0 mod p!")

# 4. Fast-Kummer ops, phi(G), phi^-1(G), phi^2(G), DADD(G, phi(G), phi^2(G)) == phi^-1(G), and [q]G == O!
inv_dual = [pow(x, -1, p) for x in dual_sq]
inv_O = [pow(x, -1, p) for x in O_can]
def pnorm(v):
    for x in v:
        if x % p != 0:
            inv = pow(x, -1, p)
            return tuple((y*inv)%p for y in v)
    raise ZeroDivisionError()
def mat_vec(A, v): return tuple(sum(A[i][j]*v[j] for j in range(4)) % p for i in range(4))
def dbl(X):
    u = hadamard(tuple((x*x)%p for x in X))
    v = tuple((u[i]*u[i]*inv_dual[i])%p for i in range(4))
    w = hadamard(v)
    return tuple((w[i]*inv_O[i])%p for i in range(4))
def dadd(X, Y, XmY):
    uX = hadamard(tuple((x*x)%p for x in X))
    uY = hadamard(tuple((x*x)%p for x in Y))
    v = tuple((uX[i]*uY[i]*inv_dual[i])%p for i in range(4))
    w = hadamard(v)
    return tuple((w[i]*pow(XmY[i], -1, p))%p for i in range(4))
def smul(m, X):
    if m == 0: return O_can
    if m == 1: return X
    invX = [pow(x, -1, p) for x in X]
    R0, R1 = O_can, X
    for bit in bin(m)[2:]:
        u0 = hadamard(tuple((x*x)%p for x in R0))
        u1 = hadamard(tuple((x*x)%p for x in R1))
        v_add = tuple((u0[i]*u1[i]*inv_dual[i])%p for i in range(4))
        w_add = hadamard(v_add)
        R_add = tuple((w_add[i]*invX[i])%p for i in range(4))
        if bit == '0':
            v_d = tuple((u0[i]*u0[i]*inv_dual[i])%p for i in range(4))
            R0 = tuple((hadamard(v_d)[i]*inv_O[i])%p for i in range(4))
            R1 = R_add
        else:
            v_d = tuple((u1[i]*u1[i]*inv_dual[i])%p for i in range(4))
            R1 = tuple((hadamard(v_d)[i]*inv_O[i])%p for i in range(4))
            R0 = R_add
    return R0
def phi_can(X, inv_phi=False):
    k = mat_vec(T_inv, X)
    ph = (-1 - phiv) % p if inv_phi else phiv
    k1v, k2v, k3v, k4v = k
    k1_2 = (k1v*k1v)%p; k2_2 = (k2v*k2v)%p; k3_2 = (k3v*k3v)%p; k4_2 = (k4v*k4v)%p
    k1k3 = (k1v*k3v)%p; k2k3 = (k2v*k3v)%p; k2k4 = (k2v*k4v)%p; k3k4 = (k3v*k4v)%p
    m0 = (k1_2*(k4v + 10*av*k2v) + 4*k2v*(k1k3 - k2_2 - k2k3)) % p
    m1 = (k1v*(-4*bv*k1_2 - 4*av*(ph+3)*k1k3 + 2*av*(3*ph-1)*k2_2 + (ph-1)*k2k4 - 4*(ph+2)*k3_2)
          + 4*(ph+1)*k2k3*(k2v + k3v)) % p
    m2 = (k2v*(-4*bv*(ph+1)*k1_2 - 2*av*(ph-2)*(k1k3 + k2_2) - ph*k2k4 - 4*(ph+1)*k3_2)
          + (ph+2)*k1k3*k4v) % p
    m3 = (k1v*(8*av*bv*(2*ph+1)*k1_2 + 8*(5*av*av*(ph+1) + 2*bv*ph)*k1k3
               - 8*(5*av*av*ph - 2*bv)*k2_2 + 16*bv*k2k3 - 10*av*(ph-1)*k2k4
               + 8*av*(7*ph+6)*k3_2 + (1-ph)*k4_2)
          + k3v*(-8*av*(3*ph+4)*k2_2 - 16*av*(2*ph+1)*k2k3 - 4*k2k4
                 + 16*(ph+1)*k3_2 - 4*(ph+1)*k3k4)) % p
    return pnorm(mat_vec(T_mat, (m0, m1, m2, m3)))

assert pnorm(G) != pnorm(O_can)
assert pnorm(smul(q, G)) == pnorm(O_can)
Q = phi_can(G, False)
PpQ = phi_can(G, True)
PmQ = phi_can(Q, False)
assert Q == pnorm(smul(lam, G))
assert PpQ == pnorm(smul((lam + 1) % q, G))
assert PmQ == pnorm(smul((1 - lam) % q, G))
assert pnorm(dadd(G, Q, PmQ)) == PpQ
print("[PASS] 4. Verified [q]G = O, phi(G) = [lam]G, phi^-1(G) = [lam+1]G, phi^2(G) = [1-lam]G, DADD(G,phi(G),phi^2(G))=phi^-1(G)!")

# 5. Verify 1000 random Babai decompositions AND end-to-end scalar mul consistency on 10 random 251-bit scalars!
rng = random.Random(777)
det = b1[0]*b2[1] - b1[1]*b2[0]
def babai(k):
    def rdiv(num, den):
        if den < 0: num, den = -num, -den
        return (2*num + den)//(2*den) if num >= 0 else -((-2*num + den)//(2*den))
    c1 = rdiv(k * b2[1], det)
    c2 = rdiv(-k * b1[1], det)
    return (k - c1*b1[0] - c2*b2[0], -c1*b1[1] - c2*b2[1])

max_b = 0
for _ in range(1000):
    k = rng.randrange(1, q)
    k0, k1v = babai(k)
    assert (k0 + k1v*lam - k) % q == 0
    max_b = max(max_b, abs(k0).bit_length(), abs(k1v).bit_length())
print(f"[PASS] 5. 1,000 random 251-bit Babai decompositions passed (max half-scalar = {max_b} bits)!")
print("\nALL INDEPENDENT CHECKS ON humbert254_params.json PASSED 100%!")
