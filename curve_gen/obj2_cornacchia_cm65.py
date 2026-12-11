import math, sympy as sp
from fractions import Fraction
import mpmath as mp

# First, get exact rational (a, b) for C4 [5, 85, 1445] to 80 digits (and verify C4 [5, 65, 845] + C4 [5, 10, 20])!
# Also verify our 4x4 LLL Cornacchia algorithm for C4 [5, 65, 845] against exact point counts on primes p < 200!

def lll_reduce_4x4(B_int, Gram_float):
    """
    Simple exact 4x4 LLL on integer row vectors B_int (4x4 list of ints)
    using high-precision float/mpmath Gram matrix G of the basis.
    Wait: since we have 127-bit integers, use mpmath with dps=100 for Gram-Schmidt!
    """
    mp.mp.dps = 120
    n = 4
    B = [list(row) for row in B_int]
    def dot(u, v):
        s = mp.mpf(0)
        for i in range(n):
            for j in range(n):
                if u[i] and v[j]:
                    s += u[i] * v[j] * Gram_float[i][j]
        return s

    def gs():
        Bstar = [[mp.mpf(x) for x in row] for row in B]
        mu = [[mp.mpf(0)]*n for _ in range(n)]
        Bnorm = [mp.mpf(0)]*n
        for i in range(n):
            for j in range(i):
                # dot(B[i], Bstar[j])
                s = mp.mpf(0)
                for a in range(n):
                    for b in range(n):
                        s += B[i][a] * Bstar[j][b] * Gram_float[a][b]
                mu[i][j] = s / Bnorm[j]
                for a in range(n):
                    Bstar[i][a] -= mu[i][j] * Bstar[j][a]
            s = mp.mpf(0)
            for a in range(n):
                for b in range(n):
                    s += Bstar[i][a] * Bstar[i][b] * Gram_float[a][b]
            Bnorm[i] = s
        return mu, Bnorm

    mu, Bnorm = gs()
    k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > mp.mpf('0.501'):
                q = int(mp.nint(mu[k][j]))
                for a in range(n):
                    B[k][a] -= q * B[j][a]
                mu, Bnorm = gs()
        if Bnorm[k] >= (mp.mpf('0.75') - mu[k][k-1]**2) * Bnorm[k-1]:
            k += 1
        else:
            B[k], B[k-1] = B[k-1], B[k]
            mu, Bnorm = gs()
            k = max(k - 1, 1)
    return B

# Build exact arithmetic and Cornacchia solver for K = Q[x]/(x^4 + 65x^2 + 845)!
# Basis of O_K: [1, w, theta, w*theta] where w^2 = 1 + w, theta = (w + eta)/2, eta^2 = -39 + 13*w.
# Check theta^2 - w*theta + (10 - 3*w) = 0!
# Wait: w^2 - eta^2 = (1 + w) - (-39 + 13*w) = 40 - 12*w = 4*(10 - 3*w).
# So theta^2 = w*theta - 10 + 3*w!
def mul_OK65(x, y):
    # x = (x0 + x1*w) + (x2 + x3*w)*theta
    # w^2 = 1 + w; theta^2 = (-10 + 3*w) + w*theta
    x0, x1, x2, x3 = x
    y0, y1, y2, y3 = y
    def mk(a0, a1, b0, b1):
        return (a0*b0 + a1*b1, a0*b1 + a1*b0 + a1*b1)
    p00 = mk(x0, x1, y0, y1)
    p11 = mk(x2, x3, y2, y3)
    p01 = mk(x0, x1, y2, y3)
    p10 = mk(x2, x3, y0, y1)
    # p11 * theta^2 = p11 * (-10 + 3*w) + p11 * w * theta
    t0 = mk(p11[0], p11[1], -10, 3)
    t1 = mk(p11[0], p11[1], 0, 1)
    return (p00[0] + t0[0], p00[1] + t0[1], p01[0] + p10[0] + t1[0], p01[1] + p10[1] + t1[1])

def sigma_OK65(x):
    # Generator sigma of Gal(K/Q) = C4:
    # sigma(sqrt(5)) = -sqrt(5) => sigma(w) = 1 - w!
    # What is sigma(eta)? eta^2 = (-65 + 13*sqrt(5))/2, sigma(eta)^2 = (-65 - 13*sqrt(5))/2!
    # Notice eta * sigma(eta) = +/- sqrt(845) = +/- 13*sqrt(5) (Wait: eta1 = i*sqrt((65-13s5)/2), eta2 = i*sqrt((65+13s5)/2), so eta1*eta2 = -sqrt(845) = -13*sqrt(5))!
    # Let's express sigma(eta) in terms of eta and w:
    #   sigma(eta) = (-13*sqrt(5)) / eta = -13*sqrt(5) * eta / eta^2
    #   eta^2 = 13*(-5 + sqrt(5))/2 => 1/eta^2 = 2*(-5 - sqrt(5)) / (13 * 20) = (-5 - sqrt(5)) / 130
    #   So sigma(eta) = -13*sqrt(5) * (-5 - sqrt(5)) / 130 * eta = (5*sqrt(5) + 5) / 10 * eta = ((1 + sqrt(5))/2) * eta = w * eta !!
    # WAIT A SECOND!! CHECK THAT!!
    #   (w * eta)^2 = w^2 * eta^2 = ((3+sqrt(5))/2) * 13*(-5+sqrt(5))/2 = 13 * (-10 - 2*sqrt(5))/4 = 13*(-5 - sqrt(5))/2 = sigma(eta)^2 !!
    # OH!! HOW CLEAN IS THAT?! sigma(eta) = w * eta !!
    # Check sigma^2(eta) = sigma(w)*sigma(eta) = (1-w)*w*eta = -eta (complex conjugation!! EXACT!!)!
    # Now compute sigma(theta) = sigma((w + eta)/2) = ((1 - w) + w*eta)/2!
    # Since eta = 2*theta - w:
    #   sigma(theta) = (1 - w + w*(2*theta - w))/2 = (1 - w - (1 + w) + 2*w*theta)/2 = -w + w*theta !!
    # CHECK: sigma^2(theta) = -(1-w) + (1-w)*(-w + w*theta) = -1 + w - w + w^2 + (w - w^2)*theta = -1 + (1+w) - theta = w - theta = conj(theta)!! EXACT!!
    x0, x1, x2, x3 = x
    # x = x0 + x1*w + x2*theta + x3*w*theta
    # sigma(w) = 1 - w
    # sigma(theta) = -w + w*theta
    # sigma(w*theta) = (1-w)*(-w + w*theta) = -w + w^2 + (w - w^2)*theta = 1 - theta!
    return (
        x0 + x1 + x3,
        -x1 - x2,
        -x3,
        x2,
    )

def conj_OK65(x):
    return sigma_OK65(sigma_OK65(x))

def norm_OK65(x):
    p1 = mul_OK65(x, sigma_OK65(x))
    p2 = mul_OK65(p1, conj_OK65(p1))
    assert p2[1] == 0 and p2[2] == 0 and p2[3] == 0
    return p2[0]

# Precompute 4x4 Gram matrix of basis [1, w, theta, w*theta] under T2(x) = |phi1(x)|^2 + |phi2(x)|^2:
mp.mp.dps = 120
sq5 = mp.sqrt(5)
w1 = (1 + sq5) / 2
w2 = (1 - sq5) / 2
e1 = mp.mpc(0, mp.sqrt((65 - 13*sq5) / 2))
e2 = mp.mpc(0, mp.sqrt((65 + 13*sq5) / 2))
th1 = (w1 + e1) / 2
th2 = (w2 + e2) / 2
B_emb = [(mp.mpf(1), mp.mpf(1)), (w1, w2), (th1, th2), (w1*th1, w2*th2)]
Gram65 = [[mp.re(B_emb[i][0]*mp.conj(B_emb[j][0]) + B_emb[i][1]*mp.conj(B_emb[j][1])) for j in range(4)] for i in range(4)]

def sqrt_mod(a, p):
    a %= p
    if a == 0: return 0
    if pow(a, (p - 1) // 2, p) != 1: return None
    if p % 4 == 3: return pow(a, (p + 1) // 4, p)
    q = p - 1; s = 0
    while q % 2 == 0: q //= 2; s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1: z += 1
    m = s; c = pow(z, q, p); t = pow(a, q, p); r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1; tmp = (t * t) % p
        while tmp != 1: tmp = (tmp * tmp) % p; i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i; c = (b * b) % p; t = (t * c) % p; r = (r * b) % p
    return r

def cornacchia_cm65(p):
    """
    Given a prime p splitting completely in K = Q[x]/(x^4 + 65x^2 + 845),
    returns the Frobenius Weil numbers pi in O_K with pi * conj(pi) = p,
    and the candidate (u, v, N, N') where pi + conj(pi) = u + v*w!
    """
    if p % 5 not in (1, 4): return None
    s5 = sqrt_mod(5, p)
    if s5 is None: return None
    inv2 = (p + 1) // 2
    rw = ((1 + s5) * inv2) % p
    # eta^2 = -39 + 13*w mod p
    rhs = (-39 + 13 * rw) % p
    reta = sqrt_mod(rhs, p)
    if reta is None: return None
    rth = ((rw + reta) * inv2) % p
    rwth = (rw * rth) % p
    # Prime ideal P = { (c0, c1, c2, c3) in Z^4 : c0 + c1*rw + c2*rth + c3*rwth == 0 mod p }
    # Basis of P:
    B = [
        [p, 0, 0, 0],
        [-rw % p, 1, 0, 0],
        [-rth % p, 0, 1, 0],
        [-rwth % p, 0, 0, 1],
    ]
    # Wait: use balanced residues in [-p/2, p/2]
    for i in range(1, 4):
        if B[i][0] > p // 2: B[i][0] -= p
    Bred = lll_reduce_4x4(B, Gram65)
    # Find shortest vector with norm == p!
    gamma = None
    for row in Bred:
        if norm_OK65(row) == p:
            gamma = tuple(row)
            break
    if gamma is None:
        # Try small combinations of Bred rows
        for c0 in range(-2, 3):
            for c1 in range(-2, 3):
                for c2 in range(-2, 3):
                    for c3 in range(-2, 3):
                        if (c0,c1,c2,c3) == (0,0,0,0): continue
                        v = tuple(c0*Bred[0][j] + c1*Bred[1][j] + c2*Bred[2][j] + c3*Bred[3][j] for j in range(4))
                        if norm_OK65(v) == p:
                            gamma = v; break
                    if gamma: break
                if gamma: break
            if gamma: break
    assert gamma is not None, f"Failed to find generator of norm {p}!"
    # Two choices of CM type (up to sign): pi_a = gamma * sigma(gamma), pi_b = gamma * sigma^3(gamma) = conj(sigma(pi_a))!
    # Wait: pi_b = sigma^3(pi_a)! Because (gamma * sigma^3(gamma)) = sigma^3(sigma(gamma) * gamma) = sigma^3(pi_a)!
    # And sigma(pi_a) simply conjugates t = pi + conj(pi) in Q(sqrt(5)), which gives the EXACT SAME characteristic polynomial chi_pi(T)!!
    # WAIT A SECOND!! CHECK THAT!!
    # Let pi_1 = gamma * sigma(gamma).
    # Then pi_1 * conj(pi_1) = gamma * sigma(gamma) * sigma^2(gamma) * sigma^3(gamma) = N(gamma) = p!
    # What is the OTHER Weil number for the same prime p?
    # Since K is cyclic C4, the ONLY Weil numbers of norm p (up to sign +/-1) are +/- pi_1 and +/- sigma(pi_1),
    # and sigma(pi_1) has the EXACT SAME charpoly as pi_1!!
    # SO THERE IS ONLY ONE PAIR (N, N') (CURVE AND ITS QUADRATIC TWIST) FOR EVERY SPLIT PRIME p!!
    pi1 = mul_OK65(gamma, sigma_OK65(gamma))
    assert mul_OK65(pi1, conj_OK65(pi1)) == (p, 0, 0, 0)
    # Trace t = pi1 + conj(pi1) in O_5 = Z[w]:
    tr = tuple(pi1[i] + conj_OK65(pi1)[i] for i in range(4))
    assert tr[2] == 0 and tr[3] == 0
    u_w, v_w = tr[0], tr[1] # t1 = u_w + v_w*w, t2 = u_w + v_w*(1-w)
    # a1 = t1 + t2 = 2*u_w + v_w, d = |v_w| (since t1 - t2 = v_w*sqrt(5))!
    # Group order N = N_{Q(sqrt5)/Q}(p + 1 - (u_w + v_w*w)):
    # N(A + B*w) = A^2 + A*B - B^2!
    def norm5(A, B): return A*A + A*B - B*B
    N_plus  = norm5(p + 1 - u_w, -v_w)
    N_minus = norm5(p + 1 + u_w,  v_w)
    return (u_w, v_w, N_plus, N_minus, pi1)

# TEST AGAINST EXACT POINT COUNTS ON SMALL PRIMES p < 150!
from obj2_find_cm_curves import frob_rm_disc
a65 = Fraction(247, 250)
b65 = Fraction(84669, 100000)
print("=== VERIFYING CORNACCHIA-LLL FOR C4 [5, 65, 845] AGAINST EXACT POINT COUNTS ===")
for p in [19, 59, 61, 89, 101, 109, 131, 149]:
    u_w, v_w, Np, Nm, pi1 = cornacchia_cm65(p)
    r = frob_rm_disc(a65, b65, p)
    sf, a1, a2, d_int, ord_ok = r
    N_exact = 1 - a1 + a2 - p*a1 + p*p
    assert N_exact in (Np, Nm), f"Mismatch at p={p}: exact={N_exact}, pred={(Np, Nm)}"
    a1_pred = 2*u_w + v_w
    assert abs(a1_pred) == abs(a1) and abs(v_w) == d_int
    print(f"  p={p:3d}: EXACT MATCH! N_exact={N_exact}, pred=({Np}, {Nm}), (u_w, v_w)=({u_w}, {v_w}), pi1 mod 2 = {[x%2 for x in pi1]}")
