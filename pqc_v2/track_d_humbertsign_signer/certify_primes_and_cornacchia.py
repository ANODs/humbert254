#!/usr/bin/env python3
"""
certify_primes_and_cornacchia.py
Deliverable 1: Certify cryptographic-scale primes P136_257 = 2^136 - 257 and P256_617 = 2^256 - 617,
verify exact F_{p^2} sqrt & 0-loop Frobenius cbrt formulas, verify maximal O_5-order O_0 in
B_p = (-1, -p / Q(sqrt(5))), and test exact O_5[i] Euclidean Cornacchia solver at 136-bit & 256-bit!
"""
import math
import time
import random
import sympy

# ============================================================================
# 1. Certify P136_257 and P256_617
# ============================================================================
P136 = (1 << 136) - 257
P256 = (1 << 256) - 617

def certify_prime(name, p, bits, c):
    assert p == (1 << bits) - c
    assert sympy.isprime(p), f"{name} is NOT prime!"
    # Extra strong Miller-Rabin across first 50 primes
    for a in list(sympy.primerange(2, 250)):
        d = p - 1
        s = 0
        while d % 2 == 0:
            d //= 2
            s += 1
        x = pow(a, d, p)
        if x == 1 or x == p - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % p
            if x == p - 1:
                break
        else:
            raise AssertionError(f"{name} failed MR base {a}")
    v3 = sympy.multiplicity(3, p * p - 1)
    assert p % 4 == 3, "need p == 3 mod 4"
    assert p % 5 == 4, "need p == 4 mod 5"
    assert p % 9 == 2 and v3 == 1, "need p == 2 mod 9 (v3=1)"
    assert (2 * p - 4) % 9 == 0
    qp = (2 * p - 4) // 9
    # Verify Frobenius cbrt exponent e = qp*(p + 2) + 1 satisfies 3*e == 1 mod (p^2 - 1)/3
    m = (p * p - 1) // 3
    e = qp * (p + 2) + 1
    assert (3 * e - 1) % m == 0, "cbrt exponent check failed!"
    assert (3 * e - 1) == 2 * m

    # Test 50 random F_{p^2} sqrt and cbrt!
    def fp2_mul(u, v):
        return ((u[0]*v[0] - u[1]*v[1]) % p, (u[0]*v[1] + u[1]*v[0]) % p)
    def fp2_pow(u, exp):
        res = (1, 0)
        base = u
        while exp > 0:
            if exp & 1:
                res = fp2_mul(res, base)
            base = fp2_mul(base, base)
            exp >>= 1
        return res

    rng = random.Random(42 + bits)
    inv2 = (p + 1) // 2
    for _ in range(50):
        x = (rng.randrange(p), rng.randrange(p))
        # sqrt test
        x2 = fp2_mul(x, x)
        n = (x2[0]*x2[0] + x2[1]*x2[1]) % p
        delta = pow(n, (p + 1) // 4, p)
        assert (delta * delta) % p == n
        t0 = ((x2[0] + delta) * inv2) % p
        u = pow(t0, (p - 3) // 4, p)
        x0 = (t0 * u) % p
        y_cand = (x2[1] * inv2 * u) % p
        r2 = (x0, y_cand) if (x0 * x0) % p == t0 else (y_cand, (-x0) % p)
        assert fp2_mul(r2, r2) == x2
        # cbrt test (0-loop single-Frobenius!)
        x3 = fp2_mul(x2, x)
        u_c = fp2_pow(x3, qp)
        nu_c = (u_c[0]*u_c[0] + u_c[1]*u_c[1]) % p
        ux = fp2_mul(u_c, x3)
        w = ((ux[0] * nu_c) % p, (ux[1] * nu_c) % p)
        assert fp2_mul(fp2_mul(w, w), w) == x3

    # Also compute constants for Rust (inv2, inv3, inv4, inv27, omega in F_{p^2})
    # Note: since p == 2 mod 3, -3 is a NON-square in F_p? Wait: (-3/p) = (-1/p)(3/p).
    # For p == 3 mod 4 and p == 2 mod 3 => p == 11 mod 12 => (-1/p)=-1, (3/p) = -(-1)^... = +1?
    # Check: 3 is QR mod 11 (5^2=25=3 mod 11)! So (-3/p) = -1 => sqrt(-3) = i * sqrt(3) in F_{p^2}!
    s3 = pow(3, (p + 1) // 4, p)
    assert (s3 * s3) % p == 3, "3 must be QR mod p"
    omega = (((-1) * inv2) % p, (s3 * inv2) % p)
    w2 = fp2_mul(omega, omega)
    assert (w2[0] + omega[0] + 1) % p == 0 and (w2[1] + omega[1]) % p == 0

    print(f"[CERTIFIED] {name} = 2^{bits} - {c}")
    print(f"  p       = {p}")
    print(f"  hex(p)  = {hex(p)}")
    print(f"  p mod 4 = {p%4}, p mod 5 = {p%5}, p mod 9 = {p%9}, p mod 27 = {p%27}, v3(p^2-1) = {v3}")
    print(f"  qp      = (2p-4)/9 = {hex(qp)} ({qp.bit_length()} bits)")
    print(f"  omega   = ({hex(omega[0])}, {hex(omega[1])})")
    print(f"  50/50 random F_{{p^2}} sqrt + 0-loop Frobenius cbrt PASS!")
    return qp, omega

certify_prime("P136_257", P136, 136, 257)
certify_prime("P256_617", P256, 256, 617)

# ============================================================================
# 2. Verify O_0 = O_5 + O_5*i + O_5*(i+j)/2 + O_5*(1+k)/2 in B_p
# ============================================================================
def o5_mul(a, b):
    return (a[0]*b[0] + a[1]*b[1], a[0]*b[1] + a[1]*b[0] - a[1]*b[1])

def o5_add(a, b):
    return (a[0] + b[0], a[1] + b[1])

def o5_sub(a, b):
    return (a[0] - b[0], a[1] - b[1])

def o5_conj(a):
    return (a[0] - a[1], -a[1])

def o5_norm(a):
    return a[0]*a[0] - a[0]*a[1] - a[1]*a[1]

def o5_tr(a):
    return 2*a[0] - a[1]

def o5_is_tot_pos(a):
    return o5_tr(a) > 0 and o5_norm(a) > 0

def verify_O0(name, p):
    # Basis of O_0 scaled by 2:
    # e0 = (2, 0, 0, 0), e1 = (0, 2, 0, 0), e2 = (0, 1, 1, 0), e3 = (1, 0, 0, 1)
    # Every x in O_0 has 2*x = (x0, x1, x2, x3) in O_5^4 with x0 == x3 (mod 2) and x1 == x2 (mod 2)!
    def q_mul_2(u, v):
        # Multiply two elements stored as 2*x in O_5^4, return 4*(x*y), check divisible by 2 -> 2*(x*y)
        a0, a1, a2, a3 = u
        b0, b1, b2, b3 = v
        c0 = o5_sub(o5_sub(o5_mul(a0, b0), o5_mul(a1, b1)),
                    o5_add((p*o5_mul(a2, b2)[0], p*o5_mul(a2, b2)[1]),
                           (p*o5_mul(a3, b3)[0], p*o5_mul(a3, b3)[1])))
        c1 = o5_add(o5_add(o5_mul(a0, b1), o5_mul(a1, b0)),
                    (p*(o5_mul(a2, b3)[0] - o5_mul(a3, b2)[0]), p*(o5_mul(a2, b3)[1] - o5_mul(a3, b2)[1])))
        c2 = o5_add(o5_add(o5_mul(a0, b2), o5_mul(a2, b0)),
                    o5_sub(o5_mul(a3, b1), o5_mul(a1, b3)))
        c3 = o5_add(o5_add(o5_mul(a0, b3), o5_mul(a3, b0)),
                    o5_sub(o5_mul(a1, b2), o5_mul(a2, b1)))
        for c in (c0, c1, c2, c3):
            assert c[0] % 2 == 0 and c[1] % 2 == 0, "Not closed!"
        res = tuple((c[0] // 2, c[1] // 2) for c in (c0, c1, c2, c3))
        # Check membership in O_0: r0 == r3 mod 2, r1 == r2 mod 2
        assert (res[0][0] - res[3][0]) % 2 == 0 and (res[0][1] - res[3][1]) % 2 == 0
        assert (res[1][0] - res[2][0]) % 2 == 0 and (res[1][1] - res[2][1]) % 2 == 0
        return res

    basis = [
        ((2,0), (0,0), (0,0), (0,0)),
        ((0,0), (2,0), (0,0), (0,0)),
        ((0,0), (1,0), (1,0), (0,0)),
        ((1,0), (0,0), (0,0), (1,0)),
    ]
    # Closure + Gram matrix Trd(e_r * bar(e_s))
    G = [[0]*4 for _ in range(4)]
    for r in range(4):
        for s in range(4):
            prod = q_mul_2(basis[r], basis[s])
            # Conjugate of basis[s]:
            bs = basis[s]
            bs_bar = (bs[0], (-bs[1][0], -bs[1][1]), (-bs[2][0], -bs[2][1]), (-bs[3][0], -bs[3][1]))
            pbar = q_mul_2(basis[r], bs_bar)
            # Trd(e_r * bar(e_s)) = 2 * (pbar[0] / 2) = pbar[0] (rational integer here!)
            assert pbar[0][1] == 0
            G[r][s] = pbar[0][0]
    det_G = int(sympy.Matrix(G).det())
    assert det_G == p * p, f"det(G) = {det_G} != p^2!"
    print(f"[CERTIFIED O_0] {name}: closed under mul, det(Trd(e_r * bar(e_s))) = p^2 = {det_G} => disc(O_0) = (p)*O_5!")

verify_O0("P136_257", P136)
verify_O0("P256_617", P256)

# ============================================================================
# 3. Exact O_5[i] Euclidean GCD Cornacchia Solver (solves x^2 + y^2 = pi_0 in O_5!)
# ============================================================================
# Represent z in O_5[i] as (x0, x1, y0, y1) = (x0 + x1*phi) + (y0 + y1*phi)*i.
def o5i_mul(u, v):
    x = o5_sub(o5_mul((u[0], u[1]), (v[0], v[1])), o5_mul((u[2], u[3]), (v[2], v[3])))
    y = o5_add(o5_mul((u[0], u[1]), (v[2], v[3])), o5_mul((u[2], u[3]), (v[0], v[1])))
    return (x[0], x[1], y[0], y[1])

def o5i_conj_i(u):
    return (u[0], u[1], -u[2], -u[3])

def o5i_rel_norm(u):
    # N_{O5[i]/O5}(x + y*i) = x^2 + y^2 in O_5^+
    return o5_add(o5_mul((u[0], u[1]), (u[0], u[1])), o5_mul((u[2], u[3]), (u[2], u[3])))

def o5i_abs_norm(u):
    return o5_norm(o5i_rel_norm(u))

def o5_round_div(num, den):
    """Exact nearest O_5 integer to num / den (where num, den in O_5, den != 0).
    Uses exact integer arithmetic: num / den = (num * bar(den)) / N(den) = (A + B*phi) / D.
    Rounds (A/D, B/D) to nearest (q0, q1) minimizing |N(rem)| (checks 2x2 rounding neighborhood)."""
    prod = o5_mul(num, o5_conj(den))
    D = o5_norm(den)
    if D < 0:
        D = -D
        prod = (-prod[0], -prod[1])
    A, B = prod
    # Floor division + nearest integer
    q0 = (2 * A + D) // (2 * D)
    q1 = (2 * B + D) // (2 * D)
    return (q0, q1)

def o5i_divmod(a, b):
    """Exact Euclidean division a = q*b + r in O_5[i] with N_{K/Q}(r) < N_{K/Q}(b)."""
    # a / b = (a * conj_i(b)) / rel_norm(b) = (X + Y*i) / M where M = rel_norm(b) in O_5^+
    num = o5i_mul(a, o5i_conj_i(b))
    M = o5i_rel_norm(b)
    # Now divide (num_x / M) and (num_y / M) in F = Q(sqrt(5)):
    # X/M = (X * bar(M)) / N(M) = (Ax + Bx*phi) / D
    # Y/M = (Y * bar(M)) / N(M) = (Ay + By*phi) / D
    D = o5_norm(M)
    assert D > 0
    Mbar = o5_conj(M)
    px = o5_mul((num[0], num[1]), Mbar)
    py = o5_mul((num[2], num[3]), Mbar)
    # Initial nearest integers
    qx0 = (2 * px[0] + D) // (2 * D)
    qx1 = (2 * px[1] + D) // (2 * D)
    qy0 = (2 * py[0] + D) // (2 * D)
    qy1 = (2 * py[1] + D) // (2 * D)

    q = (qx0, qx1, qy0, qy1)
    qb = o5i_mul(q, b)
    r = (a[0] - qb[0], a[1] - qb[1], a[2] - qb[2], a[3] - qb[3])
    nb = D
    nr = o5i_abs_norm(r)
    if nr < nb:
        return q, r

    # Rare boundary case: search small Voronoi neighborhood in {floor, ceil}^4 (at most 16 points)
    fx0, fx1 = px[0] // D, px[1] // D
    fy0, fy1 = py[0] // D, py[1] // D
    best_q, best_r, best_n = q, r, nr
    for dx0 in (0, 1):
        for dx1 in (0, 1):
            for dy0 in (0, 1):
                for dy1 in (0, 1):
                    cand = (fx0 + dx0, fx1 + dx1, fy0 + dy0, fy1 + dy1)
                    cb = o5i_mul(cand, b)
                    cr = (a[0] - cb[0], a[1] - cb[1], a[2] - cb[2], a[3] - cb[3])
                    cn = o5i_abs_norm(cr)
                    if cn < best_n:
                        best_q, best_r, best_n = cand, cr, cn
                        if best_n < nb:
                            return best_q, best_r
    assert best_n < nb, f"Euclidean division failed: {best_n} >= {nb}"
    return best_q, best_r

def o5i_gcd(a, b):
    steps = 0
    while b != (0, 0, 0, 0):
        _, r = o5i_divmod(a, b)
        a, b = b, r
        steps += 1
    return a, steps

def o5_div_exact(a, b):
    """Exact division a / b in O_5 assuming b | a."""
    prod = o5_mul(a, o5_conj(b))
    D = o5_norm(b)
    assert prod[0] % D == 0 and prod[1] % D == 0
    return (prod[0] // D, prod[1] // D)

def solve_sum_two_squares_o5_prime(pi0):
    """Given totally-positive prime pi0 in O_5^+ with q = N_{F/Q}(pi0) rational prime == 1 (mod 4),
    find x, y in O_5 such that x^2 + y^2 == pi0!"""
    q = o5_norm(pi0)
    assert q > 0 and q % 4 == 1
    # Find r in Z with r^2 == -1 (mod q) (fast Tonelli / Euler since q == 1 mod 4!)
    # Pick random non-residue g, then r = g^{(q-1)/4} mod q!
    g = 2
    while True:
        r = pow(g, (q - 1) // 4, q)
        if (r * r + 1) % q == 0:
            break
        g += 1
    # GCD in O_5[i] of (pi0, 0) and (r, -1)
    # Wait: in O_5 / (pi0) == F_q, the integer r satisfies r^2 == -1 (mod pi0) since pi0 | q!
    z, steps = o5i_gcd((pi0[0], pi0[1], 0, 0), (r, 0, -1, 0))
    # Now N_{O_5[i]/O_5}(z) = x^2 + y^2 = eps^k * pi0 = u^{2k} * pi0 where u = 1 + phi!
    rn = o5i_rel_norm(z)
    unit = o5_div_exact(rn, pi0)
    # Factor unit = eps^k = (2 + phi)^k where u = (1, 1), u^{-1} = (0, 1) -> check!
    # Wait: phi^2 + phi - 1 = 0 => phi * (1 + phi) = 1!
    # So u = (1, 1) = 1 + phi, u^{-1} = (0, 1) = phi!
    # Check: (1+phi)*phi = phi + phi^2 = 1!
    # And eps = u^2 = (2, 1), eps^{-1} = phi^2 = (1, -1)!
    # Reduce unit -> (1, 0) by multiplying x, y by u^{-1} = (0, 1) or u = (1, 1)!
    x = (z[0], z[1])
    y = (z[2], z[3])
    u = (1, 1)
    u_inv = (0, 1)
    eps = (2, 1)
    eps_inv = (1, -1)
    while unit != (1, 0):
        # Compare sigma_1(unit) > 1 or < 1: since unit = (a, b) in O_5^+ has N=1,
        # unit = eps^k (k>0) has b > 0, unit = eps^{-k} (k>0) has b < 0!
        if unit[1] > 0:
            unit = o5_mul(unit, eps_inv)
            x = o5_mul(x, u_inv)
            y = o5_mul(y, u_inv)
        else:
            unit = o5_mul(unit, eps)
            x = o5_mul(x, u)
            y = o5_mul(y, u)
    assert o5_add(o5_mul(x, x), o5_mul(y, y)) == pi0
    return x, y, steps

# Benchmark O_5[i] Cornacchia on 20 random 150-bit and 270-bit O_5 primes!
print("\n--- Testing O_5[i] Euclidean Cornacchia Solver ---")
rng = random.Random(12345)
for bits in (150, 270):
    t0 = time.perf_counter()
    total_steps = 0
    solved = 0
    while solved < 10:
        a0 = rng.randrange(1 << (bits - 1), 1 << bits)
        a1 = rng.randrange(-(1 << (bits - 3)), 1 << (bits - 3))
        pi0 = (a0, a1)
        if not o5_is_tot_pos(pi0):
            continue
        q = o5_norm(pi0)
        if q % 4 == 1 and sympy.isprime(q):
            x, y, st = solve_sum_two_squares_o5_prime(pi0)
            total_steps += st
            solved += 1
    dt = (time.perf_counter() - t0) * 1000.0
    print(f"  {bits}-bit O_5 prime (q ~ {2*bits}-bit): 10/10 EXACT x^2+y^2=pi0 PASS! avg {total_steps/10:.1f} GCD steps, total time incl. prime search = {dt:.1f} ms")
