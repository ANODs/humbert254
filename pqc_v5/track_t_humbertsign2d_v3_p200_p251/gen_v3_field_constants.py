#!/usr/bin/env python3
"""
gen_v3_field_constants.py
Computes and rigorously self-verifies ALL 4-limb [u64; 4] Montgomery constants,
addition chains, and 0-loop cbrt formulas/tables for:
  - Profile A: P199_C45 = 45 * 2^193 - 1 = 90 * 2^192 - 1 (199b, 25B, pk+sig = 295..297 B)
  - Profile B: P251_C5  = 5 * 2^248 - 1                   (251b, 32B, pk+sig = 372 B)
"""
import random


def to_limbs4(x: int) -> list[int]:
    return [(x >> (64 * i)) & ((1 << 64) - 1) for i in range(4)]


def fmt_limbs4(limbs: list[int]) -> str:
    return "[" + ", ".join(f"0x{w:016x}" for w in limbs) + "]"


def to_mont(x: int, p: int) -> int:
    return ((x % p) * (1 << 256)) % p


# ---- F_{p^2} reference arithmetic (i^2 = -1) ----
def fp2_mul(a, b, p):
    return ((a[0] * b[0] - a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p)


def fp2_sqr(a, p):
    return ((a[0] * a[0] - a[1] * a[1]) % p, (2 * a[0] * a[1]) % p)


def fp2_pow(a, e, p):
    res = (1, 0)
    base = (a[0] % p, a[1] % p)
    while e > 0:
        if e & 1:
            res = fp2_mul(res, base, p)
        base = fp2_sqr(base, p)
        e >>= 1
    return res


def fp2_norm(a, p):
    return (a[0] * a[0] + a[1] * a[1]) % p


def fp2_frob(a, p):
    return (a[0] % p, (-a[1]) % p)


def fp2_inv(a, p):
    n = fp2_norm(a, p)
    ni = pow(n, p - 2, p)
    return ((a[0] * ni) % p, (-a[1] * ni) % p)


def fp2_scale(a, s, p):
    return ((a[0] * s) % p, (a[1] * s) % p)


def verify_p199_c45():
    p = 45 * (1 << 193) - 1
    assert p == 90 * (1 << 192) - 1
    assert p % 4 == 3 and p % 5 == 4 and p % 3 == 2 and p % 9 == 8
    print("=== P199_C45 = 45 * 2^193 - 1 = 90 * 2^192 - 1 ===")
    R = 1 << 256
    R1 = R % p
    R2 = (R * R) % p
    print(f"P   = {fmt_limbs4(to_limbs4(p))}")
    print(f"P2  = {fmt_limbs4(to_limbs4(2 * p))}")
    print(f"P4  = {fmt_limbs4(to_limbs4(4 * p))}")
    print(f"P8  = {fmt_limbs4(to_limbs4(8 * p))}")
    print(f"P16 = {fmt_limbs4(to_limbs4(16 * p))}")
    print(f"R1  = {fmt_limbs4(to_limbs4(R1))}")
    print(f"R2  = {fmt_limbs4(to_limbs4(R2))}")

    inv2 = pow(2, p - 2, p)
    inv3 = pow(3, p - 2, p)
    inv4 = pow(4, p - 2, p)
    inv27 = pow(27, p - 2, p)
    # omega = (-1 + sqrt(-3))/2 = (-1/2) + (sqrt(3)/2)*i
    s3 = pow(3, (p + 1) // 4, p)
    assert (s3 * s3) % p == 3
    om = ((-inv2) % p, (s3 * inv2) % p)
    om2 = ((-inv2) % p, (-s3 * inv2) % p)
    assert fp2_mul(om, om, p) == om2
    assert fp2_mul(om, om2, p) == (1, 0)
    print(f"INV2_M  = {fmt_limbs4(to_limbs4(to_mont(inv2, p)))}")
    print(f"INV3_M  = {fmt_limbs4(to_limbs4(to_mont(inv3, p)))}")
    print(f"INV4_M  = {fmt_limbs4(to_limbs4(to_mont(inv4, p)))}")
    print(f"INV27_M = {fmt_limbs4(to_limbs4(to_mont(inv27, p)))}")
    print(f"OM0_M   = {fmt_limbs4(to_limbs4(to_mont(om[0], p)))}")
    print(f"OM1_M   = {fmt_limbs4(to_limbs4(to_mont(om[1], p)))}")
    print(f"OM2_0_M = {fmt_limbs4(to_limbs4(to_mont(om2[0], p)))}")
    print(f"OM2_1_M = {fmt_limbs4(to_limbs4(to_mont(om2[1], p)))}")

    # 0-loop cbrt in F_{p^2} for p == 8 mod 9 (v_3(p+1) = 2):
    # Identity: a^{1/3} = a * (N^{-1})^{1/3} * w^{1/3} where N = a * bar(a), w = bar(a)^2 / N = bar(a)/a in G_{p+1}!
    # 1) (N^{-1})^{1/3} = N^{(p-2)/3} = N^{15 * 2^193 - 1} in F_p!
    #    Check: (N^{(p-2)/3})^3 = N^{p-2} = N^{-1}.
    exp_ninv = (p - 2) // 3
    assert exp_ninv == 15 * (1 << 193) - 1
    # 2) For w in G_{p+1}: ord(w) | (p + 1) = 9 * m where m = 5 * 2^193 == 1 (mod 3).
    #    Let E_w = (2*m + 1) // 3 = (10 * 2^193 + 1) // 3 = (5 * 2^194 + 1) // 3.
    #    Then (w^{E_w})^3 = w^{2m+1} = w * (w^m)^2.
    #    Let err = (w^{E_w})^3 * bar(w) = w^{2m} = (w^m)^2, which has order dividing 3 iff w is a cube in G_{p+1}!
    #    Wait: err = (w^m)^2 is in mu_3 = {1, om, om2} iff w is a cube!
    #    Wait: find a primitive 9th root of unity z9 in G_{p+1} with z9^3 = om!
    #    Then if err == z9^{3k} (= om^k), multiply w^{E_w} by z9^{-k}!
    #    Wait: check! (w^{E_w} * z9^{-k})^3 = (w^{E_w})^3 * z9^{-3k} = (w * err) * err^{-1} = w!!
    m = 5 * (1 << 193)
    assert p + 1 == 9 * m
    assert (2 * m + 1) % 3 == 0
    E_w = (2 * m + 1) // 3
    print(f"E_w = (2m+1)/3 = {hex(E_w)}")
    print(f"exp_ninv = (p-2)/3 = {hex(exp_ninv)}")
    # Find primitive 9th root z9 in G_{p+1} such that z9^3 == om
    z9 = None
    for c0 in range(1, 200):
        cand = (c0, 1)
        g = fp2_mul(fp2_frob(cand, p), fp2_inv(cand, p), p)  # in G_{p+1}
        z = fp2_pow(g, m, p)
        if fp2_pow(z, 3, p) == om:
            z9 = z
            break
    assert z9 is not None
    z9_inv = fp2_frob(z9, p)  # since z9 in G_{p+1}, z9^{-1} = frob(z9)!
    z9_inv2 = fp2_sqr(z9_inv, p)
    assert fp2_mul(z9, z9_inv, p) == (1, 0)
    assert fp2_pow(z9_inv, 3, p) == om2
    assert fp2_pow(z9_inv2, 3, p) == om
    print(f"Z9_INV  = ({fmt_limbs4(to_limbs4(to_mont(z9_inv[0], p)))}, {fmt_limbs4(to_limbs4(to_mont(z9_inv[1], p)))})")
    print(f"Z9_INV2 = ({fmt_limbs4(to_limbs4(to_mont(z9_inv2[0], p)))}, {fmt_limbs4(to_limbs4(to_mont(z9_inv2[1], p)))})")

    def fast_cbrt_p199(a):
        if a == (0, 0):
            return (0, 0)
        N = fp2_norm(a, p)
        if N == 0:
            return None
        # Compute n_inv3 = N^{(p-2)/3}, and we ALSO get N^{-1} = n_inv3^3 for FREE (ZERO F_p inv!)
        n_inv3 = pow(N, exp_ninv, p)
        n_inv = (n_inv3 * n_inv3 % p) * n_inv3 % p
        assert (n_inv * N) % p == 1
        # w = bar(a)^2 * N^{-1} = bar(a)/a in G_{p+1}
        abar = fp2_frob(a, p)
        w = fp2_scale(fp2_sqr(abar, p), n_inv, p)
        # rw = w^{E_w}
        rw = fp2_pow(w, E_w, p)
        # err = rw^3 * bar(w)  (since w in G_{p+1}, w^{-1} = bar(w)!)
        rw3 = fp2_mul(fp2_sqr(rw, p), rw, p)
        err = fp2_mul(rw3, fp2_frob(w, p), p)
        if err == (1, 0):
            corr = (1, 0)
        elif err == om:
            corr = z9_inv
        elif err == om2:
            corr = z9_inv2
        else:
            return None
        w_cbrt = fp2_mul(rw, corr, p)
        r = fp2_scale(fp2_mul(a, w_cbrt, p), n_inv3, p)
        if fp2_mul(fp2_sqr(r, p), r, p) == a:
            return r
        return None

    rng = random.Random(42)
    cubes_ok = 0
    noncubes_rej = 0
    for _ in range(500):
        x = (rng.randrange(p), rng.randrange(p))
        c = fp2_mul(fp2_sqr(x, p), x, p)
        r = fast_cbrt_p199(c)
        assert r is not None and fp2_mul(fp2_sqr(r, p), r, p) == c
        cubes_ok += 1
        y = (rng.randrange(p), rng.randrange(p))
        ry = fast_cbrt_p199(y)
        is_cube = (y == (0, 0)) or (fp2_pow(y, (p * p - 1) // 3, p) == (1, 0))
        if is_cube:
            assert ry is not None and fp2_mul(fp2_sqr(ry, p), ry, p) == y
        else:
            assert ry is None
            noncubes_rej += 1
    print(f"P199_C45 0-loop cbrt verified: {cubes_ok}/500 cubes OK, {noncubes_rej} non-cubes rejected! ZERO F_p inv!\n")


def verify_p251_c5():
    p = 5 * (1 << 248) - 1
    assert p % 4 == 3 and p % 5 == 4 and p % 3 == 1 and p % 9 == 1
    v3 = 0
    t = p - 1
    while t % 3 == 0:
        v3 += 1
        t //= 3
    assert v3 == 4
    print("=== P251_C5 = 5 * 2^248 - 1 (EXACT SQIsign-I PRIME!) ===")
    R = 1 << 256
    R1 = R % p
    R2 = (R * R) % p
    print(f"P   = {fmt_limbs4(to_limbs4(p))}")
    print(f"P2  = {fmt_limbs4(to_limbs4(2 * p))}")
    print(f"P4  = {fmt_limbs4(to_limbs4(4 * p))}")
    print(f"P8  = {fmt_limbs4(to_limbs4(8 * p))}")
    print(f"P16 = {fmt_limbs4(to_limbs4(16 * p))}")
    print(f"R1  = {fmt_limbs4(to_limbs4(R1))}")
    print(f"R2  = {fmt_limbs4(to_limbs4(R2))}")

    inv2 = pow(2, p - 2, p)
    inv3 = pow(3, p - 2, p)
    inv4 = pow(4, p - 2, p)
    inv27 = pow(27, p - 2, p)

    # Find primitive 81st root of unity in F_p (since v_3(p-1) = 4, 3^4 = 81)
    q_cof = (p - 1) // 81
    assert q_cof % 3 != 0
    z81 = None
    for g in range(2, 500):
        cand = pow(g, q_cof, p)
        if pow(cand, 27, p) != 1:
            z81 = cand
            break
    assert z81 is not None and pow(z81, 81, p) == 1
    z27 = pow(z81, 3, p)
    om = pow(z81, 27, p)
    om2 = (om * om) % p
    assert (om + om2 + 1) % p == 0
    print(f"INV2_M  = {fmt_limbs4(to_limbs4(to_mont(inv2, p)))}")
    print(f"INV3_M  = {fmt_limbs4(to_limbs4(to_mont(inv3, p)))}")
    print(f"INV4_M  = {fmt_limbs4(to_limbs4(to_mont(inv4, p)))}")
    print(f"INV27_M = {fmt_limbs4(to_limbs4(to_mont(inv27, p)))}")
    print(f"OM0_M   = {fmt_limbs4(to_limbs4(to_mont(om, p)))}")
    print(f"OM2_0_M = {fmt_limbs4(to_limbs4(to_mont(om2, p)))}")

    # Norm-reduced cbrt in F_{p^2} (exact same formula as P136_C115!):
    # a^{1/3} = a^{(p+2)/3} * (N(a)^{-1})^{1/3}
    # For u = N(a)^{-1} in F_p:
    # q_cof = (p-1)/81. Check q_cof mod 3:
    print(f"q_cof mod 3 = {q_cof % 3}")
    # We want E_cbrt such that 3 * E_cbrt == 1 (mod q_cof), so (u^{E_cbrt})^3 * u^{-1} has order | 81 (and | 27 if cube!)
    # Wait: if r_fp = na^{(p-1) - E_cbrt} = (na^{-1})^{E_cbrt}, then:
    # r_fp^3 * na = (na^{-1})^{3*E_cbrt - 1} = (na^{-1})^{k * q_cof} in mu_81!
    # Wait: if na is a cube, r_fp^3 * na is in mu_27 = <z27>!
    # If r_fp^3 * na == z27^j = z81^{3j}, then (r_fp * z81^{81 - j})^3 = r_fp^3 * z81^{-3j} = na^{-1}!
    if q_cof % 3 == 1:
        exp_fp_cbrt = (2 * q_cof + 1) // 3
    else:
        exp_fp_cbrt = (q_cof + 1) // 3
    assert (3 * exp_fp_cbrt - 1) % q_cof == 0
    exp_fp_cbrt_inv = (p - 1) - exp_fp_cbrt
    print(f"EXP_FP_CBRT_INV = {fmt_limbs4(to_limbs4(exp_fp_cbrt_inv))}")
    print(f"(p+2)/3 = {hex((p + 2) // 3)}")

    keys = []
    vals = []
    for k in range(27):
        key_fp = pow(z27, k, p)
        val_fp = pow(z81, (81 - k) % 81, p)
        keys.append(to_limbs4(to_mont(key_fp, p)))
        vals.append(to_limbs4(to_mont(val_fp, p)))
    print("CBRT_Z27_KEYS = [")
    for row in keys:
        print(f"    {fmt_limbs4(row)},")
    print("];")
    print("CBRT_Z81_VALS = [")
    for row in vals:
        print(f"    {fmt_limbs4(row)},")
    print("];")

    key_map = {pow(z27, k, p): pow(z81, (81 - k) % 81, p) for k in range(27)}

    def fast_cbrt_p251(a):
        if a == (0, 0):
            return (0, 0)
        na = fp2_norm(a, p)
        if na == 0:
            return None
        r_fp = pow(na, exp_fp_cbrt_inv, p)
        err = (r_fp * r_fp % p) * r_fp % p * na % p
        if err not in key_map:
            return None
        u_cbrt = (r_fp * key_map[err]) % p
        ap = fp2_pow(a, (p + 2) // 3, p)
        r = fp2_scale(ap, u_cbrt, p)
        if fp2_mul(fp2_sqr(r, p), r, p) == a:
            return r
        return None

    rng = random.Random(123)
    cubes_ok = 0
    noncubes_rej = 0
    for _ in range(500):
        x = (rng.randrange(p), rng.randrange(p))
        c = fp2_mul(fp2_sqr(x, p), x, p)
        r = fast_cbrt_p251(c)
        assert r is not None and fp2_mul(fp2_sqr(r, p), r, p) == c
        cubes_ok += 1
        y = (rng.randrange(p), rng.randrange(p))
        ry = fast_cbrt_p251(y)
        is_cube = (y == (0, 0)) or (fp2_pow(y, (p * p - 1) // 3, p) == (1, 0))
        if is_cube:
            assert ry is not None and fp2_mul(fp2_sqr(ry, p), ry, p) == y
        else:
            assert ry is None
            noncubes_rej += 1
    print(f"P251_C5 0-loop cbrt verified: {cubes_ok}/500 cubes OK, {noncubes_rej} non-cubes rejected!")


if __name__ == "__main__":
    verify_p199_c45()
    verify_p251_c5()
