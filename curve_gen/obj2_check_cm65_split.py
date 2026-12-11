import sys, random, sympy as sp
from fractions import Fraction
sys.path.insert(0, '/Users/tim/.gemini/antigravity/brain/f13a8663-245e-4d6d-b0ff-d2fe5cb8b67d/scratch/track1_kummer')
from step3_symbolic_M import HyperellipticJacDeg6, poly_eval, jac_to_kummer, proj_norm, nullspace_mod_p
from cm65_solver import cornacchia_cm65, sqrt_mod

a65 = Fraction(247, 250)
b65 = Fraction(84669, 100000)

def hadamard(P, p):
    x, y, z, t = P
    return ((x+y+z+t)%p, (x+y-z-t)%p, (x-y+z-t)%p, (x-y-z+t)%p)

def mat_mul(A, B, p):
    return [[sum(A[i][k]*B[k][j] for k in range(4)) % p for j in range(4)] for i in range(4)]

def mat_vec(A, v, p):
    return tuple(sum(A[i][j]*v[j] for j in range(4)) % p for i in range(4))

def mat_inv(A, p):
    M = [list(A[i]) + [1 if i==j else 0 for j in range(4)] for i in range(4)]
    for c in range(4):
        piv = next(i for i in range(c, 4) if M[i][c] % p != 0)
        M[c], M[piv] = M[piv], M[c]
        inv = pow(M[c][c], -1, p)
        M[c] = [(x*inv)%p for x in M[c]]
        for i in range(4):
            if i != c and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [(M[i][j] - fac*M[c][j])%p for j in range(8)]
    return [row[4:] for row in M]

def check_kcan_exists(av, bv, p):
    Fz = [(5*av*av - 4*bv)%p, (-4*bv)%p, 0, (10*av)%p, 0, (-4)%p, 1]
    roots = [z for z in range(p) if poly_eval(Fz, z, p) == 0]
    if len(roots) != 6: return (False, len(roots), None)
    J = HyperellipticJacDeg6(Fz, p)
    rng = random.Random(42)
    pts = []
    for _ in range(200):
        z = rng.randrange(1, p)
        y = sqrt_mod(poly_eval(Fz, z, p), p)
        if y is not None and y != 0:
            pts.append((z, y))
            if len(pts) == 8: break
    sample_Ds = [J.add(J.point_minus_inf_minus(*pts[i]), J.point_minus_inf_plus(*pts[j])) for i in range(len(pts)) for j in range(i+1, len(pts))]
    def two_tors(i, j): return J.add(J.point_minus_inf_minus(roots[i], 0), J.point_minus_inf_plus(roots[j], 0))
    def find_T(T_div):
        rows = []
        for D in sample_Ds[:12]:
            kP = proj_norm(jac_to_kummer(D, Fz, p), p)
            kPT = proj_norm(jac_to_kummer(J.add(D, T_div), Fz, p), p)
            piv = next(i for i in range(4) if kPT[i] != 0)
            for j in range(4):
                if j == piv: continue
                row = [0]*16
                for col in range(4):
                    row[j*4+col] = (kPT[piv]*kP[col]) % p
                    row[piv*4+col] = (-kPT[j]*kP[col]) % p
                rows.append(row)
        basis = nullspace_mod_p(rows, 16, p)
        if len(basis) != 1: return None
        M = [basis[0][i*4:(i+1)*4] for i in range(4)]
        M2 = mat_mul(M, M, p)
        s_root = sqrt_mod(M2[0][0], p)
        if s_root is None: return None
        inv_s = pow(s_root, -1, p)
        return [[(x*inv_s)%p for x in row] for row in M]
    # Try all 3 partitions of roots into 3 pairs? Actually (0,1),(2,3),(0,2),(0,4) works for one ordering; check!
    M1 = find_T(two_tors(0, 1))
    M2 = find_T(two_tors(2, 3))
    MS1 = find_T(two_tors(0, 2))
    MS2 = find_T(two_tors(0, 4))
    if None in (M1, M2, MS1, MS2): return (True, 6, False)
    return (True, 6, True)

print("Checking small primes for CM65 with pi1 == 1 mod 2 (so 16 | N and 16 | N'):")
cnt_16 = 0
for p in sp.primerange(50, 2500):
    if p % 5 not in (1, 4): continue
    res = cornacchia_cm65(p)
    if res is None: continue
    u_w, v_w, Np, Nm, pi1 = res
    if [x % 2 for x in pi1] == [1, 0, 0, 0]:
        cnt_16 += 1
        av = (a65.numerator * pow(a65.denominator, -1, p)) % p
        bv = (b65.numerator * pow(b65.denominator, -1, p)) % p
        sp6, nroots, kcan_ok = check_kcan_exists(av, bv, p)
        print(f"  p={p:4d} (p%4={p%4}): Np%16={Np%16}, Nm%16={Nm%16}, #roots={nroots}, K_can={kcan_ok}")
        if cnt_16 >= 10: break
