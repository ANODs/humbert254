from obj1_point_counts import check_h5_mod
import sympy as sp

# Wait: why did p=11, 13, 29, 41 have 0 hits?!
# CHECK 1: On a random line in P^3(F_p), how many roots does H_5(2,4) have for p=11, 13, 29, 41 vs 17, 19, 31, 61?
# Wait: what is the gcd of the denominators in check_h5_mod? 60, 11250, 10125000, 12800000 -> only primes 2, 3, 5!
# Let's check p = 41 exhaustively for a=1, b=1..40, c=1..40, d=1..40 (64000 pts, takes 1s!)
for p in [11, 13, 29, 41]:
    cnt = 0
    for b in range(1, p):
        for c in range(1, p):
            for d in range(1, p):
                if check_h5_mod(1, b, c, d, p): cnt += 1
    print(f"EXHAUSTIVE p={p}: cnt = {cnt}")

# WAIT A SECOND! Check WHY p=41 has cnt = 0!
# Over F_41, take our OWN (a, b) model! Does (a, b) have ANY curve over F_41 with 6 rational roots AND rational O_can?!
# Let's check!
import sys
sys.path.insert(0, '/Users/tim/.gemini/antigravity/brain/f13a8663-245e-4d6d-b0ff-d2fe5cb8b67d/scratch/track1_kummer')
from step3_symbolic_M import poly_eval

for p in [11, 13, 29, 41, 61]:
    split_curves = 0
    for av in range(1, p):
        for bv in range(1, p):
            Fz = [(5*av*av - 4*bv)%p, (-4*bv)%p, 0, (10*av)%p, 0, (-4)%p, 1]
            # check 6 distinct roots
            roots = [z for z in range(p) if poly_eval(Fz, z, p) == 0]
            if len(roots) == 6:
                split_curves += 1
    print(f"p={p}: #(a,b) with 6 distinct F_p-roots = {split_curves}")
