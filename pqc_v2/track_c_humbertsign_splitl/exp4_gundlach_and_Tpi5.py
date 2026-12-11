#!/usr/bin/env python3
"""
exp4_gundlach_and_Tpi5.py
1. Check exact relation between tau_mod on (a, b), tau_swap (z1 <-> z2), and Gundlach forms (g2, s5, g6).
2. Check if psi4 (Siegel weight 4 = g2^2 on H_5) is a perfect square in (a, b)!
3. Check the algebraic degree of T_{pi_5} (the 6-regular degree-5 sqrt(5)-isogeny!) in H_5 coordinates!
"""
import sympy as sp
import mpmath as mp
from exp3_hilbert_correspondences import ws_from_z, omega_mat, rosenhain_from_tau, EVEN_CHARS
from exp3b_test_pi5_pi11 import t_pi5_neighbors

mp.mp.dps = 50

# Step 1: Symbolic check of tau_mod on Delta_E and Igusa I4 (psi4) in (a, b)!
a, b, w, s = sp.symbols('a b w s')
A = sp.Rational(5, 3) * (3*a**2 - 8*b)
B = sp.Rational(2, 9) * (147*a**4 - 184*a**2*b + 112*b**2)
C = sp.Rational(-2, 9) * (343*a**6 + 800*a**5 - 1316*a**4*b - 1280*a**3*b + 976*a**2*b**2 + 32*a*b**3 + 512*a*b**2 - 192*b**3)
Delta_E = 27*a**5 - 25*a**4 - 45*a**3*b + 40*a**2*b + 20*a*b**2 - b**3 - 16*b**2

# Find all linear combinations alpha*A^2 + beta*B that are perfect squares in (a^2, b)!
t = sp.Symbol('t')
Q = sp.expand(B + t * A**2)
# coeffs of a^4, a^2*b, b^2
q4 = Q.coeff(a, 4)
q2 = Q.coeff(a, 2).coeff(b, 1)
q0 = Q.coeff(b, 2)
disc_t = sp.factor(q2**2 - 4*q4*q0)
print("Linear combinations B + t*A^2 that are perfect squares: disc(t) =", disc_t)
for root in sp.solve(disc_t, t):
    print(f"  t = {root}: B + t*A^2 =", sp.factor(Q.subs(t, root)))

# Check how Delta_E transforms under tau_mod!
f0 = 5*a**2 - 4*b
ap = a * f0**2 / b**3
bp = f0**4 / b**5
d_ratio = sp.factor(sp.cancel(Delta_E.subs({a: ap, b: bp}) / Delta_E))
print("\nDelta_E(tau_mod(a, b)) / Delta_E(a, b) =", d_ratio)
print("Notice: f0^10 / b^15 -> SAME sign! Let's check z1 == z2 numerically!")

# Step 2: Check z1 == z2 numerically!
z = mp.mpc('0.21', '1.47')
w_d, s_d, a_d, b_d, err_d = ws_from_z(z, z)
f0_d = 5*a_d**2 - 4*b_d
a_tau = a_d * f0_d**2 / b_d**3
b_tau = f0_d**4 / b_d**5
print(f"\nAt z1 = z2 = {z}:")
print(f"  err = {mp.nstr(err_d, 5)}")
print(f"  (a, b)      = ({mp.nstr(a_d, 15)}, {mp.nstr(b_d, 15)})")
print(f"  tau_mod(a,b)= ({mp.nstr(a_tau, 15)}, {mp.nstr(b_tau, 15)})")
print(f"  |a - a_tau| = {mp.nstr(abs(a_d - a_tau), 6)}")
print(f"  |f0^2 - b^3|= {mp.nstr(abs(f0_d**2 - b_d**3), 6)}")

# Check what Igusa psi4 = (1/4) sum theta^8 corresponds to in (a, b)!
z1 = mp.mpc('0.23', '1.37')
z2 = mp.mpc('-0.31', '1.89')
w0, s0, a0, b0, _ = ws_from_z(z1, z2)
tau = omega_mat(z1, z2)
_, _, _, th = rosenhain_from_tau(tau, N=8)
psi4 = sum(th[c]**8 for c in EVEN_CHARS) / 4
chi10_raw = mp.mpc(1)
for c in EVEN_CHARS:
    chi10_raw *= th[c]**2
# Compare psi4^5 / chi10^2 (dimensionless!) against (A^2, B) combinations / disc^2!
# Recall Igusa I4 (weight 4): in terms of Clebsch A, B:
# Wait: for a sextic, I4 = (1/72) * ... let's check directly with the two square roots from disc_t!
A0 = mp.mpf(5)/3 * (3*a0**2 - 8*b0)
B0 = mp.mpf(2)/9 * (147*a0**4 - 184*a0**2*b0 + 112*b0**2)
D0 = mp.mpf(12800000) * (27*a0**5 - 25*a0**4 - 45*a0**3*b0 + 40*a0**2*b0 + 20*a0*b0**2 - b0**3 - 16*b0**2)**2
# Compute ratio (B0 + t*A0^2)^5 / D0^2 vs psi4^5 / chi10_raw^2!
# Wait: psi4 has weight 4, chi10 has weight 10 -> psi4^5 / chi10^2 has weight 0!
target = (psi4**5) / (chi10_raw**2)
for root in sp.solve(disc_t, t):
    rt = mp.mpf(root.p) / mp.mpf(root.q)
    val = ((B0 + rt * A0**2)**5) / (D0**2)
    print(f"  ratio for t={root}: {mp.nstr(target / val, 20)}")
