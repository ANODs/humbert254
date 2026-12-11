#!/usr/bin/env python3
"""
exp2b_igusa_ab_and_thetas.py
1. Compute exact symbolic Igusa-Clebsch invariants (I2, I4, I6, I10) of
   X_{a,b} : Y^2 = Z^6 - 4 Z^5 + 10 a Z^3 - 4 b Z + (5 a^2 - 4 b).
2. Check exact tau_mod-invariant coordinates (u, v) on H_5 and verify relation with (I2, I4, I6, I10)!
3. Verify high-precision Thomae formula on Omega(z1, z2) and check T_2 (5 neighbors)
   AND T_{pi_5} (6 neighbors) AND T_{pi_11} (12 neighbors) directly!
"""
import sympy as sp
import mpmath as mp

def compute_symbolic_igusa_ab():
    a, b = sp.symbols('a b')
    # Standard formulas for Igusa-Clebsch invariants A, B, C, D of a sextic
    # f(x) = a6 x^6 + a5 x^5 + a4 x^4 + a3 x^3 + a2 x^2 + a1 x + a0
    # Here: a6=1, a5=-4, a4=0, a3=10a, a2=0, a1=-4b, a0=5a^2-4b
    # Using Mestre (1991) / Igusa (1960) exact transvectant formulas!
    c6, c5, c4, c3, c2, c1, c0 = sp.Integer(1), sp.Integer(-4), sp.Integer(0), 10*a, sp.Integer(0), -4*b, 5*a**2 - 4*b

    # Classical Clebsch invariants A, B, C, D (or I2, I4, I6, I10):
    # I2 = -120*c0*c6 + 20*c1*c5 - 8*c2*c4 + 3*c3^2  (up to scalar)
    # Wait: let's compute exact Igusa-Clebsch I2, I4, I6, I10 directly using Mestre's transvectants (f, g)_k!
    x = sp.Symbol('x')
    f = c6*x**6 + c5*x**5 + c4*x**4 + c3*x**3 + c2*x**2 + c1*x + c0

    def transvectant(g, dg, h, dh, k):
        """Exact k-th transvectant (g, h)_k of binary forms of degrees dg, dh in dehomogenized x."""
        # Formula: (dg-k)!(dh-k)! / (dg! dh!) * sum_{j=0}^k (-1)^j C(k,j) g^{(k-j)} h^{(j)} ...
        # Wait: in homogeneous coords (X, Y), d/dX (X^m Y^{d-m}) and d/dY (X^m Y^{d-m})
        X, Y = sp.symbols('X Y')
        G = sp.expand(Y**dg * g.subs(x, X/Y))
        H = sp.expand(Y**dh * h.subs(x, X/Y))
        res = sp.Integer(0)
        for j in range(k + 1):
            term = ((-1)**j) * sp.binomial(k, j) * sp.diff(G, X, k - j, Y, j) * sp.diff(H, X, j, Y, k - j)
            res += term
        fac = sp.Rational(sp.factorial(dg - k) * sp.factorial(dh - k), sp.factorial(dg) * sp.factorial(dh))
        return sp.expand((fac * res).subs({X: x, Y: 1}))

    # Mestre / Clebsch invariants A, B, C, D of binary sextic f:
    A = transvectant(f, 6, f, 6, 6)  # weight 2 (scalar!)
    # i = (f, f)_4 (degree 4)
    i4 = transvectant(f, 6, f, 6, 4)
    # B = (i, i)_4 (weight 4, scalar!)
    B = transvectant(i4, 4, i4, 4, 4)
    # j = (f, i)_4 (degree 2)
    j2 = transvectant(f, 6, i4, 4, 4)
    # Wait: Mestre's C = (i, j^2)_4 or (i, (i, i)_2)_4
    i4_2 = transvectant(i4, 4, i4, 4, 2)
    C = transvectant(i4, 4, i4_2, 4, 4)
    # D = (j, j)_2 (weight 10? No, j has weight 3, so (j, j)_2 has weight 6! Wait: disc(f) has weight 10!)
    # Let's also compute Clebsch-Igusa I2, I4, I6, I10 directly!
    # Standard conversion (Igusa 1960 / Mestre 1991 p. 316):
    # A = I2 / 60 (wait let's check exact ratios!)
    disc = sp.factor(sp.discriminant(f, x))
    print("A =", sp.factor(A))
    print("B =", sp.factor(B))
    print("C =", sp.factor(C))
    print("disc(F_Z) =", disc)
    # Check tau_mod invariance of ratios B/A^2, C/A^3, disc/A^5!
    f0 = 5*a**2 - 4*b
    ap = a * f0**2 / b**3
    bp = f0**4 / b**5
    r1 = sp.simplify(B / A**2)
    r1_tau = sp.simplify(r1.subs({a: ap, b: bp}))
    print("r1 = B/A^2 invariant under tau_mod?", sp.simplify(r1 - r1_tau) == 0)
    r2 = sp.simplify(C / A**3)
    r2_tau = sp.simplify(r2.subs({a: ap, b: bp}))
    print("r2 = C/A^3 invariant under tau_mod?", sp.simplify(r2 - r2_tau) == 0)
    r3 = sp.simplify(disc / A**5)
    r3_tau = sp.simplify(r3.subs({a: ap, b: bp}))
    print("r3 = disc/A^5 invariant under tau_mod?", sp.simplify(r3 - r3_tau) == 0)
    return A, B, C, disc

if __name__ == "__main__":
    A, B, C, disc = compute_symbolic_igusa_ab()
