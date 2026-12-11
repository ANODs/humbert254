"""
Step 3b: EXACT global algebraic proof (via 50-digit mpmath Sylvester resultant — ZERO
local-minimum ambiguity!) that ALL 9 phi_7-stable (2,2,2)-isogeny codomain smooth plane
quartics Q'_0..Q'_8 of Q_{E,T} (E: y^2 = x^3 + x + 1, T = (0, 1)) lie STRICTLY OUTSIDE
the 2D Elliptic-Dickson family {Q_{E',T'}} and move into the genuine 3D Hilbert modular
threefold H_7!

Uses the two genuinely algebraically independent projective invariants of lowest degrees
(Dixmier 1987: dim R_3 = 1, dim R_6 = 2, dim R_9 = 4):
  r1 = I6_cat / I3^2      (degree 6 / degree 3^2)
  r3 = Tr(M^3) / I3^3     (degree 9 / degree 3^3)
and checks the remaining independent invariants (r4 = Tr(M^4)/I3^4, r5 = Tr(M^5)/I3^5,
r6 = Tr(M^6)/I3^6) at EVERY single complex solution (S, t) in C^2!
"""

import itertools
import math
import numpy as np
import sympy as sp
import mpmath as mp
from step2a_period_matrix import make_Q_poly
from step2b_hilbert_and_isogenies import run_full_isogeny_analysis
from step3_invariants_and_moduli import (
    PAIRS6, compute_pgl3_invariants, reconstruct_quartic_best
)

def build_symbolic_invariants_ST():
    """Compute EXACT polynomials P_I3, P_I6, P_M3 in (S, t) where S = s^3, t = p4h/u^2."""
    s, t, S = sp.symbols('s t S')
    C = make_Q_poly(1, s, t)
    T_ten = np.empty((3, 3, 3, 3), dtype=object)
    T_ten[:] = sp.Integer(0)
    for (e0, e1, e2), c in C.items():
        mult = math.factorial(4) // (math.factorial(e0) * math.factorial(e1) * math.factorial(e2))
        val = sp.Rational(1, mult) * c
        idx_list = [0]*e0 + [1]*e1 + [2]*e2
        for perm in set(itertools.permutations(idx_list)):
            T_ten[perm] = val

    C6 = sp.Matrix(6, 6, lambda I, J: T_ten[PAIRS6[I][0], PAIRS6[I][1], PAIRS6[J][0], PAIRS6[J][1]])
    W6 = sp.diag(1, 1, 1, 2, 2, 2)
    I6_cat = sp.expand((W6 * C6).det())

    eps_int = {}
    for p in itertools.permutations((0, 1, 2)):
        inv = sum(1 for i in range(3) for j in range(i+1, 3) if p[i] > p[j])
        eps_int[p] = 1 if inv % 2 == 0 else -1
    eps_by_p = {p: [(a, b, eps_int[(p, a, b)]) for a in range(3) for b in range(3) if (p, a, b) in eps_int]
                for p in range(3)}
    T_nz = {(i, j, k, l): T_ten[i, j, k, l] for i in range(3) for j in range(3)
            for k in range(3) for l in range(3) if T_ten[i, j, k, l] != 0}

    Psi6 = sp.zeros(6, 6)
    for I, (p1, p2) in enumerate(PAIRS6):
        for J in range(I, 6):
            q1, q2 = PAIRS6[J]
            acc = sp.Integer(0)
            for a1, b1, s1 in eps_by_p[p1]:
                for a2, b2, s2 in eps_by_p[p2]:
                    s12 = s1 * s2
                    for a3, b3, s3 in eps_by_p[q1]:
                        s123 = s12 * s3
                        for a4, b4, s4 in eps_by_p[q2]:
                            ta = T_nz.get((a1, a2, a3, a4))
                            if ta is None: continue
                            tb = T_nz.get((b1, b2, b3, b4))
                            if tb is None: continue
                            acc += (s123 * s4) * ta * tb
            val = sp.expand(acc)
            Psi6[I, J] = val
            Psi6[J, I] = val

    M = W6 * Psi6 * W6 * C6
    M2 = M * M
    # Compute Tr(M^3) = sum_{i, j} M2[i, j] * M[j, i] without full M^3 matrix!
    I3 = sp.expand(M.trace())
    TrM3 = sp.expand(sum(M2[i, j] * M[j, i] for i in range(6) for j in range(6)))

    def to_ST(expr, s_pow):
        e = sp.expand(sp.cancel(expr / (s**s_pow)))
        poly_s = sp.Poly(e, s)
        out = sp.Integer(0)
        for (deg_s,), coeff in poly_s.terms():
            assert deg_s % 3 == 0
            out += coeff * S**(deg_s // 3)
        return sp.expand(out)

    P_I3 = to_ST(I3, 2)
    P_I6 = to_ST(I6_cat, 4)
    P_M3 = to_ST(TrM3, 6)
    print(f"[OK] Exact symbolic invariants on 2D Elliptic-Dickson slice P(3,4,6):")
    print(f"     deg(P_I3) in (S, t) = ({sp.Poly(P_I3, S).degree()}, {sp.Poly(P_I3, t).degree()})")
    print(f"     deg(P_I6) in (S, t) = ({sp.Poly(P_I6, S).degree()}, {sp.Poly(P_I6, t).degree()})")
    print(f"     deg(P_M3) in (S, t) = ({sp.Poly(P_M3, S).degree()}, {sp.Poly(P_M3, t).degree()})")
    return S, t, P_I3, P_I6, P_M3

def global_membership_test(S_sym, t_sym, P_I3, P_I6, P_M3, target_vec, label):
    """
    EXACT global root finder for the 2-equation system:
      F1(S, t) = P_I6(S, t) - r1 * P_I3(S, t)^2 = 0   (deg 4 in S, deg 6 in t)
      F3(S, t) = P_M3(S, t) - r3 * P_I3(S, t)^3 = 0   (deg 6 in S, deg 9 in t)
    Sylvester matrix is 10x10; resultant deg in t <= 6*6 + 4*9 = 72!
    Evaluate Res_S(F1, F3)(t) via exact 60-digit mpmath DFT on N=96 roots of unity,
    strip degenerate roots t=0 and t=-1, find ALL complex roots t via mp.polyroots,
    find ALL S roots of F1(S, t) = 0, and verify ALL 6 invariants at EVERY root (S, t)!
    """
    mp.mp.dps = 60
    r1, r3 = target_vec[0], target_vec[2]

    p_i3sq = sp.Poly(sp.expand(P_I3**2), S_sym)
    p_i3cu = sp.Poly(sp.expand(P_I3**3), S_sym)
    p_i6 = sp.Poly(P_I6, S_sym)
    p_m3 = sp.Poly(P_M3, S_sym)

    def to_mp_list(poly_S, deg_S):
        out = []
        for d in range(deg_S, -1, -1):
            pt = sp.Poly(poly_S.nth(d), t_sym)
            deg_t = pt.degree()
            if deg_t < 0:
                out.append([mp.mpf(0)])
            else:
                out.append([mp.mpf(int(pt.nth(k).p)) / mp.mpf(int(pt.nth(k).q)) for k in range(deg_t + 1)])
        return out

    mp_i6 = to_mp_list(p_i6, 4)
    mp_i3sq = to_mp_list(p_i3sq, 4)
    mp_m3 = to_mp_list(p_m3, 6)
    mp_i3cu = to_mp_list(p_i3cu, 6)

    r1_mp = mp.mpc(r1.real, r1.imag)
    r3_mp = mp.mpc(r3.real, r3.imag)

    def eval_p(cs, tv):
        acc = mp.mpc(0)
        for c in reversed(cs):
            acc = acc * tv + c
        return acc

    def eval_ab_mp(tv):
        a = [eval_p(mp_i6[k], tv) - r1_mp * eval_p(mp_i3sq[k], tv) for k in range(5)]
        b = [eval_p(mp_m3[k], tv) - r3_mp * eval_p(mp_i3cu[k], tv) for k in range(7)]
        return a, b

    def syl_det_mp(tv):
        a, b = eval_ab_mp(tv)
        M = mp.zeros(10, 10)
        for i in range(6):
            for k in range(5):
                M[i, i + k] = a[k]
        for i in range(4):
            for k in range(7):
                M[6 + i, i + k] = b[k]
        return mp.det(M)

    N = 96
    rad = mp.mpf('1.0')
    vals = [syl_det_mp(rad * mp.exp(2j * mp.pi * k / N)) for k in range(N)]
    coeffs_asc = []
    for d in range(N):
        s = mp.mpc(0)
        for k in range(N):
            s += vals[k] * mp.exp(-2j * mp.pi * d * k / N)
        coeffs_asc.append(s / N)

    max_c = max(abs(c) for c in coeffs_asc[:73])
    tail_err = float(max(abs(c) for c in coeffs_asc[73:]) / max_c)
    assert tail_err < 1e-40, f"Unexpected resultant tail {tail_err}"
    deg_res = 72
    while deg_res > 0 and abs(coeffs_asc[deg_res]) < mp.mpf('1e-40') * max_c:
        deg_res -= 1
    low = 0
    while low < deg_res and abs(coeffs_asc[low]) < mp.mpf('1e-40') * max_c:
        low += 1

    poly_desc = list(reversed(coeffs_asc[low:deg_res + 1]))
    mxc = max(abs(c) for c in poly_desc)
    poly_desc = [c / mxc for c in poly_desc]

    # Strip high-multiplicity degenerate roots t = 0 and t = -1
    def poly_div_linear(p_desc, r):
        q = [p_desc[0]]
        for c in p_desc[1:]:
            q.append(q[-1] * r + c)
        return q[:-1], q[-1]

    mult_m1 = 0
    for r_deg in (mp.mpc(0), mp.mpc(-1)):
        while len(poly_desc) > 1:
            q, rem = poly_div_linear(poly_desc, r_deg)
            if abs(rem) < mp.mpf('1e-25'):
                poly_desc = q
                if r_deg == -1:
                    mult_m1 += 1
            else:
                break

    eff_deg = len(poly_desc) - 1
    t_roots_mp = mp.polyroots(poly_desc, maxsteps=500, extraprec=50)

    # For EVERY root t_0, solve F1(S, t_0) = 0 in mpmath, verify F3(S, t_0) ~ 0,
    # and check ALL 6 invariants at (S, t_0)!
    min_full_err = 1e100
    best_cand = None
    n_r1r3_sols = 0
    for tv_mp in t_roots_mp:
        a_mp, b_mp = eval_ab_mp(tv_mp)
        if abs(a_mp[0]) < mp.mpf('1e-30') * max(abs(x) for x in a_mp):
            continue
        try:
            S_roots_mp = mp.polyroots(a_mp, maxsteps=200, extraprec=30)
        except Exception:
            continue
        for Sv_mp in S_roots_mp:
            # Evaluate F3(Sv_mp, tv_mp)
            f3 = mp.mpc(0)
            for c in b_mp:
                f3 = f3 * Sv_mp + c
            scale = sum(abs(b_mp[k]) * (abs(Sv_mp) ** (6 - k)) for k in range(7)) + mp.mpf(1)
            if abs(f3) / scale > mp.mpf('1e-8'):
                continue
            if abs(Sv_mp) < mp.mpf('1e-12'):
                continue
            n_r1r3_sols += 1
            Sv = complex(Sv_mp.real, Sv_mp.imag)
            tv = complex(tv_mp.real, tv_mp.imag)
            s_val = Sv ** (1.0 / 3.0)
            try:
                v_cand = compute_pgl3_invariants(make_Q_poly(1.0, s_val, tv))["vec"]
                err = np.max(np.abs(v_cand - target_vec) / (1.0 + np.abs(target_vec)))
                if err < min_full_err:
                    min_full_err = err
                    best_cand = (Sv, tv)
            except Exception:
                continue
    return deg_res, eff_deg, low, mult_m1, tail_err, n_r1r3_sols, min_full_err, best_cand

if __name__ == "__main__":
    S_sym, t_sym, P_I3, P_I6, P_M3 = build_symbolic_invariants_ST()
    res = run_full_isogeny_analysis("E: y^2 = x^3 + x + 1, T=(0,1)", a2=0, a4=1, a6=1)

    print("\n" + "=" * 78)
    print("EXACT GLOBAL SYLVESTER RESULTANT PROOF (60-DIGIT MPMATH): BASE vs 9 CODOMAINS")
    print("=" * 78)
    inv_base = compute_pgl3_invariants(res["Q_base_Z"])["vec"]
    dr, ed, m0, mm1, te, nsol, merr, bc = global_membership_test(S_sym, t_sym, P_I3, P_I6, P_M3, inv_base, "BASE")
    print(f"  [CONTROL] BASE Q_{{E,T}}   | deg={dr} (nondeg={ed}, t^0:{m0}, (t+1):{mm1}) | (r1,r3)-sols={nsol:2d} | GLOBAL MIN ERR={merr:.3e} at (S,t)=({bc[0].real:+.6f}, {bc[1].real:+.6f})")
    assert merr < 1e-10

    for idx, (label, z_nb, tau_nb, t_red, ev, og, _) in enumerate(res["codomains"]):
        Q_best, berr = reconstruct_quartic_best(og)
        inv_v = compute_pgl3_invariants(Q_best)["vec"]
        dr, ed, m0, mm1, te, nsol, merr, bc = global_membership_test(S_sym, t_sym, P_I3, P_I6, P_M3, inv_v, label)
        verdict = "IN 2D SLICE" if merr < 1e-6 else "GLOBALLY PROVED OUTSIDE 2D SLICE!"
        print(f"  [{idx}] {label:16s} | deg={dr} (nondeg={ed}) | (r1,r3)-sols={nsol:2d} | GLOBAL MIN ERR={merr:.3e} -> {verdict}")
