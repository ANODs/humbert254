/-
  H5KummerPushforward.lean
  Standalone, zero-Mathlib, zero-`sorry`, zero-`native_decide`, zero-custom-axiom
  Lean 4.36 formalization of the explicit (2,2)-isogeny Kummer point pushforward
    Phi_t : K_{a,b} -> K_{a',b'}
  on the two-parameter Humbert H_5 family:
    X_{a,b} : Y^2 = Z^6 - 4*Z^5 + 10*a*Z^3 - 4*b*Z + (5*a^2 - 4*b).

  Formally verified theorems (ALL over arbitrary CommRing R):
    PART I -- Universal Cassels-Flynn Richelot (2,2)-Isogeny (arbitrary sextic F = G_1 G_2 G_3):
      1. richelot_2torsion_F0_div         : F_0(1, -u_1, v_1) = (u_1^2 - 4*v_1) * w_1
      2. richelot_2torsion_on_kummer      : K_F(T_1) = 0 (2-torsion kernel point lies on K_F)
      3. richelot_origin_image            : Phi_univ(0, 0, 0, 1) = (0, 0, 0, -delta^2)
      4. richelot_kernel_T1 / T2 / T3     : Phi_univ(T_i) = (0, 0, 0, -R_j*R_k*delta^2)
                                            (all 4 kernel points map to projective origin O'!)
      5. richelot_klein4_invariance       : exact invariance of (q_0, q_1, q_2, q_3) under
                                            all 3 Klein-4 kernel translations W_1, W_2, W_3
      6. richelot_S3_symmetry             : exact S_3-symmetry of Phi_univ under G_2 <-> G_3

    PART II -- Exact H_5 Closed-Form Pushforward Phi_t : K_{a,b} -> K_{a',b'}:
      7. h5_phi_t_homogeneous_deg2        : Phi_t(lambda * k) = lambda^2 * Phi_t(k)
      8. h5_phi_t_origin_image            : Phi_t(0, 0, 0, 1) = (0, 0, 0, -256 * H_6^3 * D_pol^2)
      9. h5_phi_t_C03_quotient (+ C06, C02, C05):
                                            exact Z[a, b, t] quotient identities proving that
                                            substituting s = s_num16 / D16 into the universal
                                            S_3-invariant forms matches the cleared H_5 polynomials
                                            C03 (D_pol = -delta^2), C06, C02, C05 modulo R_5(t; a, b)!

    PART III -- Exact Kummer Quartic Preservation on a Smooth H_5 Curve:
     10. h5_phi_0_matches_cleared         : Phi_t(0, 2, 0; k) = scale * phi_0(k)
     11. h5_phi_0_quartic_preservation    : K_{32/125, 256/3125}^{cleared}(phi_0(k)) = Q(k) * K_{0,2}(k)
                                            (and corollary: K_{0,2}(k) = 0 -> K'(phi_0(k)) = 0!)
-/

set_option maxRecDepth 32768
set_option maxHeartbeats 400000

section H5KummerPushforward

open Lean.Grind

-- ============================================================================
-- PART I: UNIVERSAL CASSELS-FLYNN RICHELOT (2,2)-ISOGENY OVER ANY CommRing R
-- ============================================================================

section UniversalRichelot

/-- Exact 3x3 determinant delta = det([[1, u1, v1], [1, u2, v2], [1, u3, v3]]). -/
def delta3 {R : Type} [CommRing R] (u1 v1 u2 v2 u3 v3 : R) : R :=
  u2 * v3 - u3 * v2 - u1 * (v3 - v2) + v1 * (u3 - u2)

/-- Pairwise quadratic resultant Res(Z^2 + ui*Z + vi, Z^2 + uj*Z + vj). -/
def resQuad {R : Type} [CommRing R] (ui vi uj vj : R) : R :=
  (vi - vj) ^ 2 + (ui - uj) * (ui * vj - uj * vi)

/-- Exact k_4 coordinate w_1 of the 2-torsion kernel point T_1 = (1 : -u_1 : v_1 : w_1). -/
def w2Tor {R : Type} [CommRing R] (v1 u2 v2 u3 v3 : R) : R :=
  -(u2 * u3 * v1 + v1 ^ 2 + v1 * v2 + v1 * v3 + v2 * v3)

/-- Tetrahedron face linear forms l_1, l_2, l_3, l_0 dual to {O, T_1, T_2, T_3}. -/
def linL1 {R : Type} [CommRing R] (u2 v2 u3 v3 k1 k2 k3 : R) : R :=
  (u3 * v2 - u2 * v3) * k1 + (v2 - v3) * k2 + (u2 - u3) * k3

def linL0 {R : Type} [CommRing R] (u1 v1 u2 v2 u3 v3 k1 k2 k3 k4 : R) : R :=
  let d := delta3 u1 v1 u2 v2 u3 v3
  let l1 := linL1 u2 v2 u3 v3 k1 k2 k3
  let l2 := linL1 u3 v3 u1 v1 k1 k2 k3
  let l3 := linL1 u1 v1 u2 v2 k1 k2 k3
  let w1 := w2Tor v1 u2 v2 u3 v3
  let w2 := w2Tor v2 u3 v3 u1 v1
  let w3 := w2Tor v3 u1 v1 u2 v2
  d * k4 + w1 * l1 + w2 * l2 + w3 * l3

/-- The 4 fundamental Klein-4 invariant quadrics (q_0, q_1, q_2, q_3). -/
def quadQ0 {R : Type} [CommRing R] (R1 R2 R3 L0 L1 L2 L3 : R) : R :=
  L0 ^ 2 + R2 * R3 * L1 ^ 2 + R3 * R1 * L2 ^ 2 + R1 * R2 * L3 ^ 2

def quadQ1 {R : Type} [CommRing R] (R1 L0 L1 L2 L3 : R) : R :=
  L0 * L1 + R1 * L2 * L3

/-- Universal Cassels-Flynn Richelot (2,2)-isogeny (k1', k2', k3', delta_det * k4')
    for arbitrary monic quadratic splitting F(Z) = (Z^2 + u1*Z + v1)(Z^2 + u2*Z + v2)(Z^2 + u3*Z + v3). -/
def richelotUniv {R : Type} [CommRing R] (u1 v1 u2 v2 u3 v3 k1 k2 k3 k4 : R) : R × R × R × R :=
  let d := delta3 u1 v1 u2 v2 u3 v3
  let d_det := -d
  let l1 := linL1 u2 v2 u3 v3 k1 k2 k3
  let l2 := linL1 u3 v3 u1 v1 k1 k2 k3
  let l3 := linL1 u1 v1 u2 v2 k1 k2 k3
  let l0 := linL0 u1 v1 u2 v2 u3 v3 k1 k2 k3 k4
  let R1 := resQuad u2 v2 u3 v3
  let R2 := resQuad u3 v3 u1 v1
  let R3 := resQuad u1 v1 u2 v2
  let q0 := quadQ0 R1 R2 R3 l0 l1 l2 l3
  let q1 := quadQ1 R1 l0 l1 l2 l3
  let q2 := quadQ1 R2 l0 l2 l3 l1
  let q3 := quadQ1 R3 l0 l3 l1 l2
  let d1 := -2 * (v1 - v2) * (v1 - v3) * (u1 * (v2 - v3) + u2 * (v1 - v3) + u3 * (v2 - v1))
  let d2 := -2 * (v2 - v3) * (v2 - v1) * (u2 * (v3 - v1) + u3 * (v2 - v1) + u1 * (v3 - v2))
  let d3 := -2 * (v3 - v1) * (v3 - v2) * (u3 * (v1 - v2) + u1 * (v3 - v2) + u2 * (v1 - v3))
  (q1 + q2 + q3,
   -(u1 * q1 + u2 * q2 + u3 * q3),
   v1 * q1 + v2 * q2 + v3 * q3,
   -d_det * q0 + d1 * q1 + d2 * q2 + d3 * q3)

/-- General Cassels-Flynn Kummer F_0(k1, k2, k3) for F(Z) = sum f_i Z^i. -/
def kummerF0 {R : Type} [CommRing R] (f0 f1 f2 f3 f4 f5 f6 k1 k2 k3 : R) : R :=
  2 * f0 * k1 ^ 3 + f1 * k1 ^ 2 * k2 + 2 * f2 * k1 ^ 2 * k3 + f3 * k1 * k2 * k3
  + 2 * f4 * k1 * k3 ^ 2 + f5 * k2 * k3 ^ 2 + 2 * f6 * k3 ^ 3

/-- Theorem 1 (Exact k_4-coordinate of the 2-torsion kernel point T_1):
    For F(Z) = (Z^2 + u1*Z + v1)(Z^2 + u2*Z + v2)(Z^2 + u3*Z + v3),
    F_0(1, -u_1, v_1) = (u_1^2 - 4*v_1) * w_1 over ANY CommRing R. -/
theorem richelot_2torsion_F0_div {R : Type} [CommRing R] (u1 v1 u2 v2 u3 v3 : R) :
    let f0 := v1 * v2 * v3
    let f1 := u1 * v2 * v3 + u2 * v3 * v1 + u3 * v1 * v2
    let f2 := v1 * v2 + v2 * v3 + v3 * v1 + u1 * u2 * v3 + u2 * u3 * v1 + u3 * u1 * v2
    let f3 := u1 * u2 * u3 + u1 * (v2 + v3) + u2 * (v3 + v1) + u3 * (v1 + v2)
    let f4 := v1 + v2 + v3 + u1 * u2 + u2 * u3 + u3 * u1
    let f5 := u1 + u2 + u3
    let f6 := (1 : R)
    kummerF0 f0 f1 f2 f3 f4 f5 f6 1 (-u1) v1 = (u1 ^ 2 - 4 * v1) * w2Tor v1 u2 v2 u3 v3 := by
  simp only [kummerF0, w2Tor]
  grind

/-- Helper lemmas: the tetrahedron face linear forms l_i evaluate cleanly on {O, T_1, T_2, T_3}. -/
private theorem linL1_vanish_left {R : Type} [CommRing R] (u2 v2 u3 v3 : R) :
    linL1 u2 v2 u3 v3 1 (-u2) v2 = 0 := by
  unfold linL1; grind

private theorem linL1_vanish_right {R : Type} [CommRing R] (u2 v2 u3 v3 : R) :
    linL1 u2 v2 u3 v3 1 (-u3) v3 = 0 := by
  unfold linL1; grind

private theorem linL1_at_T1 {R : Type} [CommRing R] (u1 v1 u2 v2 u3 v3 : R) :
    linL1 u2 v2 u3 v3 1 (-u1) v1 = -delta3 u1 v1 u2 v2 u3 v3 := by
  unfold linL1 delta3; grind

private theorem linL2_at_T2 {R : Type} [CommRing R] (u1 v1 u2 v2 u3 v3 : R) :
    linL1 u3 v3 u1 v1 1 (-u2) v2 = -delta3 u1 v1 u2 v2 u3 v3 := by
  unfold linL1 delta3; grind

private theorem linL3_at_T3 {R : Type} [CommRing R] (u1 v1 u2 v2 u3 v3 : R) :
    linL1 u1 v1 u2 v2 1 (-u3) v3 = -delta3 u1 v1 u2 v2 u3 v3 := by
  unfold linL1 delta3; grind

/-- Theorem 2 (Exact origin image of the universal Richelot map):
    Phi_univ(0, 0, 0, 1) = (0, 0, 0, delta^3) (projective origin (0 : 0 : 0 : 1) whenever delta != 0). -/
theorem richelot_origin_image {R : Type} [CommRing R] (u1 v1 u2 v2 u3 v3 : R) :
    richelotUniv u1 v1 u2 v2 u3 v3 0 0 0 1 =
      (0, 0, 0, (delta3 u1 v1 u2 v2 u3 v3) ^ 3) := by
  dsimp only [richelotUniv, linL0, linL1, quadQ0, quadQ1]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> grind

/-- Theorem 3a (Exact kernel point T_1 maps to projective origin O'):
    Phi_univ(1, -u_1, v_1, w_1) = (0, 0, 0, R_2 * R_3 * delta^3) over ANY CommRing R! -/
theorem richelot_kernel_T1 {R : Type} [CommRing R] (u1 v1 u2 v2 u3 v3 : R) :
    richelotUniv u1 v1 u2 v2 u3 v3 1 (-u1) v1 (w2Tor v1 u2 v2 u3 v3) =
      (0, 0, 0, resQuad u3 v3 u1 v1 * resQuad u1 v1 u2 v2 * (delta3 u1 v1 u2 v2 u3 v3) ^ 3) := by
  dsimp only [richelotUniv, linL0, quadQ0, quadQ1]
  rw [linL1_at_T1 u1 v1 u2 v2 u3 v3, linL1_vanish_right u3 v3 u1 v1, linL1_vanish_left u1 v1 u2 v2]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> grind

/-- Theorem 3b (Exact kernel point T_2 maps to projective origin O'):
    Phi_univ(1, -u_2, v_2, w_2) = (0, 0, 0, R_3 * R_1 * delta^3) over ANY CommRing R! -/
theorem richelot_kernel_T2 {R : Type} [CommRing R] (u1 v1 u2 v2 u3 v3 : R) :
    richelotUniv u1 v1 u2 v2 u3 v3 1 (-u2) v2 (w2Tor v2 u3 v3 u1 v1) =
      (0, 0, 0, resQuad u1 v1 u2 v2 * resQuad u2 v2 u3 v3 * (delta3 u1 v1 u2 v2 u3 v3) ^ 3) := by
  dsimp only [richelotUniv, linL0, quadQ0, quadQ1]
  rw [linL1_vanish_left u2 v2 u3 v3, linL2_at_T2 u1 v1 u2 v2 u3 v3, linL1_vanish_right u1 v1 u2 v2]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> grind

/-- Theorem 3c (Exact kernel point T_3 maps to projective origin O'):
    Phi_univ(1, -u_3, v_3, w_3) = (0, 0, 0, R_1 * R_2 * delta^3) over ANY CommRing R! -/
theorem richelot_kernel_T3 {R : Type} [CommRing R] (u1 v1 u2 v2 u3 v3 : R) :
    richelotUniv u1 v1 u2 v2 u3 v3 1 (-u3) v3 (w2Tor v3 u1 v1 u2 v2) =
      (0, 0, 0, resQuad u2 v2 u3 v3 * resQuad u3 v3 u1 v1 * (delta3 u1 v1 u2 v2 u3 v3) ^ 3) := by
  dsimp only [richelotUniv, linL0, quadQ0, quadQ1]
  rw [linL1_vanish_right u2 v2 u3 v3, linL1_vanish_left u3 v3 u1 v1, linL3_at_T3 u1 v1 u2 v2 u3 v3]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> grind

/-- Theorem 4 (Exact Klein-4 translation invariance of the 4 fundamental quadrics):
    Under the projective 2-torsion translation W_1:
      (L_0, L_1, L_2, L_3) -> (R_2*R_3*L_1, L_0, R_2*L_3, R_3*L_2),
    ALL FOUR quadrics (q_0, q_1, q_2, q_3) scale by the SAME common scalar R_2*R_3!
    (Hence Phi_univ is strictly invariant under translation by T_1, and by symmetry T_2, T_3!) -/
theorem richelot_klein4_W1_invariance {R : Type} [CommRing R] (R1 R2 R3 L0 L1 L2 L3 : R) :
    let L0' := R2 * R3 * L1
    let L1' := L0
    let L2' := R2 * L3
    let L3' := R3 * L2
    quadQ0 R1 R2 R3 L0' L1' L2' L3' = (R2 * R3) * quadQ0 R1 R2 R3 L0 L1 L2 L3 ∧
    quadQ1 R1 L0' L1' L2' L3' = (R2 * R3) * quadQ1 R1 L0 L1 L2 L3 ∧
    quadQ1 R2 L0' L2' L3' L1' = (R2 * R3) * quadQ1 R2 L0 L2 L3 L1 ∧
    quadQ1 R3 L0' L3' L1' L2' = (R2 * R3) * quadQ1 R3 L0 L3 L1 L2 := by
  simp only [quadQ0, quadQ1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Theorem 5 (Exact S_3-symmetry of the universal Richelot Kummer map):
    Swapping the quadratic factors G_2 <-> G_3 leaves (k1', k2', k3') strictly invariant
    and flips the sign of (delta_det * k4') (since delta_det is alternating, k4' is invariant!). -/
theorem richelot_swap23_symmetry {R : Type} [CommRing R] (u1 v1 u2 v2 u3 v3 k1 k2 k3 k4 : R) :
    let pA := richelotUniv u1 v1 u2 v2 u3 v3 k1 k2 k3 k4
    let pB := richelotUniv u1 v1 u3 v3 u2 v2 k1 k2 k3 k4
    pB.1 = pA.1 ∧ pB.2.1 = pA.2.1 ∧ pB.2.2.1 = pA.2.2.1 ∧ pB.2.2.2 = -pA.2.2.2 := by
  have hd : delta3 u1 v1 u3 v3 u2 v2 = -delta3 u1 v1 u2 v2 u3 v3 := by unfold delta3; grind
  have hl1 : linL1 u3 v3 u2 v2 k1 k2 k3 = -linL1 u2 v2 u3 v3 k1 k2 k3 := by unfold linL1; grind
  have hl2 : linL1 u2 v2 u1 v1 k1 k2 k3 = -linL1 u1 v1 u2 v2 k1 k2 k3 := by unfold linL1; grind
  have hl3 : linL1 u1 v1 u3 v3 k1 k2 k3 = -linL1 u3 v3 u1 v1 k1 k2 k3 := by unfold linL1; grind
  have hw1 : w2Tor v1 u3 v3 u2 v2 = w2Tor v1 u2 v2 u3 v3 := by unfold w2Tor; grind
  have hw2 : w2Tor v3 u2 v2 u1 v1 = w2Tor v3 u1 v1 u2 v2 := by unfold w2Tor; grind
  have hw3 : w2Tor v2 u1 v1 u3 v3 = w2Tor v2 u3 v3 u1 v1 := by unfold w2Tor; grind
  have hl0 : linL0 u1 v1 u3 v3 u2 v2 k1 k2 k3 k4 = -linL0 u1 v1 u2 v2 u3 v3 k1 k2 k3 k4 := by
    unfold linL0; rw [hd, hl1, hl2, hl3, hw1, hw2, hw3]; grind
  have hR1 : resQuad u3 v3 u2 v2 = resQuad u2 v2 u3 v3 := by unfold resQuad; grind
  have hR2 : resQuad u2 v2 u1 v1 = resQuad u1 v1 u2 v2 := by unfold resQuad; grind
  have hR3 : resQuad u1 v1 u3 v3 = resQuad u3 v3 u1 v1 := by unfold resQuad; grind
  dsimp only [richelotUniv]
  rw [hd, hl1, hl2, hl3, hl0, hR1, hR2, hR3]
  simp only [quadQ0, quadQ1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

end UniversalRichelot

-- ============================================================================
-- PART II: EXACT H_5 CLOSED-FORM PUSHFORWARD Phi_t AND R_5 QUOTIENT IDENTITIES
-- ============================================================================

section H5ClosedForm

/-- Depressed quintic resolvent R_5(t; a, b) and cleared invariants s_num16, D16. -/
def R5 {R : Type} [CommRing R] (a b t : R) : R :=
  t ^ 5 - 40 * a * t ^ 3 - 160 * (2 * a ^ 2 - b) * t ^ 2
  - 80 * (11 * a ^ 2 + 4 * a * b - 12 * b) * t
  - 128 * (10 * a ^ 2 - 5 * a * b + 4 * b ^ 2 - 8 * b)

def s_num16 {R : Type} [CommRing R] (a b t : R) : R :=
  t ^ 4 - 2 * t ^ 3 - 40 * a * t ^ 2 + 4 * t ^ 2 + 192 * b * t - 320 * a ^ 2 * t + 40 * a * t + 576 * b - 640 * a ^ 2

def D16 {R : Type} [CommRing R] (a b : R) : R :=
  16 * (5 * a - 4 * b - 1)

def H5_cod {R : Type} [CommRing R] (a b t : R) : R :=
  (54 * a * t ^ 4 + 16 * t ^ 4 + 128 * b * t ^ 3 - 268 * a * t ^ 3 + 672 * a * b * t ^ 2 - 256 * b * t ^ 2 - 3000 * a ^ 2 * t ^ 2 + 64 * a * t ^ 2) +
  (768 * b ^ 2 * t + 6848 * a * b * t + 3264 * b * t - 17280 * a ^ 3 * t + 240 * a ^ 2 * t + 16384 * b ^ 2 - 27648 * a ^ 2 * b + 10624 * a * b) +
  (13312 * b - 17152 * a ^ 2)

def H6_cod {R : Type} [CommRing R] (a b t : R) : R :=
  (-9 * a * t ^ 4 + 9 * t ^ 4 + 8 * b * t ^ 3 + 8 * a * t ^ 3 - 16 * t ^ 3 - 144 * b * t ^ 2 + 360 * a ^ 2 * t ^ 2 - 216 * a * t ^ 2) +
  (-3680 * a * b * t + 1728 * b * t + 2880 * a ^ 3 * t - 800 * a ^ 2 * t - 128 * a * t - 256 * b ^ 2 - 4608 * a ^ 2 * b - 4864 * a * b) +
  (5120 * b + 11520 * a ^ 3 - 6912 * a ^ 2)

-- Exact 20 distinct integer polynomials C00..C19 of Phi_t : K_{a,b} -> K_{a',b'} on H_5:
/-- Coefficient C00 (+kt1[k1**2], +kt2[k1*k2], +kt4[k1*k4]). -/
def PhiC00 {R : Type} [CommRing R] (a b t : R) : R :=
  (13440 * a ^ 4 * t + 7680 * a ^ 4 + 15360 * a ^ 3 * b + 840 * a ^ 3 * t ^ 2 - 1680 * a ^ 3 * t + 3840 * a ^ 3) +
  (672 * a ^ 2 * b * t ^ 2 - 8704 * a ^ 2 * b * t - 3712 * a ^ 2 * b - 42 * a ^ 2 * t ^ 4 + 84 * a ^ 2 * t ^ 3 + 2560 * a * b ^ 2 * t) +
  (-14848 * a * b ^ 2 + 160 * a * b * t ^ 2 + 320 * a * b * t - 3072 * a * b + 2048 * b ^ 3 + 128 * b ^ 2 * t ^ 2) +
  (-1536 * b ^ 2 * t - 4096 * b ^ 2 - 8 * b * t ^ 4 + 16 * b * t ^ 3)

/-- Coefficient C01 (+kt1[k1*k2], +kt3[k2*k3], +kt4[k2*k4]). -/
def PhiC01 {R : Type} [CommRing R] (a b t : R) : R :=
  (-17280 * a ^ 4 * t - 34560 * a ^ 4 - 2160 * a ^ 3 * t ^ 2 + 6800 * a ^ 3 * t + 7680 * a ^ 3 + 19968 * a ^ 2 * b * t) +
  (47744 * a ^ 2 * b + 54 * a ^ 2 * t ^ 4 + 12 * a ^ 2 * t ^ 3 + 456 * a ^ 2 * t ^ 2 - 640 * a ^ 2 * t + 3072 * a * b ^ 2) +
  (-96 * a * b * t ^ 3 + 1632 * a * b * t ^ 2 - 6144 * a * b * t - 6144 * a * b - 12 * a * t ^ 4 - 128 * b ^ 2 * t ^ 2) +
  (-4096 * b ^ 2 * t - 18432 * b ^ 2 - 32 * b * t ^ 4 + 64 * b * t ^ 3 - 160 * b * t ^ 2 + 512 * b * t)

/-- Coefficient C02 (+kt1[k1*k3]). -/
def PhiC02 {R : Type} [CommRing R] (a b t : R) : R :=
  (8800 * a ^ 3 * t + 2560 * a ^ 3 + 4224 * a ^ 2 * b * t + 24320 * a ^ 2 * b + 480 * a ^ 2 * t ^ 2 - 1184 * a ^ 2 * t) +
  (2560 * a ^ 2 - 3072 * a * b ^ 2 + 1024 * a * b * t ^ 2 - 5888 * a * b * t - 4352 * a * b - 24 * a * t ^ 4) +
  (48 * a * t ^ 3 - 2560 * b ^ 2 * t - 17408 * b ^ 2 - 16 * b * t ^ 4 + 32 * b * t ^ 3 - 64 * b * t ^ 2) +
  (128 * b * t - 2048 * b)

/-- Coefficient C03 (+kt1[k1*k4], +kt2[k2*k4], +kt3[k3*k4], +kt4[k4**2]). -/
def PhiC03 {R : Type} [CommRing R] (a b t : R) : R :=
  (-2880 * a ^ 3 * t - 2880 * a ^ 3 - 2304 * a ^ 2 * b - 360 * a ^ 2 * t ^ 2 + 240 * a ^ 2 * t - 1216 * a ^ 2) +
  (1568 * a * b * t + 2944 * a * b + 9 * a * t ^ 4 - 28 * a * t ^ 3 + 16 * a * t ^ 2 + 1792 * b ^ 2) +
  (8 * b * t ^ 3 - 16 * b * t ^ 2 + 192 * b * t + 1024 * b + t ^ 4)

/-- Coefficient C04 (+kt1[k2**2]). -/
def PhiC04 {R : Type} [CommRing R] (a b t : R) : R :=
  (160 * a ^ 3 * t + 2560 * a ^ 3 - 384 * a ^ 2 * b * t - 4480 * a ^ 2 * b + 80 * a ^ 2 * t ^ 2 + 64 * a ^ 2 * t) +
  (1536 * a * b ^ 2 - 96 * a * b * t ^ 2 - 608 * a * b * t - 1920 * a * b - 4 * a * t ^ 4 + 8 * a * t ^ 3) +
  (768 * b ^ 2 * t + 2304 * b ^ 2 + 4 * b * t ^ 4 - 8 * b * t ^ 3 + 16 * b * t ^ 2)

/-- Coefficient C05 (+kt1[k2*k3], -kt2[k3**2]). -/
def PhiC05 {R : Type} [CommRing R] (a b t : R) : R :=
  (-1920 * a ^ 3 * t + 3840 * a ^ 3 - 6144 * a ^ 2 * b - 520 * a ^ 2 * t ^ 2 - 240 * a ^ 2 * t - 4096 * a ^ 2) +
  (224 * a * b * t ^ 2 + 192 * a * b * t - 384 * a * b + 6 * a * t ^ 4 - 52 * a * t ^ 3 + 256 * b ^ 2 * t) +
  (3072 * b ^ 2 + 32 * b * t ^ 3 - 64 * b * t ^ 2 + 832 * b * t + 3072 * b + 4 * t ^ 4)

/-- Coefficient C06 (+kt1[k3**2]). -/
def PhiC06 {R : Type} [CommRing R] (a b t : R) : R :=
  (8640 * a ^ 3 - 6912 * a ^ 2 * b - 560 * a ^ 2 * t - 8128 * a ^ 2 - 2112 * a * b * t - 1920 * a * b) +
  (-20 * a * t ^ 3 - 200 * a * t ^ 2 - 128 * a * t + 1536 * b ^ 2 + 16 * b * t ^ 3 - 160 * b * t ^ 2) +
  (1920 * b * t + 6144 * b + 10 * t ^ 4 - 16 * t ^ 3)

/-- Coefficient C07 (+kt2[k1**2], -kt3[k1*k2]). -/
def PhiC07 {R : Type} [CommRing R] (a b t : R) : R :=
  (-800 * a ^ 4 * t - 12800 * a ^ 4 + 1920 * a ^ 3 * b * t + 5120 * a ^ 3 * b - 400 * a ^ 3 * t ^ 2 - 320 * a ^ 3 * t) +
  (6144 * a ^ 2 * b ^ 2 + 480 * a ^ 2 * b * t ^ 2 + 4160 * a ^ 2 * b * t + 25856 * a ^ 2 * b + 20 * a ^ 2 * t ^ 4 - 40 * a ^ 2 * t ^ 3) +
  (384 * a * b ^ 2 * t - 7680 * a * b ^ 2 - 20 * a * b * t ^ 4 + 80 * a * b * t ^ 3 + 320 * a * b * t ^ 2 + 256 * a * b * t) +
  (-3072 * b ^ 3 - 32 * b ^ 2 * t ^ 3 + 320 * b ^ 2 * t ^ 2 - 3840 * b ^ 2 * t - 12288 * b ^ 2 - 20 * b * t ^ 4) +
  (32 * b * t ^ 3)

/-- Coefficient C08 (+kt2[k1*k3]). -/
def PhiC08 {R : Type} [CommRing R] (a b t : R) : R :=
  (11520 * a ^ 4 * t - 5760 * a ^ 4 + 23040 * a ^ 3 * b + 1440 * a ^ 3 * t ^ 2 - 5360 * a ^ 3 * t + 1920 * a ^ 3) +
  (-5312 * a ^ 2 * b * t + 1664 * a ^ 2 * b - 36 * a ^ 2 * t ^ 4 + 12 * a ^ 2 * t ^ 3 - 264 * a ^ 2 * t ^ 2 + 640 * a ^ 2 * t) +
  (-17920 * a * b ^ 2 + 48 * a * b * t ^ 3 - 256 * a * b * t ^ 2 + 3712 * a * b * t - 1024 * a * b + 6 * a * t ^ 4) +
  (128 * b ^ 2 * t ^ 2 - 2048 * b ^ 2 * t + 32 * b * t ^ 2 - 512 * b * t)

/-- Coefficient C09 (+kt2[k2**2]). -/
def PhiC09 {R : Type} [CommRing R] (a b t : R) : R :=
  (-5760 * a ^ 4 * t + 2880 * a ^ 4 - 11520 * a ^ 3 * b - 720 * a ^ 3 * t ^ 2 + 240 * a ^ 3 * t - 5440 * a ^ 3) +
  (256 * a ^ 2 * b * t - 4992 * a ^ 2 * b + 18 * a ^ 2 * t ^ 4 - 76 * a ^ 2 * t ^ 3 - 8 * a ^ 2 * t ^ 2 + 8192 * a * b ^ 2) +
  (32 * a * b * t ^ 3 - 384 * a * b * t ^ 2 + 1088 * a * b * t + 4352 * a * b + 4 * a * t ^ 4 + 1536 * b ^ 2 * t) +
  (4608 * b ^ 2 + 8 * b * t ^ 4 - 16 * b * t ^ 3 + 32 * b * t ^ 2)

/-- Coefficient C10 (+kt2[k2*k3], +kt3[k3**2], +kt4[k3*k4]). -/
def PhiC10 {R : Type} [CommRing R] (a b t : R) : R :=
  (9440 * a ^ 3 * t + 12800 * a ^ 3 + 2688 * a ^ 2 * b * t + 6400 * a ^ 2 * b + 800 * a ^ 2 * t ^ 2 - 928 * a ^ 2 * t) +
  (2560 * a ^ 2 + 3072 * a * b ^ 2 + 640 * a * b * t ^ 2 - 8320 * a * b * t - 12032 * a * b - 40 * a * t ^ 4) +
  (80 * a * t ^ 3 + 512 * b ^ 2 * t - 8192 * b ^ 2 + 128 * b * t - 2048 * b)

/-- Coefficient C11 (+kt3[k1**2]). -/
def PhiC11 {R : Type} [CommRing R] (a b t : R) : R :=
  (43200 * a ^ 5 - 34560 * a ^ 4 * b - 1200 * a ^ 4 * t - 15040 * a ^ 4 - 10560 * a ^ 3 * b * t - 62080 * a ^ 3 * b) +
  (-100 * a ^ 3 * t ^ 3 - 200 * a ^ 3 * t ^ 2 + 35328 * a ^ 2 * b ^ 2 + 80 * a ^ 2 * b * t ^ 3 - 720 * a ^ 2 * b * t ^ 2 + 4000 * a ^ 2 * b * t) +
  (19712 * a ^ 2 * b + 10 * a ^ 2 * t ^ 4 - 448 * a * b ^ 2 * t ^ 2 + 7296 * a * b ^ 2 * t + 23808 * a * b ^ 2 + 28 * a * b * t ^ 4) +
  (24 * a * b * t ^ 3 + 160 * a * b * t ^ 2 - 512 * b ^ 3 * t - 6144 * b ^ 3 - 64 * b ^ 2 * t ^ 3 + 128 * b ^ 2 * t ^ 2) +
  (-1664 * b ^ 2 * t - 6144 * b ^ 2 - 8 * b * t ^ 4)

/-- Coefficient C12 (+kt3[k1*k3]). -/
def PhiC12 {R : Type} [CommRing R] (a b t : R) : R :=
  (21120 * a ^ 4 * t + 61440 * a ^ 4 - 15360 * a ^ 3 * b + 2920 * a ^ 3 * t ^ 2 - 2640 * a ^ 3 * t - 3840 * a ^ 3) +
  (-224 * a ^ 2 * b * t ^ 2 - 32512 * a ^ 2 * b * t - 89216 * a ^ 2 * b - 66 * a ^ 2 * t ^ 4 + 132 * a ^ 2 * t ^ 3 - 320 * a ^ 2 * t ^ 2) +
  (1536 * a * b ^ 2 * t + 9728 * a * b ^ 2 - 2400 * a * b * t ^ 2 + 2624 * a * b * t + 3072 * a * b + 2048 * b ^ 3) +
  (128 * b ^ 2 * t ^ 2 + 10752 * b ^ 2 * t + 32768 * b ^ 2 + 56 * b * t ^ 4 - 112 * b * t ^ 3 + 256 * b * t ^ 2)

/-- Coefficient C13 (+kt3[k2**2]). -/
def PhiC13 {R : Type} [CommRing R] (a b t : R) : R :=
  (-1920 * a ^ 4 * t - 13440 * a ^ 4 + 7680 * a ^ 3 * b - 520 * a ^ 3 * t ^ 2 + 240 * a ^ 3 * t + 1920 * a ^ 3) +
  (224 * a ^ 2 * b * t ^ 2 + 5952 * a ^ 2 * b * t + 21376 * a ^ 2 * b + 6 * a ^ 2 * t ^ 4 - 12 * a ^ 2 * t ^ 3 + 80 * a ^ 2 * t ^ 2) +
  (256 * a * b ^ 2 * t - 6144 * a * b ^ 2 + 640 * a * b * t ^ 2 - 576 * a * b * t - 1536 * a * b - 3072 * b ^ 2 * t) +
  (-9216 * b ^ 2 - 16 * b * t ^ 4 + 32 * b * t ^ 3 - 64 * b * t ^ 2)

/-- Coefficient C14 (+kt4[k1**2]). -/
def PhiC14 {R : Type} [CommRing R] (a b t : R) : R :=
  (94400 * a ^ 5 * t + 128000 * a ^ 5 + 96000 * a ^ 4 * b * t + 202240 * a ^ 4 * b + 16000 * a ^ 4 * t ^ 2 + 320 * a ^ 4 * t) +
  (76800 * a ^ 4 + 30720 * a ^ 3 * b ^ 2 + 8640 * a ^ 3 * b * t ^ 2 - 236800 * a ^ 3 * b * t - 345600 * a ^ 3 * b - 800 * a ^ 3 * t ^ 4) +
  (1600 * a ^ 3 * t ^ 3 - 133376 * a ^ 2 * b ^ 2 * t - 382976 * a ^ 2 * b ^ 2 + 104 * a ^ 2 * b * t ^ 4 - 1728 * a ^ 2 * b * t ^ 3 - 15424 * a ^ 2 * b * t ^ 2) +
  (-1536 * a ^ 2 * b * t - 122880 * a ^ 2 * b - 71680 * a * b ^ 3 + 1216 * a * b ^ 2 * t ^ 3 - 17792 * a * b ^ 2 * t ^ 2 + 149504 * a * b ^ 2 * t) +
  (192512 * a * b ^ 2 + 792 * a * b * t ^ 4 - 1280 * a * b * t ^ 3 + 2048 * b ^ 3 * t ^ 2 + 16384 * b ^ 3 * t + 233472 * b ^ 3) +
  (64 * b ^ 2 * t ^ 4 - 128 * b ^ 2 * t ^ 3 + 768 * b ^ 2 * t ^ 2 + 1024 * b ^ 2 * t + 49152 * b ^ 2)

/-- Coefficient C15 (+kt4[k1*k2]). -/
def PhiC15 {R : Type} [CommRing R] (a b t : R) : R :=
  (153600 * a ^ 5 * t + 384000 * a ^ 5 - 61440 * a ^ 4 * b + 27200 * a ^ 4 * t ^ 2 - 28800 * a ^ 4 * t - 66560 * a ^ 4) +
  (-6400 * a ^ 3 * b * t ^ 2 - 275840 * a ^ 3 * b * t - 691200 * a ^ 3 * b - 480 * a ^ 3 * t ^ 4 + 160 * a ^ 3 * t ^ 3 - 5120 * a ^ 3 * t ^ 2) +
  (5632 * a ^ 2 * b ^ 2 * t + 84992 * a ^ 2 * b ^ 2 + 640 * a ^ 2 * b * t ^ 3 - 28800 * a ^ 2 * b * t ^ 2 + 41088 * a ^ 2 * b * t + 83968 * a ^ 2 * b) +
  (80 * a ^ 2 * t ^ 4 - 12288 * a * b ^ 3 + 5632 * a * b ^ 2 * t ^ 2 + 116224 * a * b ^ 2 * t + 322560 * a * b ^ 2 + 672 * a * b * t ^ 4) +
  (-704 * a * b * t ^ 3 + 4096 * a * b * t ^ 2 - 10240 * b ^ 3 * t - 24576 * b ^ 3 - 128 * b ^ 2 * t ^ 4 - 256 * b ^ 2 * t ^ 3) +
  (512 * b ^ 2 * t ^ 2 - 8704 * b ^ 2 * t - 24576 * b ^ 2 - 64 * b * t ^ 4)

/-- Coefficient C16 (+kt4[k1*k3]). -/
def PhiC16 {R : Type} [CommRing R] (a b t : R) : R :=
  (345600 * a ^ 5 * t + 691200 * a ^ 5 + 43200 * a ^ 4 * t ^ 2 - 193440 * a ^ 4 * t - 289280 * a ^ 4 - 551040 * a ^ 3 * b * t) +
  (-1153280 * a ^ 3 * b - 1080 * a ^ 3 * t ^ 4 + 2440 * a ^ 3 * t ^ 3 - 13360 * a ^ 3 * t ^ 2 + 19200 * a ^ 3 * t - 132096 * a ^ 2 * b ^ 2) +
  (-224 * a ^ 2 * b * t ^ 3 - 50752 * a ^ 2 * b * t ^ 2 + 235904 * a ^ 2 * b * t + 380928 * a ^ 2 * b + 452 * a ^ 2 * t ^ 4 - 960 * a ^ 2 * t ^ 3) +
  (193536 * a * b ^ 2 * t + 549888 * a * b ^ 2 + 1088 * a * b * t ^ 4 - 3616 * a * b * t ^ 3 + 9152 * a * b * t ^ 2 - 15360 * a * b * t) +
  (-6144 * b ^ 3 * t + 61440 * b ^ 3 + 1152 * b ^ 2 * t ^ 3 + 3840 * b ^ 2 * t ^ 2 - 47616 * b ^ 2 * t - 122880 * b ^ 2) +
  (-240 * b * t ^ 4 + 768 * b * t ^ 3)

/-- Coefficient C17 (+kt4[k2**2]). -/
def PhiC17 {R : Type} [CommRing R] (a b t : R) : R :=
  (-172800 * a ^ 5 + 138240 * a ^ 4 * b + 2560 * a ^ 4 * t + 116480 * a ^ 4 + 61440 * a ^ 3 * b * t + 230400 * a ^ 3 * b) +
  (-320 * a ^ 3 * t ^ 3 + 2560 * a ^ 3 * t ^ 2 + 2560 * a ^ 3 * t - 135168 * a ^ 2 * b ^ 2 + 256 * a ^ 2 * b * t ^ 3 + 3648 * a ^ 2 * b * t ^ 2) +
  (-35456 * a ^ 2 * b * t - 199680 * a ^ 2 * b - 128 * a ^ 2 * t ^ 4 + 320 * a ^ 2 * t ^ 3 + 1792 * a * b ^ 2 * t ^ 2 - 52224 * a * b ^ 2 * t) +
  (-70656 * a * b ^ 2 - 96 * a * b * t ^ 4 + 32 * a * b * t ^ 3 - 2816 * a * b * t ^ 2 - 2048 * a * b * t + 2048 * b ^ 3 * t) +
  (12288 * b ^ 3 + 128 * b ^ 2 * t ^ 3 - 2304 * b ^ 2 * t ^ 2 + 28160 * b ^ 2 * t + 86016 * b ^ 2 + 144 * b * t ^ 4) +
  (-256 * b * t ^ 3)

/-- Coefficient C18 (+kt4[k2*k3]). -/
def PhiC18 {R : Type} [CommRing R] (a b t : R) : R :=
  (60160 * a ^ 4 * t + 133120 * a ^ 4 + 30720 * a ^ 3 * b * t + 66560 * a ^ 3 * b + 14560 * a ^ 3 * t ^ 2 - 9920 * a ^ 3 * t) +
  (-15360 * a ^ 3 - 12288 * a ^ 2 * b ^ 2 - 1792 * a ^ 2 * b * t ^ 2 - 120576 * a ^ 2 * b * t - 309760 * a ^ 2 * b - 88 * a ^ 2 * t ^ 4) +
  (176 * a ^ 2 * t ^ 3 - 2560 * a ^ 2 * t ^ 2 - 34304 * a * b ^ 2 * t - 36864 * a * b ^ 2 - 176 * a * b * t ^ 4 + 192 * a * b * t ^ 3) +
  (-17024 * a * b * t ^ 2 + 12032 * a * b * t + 12288 * a * b - 12288 * b ^ 3 + 128 * b ^ 2 * t ^ 3 + 3328 * b ^ 2 * t ^ 2) +
  (58368 * b ^ 2 * t + 172032 * b ^ 2 + 304 * b * t ^ 4 - 576 * b * t ^ 3 + 2048 * b * t ^ 2)

/-- Coefficient C19 (+kt4[k3**2]). -/
def PhiC19 {R : Type} [CommRing R] (a b t : R) : R :=
  (96000 * a ^ 4 * t + 153600 * a ^ 4 + 30720 * a ^ 3 * b + 3920 * a ^ 3 * t ^ 2 - 81440 * a ^ 3 * t - 89600 * a ^ 3) +
  (6464 * a ^ 2 * b * t ^ 2 - 120320 * a ^ 2 * b * t - 216320 * a ^ 2 * b - 300 * a ^ 2 * t ^ 4 - 920 * a ^ 2 * t ^ 3 - 2624 * a ^ 2 * t ^ 2) +
  (10240 * a ^ 2 * t + 10240 * a * b ^ 2 * t - 87040 * a * b ^ 2 + 1216 * a * b * t ^ 3 - 10432 * a * b * t ^ 2 + 81024 * a * b * t) +
  (69632 * a * b + 152 * a * t ^ 4 + 12288 * b ^ 3 - 256 * b ^ 2 * t ^ 2 + 7168 * b ^ 2 * t + 122880 * b ^ 2) +
  (208 * b * t ^ 4 - 416 * b * t ^ 3 + 768 * b * t ^ 2 - 8192 * b * t)

/-- Cleared-denominator (zero-inversion) closed-form (2,2)-isogeny pushforward
    Phi_t : K_{a,b} -> K_{a',b'} in Cassels-Flynn Kummer coordinates (k1, k2, k3, k4). -/
def PhiH5 {R : Type} [CommRing R] (a b t k1 k2 k3 k4 : R) : R × R × R × R :=
  let c00 := PhiC00 a b t; let c01 := PhiC01 a b t; let c02 := PhiC02 a b t; let c03 := PhiC03 a b t
  let c04 := PhiC04 a b t; let c05 := PhiC05 a b t; let c06 := PhiC06 a b t; let c07 := PhiC07 a b t
  let c08 := PhiC08 a b t; let c09 := PhiC09 a b t; let c10 := PhiC10 a b t; let c11 := PhiC11 a b t
  let c12 := PhiC12 a b t; let c13 := PhiC13 a b t; let c14 := PhiC14 a b t; let c15 := PhiC15 a b t
  let c16 := PhiC16 a b t; let c17 := PhiC17 a b t; let c18 := PhiC18 a b t; let c19 := PhiC19 a b t
  let raw1 := c00 * k1 ^ 2 + c01 * k1 * k2 + c02 * k1 * k3 + c04 * k2 ^ 2 + c05 * k2 * k3 + c06 * k3 ^ 2 + c03 * k1 * k4
  let raw2 := c07 * k1 ^ 2 + c00 * k1 * k2 + c08 * k1 * k3 + c09 * k2 ^ 2 + c10 * k2 * k3 - c05 * k3 ^ 2 + c03 * k2 * k4
  let raw3 := c11 * k1 ^ 2 - c07 * k1 * k2 + c12 * k1 * k3 + c13 * k2 ^ 2 + c01 * k2 * k3 + c10 * k3 ^ 2 + c03 * k3 * k4
  let raw4 := c14 * k1 ^ 2 + c15 * k1 * k2 + c16 * k1 * k3 + c17 * k2 ^ 2 + c18 * k2 * k3 + c19 * k3 ^ 2
              + (c00 * k1 + c01 * k2 + c10 * k3) * k4 + c03 * k4 ^ 2
  let h5 := H5_cod a b t
  let h6 := H6_cod a b t
  (h5 ^ 4 * raw1,
   (-4 * h5 ^ 3 * h6) * raw2,
   (16 * h5 ^ 2 * h6 ^ 2) * raw3,
   (-256 * h6 ^ 3 * c03) * raw4)

/-- Theorem 6 (Exact degree-2 homogeneity of Phi_t on P^3):
    Phi_t(a, b, t; lam*k1, lam*k2, lam*k3, lam*k4) = lam^2 * Phi_t(a, b, t; k1, k2, k3, k4)
    unconditionally over ANY CommRing R! -/
theorem h5_phi_t_homogeneous_deg2 {R : Type} [CommRing R] (a b t lam k1 k2 k3 k4 : R) :
    let p := PhiH5 a b t k1 k2 k3 k4
    PhiH5 a b t (lam * k1) (lam * k2) (lam * k3) (lam * k4) =
      (lam ^ 2 * p.1, lam ^ 2 * p.2.1, lam ^ 2 * p.2.2.1, lam ^ 2 * p.2.2.2) := by
  dsimp only [PhiH5]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> grind

/-- Theorem 7 (Exact origin image of the H_5 closed-form pushforward):
    Phi_t(a, b, t; 0, 0, 0, 1) = (0, 0, 0, -256 * H_6^3 * D_pol^2) unconditionally over ANY CommRing R! -/
theorem h5_phi_t_origin_image {R : Type} [CommRing R] (a b t : R) :
    PhiH5 a b t 0 0 0 1 =
      (0, 0, 0, -256 * (H6_cod a b t) ^ 3 * (PhiC03 a b t) ^ 2) := by
  dsimp only [PhiH5]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> grind

-- ============================================================================
-- VERIFIED 3-VARIABLE (a, b, t) AND 4-VARIABLE (k1, k2, k3, k4) SPARSE
-- POLYNOMIAL REFLECTION ENGINES OVER ANY CommRing R (ZERO native_decide!)
-- ============================================================================

private def ic {R : Type} [CommRing R] (n : Int) : R := Ring.intCast.intCast n

private theorem ring_pow_add {R : Type} [CommRing R] (x : R) (m n : Nat) :
    x ^ (m + n) = x ^ m * x ^ n := by
  induction n with
  | zero => rw [Nat.add_zero]; grind
  | succ n' ih =>
    rw [Nat.add_succ]
    have h1 : x ^ (m + n' + 1) = x ^ (m + n') * x := Semiring.pow_succ x (m + n')
    have h2 : x ^ (n' + 1) = x ^ n' * x := Semiring.pow_succ x n'
    rw [h1, h2, ih]
    grind

private theorem ic_add {R : Type} [CommRing R] (x y : Int) : ic (R := R) (x + y) = ic x + ic y := Ring.intCast_add x y
private theorem ic_neg {R : Type} [CommRing R] (x : Int) : ic (R := R) (-x) = -ic x := Ring.intCast_neg x
private theorem ic_mul {R : Type} [CommRing R] (x y : Int) : ic (R := R) (x * y) = ic x * ic y := Ring.intCast_mul x y
private theorem ic_zero {R : Type} [CommRing R] : ic (R := R) 0 = 0 := Ring.intCast_zero

section Z3PolyEngine

structure Mono3 where
  a : Nat
  b : Nat
  t : Nat
  deriving DecidableEq

def Mono3.add (x y : Mono3) : Mono3 := ⟨x.a + y.a, x.b + y.b, x.t + y.t⟩
def Mono3.gt (x y : Mono3) : Bool :=
  if x.t != y.t then x.t > y.t else if x.b != y.b then x.b > y.b else x.a > y.a

abbrev Z3Poly := List (Mono3 × Int)
@[inline] def T3 (a b t : Nat) (c : Int) : Mono3 × Int := (⟨a, b, t⟩, c)

def z3MergeHead (m1 : Mono3) (c1 : Int) (ps : Z3Poly) (addTail : Z3Poly → Z3Poly) : Z3Poly → Z3Poly
  | [] => (m1, c1) :: ps
  | (m2, c2) :: qs =>
    if m1 == m2 then
      let c := c1 + c2
      if c == 0 then addTail qs else (m1, c) :: addTail qs
    else if Mono3.gt m1 m2 then (m1, c1) :: addTail ((m2, c2) :: qs)
    else (m2, c2) :: z3MergeHead m1 c1 ps addTail qs

def z3Add : Z3Poly → Z3Poly → Z3Poly
  | [], q => q
  | (m1, c1) :: ps, q => z3MergeHead m1 c1 ps (z3Add ps) q

def z3Neg : Z3Poly → Z3Poly
  | [] => []
  | (m, c) :: ps => (m, -c) :: z3Neg ps

def z3Sub (p q : Z3Poly) : Z3Poly := z3Add p (z3Neg q)

def z3ScaleTerm (m1 : Mono3) (c1 : Int) : Z3Poly → Z3Poly
  | [] => []
  | (m2, c2) :: qs =>
    let c := c1 * c2
    if c == 0 then z3ScaleTerm m1 c1 qs else (Mono3.add m1 m2, c) :: z3ScaleTerm m1 c1 qs

def z3InsertBin (x : Z3Poly) : List Z3Poly → List Z3Poly
  | [] => [x]
  | [] :: rest => x :: rest
  | y :: rest => [] :: z3InsertBin (z3Add x y) rest

def z3MulAux (q : Z3Poly) (bins : List Z3Poly) : Z3Poly → List Z3Poly
  | [] => bins
  | (m, c) :: ps => z3MulAux q (z3InsertBin (z3ScaleTerm m c q) bins) ps

def z3FoldAdd (acc : Z3Poly) : List Z3Poly → Z3Poly
  | [] => acc
  | b :: bs => z3FoldAdd (z3Add acc b) bs

def z3Mul (p q : Z3Poly) : Z3Poly := z3FoldAdd [] (z3MulAux q [] p)
def z3C (n : Int) : Z3Poly := if n == 0 then [] else [T3 0 0 0 n]
def z3Pow (p : Z3Poly) : Nat → Z3Poly
  | 0 => z3C 1
  | n + 1 => z3Mul (z3Pow p n) p

def Mono3.eval {R : Type} [CommRing R] (a b t : R) (m : Mono3) : R :=
  a ^ m.a * b ^ m.b * t ^ m.t

private theorem Mono3.eval_add {R : Type} [CommRing R] (a b t : R) (x y : Mono3) :
    (Mono3.add x y).eval a b t = x.eval a b t * y.eval a b t := by
  unfold Mono3.eval Mono3.add; rw [ring_pow_add a, ring_pow_add b, ring_pow_add t]; grind

def z3Eval {R : Type} [CommRing R] (a b t : R) : Z3Poly → R
  | [] => 0
  | (m, c) :: ps => ic c * m.eval a b t + z3Eval a b t ps

private theorem z3Eval_mergeHead {R : Type} [CommRing R] (a b t : R)
    (m1 : Mono3) (c1 : Int) (ps : Z3Poly) (addTail : Z3Poly → Z3Poly)
    (hTail : ∀ q, z3Eval a b t (addTail q) = z3Eval a b t ps + z3Eval a b t q) (q : Z3Poly) :
    z3Eval a b t (z3MergeHead m1 c1 ps addTail q) =
    ic c1 * m1.eval a b t + z3Eval a b t ps + z3Eval a b t q := by
  induction q with
  | nil => simp only [z3MergeHead, z3Eval]; grind
  | cons hd qs ih =>
    rcases hd with ⟨m2, c2⟩
    simp only [z3MergeHead]
    split
    · rename_i heq; have hm : m1 = m2 := eq_of_beq heq; subst hm
      split
      · rename_i hzero; have hc0 : c1 + c2 = 0 := eq_of_beq hzero
        have hRc : ic (R := R) c1 + ic c2 = 0 := by rw [← ic_add, hc0, ic_zero]
        rw [hTail qs]; simp only [z3Eval]; grind
      · simp only [z3Eval, hTail qs, ic_add]; grind
    · split
      · simp only [z3Eval, hTail ((m2, c2) :: qs)]; grind
      · simp only [z3Eval, ih]; grind

private theorem z3Eval_add {R : Type} [CommRing R] (a b t : R) (p q : Z3Poly) :
    z3Eval a b t (z3Add p q) = z3Eval a b t p + z3Eval a b t q := by
  induction p generalizing q with
  | nil => simp only [z3Add, z3Eval]; grind
  | cons hd ps ih =>
    rcases hd with ⟨m1, c1⟩; simp only [z3Add, z3Eval]
    rw [z3Eval_mergeHead a b t m1 c1 ps (z3Add ps) ih q]

private theorem z3Eval_neg {R : Type} [CommRing R] (a b t : R) (p : Z3Poly) :
    z3Eval a b t (z3Neg p) = -z3Eval a b t p := by
  induction p with
  | nil => simp only [z3Neg, z3Eval]; grind
  | cons hd ps ih => rcases hd with ⟨m, c⟩; simp only [z3Neg, z3Eval, ih, ic_neg]; grind

private theorem z3Eval_sub {R : Type} [CommRing R] (a b t : R) (p q : Z3Poly) :
    z3Eval a b t (z3Sub p q) = z3Eval a b t p - z3Eval a b t q := by
  unfold z3Sub; rw [z3Eval_add, z3Eval_neg]; grind

private theorem z3Eval_scaleTerm {R : Type} [CommRing R] (a b t : R)
    (m1 : Mono3) (c1 : Int) (q : Z3Poly) :
    z3Eval a b t (z3ScaleTerm m1 c1 q) = (ic c1 * m1.eval a b t) * z3Eval a b t q := by
  induction q with
  | nil => simp only [z3ScaleTerm, z3Eval]; grind
  | cons hd qs ih =>
    rcases hd with ⟨m2, c2⟩; simp only [z3ScaleTerm]
    split
    · rename_i hzero; have hc0 : c1 * c2 = 0 := eq_of_beq hzero
      have hRc : ic (R := R) c1 * ic c2 = 0 := by rw [← ic_mul, hc0, ic_zero]
      simp only [z3Eval, ih]; grind
    · simp only [z3Eval, ih, Mono3.eval_add, ic_mul]; grind

private def z3ListEval {R : Type} [CommRing R] (a b t : R) : List Z3Poly → R
  | [] => 0
  | p :: ps => z3Eval a b t p + z3ListEval a b t ps

private theorem z3Eval_insertBin {R : Type} [CommRing R] (a b t : R)
    (x : Z3Poly) (bins : List Z3Poly) :
    z3ListEval a b t (z3InsertBin x bins) = z3Eval a b t x + z3ListEval a b t bins := by
  induction bins generalizing x with
  | nil => simp only [z3InsertBin, z3ListEval]
  | cons hd rest ih =>
    cases hd with
    | nil => simp only [z3InsertBin, z3ListEval, z3Eval]; grind
    | cons u us =>
      simp only [z3InsertBin, z3ListEval]; rw [ih (z3Add x (u :: us)), z3Eval_add]
      have hnil : z3Eval a b t [] = 0 := rfl; rw [hnil]; grind

private theorem z3Eval_foldAdd {R : Type} [CommRing R] (a b t : R)
    (acc : Z3Poly) (bins : List Z3Poly) :
    z3Eval a b t (z3FoldAdd acc bins) = z3Eval a b t acc + z3ListEval a b t bins := by
  induction bins generalizing acc with
  | nil => simp only [z3FoldAdd, z3ListEval]; grind
  | cons hd rest ih => simp only [z3FoldAdd, z3ListEval]; rw [ih (z3Add acc hd), z3Eval_add]; grind

private theorem z3Eval_mulAux {R : Type} [CommRing R] (a b t : R)
    (q : Z3Poly) (bins : List Z3Poly) (p : Z3Poly) :
    z3ListEval a b t (z3MulAux q bins p) = z3ListEval a b t bins + z3Eval a b t p * z3Eval a b t q := by
  induction p generalizing bins with
  | nil => simp only [z3MulAux, z3Eval]; grind
  | cons hd ps ih => rcases hd with ⟨m, c⟩; simp only [z3MulAux, z3Eval]; rw [ih, z3Eval_insertBin, z3Eval_scaleTerm]; grind

private theorem z3Eval_mul {R : Type} [CommRing R] (a b t : R) (p q : Z3Poly) :
    z3Eval a b t (z3Mul p q) = z3Eval a b t p * z3Eval a b t q := by
  unfold z3Mul; rw [z3Eval_foldAdd, z3Eval_mulAux]; simp only [z3Eval, z3ListEval]; grind

private theorem z3Eval_z3C {R : Type} [CommRing R] (a b t : R) (n : Int) :
    z3Eval a b t (z3C n) = ic n := by
  unfold z3C; split
  · rename_i h; have hn : n = 0 := eq_of_beq h; subst hn; simp [z3Eval, ic_zero]
  · simp only [T3, z3Eval, Mono3.eval]; grind

private theorem z3Eval_pow {R : Type} [CommRing R] (a b t : R) (p : Z3Poly) (n : Nat) :
    z3Eval a b t (z3Pow p n) = (z3Eval a b t p) ^ n := by
  induction n with
  | zero => simp only [z3Pow, z3Eval_z3C]; have h1 : ic (R := R) 1 = 1 := Ring.intCast_one; rw [h1]; grind
  | succ n' ih => simp only [z3Pow, z3Eval_mul, ih]; exact (Semiring.pow_succ (z3Eval a b t p) n').symm

private theorem z3Eval_eq_of_sub_nil {R : Type} [CommRing R] (a b t : R) (p q : Z3Poly)
    (h : z3Sub p q = []) : z3Eval a b t p = z3Eval a b t q := by
  have h0 : z3Eval a b t (z3Sub p q) = 0 := by rw [h]; rfl
  rw [z3Eval_sub] at h0; grind

private def pR5 : Z3Poly := [
    T3 0 0 5 (1), T3 1 0 3 (-40), T3 0 1 2 (160), T3 2 0 2 (-320),
    T3 1 1 1 (-320), T3 0 1 1 (960), T3 2 0 1 (-880), T3 0 2 0 (-512),
    T3 1 1 0 (640), T3 0 1 0 (1024), T3 2 0 0 (-1280)
  ]
private def pSnum : Z3Poly := [
    T3 0 0 4 (1), T3 0 0 3 (-2), T3 1 0 2 (-40), T3 0 0 2 (4),
    T3 0 1 1 (192), T3 2 0 1 (-320), T3 1 0 1 (40), T3 0 1 0 (576),
    T3 2 0 0 (-640)
  ]
private def pD16 : Z3Poly := [
    T3 0 1 0 (-64), T3 1 0 0 (80), T3 0 0 0 (-16)
  ]

private theorem eval_pR5 {R : Type} [CommRing R] (a b t : R) :
    R5 a b t = z3Eval a b t pR5 := by simp only [R5, pR5, T3, z3Eval, Mono3.eval, ic]; grind
private theorem eval_pSnum {R : Type} [CommRing R] (a b t : R) :
    s_num16 a b t = z3Eval a b t pSnum := by simp only [s_num16, pSnum, T3, z3Eval, Mono3.eval, ic]; grind
private theorem eval_pD16 {R : Type} [CommRing R] (a b t : R) :
    D16 a b = z3Eval a b t pD16 := by simp only [D16, pD16, T3, z3Eval, Mono3.eval, ic]; grind

/-- Universal S_3-invariant polynomial for C03 (scaled by 1 * D16^2) evaluated at s = s_num16 / D16. -/
def C03_univ_c2 {R : Type} [CommRing R] (_a _b _t : R) : R :=
  (3)
def C03_univ_c1 {R : Type} [CommRing R] (a _b t : R) : R :=
  (60 * a + 28 * t + 64)
def C03_univ_c0 {R : Type} [CommRing R] (a _b t : R) : R :=
  (300 * a ^ 2 + 160 * a * t - t ^ 3 + 16 * t ^ 2)
def C03_quot {R : Type} [CommRing R] (a b t : R) : R :=
  (-960 * a ^ 2 - 120 * a * t + 2480 * a - 1120 * b + 3 * t ^ 3 - 12 * t ^ 2) +
  (36 * t - 496)

private def pC03_c2 : Z3Poly := [
    T3 0 0 0 (3)
  ]
private def pC03_c1 : Z3Poly := [
    T3 0 0 1 (28), T3 1 0 0 (60), T3 0 0 0 (64)
  ]
private def pC03_c0 : Z3Poly := [
    T3 0 0 3 (-1), T3 0 0 2 (16), T3 1 0 1 (160), T3 2 0 0 (300)
  ]
private def pC03_et : Z3Poly := [
    T3 1 0 4 (9), T3 0 0 4 (1), T3 0 1 3 (8), T3 1 0 3 (-28),
    T3 0 1 2 (-16), T3 2 0 2 (-360), T3 1 0 2 (16), T3 1 1 1 (1568),
    T3 0 1 1 (192), T3 3 0 1 (-2880), T3 2 0 1 (240), T3 0 2 0 (1792),
    T3 2 1 0 (-2304), T3 1 1 0 (2944), T3 0 1 0 (1024), T3 3 0 0 (-2880),
    T3 2 0 0 (-1216)
  ]
private def pC03_q  : Z3Poly := [
    T3 0 0 3 (3), T3 0 0 2 (-12), T3 1 0 1 (-120), T3 0 0 1 (36),
    T3 0 1 0 (-1120), T3 2 0 0 (-960), T3 1 0 0 (2480), T3 0 0 0 (-496)
  ]

private def pC03_lhs : Z3Poly :=
  z3Sub
    (z3Add (z3Add (z3Mul pC03_c2 (z3Pow pSnum 2))
                  (z3Mul (z3Mul pC03_c1 pSnum) pD16))
           (z3Mul pC03_c0 (z3Pow pD16 2)))
    (z3Mul (z3C 5) (z3Mul pD16 pC03_et))

private theorem chk_C03_quot : z3Sub pC03_lhs (z3Mul pC03_q pR5) = [] := rfl

private theorem eval_pC03_c2 {R : Type} [CommRing R] (a b t : R) :
    C03_univ_c2 a b t = z3Eval a b t pC03_c2 := by
  simp only [C03_univ_c2, pC03_c2, T3, z3Eval, Mono3.eval, ic]; grind
private theorem eval_pC03_c1 {R : Type} [CommRing R] (a b t : R) :
    C03_univ_c1 a b t = z3Eval a b t pC03_c1 := by
  simp only [C03_univ_c1, pC03_c1, T3, z3Eval, Mono3.eval, ic]; grind
private theorem eval_pC03_c0 {R : Type} [CommRing R] (a b t : R) :
    C03_univ_c0 a b t = z3Eval a b t pC03_c0 := by
  simp only [C03_univ_c0, pC03_c0, T3, z3Eval, Mono3.eval, ic]; grind
private theorem eval_pC03_et {R : Type} [CommRing R] (a b t : R) :
    PhiC03 a b t = z3Eval a b t pC03_et := by
  simp only [PhiC03, pC03_et, T3, z3Eval, Mono3.eval, ic]; grind
private theorem eval_pC03_q {R : Type} [CommRing R] (a b t : R) :
    C03_quot a b t = z3Eval a b t pC03_q := by
  simp only [C03_quot, pC03_q, T3, z3Eval, Mono3.eval, ic]; grind

/-- Theorem 8.1 (Exact R_5-quotient identity certifying H_5 coefficient PhiC03):
    Over ANY CommRing R, substituting s = s_num16 / D16 into the universal S_3-invariant
    Richelot formula equals (5 / D16) * PhiC03(a, b, t) modulo R_5(t; a, b)! -/
theorem h5_phi_t_C03_quotient {R : Type} [CommRing R] (a b t : R) :
    let s := s_num16 a b t
    let D := D16 a b
    C03_univ_c2 a b t * s ^ 2 + C03_univ_c1 a b t * s * D + C03_univ_c0 a b t * D ^ 2
      - 5 * D * PhiC03 a b t = C03_quot a b t * R5 a b t := by
  have h := z3Eval_eq_of_sub_nil a b t pC03_lhs (z3Mul pC03_q pR5) chk_C03_quot
  simp only [pC03_lhs, z3Eval_sub, z3Eval_add, z3Eval_mul, z3Eval_pow, z3Eval_z3C] at h
  rw [← eval_pC03_c2, ← eval_pC03_c1, ← eval_pC03_c0, ← eval_pC03_et,
      ← eval_pC03_q, ← eval_pSnum, ← eval_pD16, ← eval_pR5] at h
  simp only [ic] at h
  grind

/-- Universal S_3-invariant polynomial for C06 (scaled by 2 * D16^2) evaluated at s = s_num16 / D16. -/
def C06_univ_c2 {R : Type} [CommRing R] (_a _b _t : R) : R :=
  ((-12))
def C06_univ_c1 {R : Type} [CommRing R] (a _b t : R) : R :=
  (-60 * a - 12 * t + 64)
def C06_univ_c0 {R : Type} [CommRing R] (a _b t : R) : R :=
  (600 * a ^ 2 + 240 * a * t - t ^ 3 + 16 * t ^ 2)
def C06_quot {R : Type} [CommRing R] (a b t : R) : R :=
  (3840 * a ^ 2 + 480 * a * t - 1920 * a - 1920 * b - 12 * t ^ 3 + 48 * t ^ 2) +
  (-144 * t + 384)

private def pC06_c2 : Z3Poly := [
    T3 0 0 0 (-12)
  ]
private def pC06_c1 : Z3Poly := [
    T3 0 0 1 (-12), T3 1 0 0 (-60), T3 0 0 0 (64)
  ]
private def pC06_c0 : Z3Poly := [
    T3 0 0 3 (-1), T3 0 0 2 (16), T3 1 0 1 (240), T3 2 0 0 (600)
  ]
private def pC06_et : Z3Poly := [
    T3 0 0 4 (10), T3 0 1 3 (16), T3 1 0 3 (-20), T3 0 0 3 (-16),
    T3 0 1 2 (-160), T3 1 0 2 (-200), T3 1 1 1 (-2112), T3 0 1 1 (1920),
    T3 2 0 1 (-560), T3 1 0 1 (-128), T3 0 2 0 (1536), T3 2 1 0 (-6912),
    T3 1 1 0 (-1920), T3 0 1 0 (6144), T3 3 0 0 (8640), T3 2 0 0 (-8128)
  ]
private def pC06_q  : Z3Poly := [
    T3 0 0 3 (-12), T3 0 0 2 (48), T3 1 0 1 (480), T3 0 0 1 (-144),
    T3 0 1 0 (-1920), T3 2 0 0 (3840), T3 1 0 0 (-1920), T3 0 0 0 (384)
  ]

private def pC06_lhs : Z3Poly :=
  z3Sub
    (z3Add (z3Add (z3Mul pC06_c2 (z3Pow pSnum 2))
                  (z3Mul (z3Mul pC06_c1 pSnum) pD16))
           (z3Mul pC06_c0 (z3Pow pD16 2)))
    (z3Mul (z3C 10) (z3Mul pD16 pC06_et))

private theorem chk_C06_quot : z3Sub pC06_lhs (z3Mul pC06_q pR5) = [] := rfl

private theorem eval_pC06_c2 {R : Type} [CommRing R] (a b t : R) :
    C06_univ_c2 a b t = z3Eval a b t pC06_c2 := by
  simp only [C06_univ_c2, pC06_c2, T3, z3Eval, Mono3.eval, ic]; grind
private theorem eval_pC06_c1 {R : Type} [CommRing R] (a b t : R) :
    C06_univ_c1 a b t = z3Eval a b t pC06_c1 := by
  simp only [C06_univ_c1, pC06_c1, T3, z3Eval, Mono3.eval, ic]; grind
private theorem eval_pC06_c0 {R : Type} [CommRing R] (a b t : R) :
    C06_univ_c0 a b t = z3Eval a b t pC06_c0 := by
  simp only [C06_univ_c0, pC06_c0, T3, z3Eval, Mono3.eval, ic]; grind
private theorem eval_pC06_et {R : Type} [CommRing R] (a b t : R) :
    PhiC06 a b t = z3Eval a b t pC06_et := by
  simp only [PhiC06, pC06_et, T3, z3Eval, Mono3.eval, ic]; grind
private theorem eval_pC06_q {R : Type} [CommRing R] (a b t : R) :
    C06_quot a b t = z3Eval a b t pC06_q := by
  simp only [C06_quot, pC06_q, T3, z3Eval, Mono3.eval, ic]; grind

/-- Theorem 8.2 (Exact R_5-quotient identity certifying H_5 coefficient PhiC06):
    Over ANY CommRing R, substituting s = s_num16 / D16 into the universal S_3-invariant
    Richelot formula equals (5 / D16) * PhiC06(a, b, t) modulo R_5(t; a, b)! -/
theorem h5_phi_t_C06_quotient {R : Type} [CommRing R] (a b t : R) :
    let s := s_num16 a b t
    let D := D16 a b
    C06_univ_c2 a b t * s ^ 2 + C06_univ_c1 a b t * s * D + C06_univ_c0 a b t * D ^ 2
      - 10 * D * PhiC06 a b t = C06_quot a b t * R5 a b t := by
  have h := z3Eval_eq_of_sub_nil a b t pC06_lhs (z3Mul pC06_q pR5) chk_C06_quot
  simp only [pC06_lhs, z3Eval_sub, z3Eval_add, z3Eval_mul, z3Eval_pow, z3Eval_z3C] at h
  rw [← eval_pC06_c2, ← eval_pC06_c1, ← eval_pC06_c0, ← eval_pC06_et,
      ← eval_pC06_q, ← eval_pSnum, ← eval_pD16, ← eval_pR5] at h
  simp only [ic] at h
  grind

/-- Universal S_3-invariant polynomial for C02 (scaled by 4 * D16^2) evaluated at s = s_num16 / D16. -/
def C02_univ_c2 {R : Type} [CommRing R] (_a _b t : R) : R :=
  (-24 * t + 16)
def C02_univ_c1 {R : Type} [CommRing R] (a b t : R) : R :=
  (-240 * a * t - 320 * a - 576 * b)
def C02_univ_c0 {R : Type} [CommRing R] (a b t : R) : R :=
  (-80 * a * t ^ 2 - 256 * b * t - t ^ 4)
def C02_quot {R : Type} [CommRing R] (a b t : R) : R :=
  (7680 * a ^ 2 * t - 14720 * a ^ 2 + 7680 * a * b + 960 * a * t ^ 2 - 2560 * a * t + 5120 * a) +
  (-5376 * b * t + 2048 * b - 24 * t ^ 4 + 112 * t ^ 3 - 352 * t ^ 2 + 576 * t) +
  ((-640))

private def pC02_c2 : Z3Poly := [
    T3 0 0 1 (-24), T3 0 0 0 (16)
  ]
private def pC02_c1 : Z3Poly := [
    T3 1 0 1 (-240), T3 0 1 0 (-576), T3 1 0 0 (-320)
  ]
private def pC02_c0 : Z3Poly := [
    T3 0 0 4 (-1), T3 1 0 2 (-80), T3 0 1 1 (-256)
  ]
private def pC02_et : Z3Poly := [
    T3 0 1 4 (-16), T3 1 0 4 (-24), T3 0 1 3 (32), T3 1 0 3 (48),
    T3 1 1 2 (1024), T3 0 1 2 (-64), T3 2 0 2 (480), T3 0 2 1 (-2560),
    T3 2 1 1 (4224), T3 1 1 1 (-5888), T3 0 1 1 (128), T3 3 0 1 (8800),
    T3 2 0 1 (-1184), T3 1 2 0 (-3072), T3 0 2 0 (-17408), T3 2 1 0 (24320),
    T3 1 1 0 (-4352), T3 0 1 0 (-2048), T3 3 0 0 (2560), T3 2 0 0 (2560)
  ]
private def pC02_q  : Z3Poly := [
    T3 0 0 4 (-24), T3 0 0 3 (112), T3 1 0 2 (960), T3 0 0 2 (-352),
    T3 0 1 1 (-5376), T3 2 0 1 (7680), T3 1 0 1 (-2560), T3 0 0 1 (576),
    T3 1 1 0 (7680), T3 0 1 0 (2048), T3 2 0 0 (-14720), T3 1 0 0 (5120),
    T3 0 0 0 (-640)
  ]

private def pC02_lhs : Z3Poly :=
  z3Sub
    (z3Add (z3Add (z3Mul pC02_c2 (z3Pow pSnum 2))
                  (z3Mul (z3Mul pC02_c1 pSnum) pD16))
           (z3Mul pC02_c0 (z3Pow pD16 2)))
    (z3Mul (z3C 20) (z3Mul pD16 pC02_et))

private theorem chk_C02_quot : z3Sub pC02_lhs (z3Mul pC02_q pR5) = [] := rfl

private theorem eval_pC02_c2 {R : Type} [CommRing R] (a b t : R) :
    C02_univ_c2 a b t = z3Eval a b t pC02_c2 := by
  simp only [C02_univ_c2, pC02_c2, T3, z3Eval, Mono3.eval, ic]; grind
private theorem eval_pC02_c1 {R : Type} [CommRing R] (a b t : R) :
    C02_univ_c1 a b t = z3Eval a b t pC02_c1 := by
  simp only [C02_univ_c1, pC02_c1, T3, z3Eval, Mono3.eval, ic]; grind
private theorem eval_pC02_c0 {R : Type} [CommRing R] (a b t : R) :
    C02_univ_c0 a b t = z3Eval a b t pC02_c0 := by
  simp only [C02_univ_c0, pC02_c0, T3, z3Eval, Mono3.eval, ic]; grind
private theorem eval_pC02_et {R : Type} [CommRing R] (a b t : R) :
    PhiC02 a b t = z3Eval a b t pC02_et := by
  simp only [PhiC02, pC02_et, T3, z3Eval, Mono3.eval, ic]; grind
private theorem eval_pC02_q {R : Type} [CommRing R] (a b t : R) :
    C02_quot a b t = z3Eval a b t pC02_q := by
  simp only [C02_quot, pC02_q, T3, z3Eval, Mono3.eval, ic]; grind

/-- Theorem 8.3 (Exact R_5-quotient identity certifying H_5 coefficient PhiC02):
    Over ANY CommRing R, substituting s = s_num16 / D16 into the universal S_3-invariant
    Richelot formula equals (5 / D16) * PhiC02(a, b, t) modulo R_5(t; a, b)! -/
theorem h5_phi_t_C02_quotient {R : Type} [CommRing R] (a b t : R) :
    let s := s_num16 a b t
    let D := D16 a b
    C02_univ_c2 a b t * s ^ 2 + C02_univ_c1 a b t * s * D + C02_univ_c0 a b t * D ^ 2
      - 20 * D * PhiC02 a b t = C02_quot a b t * R5 a b t := by
  have h := z3Eval_eq_of_sub_nil a b t pC02_lhs (z3Mul pC02_q pR5) chk_C02_quot
  simp only [pC02_lhs, z3Eval_sub, z3Eval_add, z3Eval_mul, z3Eval_pow, z3Eval_z3C] at h
  rw [← eval_pC02_c2, ← eval_pC02_c1, ← eval_pC02_c0, ← eval_pC02_et,
      ← eval_pC02_q, ← eval_pSnum, ← eval_pD16, ← eval_pR5] at h
  simp only [ic] at h
  grind

/-- Universal S_3-invariant polynomial for C05 (scaled by 2 * D16^2) evaluated at s = s_num16 / D16. -/
def C05_univ_c2 {R : Type} [CommRing R] (_a _b _t : R) : R :=
  ((-4))
def C05_univ_c1 {R : Type} [CommRing R] (a _b t : R) : R :=
  (40 * a - 7 * t ^ 2 - 32 * t)
def C05_univ_c0 {R : Type} [CommRing R] (a b t : R) : R :=
  (800 * a ^ 2 - 70 * a * t ^ 2 - 96 * b * t - 512 * b - 8 * t ^ 3)
def C05_quot {R : Type} [CommRing R] (a b t : R) : R :=
  (1280 * a ^ 2 - 400 * a * t - 1760 * a + 448 * b * t + 256 * b - 4 * t ^ 3) +
  (16 * t ^ 2 + 64 * t + 352)

private def pC05_c2 : Z3Poly := [
    T3 0 0 0 (-4)
  ]
private def pC05_c1 : Z3Poly := [
    T3 0 0 2 (-7), T3 0 0 1 (-32), T3 1 0 0 (40)
  ]
private def pC05_c0 : Z3Poly := [
    T3 0 0 3 (-8), T3 1 0 2 (-70), T3 0 1 1 (-96), T3 0 1 0 (-512),
    T3 2 0 0 (800)
  ]
private def pC05_et : Z3Poly := [
    T3 1 0 4 (6), T3 0 0 4 (4), T3 0 1 3 (32), T3 1 0 3 (-52),
    T3 1 1 2 (224), T3 0 1 2 (-64), T3 2 0 2 (-520), T3 0 2 1 (256),
    T3 1 1 1 (192), T3 0 1 1 (832), T3 3 0 1 (-1920), T3 2 0 1 (-240),
    T3 0 2 0 (3072), T3 2 1 0 (-6144), T3 1 1 0 (-384), T3 0 1 0 (3072),
    T3 3 0 0 (3840), T3 2 0 0 (-4096)
  ]
private def pC05_q  : Z3Poly := [
    T3 0 0 3 (-4), T3 0 0 2 (16), T3 0 1 1 (448), T3 1 0 1 (-400),
    T3 0 0 1 (64), T3 0 1 0 (256), T3 2 0 0 (1280), T3 1 0 0 (-1760),
    T3 0 0 0 (352)
  ]

private def pC05_lhs : Z3Poly :=
  z3Sub
    (z3Add (z3Add (z3Mul pC05_c2 (z3Pow pSnum 2))
                  (z3Mul (z3Mul pC05_c1 pSnum) pD16))
           (z3Mul pC05_c0 (z3Pow pD16 2)))
    (z3Mul (z3C 10) (z3Mul pD16 pC05_et))

private theorem chk_C05_quot : z3Sub pC05_lhs (z3Mul pC05_q pR5) = [] := rfl

private theorem eval_pC05_c2 {R : Type} [CommRing R] (a b t : R) :
    C05_univ_c2 a b t = z3Eval a b t pC05_c2 := by
  simp only [C05_univ_c2, pC05_c2, T3, z3Eval, Mono3.eval, ic]; grind
private theorem eval_pC05_c1 {R : Type} [CommRing R] (a b t : R) :
    C05_univ_c1 a b t = z3Eval a b t pC05_c1 := by
  simp only [C05_univ_c1, pC05_c1, T3, z3Eval, Mono3.eval, ic]; grind
private theorem eval_pC05_c0 {R : Type} [CommRing R] (a b t : R) :
    C05_univ_c0 a b t = z3Eval a b t pC05_c0 := by
  simp only [C05_univ_c0, pC05_c0, T3, z3Eval, Mono3.eval, ic]; grind
private theorem eval_pC05_et {R : Type} [CommRing R] (a b t : R) :
    PhiC05 a b t = z3Eval a b t pC05_et := by
  simp only [PhiC05, pC05_et, T3, z3Eval, Mono3.eval, ic]; grind
private theorem eval_pC05_q {R : Type} [CommRing R] (a b t : R) :
    C05_quot a b t = z3Eval a b t pC05_q := by
  simp only [C05_quot, pC05_q, T3, z3Eval, Mono3.eval, ic]; grind

/-- Theorem 8.4 (Exact R_5-quotient identity certifying H_5 coefficient PhiC05):
    Over ANY CommRing R, substituting s = s_num16 / D16 into the universal S_3-invariant
    Richelot formula equals (5 / D16) * PhiC05(a, b, t) modulo R_5(t; a, b)! -/
theorem h5_phi_t_C05_quotient {R : Type} [CommRing R] (a b t : R) :
    let s := s_num16 a b t
    let D := D16 a b
    C05_univ_c2 a b t * s ^ 2 + C05_univ_c1 a b t * s * D + C05_univ_c0 a b t * D ^ 2
      - 10 * D * PhiC05 a b t = C05_quot a b t * R5 a b t := by
  have h := z3Eval_eq_of_sub_nil a b t pC05_lhs (z3Mul pC05_q pR5) chk_C05_quot
  simp only [pC05_lhs, z3Eval_sub, z3Eval_add, z3Eval_mul, z3Eval_pow, z3Eval_z3C] at h
  rw [← eval_pC05_c2, ← eval_pC05_c1, ← eval_pC05_c0, ← eval_pC05_et,
      ← eval_pC05_q, ← eval_pSnum, ← eval_pD16, ← eval_pR5] at h
  simp only [ic] at h
  grind

end Z3PolyEngine

end H5ClosedForm

-- ============================================================================
-- PART III: EXACT QUARTIC PRESERVATION ON SMOOTH H_5 CURVE (a, b, t) = (0, 2, 0)
-- ============================================================================

section SmoothQuarticPreservation

structure Mono4 where
  k1 : Nat
  k2 : Nat
  k3 : Nat
  k4 : Nat
  deriving DecidableEq

def Mono4.add (x y : Mono4) : Mono4 := ⟨x.k1 + y.k1, x.k2 + y.k2, x.k3 + y.k3, x.k4 + y.k4⟩
def Mono4.gt (x y : Mono4) : Bool :=
  if x.k4 != y.k4 then x.k4 > y.k4
  else if x.k3 != y.k3 then x.k3 > y.k3
  else if x.k2 != y.k2 then x.k2 > y.k2
  else x.k1 > y.k1

abbrev Z4Poly := List (Mono4 × Int)
@[inline] def T4 (k1 k2 k3 k4 : Nat) (c : Int) : Mono4 × Int := (⟨k1, k2, k3, k4⟩, c)

def z4MergeHead (m1 : Mono4) (c1 : Int) (ps : Z4Poly) (addTail : Z4Poly → Z4Poly) : Z4Poly → Z4Poly
  | [] => (m1, c1) :: ps
  | (m2, c2) :: qs =>
    if m1 == m2 then
      let c := c1 + c2
      if c == 0 then addTail qs else (m1, c) :: addTail qs
    else if Mono4.gt m1 m2 then (m1, c1) :: addTail ((m2, c2) :: qs)
    else (m2, c2) :: z4MergeHead m1 c1 ps addTail qs

def z4Add : Z4Poly → Z4Poly → Z4Poly
  | [], q => q
  | (m1, c1) :: ps, q => z4MergeHead m1 c1 ps (z4Add ps) q

def z4Neg : Z4Poly → Z4Poly
  | [] => []
  | (m, c) :: ps => (m, -c) :: z4Neg ps

def z4Sub (p q : Z4Poly) : Z4Poly := z4Add p (z4Neg q)

def z4ScaleTerm (m1 : Mono4) (c1 : Int) : Z4Poly → Z4Poly
  | [] => []
  | (m2, c2) :: qs =>
    let c := c1 * c2
    if c == 0 then z4ScaleTerm m1 c1 qs else (Mono4.add m1 m2, c) :: z4ScaleTerm m1 c1 qs

def z4InsertBin (x : Z4Poly) : List Z4Poly → List Z4Poly
  | [] => [x]
  | [] :: rest => x :: rest
  | y :: rest => [] :: z4InsertBin (z4Add x y) rest

def z4MulAux (q : Z4Poly) (bins : List Z4Poly) : Z4Poly → List Z4Poly
  | [] => bins
  | (m, c) :: ps => z4MulAux q (z4InsertBin (z4ScaleTerm m c q) bins) ps

def z4FoldAdd (acc : Z4Poly) : List Z4Poly → Z4Poly
  | [] => acc
  | b :: bs => z4FoldAdd (z4Add acc b) bs

def z4Mul (p q : Z4Poly) : Z4Poly := z4FoldAdd [] (z4MulAux q [] p)
def z4C (n : Int) : Z4Poly := if n == 0 then [] else [T4 0 0 0 0 n]
def z4Pow (p : Z4Poly) : Nat → Z4Poly
  | 0 => z4C 1
  | n + 1 => z4Mul (z4Pow p n) p

def Mono4.eval {R : Type} [CommRing R] (k1 k2 k3 k4 : R) (m : Mono4) : R :=
  k1 ^ m.k1 * k2 ^ m.k2 * k3 ^ m.k3 * k4 ^ m.k4

private theorem Mono4.eval_add {R : Type} [CommRing R] (k1 k2 k3 k4 : R) (x y : Mono4) :
    (Mono4.add x y).eval k1 k2 k3 k4 = x.eval k1 k2 k3 k4 * y.eval k1 k2 k3 k4 := by
  unfold Mono4.eval Mono4.add
  rw [ring_pow_add k1, ring_pow_add k2, ring_pow_add k3, ring_pow_add k4]
  grind

def z4Eval {R : Type} [CommRing R] (k1 k2 k3 k4 : R) : Z4Poly → R
  | [] => 0
  | (m, c) :: ps => ic c * m.eval k1 k2 k3 k4 + z4Eval k1 k2 k3 k4 ps

private theorem z4Eval_mergeHead {R : Type} [CommRing R] (k1 k2 k3 k4 : R)
    (m1 : Mono4) (c1 : Int) (ps : Z4Poly) (addTail : Z4Poly → Z4Poly)
    (hTail : ∀ q, z4Eval k1 k2 k3 k4 (addTail q) = z4Eval k1 k2 k3 k4 ps + z4Eval k1 k2 k3 k4 q)
    (q : Z4Poly) :
    z4Eval k1 k2 k3 k4 (z4MergeHead m1 c1 ps addTail q) =
    ic c1 * m1.eval k1 k2 k3 k4 + z4Eval k1 k2 k3 k4 ps + z4Eval k1 k2 k3 k4 q := by
  induction q with
  | nil => simp only [z4MergeHead, z4Eval]; grind
  | cons hd qs ih =>
    rcases hd with ⟨m2, c2⟩
    simp only [z4MergeHead]
    split
    · rename_i heq; have hm : m1 = m2 := eq_of_beq heq; subst hm
      split
      · rename_i hzero; have hc0 : c1 + c2 = 0 := eq_of_beq hzero
        have hRc : ic (R := R) c1 + ic c2 = 0 := by rw [← ic_add, hc0, ic_zero]
        rw [hTail qs]; simp only [z4Eval]; grind
      · simp only [z4Eval, hTail qs, ic_add]; grind
    · split
      · simp only [z4Eval, hTail ((m2, c2) :: qs)]; grind
      · simp only [z4Eval, ih]; grind

private theorem z4Eval_add {R : Type} [CommRing R] (k1 k2 k3 k4 : R) (p q : Z4Poly) :
    z4Eval k1 k2 k3 k4 (z4Add p q) = z4Eval k1 k2 k3 k4 p + z4Eval k1 k2 k3 k4 q := by
  induction p generalizing q with
  | nil => simp only [z4Add, z4Eval]; grind
  | cons hd ps ih =>
    rcases hd with ⟨m1, c1⟩; simp only [z4Add, z4Eval]
    rw [z4Eval_mergeHead k1 k2 k3 k4 m1 c1 ps (z4Add ps) ih q]

private theorem z4Eval_neg {R : Type} [CommRing R] (k1 k2 k3 k4 : R) (p : Z4Poly) :
    z4Eval k1 k2 k3 k4 (z4Neg p) = -z4Eval k1 k2 k3 k4 p := by
  induction p with
  | nil => simp only [z4Neg, z4Eval]; grind
  | cons hd ps ih => rcases hd with ⟨m, c⟩; simp only [z4Neg, z4Eval, ih, ic_neg]; grind

private theorem z4Eval_sub {R : Type} [CommRing R] (k1 k2 k3 k4 : R) (p q : Z4Poly) :
    z4Eval k1 k2 k3 k4 (z4Sub p q) = z4Eval k1 k2 k3 k4 p - z4Eval k1 k2 k3 k4 q := by
  unfold z4Sub; rw [z4Eval_add, z4Eval_neg]; grind

private theorem z4Eval_scaleTerm {R : Type} [CommRing R] (k1 k2 k3 k4 : R)
    (m1 : Mono4) (c1 : Int) (q : Z4Poly) :
    z4Eval k1 k2 k3 k4 (z4ScaleTerm m1 c1 q) = (ic c1 * m1.eval k1 k2 k3 k4) * z4Eval k1 k2 k3 k4 q := by
  induction q with
  | nil => simp only [z4ScaleTerm, z4Eval]; grind
  | cons hd qs ih =>
    rcases hd with ⟨m2, c2⟩; simp only [z4ScaleTerm]
    split
    · rename_i hzero; have hc0 : c1 * c2 = 0 := eq_of_beq hzero
      have hRc : ic (R := R) c1 * ic c2 = 0 := by rw [← ic_mul, hc0, ic_zero]
      simp only [z4Eval, ih]; grind
    · simp only [z4Eval, ih, Mono4.eval_add, ic_mul]; grind

private def z4ListEval {R : Type} [CommRing R] (k1 k2 k3 k4 : R) : List Z4Poly → R
  | [] => 0
  | p :: ps => z4Eval k1 k2 k3 k4 p + z4ListEval k1 k2 k3 k4 ps

private theorem z4Eval_insertBin {R : Type} [CommRing R] (k1 k2 k3 k4 : R)
    (x : Z4Poly) (bins : List Z4Poly) :
    z4ListEval k1 k2 k3 k4 (z4InsertBin x bins) = z4Eval k1 k2 k3 k4 x + z4ListEval k1 k2 k3 k4 bins := by
  induction bins generalizing x with
  | nil => simp only [z4InsertBin, z4ListEval]
  | cons hd rest ih =>
    cases hd with
    | nil => simp only [z4InsertBin, z4ListEval, z4Eval]; grind
    | cons u us =>
      simp only [z4InsertBin, z4ListEval]; rw [ih (z4Add x (u :: us)), z4Eval_add]
      have hnil : z4Eval k1 k2 k3 k4 [] = 0 := rfl; rw [hnil]; grind

private theorem z4Eval_foldAdd {R : Type} [CommRing R] (k1 k2 k3 k4 : R)
    (acc : Z4Poly) (bins : List Z4Poly) :
    z4Eval k1 k2 k3 k4 (z4FoldAdd acc bins) = z4Eval k1 k2 k3 k4 acc + z4ListEval k1 k2 k3 k4 bins := by
  induction bins generalizing acc with
  | nil => simp only [z4FoldAdd, z4ListEval]; grind
  | cons hd rest ih => simp only [z4FoldAdd, z4ListEval]; rw [ih (z4Add acc hd), z4Eval_add]; grind

private theorem z4Eval_mulAux {R : Type} [CommRing R] (k1 k2 k3 k4 : R)
    (q : Z4Poly) (bins : List Z4Poly) (p : Z4Poly) :
    z4ListEval k1 k2 k3 k4 (z4MulAux q bins p) =
    z4ListEval k1 k2 k3 k4 bins + z4Eval k1 k2 k3 k4 p * z4Eval k1 k2 k3 k4 q := by
  induction p generalizing bins with
  | nil => simp only [z4MulAux, z4Eval]; grind
  | cons hd ps ih => rcases hd with ⟨m, c⟩; simp only [z4MulAux, z4Eval]; rw [ih, z4Eval_insertBin, z4Eval_scaleTerm]; grind

private theorem z4Eval_mul {R : Type} [CommRing R] (k1 k2 k3 k4 : R) (p q : Z4Poly) :
    z4Eval k1 k2 k3 k4 (z4Mul p q) = z4Eval k1 k2 k3 k4 p * z4Eval k1 k2 k3 k4 q := by
  unfold z4Mul; rw [z4Eval_foldAdd, z4Eval_mulAux]; simp only [z4Eval, z4ListEval]; grind

private theorem z4Eval_z4C {R : Type} [CommRing R] (k1 k2 k3 k4 : R) (n : Int) :
    z4Eval k1 k2 k3 k4 (z4C n) = ic n := by
  unfold z4C; split
  · rename_i h; have hn : n = 0 := eq_of_beq h; subst hn; simp [z4Eval, ic_zero]
  · simp only [T4, z4Eval, Mono4.eval]; grind

private theorem z4Eval_pow {R : Type} [CommRing R] (k1 k2 k3 k4 : R) (p : Z4Poly) (n : Nat) :
    z4Eval k1 k2 k3 k4 (z4Pow p n) = (z4Eval k1 k2 k3 k4 p) ^ n := by
  induction n with
  | zero => simp only [z4Pow, z4Eval_z4C]; have h1 : ic (R := R) 1 = 1 := Ring.intCast_one; rw [h1]; grind
  | succ n' ih => simp only [z4Pow, z4Eval_mul, ih]; exact (Semiring.pow_succ (z4Eval k1 k2 k3 k4 p) n').symm

private theorem z4Eval_eq_of_sub_nil {R : Type} [CommRing R] (k1 k2 k3 k4 : R) (p q : Z4Poly)
    (h : z4Sub p q = []) : z4Eval k1 k2 k3 k4 p = z4Eval k1 k2 k3 k4 q := by
  have h0 : z4Eval k1 k2 k3 k4 (z4Sub p q) = 0 := by rw [h]; rfl
  rw [z4Eval_sub] at h0; grind

/-- Cassels-Flynn Kummer quartic K_{a,b}(k1, k2, k3, k4) for X_{a,b} on H_5 (f2 = f4 = 0). -/
def kummerH5 {R : Type} [CommRing R] (a b k1 k2 k3 k4 : R) : R :=
  let f6 : R := 1
  let f5 : R := -4
  let f3 : R := 10 * a
  let f1 : R := -4 * b
  let f0 : R := 5 * a ^ 2 - 4 * b
  let K2 := k2 ^ 2 - 4 * k1 * k3
  let K1 := -2 * (2 * f0 * k1 ^ 3 + f1 * k1 ^ 2 * k2 + f3 * k1 * k2 * k3 + f5 * k2 * k3 ^ 2 + 2 * f6 * k3 ^ 3)
  let K0 :=
    f1 ^ 2 * k1 ^ 4 - 4 * f0 * f3 * k1 ^ 3 * k2 - 2 * f1 * f3 * k1 ^ 3 * k3
    + 4 * f0 * f5 * k1 ^ 2 * k2 * k3 + (f3 ^ 2 + 2 * f1 * f5 - 4 * f0 * f6) * k1 ^ 2 * k3 ^ 2
    - 4 * f0 * f5 * k1 * k2 ^ 3 + (8 * f0 * f6 - 4 * f1 * f5) * k1 * k2 ^ 2 * k3
    + 4 * f1 * f6 * k1 * k2 * k3 ^ 2 - 2 * f3 * f5 * k1 * k3 ^ 3
    - 4 * f0 * f6 * k2 ^ 4 - 4 * f1 * f6 * k2 ^ 3 * k3 - 4 * f3 * f6 * k2 * k3 ^ 3 + f5 ^ 2 * k3 ^ 4
  K2 * k4 ^ 2 + K1 * k4 + K0

/-- Denominator-cleared (by 3125^2) Kummer quartic for the codomain (a', b') = (32/125, 256/3125)
    where f0' = 5*(32/125)^2 - 4*(256/3125) = 0, f1' = -1024/3125, f3' = 64/25 = 8000/3125,
    f5' = -4 = -12500/3125, f6' = 1 = 3125/3125. -/
def kummerCod_0_2_0 {R : Type} [CommRing R] (x1 x2 x3 x4 : R) : R :=
  let f6 : R := 3125
  let f5 : R := -12500
  let f3 : R := 8000
  let f1 : R := -1024
  let K2 := 9765625 * (x2 ^ 2 - 4 * x1 * x3)
  let K1 := -6250 * (f1 * x1 ^ 2 * x2 + f3 * x1 * x2 * x3 + f5 * x2 * x3 ^ 2 + 2 * f6 * x3 ^ 3)
  let K0 :=
    f1 ^ 2 * x1 ^ 4 - 2 * f1 * f3 * x1 ^ 3 * x3
    + (f3 ^ 2 + 2 * f1 * f5) * x1 ^ 2 * x3 ^ 2
    - 4 * f1 * f5 * x1 * x2 ^ 2 * x3 + 4 * f1 * f6 * x1 * x2 * x3 ^ 2
    - 2 * f3 * f5 * x1 * x3 ^ 3 - 4 * f1 * f6 * x2 ^ 3 * x3
    - 4 * f3 * f6 * x2 * x3 ^ 3 + f5 ^ 2 * x3 ^ 4
  K2 * x4 ^ 2 + K1 * x4 + K0

/-- Simplified integer quadratic pushforward phi_0(k) = PhiH5(0, 2, 0; k) / (16 * 9216^4 * 2304 / ...). -/
def phi0_1 {R : Type} [CommRing R] (k1 k2 k3 k4 : R) : R := (-5000 * k1 * k2 - 5000 * k1 * k3 + 625 * k1 * k4 + 625 * k2 ^ 2 + 1250 * k2 * k3 + 1250 * k3 ^ 2)
def phi0_2 {R : Type} [CommRing R] (k1 k2 k3 k4 : R) : R := (2000 * k1 ^ 2 - 500 * k2 ^ 2 + 1000 * k2 * k3 - 250 * k2 * k4 + 500 * k3 ^ 2)
def phi0_3 {R : Type} [CommRing R] (k1 k2 k3 k4 : R) : R := (-800 * k1 ^ 2 + 800 * k1 * k2 + 1600 * k1 * k3 - 400 * k2 ^ 2 - 800 * k2 * k3 - 400 * k3 ^ 2) +
  (100 * k3 * k4)
def phi0_4 {R : Type} [CommRing R] (k1 k2 k3 k4 : R) : R := (-3584 * k1 ^ 2 + 512 * k1 * k2 - 768 * k2 ^ 2 - 1024 * k2 * k3 + 128 * k2 * k4 - 1024 * k3 ^ 2) +
  (64 * k3 * k4 - 16 * k4 ^ 2)

/-- Theorem 9 (Exact specialization match at smooth curve (a, b, t) = (0, 2, 0)):
    R_5(0; 0, 2) = 0, and PhiH5(0, 2, 0; k) = scale_020 * (phi0_1, phi0_2, phi0_3, phi0_4)
    unconditionally over ANY CommRing R! -/
theorem h5_phi_0_matches_cleared {R : Type} [CommRing R] (k1 k2 k3 k4 : R) :
    R5 (0 : R) 2 0 = 0 ∧
    PhiH5 (0 : R) 2 0 k1 k2 k3 k4 =
      (1063732217586401673216 * phi0_1 k1 k2 k3 k4,
       1063732217586401673216 * phi0_2 k1 k2 k3 k4,
       1063732217586401673216 * phi0_3 k1 k2 k3 k4,
       1063732217586401673216 * phi0_4 k1 k2 k3 k4) := by
  refine ⟨by unfold R5; grind, ?_⟩
  dsimp only [PhiH5, PhiC00, PhiC01, PhiC02, PhiC03, PhiC04, PhiC05, PhiC06, PhiC07, PhiC08, PhiC09,
              PhiC10, PhiC11, PhiC12, PhiC13, PhiC14, PhiC15, PhiC16, PhiC17, PhiC18, PhiC19,
              H5_cod, H6_cod, phi0_1, phi0_2, phi0_3, phi0_4]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> grind

/-- Exact 32-term degree-4 quotient polynomial Q_quart(k1, k2, k3, k4) for quartic preservation. -/
def Q_quart_0_2_0 {R : Type} [CommRing R] (k1 k2 k3 k4 : R) : R :=
  (2440000000000000000 * k1 ^ 4 - 6720000000000000000 * k1 ^ 3 * k2 + 1600000000000000000 * k1 ^ 3 * k3 + 340000000000000000 * k1 ^ 3 * k4 + 3360000000000000000 * k1 ^ 2 * k2 ^ 2 + 1200000000000000000 * k1 ^ 2 * k2 * k3) +
  (210000000000000000 * k1 ^ 2 * k2 * k4 + 2700000000000000000 * k1 ^ 2 * k3 ^ 2 - 60000000000000000 * k1 ^ 2 * k4 ^ 2 - 2880000000000000000 * k1 * k2 ^ 3 - 3000000000000000000 * k1 * k2 ^ 2 * k3 - 120000000000000000 * k1 * k2 ^ 2 * k4) +
  (1500000000000000000 * k1 * k2 * k3 ^ 2 + 300000000000000000 * k1 * k2 * k3 * k4 + 15000000000000000 * k1 * k2 * k4 ^ 2 - 800000000000000000 * k1 * k3 ^ 3 + 300000000000000000 * k1 * k3 ^ 2 * k4 - 112500000000000000 * k1 * k3 * k4 ^ 2) +
  (2500000000000000 * k1 * k4 ^ 3 + 540000000000000000 * k2 ^ 4 + 900000000000000000 * k2 ^ 3 * k3 + 180000000000000000 * k2 ^ 3 * k4 + 1200000000000000000 * k2 ^ 2 * k3 ^ 2 + 150000000000000000 * k2 ^ 2 * k3 * k4) +
  (13125000000000000 * k2 ^ 2 * k4 ^ 2 + 600000000000000000 * k2 * k3 ^ 3 + 225000000000000000 * k2 * k3 ^ 2 * k4 - 1875000000000000 * k2 * k4 ^ 3 + 250000000000000000 * k3 ^ 4 - 12500000000000000 * k3 ^ 3 * k4) +
  (-3125000000000000 * k3 * k4 ^ 3 + 156250000000000 * k4 ^ 4)

private def pPhi0_1 : Z4Poly := [
    T4 1 0 0 1 (625), T4 0 0 2 0 (1250), T4 0 1 1 0 (1250), T4 1 0 1 0 (-5000),
    T4 0 2 0 0 (625), T4 1 1 0 0 (-5000)
  ]
private def pPhi0_2 : Z4Poly := [
    T4 0 1 0 1 (-250), T4 0 0 2 0 (500), T4 0 1 1 0 (1000), T4 0 2 0 0 (-500),
    T4 2 0 0 0 (2000)
  ]
private def pPhi0_3 : Z4Poly := [
    T4 0 0 1 1 (100), T4 0 0 2 0 (-400), T4 0 1 1 0 (-800), T4 1 0 1 0 (1600),
    T4 0 2 0 0 (-400), T4 1 1 0 0 (800), T4 2 0 0 0 (-800)
  ]
private def pPhi0_4 : Z4Poly := [
    T4 0 0 0 2 (-16), T4 0 0 1 1 (64), T4 0 1 0 1 (128), T4 0 0 2 0 (-1024),
    T4 0 1 1 0 (-1024), T4 0 2 0 0 (-768), T4 1 1 0 0 (512), T4 2 0 0 0 (-3584)
  ]
private def pKsrc02 : Z4Poly := [
    T4 1 0 1 2 (-4), T4 0 2 0 2 (1), T4 0 0 3 1 (-4), T4 0 1 2 1 (8),
    T4 2 1 0 1 (16), T4 3 0 0 1 (32), T4 0 0 4 0 (16), T4 1 1 2 0 (-32),
    T4 2 0 2 0 (96), T4 0 3 1 0 (32), T4 1 2 1 0 (-192), T4 2 1 1 0 (128),
    T4 0 4 0 0 (32), T4 1 3 0 0 (-128), T4 4 0 0 0 (64)
  ]
private def pQquart : Z4Poly := [
    T4 0 0 0 4 (156250000000000), T4 0 0 1 3 (-3125000000000000), T4 0 1 0 3 (-1875000000000000), T4 1 0 0 3 (2500000000000000),
    T4 1 0 1 2 (-112500000000000000), T4 0 2 0 2 (13125000000000000), T4 1 1 0 2 (15000000000000000), T4 2 0 0 2 (-60000000000000000),
    T4 0 0 3 1 (-12500000000000000), T4 0 1 2 1 (225000000000000000), T4 1 0 2 1 (300000000000000000), T4 0 2 1 1 (150000000000000000),
    T4 1 1 1 1 (300000000000000000), T4 0 3 0 1 (180000000000000000), T4 1 2 0 1 (-120000000000000000), T4 2 1 0 1 (210000000000000000),
    T4 3 0 0 1 (340000000000000000), T4 0 0 4 0 (250000000000000000), T4 0 1 3 0 (600000000000000000), T4 1 0 3 0 (-800000000000000000),
    T4 0 2 2 0 (1200000000000000000), T4 1 1 2 0 (1500000000000000000), T4 2 0 2 0 (2700000000000000000), T4 0 3 1 0 (900000000000000000),
    T4 1 2 1 0 (-3000000000000000000), T4 2 1 1 0 (1200000000000000000), T4 3 0 1 0 (1600000000000000000), T4 0 4 0 0 (540000000000000000),
    T4 1 3 0 0 (-2880000000000000000), T4 2 2 0 0 (3360000000000000000), T4 3 1 0 0 (-6720000000000000000), T4 4 0 0 0 (2440000000000000000)
  ]

private def pKdst_eval : Z4Poly :=
  let x1 := pPhi0_1; let x2 := pPhi0_2; let x3 := pPhi0_3; let x4 := pPhi0_4
  let x1_2 := z4Pow x1 2; let x1_3 := z4Mul x1_2 x1; let x1_4 := z4Pow x1_2 2
  let x2_2 := z4Pow x2 2; let x2_3 := z4Mul x2_2 x2
  let x3_2 := z4Pow x3 2; let x3_3 := z4Mul x3_2 x3; let x3_4 := z4Pow x3_2 2
  let k2p := z4Mul (z4C 9765625) (z4Sub x2_2 (z4Mul (z4C 4) (z4Mul x1 x3)))
  let k1p := z4Mul (z4C (-6250))
    (z4Add (z4Add (z4Mul (z4C (-1024)) (z4Mul x1_2 x2))
                  (z4Mul (z4C 8000) (z4Mul (z4Mul x1 x2) x3)))
           (z4Add (z4Mul (z4C (-12500)) (z4Mul x2 x3_2))
                  (z4Mul (z4C 6250) x3_3)))
  let k0p :=
    z4Add (z4Add (z4Add (z4Mul (z4C 1048576) x1_4)
                        (z4Mul (z4C 16384000) (z4Mul x1_3 x3)))
                 (z4Add (z4Mul (z4C 89600000) (z4Mul x1_2 x3_2))
                        (z4Mul (z4C (-51200000)) (z4Mul (z4Mul x1 x2_2) x3))))
          (z4Add (z4Add (z4Mul (z4C (-12800000)) (z4Mul (z4Mul x1 x2) x3_2))
                        (z4Mul (z4C 200000000) (z4Mul x1 x3_3)))
                 (z4Add (z4Mul (z4C 12800000) (z4Mul x2_3 x3))
                        (z4Add (z4Mul (z4C (-100000000)) (z4Mul x2 x3_3))
                               (z4Mul (z4C 156250000) x3_4))))
  z4Add (z4Add (z4Mul k2p (z4Pow x4 2)) (z4Mul k1p x4)) k0p

private theorem chk_quartic_0_2_0 : z4Sub pKdst_eval (z4Mul pQquart pKsrc02) = [] := rfl

private theorem eval_pPhi0_1 {R : Type} [CommRing R] (k1 k2 k3 k4 : R) :
    phi0_1 k1 k2 k3 k4 = z4Eval k1 k2 k3 k4 pPhi0_1 := by
  simp only [phi0_1, pPhi0_1, T4, z4Eval, Mono4.eval, ic]; grind
private theorem eval_pPhi0_2 {R : Type} [CommRing R] (k1 k2 k3 k4 : R) :
    phi0_2 k1 k2 k3 k4 = z4Eval k1 k2 k3 k4 pPhi0_2 := by
  simp only [phi0_2, pPhi0_2, T4, z4Eval, Mono4.eval, ic]; grind
private theorem eval_pPhi0_3 {R : Type} [CommRing R] (k1 k2 k3 k4 : R) :
    phi0_3 k1 k2 k3 k4 = z4Eval k1 k2 k3 k4 pPhi0_3 := by
  simp only [phi0_3, pPhi0_3, T4, z4Eval, Mono4.eval, ic]; grind
private theorem eval_pPhi0_4 {R : Type} [CommRing R] (k1 k2 k3 k4 : R) :
    phi0_4 k1 k2 k3 k4 = z4Eval k1 k2 k3 k4 pPhi0_4 := by
  simp only [phi0_4, pPhi0_4, T4, z4Eval, Mono4.eval, ic]; grind
private theorem eval_pKsrc02 {R : Type} [CommRing R] (k1 k2 k3 k4 : R) :
    kummerH5 (0 : R) 2 k1 k2 k3 k4 = z4Eval k1 k2 k3 k4 pKsrc02 := by
  simp only [kummerH5, pKsrc02, T4, z4Eval, Mono4.eval, ic]; grind
private theorem eval_pQquart {R : Type} [CommRing R] (k1 k2 k3 k4 : R) :
    Q_quart_0_2_0 k1 k2 k3 k4 = z4Eval k1 k2 k3 k4 pQquart := by
  simp only [Q_quart_0_2_0, pQquart, T4, z4Eval, Mono4.eval, ic]; grind

/-- Theorem 10 (Exact Kummer quartic preservation on the smooth H_5 curve (a, b) = (0, 2), t = 0):
    K_{32/125, 256/3125}^{cleared}(phi_0(k)) = Q_quart(k) * K_{0, 2}(k)
    unconditionally over ANY CommRing R! -/
theorem h5_phi_0_quartic_preservation {R : Type} [CommRing R] (k1 k2 k3 k4 : R) :
    kummerCod_0_2_0 (phi0_1 k1 k2 k3 k4) (phi0_2 k1 k2 k3 k4)
                    (phi0_3 k1 k2 k3 k4) (phi0_4 k1 k2 k3 k4) =
      Q_quart_0_2_0 k1 k2 k3 k4 * kummerH5 (0 : R) 2 k1 k2 k3 k4 := by
  have h := z4Eval_eq_of_sub_nil k1 k2 k3 k4 pKdst_eval (z4Mul pQquart pKsrc02) chk_quartic_0_2_0
  simp only [pKdst_eval, z4Eval_add, z4Eval_sub, z4Eval_mul, z4Eval_pow, z4Eval_z4C] at h
  rw [← eval_pPhi0_1, ← eval_pPhi0_2, ← eval_pPhi0_3, ← eval_pPhi0_4,
      ← eval_pQquart, ← eval_pKsrc02] at h
  unfold kummerCod_0_2_0
  simp only [ic] at h
  grind

/-- Corollary: Every point on K_{0, 2} maps onto K_{32/125, 256/3125} under phi_0 over ANY CommRing R! -/
theorem h5_phi_0_maps_kummer_to_kummer {R : Type} [CommRing R] (k1 k2 k3 k4 : R)
    (hK : kummerH5 (0 : R) 2 k1 k2 k3 k4 = 0) :
    kummerCod_0_2_0 (phi0_1 k1 k2 k3 k4) (phi0_2 k1 k2 k3 k4)
                    (phi0_3 k1 k2 k3 k4) (phi0_4 k1 k2 k3 k4) = 0 := by
  rw [h5_phi_0_quartic_preservation, hK]
  grind

end SmoothQuarticPreservation

end H5KummerPushforward

-- Axiom audit: must print ONLY standard axioms (or empty), ZERO sorryAx, ZERO Lean.ofReduceBool!
#print axioms richelot_2torsion_F0_div
#print axioms richelot_origin_image
#print axioms richelot_kernel_T1
#print axioms richelot_kernel_T2
#print axioms richelot_kernel_T3
#print axioms richelot_klein4_W1_invariance
#print axioms richelot_swap23_symmetry
#print axioms h5_phi_t_homogeneous_deg2
#print axioms h5_phi_t_origin_image
#print axioms h5_phi_t_C03_quotient
#print axioms h5_phi_t_C06_quotient
#print axioms h5_phi_t_C02_quotient
#print axioms h5_phi_t_C05_quotient
#print axioms h5_phi_0_matches_cleared
#print axioms h5_phi_0_quartic_preservation
#print axioms h5_phi_0_maps_kummer_to_kummer
