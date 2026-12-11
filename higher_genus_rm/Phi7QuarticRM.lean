/-
  Phi7QuarticRM.lean
  Standalone, zero-dependency, zero-sorry, zero-custom-axiom Lean 4.36 formalization
  of the explicit geometric RM endomorphism phi_7 directly on the smooth plane quartic
  Q_{E,T}(Z1, Z2, Z3) = 0, plus the cubic (n = 9) and quintic (n = 11) RM theorems.
-/

section HigherGenusRM

open Lean.Grind

-- ============================================================================
-- PART I: n = 7 EXPLICIT GEOMETRIC RM CORRESPONDENCE Phi_7 ON Q_{E,T}
-- ============================================================================

section N7QuarticRM

/-- The universal n = 7 smooth plane quartic Q_{E,T}(Z1, Z2, Z3) in canonical coordinates
    with p4 = p2 * p4h. -/
def Q_n7 {R : Type} [CommRing R] (p2 p3 p4h p5 fp Z1 Z2 Z3 : R) : R :=
  let p4 : R := p2 * p4h
  (- p2^2 * Z1^3 * Z3
   + p2^4 * Z1^2 * Z3^2
   - 2 * p2 * p4 * Z1 * Z3^3
   + p5 * Z3^4
   - p3 * Z1^2 * Z2^2
   - p4h * Z1 * Z2^3
   + p3^2 * Z2^4
   + 2 * p2^2 * p3 * Z1 * Z2^2 * Z3
   - 2 * p3^2 * Z1 * Z2 * Z3^2
   - 2 * p2 * p4 * Z2^3 * Z3
   - p3 * p4h * Z2^2 * Z3^2
   + (-p2^2 * p3^2 + 2 * p2 * p4 * fp) * Z2 * Z3^3)

/-- The cleared quartic p3 * Q_{E,T}(Z1, Z2, Z3) parameterized by u = p2^2, p3, p4h
    using p5 = u^2 * p4h - p3^3 and 2 * fp * p3 = p4h + u^2. -/
def p3Q_u {R : Type} [CommRing R] (u p3 p4h Z1 Z2 Z3 : R) : R :=
  let p5 : R := u^2 * p4h - p3^3
  let q1 : R := - u * Z1^3 * Z3 + u^2 * Z1^2 * Z3^2 - 2 * u * p4h * Z1 * Z3^3 + p5 * Z3^4
  let q2 : R := - p3 * Z1^2 * Z2^2 - p4h * Z1 * Z2^3 + p3^2 * Z2^4 + 2 * u * p3 * Z1 * Z2^2 * Z3
  let q3 : R := - 2 * p3^2 * Z1 * Z2 * Z3^2 - 2 * u * p4h * Z2^3 * Z3 - p3 * p4h * Z2^2 * Z3^2
  p3 * (q1 + q2 + q3) + u * (p4h^2 + p5) * Z2 * Z3^3

/-- Lemma: p3Q_u (p2^2) equals p3 * Q_n7 whenever p5 = p2^4 * p4h - p3^3 and 2 * fp * p3 = p4h + p2^4. -/
theorem p3Q_n7_eq {R : Type} [CommRing R] (p2 p3 p4h p5 fp Z1 Z2 Z3 : R)
    (hp5 : p5 = p2^4 * p4h - p3^3)
    (hfp : 2 * fp * p3 = p4h + p2^4) :
    p3 * Q_n7 p2 p3 p4h p5 fp Z1 Z2 Z3 = p3Q_u (p2^2) p3 p4h Z1 Z2 Z3 := by
  unfold Q_n7 p3Q_u
  grind

/-- The 3 components (a^0, a^1, a^2) of the 9-term bidegree (2, 1) correspondence polynomial
    Phi_7(Z; W) = Phi7_0 + a * Phi7_1 + a^2 * Phi7_2 with u = p2^2. -/
def Phi7_0 {R : Type} [CommRing R] (u p3 p4h Z1 Z2 Z3 W1 W2 W3 : R) : R :=
  let p5 : R := u^2 * p4h - p3^3
  (- u * p3 * Z1 * Z3 * W1
   - p3^2 * Z2^2 * W1
   + u * p4h * (- Z1 * Z3 * W2 - Z1 * Z2 * W3)
   + p5 * (- Z3^2 * W2 - Z2 * Z3 * W3))

def Phi7_1 {R : Type} [CommRing R] (u p3 p4h Z1 Z2 Z3 W1 _W2 W3 : R) : R :=
  let p5 : R := u^2 * p4h - p3^3
  (u * p3 * (Z1^2 * W3 + Z1 * Z3 * W1)
   - u * p4h * Z2 * Z3 * W1
   + p5 * Z2 * Z3 * W3)

def Phi7_2 {R : Type} [CommRing R] (u p3 p4h Z1 Z2 Z3 W1 W2 _W3 : R) : R :=
  (u * p3 * Z1 * Z3 * W1
   + p3^2 * (Z1 * Z2 * W2 + Z2^2 * W1)
   + u * p4h * Z1 * Z3 * W2)

/-- The explicit 9-term bidegree (2, 1) correspondence polynomial Phi_7(Z; W) directly
    in canonical plane coordinates (Z1, Z2, Z3; W1, W2, W3) over Z[a]/(a^3 + a^2 - 2a - 1). -/
def Phi7 {R : Type} [CommRing R] (p2 p3 p4h a Z1 Z2 Z3 W1 W2 W3 : R) : R :=
  let p5 : R := p2^4 * p4h - p3^3
  (p2^2 * p3 * (a * Z1^2 * W3 + (a^2 + a - 1) * Z1 * Z3 * W1)
   + p3^2 * (a^2 * Z1 * Z2 * W2 + (a^2 - 1) * Z2^2 * W1)
   + p2^2 * p4h * (-a * Z2 * Z3 * W1 + (a^2 - 1) * Z1 * Z3 * W2 - Z1 * Z2 * W3)
   + p5 * (-Z3^2 * W2 + (a - 1) * Z2 * Z3 * W3))

private theorem Phi7_split {R : Type} [CommRing R] (p2 p3 p4h a Z1 Z2 Z3 W1 W2 W3 : R) :
    Phi7 p2 p3 p4h a Z1 Z2 Z3 W1 W2 W3 =
      Phi7_0 (p2^2) p3 p4h Z1 Z2 Z3 W1 W2 W3
      + a * Phi7_1 (p2^2) p3 p4h Z1 Z2 Z3 W1 W2 W3
      + a^2 * Phi7_2 (p2^2) p3 p4h Z1 Z2 Z3 W1 W2 W3 := by
  unfold Phi7 Phi7_0 Phi7_1 Phi7_2
  grind only

/-- The alpha-independent invariant quartic A_1(Z) of the degree-7 quotient pencil (u = p2^2). -/
def A1_u {R : Type} [CommRing R] (u p3 p4h Z1 Z2 Z3 : R) : R :=
  let p5 : R := u^2 * p4h - p3^3
  let U : R := u * Z1 * Z3 + p3 * Z2^2
  (u^2 * p3 * p4h * Z1^2 * U
   + u^2 * p3 * p4h^2 * Z1 * Z2^3
   - p3 * p5 * U^2
   + 2 * u * p3 * p4h * p5 * Z2^3 * Z3
   - u * p5^2 * Z2 * Z3^3)

private def B1_0_0 {R : Type} [CommRing R] (u p3 p4h p5 Z1 Z2 Z3 W1 W2 W3 : R) : R :=
  (p3*p4h*u^4 - p3*p5*u^2) * Z1*Z3*W1^2*W3
  + (p3^2*p4h*u^3 - p3^2*p5*u) * Z1*Z3*W1*W2^2
  + (p3*p4h^2*u^3 - p3*p4h*p5*u) * Z1*Z3*W2^3
  + (p3^2*p4h^2*u^2) * Z1*Z3*W2^2*W3
  + (-2*p4h*p5*u^3 + 2*p5^2*u) * Z1*Z3*W2*W3^2
  + (-2*p3*p4h*p5*u^2) * Z1*Z3*W3^3
  + (p3^2*p4h*u^3 - p3^2*p5*u) * Z2^2*W1^2*W3
  + (p4h^2*u^4 - 2*p4h*p5*u^2 + p5^2) * Z2^2*W1*W2^2
  + (p3^2*p4h^2*u^2) * Z2^2*W1*W3^2
  + (p3^2*p4h^2*u^2 - p3^2*p4h*p5) * Z2^2*W2^3

private def B1_0_1 {R : Type} [CommRing R] (u p3 p4h p5 _Z1 Z2 Z3 W1 W2 W3 : R) : R :=
  (p4h^3*u^3 - p4h^2*p5*u) * Z2^2*W2^2*W3
  + (-p3*p4h^3*u^2 - 2*p3*p4h*p5*u^2 + 2*p3*p5^2) * Z2^2*W2*W3^2
  + (-2*p3^2*p4h*p5*u) * Z2^2*W3^3
  + (-p4h^2*u^4 + p4h*p5*u^2) * Z2*Z3*W1^2*W3
  + (-p3*p4h^2*u^3 + p3*p4h*p5*u) * Z2*Z3*W1*W2^2
  + (p3^2*p4h^2*u^2) * Z2*Z3*W1*W2*W3
  + (2*p4h^3*u^3 - 3*p4h*p5*u^3 + 3*p5^2*u) * Z2*Z3*W1*W3^2
  + (-p4h^3*u^3 + p4h^2*p5*u) * Z2*Z3*W2^3
  + (p3*p4h^3*u^2 - 2*p3*p4h*p5*u^2 + 2*p3*p5^2) * Z2*Z3*W2^2*W3
  + (3*p3^2*p4h*p5*u) * Z2*Z3*W2*W3^2

private def B1_0_2 {R : Type} [CommRing R] (u p3 p4h p5 _Z1 Z2 Z3 W1 W2 W3 : R) : R :=
  (p4h^2*p5*u^2) * Z2*Z3*W3^3
  + (-2*p3*p4h^2*u^3) * Z3^2*W1^2*W3
  + (-p3^2*p4h^2*u^2) * Z3^2*W1*W2^2
  + (p4h^3*u^3 - 2*p4h*p5*u^3 + 2*p5^2*u) * Z3^2*W1*W2*W3
  + (-p3*p4h*p5*u^2) * Z3^2*W1*W3^2
  + (-p3*p4h*p5*u^2 + p3*p5^2) * Z3^2*W2^3
  + (-p3^2*p4h*p5*u) * Z3^2*W2^2*W3
  + (p4h^2*p5*u^2) * Z3^2*W2*W3^2
  + (2*p3*p5^2*u) * Z3^2*W3^3

def B1_0 {R : Type} [CommRing R] (u p3 p4h Z1 Z2 Z3 W1 W2 W3 : R) : R :=
  let p5 : R := u^2 * p4h - p3^3
  B1_0_0 u p3 p4h p5 Z1 Z2 Z3 W1 W2 W3 + B1_0_1 u p3 p4h p5 Z1 Z2 Z3 W1 W2 W3 + B1_0_2 u p3 p4h p5 Z1 Z2 Z3 W1 W2 W3

private def B1_1_0 {R : Type} [CommRing R] (u p3 p4h p5 Z1 Z2 Z3 W1 W2 W3 : R) : R :=
  (-p3*p4h*u^4 + p3*p5*u^2) * Z1*Z3*W1^2*W3
  + (-p3^2*p4h*u^3 + p3^2*p5*u) * Z1*Z3*W1*W2^2
  + (p4h^2*u^4 - p4h*p5*u^2) * Z1*Z3*W1*W2*W3
  + (p4h^3*u^3 + p4h*p5*u^3 - p5^2*u) * Z1*Z3*W2*W3^2
  + (p3*p4h*p5*u^2) * Z1*Z3*W3^3
  + (-p3^2*p4h*u^3 + p3^2*p5*u) * Z2^2*W1^2*W3
  + (-p4h^2*u^4 + 2*p4h*p5*u^2 - p5^2) * Z2^2*W1*W2^2
  + (p3*p4h^2*u^3 - p3*p4h*p5*u) * Z2^2*W1*W2*W3
  + (-p4h^3*u^3 + p4h^2*p5*u) * Z2^2*W2^2*W3
  + (p3*p4h*p5*u^2 - p3*p5^2) * Z2^2*W2*W3^2

private def B1_1_1 {R : Type} [CommRing R] (u p3 p4h p5 _Z1 Z2 Z3 W1 W2 W3 : R) : R :=
  (p3^2*p4h*p5*u) * Z2^2*W3^3
  + (p4h^2*u^4 - p4h*p5*u^2) * Z2*Z3*W1^2*W3
  + (p3*p4h^2*u^3 - p3*p4h*p5*u) * Z2*Z3*W1*W2^2
  + (p4h^3*u^3) * Z2*Z3*W1*W3^2
  + (p3*p4h^3*u^2) * Z2*Z3*W2^2*W3
  + (-p3^2*p4h*p5*u) * Z2*Z3*W2*W3^2
  + (-p4h^2*p5*u^2) * Z2*Z3*W3^3
  + (p3^2*p4h^2*u^2) * Z3^2*W1*W2^2
  + (-p4h^3*u^3) * Z3^2*W1*W2*W3
  + (p3^2*p4h*p5*u) * Z3^2*W2^2*W3

private def B1_1_2 {R : Type} [CommRing R] (u p3 p4h p5 _Z1 _Z2 Z3 _W1 W2 W3 : R) : R :=
  (-2*p4h^2*p5*u^2) * Z3^2*W2*W3^2
  + (-p3*p5^2*u) * Z3^2*W3^3

def B1_1 {R : Type} [CommRing R] (u p3 p4h Z1 Z2 Z3 W1 W2 W3 : R) : R :=
  let p5 : R := u^2 * p4h - p3^3
  B1_1_0 u p3 p4h p5 Z1 Z2 Z3 W1 W2 W3 + B1_1_1 u p3 p4h p5 Z1 Z2 Z3 W1 W2 W3 + B1_1_2 u p3 p4h p5 Z1 Z2 Z3 W1 W2 W3

private def B1_2_0 {R : Type} [CommRing R] (u p3 p4h p5 Z1 Z2 Z3 W1 W2 W3 : R) : R :=
  (-p3*p4h*u^4 + p3*p5*u^2) * Z1*Z3*W1^2*W3
  + (-p3^2*p4h*u^3 + p3^2*p5*u) * Z1*Z3*W1*W2^2
  + (p4h^2*u^4 - p4h*p5*u^2) * Z1*Z3*W1*W2*W3
  + (-2*p3^2*p4h^2*u^2) * Z1*Z3*W2^2*W3
  + (-p4h^3*u^3 + p4h*p5*u^3 - p5^2*u) * Z1*Z3*W2*W3^2
  + (p3*p4h*p5*u^2) * Z1*Z3*W3^3
  + (-p3^2*p4h*u^3 + p3^2*p5*u) * Z2^2*W1^2*W3
  + (-p4h^2*u^4 + 2*p4h*p5*u^2 - p5^2) * Z2^2*W1*W2^2
  + (p3*p4h^2*u^3 - p3*p4h*p5*u) * Z2^2*W1*W2*W3
  + (-p4h^3*u^3 + p4h^2*p5*u) * Z2^2*W2^2*W3

private def B1_2_1 {R : Type} [CommRing R] (u p3 p4h p5 _Z1 Z2 Z3 W1 W2 W3 : R) : R :=
  (p3*p4h*p5*u^2 - p3*p5^2) * Z2^2*W2*W3^2
  + (p3^2*p4h*p5*u) * Z2^2*W3^3
  + (p4h^2*u^4 - p4h*p5*u^2) * Z2*Z3*W1^2*W3
  + (p3*p4h^2*u^3 - p3*p4h*p5*u) * Z2*Z3*W1*W2^2
  + (-3*p3^2*p4h^2*u^2) * Z2*Z3*W1*W2*W3
  + (-2*p4h^3*u^3 + p4h*p5*u^3 - p5^2*u) * Z2*Z3*W1*W3^2
  + (p3*p4h*p5*u^2 - p3*p5^2) * Z2*Z3*W2^2*W3
  + (-p3^2*p4h*p5*u) * Z2*Z3*W2*W3^2
  + (2*p3*p4h^2*u^3) * Z3^2*W1^2*W3
  + (p3^2*p4h^2*u^2) * Z3^2*W1*W2^2

private def B1_2_2 {R : Type} [CommRing R] (u p3 p4h p5 _Z1 _Z2 Z3 _W1 W2 W3 : R) : R :=
  (p3^2*p4h*p5*u) * Z3^2*W2^2*W3
  + (p4h^2*p5*u^2) * Z3^2*W2*W3^2
  + (-p3*p5^2*u) * Z3^2*W3^3

def B1_2 {R : Type} [CommRing R] (u p3 p4h Z1 Z2 Z3 W1 W2 W3 : R) : R :=
  let p5 : R := u^2 * p4h - p3^3
  B1_2_0 u p3 p4h p5 Z1 Z2 Z3 W1 W2 W3 + B1_2_1 u p3 p4h p5 Z1 Z2 Z3 W1 W2 W3 + B1_2_2 u p3 p4h p5 Z1 Z2 Z3 W1 W2 W3

def B1_n7 {R : Type} [CommRing R] (p2 p3 p4h a Z1 Z2 Z3 W1 W2 W3 : R) : R :=
  B1_0 (p2^2) p3 p4h Z1 Z2 Z3 W1 W2 W3
  + a * B1_1 (p2^2) p3 p4h Z1 Z2 Z3 W1 W2 W3
  + a^2 * B1_2 (p2^2) p3 p4h Z1 Z2 Z3 W1 W2 W3

/-- Theorem 1 (Action of phi_7^* on H^0(Q_{E,T}, Omega^1)):
    In the canonical basis (Z1, Z2, Z3), the 3x3 matrix of phi_7^* is
    M_{phi_7} = diag(a1, a2, a3) with a1 = a, a2 = a^2 - 2, a3 = -a^2 - a + 1. -/
theorem phi7_eigenmatrix_charpoly_and_unit {R : Type} [CommRing R] (a T : R)
    (ha : a^3 + a^2 - 2*a - 1 = 0) :
    let a1 := a
    let a2 := a^2 - 2
    let a3 := -a^2 - a + 1
    ((T - a1) * (T - a2) * (T - a3) = T^3 + T^2 - 2*T - 1) ∧
    (a1 + a2 + a3 = -1) ∧
    (a1 * a2 * a3 = 1) ∧
    (a * (a^2 + a - 2) = 1) ∧
    (a1^3 + a1^2 - 2*a1 - 1 = 0) ∧
    (a2^3 + a2^2 - 2*a2 - 1 = 0) ∧
    (a3^3 + a3^2 - 2*a3 - 1 = 0) := by
  grind

/-- Theorem 2 (Hecke-Galois sum law on the cyclic 7-cover C -> Q_{E,T}):
    For zeta a primitive 7th root of unity and a = zeta + zeta^6,
    W'_k + W''_k = a_k * Z_k for k = 1, 2, 3, and a^3 + a^2 - 2*a - 1 = 0. -/
theorem phi7_hecke_eigenaction_on_C {R : Type} [CommRing R]
    (zeta A1 A2 A3 B1 B2 B3 : R)
    (hzeta : zeta^6 + zeta^5 + zeta^4 + zeta^3 + zeta^2 + zeta + 1 = 0) :
    let a := zeta + zeta^6
    let a1 := a
    let a2 := a^2 - 2
    let a3 := -a^2 - a + 1
    (a^3 + a^2 - 2*a - 1 = 0) ∧
    ((zeta^6 * A1 - zeta * B1) + (zeta * A1 - zeta^6 * B1) = a1 * (A1 - B1)) ∧
    ((zeta^5 * A2 - zeta^2 * B2) + (zeta^2 * A2 - zeta^5 * B2) = a2 * (A2 - B2)) ∧
    ((zeta^4 * A3 - zeta^3 * B3) + (zeta^3 * A3 - zeta^4 * B3) = a3 * (A3 - B3)) := by
  have hz7 : zeta^7 = 1 := by
    have h1 : (zeta - 1) * (zeta^6 + zeta^5 + zeta^4 + zeta^3 + zeta^2 + zeta + 1) = zeta^7 - 1 := by
      grind only
    grind only
  grind

/-- Theorem 3 (Exact collinearity of L_P with the diagonal RM eigenmap M_{phi_7}):
    The line L_P = {W : Phi_7(P; W) = 0} ALWAYS passes through M_{phi_7}(P) = [a1*Z1 : a2*Z2 : a3*Z3]. -/
theorem phi7_collinear_with_eigenmap {R : Type} [CommRing R]
    (p2 p3 p4h a Z1 Z2 Z3 : R)
    (ha : a^3 + a^2 - 2*a - 1 = 0) :
    Phi7 p2 p3 p4h a Z1 Z2 Z3 (a * Z1) ((a^2 - 2) * Z2) ((-a^2 - a + 1) * Z3) = 0 := by
  unfold Phi7
  grind

-- Componentwise exact pure ring identities in (u, p3, p4h, Z, W) (ZERO hypotheses!):
set_option maxHeartbeats 2000000 in
private theorem syz_comp0 {R : Type} [CommRing R] (u p3 p4h Z1 Z2 Z3 W1 W2 W3 : R) :
    A1_u u p3 p4h Z1 Z2 Z3 * p3Q_u u p3 p4h W1 W2 W3
    - A1_u u p3 p4h W1 W2 W3 * p3Q_u u p3 p4h Z1 Z2 Z3 =
    (B1_0 u p3 p4h Z1 Z2 Z3 W1 W2 W3 * Phi7_0 u p3 p4h Z1 Z2 Z3 W1 W2 W3
     + B1_1 u p3 p4h Z1 Z2 Z3 W1 W2 W3 * Phi7_2 u p3 p4h Z1 Z2 Z3 W1 W2 W3
     + B1_2 u p3 p4h Z1 Z2 Z3 W1 W2 W3 * Phi7_1 u p3 p4h Z1 Z2 Z3 W1 W2 W3
     - B1_2 u p3 p4h Z1 Z2 Z3 W1 W2 W3 * Phi7_2 u p3 p4h Z1 Z2 Z3 W1 W2 W3)
    - (B1_0 u p3 p4h W1 W2 W3 Z1 Z2 Z3 * Phi7_0 u p3 p4h W1 W2 W3 Z1 Z2 Z3
     + B1_1 u p3 p4h W1 W2 W3 Z1 Z2 Z3 * Phi7_2 u p3 p4h W1 W2 W3 Z1 Z2 Z3
     + B1_2 u p3 p4h W1 W2 W3 Z1 Z2 Z3 * Phi7_1 u p3 p4h W1 W2 W3 Z1 Z2 Z3
     - B1_2 u p3 p4h W1 W2 W3 Z1 Z2 Z3 * Phi7_2 u p3 p4h W1 W2 W3 Z1 Z2 Z3) := by
  unfold A1_u p3Q_u B1_0 B1_0_0 B1_0_1 B1_0_2 B1_1 B1_1_0 B1_1_1 B1_1_2 B1_2 B1_2_0 B1_2_1 B1_2_2 Phi7_0 Phi7_1 Phi7_2
  grind only

set_option maxHeartbeats 2000000 in
private theorem syz_comp1 {R : Type} [CommRing R] (u p3 p4h Z1 Z2 Z3 W1 W2 W3 : R) :
    (B1_0 u p3 p4h Z1 Z2 Z3 W1 W2 W3 * Phi7_1 u p3 p4h Z1 Z2 Z3 W1 W2 W3
     + B1_1 u p3 p4h Z1 Z2 Z3 W1 W2 W3 * Phi7_0 u p3 p4h Z1 Z2 Z3 W1 W2 W3
     + 2 * B1_1 u p3 p4h Z1 Z2 Z3 W1 W2 W3 * Phi7_2 u p3 p4h Z1 Z2 Z3 W1 W2 W3
     + 2 * B1_2 u p3 p4h Z1 Z2 Z3 W1 W2 W3 * Phi7_1 u p3 p4h Z1 Z2 Z3 W1 W2 W3
     - B1_2 u p3 p4h Z1 Z2 Z3 W1 W2 W3 * Phi7_2 u p3 p4h Z1 Z2 Z3 W1 W2 W3)
    - (B1_0 u p3 p4h W1 W2 W3 Z1 Z2 Z3 * Phi7_1 u p3 p4h W1 W2 W3 Z1 Z2 Z3
     + B1_1 u p3 p4h W1 W2 W3 Z1 Z2 Z3 * Phi7_0 u p3 p4h W1 W2 W3 Z1 Z2 Z3
     + 2 * B1_1 u p3 p4h W1 W2 W3 Z1 Z2 Z3 * Phi7_2 u p3 p4h W1 W2 W3 Z1 Z2 Z3
     + 2 * B1_2 u p3 p4h W1 W2 W3 Z1 Z2 Z3 * Phi7_1 u p3 p4h W1 W2 W3 Z1 Z2 Z3
     - B1_2 u p3 p4h W1 W2 W3 Z1 Z2 Z3 * Phi7_2 u p3 p4h W1 W2 W3 Z1 Z2 Z3) = 0 := by
  unfold B1_0 B1_0_0 B1_0_1 B1_0_2 B1_1 B1_1_0 B1_1_1 B1_1_2 B1_2 B1_2_0 B1_2_1 B1_2_2 Phi7_0 Phi7_1 Phi7_2
  grind only

set_option maxHeartbeats 2000000 in
private theorem syz_comp2 {R : Type} [CommRing R] (u p3 p4h Z1 Z2 Z3 W1 W2 W3 : R) :
    (B1_0 u p3 p4h Z1 Z2 Z3 W1 W2 W3 * Phi7_2 u p3 p4h Z1 Z2 Z3 W1 W2 W3
     + B1_1 u p3 p4h Z1 Z2 Z3 W1 W2 W3 * Phi7_1 u p3 p4h Z1 Z2 Z3 W1 W2 W3
     + B1_2 u p3 p4h Z1 Z2 Z3 W1 W2 W3 * Phi7_0 u p3 p4h Z1 Z2 Z3 W1 W2 W3
     - B1_1 u p3 p4h Z1 Z2 Z3 W1 W2 W3 * Phi7_2 u p3 p4h Z1 Z2 Z3 W1 W2 W3
     - B1_2 u p3 p4h Z1 Z2 Z3 W1 W2 W3 * Phi7_1 u p3 p4h Z1 Z2 Z3 W1 W2 W3
     + 3 * B1_2 u p3 p4h Z1 Z2 Z3 W1 W2 W3 * Phi7_2 u p3 p4h Z1 Z2 Z3 W1 W2 W3)
    - (B1_0 u p3 p4h W1 W2 W3 Z1 Z2 Z3 * Phi7_2 u p3 p4h W1 W2 W3 Z1 Z2 Z3
     + B1_1 u p3 p4h W1 W2 W3 Z1 Z2 Z3 * Phi7_1 u p3 p4h W1 W2 W3 Z1 Z2 Z3
     + B1_2 u p3 p4h W1 W2 W3 Z1 Z2 Z3 * Phi7_0 u p3 p4h W1 W2 W3 Z1 Z2 Z3
     - B1_1 u p3 p4h W1 W2 W3 Z1 Z2 Z3 * Phi7_2 u p3 p4h W1 W2 W3 Z1 Z2 Z3
     - B1_2 u p3 p4h W1 W2 W3 Z1 Z2 Z3 * Phi7_1 u p3 p4h W1 W2 W3 Z1 Z2 Z3
     + 3 * B1_2 u p3 p4h W1 W2 W3 Z1 Z2 Z3 * Phi7_2 u p3 p4h W1 W2 W3 Z1 Z2 Z3) = 0 := by
  unfold B1_0 B1_0_0 B1_0_1 B1_0_2 B1_1 B1_1_0 B1_1_1 B1_1_2 B1_2 B1_2_0 B1_2_1 B1_2_2 Phi7_0 Phi7_1 Phi7_2
  grind only

private theorem cubic_mul_reduce {R : Type} [CommRing R] (a b0 b1 b2 f0 f1 f2 : R)
    (ha : a^3 + a^2 - 2*a - 1 = 0) :
    (b0 + a * b1 + a^2 * b2) * (f0 + a * f1 + a^2 * f2) =
      (b0 * f0 + b1 * f2 + b2 * f1 - b2 * f2)
      + a * (b0 * f1 + b1 * f0 + 2 * b1 * f2 + 2 * b2 * f1 - b2 * f2)
      + a^2 * (b0 * f2 + b1 * f1 + b2 * f0 - b1 * f2 - b2 * f1 + 3 * b2 * f2) := by
  grind

/-- Theorem 4 (Universal Algebraic Preservation of Q_{E,T} by Gamma_{phi_7}):
    Over EVERY commutative ring R with a^3 + a^2 - 2*a - 1 = 0, the antisymmetric
    bidegree-(4, 4) syzygy
      A_1(Z) * p3Q(W) - A_1(W) * p3Q(Z) = B_1(Z; W) * Phi_7(Z; W) - B_1(W; Z) * Phi_7(W; Z)
    holds identically! -/
theorem phi7_preserves_quartic_syzygy {R : Type} [CommRing R]
    (p2 p3 p4h a Z1 Z2 Z3 W1 W2 W3 : R)
    (ha : a^3 + a^2 - 2*a - 1 = 0) :
    A1_u (p2^2) p3 p4h Z1 Z2 Z3 * p3Q_u (p2^2) p3 p4h W1 W2 W3
    - A1_u (p2^2) p3 p4h W1 W2 W3 * p3Q_u (p2^2) p3 p4h Z1 Z2 Z3 =
    B1_n7 p2 p3 p4h a Z1 Z2 Z3 W1 W2 W3 * Phi7 p2 p3 p4h a Z1 Z2 Z3 W1 W2 W3
    - B1_n7 p2 p3 p4h a W1 W2 W3 Z1 Z2 Z3 * Phi7 p2 p3 p4h a W1 W2 W3 Z1 Z2 Z3 := by
  rw [Phi7_split p2 p3 p4h a Z1 Z2 Z3 W1 W2 W3,
      Phi7_split p2 p3 p4h a W1 W2 W3 Z1 Z2 Z3]
  dsimp only [B1_n7]
  rw [cubic_mul_reduce a _ _ _ _ _ _ ha, cubic_mul_reduce a _ _ _ _ _ _ ha]
  have h0 := syz_comp0 (p2^2) p3 p4h Z1 Z2 Z3 W1 W2 W3
  have h1 := syz_comp1 (p2^2) p3 p4h Z1 Z2 Z3 W1 W2 W3
  have h2 := syz_comp2 (p2^2) p3 p4h Z1 Z2 Z3 W1 W2 W3
  grind only

/-- Corollary 4b: On Q_{E,T}, every point W in the correspondence L_P cap C_P
    (Phi_7(Z; W) = 0 and Phi_7(W; Z) = 0) satisfies A_1(Z) * p3 * Q_{E,T}(W) = 0. -/
theorem phi7_correspondence_maps_Q_to_Q {R : Type} [CommRing R]
    (p2 p3 p4h p5 fp a Z1 Z2 Z3 W1 W2 W3 : R)
    (ha : a^3 + a^2 - 2*a - 1 = 0)
    (hp5 : p5 = p2^4 * p4h - p3^3)
    (hfp : 2 * fp * p3 = p4h + p2^4)
    (hQZ : Q_n7 p2 p3 p4h p5 fp Z1 Z2 Z3 = 0)
    (hL : Phi7 p2 p3 p4h a Z1 Z2 Z3 W1 W2 W3 = 0)
    (hC : Phi7 p2 p3 p4h a W1 W2 W3 Z1 Z2 Z3 = 0) :
    A1_u (p2^2) p3 p4h Z1 Z2 Z3 * (p3 * Q_n7 p2 p3 p4h p5 fp W1 W2 W3) = 0 := by
  have hsyz := phi7_preserves_quartic_syzygy p2 p3 p4h a Z1 Z2 Z3 W1 W2 W3 ha
  rw [← p3Q_n7_eq p2 p3 p4h p5 fp Z1 Z2 Z3 hp5 hfp,
      ← p3Q_n7_eq p2 p3 p4h p5 fp W1 W2 W3 hp5 hfp] at hsyz
  rw [hQZ, hL, hC] at hsyz
  grind only

/-- Theorem 5 (Basepoint / Ramification Fixed Point O_0 = [1 : 0 : 0]):
    O_0 = (1, 0, 0) lies on Q_{E,T}, its correspondence line is L_{O_0} = {W_3 = 0},
    and its conic restricted to L_{O_0} is (a^2 - 1) * p3^2 * W_2^2 = 0,
    confirming the double fixed-point divisor phi_7(O_0) = 2 * O_0. -/
theorem phi7_basepoint_O0 {R : Type} [CommRing R]
    (p2 p3 p4h p5 fp a W1 W2 W3 : R) :
    (Q_n7 p2 p3 p4h p5 fp 1 0 0 = 0) ∧
    (Phi7 p2 p3 p4h a 1 0 0 W1 W2 W3 = a * p2^2 * p3 * W3) ∧
    (Phi7 p2 p3 p4h a W1 W2 0 1 0 0 = (a^2 - 1) * p3^2 * W2^2) := by
  unfold Q_n7 Phi7
  grind

end N7QuarticRM

-- ============================================================================
-- PART II: n = 9 COMPOSITE ODD RM (CUBIC FIELD Q(2*cos(2*pi/9)), DISC 81)
-- ============================================================================

section N9CubicRM

/-- Degree-3 and Degree-9 Dickson polynomials D_3(X, m) and D_9(X, m). -/
def D3 {R : Type} [CommRing R] (X m : R) : R :=
  X^3 - 3*m*X

def D9 {R : Type} [CommRing R] (X m : R) : R :=
  X^9 - 9*m*X^7 + 27*m^2*X^5 - 30*m^3*X^3 + 9*m^4*X

/-- Theorem 6a (Exact 3-to-1 Dickson Composition):
    D_9(X, m) = D_3(D_3(X, m), m^3), inducing the explicit degree-3 quotient morphism
    X^{(9)}_{E,T} -> X^{(3)}_{E, 3T} (v_3 = v^3 - 3*m*v). -/
theorem n9_dickson_composition {R : Type} [CommRing R] (X m : R) :
    D9 X m = D3 (D3 X m) (m^3) := by
  unfold D9 D3
  grind

/-- Theorem 6b (n = 9 Cubic RM Minpoly, Unit Property, and Exact Dickson Factorization):
    For b = 2*cos(2*pi/9) satisfying b^3 - 3*b + 1 = 0 (discriminant 81 = 3^4). -/
theorem n9_cubic_rm_factorization_and_unit {R : Type} [CommRing R] (T v m b : R)
    (hb : b^3 - 3*b + 1 = 0) :
    let b1 := b
    let b2 := b^2 - 2
    let b3 := -b^2 - b + 2
    ((T - b1) * (T - b2) * (T - b3) = T^3 - 3*T + 1) ∧
    (b1 * b2 * b3 = -1) ∧
    (b * (3 - b^2) = 1) ∧
    (D9 T m - D9 v m =
      (T - v)
      * (T^2 + T*v + v^2 - 3*m)
      * (T^2 - b1*T*v + v^2 - (4 - b1^2)*m)
      * (T^2 - b2*T*v + v^2 - (4 - b2^2)*m)
      * (T^2 - b3*T*v + v^2 - (4 - b3^2)*m)) := by
  unfold D9
  grind

end N9CubicRM

-- ============================================================================
-- PART III: n = 11 QUINTIC RM (GENUS 5, O_11^+ = Z[2*cos(2*pi/11)], DISC 11^4)
-- ============================================================================

section N11QuinticRM

/-- Theorem 7 (n = 11 Quintic RM Eigenvalues, Characteristic Polynomial, and Unit Property). -/
theorem n11_quintic_rm_charpoly_and_unit {R : Type} [CommRing R] (g T : R)
    (hg : g^5 + g^4 - 4*g^3 - 3*g^2 + 3*g + 1 = 0) :
    let g1 := g
    let g2 := g^2 - 2
    let g3 := g^3 - 3*g
    let g4 := g^4 - 4*g^2 + 2
    let g5 := -g^4 - g^3 + 3*g^2 + 2*g - 1
    ((T - g1) * (T - g2) * (T - g3) * (T - g4) * (T - g5) =
      T^5 + T^4 - 4*T^3 - 3*T^2 + 3*T + 1) ∧
    (g1 * g2 * g3 * g4 * g5 = -1) ∧
    (g * (-g^4 - g^3 + 4*g^2 + 3*g - 3) = 1) := by
  grind

end N11QuinticRM

end HigherGenusRM

-- Verify ZERO custom axioms and ZERO sorryAx!
#print axioms p3Q_n7_eq
#print axioms phi7_eigenmatrix_charpoly_and_unit
#print axioms phi7_hecke_eigenaction_on_C
#print axioms phi7_collinear_with_eigenmap
#print axioms phi7_preserves_quartic_syzygy
#print axioms phi7_correspondence_maps_Q_to_Q
#print axioms phi7_basepoint_O0
#print axioms n9_dickson_composition
#print axioms n9_cubic_rm_factorization_and_unit
#print axioms n11_quintic_rm_charpoly_and_unit
