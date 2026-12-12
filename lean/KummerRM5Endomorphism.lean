/-
  KummerRM5Endomorphism.lean
  Standalone, zero-dependency, zero-`sorry`, zero-`native_decide`, zero-custom-axiom
  Lean 4.36 formalization of the explicit minimal degree-3 Kummer surface RM (O_5)
  endomorphism matrix M(k) on the two-parameter Humbert H_5 family X_{a,b}:
    Y^2 = F_Z(Z) = Z^6 - 4*Z^5 + 10*a*Z^3 - 4*b*Z + (5*a^2 - 4*b)
  and its Cassels-Flynn Kummer quartic K(a, b, k1, k2, k3, k4) = 0.

  Formally verified theorems (all over arbitrary CommRing R, plus Z[phi] for Theorem 5):
    1. kummer_M_galois_transpose     : M(phi)^T = M(-1 - phi) for all 0 <= i, j <= 3
    2. kummer_M_origin_nonvanishing  : K(O) = 0 and Row 3(O) = (0, 0, 0, 1) at O = (0,0,0,1)
    3. kummer_M_rank1_on_quartic     : all 2x2 minors vanish modulo (K, phi^2 + phi - 1)
    4. kummer_M_preserves_quartic    : K(M_0(k)) = Q(k) * K(k) = 0 modulo (K, phi^2 + phi - 1)
    5. kummer_phi_infinite_order     : phi^n != +-1 for every n >= 1 (zero Pollard-rho speedup)
-/

set_option maxRecDepth 32768

section KummerRM5Endomorphism

open Lean.Grind

-- ============================================================================
-- PART I: SPARSE SEXTIC F_Z, CASSELS-FLYNN KUMMER QUARTIC K, AND MATRIX M(k)
-- ============================================================================

/-- Sparse monic sextic F_Z(Z) = Z^6 - 4*Z^5 + 10*a*Z^3 - 4*b*Z + (5*a^2 - 4*b). -/
def F_Z {R : Type} [CommRing R] (a b Z : R) : R :=
  Z ^ 6 - 4 * Z ^ 5 + 10 * a * Z ^ 3 - 4 * b * Z + (5 * a ^ 2 - 4 * b)

/-- Cassels-Flynn Kummer quartic components K2, K1, K0 and full quartic K = K2*k4^2 + K1*k4 + K0. -/
def K2_cf {R : Type} [CommRing R] (k1 k2 k3 : R) : R :=
  k2 ^ 2 - 4 * k1 * k3

def K1_cf {R : Type} [CommRing R] (a b k1 k2 k3 : R) : R :=
  let f0 := 5 * a ^ 2 - 4 * b
  let f1 := -4 * b
  let f3 := 10 * a
  let f5 := (-4 : R);
  (-2) * (2 * f0 * k1 ^ 3 + f1 * k1 ^ 2 * k2 + f3 * k1 * k2 * k3 + f5 * k2 * k3 ^ 2 + 2 * k3 ^ 3)

def K0_cf {R : Type} [CommRing R] (a b k1 k2 k3 : R) : R :=
  let f0 := 5 * a ^ 2 - 4 * b
  let f1 := -4 * b
  let f3 := 10 * a
  let f5 := (-4 : R)
  f1 ^ 2 * k1 ^ 4 - 4 * f0 * f3 * k1 ^ 3 * k2 - 2 * f1 * f3 * k1 ^ 3 * k3
  + 4 * f0 * f5 * k1 ^ 2 * k2 * k3 + (f3 ^ 2 + 2 * f1 * f5 - 4 * f0) * k1 ^ 2 * k3 ^ 2
  - 4 * f0 * f5 * k1 * k2 ^ 3 + (8 * f0 - 4 * f1 * f5) * k1 * k2 ^ 2 * k3
  + 4 * f1 * k1 * k2 * k3 ^ 2 - 2 * f3 * f5 * k1 * k3 ^ 3
  - 4 * f0 * k2 ^ 4 - 4 * f1 * k2 ^ 3 * k3 - 4 * f3 * k2 * k3 ^ 3 + f5 ^ 2 * k3 ^ 4

def K_quartic {R : Type} [CommRing R] (a b k1 k2 k3 k4 : R) : R :=
  K2_cf k1 k2 k3 * k4 ^ 2 + K1_cf a b k1 k2 k3 * k4 + K0_cf a b k1 k2 k3

def M00 {R : Type} [CommRing R] (a _b _phi k1 k2 k3 k4 : R) : R :=
  10*a*k1^2*k2 + k1^2*k4 + 4*k1*k2*k3 - 4*k2^3 - 4*k2^2*k3

def M01 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) : R :=
  -4*a*phi*k1^2*k3 + 6*a*phi*k1*k2^2 - 12*a*k1^2*k3 - 2*a*k1*k2^2 - 4*b*k1^3 + phi*k1*k2*k4 - 4*phi*k1*k3^2 + 4*phi*k2^2*k3 + 4*phi*k2*k3^2 - k1*k2*k4 - 8*k1*k3^2 + 4*k2^2*k3 + 4*k2*k3^2

def M02 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) : R :=
  -2*a*phi*k1*k2*k3 - 2*a*phi*k2^3 + 4*a*k1*k2*k3 + 4*a*k2^3 - 4*b*phi*k1^2*k2 - 4*b*k1^2*k2 + phi*k1*k3*k4 - phi*k2^2*k4 - 4*phi*k2*k3^2 + 2*k1*k3*k4 - 4*k2*k3^2

def M03 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) : R :=
  (40*a^2*phi*k1^2*k3 - 40*a^2*phi*k1*k2^2 + 40*a^2*k1^2*k3 + 16*a*b*phi*k1^3 + 8*a*b*k1^3 - 10*a*phi*k1*k2*k4 + 56*a*phi*k1*k3^2 - 24*a*phi*k2^2*k3 - 32*a*phi*k2*k3^2 + 10*a*k1*k2*k4 + 48*a*k1*k3^2) +
  (-32*a*k2^2*k3 - 16*a*k2*k3^2 + 16*b*phi*k1^2*k3 + 16*b*k1*k2^2 + 16*b*k1*k2*k3 - phi*k1*k4^2 + 16*phi*k3^3 - 4*phi*k3^2*k4 + k1*k4^2 - 4*k2*k3*k4 + 16*k3^3 - 4*k3^2*k4)

def M10 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) : R :=
  4*a*phi*k1^2*k3 - 6*a*phi*k1*k2^2 - 8*a*k1^2*k3 - 8*a*k1*k2^2 - 4*b*k1^3 - phi*k1*k2*k4 + 4*phi*k1*k3^2 - 4*phi*k2^2*k3 - 4*phi*k2*k3^2 - 2*k1*k2*k4 - 4*k1*k3^2

def M11 {R : Type} [CommRing R] (a b _phi k1 k2 k3 k4 : R) : R :=
  20*a^2*k1^3 + 20*a*k1*k2*k3 - 16*b*k1^3 + 4*b*k1^2*k2 + 4*k1*k3*k4 + 4*k2*k3^2 + 4*k3^3

def M12 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) : R :=
  20*a^2*phi*k1^2*k2 + 20*a^2*k1^2*k2 - 4*a*phi*k1*k3^2 + 6*a*phi*k2^2*k3 - 12*a*k1*k3^2 - 2*a*k2^2*k3 - 16*b*phi*k1^2*k2 - 4*b*phi*k1^2*k3 + 4*b*phi*k1*k2^2 - 16*b*k1^2*k2 - 8*b*k1^2*k3 + 4*b*k1*k2^2 + phi*k2*k3*k4 - k2*k3*k4 - 4*k3^3

def M13 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) : R :=
  (-80*a^3*phi*k1^3 - 40*a^3*k1^3 - 80*a^2*phi*k1^2*k3 - 80*a^2*k1*k2^2 - 160*a^2*k1*k2*k3 + 20*a^2*k2^3 + 64*a*b*phi*k1^3 + 8*a*b*phi*k1^2*k2 + 32*a*b*k1^3 - 16*a*b*k1^2*k2 - 8*a*phi*k2*k3^2 + 16*a*phi*k3^3 - 20*a*k1*k3*k4) +
  (-24*a*k2*k3^2 + 8*a*k3^3 + 64*b*phi*k1^2*k3 + 4*b*phi*k1^2*k4 + 16*b*phi*k1*k3^2 - 4*b*k1^2*k4 + 64*b*k1*k2^2 + 80*b*k1*k2*k3 + 16*b*k1*k3^2 - 16*b*k2^3 - 16*b*k2^2*k3 - 4*phi*k3^2*k4 - k2*k4^2 - 8*k3^2*k4)

def M20 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) : R :=
  2*a*phi*k1*k2*k3 + 2*a*phi*k2^3 + 6*a*k1*k2*k3 + 6*a*k2^3 + 4*b*phi*k1^2*k2 - phi*k1*k3*k4 + phi*k2^2*k4 + 4*phi*k2*k3^2 + k1*k3*k4 + k2^2*k4

def M21 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) : R :=
  -20*a^2*phi*k1^2*k2 + 4*a*phi*k1*k3^2 - 6*a*phi*k2^2*k3 - 8*a*k1*k3^2 - 8*a*k2^2*k3 + 16*b*phi*k1^2*k2 + 4*b*phi*k1^2*k3 - 4*b*phi*k1*k2^2 - 4*b*k1^2*k3 - phi*k2*k3*k4 - 2*k2*k3*k4 - 4*k3^3

def M22 {R : Type} [CommRing R] (a b _phi k1 k2 k3 k4 : R) : R :=
  -20*a^2*k1*k2^2 + 10*a*k2*k3^2 + 16*b*k1*k2^2 + 4*b*k1*k2*k3 - 4*b*k2^3 + k3^2*k4

def M23 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) : R :=
  (160*a^3*phi*k1^2*k2 + 80*a^3*k1^2*k2 + 20*a^2*phi*k1^2*k4 - 40*a^2*phi*k1*k3^2 + 40*a^2*phi*k2^2*k3 + 80*a^2*k1*k2*k3 + 40*a^2*k2^2*k3 - 128*a*b*phi*k1^2*k2 - 56*a*b*phi*k1^2*k3 + 24*a*b*phi*k1*k2^2 - 64*a*b*k1^2*k2 - 8*a*b*k1^2*k3 - 8*a*b*k1*k2^2) +
  (10*a*phi*k2*k3*k4 - 16*a*phi*k3^3 + 20*a*k2*k3*k4 - 8*a*k3^3 - 16*b^2*phi*k1^3 - 16*b*phi*k1^2*k4 - 16*b*phi*k1*k3^2 - 64*b*k1*k2*k3 - 4*b*k1*k2*k4 - 16*b*k1*k3^2 + 16*b*k2^2*k3 + phi*k3*k4^2 + 2*k3*k4^2)

def M30 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) : R :=
  (-40*a^2*phi*k1^2*k3 + 40*a^2*phi*k1*k2^2 + 40*a^2*k1*k2^2 - 16*a*b*phi*k1^3 - 8*a*b*k1^3 + 10*a*phi*k1*k2*k4 - 56*a*phi*k1*k3^2 + 24*a*phi*k2^2*k3 + 32*a*phi*k2*k3^2 + 20*a*k1*k2*k4 - 8*a*k1*k3^2) +
  (-8*a*k2^2*k3 + 16*a*k2*k3^2 - 16*b*phi*k1^2*k3 - 16*b*k1^2*k3 + 16*b*k1*k2^2 + 16*b*k1*k2*k3 + phi*k1*k4^2 - 16*phi*k3^3 + 4*phi*k3^2*k4 + 2*k1*k4^2 - 4*k2*k3*k4)

def M31 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) : R :=
  (80*a^3*phi*k1^3 + 40*a^3*k1^3 + 80*a^2*phi*k1^2*k3 + 80*a^2*k1^2*k3 - 80*a^2*k1*k2^2 - 160*a^2*k1*k2*k3 + 20*a^2*k2^3 - 64*a*b*phi*k1^3 - 8*a*b*phi*k1^2*k2 - 32*a*b*k1^3 - 24*a*b*k1^2*k2 + 8*a*phi*k2*k3^2 - 16*a*phi*k3^3 - 20*a*k1*k3*k4) +
  (-16*a*k2*k3^2 - 8*a*k3^3 - 64*b*phi*k1^2*k3 - 4*b*phi*k1^2*k4 - 16*b*phi*k1*k3^2 - 64*b*k1^2*k3 - 8*b*k1^2*k4 + 64*b*k1*k2^2 + 80*b*k1*k2*k3 - 16*b*k2^3 - 16*b*k2^2*k3 + 4*phi*k3^2*k4 - k2*k4^2 - 4*k3^2*k4)

def M32 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) : R :=
  (-160*a^3*phi*k1^2*k2 - 80*a^3*k1^2*k2 - 20*a^2*phi*k1^2*k4 + 40*a^2*phi*k1*k3^2 - 40*a^2*phi*k2^2*k3 - 20*a^2*k1^2*k4 + 80*a^2*k1*k2*k3 + 40*a^2*k1*k3^2 + 128*a*b*phi*k1^2*k2 + 56*a*b*phi*k1^2*k3 - 24*a*b*phi*k1*k2^2 + 64*a*b*k1^2*k2 + 48*a*b*k1^2*k3 - 32*a*b*k1*k2^2) +
  (-10*a*phi*k2*k3*k4 + 16*a*phi*k3^3 + 10*a*k2*k3*k4 + 8*a*k3^3 + 16*b^2*phi*k1^3 + 16*b^2*k1^3 + 16*b*phi*k1^2*k4 + 16*b*phi*k1*k3^2 + 16*b*k1^2*k4 - 64*b*k1*k2*k3 - 4*b*k1*k2*k4 + 16*b*k2^2*k3 - phi*k3*k4^2 + k3*k4^2)

def M33 {R : Type} [CommRing R] (a b _phi k1 k2 k3 k4 : R) : R :=
  (-400*a^4*k1^3 - 800*a^3*k1^2*k3 + 800*a^3*k1*k2^2 + 1200*a^3*k1*k2*k3 - 200*a^3*k2^3 + 320*a^2*b*k1^3 + 160*a^2*b*k1^2*k2 + 80*a^2*k1*k2*k4 - 320*a^2*k1*k3^2 + 160*a^2*k1*k3*k4 - 20*a^2*k2^2*k4 + 160*a^2*k2*k3^2 - 80*a^2*k3^3 + 640*a*b*k1^2*k3 + 40*a*b*k1^2*k4) +
  (-640*a*b*k1*k2^2 - 800*a*b*k1*k2*k3 - 160*a*b*k1*k3^2 + 160*a*b*k2^3 + 160*a*b*k2^2*k3 + 10*a*k2*k4^2 + 40*a*k3^2*k4 - 64*b^2*k1^2*k2 - 64*b^2*k1^2*k3 - 64*b*k1*k2*k4 + 256*b*k1*k3^2 - 48*b*k1*k3*k4 + 16*b*k2^2*k4 - 64*b*k2*k3^2 + 16*b*k2*k3*k4 + k4^3)

/-- The canonical 4x4 rank-1 cubic RM endomorphism matrix M(a, b, phi, k). -/
def M_mat {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) (i j : Fin 4) : R :=
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => M00 a b phi k1 k2 k3 k4
  | ⟨0, _⟩, ⟨1, _⟩ => M01 a b phi k1 k2 k3 k4
  | ⟨0, _⟩, ⟨2, _⟩ => M02 a b phi k1 k2 k3 k4
  | ⟨0, _⟩, ⟨3, _⟩ => M03 a b phi k1 k2 k3 k4
  | ⟨1, _⟩, ⟨0, _⟩ => M10 a b phi k1 k2 k3 k4
  | ⟨1, _⟩, ⟨1, _⟩ => M11 a b phi k1 k2 k3 k4
  | ⟨1, _⟩, ⟨2, _⟩ => M12 a b phi k1 k2 k3 k4
  | ⟨1, _⟩, ⟨3, _⟩ => M13 a b phi k1 k2 k3 k4
  | ⟨2, _⟩, ⟨0, _⟩ => M20 a b phi k1 k2 k3 k4
  | ⟨2, _⟩, ⟨1, _⟩ => M21 a b phi k1 k2 k3 k4
  | ⟨2, _⟩, ⟨2, _⟩ => M22 a b phi k1 k2 k3 k4
  | ⟨2, _⟩, ⟨3, _⟩ => M23 a b phi k1 k2 k3 k4
  | ⟨3, _⟩, ⟨0, _⟩ => M30 a b phi k1 k2 k3 k4
  | ⟨3, _⟩, ⟨1, _⟩ => M31 a b phi k1 k2 k3 k4
  | ⟨3, _⟩, ⟨2, _⟩ => M32 a b phi k1 k2 k3 k4
  | ⟨3, _⟩, ⟨3, _⟩ => M33 a b phi k1 k2 k3 k4

-- ============================================================================
-- THEOREM 1: EXACT GALOIS TRANSPOSE SYMMETRY M(phi)^T = M(-1 - phi)
-- ============================================================================

private theorem gal_01 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) :
    M10 a b phi k1 k2 k3 k4 = M01 a b (-1 - phi) k1 k2 k3 k4 := by unfold M10 M01; grind
private theorem gal_02 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) :
    M20 a b phi k1 k2 k3 k4 = M02 a b (-1 - phi) k1 k2 k3 k4 := by unfold M20 M02; grind
private theorem gal_03 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) :
    M30 a b phi k1 k2 k3 k4 = M03 a b (-1 - phi) k1 k2 k3 k4 := by unfold M30 M03; grind
private theorem gal_12 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) :
    M21 a b phi k1 k2 k3 k4 = M12 a b (-1 - phi) k1 k2 k3 k4 := by unfold M21 M12; grind
private theorem gal_13 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) :
    M31 a b phi k1 k2 k3 k4 = M13 a b (-1 - phi) k1 k2 k3 k4 := by unfold M31 M13; grind
private theorem gal_23 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) :
    M32 a b phi k1 k2 k3 k4 = M23 a b (-1 - phi) k1 k2 k3 k4 := by unfold M32 M23; grind

private theorem gal_inv {R : Type} [CommRing R] (phi : R) : -1 - (-1 - phi) = phi := by grind

/-- Theorem 1 (Exact Galois transpose symmetry):
    For all 0 <= i, j <= 3, M_{j,i}(a, b, phi, k) = M_{i,j}(a, b, -1 - phi, k). -/
theorem kummer_M_galois_transpose {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R)
    (i j : Fin 4) :
    M_mat a b phi k1 k2 k3 k4 j i = M_mat a b (-1 - phi) k1 k2 k3 k4 i j := by
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => rfl
  | ⟨0, _⟩, ⟨1, _⟩ => exact gal_01 a b phi k1 k2 k3 k4
  | ⟨0, _⟩, ⟨2, _⟩ => exact gal_02 a b phi k1 k2 k3 k4
  | ⟨0, _⟩, ⟨3, _⟩ => exact gal_03 a b phi k1 k2 k3 k4
  | ⟨1, _⟩, ⟨0, _⟩ =>
    simpa only [M_mat, gal_inv] using (gal_01 a b (-1 - phi) k1 k2 k3 k4).symm
  | ⟨1, _⟩, ⟨1, _⟩ => rfl
  | ⟨1, _⟩, ⟨2, _⟩ => exact gal_12 a b phi k1 k2 k3 k4
  | ⟨1, _⟩, ⟨3, _⟩ => exact gal_13 a b phi k1 k2 k3 k4
  | ⟨2, _⟩, ⟨0, _⟩ =>
    simpa only [M_mat, gal_inv] using (gal_02 a b (-1 - phi) k1 k2 k3 k4).symm
  | ⟨2, _⟩, ⟨1, _⟩ =>
    simpa only [M_mat, gal_inv] using (gal_12 a b (-1 - phi) k1 k2 k3 k4).symm
  | ⟨2, _⟩, ⟨2, _⟩ => rfl
  | ⟨2, _⟩, ⟨3, _⟩ => exact gal_23 a b phi k1 k2 k3 k4
  | ⟨3, _⟩, ⟨0, _⟩ =>
    simpa only [M_mat, gal_inv] using (gal_03 a b (-1 - phi) k1 k2 k3 k4).symm
  | ⟨3, _⟩, ⟨1, _⟩ =>
    simpa only [M_mat, gal_inv] using (gal_13 a b (-1 - phi) k1 k2 k3 k4).symm
  | ⟨3, _⟩, ⟨2, _⟩ =>
    simpa only [M_mat, gal_inv] using (gal_23 a b (-1 - phi) k1 k2 k3 k4).symm
  | ⟨3, _⟩, ⟨3, _⟩ => rfl

-- ============================================================================
-- THEOREM 2: ORIGIN O = (0, 0, 0, 1) LIES ON K AND ROW 3 IS NONVANISHING
-- ============================================================================

/-- Theorem 2 (Origin nonvanishing and preservation phi(O) = O):
    At O = (0, 0, 0, 1), K(O) = 0 and Row 3 evaluates to (0, 0, 0, 1). -/
theorem kummer_M_origin_nonvanishing {R : Type} [CommRing R] (a b phi : R) :
    K_quartic a b 0 0 0 1 = 0 ∧
    M_mat a b phi 0 0 0 1 3 0 = 0 ∧
    M_mat a b phi 0 0 0 1 3 1 = 0 ∧
    M_mat a b phi 0 0 0 1 3 2 = 0 ∧
    M_mat a b phi 0 0 0 1 3 3 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold K_quartic K2_cf K1_cf K0_cf; grind
  · unfold M_mat M30; grind
  · unfold M_mat M31; grind
  · unfold M_mat M32; grind
  · unfold M_mat M33; grind

-- ============================================================================
-- VERIFIED Z[phi]-POLYNOMIAL REFLECTION ENGINE OVER ARBITRARY CommRing R
-- ============================================================================

section ZPPolyEngine

structure Mono6 where
  a : Nat
  b : Nat
  k1 : Nat
  k2 : Nat
  k3 : Nat
  k4 : Nat
  deriving DecidableEq

def Mono6.add (x y : Mono6) : Mono6 :=
  ⟨x.a + y.a, x.b + y.b, x.k1 + y.k1, x.k2 + y.k2, x.k3 + y.k3, x.k4 + y.k4⟩

def Mono6.gt (x y : Mono6) : Bool :=
  if x.k4 != y.k4 then x.k4 > y.k4
  else if x.k3 != y.k3 then x.k3 > y.k3
  else if x.k2 != y.k2 then x.k2 > y.k2
  else if x.k1 != y.k1 then x.k1 > y.k1
  else if x.b != y.b then x.b > y.b
  else x.a > y.a

abbrev ZPPoly := List (Mono6 × Int × Int)

@[inline] def T (a b k1 k2 k3 k4 : Nat) (c0 c1 : Int) : Mono6 × Int × Int :=
  (⟨a, b, k1, k2, k3, k4⟩, c0, c1)

def zpMergeHead (m1 : Mono6) (a1 b1 : Int) (ps : ZPPoly) (addTail : ZPPoly → ZPPoly) : ZPPoly → ZPPoly
  | [] => (m1, a1, b1) :: ps
  | (m2, a2, b2) :: qs =>
    if m1 == m2 then
      let a := a1 + a2
      let b := b1 + b2
      if a == 0 && b == 0 then addTail qs
      else (m1, a, b) :: addTail qs
    else if Mono6.gt m1 m2 then
      (m1, a1, b1) :: addTail ((m2, a2, b2) :: qs)
    else
      (m2, a2, b2) :: zpMergeHead m1 a1 b1 ps addTail qs

def zpAdd : ZPPoly → ZPPoly → ZPPoly
  | [], q => q
  | (m1, a1, b1) :: ps, q => zpMergeHead m1 a1 b1 ps (zpAdd ps) q

def zpNeg : ZPPoly → ZPPoly
  | [] => []
  | (m, a, b) :: ps => (m, -a, -b) :: zpNeg ps

def zpSub (p q : ZPPoly) : ZPPoly := zpAdd p (zpNeg q)

def zpScaleTerm (m1 : Mono6) (a1 b1 : Int) : ZPPoly → ZPPoly
  | [] => []
  | (m2, a2, b2) :: qs =>
    let a := a1 * a2 + b1 * b2
    let b := a1 * b2 + b1 * a2 - b1 * b2
    if a == 0 && b == 0 then zpScaleTerm m1 a1 b1 qs
    else (Mono6.add m1 m2, a, b) :: zpScaleTerm m1 a1 b1 qs

def zpInsertBin (x : ZPPoly) : List ZPPoly → List ZPPoly
  | [] => [x]
  | [] :: rest => x :: rest
  | y :: rest => [] :: zpInsertBin (zpAdd x y) rest

def zpMulAux (q : ZPPoly) (bins : List ZPPoly) : ZPPoly → List ZPPoly
  | [] => bins
  | (m, a, b) :: ps => zpMulAux q (zpInsertBin (zpScaleTerm m a b q) bins) ps

def zpFoldAdd (acc : ZPPoly) : List ZPPoly → ZPPoly
  | [] => acc
  | b :: bs => zpFoldAdd (zpAdd acc b) bs

def zpMul (p q : ZPPoly) : ZPPoly := zpFoldAdd [] (zpMulAux q [] p)

def zpC (n : Int) : ZPPoly := if n == 0 then [] else [T 0 0 0 0 0 0 n 0]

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
private theorem ic_sub {R : Type} [CommRing R] (x y : Int) : ic (R := R) (x - y) = ic x - ic y := by
  have h : x - y = x + (-y) := by omega
  rw [h, ic_add, ic_neg]
  grind

def Mono6.eval {R : Type} [CommRing R] (a b k1 k2 k3 k4 : R) (m : Mono6) : R :=
  a ^ m.a * b ^ m.b * k1 ^ m.k1 * k2 ^ m.k2 * k3 ^ m.k3 * k4 ^ m.k4

private theorem Mono6.eval_add {R : Type} [CommRing R] (a b k1 k2 k3 k4 : R) (x y : Mono6) :
    (Mono6.add x y).eval a b k1 k2 k3 k4 =
    x.eval a b k1 k2 k3 k4 * y.eval a b k1 k2 k3 k4 := by
  unfold Mono6.eval Mono6.add
  rw [ring_pow_add a, ring_pow_add b, ring_pow_add k1,
      ring_pow_add k2, ring_pow_add k3, ring_pow_add k4]
  grind

def zpEval {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) : ZPPoly → R
  | [] => 0
  | (m, c0, c1) :: ps =>
    (ic c0 + ic c1 * phi) * m.eval a b k1 k2 k3 k4 + zpEval a b phi k1 k2 k3 k4 ps

private theorem zpEval_mergeHead {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R)
    (m1 : Mono6) (a1 b1 : Int) (ps : ZPPoly) (addTail : ZPPoly → ZPPoly)
    (hTail : ∀ q, zpEval a b phi k1 k2 k3 k4 (addTail q) =
                  zpEval a b phi k1 k2 k3 k4 ps + zpEval a b phi k1 k2 k3 k4 q)
    (q : ZPPoly) :
    zpEval a b phi k1 k2 k3 k4 (zpMergeHead m1 a1 b1 ps addTail q) =
    (ic a1 + ic b1 * phi) * m1.eval a b k1 k2 k3 k4 +
    zpEval a b phi k1 k2 k3 k4 ps + zpEval a b phi k1 k2 k3 k4 q := by
  induction q with
  | nil => simp only [zpMergeHead, zpEval]; grind
  | cons hd qs ih =>
    rcases hd with ⟨m2, a2, b2⟩
    simp only [zpMergeHead]
    split
    · rename_i heq
      have hm : m1 = m2 := eq_of_beq heq
      subst hm
      split
      · rename_i hzero
        have ⟨ha, hb⟩ := (Bool.and_eq_true _ _).mp hzero
        have ha0 : a1 + a2 = 0 := eq_of_beq ha
        have hb0 : b1 + b2 = 0 := eq_of_beq hb
        have hRa : ic (R := R) a1 + ic a2 = 0 := by rw [← ic_add, ha0, ic_zero]
        have hRb : ic (R := R) b1 + ic b2 = 0 := by rw [← ic_add, hb0, ic_zero]
        rw [hTail qs]
        simp only [zpEval]
        grind
      · simp only [zpEval, hTail qs, ic_add]
        grind
    · split
      · simp only [zpEval, hTail ((m2, a2, b2) :: qs)]; grind
      · simp only [zpEval, ih]; grind

private theorem zpEval_add {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) (p q : ZPPoly) :
    zpEval a b phi k1 k2 k3 k4 (zpAdd p q) =
    zpEval a b phi k1 k2 k3 k4 p + zpEval a b phi k1 k2 k3 k4 q := by
  induction p generalizing q with
  | nil => simp only [zpAdd, zpEval]; grind
  | cons hd ps ih =>
    rcases hd with ⟨m1, a1, b1⟩
    simp only [zpAdd, zpEval]
    rw [zpEval_mergeHead a b phi k1 k2 k3 k4 m1 a1 b1 ps (zpAdd ps) ih q]

private theorem zpEval_neg {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) (p : ZPPoly) :
    zpEval a b phi k1 k2 k3 k4 (zpNeg p) = - zpEval a b phi k1 k2 k3 k4 p := by
  induction p with
  | nil => simp only [zpNeg, zpEval]; grind
  | cons hd ps ih =>
    rcases hd with ⟨m, c0, c1⟩
    simp only [zpNeg, zpEval, ih, ic_neg]
    grind

private theorem zpEval_sub {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) (p q : ZPPoly) :
    zpEval a b phi k1 k2 k3 k4 (zpSub p q) =
    zpEval a b phi k1 k2 k3 k4 p - zpEval a b phi k1 k2 k3 k4 q := by
  unfold zpSub
  rw [zpEval_add, zpEval_neg]
  grind

private theorem zpEval_scaleTerm {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R)
    (hphi : phi ^ 2 + phi - 1 = 0)
    (m1 : Mono6) (a1 b1 : Int) (q : ZPPoly) :
    zpEval a b phi k1 k2 k3 k4 (zpScaleTerm m1 a1 b1 q) =
    ((ic a1 + ic b1 * phi) * m1.eval a b k1 k2 k3 k4) *
    zpEval a b phi k1 k2 k3 k4 q := by
  induction q with
  | nil => simp only [zpScaleTerm, zpEval]; grind
  | cons hd qs ih =>
    rcases hd with ⟨m2, a2, b2⟩
    simp only [zpScaleTerm]
    have hcoeff : ic (R := R) (a1 * a2 + b1 * b2) +
                  ic (R := R) (a1 * b2 + b1 * a2 - b1 * b2) * phi =
                  (ic a1 + ic b1 * phi) * (ic a2 + ic b2 * phi) := by
      rw [ic_add, ic_sub, ic_add, ic_mul, ic_mul, ic_mul, ic_mul]
      grind
    split
    · rename_i hzero
      have ⟨ha, hb⟩ := (Bool.and_eq_true _ _).mp hzero
      have ha0 : a1 * a2 + b1 * b2 = 0 := eq_of_beq ha
      have hb0 : a1 * b2 + b1 * a2 - b1 * b2 = 0 := eq_of_beq hb
      rw [ha0, hb0, ic_zero] at hcoeff
      simp only [zpEval, ih]
      grind
    · simp only [zpEval, ih, Mono6.eval_add]
      rw [hcoeff]
      grind

private def zpListEval {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) : List ZPPoly → R
  | [] => 0
  | p :: ps => zpEval a b phi k1 k2 k3 k4 p + zpListEval a b phi k1 k2 k3 k4 ps

private theorem zpEval_insertBin {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R)
    (x : ZPPoly) (bins : List ZPPoly) :
    zpListEval a b phi k1 k2 k3 k4 (zpInsertBin x bins) =
    zpEval a b phi k1 k2 k3 k4 x + zpListEval a b phi k1 k2 k3 k4 bins := by
  induction bins generalizing x with
  | nil => simp only [zpInsertBin, zpListEval]
  | cons hd rest ih =>
    cases hd with
    | nil => simp only [zpInsertBin, zpListEval, zpEval]; grind
    | cons t ts =>
      simp only [zpInsertBin, zpListEval]
      rw [ih (zpAdd x (t :: ts)), zpEval_add]
      have hnil : zpEval a b phi k1 k2 k3 k4 [] = 0 := rfl
      rw [hnil]
      grind

private theorem zpEval_foldAdd {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R)
    (acc : ZPPoly) (bins : List ZPPoly) :
    zpEval a b phi k1 k2 k3 k4 (zpFoldAdd acc bins) =
    zpEval a b phi k1 k2 k3 k4 acc + zpListEval a b phi k1 k2 k3 k4 bins := by
  induction bins generalizing acc with
  | nil => simp only [zpFoldAdd, zpListEval]; grind
  | cons hd rest ih =>
    simp only [zpFoldAdd, zpListEval]
    rw [ih (zpAdd acc hd), zpEval_add]
    grind

private theorem zpEval_mulAux {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R)
    (hphi : phi ^ 2 + phi - 1 = 0)
    (q : ZPPoly) (bins : List ZPPoly) (p : ZPPoly) :
    zpListEval a b phi k1 k2 k3 k4 (zpMulAux q bins p) =
    zpListEval a b phi k1 k2 k3 k4 bins +
    zpEval a b phi k1 k2 k3 k4 p * zpEval a b phi k1 k2 k3 k4 q := by
  induction p generalizing bins with
  | nil => simp only [zpMulAux, zpEval]; grind
  | cons hd ps ih =>
    rcases hd with ⟨m, c0, c1⟩
    simp only [zpMulAux, zpEval]
    rw [ih, zpEval_insertBin, zpEval_scaleTerm a b phi k1 k2 k3 k4 hphi]
    grind

private theorem zpEval_mul {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R)
    (hphi : phi ^ 2 + phi - 1 = 0) (p q : ZPPoly) :
    zpEval a b phi k1 k2 k3 k4 (zpMul p q) =
    zpEval a b phi k1 k2 k3 k4 p * zpEval a b phi k1 k2 k3 k4 q := by
  unfold zpMul
  rw [zpEval_foldAdd, zpEval_mulAux a b phi k1 k2 k3 k4 hphi]
  simp only [zpEval, zpListEval]
  grind

private theorem zpEval_eq_of_sub_nil {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) (p q : ZPPoly)
    (h : zpSub p q = []) :
    zpEval a b phi k1 k2 k3 k4 p = zpEval a b phi k1 k2 k3 k4 q := by
  have h0 : zpEval a b phi k1 k2 k3 k4 (zpSub p q) = 0 := by rw [h]; rfl
  rw [zpEval_sub] at h0
  grind

private theorem zpEval_zpC {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) (n : Int) :
    zpEval a b phi k1 k2 k3 k4 (zpC n) = ic n := by
  unfold zpC
  split
  · rename_i h; have hn : n = 0 := eq_of_beq h; subst hn; simp [zpEval, ic_zero]
  · simp only [T, zpEval, Mono6.eval, ic_zero]; grind

-- Concrete ZPPoly ASTs for K, f_i, and all 16 entries M_ij

private def pK : ZPPoly := [
    T 0 0 1 0 1 2 (-4) (0), T 0 0 0 2 0 2 (1) (0), T 0 0 0 0 3 1 (-4) (0), T 0 0 0 1 2 1 (8) (0),
    T 1 0 1 1 1 1 (-20) (0), T 0 1 2 1 0 1 (8) (0), T 0 1 3 0 0 1 (16) (0), T 2 0 3 0 0 1 (-20) (0),
    T 0 0 0 0 4 0 (16) (0), T 1 0 0 1 3 0 (-40) (0), T 1 0 1 0 3 0 (80) (0), T 0 1 1 1 2 0 (-16) (0),
    T 0 1 2 0 2 0 (48) (0), T 2 0 2 0 2 0 (80) (0), T 0 1 0 3 1 0 (16) (0), T 0 1 1 2 1 0 (-96) (0),
    T 2 0 1 2 1 0 (40) (0), T 0 1 2 1 1 0 (64) (0), T 2 0 2 1 1 0 (-80) (0), T 1 1 3 0 1 0 (80) (0),
    T 0 1 0 4 0 0 (16) (0), T 2 0 0 4 0 0 (-20) (0), T 0 1 1 3 0 0 (-64) (0), T 2 0 1 3 0 0 (80) (0),
    T 1 1 3 1 0 0 (160) (0), T 3 0 3 1 0 0 (-200) (0), T 0 2 4 0 0 0 (16) (0)
  ]

private def pf0 : ZPPoly := [
    T 0 1 0 0 0 0 (-4) (0), T 2 0 0 0 0 0 (5) (0)
  ]

private def pf1 : ZPPoly := [
    T 0 1 0 0 0 0 (-4) (0)
  ]

private def pf3 : ZPPoly := [
    T 1 0 0 0 0 0 (10) (0)
  ]

private def pf5 : ZPPoly := [
    T 0 0 0 0 0 0 (-4) (0)
  ]

private def pM00 : ZPPoly := [
    T 0 0 2 0 0 1 (1) (0), T 0 0 0 2 1 0 (-4) (0), T 0 0 1 1 1 0 (4) (0), T 0 0 0 3 0 0 (-4) (0),
    T 1 0 2 1 0 0 (10) (0)
  ]

private def pM01 : ZPPoly := [
    T 0 0 1 1 0 1 (-1) (1), T 0 0 0 1 2 0 (4) (4), T 0 0 1 0 2 0 (-8) (-4), T 0 0 0 2 1 0 (4) (4),
    T 1 0 2 0 1 0 (-12) (-4), T 1 0 1 2 0 0 (-2) (6), T 0 1 3 0 0 0 (-4) (0)
  ]

private def pM02 : ZPPoly := [
    T 0 0 1 0 1 1 (2) (1), T 0 0 0 2 0 1 (0) (-1), T 0 0 0 1 2 0 (-4) (-4), T 1 0 1 1 1 0 (4) (-2),
    T 1 0 0 3 0 0 (4) (-2), T 0 1 2 1 0 0 (-4) (-4)
  ]

private def pM03 : ZPPoly := [
    T 0 0 1 0 0 2 (1) (-1), T 0 0 0 0 2 1 (-4) (-4), T 0 0 0 1 1 1 (-4) (0), T 1 0 1 1 0 1 (10) (-10),
    T 0 0 0 0 3 0 (16) (16), T 1 0 0 1 2 0 (-16) (-32), T 1 0 1 0 2 0 (48) (56), T 1 0 0 2 1 0 (-32) (-24),
    T 0 1 1 1 1 0 (16) (0), T 0 1 2 0 1 0 (0) (16), T 2 0 2 0 1 0 (40) (40), T 0 1 1 2 0 0 (16) (0),
    T 2 0 1 2 0 0 (0) (-40), T 1 1 3 0 0 0 (8) (16)
  ]

private def pM10 : ZPPoly := [
    T 0 0 1 1 0 1 (-2) (-1), T 0 0 0 1 2 0 (0) (-4), T 0 0 1 0 2 0 (-4) (4), T 0 0 0 2 1 0 (0) (-4),
    T 1 0 2 0 1 0 (-8) (4), T 1 0 1 2 0 0 (-8) (-6), T 0 1 3 0 0 0 (-4) (0)
  ]

private def pM11 : ZPPoly := [
    T 0 0 1 0 1 1 (4) (0), T 0 0 0 0 3 0 (4) (0), T 0 0 0 1 2 0 (4) (0), T 1 0 1 1 1 0 (20) (0),
    T 0 1 2 1 0 0 (4) (0), T 0 1 3 0 0 0 (-16) (0), T 2 0 3 0 0 0 (20) (0)
  ]

private def pM12 : ZPPoly := [
    T 0 0 0 1 1 1 (-1) (1), T 0 0 0 0 3 0 (-4) (0), T 1 0 1 0 2 0 (-12) (-4), T 1 0 0 2 1 0 (-2) (6),
    T 0 1 2 0 1 0 (-8) (-4), T 0 1 1 2 0 0 (4) (4), T 0 1 2 1 0 0 (-16) (-16), T 2 0 2 1 0 0 (20) (20)
  ]

private def pM13 : ZPPoly := [
    T 0 0 0 1 0 2 (-1) (0), T 0 0 0 0 2 1 (-8) (-4), T 1 0 1 0 1 1 (-20) (0), T 0 1 2 0 0 1 (-4) (4),
    T 1 0 0 0 3 0 (8) (16), T 1 0 0 1 2 0 (-24) (-8), T 0 1 1 0 2 0 (16) (16), T 0 1 0 2 1 0 (-16) (0),
    T 0 1 1 1 1 0 (80) (0), T 2 0 1 1 1 0 (-160) (0), T 0 1 2 0 1 0 (0) (64), T 2 0 2 0 1 0 (0) (-80),
    T 0 1 0 3 0 0 (-16) (0), T 2 0 0 3 0 0 (20) (0), T 0 1 1 2 0 0 (64) (0), T 2 0 1 2 0 0 (-80) (0),
    T 1 1 2 1 0 0 (-16) (8), T 1 1 3 0 0 0 (32) (64), T 3 0 3 0 0 0 (-40) (-80)
  ]

private def pM20 : ZPPoly := [
    T 0 0 1 0 1 1 (1) (-1), T 0 0 0 2 0 1 (1) (1), T 0 0 0 1 2 0 (0) (4), T 1 0 1 1 1 0 (6) (2),
    T 1 0 0 3 0 0 (6) (2), T 0 1 2 1 0 0 (0) (4)
  ]

private def pM21 : ZPPoly := [
    T 0 0 0 1 1 1 (-2) (-1), T 0 0 0 0 3 0 (-4) (0), T 1 0 1 0 2 0 (-8) (4), T 1 0 0 2 1 0 (-8) (-6),
    T 0 1 2 0 1 0 (-4) (4), T 0 1 1 2 0 0 (0) (-4), T 0 1 2 1 0 0 (0) (16), T 2 0 2 1 0 0 (0) (-20)
  ]

private def pM22 : ZPPoly := [
    T 0 0 0 0 2 1 (1) (0), T 1 0 0 1 2 0 (10) (0), T 0 1 1 1 1 0 (4) (0), T 0 1 0 3 0 0 (-4) (0),
    T 0 1 1 2 0 0 (16) (0), T 2 0 1 2 0 0 (-20) (0)
  ]

private def pM23 : ZPPoly := [
    T 0 0 0 0 1 2 (2) (1), T 1 0 0 1 1 1 (20) (10), T 0 1 1 1 0 1 (-4) (0), T 0 1 2 0 0 1 (0) (-16),
    T 2 0 2 0 0 1 (0) (20), T 1 0 0 0 3 0 (-8) (-16), T 0 1 1 0 2 0 (-16) (-16), T 2 0 1 0 2 0 (0) (-40),
    T 0 1 0 2 1 0 (16) (0), T 2 0 0 2 1 0 (40) (40), T 0 1 1 1 1 0 (-64) (0), T 2 0 1 1 1 0 (80) (0),
    T 1 1 2 0 1 0 (-8) (-56), T 1 1 1 2 0 0 (-8) (24), T 1 1 2 1 0 0 (-64) (-128), T 3 0 2 1 0 0 (80) (160),
    T 0 2 3 0 0 0 (0) (-16)
  ]

private def pM30 : ZPPoly := [
    T 0 0 1 0 0 2 (2) (1), T 0 0 0 0 2 1 (0) (4), T 0 0 0 1 1 1 (-4) (0), T 1 0 1 1 0 1 (20) (10),
    T 0 0 0 0 3 0 (0) (-16), T 1 0 0 1 2 0 (16) (32), T 1 0 1 0 2 0 (-8) (-56), T 1 0 0 2 1 0 (-8) (24),
    T 0 1 1 1 1 0 (16) (0), T 0 1 2 0 1 0 (-16) (-16), T 2 0 2 0 1 0 (0) (-40), T 0 1 1 2 0 0 (16) (0),
    T 2 0 1 2 0 0 (40) (40), T 1 1 3 0 0 0 (-8) (-16)
  ]

private def pM31 : ZPPoly := [
    T 0 0 0 1 0 2 (-1) (0), T 0 0 0 0 2 1 (-4) (4), T 1 0 1 0 1 1 (-20) (0), T 0 1 2 0 0 1 (-8) (-4),
    T 1 0 0 0 3 0 (-8) (-16), T 1 0 0 1 2 0 (-16) (8), T 0 1 1 0 2 0 (0) (-16), T 0 1 0 2 1 0 (-16) (0),
    T 0 1 1 1 1 0 (80) (0), T 2 0 1 1 1 0 (-160) (0), T 0 1 2 0 1 0 (-64) (-64), T 2 0 2 0 1 0 (80) (80),
    T 0 1 0 3 0 0 (-16) (0), T 2 0 0 3 0 0 (20) (0), T 0 1 1 2 0 0 (64) (0), T 2 0 1 2 0 0 (-80) (0),
    T 1 1 2 1 0 0 (-24) (-8), T 1 1 3 0 0 0 (-32) (-64), T 3 0 3 0 0 0 (40) (80)
  ]

private def pM32 : ZPPoly := [
    T 0 0 0 0 1 2 (1) (-1), T 1 0 0 1 1 1 (10) (-10), T 0 1 1 1 0 1 (-4) (0), T 0 1 2 0 0 1 (16) (16),
    T 2 0 2 0 0 1 (-20) (-20), T 1 0 0 0 3 0 (8) (16), T 0 1 1 0 2 0 (0) (16), T 2 0 1 0 2 0 (40) (40),
    T 0 1 0 2 1 0 (16) (0), T 2 0 0 2 1 0 (0) (-40), T 0 1 1 1 1 0 (-64) (0), T 2 0 1 1 1 0 (80) (0),
    T 1 1 2 0 1 0 (48) (56), T 1 1 1 2 0 0 (-32) (-24), T 1 1 2 1 0 0 (64) (128), T 3 0 2 1 0 0 (-80) (-160),
    T 0 2 3 0 0 0 (16) (16)
  ]

private def pM33 : ZPPoly := [
    T 0 0 0 0 0 3 (1) (0), T 1 0 0 1 0 2 (10) (0), T 1 0 0 0 2 1 (40) (0), T 0 1 0 1 1 1 (16) (0),
    T 0 1 1 0 1 1 (-48) (0), T 2 0 1 0 1 1 (160) (0), T 0 1 0 2 0 1 (16) (0), T 2 0 0 2 0 1 (-20) (0),
    T 0 1 1 1 0 1 (-64) (0), T 2 0 1 1 0 1 (80) (0), T 1 1 2 0 0 1 (40) (0), T 2 0 0 0 3 0 (-80) (0),
    T 0 1 0 1 2 0 (-64) (0), T 2 0 0 1 2 0 (160) (0), T 1 1 1 0 2 0 (-160) (0), T 0 1 1 0 2 0 (256) (0),
    T 2 0 1 0 2 0 (-320) (0), T 1 1 0 2 1 0 (160) (0), T 1 1 1 1 1 0 (-800) (0), T 3 0 1 1 1 0 (1200) (0),
    T 0 2 2 0 1 0 (-64) (0), T 1 1 2 0 1 0 (640) (0), T 3 0 2 0 1 0 (-800) (0), T 1 1 0 3 0 0 (160) (0),
    T 3 0 0 3 0 0 (-200) (0), T 1 1 1 2 0 0 (-640) (0), T 3 0 1 2 0 0 (800) (0), T 0 2 2 1 0 0 (-64) (0),
    T 2 1 2 1 0 0 (160) (0), T 2 1 3 0 0 0 (320) (0), T 4 0 3 0 0 0 (-400) (0)
  ]


private theorem eval_pK {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) :
    K_quartic a b k1 k2 k3 k4 = zpEval a b phi k1 k2 k3 k4 pK := by
  simp only [K_quartic, K2_cf, K1_cf, K0_cf, pK, T, zpEval, Mono6.eval, ic]
  grind

private theorem eval_pf0 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) :
    5 * a ^ 2 - 4 * b = zpEval a b phi k1 k2 k3 k4 pf0 := by
  simp only [pf0, T, zpEval, Mono6.eval, ic]; grind

private theorem eval_pf1 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) :
    -4 * b = zpEval a b phi k1 k2 k3 k4 pf1 := by
  simp only [pf1, T, zpEval, Mono6.eval, ic]; grind

private theorem eval_pf3 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) :
    10 * a = zpEval a b phi k1 k2 k3 k4 pf3 := by
  simp only [pf3, T, zpEval, Mono6.eval, ic]; grind

private theorem eval_pf5 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) :
    (-4 : R) = zpEval a b phi k1 k2 k3 k4 pf5 := by
  simp only [pf5, T, zpEval, Mono6.eval, ic]; grind

private theorem eval_pM00 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) :
    M00 a b phi k1 k2 k3 k4 = zpEval a b phi k1 k2 k3 k4 pM00 := by
  simp only [M00, pM00, T, zpEval, Mono6.eval, ic]
  grind

private theorem eval_pM01 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) :
    M01 a b phi k1 k2 k3 k4 = zpEval a b phi k1 k2 k3 k4 pM01 := by
  simp only [M01, pM01, T, zpEval, Mono6.eval, ic]
  grind

private theorem eval_pM02 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) :
    M02 a b phi k1 k2 k3 k4 = zpEval a b phi k1 k2 k3 k4 pM02 := by
  simp only [M02, pM02, T, zpEval, Mono6.eval, ic]
  grind

private theorem eval_pM03 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) :
    M03 a b phi k1 k2 k3 k4 = zpEval a b phi k1 k2 k3 k4 pM03 := by
  simp only [M03, pM03, T, zpEval, Mono6.eval, ic]
  grind

private theorem eval_pM10 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) :
    M10 a b phi k1 k2 k3 k4 = zpEval a b phi k1 k2 k3 k4 pM10 := by
  simp only [M10, pM10, T, zpEval, Mono6.eval, ic]
  grind

private theorem eval_pM11 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) :
    M11 a b phi k1 k2 k3 k4 = zpEval a b phi k1 k2 k3 k4 pM11 := by
  simp only [M11, pM11, T, zpEval, Mono6.eval, ic]
  grind

private theorem eval_pM12 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) :
    M12 a b phi k1 k2 k3 k4 = zpEval a b phi k1 k2 k3 k4 pM12 := by
  simp only [M12, pM12, T, zpEval, Mono6.eval, ic]
  grind

private theorem eval_pM13 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) :
    M13 a b phi k1 k2 k3 k4 = zpEval a b phi k1 k2 k3 k4 pM13 := by
  simp only [M13, pM13, T, zpEval, Mono6.eval, ic]
  grind

private theorem eval_pM20 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) :
    M20 a b phi k1 k2 k3 k4 = zpEval a b phi k1 k2 k3 k4 pM20 := by
  simp only [M20, pM20, T, zpEval, Mono6.eval, ic]
  grind

private theorem eval_pM21 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) :
    M21 a b phi k1 k2 k3 k4 = zpEval a b phi k1 k2 k3 k4 pM21 := by
  simp only [M21, pM21, T, zpEval, Mono6.eval, ic]
  grind

private theorem eval_pM22 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) :
    M22 a b phi k1 k2 k3 k4 = zpEval a b phi k1 k2 k3 k4 pM22 := by
  simp only [M22, pM22, T, zpEval, Mono6.eval, ic]
  grind

private theorem eval_pM23 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) :
    M23 a b phi k1 k2 k3 k4 = zpEval a b phi k1 k2 k3 k4 pM23 := by
  simp only [M23, pM23, T, zpEval, Mono6.eval, ic]
  grind

private theorem eval_pM30 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) :
    M30 a b phi k1 k2 k3 k4 = zpEval a b phi k1 k2 k3 k4 pM30 := by
  simp only [M30, pM30, T, zpEval, Mono6.eval, ic]
  grind

private theorem eval_pM31 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) :
    M31 a b phi k1 k2 k3 k4 = zpEval a b phi k1 k2 k3 k4 pM31 := by
  simp only [M31, pM31, T, zpEval, Mono6.eval, ic]
  grind

private theorem eval_pM32 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) :
    M32 a b phi k1 k2 k3 k4 = zpEval a b phi k1 k2 k3 k4 pM32 := by
  simp only [M32, pM32, T, zpEval, Mono6.eval, ic]
  grind

private theorem eval_pM33 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R) :
    M33 a b phi k1 k2 k3 k4 = zpEval a b phi k1 k2 k3 k4 pM33 := by
  simp only [M33, pM33, T, zpEval, Mono6.eval, ic]
  grind


-- ============================================================================
-- THEOREM 3: ALL 2x2 MINORS OF M(k) VANISH ON THE KUMMER QUARTIC K(k) = 0
-- ============================================================================

private def pqMinor_01_01 : ZPPoly := [
    T 0 0 2 0 0 0 (-1) (0)
  ]

private theorem chk_minor_01_01 : zpSub (zpSub (zpMul pM00 pM11) (zpMul pM01 pM10)) (zpMul pqMinor_01_01 pK) = [] := rfl

private theorem minor_eq_zero_01_01 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R)
    (hphi : phi ^ 2 + phi - 1 = 0) (hK : K_quartic a b k1 k2 k3 k4 = 0) :
    M00 a b phi k1 k2 k3 k4 * M11 a b phi k1 k2 k3 k4 -
    M01 a b phi k1 k2 k3 k4 * M10 a b phi k1 k2 k3 k4 = 0 := by
  rw [eval_pM00 a b phi k1 k2 k3 k4, eval_pM11 a b phi k1 k2 k3 k4,
      eval_pM01 a b phi k1 k2 k3 k4, eval_pM10 a b phi k1 k2 k3 k4]
  have h1 := zpEval_eq_of_sub_nil a b phi k1 k2 k3 k4 _ _ chk_minor_01_01
  rw [zpEval_sub, zpEval_mul a b phi k1 k2 k3 k4 hphi, zpEval_mul a b phi k1 k2 k3 k4 hphi,
      zpEval_mul a b phi k1 k2 k3 k4 hphi] at h1
  rw [h1, ← eval_pK a b phi k1 k2 k3 k4, hK]
  grind

private def pqMinor_01_02 : ZPPoly := [
    T 0 0 1 1 0 0 (-1) (-1)
  ]

private theorem chk_minor_01_02 : zpSub (zpSub (zpMul pM00 pM12) (zpMul pM02 pM10)) (zpMul pqMinor_01_02 pK) = [] := rfl

private theorem minor_eq_zero_01_02 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R)
    (hphi : phi ^ 2 + phi - 1 = 0) (hK : K_quartic a b k1 k2 k3 k4 = 0) :
    M00 a b phi k1 k2 k3 k4 * M12 a b phi k1 k2 k3 k4 -
    M02 a b phi k1 k2 k3 k4 * M10 a b phi k1 k2 k3 k4 = 0 := by
  rw [eval_pM00 a b phi k1 k2 k3 k4, eval_pM12 a b phi k1 k2 k3 k4,
      eval_pM02 a b phi k1 k2 k3 k4, eval_pM10 a b phi k1 k2 k3 k4]
  have h1 := zpEval_eq_of_sub_nil a b phi k1 k2 k3 k4 _ _ chk_minor_01_02
  rw [zpEval_sub, zpEval_mul a b phi k1 k2 k3 k4 hphi, zpEval_mul a b phi k1 k2 k3 k4 hphi,
      zpEval_mul a b phi k1 k2 k3 k4 hphi] at h1
  rw [h1, ← eval_pK a b phi k1 k2 k3 k4, hK]
  grind

private def pqMinor_01_03 : ZPPoly := [
    T 0 0 0 1 1 0 (4) (0), T 0 0 1 0 1 0 (0) (4), T 0 0 0 2 0 0 (4) (0), T 1 0 2 0 0 0 (2) (4)
  ]

private theorem chk_minor_01_03 : zpSub (zpSub (zpMul pM00 pM13) (zpMul pM03 pM10)) (zpMul pqMinor_01_03 pK) = [] := rfl

private theorem minor_eq_zero_01_03 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R)
    (hphi : phi ^ 2 + phi - 1 = 0) (hK : K_quartic a b k1 k2 k3 k4 = 0) :
    M00 a b phi k1 k2 k3 k4 * M13 a b phi k1 k2 k3 k4 -
    M03 a b phi k1 k2 k3 k4 * M10 a b phi k1 k2 k3 k4 = 0 := by
  rw [eval_pM00 a b phi k1 k2 k3 k4, eval_pM13 a b phi k1 k2 k3 k4,
      eval_pM03 a b phi k1 k2 k3 k4, eval_pM10 a b phi k1 k2 k3 k4]
  have h1 := zpEval_eq_of_sub_nil a b phi k1 k2 k3 k4 _ _ chk_minor_01_03
  rw [zpEval_sub, zpEval_mul a b phi k1 k2 k3 k4 hphi, zpEval_mul a b phi k1 k2 k3 k4 hphi,
      zpEval_mul a b phi k1 k2 k3 k4 hphi] at h1
  rw [h1, ← eval_pK a b phi k1 k2 k3 k4, hK]
  grind

private def pqMinor_01_12 : ZPPoly := [
    T 0 0 1 0 1 0 (2) (1)
  ]

private theorem chk_minor_01_12 : zpSub (zpSub (zpMul pM01 pM12) (zpMul pM02 pM11)) (zpMul pqMinor_01_12 pK) = [] := rfl

private theorem minor_eq_zero_01_12 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R)
    (hphi : phi ^ 2 + phi - 1 = 0) (hK : K_quartic a b k1 k2 k3 k4 = 0) :
    M01 a b phi k1 k2 k3 k4 * M12 a b phi k1 k2 k3 k4 -
    M02 a b phi k1 k2 k3 k4 * M11 a b phi k1 k2 k3 k4 = 0 := by
  rw [eval_pM01 a b phi k1 k2 k3 k4, eval_pM12 a b phi k1 k2 k3 k4,
      eval_pM02 a b phi k1 k2 k3 k4, eval_pM11 a b phi k1 k2 k3 k4]
  have h1 := zpEval_eq_of_sub_nil a b phi k1 k2 k3 k4 _ _ chk_minor_01_12
  rw [zpEval_sub, zpEval_mul a b phi k1 k2 k3 k4 hphi, zpEval_mul a b phi k1 k2 k3 k4 hphi,
      zpEval_mul a b phi k1 k2 k3 k4 hphi] at h1
  rw [h1, ← eval_pK a b phi k1 k2 k3 k4, hK]
  grind

private def pqMinor_01_13 : ZPPoly := [
    T 0 0 1 0 0 1 (1) (-1), T 0 0 0 0 2 0 (-4) (-4), T 0 0 0 1 1 0 (-4) (-4), T 1 0 1 1 0 0 (2) (-6)
  ]

private theorem chk_minor_01_13 : zpSub (zpSub (zpMul pM01 pM13) (zpMul pM03 pM11)) (zpMul pqMinor_01_13 pK) = [] := rfl

private theorem minor_eq_zero_01_13 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R)
    (hphi : phi ^ 2 + phi - 1 = 0) (hK : K_quartic a b k1 k2 k3 k4 = 0) :
    M01 a b phi k1 k2 k3 k4 * M13 a b phi k1 k2 k3 k4 -
    M03 a b phi k1 k2 k3 k4 * M11 a b phi k1 k2 k3 k4 = 0 := by
  rw [eval_pM01 a b phi k1 k2 k3 k4, eval_pM13 a b phi k1 k2 k3 k4,
      eval_pM03 a b phi k1 k2 k3 k4, eval_pM11 a b phi k1 k2 k3 k4]
  have h1 := zpEval_eq_of_sub_nil a b phi k1 k2 k3 k4 _ _ chk_minor_01_13
  rw [zpEval_sub, zpEval_mul a b phi k1 k2 k3 k4 hphi, zpEval_mul a b phi k1 k2 k3 k4 hphi,
      zpEval_mul a b phi k1 k2 k3 k4 hphi] at h1
  rw [h1, ← eval_pK a b phi k1 k2 k3 k4, hK]
  grind

private def pqMinor_01_23 : ZPPoly := [
    T 0 0 0 1 0 1 (0) (1), T 0 0 0 0 2 0 (4) (4), T 1 0 1 0 1 0 (8) (6), T 1 0 0 2 0 0 (-4) (2)
  ]

private theorem chk_minor_01_23 : zpSub (zpSub (zpMul pM02 pM13) (zpMul pM03 pM12)) (zpMul pqMinor_01_23 pK) = [] := rfl

private theorem minor_eq_zero_01_23 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R)
    (hphi : phi ^ 2 + phi - 1 = 0) (hK : K_quartic a b k1 k2 k3 k4 = 0) :
    M02 a b phi k1 k2 k3 k4 * M13 a b phi k1 k2 k3 k4 -
    M03 a b phi k1 k2 k3 k4 * M12 a b phi k1 k2 k3 k4 = 0 := by
  rw [eval_pM02 a b phi k1 k2 k3 k4, eval_pM13 a b phi k1 k2 k3 k4,
      eval_pM03 a b phi k1 k2 k3 k4, eval_pM12 a b phi k1 k2 k3 k4]
  have h1 := zpEval_eq_of_sub_nil a b phi k1 k2 k3 k4 _ _ chk_minor_01_23
  rw [zpEval_sub, zpEval_mul a b phi k1 k2 k3 k4 hphi, zpEval_mul a b phi k1 k2 k3 k4 hphi,
      zpEval_mul a b phi k1 k2 k3 k4 hphi] at h1
  rw [h1, ← eval_pK a b phi k1 k2 k3 k4, hK]
  grind

private def pqMinor_02_02 : ZPPoly := [
    T 0 0 0 2 0 0 (1) (0)
  ]

private theorem chk_minor_02_02 : zpSub (zpSub (zpMul pM00 pM22) (zpMul pM02 pM20)) (zpMul pqMinor_02_02 pK) = [] := rfl

private theorem minor_eq_zero_02_02 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R)
    (hphi : phi ^ 2 + phi - 1 = 0) (hK : K_quartic a b k1 k2 k3 k4 = 0) :
    M00 a b phi k1 k2 k3 k4 * M22 a b phi k1 k2 k3 k4 -
    M02 a b phi k1 k2 k3 k4 * M20 a b phi k1 k2 k3 k4 = 0 := by
  rw [eval_pM00 a b phi k1 k2 k3 k4, eval_pM22 a b phi k1 k2 k3 k4,
      eval_pM02 a b phi k1 k2 k3 k4, eval_pM20 a b phi k1 k2 k3 k4]
  have h1 := zpEval_eq_of_sub_nil a b phi k1 k2 k3 k4 _ _ chk_minor_02_02
  rw [zpEval_sub, zpEval_mul a b phi k1 k2 k3 k4 hphi, zpEval_mul a b phi k1 k2 k3 k4 hphi,
      zpEval_mul a b phi k1 k2 k3 k4 hphi] at h1
  rw [h1, ← eval_pK a b phi k1 k2 k3 k4, hK]
  grind

private def pqMinor_02_03 : ZPPoly := [
    T 0 0 1 0 0 1 (0) (-1), T 0 0 0 1 1 0 (-4) (0), T 1 0 1 1 0 0 (-4) (-8)
  ]

private theorem chk_minor_02_03 : zpSub (zpSub (zpMul pM00 pM23) (zpMul pM03 pM20)) (zpMul pqMinor_02_03 pK) = [] := rfl

private theorem minor_eq_zero_02_03 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R)
    (hphi : phi ^ 2 + phi - 1 = 0) (hK : K_quartic a b k1 k2 k3 k4 = 0) :
    M00 a b phi k1 k2 k3 k4 * M23 a b phi k1 k2 k3 k4 -
    M03 a b phi k1 k2 k3 k4 * M20 a b phi k1 k2 k3 k4 = 0 := by
  rw [eval_pM00 a b phi k1 k2 k3 k4, eval_pM23 a b phi k1 k2 k3 k4,
      eval_pM03 a b phi k1 k2 k3 k4, eval_pM20 a b phi k1 k2 k3 k4]
  have h1 := zpEval_eq_of_sub_nil a b phi k1 k2 k3 k4 _ _ chk_minor_02_03
  rw [zpEval_sub, zpEval_mul a b phi k1 k2 k3 k4 hphi, zpEval_mul a b phi k1 k2 k3 k4 hphi,
      zpEval_mul a b phi k1 k2 k3 k4 hphi] at h1
  rw [h1, ← eval_pK a b phi k1 k2 k3 k4, hK]
  grind

private def pqMinor_02_12 : ZPPoly := [
    T 0 0 0 1 1 0 (-1) (-1)
  ]

private theorem chk_minor_02_12 : zpSub (zpSub (zpMul pM01 pM22) (zpMul pM02 pM21)) (zpMul pqMinor_02_12 pK) = [] := rfl

private theorem minor_eq_zero_02_12 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R)
    (hphi : phi ^ 2 + phi - 1 = 0) (hK : K_quartic a b k1 k2 k3 k4 = 0) :
    M01 a b phi k1 k2 k3 k4 * M22 a b phi k1 k2 k3 k4 -
    M02 a b phi k1 k2 k3 k4 * M21 a b phi k1 k2 k3 k4 = 0 := by
  rw [eval_pM01 a b phi k1 k2 k3 k4, eval_pM22 a b phi k1 k2 k3 k4,
      eval_pM02 a b phi k1 k2 k3 k4, eval_pM21 a b phi k1 k2 k3 k4]
  have h1 := zpEval_eq_of_sub_nil a b phi k1 k2 k3 k4 _ _ chk_minor_02_12
  rw [zpEval_sub, zpEval_mul a b phi k1 k2 k3 k4 hphi, zpEval_mul a b phi k1 k2 k3 k4 hphi,
      zpEval_mul a b phi k1 k2 k3 k4 hphi] at h1
  rw [h1, ← eval_pK a b phi k1 k2 k3 k4, hK]
  grind

private def pqMinor_02_13 : ZPPoly := [
    T 0 0 0 0 2 0 (4) (4), T 1 0 1 0 1 0 (4) (8), T 0 1 2 0 0 0 (0) (4)
  ]

private theorem chk_minor_02_13 : zpSub (zpSub (zpMul pM01 pM23) (zpMul pM03 pM21)) (zpMul pqMinor_02_13 pK) = [] := rfl

private theorem minor_eq_zero_02_13 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R)
    (hphi : phi ^ 2 + phi - 1 = 0) (hK : K_quartic a b k1 k2 k3 k4 = 0) :
    M01 a b phi k1 k2 k3 k4 * M23 a b phi k1 k2 k3 k4 -
    M03 a b phi k1 k2 k3 k4 * M21 a b phi k1 k2 k3 k4 = 0 := by
  rw [eval_pM01 a b phi k1 k2 k3 k4, eval_pM23 a b phi k1 k2 k3 k4,
      eval_pM03 a b phi k1 k2 k3 k4, eval_pM21 a b phi k1 k2 k3 k4]
  have h1 := zpEval_eq_of_sub_nil a b phi k1 k2 k3 k4 _ _ chk_minor_02_13
  rw [zpEval_sub, zpEval_mul a b phi k1 k2 k3 k4 hphi, zpEval_mul a b phi k1 k2 k3 k4 hphi,
      zpEval_mul a b phi k1 k2 k3 k4 hphi] at h1
  rw [h1, ← eval_pK a b phi k1 k2 k3 k4, hK]
  grind

private def pqMinor_02_23 : ZPPoly := [
    T 0 0 0 0 1 1 (-1) (-1), T 1 0 0 1 1 0 (-4) (-8), T 0 1 1 1 0 0 (4) (0)
  ]

private theorem chk_minor_02_23 : zpSub (zpSub (zpMul pM02 pM23) (zpMul pM03 pM22)) (zpMul pqMinor_02_23 pK) = [] := rfl

private theorem minor_eq_zero_02_23 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R)
    (hphi : phi ^ 2 + phi - 1 = 0) (hK : K_quartic a b k1 k2 k3 k4 = 0) :
    M02 a b phi k1 k2 k3 k4 * M23 a b phi k1 k2 k3 k4 -
    M03 a b phi k1 k2 k3 k4 * M22 a b phi k1 k2 k3 k4 = 0 := by
  rw [eval_pM02 a b phi k1 k2 k3 k4, eval_pM23 a b phi k1 k2 k3 k4,
      eval_pM03 a b phi k1 k2 k3 k4, eval_pM22 a b phi k1 k2 k3 k4]
  have h1 := zpEval_eq_of_sub_nil a b phi k1 k2 k3 k4 _ _ chk_minor_02_23
  rw [zpEval_sub, zpEval_mul a b phi k1 k2 k3 k4 hphi, zpEval_mul a b phi k1 k2 k3 k4 hphi,
      zpEval_mul a b phi k1 k2 k3 k4 hphi] at h1
  rw [h1, ← eval_pK a b phi k1 k2 k3 k4, hK]
  grind

private def pqMinor_03_03 : ZPPoly := [
    T 0 0 0 0 1 1 (-4) (0), T 0 0 0 1 0 1 (-4) (0), T 0 0 0 0 2 0 (16) (0), T 1 0 0 1 1 0 (-40) (0),
    T 1 0 1 0 1 0 (40) (0), T 1 0 0 2 0 0 (-40) (0), T 2 0 2 0 0 0 (20) (0)
  ]

private theorem chk_minor_03_03 : zpSub (zpSub (zpMul pM00 pM33) (zpMul pM03 pM30)) (zpMul pqMinor_03_03 pK) = [] := rfl

private theorem minor_eq_zero_03_03 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R)
    (hphi : phi ^ 2 + phi - 1 = 0) (hK : K_quartic a b k1 k2 k3 k4 = 0) :
    M00 a b phi k1 k2 k3 k4 * M33 a b phi k1 k2 k3 k4 -
    M03 a b phi k1 k2 k3 k4 * M30 a b phi k1 k2 k3 k4 = 0 := by
  rw [eval_pM00 a b phi k1 k2 k3 k4, eval_pM33 a b phi k1 k2 k3 k4,
      eval_pM03 a b phi k1 k2 k3 k4, eval_pM30 a b phi k1 k2 k3 k4]
  have h1 := zpEval_eq_of_sub_nil a b phi k1 k2 k3 k4 _ _ chk_minor_03_03
  rw [zpEval_sub, zpEval_mul a b phi k1 k2 k3 k4 hphi, zpEval_mul a b phi k1 k2 k3 k4 hphi,
      zpEval_mul a b phi k1 k2 k3 k4 hphi] at h1
  rw [h1, ← eval_pK a b phi k1 k2 k3 k4, hK]
  grind

private def pqMinor_03_12 : ZPPoly := [
    T 0 0 0 1 0 1 (0) (-1), T 1 0 1 0 1 0 (-8) (-6), T 1 0 0 2 0 0 (4) (-2), T 0 1 2 0 0 0 (-4) (-4)
  ]

private theorem chk_minor_03_12 : zpSub (zpSub (zpMul pM01 pM32) (zpMul pM02 pM31)) (zpMul pqMinor_03_12 pK) = [] := rfl

private theorem minor_eq_zero_03_12 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R)
    (hphi : phi ^ 2 + phi - 1 = 0) (hK : K_quartic a b k1 k2 k3 k4 = 0) :
    M01 a b phi k1 k2 k3 k4 * M32 a b phi k1 k2 k3 k4 -
    M02 a b phi k1 k2 k3 k4 * M31 a b phi k1 k2 k3 k4 = 0 := by
  rw [eval_pM01 a b phi k1 k2 k3 k4, eval_pM32 a b phi k1 k2 k3 k4,
      eval_pM02 a b phi k1 k2 k3 k4, eval_pM31 a b phi k1 k2 k3 k4]
  have h1 := zpEval_eq_of_sub_nil a b phi k1 k2 k3 k4 _ _ chk_minor_03_12
  rw [zpEval_sub, zpEval_mul a b phi k1 k2 k3 k4 hphi, zpEval_mul a b phi k1 k2 k3 k4 hphi,
      zpEval_mul a b phi k1 k2 k3 k4 hphi] at h1
  rw [h1, ← eval_pK a b phi k1 k2 k3 k4, hK]
  grind

private def pqMinor_03_13 : ZPPoly := [
    T 0 0 0 0 1 1 (0) (4), T 1 0 1 0 0 1 (-2) (6), T 1 0 0 0 2 0 (24) (8), T 1 0 0 1 1 0 (8) (16),
    T 0 1 1 0 1 0 (16) (0), T 0 1 1 1 0 0 (16) (0), T 2 0 1 1 0 0 (-20) (20)
  ]

private theorem chk_minor_03_13 : zpSub (zpSub (zpMul pM01 pM33) (zpMul pM03 pM31)) (zpMul pqMinor_03_13 pK) = [] := rfl

private theorem minor_eq_zero_03_13 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R)
    (hphi : phi ^ 2 + phi - 1 = 0) (hK : K_quartic a b k1 k2 k3 k4 = 0) :
    M01 a b phi k1 k2 k3 k4 * M33 a b phi k1 k2 k3 k4 -
    M03 a b phi k1 k2 k3 k4 * M31 a b phi k1 k2 k3 k4 = 0 := by
  rw [eval_pM01 a b phi k1 k2 k3 k4, eval_pM33 a b phi k1 k2 k3 k4,
      eval_pM03 a b phi k1 k2 k3 k4, eval_pM31 a b phi k1 k2 k3 k4]
  have h1 := zpEval_eq_of_sub_nil a b phi k1 k2 k3 k4 _ _ chk_minor_03_13
  rw [zpEval_sub, zpEval_mul a b phi k1 k2 k3 k4 hphi, zpEval_mul a b phi k1 k2 k3 k4 hphi,
      zpEval_mul a b phi k1 k2 k3 k4 hphi] at h1
  rw [h1, ← eval_pK a b phi k1 k2 k3 k4, hK]
  grind

private def pqMinor_03_23 : ZPPoly := [
    T 0 0 0 0 0 2 (0) (-1), T 1 0 0 1 0 1 (4) (-12), T 1 0 0 0 2 0 (-24) (-8), T 0 1 1 0 1 0 (-16) (0),
    T 2 0 1 0 1 0 (-40) (-20), T 2 0 0 2 0 0 (40) (-20), T 1 1 2 0 0 0 (-24) (-8)
  ]

private theorem chk_minor_03_23 : zpSub (zpSub (zpMul pM02 pM33) (zpMul pM03 pM32)) (zpMul pqMinor_03_23 pK) = [] := rfl

private theorem minor_eq_zero_03_23 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R)
    (hphi : phi ^ 2 + phi - 1 = 0) (hK : K_quartic a b k1 k2 k3 k4 = 0) :
    M02 a b phi k1 k2 k3 k4 * M33 a b phi k1 k2 k3 k4 -
    M03 a b phi k1 k2 k3 k4 * M32 a b phi k1 k2 k3 k4 = 0 := by
  rw [eval_pM02 a b phi k1 k2 k3 k4, eval_pM33 a b phi k1 k2 k3 k4,
      eval_pM03 a b phi k1 k2 k3 k4, eval_pM32 a b phi k1 k2 k3 k4]
  have h1 := zpEval_eq_of_sub_nil a b phi k1 k2 k3 k4 _ _ chk_minor_03_23
  rw [zpEval_sub, zpEval_mul a b phi k1 k2 k3 k4 hphi, zpEval_mul a b phi k1 k2 k3 k4 hphi,
      zpEval_mul a b phi k1 k2 k3 k4 hphi] at h1
  rw [h1, ← eval_pK a b phi k1 k2 k3 k4, hK]
  grind

private def pqMinor_12_12 : ZPPoly := [
    T 0 0 0 0 2 0 (-1) (0)
  ]

private theorem chk_minor_12_12 : zpSub (zpSub (zpMul pM11 pM22) (zpMul pM12 pM21)) (zpMul pqMinor_12_12 pK) = [] := rfl

private theorem minor_eq_zero_12_12 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R)
    (hphi : phi ^ 2 + phi - 1 = 0) (hK : K_quartic a b k1 k2 k3 k4 = 0) :
    M11 a b phi k1 k2 k3 k4 * M22 a b phi k1 k2 k3 k4 -
    M12 a b phi k1 k2 k3 k4 * M21 a b phi k1 k2 k3 k4 = 0 := by
  rw [eval_pM11 a b phi k1 k2 k3 k4, eval_pM22 a b phi k1 k2 k3 k4,
      eval_pM12 a b phi k1 k2 k3 k4, eval_pM21 a b phi k1 k2 k3 k4]
  have h1 := zpEval_eq_of_sub_nil a b phi k1 k2 k3 k4 _ _ chk_minor_12_12
  rw [zpEval_sub, zpEval_mul a b phi k1 k2 k3 k4 hphi, zpEval_mul a b phi k1 k2 k3 k4 hphi,
      zpEval_mul a b phi k1 k2 k3 k4 hphi] at h1
  rw [h1, ← eval_pK a b phi k1 k2 k3 k4, hK]
  grind

private def pqMinor_12_13 : ZPPoly := [
    T 0 0 0 0 1 1 (-2) (-1), T 1 0 0 1 1 0 (-8) (-6), T 0 1 1 1 0 0 (0) (-4), T 0 1 2 0 0 0 (0) (16),
    T 2 0 2 0 0 0 (0) (-20)
  ]

private theorem chk_minor_12_13 : zpSub (zpSub (zpMul pM11 pM23) (zpMul pM13 pM21)) (zpMul pqMinor_12_13 pK) = [] := rfl

private theorem minor_eq_zero_12_13 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R)
    (hphi : phi ^ 2 + phi - 1 = 0) (hK : K_quartic a b k1 k2 k3 k4 = 0) :
    M11 a b phi k1 k2 k3 k4 * M23 a b phi k1 k2 k3 k4 -
    M13 a b phi k1 k2 k3 k4 * M21 a b phi k1 k2 k3 k4 = 0 := by
  rw [eval_pM11 a b phi k1 k2 k3 k4, eval_pM23 a b phi k1 k2 k3 k4,
      eval_pM13 a b phi k1 k2 k3 k4, eval_pM21 a b phi k1 k2 k3 k4]
  have h1 := zpEval_eq_of_sub_nil a b phi k1 k2 k3 k4 _ _ chk_minor_12_13
  rw [zpEval_sub, zpEval_mul a b phi k1 k2 k3 k4 hphi, zpEval_mul a b phi k1 k2 k3 k4 hphi,
      zpEval_mul a b phi k1 k2 k3 k4 hphi] at h1
  rw [h1, ← eval_pK a b phi k1 k2 k3 k4, hK]
  grind

private def pqMinor_12_23 : ZPPoly := [
    T 1 0 0 0 2 0 (2) (4), T 0 1 1 0 1 0 (4) (4), T 0 1 0 2 0 0 (-4) (0), T 0 1 1 1 0 0 (16) (0),
    T 2 0 1 1 0 0 (-20) (0)
  ]

private theorem chk_minor_12_23 : zpSub (zpSub (zpMul pM12 pM23) (zpMul pM13 pM22)) (zpMul pqMinor_12_23 pK) = [] := rfl

private theorem minor_eq_zero_12_23 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R)
    (hphi : phi ^ 2 + phi - 1 = 0) (hK : K_quartic a b k1 k2 k3 k4 = 0) :
    M12 a b phi k1 k2 k3 k4 * M23 a b phi k1 k2 k3 k4 -
    M13 a b phi k1 k2 k3 k4 * M22 a b phi k1 k2 k3 k4 = 0 := by
  rw [eval_pM12 a b phi k1 k2 k3 k4, eval_pM23 a b phi k1 k2 k3 k4,
      eval_pM13 a b phi k1 k2 k3 k4, eval_pM22 a b phi k1 k2 k3 k4]
  have h1 := zpEval_eq_of_sub_nil a b phi k1 k2 k3 k4 _ _ chk_minor_12_23
  rw [zpEval_sub, zpEval_mul a b phi k1 k2 k3 k4 hphi, zpEval_mul a b phi k1 k2 k3 k4 hphi,
      zpEval_mul a b phi k1 k2 k3 k4 hphi] at h1
  rw [h1, ← eval_pK a b phi k1 k2 k3 k4, hK]
  grind

private def pqMinor_13_13 : ZPPoly := [
    T 0 0 0 0 0 2 (-1) (0), T 0 1 0 1 1 0 (-16) (0), T 0 1 1 0 1 0 (64) (0), T 2 0 1 0 1 0 (-80) (0),
    T 0 1 0 2 0 0 (-16) (0), T 2 0 0 2 0 0 (20) (0), T 0 1 1 1 0 0 (64) (0), T 2 0 1 1 0 0 (-80) (0)
  ]

private theorem chk_minor_13_13 : zpSub (zpSub (zpMul pM11 pM33) (zpMul pM13 pM31)) (zpMul pqMinor_13_13 pK) = [] := rfl

private theorem minor_eq_zero_13_13 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R)
    (hphi : phi ^ 2 + phi - 1 = 0) (hK : K_quartic a b k1 k2 k3 k4 = 0) :
    M11 a b phi k1 k2 k3 k4 * M33 a b phi k1 k2 k3 k4 -
    M13 a b phi k1 k2 k3 k4 * M31 a b phi k1 k2 k3 k4 = 0 := by
  rw [eval_pM11 a b phi k1 k2 k3 k4, eval_pM33 a b phi k1 k2 k3 k4,
      eval_pM13 a b phi k1 k2 k3 k4, eval_pM31 a b phi k1 k2 k3 k4]
  have h1 := zpEval_eq_of_sub_nil a b phi k1 k2 k3 k4 _ _ chk_minor_13_13
  rw [zpEval_sub, zpEval_mul a b phi k1 k2 k3 k4 hphi, zpEval_mul a b phi k1 k2 k3 k4 hphi,
      zpEval_mul a b phi k1 k2 k3 k4 hphi] at h1
  rw [h1, ← eval_pK a b phi k1 k2 k3 k4, hK]
  grind

private def pqMinor_13_23 : ZPPoly := [
    T 1 0 0 0 1 1 (-2) (6), T 0 1 1 0 0 1 (0) (4), T 0 1 0 1 1 0 (16) (0), T 2 0 0 1 1 0 (-20) (20),
    T 0 1 1 0 1 0 (-64) (0), T 2 0 1 0 1 0 (80) (0), T 1 1 1 1 0 0 (8) (16), T 1 1 2 0 0 0 (-96) (-32),
    T 3 0 2 0 0 0 (120) (40)
  ]

private theorem chk_minor_13_23 : zpSub (zpSub (zpMul pM12 pM33) (zpMul pM13 pM32)) (zpMul pqMinor_13_23 pK) = [] := rfl

private theorem minor_eq_zero_13_23 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R)
    (hphi : phi ^ 2 + phi - 1 = 0) (hK : K_quartic a b k1 k2 k3 k4 = 0) :
    M12 a b phi k1 k2 k3 k4 * M33 a b phi k1 k2 k3 k4 -
    M13 a b phi k1 k2 k3 k4 * M32 a b phi k1 k2 k3 k4 = 0 := by
  rw [eval_pM12 a b phi k1 k2 k3 k4, eval_pM33 a b phi k1 k2 k3 k4,
      eval_pM13 a b phi k1 k2 k3 k4, eval_pM32 a b phi k1 k2 k3 k4]
  have h1 := zpEval_eq_of_sub_nil a b phi k1 k2 k3 k4 _ _ chk_minor_13_23
  rw [zpEval_sub, zpEval_mul a b phi k1 k2 k3 k4 hphi, zpEval_mul a b phi k1 k2 k3 k4 hphi,
      zpEval_mul a b phi k1 k2 k3 k4 hphi] at h1
  rw [h1, ← eval_pK a b phi k1 k2 k3 k4, hK]
  grind

private def pqMinor_23_23 : ZPPoly := [
    T 0 1 0 1 0 1 (-4) (0), T 0 1 1 0 0 1 (16) (0), T 2 0 1 0 0 1 (-20) (0), T 2 0 0 0 2 0 (20) (0),
    T 1 1 1 0 1 0 (40) (0), T 1 1 0 2 0 0 (-40) (0), T 1 1 1 1 0 0 (160) (0), T 3 0 1 1 0 0 (-200) (0),
    T 0 2 2 0 0 0 (16) (0)
  ]

private theorem chk_minor_23_23 : zpSub (zpSub (zpMul pM22 pM33) (zpMul pM23 pM32)) (zpMul pqMinor_23_23 pK) = [] := rfl

private theorem minor_eq_zero_23_23 {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R)
    (hphi : phi ^ 2 + phi - 1 = 0) (hK : K_quartic a b k1 k2 k3 k4 = 0) :
    M22 a b phi k1 k2 k3 k4 * M33 a b phi k1 k2 k3 k4 -
    M23 a b phi k1 k2 k3 k4 * M32 a b phi k1 k2 k3 k4 = 0 := by
  rw [eval_pM22 a b phi k1 k2 k3 k4, eval_pM33 a b phi k1 k2 k3 k4,
      eval_pM23 a b phi k1 k2 k3 k4, eval_pM32 a b phi k1 k2 k3 k4]
  have h1 := zpEval_eq_of_sub_nil a b phi k1 k2 k3 k4 _ _ chk_minor_23_23
  rw [zpEval_sub, zpEval_mul a b phi k1 k2 k3 k4 hphi, zpEval_mul a b phi k1 k2 k3 k4 hphi,
      zpEval_mul a b phi k1 k2 k3 k4 hphi] at h1
  rw [h1, ← eval_pK a b phi k1 k2 k3 k4, hK]
  grind

private theorem hphi_conj {R : Type} [CommRing R] {phi : R} (hphi : phi ^ 2 + phi - 1 = 0) :
    (-1 - phi) ^ 2 + (-1 - phi) - 1 = 0 := by grind

private theorem fin4_ordered_pairs (a b : Fin 4) (hab : a.val < b.val) :
    (a = ⟨0, by decide⟩ ∧ b = ⟨1, by decide⟩) ∨
    (a = ⟨0, by decide⟩ ∧ b = ⟨2, by decide⟩) ∨
    (a = ⟨0, by decide⟩ ∧ b = ⟨3, by decide⟩) ∨
    (a = ⟨1, by decide⟩ ∧ b = ⟨2, by decide⟩) ∨
    (a = ⟨1, by decide⟩ ∧ b = ⟨3, by decide⟩) ∨
    (a = ⟨2, by decide⟩ ∧ b = ⟨3, by decide⟩) := by
  rcases a with ⟨av, ha⟩
  rcases b with ⟨bv, hb⟩
  have hlt : av < bv := hab
  have hcases : (av = 0 ∧ bv = 1) ∨ (av = 0 ∧ bv = 2) ∨ (av = 0 ∧ bv = 3) ∨
                (av = 1 ∧ bv = 2) ∨ (av = 1 ∧ bv = 3) ∨ (av = 2 ∧ bv = 3) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp

private theorem minor_ordered_zero {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R)
    (hphi : phi ^ 2 + phi - 1 = 0) (hK : K_quartic a b k1 k2 k3 k4 = 0)
    (i r j s : Fin 4) (hir : i.val < r.val) (hjs : j.val < s.val) :
    M_mat a b phi k1 k2 k3 k4 i j * M_mat a b phi k1 k2 k3 k4 r s -
    M_mat a b phi k1 k2 k3 k4 i s * M_mat a b phi k1 k2 k3 k4 r j = 0 := by
  have hIR := fin4_ordered_pairs i r hir
  have hJS := fin4_ordered_pairs j s hjs
  rcases hIR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases hJS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact minor_eq_zero_01_01 a b phi k1 k2 k3 k4 hphi hK
  · exact minor_eq_zero_01_02 a b phi k1 k2 k3 k4 hphi hK
  · exact minor_eq_zero_01_03 a b phi k1 k2 k3 k4 hphi hK
  · exact minor_eq_zero_01_12 a b phi k1 k2 k3 k4 hphi hK
  · exact minor_eq_zero_01_13 a b phi k1 k2 k3 k4 hphi hK
  · exact minor_eq_zero_01_23 a b phi k1 k2 k3 k4 hphi hK
  · rw [kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨0, by decide⟩ ⟨0, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨1, by decide⟩ ⟨2, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨1, by decide⟩ ⟨0, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨0, by decide⟩ ⟨2, by decide⟩]
    have h := minor_eq_zero_01_02 a b (-1 - phi) k1 k2 k3 k4 (hphi_conj hphi) hK
    unfold M_mat; grind
  · exact minor_eq_zero_02_02 a b phi k1 k2 k3 k4 hphi hK
  · exact minor_eq_zero_02_03 a b phi k1 k2 k3 k4 hphi hK
  · exact minor_eq_zero_02_12 a b phi k1 k2 k3 k4 hphi hK
  · exact minor_eq_zero_02_13 a b phi k1 k2 k3 k4 hphi hK
  · exact minor_eq_zero_02_23 a b phi k1 k2 k3 k4 hphi hK
  · rw [kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨0, by decide⟩ ⟨0, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨1, by decide⟩ ⟨3, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨1, by decide⟩ ⟨0, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨0, by decide⟩ ⟨3, by decide⟩]
    have h := minor_eq_zero_01_03 a b (-1 - phi) k1 k2 k3 k4 (hphi_conj hphi) hK
    unfold M_mat; grind
  · rw [kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨0, by decide⟩ ⟨0, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨2, by decide⟩ ⟨3, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨2, by decide⟩ ⟨0, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨0, by decide⟩ ⟨3, by decide⟩]
    have h := minor_eq_zero_02_03 a b (-1 - phi) k1 k2 k3 k4 (hphi_conj hphi) hK
    unfold M_mat; grind
  · exact minor_eq_zero_03_03 a b phi k1 k2 k3 k4 hphi hK
  · exact minor_eq_zero_03_12 a b phi k1 k2 k3 k4 hphi hK
  · exact minor_eq_zero_03_13 a b phi k1 k2 k3 k4 hphi hK
  · exact minor_eq_zero_03_23 a b phi k1 k2 k3 k4 hphi hK
  · rw [kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨0, by decide⟩ ⟨1, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨1, by decide⟩ ⟨2, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨1, by decide⟩ ⟨1, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨0, by decide⟩ ⟨2, by decide⟩]
    have h := minor_eq_zero_01_12 a b (-1 - phi) k1 k2 k3 k4 (hphi_conj hphi) hK
    unfold M_mat; grind
  · rw [kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨0, by decide⟩ ⟨1, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨2, by decide⟩ ⟨2, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨2, by decide⟩ ⟨1, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨0, by decide⟩ ⟨2, by decide⟩]
    have h := minor_eq_zero_02_12 a b (-1 - phi) k1 k2 k3 k4 (hphi_conj hphi) hK
    unfold M_mat; grind
  · rw [kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨0, by decide⟩ ⟨1, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨3, by decide⟩ ⟨2, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨3, by decide⟩ ⟨1, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨0, by decide⟩ ⟨2, by decide⟩]
    have h := minor_eq_zero_03_12 a b (-1 - phi) k1 k2 k3 k4 (hphi_conj hphi) hK
    unfold M_mat; grind
  · exact minor_eq_zero_12_12 a b phi k1 k2 k3 k4 hphi hK
  · exact minor_eq_zero_12_13 a b phi k1 k2 k3 k4 hphi hK
  · exact minor_eq_zero_12_23 a b phi k1 k2 k3 k4 hphi hK
  · rw [kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨0, by decide⟩ ⟨1, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨1, by decide⟩ ⟨3, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨1, by decide⟩ ⟨1, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨0, by decide⟩ ⟨3, by decide⟩]
    have h := minor_eq_zero_01_13 a b (-1 - phi) k1 k2 k3 k4 (hphi_conj hphi) hK
    unfold M_mat; grind
  · rw [kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨0, by decide⟩ ⟨1, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨2, by decide⟩ ⟨3, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨2, by decide⟩ ⟨1, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨0, by decide⟩ ⟨3, by decide⟩]
    have h := minor_eq_zero_02_13 a b (-1 - phi) k1 k2 k3 k4 (hphi_conj hphi) hK
    unfold M_mat; grind
  · rw [kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨0, by decide⟩ ⟨1, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨3, by decide⟩ ⟨3, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨3, by decide⟩ ⟨1, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨0, by decide⟩ ⟨3, by decide⟩]
    have h := minor_eq_zero_03_13 a b (-1 - phi) k1 k2 k3 k4 (hphi_conj hphi) hK
    unfold M_mat; grind
  · rw [kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨1, by decide⟩ ⟨1, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨2, by decide⟩ ⟨3, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨2, by decide⟩ ⟨1, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨1, by decide⟩ ⟨3, by decide⟩]
    have h := minor_eq_zero_12_13 a b (-1 - phi) k1 k2 k3 k4 (hphi_conj hphi) hK
    unfold M_mat; grind
  · exact minor_eq_zero_13_13 a b phi k1 k2 k3 k4 hphi hK
  · exact minor_eq_zero_13_23 a b phi k1 k2 k3 k4 hphi hK
  · rw [kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨0, by decide⟩ ⟨2, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨1, by decide⟩ ⟨3, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨1, by decide⟩ ⟨2, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨0, by decide⟩ ⟨3, by decide⟩]
    have h := minor_eq_zero_01_23 a b (-1 - phi) k1 k2 k3 k4 (hphi_conj hphi) hK
    unfold M_mat; grind
  · rw [kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨0, by decide⟩ ⟨2, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨2, by decide⟩ ⟨3, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨2, by decide⟩ ⟨2, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨0, by decide⟩ ⟨3, by decide⟩]
    have h := minor_eq_zero_02_23 a b (-1 - phi) k1 k2 k3 k4 (hphi_conj hphi) hK
    unfold M_mat; grind
  · rw [kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨0, by decide⟩ ⟨2, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨3, by decide⟩ ⟨3, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨3, by decide⟩ ⟨2, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨0, by decide⟩ ⟨3, by decide⟩]
    have h := minor_eq_zero_03_23 a b (-1 - phi) k1 k2 k3 k4 (hphi_conj hphi) hK
    unfold M_mat; grind
  · rw [kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨1, by decide⟩ ⟨2, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨2, by decide⟩ ⟨3, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨2, by decide⟩ ⟨2, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨1, by decide⟩ ⟨3, by decide⟩]
    have h := minor_eq_zero_12_23 a b (-1 - phi) k1 k2 k3 k4 (hphi_conj hphi) hK
    unfold M_mat; grind
  · rw [kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨1, by decide⟩ ⟨2, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨3, by decide⟩ ⟨3, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨3, by decide⟩ ⟨2, by decide⟩,
        kummer_M_galois_transpose a b phi k1 k2 k3 k4 ⟨1, by decide⟩ ⟨3, by decide⟩]
    have h := minor_eq_zero_13_23 a b (-1 - phi) k1 k2 k3 k4 (hphi_conj hphi) hK
    unfold M_mat; grind
  · exact minor_eq_zero_23_23 a b phi k1 k2 k3 k4 hphi hK

/-- Theorem 3 (Rank-1 on the Kummer quartic):
    Every 2x2 minor M_{i,j}*M_{r,s} - M_{i,s}*M_{r,j} vanishes identically modulo
    the ideal (K(a, b, k), phi^2 + phi - 1) over ANY CommRing R! -/
theorem kummer_M_rank1_on_quartic {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R)
    (hphi : phi ^ 2 + phi - 1 = 0)
    (hK : K_quartic a b k1 k2 k3 k4 = 0)
    (i r j s : Fin 4) :
    M_mat a b phi k1 k2 k3 k4 i j * M_mat a b phi k1 k2 k3 k4 r s -
    M_mat a b phi k1 k2 k3 k4 i s * M_mat a b phi k1 k2 k3 k4 r j = 0 := by
  by_cases hir_eq : i.val = r.val
  · have : i = r := Fin.ext hir_eq; subst this; grind
  · by_cases hjs_eq : j.val = s.val
    · have : j = s := Fin.ext hjs_eq; subst this; grind
    · by_cases hir_lt : i.val < r.val
      · by_cases hjs_lt : j.val < s.val
        · exact minor_ordered_zero a b phi k1 k2 k3 k4 hphi hK i r j s hir_lt hjs_lt
        · have h := minor_ordered_zero a b phi k1 k2 k3 k4 hphi hK i r s j hir_lt (by omega)
          grind
      · by_cases hjs_lt : j.val < s.val
        · have h := minor_ordered_zero a b phi k1 k2 k3 k4 hphi hK r i j s (by omega) hjs_lt
          grind
        · have h := minor_ordered_zero a b phi k1 k2 k3 k4 hphi hK r i s j (by omega) (by omega)
          grind

-- ============================================================================
-- THEOREM 4: KUMMER QUARTIC PRESERVATION K(M_0(k)) = Q(k) * K(k) = 0
-- ============================================================================

private def pm0_2 : ZPPoly := [
    T 0 0 4 0 0 2 (1) (0), T 0 0 2 2 1 1 (-8) (0), T 0 0 3 1 1 1 (8) (0), T 0 0 2 3 0 1 (-8) (0),
    T 1 0 4 1 0 1 (20) (0), T 0 0 0 4 2 0 (16) (0), T 0 0 1 3 2 0 (-32) (0), T 0 0 2 2 2 0 (16) (0),
    T 0 0 0 5 1 0 (32) (0), T 0 0 1 4 1 0 (-32) (0), T 1 0 2 3 1 0 (-80) (0), T 1 0 3 2 1 0 (80) (0),
    T 0 0 0 6 0 0 (16) (0), T 1 0 2 4 0 0 (-80) (0), T 2 0 4 2 0 0 (100) (0)
  ]

private def pm1_2 : ZPPoly := [
    T 0 0 2 2 0 2 (2) (-3), T 0 0 1 2 2 1 (0) (-8), T 0 0 2 1 2 1 (8) (0), T 0 0 1 3 1 1 (0) (-8),
    T 1 0 3 1 1 1 (16) (-8), T 1 0 2 3 0 1 (16) (-28), T 0 1 4 1 0 1 (8) (-8), T 0 0 0 2 4 0 (32) (16),
    T 0 0 1 1 4 0 (-96) (-64), T 0 0 2 0 4 0 (80) (48), T 0 0 0 3 3 0 (64) (32), T 0 0 1 2 3 0 (-96) (-64),
    T 1 0 2 1 3 0 (-128) (-96), T 1 0 3 0 3 0 (224) (128), T 0 0 0 4 2 0 (32) (16), T 1 0 1 3 2 0 (32) (-16),
    T 1 0 2 2 2 0 (-144) (-128), T 0 1 3 1 2 0 (-32) (-32), T 0 1 4 0 2 0 (64) (32), T 2 0 4 0 2 0 (160) (80),
    T 1 0 1 4 1 0 (32) (-16), T 0 1 3 2 1 0 (-32) (-32), T 2 0 3 2 1 0 (0) (-80), T 1 1 5 0 1 0 (96) (32),
    T 2 0 2 4 0 0 (40) (-60), T 1 1 4 2 0 0 (16) (-48), T 0 2 6 0 0 0 (16) (0)
  ]

private def pm2_2 : ZPPoly := [
    T 0 0 2 0 2 2 (5) (3), T 0 0 1 2 1 2 (-2) (-2), T 0 0 0 4 0 2 (1) (-1), T 0 0 1 1 3 1 (-24) (-16),
    T 0 0 0 3 2 1 (8) (0), T 1 0 2 1 2 1 (12) (4), T 1 0 1 3 1 1 (16) (-8), T 0 1 3 1 1 1 (-24) (-16),
    T 1 0 0 5 0 1 (4) (-12), T 0 1 2 3 0 1 (8) (0), T 0 0 0 2 4 0 (32) (16), T 1 0 1 2 3 0 (-16) (-32),
    T 1 0 0 4 2 0 (-16) (-32), T 0 1 2 2 2 0 (64) (32), T 2 0 2 2 2 0 (20) (-20), T 2 0 1 4 1 0 (40) (-40),
    T 1 1 3 2 1 0 (-16) (-32), T 2 0 0 6 0 0 (20) (-20), T 1 1 2 4 0 0 (-16) (-32), T 0 2 4 2 0 0 (32) (16)
  ]

private def pm3_2 : ZPPoly := [
    T 0 0 2 0 0 4 (2) (-3), T 0 0 1 0 2 3 (0) (-8), T 0 0 1 1 1 3 (-8) (8), T 1 0 2 1 0 3 (40) (-60),
    T 0 0 0 0 4 2 (32) (16), T 0 0 0 1 3 2 (32) (32), T 0 0 1 0 3 2 (0) (32), T 0 0 0 2 2 2 (16) (0),
    T 1 0 1 1 2 2 (32) (-176), T 1 0 2 0 2 2 (-16) (128), T 1 0 1 2 1 2 (-96) (48), T 0 1 2 1 1 2 (32) (-32),
    T 0 1 3 0 1 2 (-32) (64), T 2 0 3 0 1 2 (0) (80), T 0 1 2 2 0 2 (32) (-32), T 2 0 2 2 0 2 (280) (-460),
    T 1 1 4 0 0 2 (-16) (48), T 0 0 0 0 5 1 (-256) (-128), T 1 0 0 1 4 1 (384) (128), T 0 0 0 1 4 1 (-128) (-128),
    T 1 0 1 0 4 1 (-832) (-384), T 1 0 0 2 3 1 (576) (512), T 0 1 1 1 3 1 (-128) (-128), T 1 0 1 1 3 1 (-384) (-128),
    T 0 1 2 0 3 1 (-128) (0), T 2 0 2 0 3 1 (-640) (-320), T 1 0 0 3 2 1 (256) (192), T 0 1 1 2 2 1 (-256) (-128),
    T 2 0 1 2 2 1 (640) (-960), T 0 1 2 1 2 1 (0) (-128), T 2 0 2 1 2 1 (-480) (960), T 1 1 3 0 2 1 (-192) (-64),
    T 0 1 1 3 1 1 (-128) (0), T 2 0 1 3 1 1 (-160) (0), T 1 1 2 2 1 1 (320) (-320), T 1 1 3 1 1 1 (-384) (512),
    T 3 0 3 1 1 1 (0) (800), T 1 1 2 3 0 1 (320) (-320), T 3 0 2 3 0 1 (800) (-1600), T 2 1 4 1 0 1 (-160) (480),
    T 0 0 0 0 6 0 (512) (256), T 1 0 0 1 5 0 (-1536) (-512), T 1 0 1 0 5 0 (3328) (1536), T 2 0 0 2 4 0 (1280) (0),
    T 1 0 0 2 4 0 (-1792) (-1024), T 0 1 1 1 4 0 (512) (512), T 2 0 1 1 4 0 (-5120) (-1280), T 0 1 2 0 4 0 (512) (0),
    T 2 0 2 0 4 0 (8000) (3520), T 2 0 0 3 3 0 (2560) (1280), T 1 1 1 2 3 0 (-512) (-1024), T 0 1 1 2 3 0 (512) (512),
    T 2 0 1 2 3 0 (-7040) (-3200), T 1 1 2 1 3 0 (512) (2304), T 3 0 2 1 3 0 (-3840) (-1280), T 1 1 3 0 3 0 (2560) (0),
    T 3 0 3 0 3 0 (8320) (3840), T 2 0 0 4 2 0 (1600) (960), T 1 1 1 3 2 0 (-1536) (-1792), T 3 0 1 3 2 0 (2560) (-1280),
    T 0 2 2 2 2 0 (256) (0), T 1 1 2 2 2 0 (768) (1536), T 3 0 2 2 2 0 (-8960) (-1920), T 0 2 3 1 2 0 (0) (512),
    T 2 1 3 1 2 0 (0) (1280), T 0 2 4 0 2 0 (256) (-256), T 2 1 4 0 2 0 (3840) (640), T 4 0 4 0 2 0 (3200) (1600),
    T 1 1 1 4 1 0 (-1024) (-768), T 3 0 1 4 1 0 (1920) (640), T 0 2 2 3 1 0 (512) (0), T 2 1 2 3 1 0 (0) (-1280),
    T 0 2 3 2 1 0 (0) (512), T 2 1 3 2 1 0 (-1280) (1920), T 4 0 3 2 1 0 (-3200) (0), T 1 2 4 1 1 0 (256) (512),
    T 1 2 5 0 1 0 (512) (-256), T 3 1 5 0 1 0 (1920) (640), T 0 2 2 4 0 0 (256) (0), T 2 1 2 4 0 0 (0) (-1280),
    T 4 0 2 4 0 0 (1600) (-1600), T 1 2 4 2 0 0 (256) (512), T 3 1 4 2 0 0 (-1280) (640), T 2 2 6 0 0 0 (320) (0)
  ]

private def pm0_3 : ZPPoly := [
    T 0 0 6 0 0 3 (1) (0), T 0 0 4 2 1 2 (-12) (0), T 0 0 5 1 1 2 (12) (0), T 0 0 4 3 0 2 (-12) (0),
    T 1 0 6 1 0 2 (30) (0), T 0 0 2 4 2 1 (48) (0), T 0 0 3 3 2 1 (-96) (0), T 0 0 4 2 2 1 (48) (0),
    T 0 0 2 5 1 1 (96) (0), T 0 0 3 4 1 1 (-96) (0), T 1 0 4 3 1 1 (-240) (0), T 1 0 5 2 1 1 (240) (0),
    T 0 0 2 6 0 1 (48) (0), T 1 0 4 4 0 1 (-240) (0), T 2 0 6 2 0 1 (300) (0), T 0 0 0 6 3 0 (-64) (0),
    T 0 0 1 5 3 0 (192) (0), T 0 0 2 4 3 0 (-192) (0), T 0 0 3 3 3 0 (64) (0), T 0 0 0 7 2 0 (-192) (0),
    T 0 0 1 6 2 0 (384) (0), T 1 0 2 5 2 0 (480) (0), T 0 0 2 5 2 0 (-192) (0), T 1 0 3 4 2 0 (-960) (0),
    T 1 0 4 3 2 0 (480) (0), T 0 0 0 8 1 0 (-192) (0), T 0 0 1 7 1 0 (192) (0), T 1 0 2 6 1 0 (960) (0),
    T 1 0 3 5 1 0 (-960) (0), T 2 0 4 4 1 0 (-1200) (0), T 2 0 5 3 1 0 (1200) (0), T 0 0 0 9 0 0 (-64) (0),
    T 1 0 2 7 0 0 (480) (0), T 2 0 4 5 0 0 (-1200) (0), T 3 0 6 3 0 0 (1000) (0)
  ]

private def pm1_3 : ZPPoly := [
    T 0 0 3 3 0 3 (-5) (8), T 0 0 2 3 2 2 (-12) (24), T 0 0 3 2 2 2 (-12) (12), T 0 0 2 4 1 2 (-12) (24),
    T 1 0 4 2 1 2 (-36) (48), T 1 0 3 4 0 2 (-66) (108), T 0 1 5 2 0 2 (-24) (36), T 0 0 1 3 4 1 (-48) (0),
    T 0 0 2 2 4 1 (96) (96), T 0 0 3 1 4 1 (-96) (-48), T 0 0 1 4 3 1 (-96) (0), T 0 0 2 3 3 1 (96) (96),
    T 1 0 3 2 3 1 (96) (192), T 1 0 4 1 3 1 (-288) (-96), T 0 0 1 5 2 1 (-48) (0), T 1 0 2 4 2 1 (-144) (192),
    T 1 0 3 3 2 1 (48) (336), T 0 1 4 2 2 1 (0) (96), T 0 1 5 1 2 1 (-96) (0), T 2 0 5 1 2 1 (-240) (0),
    T 1 0 2 5 1 1 (-144) (192), T 0 1 4 3 1 1 (0) (96), T 2 0 4 3 1 1 (-240) (480), T 1 1 6 1 1 1 (-192) (96),
    T 2 0 3 5 0 1 (-300) (480), T 1 1 5 3 0 1 (-192) (336), T 0 2 7 1 0 1 (-48) (48), T 0 0 0 3 6 0 (192) (128),
    T 0 0 1 2 6 0 (-960) (-576), T 0 0 2 1 6 0 (1536) (960), T 0 0 3 0 6 0 (-832) (-512), T 0 0 0 4 5 0 (576) (384),
    T 0 0 1 3 5 0 (-1920) (-1152), T 1 0 2 2 5 0 (-1344) (-768), T 0 0 2 2 5 0 (1536) (960), T 1 0 3 1 5 0 (4224) (2688),
    T 1 0 4 0 5 0 (-3456) (-2112), T 0 0 0 5 4 0 (576) (384), T 1 0 1 4 4 0 (96) (192), T 0 0 1 4 4 0 (-960) (-576),
    T 1 0 2 3 4 0 (-3264) (-1728), T 0 1 3 2 4 0 (-384) (-192), T 1 0 3 2 4 0 (4608) (2976), T 0 1 4 1 4 0 (1152) (768),
    T 2 0 4 1 4 0 (2880) (1920), T 0 1 5 0 4 0 (-960) (-576), T 2 0 5 0 4 0 (-4800) (-2880), T 0 0 0 6 3 0 (192) (128),
    T 1 0 1 5 3 0 (192) (384), T 1 0 2 4 3 0 (-1920) (-960), T 0 1 3 3 3 0 (-768) (-384), T 2 0 3 3 3 0 (-960) (0),
    T 0 1 4 2 3 0 (1152) (768), T 2 0 4 2 3 0 (3840) (2880), T 1 1 5 1 3 0 (1536) (1152), T 1 1 6 0 3 0 (-2688) (-1536),
    T 3 0 6 0 3 0 (-2240) (-1280), T 1 0 1 6 2 0 (96) (192), T 2 0 2 5 2 0 (-240) (480), T 0 1 3 4 2 0 (-384) (-192),
    T 2 0 3 4 2 0 (-1200) (240), T 1 1 4 3 2 0 (-384) (192), T 1 1 5 2 2 0 (1728) (1536), T 3 0 5 2 2 0 (480) (960),
    T 0 2 6 1 2 0 (192) (192), T 0 2 7 0 2 0 (-384) (-192), T 2 1 7 0 2 0 (-1920) (-960), T 2 0 2 6 1 0 (-240) (480),
    T 1 1 4 4 1 0 (-384) (192), T 3 0 4 4 1 0 (-720) (960), T 0 2 6 2 1 0 (192) (192), T 2 1 6 2 1 0 (0) (960),
    T 1 2 8 0 1 0 (-576) (-192), T 3 0 3 6 0 0 (-440) (720), T 2 1 5 4 0 0 (-480) (720), T 1 2 7 2 0 0 (-96) (288),
    T 0 3 9 0 0 0 (-64) (0)
  ]

private def pm2_3 : ZPPoly := [
    T 0 0 3 0 3 3 (13) (8), T 0 0 2 2 2 3 (-9) (-6), T 0 0 1 4 1 3 (3) (0), T 0 0 0 6 0 3 (1) (-2),
    T 0 0 2 1 4 2 (-96) (-60), T 0 0 1 3 3 2 (48) (24), T 1 0 3 1 3 2 (42) (24), T 0 0 0 5 2 2 (0) (-12),
    T 1 0 2 3 2 2 (30) (0), T 0 1 4 1 2 2 (-96) (-60), T 1 0 1 5 1 2 (6) (-48), T 0 1 3 3 1 2 (48) (24),
    T 1 0 0 7 0 2 (18) (-24), T 0 1 2 5 0 2 (0) (-12), T 0 0 1 2 5 1 (240) (144), T 0 0 0 4 4 1 (-48) (-48),
    T 1 0 2 2 4 1 (-192) (-144), T 1 0 1 4 3 1 (-96) (-192), T 0 1 3 2 3 1 (480) (288), T 2 0 3 2 3 1 (60) (0),
    T 1 0 0 6 2 1 (96) (-48), T 0 1 2 4 2 1 (-96) (-96), T 2 0 2 4 2 1 (180) (-120), T 1 1 4 2 2 1 (-192) (-144),
    T 2 0 1 6 1 1 (180) (-240), T 1 1 3 4 1 1 (-96) (-192), T 0 2 5 2 1 1 (240) (144), T 2 0 0 8 0 1 (60) (-120),
    T 1 1 2 6 0 1 (96) (-48), T 0 2 4 4 0 1 (-48) (-48), T 0 0 0 3 6 0 (-192) (-128), T 1 0 1 3 5 0 (288) (96),
    T 1 0 0 5 4 0 (288) (96), T 0 1 2 3 4 0 (-576) (-384), T 2 0 2 3 4 0 (0) (-240), T 2 0 1 5 3 0 (0) (-480),
    T 1 1 3 3 3 0 (576) (192), T 3 0 3 3 3 0 (120) (-160), T 2 0 0 7 2 0 (0) (-240), T 1 1 2 5 2 0 (576) (192),
    T 3 0 2 5 2 0 (360) (-480), T 0 2 4 3 2 0 (-576) (-384), T 2 1 4 3 2 0 (0) (-240), T 3 0 1 7 1 0 (360) (-480),
    T 2 1 3 5 1 0 (0) (-480), T 1 2 5 3 1 0 (288) (96), T 3 0 0 9 0 0 (120) (-160), T 2 1 2 7 0 0 (0) (-240),
    T 1 2 4 5 0 0 (288) (96), T 0 3 6 3 0 0 (-192) (-128)
  ]

private def pm0m2 : ZPPoly := [
    T 0 0 3 0 1 2 (2) (1), T 0 0 2 2 0 2 (0) (-1), T 0 0 1 2 2 1 (-8) (-4), T 0 0 2 1 2 1 (4) (0),
    T 0 0 0 4 1 1 (0) (4), T 0 0 1 3 1 1 (-8) (-8), T 1 0 3 1 1 1 (24) (8), T 0 0 0 5 0 1 (0) (4),
    T 1 0 2 3 0 1 (4) (-12), T 0 1 4 1 0 1 (-4) (-4), T 0 0 0 3 3 0 (16) (16), T 0 0 1 2 3 0 (-16) (-16),
    T 0 0 0 4 2 0 (16) (16), T 1 0 1 3 2 0 (-16) (8), T 1 0 2 2 2 0 (-24) (-48), T 1 0 0 5 1 0 (-16) (8),
    T 0 1 2 3 1 0 (16) (16), T 0 1 3 2 1 0 (-16) (-16), T 2 0 3 2 1 0 (40) (-20), T 1 0 0 6 0 0 (-16) (8),
    T 0 1 2 4 0 0 (16) (16), T 2 0 2 4 0 0 (40) (-20), T 1 1 4 2 0 0 (-40) (-40)
  ]

private def pm1m2 : ZPPoly := [
    T 0 0 2 1 1 2 (-1) (0), T 0 0 1 3 0 2 (-1) (2), T 0 0 1 1 3 1 (12) (8), T 0 0 2 0 3 1 (-20) (-12),
    T 0 0 0 3 2 1 (-4) (0), T 0 0 1 2 2 1 (16) (16), T 1 0 3 0 2 1 (-28) (-16), T 0 0 0 4 1 1 (-4) (0),
    T 1 0 2 2 1 1 (0) (20), T 0 1 4 0 1 1 (-8) (-4), T 1 0 1 4 0 1 (-12) (16), T 0 1 3 2 0 1 (0) (8),
    T 0 0 0 2 4 0 (-32) (-16), T 0 0 1 1 4 0 (48) (32), T 0 0 0 3 3 0 (-32) (-16), T 1 0 1 2 3 0 (8) (16),
    T 1 0 2 1 3 0 (40) (40), T 1 0 0 4 2 0 (8) (16), T 1 0 1 3 2 0 (-32) (16), T 0 1 2 2 2 0 (-32) (-16),
    T 0 1 3 1 2 0 (64) (48), T 2 0 3 1 2 0 (-40) (0), T 1 0 0 5 1 0 (8) (16), T 0 1 2 3 1 0 (-32) (-16),
    T 2 0 2 3 1 0 (-60) (40), T 1 1 4 1 1 0 (48) (56), T 2 0 1 5 0 0 (-20) (40), T 1 1 3 3 0 0 (-32) (16),
    T 0 2 5 1 0 0 (16) (16)
  ]

private def pK2_m : ZPPoly := [
    T 0 0 3 0 1 2 (-8) (-4), T 0 0 2 2 0 2 (2) (1), T 0 0 1 2 2 1 (32) (8), T 0 0 2 1 2 1 (-8) (0),
    T 0 0 0 4 1 1 (0) (-16), T 0 0 1 3 1 1 (32) (24), T 1 0 3 1 1 1 (-80) (-40), T 0 0 0 5 0 1 (0) (-16),
    T 1 0 2 3 0 1 (0) (20), T 0 1 4 1 0 1 (24) (8), T 0 0 0 2 4 0 (32) (16), T 0 0 1 1 4 0 (-96) (-64),
    T 0 0 2 0 4 0 (80) (48), T 0 0 0 3 3 0 (0) (-32), T 0 0 1 2 3 0 (-32) (0), T 1 0 2 1 3 0 (-128) (-96),
    T 1 0 3 0 3 0 (224) (128), T 0 0 0 4 2 0 (-32) (-48), T 1 0 1 3 2 0 (96) (-48), T 1 0 2 2 2 0 (-48) (64),
    T 0 1 3 1 2 0 (-32) (-32), T 0 1 4 0 2 0 (64) (32), T 2 0 4 0 2 0 (160) (80), T 1 0 0 5 1 0 (64) (-32),
    T 1 0 1 4 1 0 (32) (-16), T 0 1 2 3 1 0 (-64) (-64), T 0 1 3 2 1 0 (32) (32), T 2 0 3 2 1 0 (-160) (0),
    T 1 1 5 0 1 0 (96) (32), T 1 0 0 6 0 0 (64) (-32), T 0 1 2 4 0 0 (-64) (-64), T 2 0 2 4 0 0 (-120) (20),
    T 1 1 4 2 0 0 (176) (112), T 0 2 6 0 0 0 (16) (0)
  ]

private def pK1_m : ZPPoly := [
    T 0 0 3 0 3 3 (-52) (-32), T 0 0 2 2 2 3 (36) (24), T 0 0 3 1 2 3 (-16) (-8), T 0 0 1 4 1 3 (-12) (0),
    T 0 0 2 3 1 3 (0) (16), T 1 0 4 1 1 3 (20) (0), T 0 0 0 6 0 3 (-4) (8), T 0 0 1 5 0 3 (-16) (24),
    T 1 0 3 3 0 3 (20) (-40), T 0 1 5 1 0 3 (-8) (8), T 0 1 6 0 0 3 (16) (0), T 2 0 6 0 0 3 (-20) (0),
    T 0 0 2 1 4 2 (640) (400), T 0 0 3 0 4 2 (-416) (-256), T 0 0 1 3 3 2 (-320) (-160), T 0 0 2 2 3 2 (512) (352),
    T 1 0 3 1 3 2 (-408) (-256), T 1 0 4 0 3 2 (-176) (-112), T 0 0 0 5 2 2 (0) (80), T 0 0 1 4 2 2 (-224) (0),
    T 1 0 2 3 2 2 (-120) (0), T 1 0 3 2 2 2 (16) (-48), T 0 1 4 1 2 2 (416) (272), T 0 1 5 0 2 2 (-224) (-128),
    T 2 0 5 0 2 2 (560) (320), T 0 0 0 6 1 2 (0) (32), T 1 0 1 5 1 2 (-104) (352), T 1 0 2 4 1 2 (-240) (160),
    T 0 1 3 3 1 2 (-128) (-160), T 0 1 4 2 1 2 (-96) (224), T 2 0 4 2 1 2 (440) (-400), T 0 1 5 1 1 2 (192) (0),
    T 2 0 5 1 1 2 (-240) (0), T 1 1 6 0 1 2 (64) (48), T 1 0 0 7 0 2 (-72) (96), T 1 0 1 6 0 2 (-272) (496),
    T 0 1 2 5 0 2 (0) (48), T 0 1 3 4 0 2 (-32) (32), T 2 0 3 4 0 2 (440) (-720), T 0 1 4 3 0 2 (-192) (0),
    T 2 0 4 3 0 2 (240) (0), T 1 1 5 2 0 2 (-176) (48), T 1 1 6 1 0 2 (480) (0), T 3 0 6 1 0 2 (-600) (0),
    T 0 2 7 0 0 2 (-32) (0), T 0 0 1 2 5 1 (-2240) (-1344), T 0 0 2 1 5 1 (2048) (1280), T 0 0 0 4 4 1 (448) (448),
    T 1 0 1 3 4 1 (960) (640), T 0 0 1 3 4 1 (-1920) (-1024), T 1 0 2 2 4 1 (-640) (-320), T 1 0 3 1 4 1 (2560) (1600),
    T 1 0 0 5 3 1 (-320) (0), T 0 0 0 5 3 1 (256) (256), T 1 0 1 4 3 1 (3200) (3200), T 0 1 2 3 3 1 (-256) (-256),
    T 1 0 2 3 3 1 (-3776) (-1792), T 0 1 3 2 3 1 (-2432) (-1408), T 2 0 3 2 3 1 (-5040) (-3200), T 0 1 4 1 3 1 (2304) (1536),
    T 2 0 4 1 3 1 (4160) (2240), T 1 0 0 6 2 1 (-1280) (320), T 0 1 1 5 2 1 (-128) (128), T 1 0 1 5 2 1 (1728) (2816),
    T 0 1 2 4 2 1 (1152) (-128), T 2 0 2 4 2 1 (-1040) (1760), T 0 1 3 3 2 1 (-3200) (-384), T 2 0 3 3 2 1 (-4480) (-5600),
    T 1 1 4 2 2 1 (2176) (1472), T 0 1 4 2 2 1 (768) (0), T 2 0 4 2 2 1 (-960) (0), T 1 1 5 1 2 1 (-256) (128),
    T 3 0 5 1 2 1 (6400) (3200), T 1 0 0 7 1 1 (-576) (128), T 0 1 1 6 1 1 (-256) (256), T 2 0 1 6 1 1 (-1680) (2240),
    T 0 1 2 5 1 1 (1792) (-256), T 2 0 2 5 1 1 (-1600) (2880), T 1 1 3 4 1 1 (1152) (384), T 0 1 3 4 1 1 (-1536) (0),
    T 2 0 3 4 1 1 (1920) (0), T 1 1 4 3 1 1 (-4992) (1536), T 3 0 4 3 1 1 (6000) (-4800), T 0 2 5 2 1 1 (-704) (-576),
    T 1 1 5 2 1 1 (3840) (0), T 3 0 5 2 1 1 (-4800) (0), T 0 2 6 1 1 1 (512) (512), T 2 1 6 1 1 1 (-1280) (-960),
    T 2 0 0 8 0 1 (-240) (480), T 0 1 1 7 0 1 (-128) (128), T 2 0 1 7 0 1 (-1920) (2720), T 1 1 2 6 0 1 (-384) (192),
    T 0 1 2 6 0 1 (768) (0), T 2 0 2 6 0 1 (-960) (0), T 1 1 3 5 0 1 (384) (768), T 3 0 3 5 0 1 (2800) (-4000),
    T 0 2 4 4 0 1 (192) (192), T 1 1 4 4 0 1 (-3840) (0), T 3 0 4 4 0 1 (4800) (0), T 0 2 5 3 0 1 (-128) (0),
    T 2 1 5 3 0 1 (-480) (-160), T 2 1 6 2 0 1 (4800) (0), T 4 0 6 2 0 1 (-6000) (0), T 1 2 7 1 0 1 (-960) (-320),
    T 0 0 0 3 6 0 (2304) (1536), T 0 0 1 2 6 0 (-2560) (-1536), T 1 0 0 4 5 0 (-2560) (-1280), T 0 0 0 4 5 0 (1536) (1024),
    T 1 0 1 3 5 0 (3712) (2944), T 1 0 2 2 5 0 (-5376) (-3072), T 0 1 0 5 4 0 (512) (512), T 1 0 0 5 4 0 (-7808) (-3456),
    T 0 1 1 4 4 0 (-2048) (-1536), T 2 0 1 4 4 0 (640) (1280), T 1 0 1 4 4 0 (7168) (5376), T 0 1 2 3 4 0 (7936) (5120),
    T 2 0 2 3 4 0 (8960) (6720), T 0 1 3 2 4 0 (-7168) (-4096), T 2 0 3 2 4 0 (-10880) (-7040), T 0 1 0 6 3 0 (512) (1536),
    T 2 0 0 6 3 0 (1920) (1280), T 1 0 0 6 3 0 (-4096) (-1792), T 0 1 1 5 3 0 (-1024) (-3072), T 2 0 1 5 3 0 (-6400) (4480),
    T 1 1 2 4 3 0 (-6656) (-4352), T 0 1 2 4 3 0 (2560) (3584), T 2 0 2 4 3 0 (16000) (9600), T 1 1 3 3 3 0 (14592) (9984),
    T 0 1 3 3 3 0 (1024) (0), T 3 0 3 3 3 0 (-5280) (-2560), T 2 0 3 3 3 0 (-1280) (0), T 1 1 4 2 3 0 (-16384) (-8448),
    T 3 0 4 2 3 0 (-6080) (-7360), T 0 1 0 7 2 0 (-1536) (1536), T 2 0 0 7 2 0 (5120) (4160), T 1 1 1 6 2 0 (-256) (768),
    T 0 1 1 6 2 0 (4096) (-1536), T 2 0 1 6 2 0 (-12800) (2560), T 1 1 2 5 2 0 (-8960) (-11520), T 0 1 2 5 2 0 (-3072) (0),
    T 3 0 2 5 2 0 (-17440) (1920), T 2 0 2 5 2 0 (3840) (0), T 0 2 3 4 2 0 (-512) (0), T 1 1 3 4 2 0 (4352) (15104),
    T 3 0 3 4 2 0 (23360) (-2880), T 0 2 4 3 2 0 (4864) (2560), T 2 1 4 3 2 0 (21120) (14400), T 1 1 4 3 2 0 (7680) (0),
    T 3 0 4 3 2 0 (-9600) (0), T 0 2 5 2 2 0 (-5120) (-2560), T 2 1 5 2 2 0 (-28800) (-16640), T 4 0 5 2 2 0 (8000) (0),
    T 0 1 0 8 1 0 (-2560) (512), T 2 0 0 8 1 0 (4480) (1920), T 1 1 1 7 1 0 (-512) (1536), T 0 1 1 7 1 0 (3072) (0),
    T 3 0 1 7 1 0 (-3040) (5120), T 2 0 1 7 1 0 (-3840) (0), T 1 1 2 6 1 0 (7680) (-6400), T 3 0 2 6 1 0 (-27840) (1920),
    T 0 2 3 5 1 0 (-1024) (0), T 2 1 3 5 1 0 (-1280) (-640), T 1 1 3 5 1 0 (-15360) (0), T 3 0 3 5 1 0 (19200) (0),
    T 0 2 4 4 1 0 (2560) (1024), T 2 1 4 4 1 0 (3200) (21120), T 4 0 4 4 1 0 (36000) (-8000), T 1 2 5 3 1 0 (2688) (896),
    T 2 1 5 3 1 0 (19200) (0), T 4 0 5 3 1 0 (-24000) (0), T 1 2 6 2 1 0 (-6912) (-2304), T 3 1 6 2 1 0 (-19200) (-14400),
    T 0 1 0 9 0 0 (-1024) (0), T 3 0 0 9 0 0 (-480) (640), T 2 0 0 9 0 0 (1280) (0), T 1 1 1 8 0 0 (-256) (768),
    T 3 0 1 8 0 0 (-2880) (5440), T 2 1 2 7 0 0 (0) (960), T 1 1 2 7 0 0 (7680) (0), T 3 0 2 7 0 0 (-9600) (0),
    T 0 2 3 6 0 0 (-512) (0), T 2 1 3 6 0 0 (-3200) (-640), T 4 0 3 6 0 0 (4000) (-8000), T 1 2 4 5 0 0 (-1152) (-384),
    T 2 1 4 5 0 0 (-19200) (0), T 4 0 4 5 0 0 (24000) (0), T 1 2 5 4 0 0 (4608) (2816), T 3 1 5 4 0 0 (4800) (1600),
    T 0 3 6 3 0 0 (768) (512), T 3 1 6 3 0 0 (16000) (0), T 5 0 6 3 0 0 (-20000) (0), T 0 3 7 2 0 0 (-1024) (-512),
    T 2 2 7 2 0 0 (-6400) (-3200)
  ]

private def pt0_a : ZPPoly := [
    T 0 1 6 1 1 4 (-64) (0), T 2 0 6 1 1 4 (80) (0), T 1 1 7 0 1 4 (160) (80), T 0 1 5 3 0 4 (-64) (128),
    T 2 0 5 3 0 4 (80) (-160), T 1 1 6 2 0 4 (0) (-80), T 1 1 7 1 0 4 (-160) (160), T 3 0 7 1 0 4 (200) (-200),
    T 0 2 8 0 0 4 (16) (0), T 0 1 5 1 3 3 (768) (512), T 2 0 5 1 3 3 (-960) (-640), T 0 1 6 0 3 3 (-1280) (-768),
    T 2 0 6 0 3 3 (1600) (960), T 0 1 4 3 2 3 (256) (0), T 2 0 4 3 2 3 (-320) (0), T 1 1 5 2 2 3 (-1920) (-960),
    T 0 1 5 2 2 3 (512) (1024), T 2 0 5 2 2 3 (-640) (-1280), T 1 1 6 1 2 3 (2240) (1280), T 3 0 6 1 2 3 (-800) (-800),
    T 1 1 7 0 2 3 (-3072) (-1664), T 3 0 7 0 2 3 (3840) (2080), T 0 1 3 5 1 3 (512) (-1024), T 2 0 3 5 1 3 (-640) (1280),
    T 1 1 4 4 1 3 (0) (960), T 0 1 4 4 1 3 (-256) (1024), T 2 0 4 4 1 3 (320) (-1280), T 1 1 5 3 1 3 (0) (-3840),
    T 3 0 5 3 1 3 (-2400) (2400), T 0 2 6 2 1 3 (-256) (0), T 1 1 6 2 1 3 (-2560) (3840), T 3 0 6 2 1 3 (3200) (-4800),
    T 0 2 7 1 1 3 (256) (0), T 2 1 7 1 1 3 (5120) (2240), T 0 2 8 0 1 3 (-512) (-256), T 2 1 8 0 1 3 (-1280) (-320),
    T 4 0 8 0 1 3 (2400) (800), T 0 1 3 6 0 3 (512) (-1024), T 2 0 3 6 0 3 (-640) (1280), T 1 1 4 5 0 3 (0) (960),
    T 1 1 5 4 0 3 (-128) (1664), T 3 0 5 4 0 3 (160) (-2080), T 0 2 6 3 0 3 (-256) (0), T 2 1 6 3 0 3 (320) (-2560),
    T 0 2 7 2 0 3 (0) (512), T 2 1 7 2 0 3 (-5120) (5120), T 4 0 7 2 0 3 (6400) (-7200), T 1 2 8 1 0 3 (320) (-320),
    T 1 2 9 0 0 3 (-640) (0), T 3 1 9 0 0 3 (800) (0), T 0 1 3 3 4 2 (-6144) (-4096), T 2 0 3 3 4 2 (7680) (5120),
    T 0 1 4 2 4 2 (14336) (9216), T 2 0 4 2 4 2 (-17920) (-11520), T 0 1 5 1 4 2 (-7168) (-4096), T 2 0 5 1 4 2 (8960) (5120),
    T 0 1 2 5 3 2 (1024) (0), T 2 0 2 5 3 2 (-1280) (0), T 1 1 3 4 3 2 (7680) (3840), T 0 1 3 4 3 2 (-14336) (-12288),
    T 2 0 3 4 3 2 (17920) (15360), T 1 1 4 3 3 2 (-19200) (-11520), T 0 1 4 3 3 2 (15360) (13312), T 3 0 4 3 3 2 (9600) (9600),
    T 2 0 4 3 3 2 (-19200) (-16640), T 1 1 5 2 3 2 (57088) (34816), T 3 0 5 2 3 2 (-66560) (-43520), T 1 1 6 1 3 2 (-52736) (-28672),
    T 3 0 6 1 3 2 (65920) (35840), T 0 1 1 7 2 2 (-1024) (2048), T 2 0 1 7 2 2 (1280) (-2560), T 1 1 2 6 2 2 (0) (-3840),
    T 0 1 2 6 2 2 (4096) (-4096), T 2 0 2 6 2 2 (-5120) (5120), T 1 1 3 5 2 2 (7680) (23040), T 0 1 3 5 2 2 (-9216) (-6144),
    T 3 0 3 5 2 2 (9600) (-9600), T 2 0 3 5 2 2 (11520) (7680), T 0 2 4 4 2 2 (1536) (0), T 1 1 4 4 2 2 (-11008) (-47616),
    T 3 0 4 4 2 2 (-640) (49920), T 0 2 5 3 2 2 (-3072) (0), T 2 1 5 3 2 2 (-42240) (-17280), T 1 1 5 3 2 2 (43008) (62976),
    T 3 0 5 3 2 2 (-53760) (-78720), T 0 2 6 2 2 2 (3584) (1024), T 2 1 6 2 2 2 (72320) (33280), T 4 0 6 2 2 2 (-52800) (-33600),
    T 0 2 7 1 2 2 (0) (1024), T 2 1 7 1 2 2 (-99840) (-48640), T 4 0 7 1 2 2 (124800) (59200), T 0 1 1 8 1 2 (-2048) (4096),
    T 2 0 1 8 1 2 (2560) (-5120), T 1 1 2 7 1 2 (0) (-7680), T 0 1 2 7 1 2 (3072) (-4096), T 2 0 2 7 1 2 (-3840) (5120),
    T 1 1 3 6 1 2 (3584) (8448), T 3 0 3 6 1 2 (5120) (3840), T 0 2 4 5 1 2 (3072) (0), T 2 1 4 5 1 2 (-3840) (21120),
    T 1 1 4 5 1 2 (-3072) (-13824), T 3 0 4 5 1 2 (3840) (17280), T 0 2 5 4 1 2 (-3072) (-4096), T 2 1 5 4 1 2 (3840) (-83200),
    T 4 0 5 4 1 2 (-52800) (62400), T 1 2 6 3 1 2 (-3840) (3840), T 0 2 6 3 1 2 (2048) (5120), T 2 1 6 3 1 2 (-12800) (98560),
    T 4 0 6 3 1 2 (12800) (-131200), T 1 2 7 2 1 2 (11520) (-3840), T 3 1 7 2 1 2 (48000) (19200), T 1 2 8 1 1 2 (-14848) (-1536),
    T 3 1 8 1 1 2 (-39040) (-17280), T 5 0 8 1 1 2 (72000) (24000), T 0 1 1 9 0 2 (-1024) (2048), T 2 0 1 9 0 2 (1280) (-2560),
    T 1 1 2 8 0 2 (0) (-3840), T 1 1 3 7 0 2 (3584) (-10752), T 3 0 3 7 0 2 (-4480) (13440), T 0 2 4 6 0 2 (1536) (0),
    T 2 1 4 6 0 2 (-3840) (21120), T 0 2 5 5 0 2 (0) (-4096), T 2 1 5 5 0 2 (19200) (-8960), T 4 0 5 5 0 2 (-24000) (17600),
    T 1 2 6 4 0 2 (-3840) (3840), T 3 1 6 4 0 2 (9600) (-28800), T 1 2 7 3 0 2 (5632) (11264), T 3 1 7 3 0 2 (-64640) (62720),
    T 5 0 7 3 0 2 (72000) (-96000), T 2 2 8 2 0 2 (0) (-9600), T 0 3 9 1 0 2 (1024) (1024), T 2 2 9 1 0 2 (-20480) (-1280),
    T 4 1 9 1 0 2 (24000) (0), T 0 1 1 5 5 1 (12288) (8192), T 2 0 1 5 5 1 (-15360) (-10240), T 0 1 2 4 5 1 (-28672) (-20480),
    T 2 0 2 4 5 1 (35840) (25600), T 0 1 3 3 5 1 (12288) (8192), T 2 0 3 3 5 1 (-15360) (-10240), T 0 1 4 2 5 1 (4096) (4096),
    T 2 0 4 2 5 1 (-5120) (-5120), T 0 1 0 7 4 1 (-4096) (0), T 2 0 0 7 4 1 (5120) (0), T 1 1 1 6 4 1 (-10240) (-5120),
    T 0 1 1 6 4 1 (49152) (32768), T 2 0 1 6 4 1 (-61440) (-40960), T 1 1 2 5 4 1 (46080) (30720), T 0 1 2 5 4 1 (-69632) (-57344),
    T 3 0 2 5 4 1 (-38400) (-38400), T 2 0 2 5 4 1 (87040) (71680), T 1 1 3 4 4 1 (-217088) (-142336), T 0 1 3 4 4 1 (16384) (16384),
    T 3 0 3 4 4 1 (271360) (197120), T 2 0 3 4 4 1 (-20480) (-20480), T 1 1 4 3 4 1 (312320) (184320), T 3 0 4 3 4 1 (-396800) (-243200),
    T 1 1 5 2 4 1 (-110592) (-47104), T 3 0 5 2 4 1 (138240) (58880), T 1 1 0 8 3 1 (0) (5120), T 0 1 0 8 3 1 (-12288) (0),
    T 2 0 0 8 3 1 (15360) (0), T 1 1 1 7 3 1 (-20480) (-40960), T 0 1 1 7 3 1 (61440) (40960), T 3 0 1 7 3 1 (-12800) (12800),
    T 2 0 1 7 3 1 (-76800) (-51200), T 0 2 2 6 3 1 (-4096) (0), T 1 1 2 6 3 1 (108544) (150528), T 0 1 2 6 3 1 (-40960) (-36864),
    T 3 0 2 6 3 1 (-97280) (-168960), T 2 0 2 6 3 1 (51200) (46080), T 0 2 3 5 3 1 (12288) (0), T 2 1 3 5 3 1 (92160) (30720),
    T 1 1 3 5 3 1 (-419840) (-409600), T 3 0 3 5 3 1 (524800) (524800), T 0 2 4 4 3 1 (-4096) (4096), T 2 1 4 4 3 1 (-363520) (-174080),
    T 1 1 4 4 3 1 (307200) (266240), T 4 0 4 4 3 1 (307200) (230400), T 3 0 4 4 3 1 (-384000) (-332800), T 0 2 5 3 3 1 (-28672) (-24576),
    T 2 1 5 3 3 1 (952320) (506880), T 4 0 5 3 3 1 (-1120000) (-652800), T 0 2 6 2 3 1 (24576) (20480), T 2 1 6 2 3 1 (-670720) (-317440),
    T 4 0 6 2 3 1 (800000) (364800), T 1 1 0 9 2 1 (0) (15360), T 0 1 0 9 2 1 (-12288) (0), T 2 0 0 9 2 1 (15360) (0),
    T 1 1 1 8 2 1 (-12288) (-60416), T 0 1 1 8 2 1 (24576) (16384), T 3 0 1 8 2 1 (-23040) (17920), T 2 0 1 8 2 1 (-30720) (-20480),
    T 0 2 2 7 2 1 (-12288) (0), T 2 1 2 7 2 1 (15360) (-46080), T 1 1 2 7 2 1 (103424) (160768), T 3 0 2 7 2 1 (-110080) (-181760),
    T 0 2 3 6 2 1 (24576) (8192), T 2 1 3 6 2 1 (61440) (266240), T 1 1 3 6 2 1 (-215040) (-245760), T 4 0 3 6 2 1 (115200) (-153600),
    T 3 0 3 6 2 1 (268800) (307200), T 1 2 4 5 2 1 (15360) (-15360), T 0 2 4 5 2 1 (4096) (-8192), T 2 1 4 5 2 1 (-404480) (-737280),
    T 4 0 4 5 2 1 (364800) (896000), T 1 2 5 4 2 1 (-61440) (30720), T 0 2 5 4 2 1 (-32768) (-16384), T 3 1 5 4 2 1 (-230400) (-57600),
    T 2 1 5 4 2 1 (788480) (839680), T 4 0 5 4 2 1 (-934400) (-1024000), T 1 2 6 3 2 1 (52224) (-44032), T 3 1 6 3 2 1 (779520) (343040),
    T 5 0 6 3 2 1 (-816000) (-432000), T 1 2 7 2 2 1 (34816) (69632), T 3 1 7 2 2 1 (-1118720) (-535040), T 5 0 7 2 2 1 (1344000) (560000),
    T 1 1 0 10 1 1 (0) (15360), T 0 1 0 10 1 1 (-4096) (0), T 2 0 0 10 1 1 (5120) (0), T 1 1 1 9 1 1 (-4096) (-18432),
    T 3 0 1 9 1 1 (-7680) (-2560), T 0 2 2 8 1 1 (-12288) (0), T 2 1 2 8 1 1 (30720) (-92160), T 1 1 2 8 1 1 (40960) (40960),
    T 3 0 2 8 1 1 (-51200) (-51200), T 0 2 3 7 1 1 (12288) (16384), T 2 1 3 7 1 1 (-51200) (245760), T 4 0 3 7 1 1 (140800) (-179200),
    T 1 2 4 6 1 1 (30720) (-30720), T 0 2 4 6 1 1 (8192) (-12288), T 3 1 4 6 1 1 (-76800) (134400), T 2 1 4 6 1 1 (-128000) (-414720),
    T 4 0 4 6 1 1 (147200) (537600), T 1 2 5 5 1 1 (-75776) (-18432), T 3 1 5 5 1 1 (133120) (-552960), T 5 0 5 5 1 1 (-336000) (528000),
    T 2 2 6 4 1 1 (0) (76800), T 1 2 6 4 1 1 (20480) (20480), T 3 1 6 4 1 1 (281600) (921600), T 5 0 6 4 1 1 (-384000) (-1184000),
    T 0 3 7 3 1 1 (-8192) (-8192), T 2 2 7 3 1 1 (163840) (-66560), T 4 1 7 3 1 1 (64000) (32000), T 0 3 8 2 1 1 (8192) (8192),
    T 2 2 8 2 1 1 (-153600) (35840), T 4 1 8 2 1 1 (-396800) (-249600), T 6 0 8 2 1 1 (720000) (240000), T 1 1 0 11 0 1 (0) (5120),
    T 1 1 1 10 0 1 (-2048) (6144), T 3 0 1 10 0 1 (2560) (-7680), T 0 2 2 9 0 1 (-4096) (0), T 2 1 2 9 0 1 (15360) (-46080),
    T 0 2 3 8 0 1 (0) (8192), T 2 1 3 8 0 1 (-20480) (10240), T 4 0 3 8 0 1 (25600) (-25600), T 1 2 4 7 0 1 (15360) (-15360),
    T 3 1 4 7 0 1 (-76800) (134400), T 1 2 5 6 0 1 (-14336) (-49152), T 3 1 5 6 0 1 (184320) (-207360), T 5 0 5 6 0 1 (-208000) (336000),
    T 2 2 6 5 0 1 (0) (76800), T 4 1 6 5 0 1 (96000) (-128000), T 0 3 7 4 0 1 (-8192) (-8192), T 2 2 7 4 0 1 (122880) (81920),
    T 4 1 7 4 0 1 (-396800) (358400), T 6 0 7 4 0 1 (320000) (-560000), T 3 2 8 3 0 1 (-32000) (-96000), T 1 3 9 2 0 1 (20480) (20480),
    T 3 2 9 2 0 1 (-217600) (-25600), T 5 1 9 2 0 1 (240000) (0), T 0 1 0 6 6 0 (-32768) (-16384), T 2 0 0 6 6 0 (40960) (20480),
    T 0 1 1 5 6 0 (114688) (65536), T 2 0 1 5 6 0 (-143360) (-81920), T 0 1 2 4 6 0 (-131072) (-81920), T 2 0 2 4 6 0 (163840) (102400),
    T 0 1 3 3 6 0 (49152) (32768), T 2 0 3 3 6 0 (-61440) (-40960), T 1 1 0 7 5 0 (-20480) (-20480), T 0 1 0 7 5 0 (-98304) (-49152),
    T 3 0 0 7 5 0 (51200) (51200), T 2 0 0 7 5 0 (122880) (61440), T 1 1 1 6 5 0 (151552) (118784), T 0 1 1 6 5 0 (229376) (131072),
    T 3 0 1 6 5 0 (-266240) (-225280), T 2 0 1 6 5 0 (-286720) (-163840), T 1 1 2 5 5 0 (-118784) (-94208), T 0 1 2 5 5 0 (-131072) (-81920),
    T 3 0 2 5 5 0 (225280) (194560), T 2 0 2 5 5 0 (163840) (102400), T 1 1 3 4 5 0 (-217088) (-167936), T 3 0 3 4 5 0 (245760) (184320),
    T 1 1 4 3 5 0 (204800) (163840), T 3 0 4 3 5 0 (-256000) (-204800), T 0 2 0 8 4 0 (4096) (0), T 1 1 0 8 4 0 (-94208) (-86016),
    T 0 1 0 8 4 0 (-98304) (-49152), T 3 0 0 8 4 0 (194560) (184320), T 2 0 0 8 4 0 (122880) (61440), T 0 2 1 7 4 0 (-16384) (0),
    T 2 1 1 7 4 0 (-20480) (10240), T 1 1 1 7 4 0 (458752) (385024), T 0 1 1 7 4 0 (114688) (65536), T 3 0 1 7 4 0 (-727040) (-634880),
    T 2 0 1 7 4 0 (-143360) (-81920), T 0 2 2 6 4 0 (-8192) (-16384), T 2 1 2 6 4 0 (378880) (184320), T 1 1 2 6 4 0 (-208896) (-233472),
    T 4 0 2 6 4 0 (-537600) (-435200), T 3 0 2 6 4 0 (337920) (368640), T 0 2 3 5 4 0 (114688) (81920), T 2 1 3 5 4 0 (-1597440) (-890880),
    T 1 1 3 5 4 0 (-237568) (-147456), T 4 0 3 5 4 0 (2099200) (1408000), T 3 0 3 5 4 0 (296960) (184320), T 0 2 4 4 4 0 (-159744) (-114688),
    T 2 1 4 4 4 0 (1689600) (798720), T 4 0 4 4 4 0 (-2022400) (-1024000), T 0 2 5 3 4 0 (65536) (49152), T 2 1 5 3 4 0 (-348160) (0),
    T 4 0 5 3 4 0 (332800) (-76800), T 0 2 0 9 3 0 (16384) (0), T 2 1 0 9 3 0 (-20480) (10240), T 1 1 0 9 3 0 (-159744) (-135168),
    T 0 1 0 9 3 0 (-32768) (-16384), T 3 0 0 9 3 0 (276480) (245760), T 2 0 0 9 3 0 (40960) (20480), T 0 2 1 8 3 0 (-49152) (0),
    T 2 1 1 8 3 0 (20480) (-61440), T 1 1 1 8 3 0 (462848) (413696), T 4 0 1 8 3 0 (-25600) (76800), T 3 0 1 8 3 0 (-655360) (-593920),
    T 1 2 2 7 3 0 (-20480) (20480), T 0 2 2 7 3 0 (-49152) (-49152), T 2 1 2 7 3 0 (1003520) (911360), T 1 1 2 7 3 0 (-90112) (-139264),
    T 4 0 2 7 3 0 (-1408000) (-1484800), T 3 0 2 7 3 0 (112640) (174080), T 1 2 3 6 3 0 (102400) (-61440), T 0 2 3 6 3 0 (245760) (163840),
    T 3 1 3 6 3 0 (102400) (-76800), T 2 1 3 6 3 0 (-2990080) (-2314240), T 4 0 3 6 3 0 (3660800) (3046400), T 1 2 4 5 3 0 (28672) (200704),
    T 0 2 4 5 3 0 (-163840) (-114688), T 3 1 4 5 3 0 (-1725440) (-711680), T 2 1 4 5 3 0 (1536000) (1064960), T 5 0 4 5 3 0 (2112000) (1344000),
    T 4 0 4 5 3 0 (-1664000) (-1152000), T 1 2 5 4 3 0 (-446464) (-462848), T 3 1 5 4 3 0 (4756480) (2344960), T 5 0 5 4 3 0 (-5504000) (-2816000),
    T 1 2 6 3 3 0 (335872) (303104), T 3 1 6 3 3 0 (-2826240) (-1198080), T 5 0 6 3 3 0 (3008000) (1024000), T 0 2 0 10 2 0 (24576) (0),
    T 2 1 0 10 2 0 (-61440) (30720), T 1 1 0 10 2 0 (-118784) (-94208), T 3 0 0 10 2 0 (174080) (143360), T 0 2 1 9 2 0 (-49152) (0),
    T 2 1 1 9 2 0 (102400) (-174080), T 1 1 1 9 2 0 (155648) (147456), T 4 0 1 9 2 0 (-51200) (179200), T 3 0 1 9 2 0 (-194560) (-184320),
    T 1 2 2 8 2 0 (-61440) (61440), T 0 2 2 8 2 0 (-73728) (-49152), T 3 1 2 8 2 0 (153600) (-76800), T 2 1 2 8 2 0 (972800) (1157120),
    T 4 0 2 8 2 0 (-1254400) (-1561600), T 1 2 3 7 2 0 (212992) (-106496), T 0 2 3 7 2 0 (131072) (81920), T 3 1 3 7 2 0 (-266240) (440320),
    T 2 1 3 7 2 0 (-1433600) (-1372160), T 5 0 3 7 2 0 (192000) (-576000), T 4 0 3 7 2 0 (1587200) (1587200), T 2 2 4 6 2 0 (0) (-153600),
    T 1 2 4 6 2 0 (184320) (307200), T 3 1 4 6 2 0 (-2790400) (-3020800), T 5 0 4 6 2 0 (3392000) (3968000), T 0 3 5 5 2 0 (16384) (16384),
    T 2 2 5 5 2 0 (-327680) (286720), T 1 2 5 5 2 0 (-499712) (-425984), T 4 1 5 5 2 0 (0) (192000), T 3 1 5 5 2 0 (4311040) (3450880),
    T 5 0 5 5 2 0 (-4608000) (-3648000), T 0 3 6 4 2 0 (-32768) (-32768), T 2 2 6 4 2 0 (204800) (-501760), T 4 1 6 4 2 0 (2803200) (1382400),
    T 6 0 6 4 2 0 (-3680000) (-1760000), T 0 3 7 3 2 0 (16384) (16384), T 2 2 7 3 2 0 (327680) (573440), T 4 1 7 3 2 0 (-4275200) (-2150400),
    T 6 0 7 3 2 0 (4800000) (1760000), T 0 2 0 11 1 0 (16384) (0), T 2 1 0 11 1 0 (-61440) (30720), T 1 1 0 11 1 0 (-32768) (-24576),
    T 3 0 0 11 1 0 (40960) (30720), T 0 2 1 10 1 0 (-16384) (0), T 2 1 1 10 1 0 (61440) (-122880), T 4 0 1 10 1 0 (-25600) (128000),
    T 1 2 2 9 1 0 (-61440) (61440), T 0 2 2 9 1 0 (-32768) (-16384), T 3 1 2 9 1 0 (307200) (-153600), T 2 1 2 9 1 0 (348160) (430080),
    T 4 0 2 9 1 0 (-384000) (-512000), T 1 2 3 8 1 0 (118784) (-28672), T 3 1 3 8 1 0 (-430080) (752640), T 5 0 3 8 1 0 (256000) (-896000),
    T 2 2 4 7 1 0 (0) (-307200), T 1 2 4 7 1 0 (155648) (106496), T 4 1 4 7 1 0 (-384000) (192000), T 3 1 4 7 1 0 (-1320960) (-2027520),
    T 5 0 4 7 1 0 (1408000) (2368000), T 0 3 5 6 1 0 (32768) (32768), T 2 2 5 6 1 0 (-491520) (184320), T 4 1 5 6 1 0 (947200) (-1049600),
    T 6 0 5 6 1 0 (-480000) (1440000), T 0 3 6 5 1 0 (-32768) (-32768), T 3 2 6 5 1 0 (128000) (384000), T 2 2 6 5 1 0 (40960) (-266240),
    T 4 1 6 5 1 0 (2176000) (3200000), T 6 0 6 5 1 0 (-2720000) (-3520000), T 1 3 7 4 1 0 (-81920) (-81920), T 3 2 7 4 1 0 (742400) (-281600),
    T 5 1 7 4 1 0 (-640000) (-160000), T 1 3 8 3 1 0 (81920) (81920), T 3 2 8 3 1 0 (-563200) (256000), T 5 1 8 3 1 0 (-1344000) (-1088000),
    T 7 0 8 3 1 0 (2400000) (800000), T 0 2 0 12 0 0 (4096) (0), T 2 1 0 12 0 0 (-20480) (10240), T 2 1 1 11 0 0 (0) (-20480),
    T 4 0 1 11 0 0 (0) (25600), T 1 2 2 10 0 0 (-20480) (20480), T 3 1 2 10 0 0 (153600) (-76800), T 1 2 3 9 0 0 (8192) (16384),
    T 3 1 3 9 0 0 (-61440) (235520), T 5 0 3 9 0 0 (64000) (-320000), T 2 2 4 8 0 0 (0) (-153600), T 4 1 4 8 0 0 (-384000) (192000),
    T 0 3 5 7 0 0 (16384) (16384), T 2 2 5 7 0 0 (-163840) (-102400), T 4 1 5 7 0 0 (435200) (-793600), T 6 0 5 7 0 0 (-320000) (1120000),
    T 3 2 6 6 0 0 (128000) (384000), T 5 1 6 6 0 0 (320000) (-160000), T 1 3 7 5 0 0 (-81920) (-81920), T 3 2 7 5 0 0 (665600) (204800),
    T 5 1 7 5 0 0 (-1024000) (832000), T 7 0 7 5 0 0 (400000) (-1200000), T 4 2 8 4 0 0 (-160000) (-320000), T 2 3 9 3 0 0 (102400) (102400),
    T 4 2 9 3 0 0 (-768000) (-128000), T 6 1 9 3 0 0 (800000) (0)
  ]

private def pt0_b : ZPPoly := [
    T 0 1 5 1 2 4 (32) (16), T 0 1 6 0 2 4 (240) (144), T 2 0 6 0 2 4 (400) (240), T 0 1 4 3 1 4 (0) (-32),
    T 0 1 5 2 1 4 (-192) (0), T 2 0 5 2 1 4 (-120) (-200), T 0 1 3 5 0 4 (32) (-48), T 0 1 4 4 0 4 (-240) (432),
    T 2 0 4 4 0 4 (200) (-280), T 0 1 5 3 0 4 (320) (-512), T 2 0 5 3 0 4 (-400) (640), T 0 1 4 1 4 3 (-512) (-320),
    T 0 1 5 0 4 3 (832) (512), T 0 1 3 3 3 3 (128) (64), T 0 1 4 2 3 3 (-2048) (-1024), T 2 0 4 2 3 3 (-3520) (-2240),
    T 0 1 5 1 3 3 (-768) (-384), T 2 0 5 1 3 3 (1920) (960), T 1 1 6 0 3 3 (1152) (704), T 0 1 2 5 2 3 (0) (64),
    T 0 1 3 4 2 3 (704) (960), T 2 0 3 4 2 3 (1440) (1120), T 0 1 4 3 2 3 (-1536) (-768), T 2 0 4 3 2 3 (-4800) (-2400),
    T 1 1 5 2 2 3 (-192) (-384), T 0 1 5 2 2 3 (768) (-768), T 2 0 5 2 2 3 (-960) (960), T 1 1 6 1 2 3 (3072) (2304),
    T 3 0 6 1 2 3 (9920) (5440), T 0 2 7 0 2 3 (320) (192), T 0 1 1 7 1 3 (-128) (192), T 0 1 2 6 1 3 (896) (-1664),
    T 2 0 2 6 1 3 (-1120) (1440), T 0 1 3 5 1 3 (-1664) (4736), T 2 0 3 5 1 3 (4160) (-2880), T 1 1 4 4 1 3 (640) (-960),
    T 0 1 4 4 1 3 (2048) (-3584), T 2 0 4 4 1 3 (-2560) (4480), T 1 1 5 3 1 3 (-4608) (4224), T 3 0 5 3 1 3 (-480) (-6560),
    T 0 2 6 2 1 3 (-256) (-256), T 1 1 6 2 1 3 (2304) (-3072), T 3 0 6 2 1 3 (-2880) (3840), T 0 2 7 1 1 3 (-1920) (-768),
    T 2 1 7 1 1 3 (-1600) (-1280), T 0 1 1 8 0 3 (-128) (192), T 0 1 2 7 0 3 (768) (-1536), T 2 0 2 7 0 3 (-1120) (1440),
    T 1 1 3 6 0 3 (704) (-1152), T 0 1 3 6 0 3 (-1280) (2048), T 2 0 3 6 0 3 (1600) (-2560), T 1 1 4 5 0 3 (-5760) (9600),
    T 3 0 4 5 0 3 (4800) (-7200), T 0 2 5 4 0 3 (192) (-192), T 1 1 5 4 0 3 (7424) (-12032), T 3 0 5 4 0 3 (-9280) (15040),
    T 0 2 6 3 0 3 (-768) (2304), T 2 1 6 3 0 3 (1120) (-960), T 0 2 7 2 0 3 (1536) (-2304), T 2 1 7 2 0 3 (-1920) (2880),
    T 0 1 2 3 5 2 (2048) (1280), T 0 1 3 2 5 2 (-10496) (-6400), T 2 0 3 2 5 2 (3200) (1920), T 0 1 4 1 5 2 (23808) (14848),
    T 2 0 4 1 5 2 (-10240) (-6400), T 0 1 5 0 5 2 (-19968) (-12288), T 2 0 5 0 5 2 (8320) (5120), T 0 1 1 5 4 2 (-1024) (-512),
    T 0 1 2 4 4 2 (8960) (4864), T 2 0 2 4 4 2 (7040) (4480), T 0 1 3 3 4 2 (-14336) (-7424), T 2 0 3 3 4 2 (5120) (5120),
    T 1 1 4 2 4 2 (-10752) (-6784), T 0 1 4 2 4 2 (16128) (9216), T 2 0 4 2 4 2 (-9600) (-5120), T 1 1 5 1 4 2 (42880) (26880),
    T 0 1 5 1 4 2 (6144) (3072), T 3 0 5 1 4 2 (-14080) (-8960), T 2 0 5 1 4 2 (-7680) (-3840), T 1 1 6 0 4 2 (-55296) (-33792),
    T 3 0 6 0 4 2 (23040) (14080), T 0 1 0 7 3 2 (0) (256), T 0 1 1 6 3 2 (-1280) (-5376), T 2 0 1 6 3 2 (-3840) (-1280),
    T 0 1 2 5 3 2 (5376) (9984), T 2 0 2 5 3 2 (18560) (7680), T 1 1 3 4 3 2 (4096) (2432), T 0 1 3 4 3 2 (0) (1536),
    T 2 0 3 4 3 2 (1280) (1920), T 1 1 4 3 3 2 (-36096) (-14592), T 0 1 4 3 3 2 (-3072) (-9216), T 3 0 4 3 3 2 (-40320) (-26240),
    T 2 0 4 3 3 2 (3840) (11520), T 0 2 5 2 3 2 (1280) (768), T 1 1 5 2 3 2 (21504) (16128), T 3 0 5 2 3 2 (-3840) (-4480),
    T 0 2 6 1 3 2 (4864) (3328), T 2 1 6 1 3 2 (10240) (5760), T 1 1 6 1 3 2 (18432) (6144), T 3 0 6 1 3 2 (-23040) (-7680),
    T 0 2 7 0 3 2 (-15360) (-9216), T 2 1 7 0 3 2 (-32000) (-19200), T 4 0 7 0 3 2 (16000) (9600), T 0 1 0 8 2 2 (768) (-256),
    T 2 0 0 8 2 2 (1280) (-1280), T 0 1 1 7 2 2 (-256) (-7936), T 2 0 1 7 2 2 (-10240) (0), T 1 1 2 6 2 2 (-2048) (1664),
    T 0 1 2 6 2 2 (-4608) (12288), T 2 0 2 6 2 2 (16640) (-5760), T 1 1 3 5 2 2 (9600) (1920), T 0 1 3 5 2 2 (3072) (-3072),
    T 3 0 3 5 2 2 (2880) (20160), T 2 0 3 5 2 2 (-3840) (3840), T 0 2 4 4 2 2 (512) (512), T 1 1 4 4 2 2 (-33792) (16896),
    T 3 0 4 4 2 2 (-30720) (-47040), T 0 2 5 3 2 2 (8448) (6400), T 2 1 5 3 2 2 (14720) (3200), T 1 1 5 3 2 2 (13824) (-41472),
    T 3 0 5 3 2 2 (-17280) (51840), T 0 2 6 2 2 2 (6144) (4608), T 2 1 6 2 2 2 (5760) (26240), T 4 0 6 2 2 2 (67200) (22400),
    T 1 2 7 1 2 2 (-1664) (-1408), T 0 2 7 1 2 2 (6144) (0), T 2 1 7 1 2 2 (7680) (0), T 4 0 7 1 2 2 (-19200) (0),
    T 1 2 8 0 2 2 (-21504) (-12288), T 3 1 8 0 2 2 (8960) (5120), T 0 1 0 9 1 2 (1536) (-1280), T 2 0 0 9 1 2 (2560) (-2560),
    T 1 1 1 8 1 2 (-1536) (2688), T 0 1 1 8 1 2 (0) (-3072), T 2 0 1 8 1 2 (-6400) (1280), T 1 1 2 7 1 2 (10240) (-17920),
    T 0 1 2 7 1 2 (-3072) (6144), T 3 0 2 7 1 2 (-15680) (24640), T 2 0 2 7 1 2 (3840) (-7680), T 0 2 3 6 1 2 (-768) (768),
    T 1 1 3 6 1 2 (-26880) (49920), T 3 0 3 6 1 2 (39680) (-39040), T 0 2 4 5 1 2 (2816) (-9472), T 2 1 4 5 1 2 (1920) (-8320),
    T 1 1 4 5 1 2 (24576) (-43008), T 3 0 4 5 1 2 (-30720) (53760), T 0 2 5 4 1 2 (-1536) (24576), T 2 1 5 4 1 2 (-14720) (67840),
    T 4 0 5 4 1 2 (35200) (-70400), T 1 2 6 3 1 2 (1024) (-3072), T 0 2 6 3 1 2 (6144) (-15360), T 2 1 6 3 1 2 (30720) (-42240),
    T 4 0 6 3 1 2 (-48000) (76800), T 1 2 7 2 1 2 (-28416) (4608), T 3 1 7 2 1 2 (-37760) (-37120), T 0 3 8 1 1 2 (-1536) (-1024),
    T 1 2 8 1 1 2 (12288) (-6144), T 3 1 8 1 1 2 (-15360) (7680), T 0 3 9 0 1 2 (-3072) (-1536), T 2 2 9 0 1 2 (1280) (640),
    T 0 1 0 10 0 2 (768) (-768), T 2 0 0 10 0 2 (1280) (-1280), T 1 1 1 9 0 2 (-1536) (2688), T 1 1 2 8 0 2 (10752) (-16896),
    T 3 0 2 8 0 2 (-15680) (24640), T 0 2 3 7 0 2 (-768) (768), T 2 1 3 7 0 2 (5760) (-9600), T 1 1 3 7 0 2 (-16896) (27648),
    T 3 0 3 7 0 2 (21120) (-34560), T 0 2 4 6 0 2 (1536) (-9216), T 2 1 4 6 0 2 (-55040) (78720), T 4 0 4 6 0 2 (40000) (-67200),
    T 1 2 5 5 0 2 (2688) (-4224), T 0 2 5 5 0 2 (-6144) (9216), T 2 1 5 5 0 2 (69120) (-111360), T 4 0 5 5 0 2 (-76800) (124800),
    T 1 2 6 4 0 2 (-18432) (39936), T 3 1 6 4 0 2 (22080) (-19840), T 0 3 7 3 0 2 (768) (0), T 1 2 7 3 0 2 (27648) (-44544),
    T 3 1 7 3 0 2 (-34560) (55680), T 0 3 8 2 0 2 (1536) (5376), T 2 2 8 2 0 2 (2560) (-640), T 0 3 9 1 0 2 (3072) (-3072),
    T 2 2 9 1 0 2 (-3840) (3840), T 0 1 1 4 6 1 (20480) (12288), T 2 0 1 4 6 1 (-12800) (-7680), T 0 1 2 3 6 1 (-99328) (-61440),
    T 2 0 2 3 6 1 (61440) (38400), T 0 1 3 2 6 1 (166912) (103424), T 2 0 3 2 6 1 (-125440) (-76800), T 0 1 4 1 6 1 (-129024) (-79872),
    T 2 0 4 1 6 1 (135680) (84480), T 0 1 5 0 6 1 (53248) (32768), T 2 0 5 0 6 1 (-66560) (-40960), T 0 1 0 6 5 1 (-4096) (-4096),
    T 2 0 0 6 5 1 (2560) (2560), T 0 1 1 5 5 1 (76800) (45056), T 2 0 1 5 5 1 (-71680) (-51200), T 1 1 2 4 5 1 (4096) (3072),
    T 0 1 2 4 5 1 (-235520) (-137216), T 2 0 2 4 5 1 (161280) (102400), T 1 1 3 3 5 1 (-181248) (-111616), T 0 1 3 3 5 1 (215040) (129024),
    T 3 0 3 3 5 1 (92160) (56320), T 2 0 3 3 5 1 (-163840) (-97280), T 1 1 4 2 5 1 (573440) (358400), T 0 1 4 2 5 1 (-73728) (-49152),
    T 3 0 4 2 5 1 (-332800) (-204800), T 2 0 4 2 5 1 (92160) (61440), T 1 1 5 1 5 1 (-577536) (-356352), T 3 0 5 1 5 1 (465920) (291840),
    T 1 1 6 0 5 1 (221184) (135168), T 3 0 6 0 5 1 (-276480) (-168960), T 0 1 0 7 4 1 (-8192) (-14336), T 2 0 0 7 4 1 (17920) (7680),
    T 1 1 1 6 4 1 (2048) (4096), T 0 1 1 6 4 1 (74752) (57344), T 2 0 1 6 4 1 (-110080) (-79360), T 1 1 2 5 4 1 (64512) (11264),
    T 0 1 2 5 4 1 (-110592) (-61440), T 3 0 2 5 4 1 (-12800) (0), T 2 0 2 5 4 1 (79360) (43520), T 0 2 3 4 4 1 (-10240) (-6144),
    T 1 1 3 4 4 1 (-445440) (-225280), T 0 1 3 4 4 1 (12288) (0), T 3 0 3 4 4 1 (337920) (215040), T 2 0 3 4 4 1 (-15360) (0),
    T 0 2 4 3 4 1 (8192) (4096), T 2 1 4 3 4 1 (-12800) (-8960), T 1 1 4 3 4 1 (642048) (393216), T 3 0 4 3 4 1 (-430080) (-258560),
    T 0 2 5 2 4 1 (26624) (17408), T 2 1 5 2 4 1 (454400) (291840), T 1 1 5 2 4 1 (-159744) (-135168), T 4 0 5 2 4 1 (-217600) (-140800),
    T 3 0 5 2 4 1 (199680) (168960), T 0 2 6 1 4 1 (-49152) (-30720), T 2 1 6 1 4 1 (-778240) (-468480), T 4 0 6 1 4 1 (512000) (320000),
    T 0 2 7 0 4 1 (61440) (36864), T 2 1 7 0 4 1 (230400) (138240), T 4 0 7 0 4 1 (-384000) (-230400), T 1 1 0 8 3 1 (-2048) (1024),
    T 0 1 0 8 3 1 (-4096) (-16384), T 2 0 0 8 3 1 (28160) (7680), T 1 1 1 7 3 1 (29696) (-27648), T 0 1 1 7 3 1 (6144) (24576),
    T 3 0 1 7 3 1 (15360) (5120), T 2 0 1 7 3 1 (-35840) (-35840), T 0 2 2 6 3 1 (2048) (2048), T 1 1 2 6 3 1 (82944) (89088),
    T 0 1 2 6 3 1 (24576) (16384), T 3 0 2 6 3 1 (-74240) (-20480), T 2 0 2 6 3 1 (-30720) (-20480), T 0 2 3 5 3 1 (-24576) (-28672),
    T 2 1 3 5 3 1 (-58880) (-26880), T 1 1 3 5 3 1 (-221184) (-73728), T 3 0 3 5 3 1 (232960) (81920), T 0 2 4 4 3 1 (-38912) (-6144),
    T 2 1 4 4 3 1 (-133120) (-61440), T 1 1 4 4 3 1 (-24576) (-110592), T 4 0 4 4 3 1 (-19200) (6400), T 3 0 4 4 3 1 (30720) (138240),
    T 1 2 5 3 3 1 (48128) (29696), T 0 2 5 3 3 1 (67584) (49152), T 2 1 5 3 3 1 (471040) (386560), T 4 0 5 3 3 1 (-320000) (-275200),
    T 1 2 6 2 3 1 (31744) (27648), T 0 2 6 2 3 1 (-49152) (-49152), T 3 1 6 2 3 1 (-12800) (-19200), T 2 1 6 2 3 1 (61440) (-61440),
    T 4 0 6 2 3 1 (0) (153600), T 1 2 7 1 3 1 (-172032) (-98304), T 3 1 7 1 3 1 (-276480) (-143360), T 5 0 7 1 3 1 (179200) (102400),
    T 1 2 8 0 3 1 (172032) (98304), T 3 1 8 0 3 1 (-71680) (-40960), T 5 0 8 0 3 1 (-179200) (-102400), T 1 1 0 9 2 1 (-1024) (-7168),
    T 0 1 0 9 2 1 (0) (-6144), T 3 0 0 9 2 1 (5120) (-15360), T 2 0 0 9 2 1 (12800) (2560), T 1 1 1 8 2 1 (46080) (-56320),
    T 0 1 1 8 2 1 (-12288) (0), T 3 0 1 8 2 1 (20480) (40960), T 2 0 1 8 2 1 (15360) (0), T 0 2 2 7 2 1 (10240) (4096),
    T 2 1 2 7 2 1 (5120) (19200), T 1 1 2 7 2 1 (-12288) (129024), T 3 0 2 7 2 1 (-10240) (-97280), T 0 2 3 6 2 1 (-20480) (-34816),
    T 2 1 3 6 2 1 (-111360) (-85760), T 1 1 3 6 2 1 (73728) (24576), T 4 0 3 6 2 1 (-156800) (92800), T 3 0 3 6 2 1 (-92160) (-30720),
    T 1 2 4 5 2 1 (-16384) (-2048), T 0 2 4 5 2 1 (-49152) (12288), T 2 1 4 5 2 1 (-248320) (87040), T 4 0 4 5 2 1 (185600) (-195200),
    T 1 2 5 4 2 1 (113664) (37888), T 0 2 5 4 2 1 (0) (-12288), T 3 1 5 4 2 1 (229120) (125440), T 2 1 5 4 2 1 (46080) (-337920),
    T 4 0 5 4 2 1 (-57600) (441600), T 0 3 6 3 2 1 (3072) (2048), T 1 2 6 3 2 1 (61440) (153600), T 3 1 6 3 2 1 (10240) (148480),
    T 5 0 6 3 2 1 (121600) (-108800), T 0 3 7 2 2 1 (-9216) (-5120), T 2 2 7 2 2 1 (-47360) (-37120), T 1 2 7 2 2 1 (0) (-122880),
    T 3 1 7 2 2 1 (122880) (92160), T 5 0 7 2 2 1 (-153600) (76800), T 0 3 8 1 2 1 (18432) (12288), T 2 2 8 1 2 1 (-151040) (-56320),
    T 4 1 8 1 2 1 (64000) (25600), T 0 3 9 0 2 1 (24576) (12288), T 2 2 9 0 2 1 (92160) (46080), T 4 1 9 0 2 1 (-153600) (-76800),
    T 1 1 0 10 1 1 (4096) (-17408), T 3 0 0 10 1 1 (10240) (-30720), T 2 1 1 9 1 1 (-7680) (11520), T 1 1 1 9 1 1 (18432) (-24576),
    T 3 0 1 9 1 1 (5120) (35840), T 0 2 2 8 1 1 (14336) (2048), T 2 1 2 8 1 1 (69120) (-53760), T 1 1 2 8 1 1 (-36864) (49152),
    T 4 0 2 8 1 1 (-67200) (137600), T 3 0 2 8 1 1 (46080) (-61440), T 1 2 3 7 1 1 (-3072) (9216), T 0 2 3 7 1 1 (-6144) (-12288),
    T 2 1 3 7 1 1 (-192000) (171520), T 4 0 3 7 1 1 (6400) (-198400), T 1 2 4 6 1 1 (17408) (-72704), T 0 2 4 6 1 1 (0) (24576),
    T 3 1 4 6 1 1 (-30720) (-16640), T 2 1 4 6 1 1 (122880) (-184320), T 4 0 4 6 1 1 (-153600) (192000), T 0 3 5 5 1 1 (-3072) (0),
    T 1 2 5 5 1 1 (-43008) (159744), T 3 1 5 5 1 1 (99840) (366080), T 5 0 5 5 1 1 (329600) (-316800), T 0 3 6 4 1 1 (-6144) (-22528),
    T 2 2 6 4 1 1 (15360) (-17920), T 1 2 6 4 1 1 (24576) (-135168), T 3 1 6 4 1 1 (168960) (-199680), T 5 0 6 4 1 1 (-249600) (460800),
    T 0 3 7 3 1 1 (-12288) (30720), T 2 2 7 3 1 1 (-135680) (128000), T 4 1 7 3 1 1 (-198400) (-281600), T 1 3 8 2 1 1 (-9216) (-8192),
    T 0 3 8 2 1 1 (0) (-24576), T 2 2 8 2 1 1 (122880) (-92160), T 4 1 8 2 1 1 (-153600) (153600), T 1 3 9 1 1 1 (12288) (24576),
    T 3 2 9 1 1 1 (-5120) (-10240), T 1 3 10 0 1 1 (36864) (12288), T 3 2 10 0 1 1 (-46080) (-15360), T 1 1 0 11 0 1 (3072) (-9216),
    T 3 0 0 11 0 1 (5120) (-15360), T 2 1 1 10 0 1 (-7680) (11520), T 0 2 2 9 0 1 (6144) (0), T 2 1 2 9 0 1 (56320) (-61440),
    T 4 0 2 9 0 1 (-67200) (137600), T 1 2 3 8 0 1 (-3072) (9216), T 3 1 3 8 0 1 (21760) (-33280), T 2 1 3 8 0 1 (-76800) (122880),
    T 4 0 3 8 0 1 (96000) (-153600), T 1 2 4 7 0 1 (30720) (-61440), T 3 1 4 7 0 1 (-225280) (304640), T 5 0 4 7 0 1 (147200) (-265600),
    T 0 3 5 6 0 1 (-3072) (0), T 2 2 5 6 0 1 (11520) (-26880), T 1 2 5 6 0 1 (-49152) (86016), T 3 1 5 6 0 1 (281600) (-460800),
    T 5 0 5 6 0 1 (-275200) (441600), T 0 3 6 5 0 1 (-12288) (-24576), T 2 2 6 5 0 1 (-158720) (197120), T 4 1 6 5 0 1 (105600) (-147200),
    T 1 3 7 4 0 1 (6144) (-3072), T 0 3 7 4 0 1 (-12288) (12288), T 2 2 7 4 0 1 (168960) (-276480), T 4 1 7 4 0 1 (-192000) (326400),
    T 1 3 8 3 0 1 (12288) (70656), T 3 2 8 3 0 1 (58880) (2560), T 0 4 9 2 0 1 (2048) (1024), T 1 3 9 2 0 1 (36864) (-49152),
    T 3 2 9 2 0 1 (-46080) (61440), T 0 4 10 1 0 1 (6144) (6144), T 2 3 10 1 0 1 (-2560) (-2560), T 0 4 11 0 0 1 (4096) (0),
    T 2 3 11 0 0 1 (-5120) (0), T 0 1 0 5 7 0 (-12288) (-8192), T 2 0 0 5 7 0 (-30720) (-20480), T 0 1 1 4 7 0 (-8192) (-4096),
    T 2 0 1 4 7 0 (235520) (143360), T 0 1 2 3 7 0 (217088) (135168), T 2 0 2 3 7 0 (-614400) (-378880), T 0 1 3 2 7 0 (-409600) (-253952),
    T 2 0 3 2 7 0 (675840) (419840), T 0 1 4 1 7 0 (212992) (131072), T 2 0 4 1 7 0 (-266240) (-163840), T 0 1 0 6 6 0 (24576) (12288),
    T 2 0 0 6 6 0 (-112640) (-81920), T 1 1 1 5 6 0 (24576) (8192), T 0 1 1 5 6 0 (-327680) (-192512), T 3 0 1 5 6 0 (-15360) (-5120),
    T 2 0 1 5 6 0 (757760) (471040), T 1 1 2 4 6 0 (-104448) (-65536), T 0 1 2 4 6 0 (860160) (528384), T 3 0 2 4 6 0 (419840) (250880),
    T 2 0 2 4 6 0 (-1372160) (-849920), T 1 1 3 3 6 0 (788480) (501760), T 0 1 3 3 6 0 (-606208) (-376832), T 3 0 3 3 6 0 (-2001920) (-1239040),
    T 2 0 3 3 6 0 (757760) (471040), T 1 1 4 2 6 0 (-2002944) (-1241088), T 3 0 4 2 6 0 (3292160) (2053120), T 1 1 5 1 6 0 (1417216) (868352),
    T 3 0 5 1 6 0 (-1771520) (-1085440), T 1 1 0 7 5 0 (24576) (8192), T 0 1 0 7 5 0 (135168) (81920), T 3 0 0 7 5 0 (-15360) (-5120),
    T 2 0 0 7 5 0 (-194560) (-143360), T 1 1 1 6 5 0 (-30720) (-61440), T 0 1 1 6 5 0 (-614400) (-368640), T 3 0 1 6 5 0 (-30720) (-61440),
    T 2 0 1 6 5 0 (890880) (552960), T 0 2 2 5 5 0 (-49152) (-32768), T 2 1 2 5 5 0 (30720) (25600), T 1 1 2 5 5 0 (-651264) (-319488),
    T 0 1 2 5 5 0 (638976) (393216), T 3 0 2 5 5 0 (1356800) (870400), T 2 0 2 5 5 0 (-798720) (-491520), T 0 2 3 4 5 0 (245760) (151552),
    T 2 1 3 4 5 0 (-220160) (-168960), T 1 1 3 4 5 0 (2961408) (1806336), T 4 0 3 4 5 0 (89600) (64000), T 3 0 3 4 5 0 (-4608000) (-2867200),
    T 0 2 4 3 5 0 (-245760) (-143360), T 2 1 4 3 5 0 (793600) (532480), T 1 1 4 3 5 0 (-3047424) (-1916928), T 4 0 4 3 5 0 (-1740800) (-1100800),
    T 3 0 4 3 5 0 (3809280) (2396160), T 0 2 5 2 5 0 (-196608) (-122880), T 2 1 5 2 5 0 (-2877440) (-1751040), T 4 0 5 2 5 0 (5312000) (3328000),
    T 0 2 6 1 5 0 (245760) (147456), T 2 1 6 1 5 0 (3133440) (1904640), T 4 0 6 1 5 0 (-4300800) (-2611200), T 1 1 0 8 4 0 (73728) (4096),
    T 0 1 0 8 4 0 (147456) (94208), T 3 0 0 8 4 0 (-66560) (-56320), T 2 0 0 8 4 0 (-174080) (-122880), T 2 1 1 7 4 0 (0) (10240),
    T 1 1 1 7 4 0 (-116736) (-69632), T 0 1 1 7 4 0 (-294912) (-180224), T 3 0 1 7 4 0 (-5120) (-87040), T 2 0 1 7 4 0 (368640) (225280),
    T 0 2 2 6 4 0 (-122880) (-90112), T 2 1 2 6 4 0 (66560) (-87040), T 1 1 2 6 4 0 (-1179648) (-638976), T 4 0 2 6 4 0 (89600) (64000),
    T 3 0 2 6 4 0 (1715200) (1049600), T 1 2 3 5 4 0 (-12288) (-4096), T 0 2 3 5 4 0 (368640) (249856), T 2 1 3 5 4 0 (-112640) (128000),
    T 1 1 3 5 4 0 (2285568) (1376256), T 4 0 3 5 4 0 (307200) (307200), T 3 0 3 5 4 0 (-2856960) (-1720320), T 1 2 4 4 4 0 (417792) (221184),
    T 0 2 4 4 4 0 (147456) (98304), T 3 1 4 4 4 0 (-220160) (-120320), T 2 1 4 4 4 0 (2165760) (1320960), T 4 0 4 4 4 0 (-4313600) (-2790400),
    T 1 2 5 3 4 0 (-1044480) (-604160), T 0 2 5 3 4 0 (-540672) (-344064), T 3 1 5 3 4 0 (432640) (250880), T 2 1 5 3 4 0 (-4485120) (-2949120),
    T 5 0 5 3 4 0 (-204800) (-153600), T 4 0 5 3 4 0 (6451200) (4224000), T 1 2 6 2 4 0 (-294912) (-159744), T 3 1 6 2 4 0 (-655360) (-261120),
    T 5 0 6 2 4 0 (2969600) (1843200), T 1 2 7 1 4 0 (1302528) (761856), T 3 1 7 1 4 0 (2017280) (1218560), T 5 0 7 1 4 0 (-4556800) (-2713600),
    T 2 1 0 9 3 0 (0) (5120), T 1 1 0 9 3 0 (73728) (-16384), T 0 1 0 9 3 0 (49152) (32768), T 3 0 0 9 3 0 (-87040) (-97280),
    T 2 0 0 9 3 0 (-61440) (-40960), T 2 1 1 8 3 0 (76800) (-66560), T 1 1 1 8 3 0 (-36864) (49152), T 4 0 1 8 3 0 (25600) (-25600),
    T 3 0 1 8 3 0 (-20480) (-92160), T 1 2 2 7 3 0 (-12288) (-4096), T 0 2 2 7 3 0 (-98304) (-81920), T 2 1 2 7 3 0 (-66560) (-46080),
    T 1 1 2 7 3 0 (-638976) (-376832), T 4 0 2 7 3 0 (268800) (307200), T 3 0 2 7 3 0 (798720) (471040), T 1 2 3 6 3 0 (-49152) (-98304),
    T 0 2 3 6 3 0 (24576) (49152), T 3 1 3 6 3 0 (-30720) (2560), T 2 1 3 6 3 0 (-92160) (215040), T 4 0 3 6 3 0 (563200) (166400),
    T 0 3 4 5 3 0 (12288) (8192), T 1 2 4 5 3 0 (823296) (561152), T 0 2 4 5 3 0 (393216) (245760), T 3 1 4 5 3 0 (-424960) (-158720),
    T 2 1 4 5 3 0 (2027520) (983040), T 5 0 4 5 3 0 (-294400) (-12800), T 4 0 4 5 3 0 (-3148800) (-1612800), T 0 3 5 4 3 0 (49152) (20480),
    T 2 2 5 4 3 0 (5120) (15360), T 1 2 5 4 3 0 (-380928) (-147456), T 3 1 5 4 3 0 (-481280) (-117760), T 5 0 5 4 3 0 (-640000) (-832000),
    T 0 3 6 3 3 0 (-184320) (-102400), T 2 2 6 3 3 0 (-916480) (-599040), T 1 2 6 3 3 0 (-1867776) (-1277952), T 4 1 6 3 3 0 (460800) (243200),
    T 3 1 6 3 3 0 (-819200) (-819200), T 5 0 6 3 3 0 (3942400) (3020800), T 0 3 7 2 3 0 (24576) (24576), T 2 2 7 2 3 0 (542720) (501760),
    T 4 1 7 2 3 0 (588800) (486400), T 6 0 7 2 3 0 (192000) (64000), T 0 3 8 1 3 0 (98304) (49152), T 2 2 8 1 3 0 (2088960) (1167360),
    T 4 1 8 1 3 0 (-1331200) (-716800), T 6 0 8 1 3 0 (-1792000) (-1024000), T 2 1 0 10 2 0 (15360) (-5120), T 1 1 0 10 2 0 (24576) (-12288),
    T 4 0 0 10 2 0 (25600) (-25600), T 3 0 0 10 2 0 (-35840) (-46080), T 2 1 1 9 2 0 (138240) (-138240), T 1 1 1 9 2 0 (24576) (49152),
    T 3 0 1 9 2 0 (-30720) (-61440), T 1 2 2 8 2 0 (-36864) (-32768), T 0 2 2 8 2 0 (-24576) (-24576), T 3 1 2 8 2 0 (-51200) (-12800),
    T 2 1 2 8 2 0 (-163840) (184320), T 4 0 2 8 2 0 (281600) (64000), T 1 2 3 7 2 0 (-73728) (-167936), T 0 2 3 7 2 0 (-98304) (-49152),
    T 3 1 3 7 2 0 (-58880) (-28160), T 2 1 3 7 2 0 (-184320) (-122880), T 5 0 3 7 2 0 (-262400) (339200), T 4 0 3 7 2 0 (384000) (230400),
    T 0 3 4 6 2 0 (49152) (28672), T 2 2 4 6 2 0 (71680) (71680), T 1 2 4 6 2 0 (319488) (393216), T 3 1 4 6 2 0 (-332800) (256000),
    T 5 0 4 6 2 0 (-25600) (-723200), T 0 3 5 5 2 0 (98304) (45056), T 2 2 5 5 2 0 (312320) (87040), T 1 2 5 5 2 0 (786432) (466944),
    T 4 1 5 5 2 0 (0) (83200), T 3 1 5 5 2 0 (92160) (-737280), T 5 0 5 5 2 0 (-1344000) (192000), T 1 3 6 4 2 0 (-55296) (-28672),
    T 0 3 6 4 2 0 (-147456) (-61440), T 2 2 6 4 2 0 (-1320960) (-430080), T 4 1 6 4 2 0 (352000) (339200), T 6 0 6 4 2 0 (416000) (-288000),
    T 1 3 7 3 2 0 (-301056) (-223232), T 0 3 7 3 2 0 (-147456) (-98304), T 3 2 7 3 2 0 (135680) (53760), T 2 2 7 3 2 0 (-1413120) (-1351680),
    T 4 1 7 3 2 0 (1689600) (1228800), T 6 0 7 3 2 0 (384000) (768000), T 1 3 8 2 2 0 (331776) (294912), T 3 2 8 2 2 0 (701440) (634880),
    T 5 1 8 2 2 0 (-256000) (-256000), T 1 3 9 1 2 0 (393216) (172032), T 3 2 9 1 2 0 (737280) (399360), T 5 1 9 1 2 0 (-1536000) (-768000),
    T 2 1 0 11 1 0 (30720) (-25600), T 4 0 0 11 1 0 (51200) (-51200), T 3 1 1 10 1 0 (-10240) (17920), T 2 1 1 10 1 0 (61440) (-61440),
    T 4 0 1 10 1 0 (-25600) (25600), T 1 2 2 9 1 0 (-36864) (-53248), T 3 1 2 9 1 0 (-30720) (-163840), T 2 1 2 9 1 0 (-61440) (122880),
    T 5 0 2 9 1 0 (-172800) (198400), T 4 0 2 9 1 0 (76800) (-153600), T 2 2 3 8 1 0 (-15360) (15360), T 1 2 3 8 1 0 (-36864) (-73728),
    T 3 1 3 8 1 0 (-240640) (312320), T 5 0 3 8 1 0 (51200) (-89600), T 0 3 4 7 1 0 (61440) (32768), T 2 2 4 7 1 0 (281600) (15360),
    T 1 2 4 7 1 0 (-98304) (49152), T 4 1 4 7 1 0 (140800) (179200), T 3 1 4 7 1 0 (204800) (-307200), T 5 0 4 7 1 0 (-102400) (307200),
    T 1 3 5 6 1 0 (6144) (12288), T 0 3 5 6 1 0 (49152) (24576), T 2 2 5 6 1 0 (92160) (430080), T 4 1 5 6 1 0 (-217600) (332800),
    T 6 0 5 6 1 0 (496000) (-688000), T 1 3 6 5 1 0 (-110592) (-139264), T 0 3 6 5 1 0 (49152) (49152), T 3 2 6 5 1 0 (-235520) (-189440),
    T 2 2 6 5 1 0 (307200) (-122880), T 4 1 6 5 1 0 (0) (-537600), T 6 0 6 5 1 0 (-576000) (768000), T 0 4 7 4 1 0 (-8192) (-4096),
    T 1 3 7 4 1 0 (-393216) (-110592), T 3 2 7 4 1 0 (-404480) (266240), T 5 1 7 4 1 0 (192000) (-384000), T 0 4 8 3 1 0 (-16384) (-20480),
    T 2 3 8 3 1 0 (71680) (30720), T 1 3 8 3 1 0 (-245760) (-245760), T 3 2 8 3 1 0 (307200) (-307200), T 5 1 8 3 1 0 (0) (768000),
    T 0 4 9 2 1 0 (8192) (24576), T 2 3 9 2 1 0 (440320) (389120), T 4 2 9 2 1 0 (-179200) (-166400), T 0 4 10 1 1 0 (16384) (0),
    T 2 3 10 1 1 0 (348160) (122880), T 4 2 10 1 1 0 (-460800) (-153600), T 2 1 0 12 0 0 (15360) (-15360), T 4 0 0 12 0 0 (25600) (-25600),
    T 3 1 1 11 0 0 (-10240) (17920), T 1 2 2 10 0 0 (-12288) (-24576), T 3 1 2 10 0 0 (10240) (-133120), T 5 0 2 10 0 0 (-172800) (198400),
    T 2 2 3 9 0 0 (-15360) (15360), T 4 1 3 9 0 0 (25600) (-44800), T 3 1 3 9 0 0 (-112640) (184320), T 5 0 3 9 0 0 (140800) (-230400),
    T 0 3 4 8 0 0 (24576) (12288), T 2 2 4 8 0 0 (194560) (-40960), T 4 1 4 8 0 0 (-108800) (608000), T 6 0 4 8 0 0 (272000) (-336000),
    T 1 3 5 7 0 0 (6144) (12288), T 3 2 5 7 0 0 (38400) (-38400), T 2 2 5 7 0 0 (-122880) (184320), T 4 1 5 7 0 0 (435200) (-691200),
    T 6 0 5 7 0 0 (-352000) (576000), T 1 3 6 6 0 0 (-49152) (-98304), T 3 2 6 6 0 0 (-542720) (220160), T 5 1 6 6 0 0 (-32000) (-448000),
    T 0 4 7 5 0 0 (-8192) (-4096), T 2 3 7 5 0 0 (-15360) (-30720), T 1 3 7 5 0 0 (-24576) (73728), T 3 2 7 5 0 0 (337920) (-552960),
    T 5 1 7 5 0 0 (-384000) (576000), T 0 4 8 4 0 0 (-24576) (-24576), T 2 3 8 4 0 0 (-20480) (179200), T 4 2 8 4 0 0 (332800) (89600),
    T 1 4 9 3 0 0 (20480) (10240), T 0 4 9 3 0 0 (-16384) (0), T 2 3 9 3 0 0 (81920) (-184320), T 4 2 9 3 0 0 (-76800) (230400),
    T 1 4 10 2 0 0 (61440) (61440), T 3 3 10 2 0 0 (-25600) (-25600), T 1 4 11 1 0 0 (40960) (0), T 3 3 11 1 0 0 (-51200) (0)
  ]

private def pt0_c : ZPPoly := [
    T 0 0 4 0 4 4 (544) (336), T 0 0 3 2 3 4 (-512) (-320), T 1 0 4 1 3 4 (200) (120), T 1 0 5 0 3 4 (1040) (640),
    T 0 0 2 4 2 4 (192) (96), T 1 0 3 3 2 4 (-120) (-120), T 1 0 4 2 2 4 (-720) (-480), T 0 0 1 6 1 4 (0) (-64),
    T 1 0 2 5 1 4 (120) (-120), T 1 0 3 4 1 4 (240) (0), T 0 1 4 3 1 4 (-32) (48), T 0 0 0 8 0 4 (32) (-48),
    T 1 0 1 7 0 4 (120) (-200), T 1 0 2 6 0 4 (80) (-160), T 0 1 3 5 0 4 (-128) (208), T 0 1 4 4 0 4 (208) (-336),
    T 2 0 4 4 0 4 (-260) (420), T 1 0 3 1 5 3 (-3360) (-2080), T 0 0 3 1 5 3 (-5376) (-3328), T 1 0 4 0 5 3 (5440) (3360),
    T 1 0 2 3 4 3 (2400) (1440), T 0 0 2 3 4 3 (3840) (2304), T 1 0 3 2 4 3 (-12800) (-8000), T 1 0 4 1 4 3 (-1216) (-832),
    T 2 0 5 0 4 3 (7520) (4640), T 1 0 1 5 3 3 (-480) (-480), T 0 0 1 5 3 3 (-768) (-768), T 1 0 2 4 3 3 (7200) (3840),
    T 0 1 3 3 3 3 (0) (192), T 1 0 3 3 3 3 (-2432) (-2304), T 0 1 4 2 3 3 (-192) (0), T 2 0 4 2 3 3 (-5440) (-3680),
    T 0 1 5 1 3 3 (-5376) (-3328), T 2 0 5 1 3 3 (13760) (8320), T 1 1 6 0 3 3 (2080) (1280), T 1 0 0 7 2 3 (160) (-160),
    T 0 0 0 7 2 3 (256) (-256), T 1 0 1 6 2 3 (-960) (-1600), T 0 1 2 5 2 3 (-384) (576), T 1 0 2 5 2 3 (3072) (-576),
    T 0 1 3 4 2 3 (384) (-384), T 2 0 3 4 2 3 (2400) (1120), T 0 1 4 3 2 3 (4352) (1536), T 2 0 4 3 2 3 (-5440) (-3840),
    T 1 1 5 2 2 3 (-3264) (-1728), T 1 1 6 1 2 3 (-7680) (-4800), T 1 0 0 8 1 3 (-160) (480), T 1 0 1 7 1 3 (640) (-1920),
    T 0 1 2 6 1 3 (-384) (576), T 2 0 2 6 1 3 (2560) (-5280), T 0 1 3 5 1 3 (0) (-2048), T 2 0 3 5 1 3 (1920) (-2240),
    T 1 1 4 4 1 3 (-288) (2944), T 1 1 5 3 1 3 (5632) (-896), T 3 0 5 3 1 3 (-2240) (3520), T 0 2 6 2 1 3 (-192) (192),
    T 1 0 0 9 0 3 (192) (-256), T 2 0 1 8 0 3 (2240) (-3520), T 0 1 2 7 0 3 (256) (-256), T 2 0 2 7 0 3 (2240) (-3520),
    T 1 1 3 6 0 3 (-1664) (2432), T 1 1 4 5 0 3 (3712) (-6976), T 3 0 4 5 0 3 (-4640) (7520), T 0 2 5 4 0 3 (-768) (1280),
    T 0 2 6 3 0 3 (1280) (-2048), T 2 1 6 3 0 3 (-1600) (2560), T 1 0 2 2 6 2 (24960) (15360), T 0 0 2 2 6 2 (19968) (12288),
    T 1 0 3 1 6 2 (-40320) (-24960), T 1 0 1 4 5 2 (-11520) (-7680), T 0 0 1 4 5 2 (-9216) (-6144), T 0 1 2 3 5 2 (-1536) (-768),
    T 1 0 2 3 5 2 (78720) (48000), T 0 1 3 2 5 2 (4608) (3072), T 2 0 3 2 5 2 (-10560) (-6720), T 1 0 3 2 5 2 (-28416) (-18432),
    T 0 1 4 1 5 2 (-3840) (-2304), T 2 0 4 1 5 2 (-38400) (-24000), T 1 0 0 6 4 2 (1920) (0), T 0 0 0 6 4 2 (1536) (0),
    T 0 1 1 5 4 2 (0) (768), T 1 0 1 5 4 2 (-28800) (-19200), T 0 1 2 4 4 2 (-3840) (-2304), T 2 0 2 4 4 2 (-6720) (-2880),
    T 1 0 2 4 4 2 (34560) (15360), T 0 1 3 3 4 2 (5376) (1536), T 2 0 3 3 4 2 (17280) (9600), T 1 1 4 2 4 2 (31104) (19968),
    T 0 1 4 2 4 2 (41472) (24576), T 2 0 4 2 4 2 (-76800) (-49920), T 1 1 5 1 4 2 (-66432) (-40704), T 3 0 5 1 4 2 (24000) (14400),
    T 1 0 0 7 3 2 (1920) (3840), T 0 1 1 6 3 2 (0) (1536), T 2 0 1 6 3 2 (6720) (-960), T 1 0 1 6 3 2 (-4608) (-13056),
    T 0 1 2 5 3 2 (-768) (-3072), T 2 0 2 5 3 2 (-24000) (-26880), T 1 1 3 4 3 2 (-17664) (-2688), T 0 1 3 4 3 2 (-18432) (-15360),
    T 2 0 3 4 3 2 (34560) (0), T 1 1 4 3 3 2 (99840) (57600), T 3 0 4 3 3 2 (10560) (11520), T 0 2 5 2 3 2 (1536) (1536),
    T 1 1 5 2 3 2 (-3072) (-9984), T 3 0 5 2 3 2 (30720) (23040), T 0 2 6 1 3 2 (-3072) (-1536), T 2 1 6 1 3 2 (-56640) (-34560),
    T 2 0 0 8 2 2 (960) (-2880), T 1 0 0 8 2 2 (1536) (-768), T 0 1 1 7 2 2 (0) (768), T 2 0 1 7 2 2 (15360) (1920),
    T 1 1 2 6 2 2 (-2688) (8064), T 0 1 2 6 2 2 (4608) (-1536), T 2 0 2 6 2 2 (5760) (-38400), T 1 1 3 5 2 2 (-30336) (-26112),
    T 3 0 3 5 2 2 (-3840) (-17280), T 0 2 4 4 2 2 (-2304) (2304), T 1 1 4 4 2 2 (39936) (-8448), T 3 0 4 4 2 2 (26880) (15360),
    T 0 2 5 3 2 2 (3840) (-768), T 2 1 5 3 2 2 (28800) (36480), T 0 2 6 2 2 2 (23040) (9216), T 2 1 6 2 2 2 (-88320) (-63360),
    T 4 0 6 2 2 2 (-9600) (9600), T 1 2 7 1 2 2 (-19968) (-11136), T 2 0 0 9 1 2 (-4800) (4800), T 2 0 1 8 1 2 (11520) (-7680),
    T 1 1 2 7 1 2 (-2688) (11904), T 3 0 2 7 1 2 (33600) (-48000), T 1 1 3 6 1 2 (6144) (-29952), T 3 0 3 6 1 2 (5760) (-36480),
    T 0 2 4 5 1 2 (-2304) (2304), T 2 1 4 5 1 2 (-20160) (5760), T 0 2 5 4 1 2 (-6144) (-12288), T 2 1 5 4 1 2 (49920) (-26880),
    T 4 0 5 4 1 2 (-28800) (48000), T 1 2 6 3 1 2 (5760) (19200), T 1 2 7 2 1 2 (28416) (-768), T 3 1 7 2 1 2 (-11520) (15360),
    T 0 3 8 1 1 2 (-768) (0), T 2 0 0 10 0 2 (-1920) (1920), T 3 0 1 9 0 2 (14400) (-24000), T 1 1 2 8 0 2 (1536) (-768),
    T 3 0 2 8 0 2 (19200) (-28800), T 2 1 3 7 0 2 (-3840) (9600), T 0 2 4 6 0 2 (1536) (0), T 2 1 4 6 0 2 (32640) (-53760),
    T 4 0 4 6 0 2 (-31200) (50400), T 1 2 5 5 0 2 (-10752) (13056), T 1 2 6 4 0 2 (13056) (-31488), T 3 1 6 4 0 2 (-21120) (34560),
    T 0 3 7 3 0 2 (-1536) (3072), T 0 3 8 2 0 2 (3072) (-4608), T 2 2 8 2 0 2 (-3840) (5760), T 0 1 1 3 7 1 (8192) (5120),
    T 1 0 1 3 7 1 (-61440) (-38400), T 0 0 1 3 7 1 (-32768) (-20480), T 0 1 2 2 7 1 (-39936) (-24576), T 1 0 2 2 7 1 (99840) (61440),
    T 0 1 3 1 7 1 (64512) (39936), T 0 1 4 0 7 1 (-34816) (-21504), T 0 1 0 5 6 1 (-2048) (-1024), T 1 0 0 5 6 1 (15360) (7680),
    T 0 0 0 5 6 1 (8192) (4096), T 0 1 1 4 6 1 (32768) (20480), T 2 0 1 4 6 1 (5120) (5120), T 1 0 1 4 6 1 (-163840) (-102400),
    T 0 1 2 3 6 1 (-82944) (-52224), T 2 0 2 3 6 1 (23040) (15360), T 1 0 2 3 6 1 (104448) (60416), T 1 1 3 2 6 1 (-55296) (-33792),
    T 0 1 3 2 6 1 (45056) (26624), T 2 0 3 2 6 1 (99840) (61440), T 1 1 4 1 6 1 (178176) (110592), T 0 1 4 1 6 1 (20480) (12288),
    T 2 0 4 1 6 1 (-25600) (-15360), T 1 1 5 0 6 1 (-144384) (-89088), T 0 1 0 6 5 1 (-6144) (-3072), T 1 0 0 6 5 1 (30720) (23040),
    T 0 1 1 5 5 1 (36864) (21504), T 2 0 1 5 5 1 (61440) (30720), T 1 0 1 5 5 1 (-55296) (-49152), T 1 1 2 4 5 1 (15360) (15360),
    T 0 1 2 4 5 1 (-18432) (-15360), T 2 0 2 4 5 1 (-46080) (-38400), T 1 1 3 3 5 1 (-276480) (-168960), T 0 1 3 3 5 1 (-135168) (-86016),
    T 3 0 3 3 5 1 (-55680) (-24960), T 2 0 3 3 5 1 (184320) (92160), T 0 2 4 2 5 1 (-15360) (-9216), T 1 1 4 2 5 1 (388608) (231936),
    T 3 0 4 2 5 1 (26880) (24960), T 0 2 5 1 5 1 (49152) (30720), T 2 1 5 1 5 1 (122880) (76800), T 1 1 5 1 5 1 (86016) (49152),
    T 3 0 5 1 5 1 (-107520) (-61440), T 0 2 6 0 5 1 (-39936) (-24576), T 2 1 6 0 5 1 (-199680) (-122880), T 0 1 0 7 4 1 (-6144) (-3072),
    T 2 0 0 7 4 1 (-7680) (-15360), T 1 0 0 7 4 1 (9216) (3072), T 1 1 1 6 4 1 (-6144) (3072), T 0 1 1 6 4 1 (8192) (2048),
    T 2 0 1 6 4 1 (130560) (92160), T 1 1 2 5 4 1 (70656) (49152), T 0 1 2 5 4 1 (49152) (24576), T 3 0 2 5 4 1 (-17280) (-5760),
    T 2 0 2 5 4 1 (-30720) (-107520), T 0 2 3 4 4 1 (6144) (6144), T 1 1 3 4 4 1 (-390144) (-273408), T 3 0 3 4 4 1 (-161280) (-111360),
    T 0 2 4 3 4 1 (-49152) (-30720), T 2 1 4 3 4 1 (-23040) (15360), T 1 1 4 3 4 1 (89088) (24576), T 3 0 4 3 4 1 (1280) (-29440),
    T 0 2 5 2 4 1 (49152) (24576), T 2 1 5 2 4 1 (345600) (215040), T 4 0 5 2 4 1 (105600) (86400), T 1 2 6 1 4 1 (67584) (43008),
    T 0 2 6 1 4 1 (24576) (12288), T 2 1 6 1 4 1 (92160) (46080), T 4 0 6 1 4 1 (-153600) (-76800), T 1 2 7 0 4 1 (-110592) (-67584),
    T 3 1 7 0 4 1 (-92160) (-56320), T 0 1 0 8 3 1 (-2048) (-1024), T 2 0 0 8 3 1 (-38400) (0), T 1 1 1 7 3 1 (-12288) (6144),
    T 0 1 1 7 3 1 (-4096) (-4096), T 3 0 1 7 3 1 (9600) (-28800), T 2 0 1 7 3 1 (81920) (5120), T 1 1 2 6 3 1 (92160) (46080),
    T 3 0 2 6 3 1 (32640) (-30720), T 0 2 3 5 3 1 (12288) (12288), T 2 1 3 5 3 1 (30720) (72960), T 1 1 3 5 3 1 (-49152) (-98304),
    T 3 0 3 5 3 1 (-89600) (-256000), T 0 2 4 4 3 1 (-21504) (-21504), T 2 1 4 4 3 1 (-126720) (-122880), T 4 0 4 4 3 1 (6400) (35200),
    T 1 2 5 3 3 1 (-110592) (-44544), T 0 2 5 3 3 1 (-122880) (-86016), T 2 1 5 3 3 1 (322560) (92160), T 4 0 5 3 3 1 (134400) (140800),
    T 1 2 6 2 3 1 (281088) (162816), T 3 1 6 2 3 1 (-39040) (30720), T 0 3 7 1 3 1 (9216) (6144), T 1 2 7 1 3 1 (73728) (24576),
    T 3 1 7 1 3 1 (-30720) (-10240), T 5 0 7 1 3 1 (-76800) (-25600), T 0 3 8 0 3 1 (-15360) (-9216), T 2 2 8 0 3 1 (-76800) (-46080),
    T 3 0 0 9 2 1 (9600) (-9600), T 2 0 0 9 2 1 (-15360) (0), T 1 1 1 8 2 1 (-6144) (3072), T 3 0 1 8 2 1 (-19200) (-19200),
    T 2 1 2 7 2 1 (-30720) (19200), T 1 1 2 7 2 1 (24576) (-12288), T 3 0 2 7 2 1 (115200) (-134400), T 0 2 3 6 2 1 (6144) (6144),
    T 2 1 3 6 2 1 (153600) (84480), T 4 0 3 6 2 1 (67200) (-86400), T 1 2 4 5 2 1 (6144) (35328), T 0 2 4 5 2 1 (36864) (12288),
    T 2 1 4 5 2 1 (61440) (-230400), T 4 0 4 5 2 1 (57600) (0), T 1 2 5 4 2 1 (-224256) (-156672), T 3 1 5 4 2 1 (-134400) (19200),
    T 0 3 6 3 2 1 (-9216) (0), T 1 2 6 3 2 1 (61440) (-46080), T 3 1 6 3 2 1 (-107520) (-119040), T 5 0 6 3 2 1 (-38400) (115200),
    T 0 3 7 2 2 1 (18432) (6144), T 2 2 7 2 2 1 (138240) (138240), T 0 3 8 1 2 1 (12288) (0), T 2 2 8 1 2 1 (46080) (0),
    T 4 1 8 1 2 1 (-76800) (0), T 1 3 9 0 2 1 (-21504) (-12288), T 3 0 0 10 1 1 (-9600) (28800), T 3 0 1 9 1 1 (-2560) (-17920),
    T 2 1 2 8 1 1 (-61440) (34560), T 4 0 2 8 1 1 (115200) (-201600), T 2 1 3 7 1 1 (122880) (-76800), T 4 0 3 7 1 1 (115200) (-134400),
    T 1 2 4 6 1 1 (21504) (50688), T 3 1 4 6 1 1 (41600) (25600), T 1 2 5 5 1 1 (-18432) (-98304), T 3 1 5 5 1 1 (-15360) (-299520),
    T 5 0 5 5 1 1 (-134400) (211200), T 0 3 6 4 1 1 (-9216) (0), T 2 2 6 4 1 1 (-126720) (19200), T 0 3 7 3 1 1 (-32768) (-32768),
    T 2 2 7 3 1 1 (276480) (15360), T 4 1 7 3 1 1 (-76800) (153600), T 1 3 8 2 1 1 (44544) (50688), T 1 3 9 1 1 1 (24576) (-12288),
    T 3 2 9 1 1 1 (-30720) (15360), T 0 4 10 0 1 1 (-2048) (-1024), T 3 0 0 11 0 1 (-8960) (20480), T 4 0 1 10 0 1 (44800) (-70400),
    T 2 1 2 9 0 1 (-15360) (0), T 4 0 2 9 0 1 (57600) (-108800), T 3 1 3 8 0 1 (-7680) (-2560), T 1 2 4 7 0 1 (9216) (3072),
    T 3 1 4 7 0 1 (151040) (-177920), T 5 0 4 7 0 1 (-92800) (150400), T 2 2 5 6 0 1 (-15360) (61440), T 0 3 6 5 0 1 (8192) (4096),
    T 2 2 6 5 0 1 (61440) (-153600), T 4 1 6 5 0 1 (-96000) (153600), T 1 3 7 4 0 1 (-28672) (14336), T 1 3 8 3 0 1 (9216) (-53248),
    T 3 2 8 3 0 1 (-30720) (53760), T 0 4 9 2 0 1 (0) (4096), T 0 4 10 1 0 1 (4096) (-4096), T 2 3 10 1 0 1 (-5120) (5120),
    T 2 0 0 4 8 0 (-25600) (-15360), T 1 0 0 4 8 0 (51200) (30720), T 0 0 0 4 8 0 (20480) (12288), T 0 1 1 3 8 0 (-32768) (-20480),
    T 2 0 1 3 8 0 (163840) (102400), T 1 0 1 3 8 0 (-81920) (-51200), T 0 1 2 2 8 0 (159744) (98304), T 2 0 2 2 8 0 (-399360) (-245760),
    T 0 1 3 1 8 0 (-258048) (-159744), T 2 0 3 1 8 0 (430080) (266240), T 0 1 4 0 8 0 (139264) (86016), T 2 0 4 0 8 0 (-174080) (-107520),
    T 0 1 0 5 7 0 (20480) (12288), T 2 0 0 5 7 0 (-102400) (-61440), T 1 0 0 5 7 0 (112640) (71680), T 1 1 1 4 7 0 (8192) (6144),
    T 0 1 1 4 7 0 (-196608) (-122880), T 2 0 1 4 7 0 (430080) (261120), T 1 0 1 4 7 0 (-94208) (-65536), T 1 1 2 3 7 0 (-88064) (-53248),
    T 0 1 2 3 7 0 (479232) (294912), T 3 0 2 3 7 0 (225280) (143360), T 2 0 2 3 7 0 (-803840) (-501760), T 1 1 3 2 7 0 (509952) (313344),
    T 0 1 3 2 7 0 (-344064) (-212992), T 3 0 3 2 7 0 (-1105920) (-675840), T 2 0 3 2 7 0 (430080) (266240), T 1 1 4 1 7 0 (-1105920) (-686080),
    T 3 0 4 1 7 0 (1781760) (1105920), T 1 1 5 0 7 0 (770048) (475136), T 3 0 5 0 7 0 (-962560) (-593920), T 1 1 0 6 6 0 (8192) (6144),
    T 0 1 0 6 6 0 (61440) (36864), T 2 0 0 6 6 0 (-215040) (-138240), T 1 0 0 6 6 0 (28672) (16384), T 1 1 1 5 6 0 (-12288) (-4096),
    T 0 1 1 5 6 0 (-294912) (-184320), T 3 0 1 5 6 0 (-30720) (-10240), T 2 0 1 5 6 0 (460800) (296960), T 0 2 2 4 6 0 (-20480) (-12288),
    T 1 1 2 4 6 0 (-184320) (-122880), T 0 1 2 4 6 0 (401408) (245760), T 3 0 2 4 6 0 (837120) (522240), T 2 0 2 4 6 0 (-430080) (-317440),
    T 0 2 3 3 6 0 (86016) (53248), T 2 1 3 3 6 0 (0) (10240), T 1 1 3 3 6 0 (1210368) (731136), T 3 0 3 3 6 0 (-2311680) (-1436160),
    T 0 2 4 2 6 0 (-36864) (-24576), T 2 1 4 2 6 0 (184320) (122880), T 1 1 4 2 6 0 (-1515520) (-942080), T 4 0 4 2 6 0 (-768000) (-460800),
    T 3 0 4 2 6 0 (1894400) (1177600), T 0 2 5 1 6 0 (-208896) (-131072), T 2 1 5 1 6 0 (-1136640) (-706560), T 4 0 5 1 6 0 (2457600) (1536000),
    T 0 2 6 0 6 0 (212992) (131072), T 2 1 6 0 6 0 (1331200) (819200), T 4 0 6 0 6 0 (-1996800) (-1228800), T 1 1 0 7 5 0 (24576) (18432),
    T 0 1 0 7 5 0 (61440) (36864), T 2 0 0 7 5 0 (-256000) (-138240), T 1 1 1 6 5 0 (-24576) (-18432), T 0 1 1 6 5 0 (-131072) (-81920),
    T 3 0 1 6 5 0 (-15360) (-30720), T 2 0 1 6 5 0 (225280) (102400), T 0 2 2 5 5 0 (-61440) (-36864), T 2 1 2 5 5 0 (-61440) (-15360),
    T 1 1 2 5 5 0 (-190464) (-135168), T 3 0 2 5 5 0 (1036800) (652800), T 0 2 3 4 5 0 (122880) (73728), T 2 1 3 4 5 0 (30720) (30720),
    T 1 1 3 4 5 0 (774144) (442368), T 4 0 3 4 5 0 (160000) (134400), T 3 0 3 4 5 0 (-1080320) (-829440), T 1 2 4 3 5 0 (116736) (79872),
    T 0 2 4 3 5 0 (208896) (122880), T 2 1 4 3 5 0 (645120) (337920), T 4 0 4 3 5 0 (-2176000) (-1312000), T 1 2 5 2 5 0 (-221184) (-135168),
    T 0 2 5 2 5 0 (-393216) (-245760), T 3 1 5 2 5 0 (-307200) (-153600), T 2 1 5 2 5 0 (-1843200) (-1167360), T 4 0 5 2 5 0 (2918400) (1843200),
    T 1 2 6 1 5 0 (-497664) (-319488), T 3 1 6 1 5 0 (460800) (307200), T 5 0 6 1 5 0 (1126400) (716800), T 1 2 7 0 5 0 (884736) (540672),
    T 3 1 7 0 5 0 (368640) (225280), T 5 0 7 0 5 0 (-1843200) (-1126400), T 1 1 0 8 4 0 (24576) (18432), T 0 1 0 8 4 0 (20480) (12288),
    T 3 0 0 8 4 0 (38400) (0), T 2 0 0 8 4 0 (-87040) (-46080), T 2 1 1 7 4 0 (0) (15360), T 1 1 1 7 4 0 (20480) (0),
    T 3 0 1 7 4 0 (-53760) (46080), T 0 2 2 6 4 0 (-61440) (-36864), T 2 1 2 6 4 0 (-261120) (-138240), T 1 1 2 6 4 0 (-192512) (-139264),
    T 4 0 2 6 4 0 (-19200) (-19200), T 3 0 2 6 4 0 (609280) (143360), T 1 2 3 5 4 0 (-36864) (-12288), T 0 2 3 5 4 0 (-12288) (-12288),
    T 2 1 3 5 4 0 (107520) (0), T 4 0 3 5 4 0 (294400) (166400), T 1 2 4 4 4 0 (473088) (301056), T 0 2 4 4 4 0 (368640) (221184),
    T 3 1 4 4 4 0 (130560) (184320), T 2 1 4 4 4 0 (614400) (184320), T 4 0 4 4 4 0 (-1369600) (-1030400), T 0 3 5 3 4 0 (36864) (24576),
    T 1 2 5 3 4 0 (-190464) (-165888), T 3 1 5 3 4 0 (-560640) (-353280), T 5 0 5 3 4 0 (-428800) (-185600), T 0 3 6 2 4 0 (-98304) (-61440),
    T 2 2 6 2 4 0 (-307200) (-153600), T 1 2 6 2 4 0 (-1179648) (-761856), T 3 1 6 2 4 0 (81920) (10240), T 5 0 6 2 4 0 (1740800) (1177600),
    T 0 3 7 1 4 0 (-12288) (-12288), T 4 1 7 1 4 0 (819200) (563200), T 0 3 8 0 4 0 (122880) (73728), T 2 2 8 0 4 0 (1075200) (645120),
    T 4 1 8 0 4 0 (-1024000) (-614400), T 6 0 8 0 4 0 (-640000) (-384000), T 1 1 0 9 3 0 (8192) (6144), T 3 0 0 9 3 0 (38400) (76800),
    T 2 1 1 8 3 0 (0) (30720), T 1 1 1 8 3 0 (24576) (8192), T 4 0 1 8 3 0 (19200) (-57600), T 3 0 1 8 3 0 (0) (-25600),
    T 0 2 2 7 3 0 (-20480) (-12288), T 2 1 2 7 3 0 (-353280) (-215040), T 4 0 2 7 3 0 (-57600) (-76800), T 1 2 3 6 3 0 (-73728) (-24576),
    T 0 2 3 6 3 0 (-49152) (-32768), T 3 1 3 6 3 0 (-15360) (84480), T 2 1 3 6 3 0 (61440) (-143360), T 4 0 3 6 3 0 (281600) (-332800),
    T 1 2 4 5 3 0 (516096) (294912), T 3 1 4 5 3 0 (445440) (199680), T 5 0 4 5 3 0 (67200) (54400), T 0 3 5 4 3 0 (73728) (49152),
    T 2 2 5 4 3 0 (30720) (107520), T 1 2 5 4 3 0 (208896) (49152), T 3 1 5 4 3 0 (348160) (-199680), T 5 0 5 4 3 0 (-518400) (-204800),
    T 0 3 6 3 3 0 (-49152) (-36864), T 2 2 6 3 3 0 (-568320) (-399360), T 4 1 6 3 3 0 (-428800) (-76800), T 1 3 7 2 3 0 (-165888) (-86016),
    T 0 3 7 2 3 0 (-147456) (-98304), T 2 2 7 2 3 0 (-798720) (-614400), T 4 1 7 2 3 0 (1024000) (716800), T 6 0 7 2 3 0 (256000) (256000),
    T 1 3 8 1 3 0 (104448) (55296), T 3 2 8 1 3 0 (378880) (296960), T 1 3 9 0 3 0 (344064) (196608), T 3 2 9 0 3 0 (143360) (81920),
    T 5 1 9 0 3 0 (-716800) (-409600), T 4 0 0 10 2 0 (6400) (-19200), T 3 0 0 10 2 0 (10240) (46080), T 2 1 1 9 2 0 (0) (15360),
    T 4 0 1 9 2 0 (-25600) (12800), T 3 1 2 8 2 0 (7680) (53760), T 2 1 2 8 2 0 (-92160) (-92160), T 4 0 2 8 2 0 (38400) (-268800),
    T 1 2 3 7 2 0 (-36864) (-12288), T 3 1 3 7 2 0 (-23040) (30720), T 5 0 3 7 2 0 (150400) (-195200), T 2 2 4 6 2 0 (-107520) (0),
    T 1 2 4 6 2 0 (61440) (0), T 3 1 4 6 2 0 (624640) (-209920), T 5 0 4 6 2 0 (160000) (-64000), T 0 3 5 5 2 0 (36864) (24576),
    T 2 2 5 5 2 0 (230400) (138240), T 4 1 5 5 2 0 (-115200) (38400), T 1 3 6 4 2 0 (69632) (67584), T 0 3 6 4 2 0 (131072) (73728),
    T 2 2 6 4 2 0 (-92160) (-368640), T 4 1 6 4 2 0 (-230400) (-268800), T 6 0 6 4 2 0 (-192000) (192000), T 1 3 7 3 2 0 (-358400) (-235520),
    T 3 2 7 3 2 0 (-122880) (99840), T 0 4 8 2 2 0 (-24576) (-12288), T 1 3 8 2 2 0 (-221184) (-196608), T 3 2 8 2 2 0 (153600) (0),
    T 5 1 8 2 2 0 (153600) (307200), T 0 4 9 1 2 0 (24576) (12288), T 2 3 9 1 2 0 (174080) (143360), T 0 4 10 0 2 0 (32768) (16384),
    T 2 3 10 0 2 0 (204800) (102400), T 4 2 10 0 2 0 (-307200) (-153600), T 4 0 0 11 1 0 (-32000) (32000), T 4 0 1 10 1 0 (-25600) (25600),
    T 3 1 2 9 1 0 (7680) (130560), T 5 0 2 9 1 0 (176000) (-272000), T 3 1 3 8 1 0 (102400) (-128000), T 5 0 3 8 1 0 (198400) (-243200),
    T 2 2 4 7 1 0 (-199680) (-30720), T 4 1 4 7 1 0 (6400) (-108800), T 2 2 5 6 1 0 (122880) (-122880), T 4 1 5 6 1 0 (76800) (-486400),
    T 6 0 5 6 1 0 (-192000) (320000), T 1 3 6 5 1 0 (131072) (108544), T 3 2 6 5 1 0 (53760) (184320), T 1 3 7 4 1 0 (-45056) (-90112),
    T 3 2 7 4 1 0 (353280) (-138240), T 5 1 7 4 1 0 (-230400) (307200), T 0 4 8 3 1 0 (-24576) (-12288), T 2 3 8 3 1 0 (-174080) (-25600),
    T 0 4 9 2 1 0 (-16384) (-16384), T 2 3 9 2 1 0 (20480) (-102400), T 4 2 9 2 1 0 (0) (153600), T 1 4 10 1 1 0 (45056) (38912),
    T 1 4 11 0 1 0 (49152) (16384), T 3 3 11 0 1 0 (-61440) (-20480), T 4 0 0 12 0 0 (-25600) (32000), T 5 0 1 11 0 0 (48000) (-80000),
    T 3 1 2 10 0 0 (10240) (46080), T 5 0 2 10 0 0 (96000) (-128000), T 4 1 3 9 0 0 (25600) (-19200), T 2 2 4 8 0 0 (-61440) (-30720),
    T 4 1 4 8 0 0 (83200) (-326400), T 6 0 4 8 0 0 (-104000) (168000), T 3 2 5 7 0 0 (-71680) (35840), T 1 3 6 6 0 0 (28672) (16384),
    T 3 2 6 6 0 0 (343040) (-107520), T 5 1 6 6 0 0 (-140800) (230400), T 2 3 7 5 0 0 (30720) (81920), T 0 4 8 4 0 0 (20480) (12288),
    T 2 3 8 4 0 0 (-92160) (-194560), T 4 2 8 4 0 0 (-76800) (115200), T 1 4 9 3 0 0 (-47104) (-12288), T 1 4 10 2 0 0 (8192) (-24576),
    T 3 3 10 2 0 0 (-10240) (30720), T 0 5 11 1 0 0 (4096) (4096), T 0 5 12 0 0 0 (4096) (0), T 2 4 12 0 0 0 (-5120) (0)
  ]

private def pt_k2 : ZPPoly := [
    T 0 0 5 0 1 6 (-4) (4), T 0 0 4 2 0 6 (1) (-1), T 0 0 4 0 3 5 (32) (32), T 0 0 3 2 2 5 (32) (-64),
    T 0 0 4 1 2 5 (16) (24), T 0 0 2 4 1 5 (48) (-80), T 0 0 3 3 1 5 (-16) (24), T 1 0 5 1 1 5 (-120) (120),
    T 0 0 2 5 0 5 (48) (-80), T 1 0 4 3 0 5 (-40) (80), T 0 1 6 1 0 5 (24) (-32), T 0 0 3 0 5 4 (-320) (-192),
    T 0 0 2 2 4 4 (32) (-160), T 0 0 3 1 4 4 (-384) (-224), T 0 0 4 0 4 4 (-112) (-128), T 0 0 1 4 3 4 (128) (-128),
    T 0 0 2 3 3 4 (-192) (-32), T 0 0 3 2 3 4 (-96) (0), T 1 0 4 1 3 4 (800) (800), T 1 0 5 0 3 4 (-320) (-480),
    T 0 0 1 5 2 4 (0) (128), T 0 0 2 4 2 4 (48) (-256), T 1 0 3 3 2 4 (864) (-1632), T 1 0 4 2 2 4 (384) (1248),
    T 0 1 5 1 2 4 (-160) (-192), T 0 1 6 0 2 4 (32) (-160), T 2 0 6 0 2 4 (-240) (-400), T 0 0 1 6 1 4 (-128) (256),
    T 1 0 2 5 1 4 (1184) (-1952), T 1 0 3 4 1 4 (-32) (-64), T 0 1 4 3 1 4 (96) (-128), T 0 1 5 2 1 4 (-288) (160),
    T 2 0 5 2 1 4 (-1440) (2080), T 1 1 7 0 1 4 (32) (-256), T 1 0 2 6 0 4 (1184) (-1952), T 0 1 4 4 0 4 (96) (-128),
    T 2 0 4 4 0 4 (-1400) (2280), T 1 1 6 2 0 4 (512) (-576), T 0 2 8 0 0 4 (32) (-48), T 0 0 1 2 6 3 (1024) (512),
    T 0 0 2 1 6 3 (256) (128), T 0 0 3 0 6 3 (2176) (1280), T 0 0 0 4 5 3 (-256) (-256), T 0 0 1 3 5 3 (2816) (1664),
    T 0 0 2 2 5 3 (-384) (640), T 1 0 3 1 5 3 (-6016) (-3712), T 0 0 3 1 5 3 (1280) (640), T 1 0 4 0 5 3 (7168) (4096),
    T 0 0 0 5 4 3 (-768) (-256), T 0 0 1 4 4 3 (1920) (2048), T 1 0 2 3 4 3 (1536) (-4608), T 0 0 2 3 4 3 (512) (-256),
    T 1 0 3 2 4 3 (-12544) (-3008), T 0 1 4 1 4 3 (2688) (1536), T 1 0 4 1 4 3 (1984) (-512), T 0 1 5 0 4 3 (768) (256),
    T 2 0 5 0 4 3 (5760) (3200), T 0 0 0 6 3 3 (-512) (-256), T 1 0 1 5 3 3 (3072) (-4096), T 0 0 1 5 3 3 (-128) (1408),
    T 1 0 2 4 3 3 (-4736) (1088), T 0 1 3 3 3 3 (896) (-768), T 1 0 3 3 3 3 (-1408) (-2816), T 0 1 4 2 3 3 (2304) (3968),
    T 2 0 4 2 3 3 (2880) (7360), T 0 1 5 1 3 3 (768) (512), T 2 0 5 1 3 3 (-3200) (-7680), T 1 1 6 0 3 3 (1536) (512),
    T 0 0 0 7 2 3 (0) (-256), T 1 0 1 6 2 3 (1536) (-768), T 0 1 2 5 2 3 (512) (-1024), T 1 0 2 5 2 3 (-2048) (-1216),
    T 0 1 3 4 2 3 (-128) (1664), T 2 0 3 4 2 3 (7360) (-13120), T 0 1 4 3 2 3 (1536) (256), T 2 0 4 3 2 3 (4800) (12480),
    T 1 1 5 2 2 3 (-4032) (-3584), T 1 1 6 1 2 3 (1920) (-640), T 3 0 6 1 2 3 (-4800) (-8000), T 0 2 7 0 2 3 (0) (-128),
    T 1 0 1 7 1 3 (-1536) (3328), T 0 1 2 6 1 3 (1024) (-2048), T 2 0 2 6 1 3 (11840) (-18880), T 0 1 3 5 1 3 (-1024) (2432),
    T 2 0 3 5 1 3 (640) (-3520), T 1 1 4 4 1 3 (192) (-256), T 1 1 5 3 1 3 (-3968) (-896), T 3 0 5 3 1 3 (-8000) (19200),
    T 0 2 6 2 1 3 (512) (-256), T 0 2 7 1 1 3 (-384) (896), T 2 1 7 1 1 3 (1280) (-3840), T 0 1 2 7 0 3 (512) (-1024),
    T 2 0 2 7 0 3 (11840) (-18880), T 1 1 4 5 0 3 (192) (-256), T 3 0 4 5 0 3 (-15200) (23200), T 0 2 6 3 0 3 (512) (-256),
    T 2 1 6 3 0 3 (4480) (-5440), T 1 2 8 1 0 3 (640) (-320), T 0 0 0 2 8 2 (1280) (768), T 0 0 1 1 8 2 (-4096) (-2560),
    T 0 0 2 0 8 2 (3328) (2048), T 0 0 0 3 7 2 (1024) (512), T 0 0 1 2 7 2 (-14848) (-8192), T 1 0 2 1 7 2 (-5632) (-3584),
    T 0 0 2 1 7 2 (4096) (2560), T 1 0 3 0 7 2 (9216) (5632), T 0 0 3 0 7 2 (-3584) (-2048), T 0 0 0 4 6 2 (-256) (1024),
    T 1 0 1 3 6 2 (13824) (4608), T 0 0 1 3 6 2 (-19968) (-12288), T 1 0 2 2 6 2 (-30720) (-15360), T 0 0 2 2 6 2 (3584) (1536),
    T 0 1 3 1 6 2 (-1536) (-1024), T 1 0 3 1 6 2 (42240) (25600), T 0 1 4 0 6 2 (2560) (1536), T 2 0 4 0 6 2 (6400) (3840),
    T 1 0 4 0 6 2 (-23808) (-13056), T 1 0 0 5 5 2 (-512) (-3584), T 0 0 0 5 5 2 (1536) (512), T 1 0 1 4 5 2 (49664) (30208),
    T 0 0 1 4 5 2 (-9216) (-3584), T 0 1 2 3 5 2 (-7680) (-6144), T 1 0 2 3 5 2 (-61952) (-21504), T 0 1 3 2 5 2 (-4608) (-512),
    T 2 0 3 2 5 2 (-60160) (-37120), T 1 0 3 2 5 2 (45824) (18688), T 0 1 4 1 5 2 (-10240) (-5632), T 2 0 4 1 5 2 (110080) (64000),
    T 1 1 5 0 5 2 (3584) (2048), T 0 1 5 0 5 2 (-2560) (-512), T 2 0 5 0 5 2 (-58880) (-30720), T 1 0 0 6 4 2 (-7680) (-2560),
    T 0 0 0 6 4 2 (1536) (-768), T 0 1 1 5 4 2 (2048) (0), T 1 0 1 5 4 2 (55552) (39424), T 0 1 2 4 4 2 (-22016) (-13312),
    T 2 0 2 4 4 2 (32640) (-37760), T 1 0 2 4 4 2 (-28416) (-10752), T 0 1 3 3 4 2 (-6144) (-512), T 2 0 3 3 4 2 (-170240) (-22400),
    T 1 1 4 2 4 2 (38400) (20480), T 0 1 4 2 4 2 (-5120) (-6656), T 2 0 4 2 4 2 (124800) (34560), T 1 1 5 1 4 2 (-28160) (-17920),
    T 3 0 5 1 4 2 (83200) (44800), T 0 2 6 0 4 2 (512) (256), T 1 1 6 0 4 2 (-14336) (-1792), T 3 0 6 0 4 2 (-64000) (-32000),
    T 1 0 0 7 3 2 (-9216) (-512), T 0 1 1 6 3 2 (4096) (2048), T 2 0 1 6 3 2 (23040) (-43520), T 1 0 1 6 3 2 (15104) (19968),
    T 0 1 2 5 3 2 (-16896) (-15360), T 2 0 2 5 3 2 (-2560) (27520), T 1 1 3 4 3 2 (17920) (-12800), T 0 1 3 4 3 2 (-5120) (4096),
    T 2 0 3 4 3 2 (-65280) (-40960), T 1 1 4 3 3 2 (34560) (75520), T 3 0 4 3 3 2 (-37760) (42880), T 0 2 5 2 3 2 (-6144) (-5120),
    T 1 1 5 2 3 2 (4096) (-19968), T 3 0 5 2 3 2 (99840) (-11520), T 0 2 6 1 3 2 (-4608) (-1536), T 2 1 6 1 3 2 (-10240) (-15360),
    T 0 2 7 0 3 2 (-1024) (1536), T 2 1 7 0 3 2 (-25600) (-2560), T 4 0 7 0 3 2 (-25600) (-12800), T 1 0 0 8 2 2 (-2048) (-1536),
    T 0 1 1 7 2 2 (2048) (4096), T 2 0 1 7 2 2 (15360) (-33280), T 1 1 2 6 2 2 (8192) (-14336), T 0 1 2 6 2 2 (-2560) (-8192),
    T 2 0 2 6 2 2 (-10240) (19200), T 1 1 3 5 2 2 (9984) (13568), T 3 0 3 5 2 2 (23680) (-32640), T 0 2 4 4 2 2 (512) (-1792),
    T 1 1 4 4 2 2 (13824) (30208), T 3 0 4 4 2 2 (-17280) (23040), T 0 2 5 3 2 2 (-12800) (-3584), T 2 1 5 3 2 2 (-23680) (0),
    T 0 2 6 2 2 2 (-512) (-5120), T 2 1 6 2 2 2 (39680) (-11520), T 4 0 6 2 2 2 (9600) (-41600), T 1 2 7 1 2 2 (-7680) (-8960),
    T 1 2 8 0 2 2 (-3840) (5120), T 3 1 8 0 2 2 (-14080) (-2560), T 0 1 1 8 1 2 (0) (2048), T 2 0 1 8 1 2 (-7680) (10240),
    T 1 1 2 7 1 2 (16384) (-28672), T 3 0 2 7 1 2 (58240) (-91520), T 1 1 3 6 1 2 (-7936) (26368), T 3 0 3 6 1 2 (5120) (-8960),
    T 0 2 4 5 1 2 (1024) (-3584), T 2 1 4 5 1 2 (-10880) (14080), T 0 2 5 4 1 2 (-6656) (1536), T 2 1 5 4 1 2 (-19200) (-14080),
    T 4 0 5 4 1 2 (-40000) (75200), T 1 2 6 3 1 2 (6144) (768), T 1 2 7 2 1 2 (-5376) (2048), T 3 1 7 2 1 2 (35840) (-17920),
    T 0 3 8 1 1 2 (512) (-512), T 0 3 9 0 1 2 (-512) (1024), T 2 2 9 0 1 2 (-2560) (2560), T 1 1 2 8 0 2 (8192) (-14336),
    T 3 0 2 8 0 2 (58240) (-91520), T 0 2 4 6 0 2 (512) (-1792), T 2 1 4 6 0 2 (-10880) (14080), T 4 0 4 6 0 2 (-73200) (118000),
    T 1 2 6 4 0 2 (6144) (768), T 3 1 6 4 0 2 (14720) (-37760), T 0 3 8 2 0 2 (512) (-512), T 2 2 8 2 0 2 (7680) (640),
    T 1 3 10 0 0 2 (-256) (768), T 0 0 0 2 9 1 (-10240) (-6144), T 0 0 1 1 9 1 (32768) (20480), T 0 0 2 0 9 1 (-26624) (-16384),
    T 1 0 0 3 8 1 (14336) (8192), T 0 0 0 3 8 1 (-2048) (0), T 1 0 1 2 8 1 (-77824) (-48128), T 0 0 1 2 8 1 (47104) (26624),
    T 1 0 2 1 8 1 (186368) (116736), T 0 0 2 1 8 1 (-20480) (-12288), T 1 0 3 0 8 1 (-158720) (-97280), T 1 0 0 4 7 1 (22528) (9216),
    T 0 0 0 4 7 1 (14336) (6144), T 0 1 1 3 7 1 (-6144) (-4096), T 1 0 1 3 7 1 (-174080) (-81920), T 0 0 1 3 7 1 (26624) (18432),
    T 0 1 2 2 7 1 (16384) (10240), T 2 0 2 2 7 1 (-87040) (-56320), T 1 0 2 2 7 1 (306176) (166912), T 0 1 3 1 7 1 (8192) (6144),
    T 2 0 3 1 7 1 (327680) (204800), T 1 0 3 1 7 1 (-159744) (-94208), T 0 1 4 0 7 1 (-30720) (-18432), T 2 0 4 0 7 1 (-353280) (-215040),
    T 1 0 0 5 6 1 (-27648) (1024), T 0 0 0 5 6 1 (6144) (0), T 0 1 1 4 6 1 (-6144) (-6144), T 2 0 1 4 6 1 (76800) (5120),
    T 1 0 1 4 6 1 (-169984) (-119808), T 0 1 2 3 6 1 (79872) (59392), T 2 0 2 3 6 1 (-368640) (-140800), T 1 0 2 3 6 1 (202752) (134144),
    T 1 1 3 2 6 1 (5120) (0), T 0 1 3 2 6 1 (-6144) (-16384), T 2 0 3 2 6 1 (791040) (424960), T 1 1 4 1 6 1 (61440) (40960),
    T 0 1 4 1 6 1 (-8192) (-4096), T 3 0 4 1 6 1 (184320) (112640), T 2 0 4 1 6 1 (-517120) (-296960), T 1 1 5 0 6 1 (-141312) (-82944),
    T 3 0 5 0 6 1 (-348160) (-209920), T 2 0 0 6 5 1 (20480) (-20480), T 1 0 0 6 5 1 (-40960) (-5120), T 0 1 1 5 5 1 (2048) (6144),
    T 2 0 1 5 5 1 (179200) (125440), T 1 0 1 5 5 1 (-98304) (-73728), T 1 1 2 4 5 1 (-58368) (-65536), T 0 1 2 4 5 1 (118784) (63488),
    T 2 0 2 4 5 1 (-601600) (-299520), T 1 1 3 3 5 1 (116736) (151552), T 0 1 3 3 5 1 (-6144) (2048), T 3 0 3 3 5 1 (-320000) (-166400),
    T 2 0 3 3 5 1 (727040) (417280), T 0 2 4 2 5 1 (8192) (4096), T 1 1 4 2 5 1 (-88064) (-109568), T 3 0 4 2 5 1 (1003520) (547840),
    T 0 2 5 1 5 1 (-8192) (-4096), T 2 1 5 1 5 1 (71680) (40960), T 1 1 5 1 5 1 (-36864) (-12288), T 3 0 5 1 5 1 (-865280) (-476160),
    T 0 2 6 0 5 1 (-12288) (-6144), T 2 1 6 0 5 1 (-215040) (-122880), T 4 0 6 0 5 1 (-128000) (-76800), T 2 0 0 7 4 1 (20480) (-10240),
    T 1 0 0 7 4 1 (-5120) (-5120), T 1 1 1 6 4 1 (12288) (-16384), T 0 1 1 6 4 1 (-2048) (14336), T 2 0 1 6 4 1 (232960) (209920),
    T 1 1 2 5 4 1 (-257024) (-135168), T 0 1 2 5 4 1 (55296) (14336), T 3 0 2 5 4 1 (125440) (-145920), T 2 0 2 5 4 1 (-414720) (-240640),
    T 0 2 3 4 4 1 (24576) (10240), T 1 1 3 4 4 1 (257024) (165888), T 3 0 3 4 4 1 (-998400) (-211200), T 0 2 4 3 4 1 (14336) (24576),
    T 2 1 4 3 4 1 (273920) (179200), T 1 1 4 3 4 1 (-81920) (-46080), T 3 0 4 3 4 1 (1345280) (604160), T 0 2 5 2 4 1 (2048) (-12288),
    T 2 1 5 2 4 1 (-302080) (-230400), T 4 0 5 2 4 1 (524800) (268800), T 1 2 6 1 4 1 (-2048) (-4096), T 0 2 6 1 4 1 (4096) (0),
    T 2 1 6 1 4 1 (-76800) (5120), T 4 0 6 1 4 1 (-742400) (-384000), T 1 2 7 0 4 1 (-39936) (-18432), T 3 1 7 0 4 1 (-107520) (-61440),
    T 2 0 0 8 3 1 (-5120) (10240), T 1 1 1 7 3 1 (28672) (-24576), T 0 1 1 7 3 1 (-4096) (6144), T 3 0 1 7 3 1 (92160) (-174080),
    T 2 0 1 7 3 1 (115200) (120320), T 0 2 2 6 3 1 (0) (-4096), T 1 1 2 6 3 1 (-297984) (-135168), T 3 0 2 6 3 1 (115200) (172800),
    T 0 2 3 5 3 1 (57344) (43008), T 2 1 3 5 3 1 (17920) (-87040), T 1 1 3 5 3 1 (112640) (51200), T 3 0 3 5 3 1 (-724480) (-399360),
    T 0 2 4 4 3 1 (24576) (12288), T 2 1 4 4 3 1 (419840) (504320), T 4 0 4 4 3 1 (-326400) (121600), T 1 2 5 3 3 1 (-49152) (-36864),
    T 0 2 5 3 3 1 (6144) (8192), T 2 1 5 3 3 1 (-148480) (-194560), T 4 0 5 3 3 1 (1113600) (307200), T 1 2 6 2 3 1 (-21504) (-2048),
    T 3 1 6 2 3 1 (-199680) (-194560), T 0 3 7 1 3 1 (-2048) (-2048), T 1 2 7 1 3 1 (28672) (16384), T 3 1 7 1 3 1 (-102400) (51200),
    T 5 0 7 1 3 1 (-256000) (-128000), T 0 3 8 0 3 1 (-2048) (0), T 2 2 8 0 3 1 (-30720) (-15360), T 2 0 0 9 2 1 (-5120) (0),
    T 1 1 1 8 2 1 (20480) (0), T 3 0 1 8 2 1 (71680) (-189440), T 0 2 2 7 2 1 (0) (-12288), T 2 1 2 7 2 1 (51200) (-61440),
    T 1 1 2 7 2 1 (-99328) (-65536), T 3 0 2 7 2 1 (84480) (200960), T 0 2 3 6 2 1 (40960) (55296), T 2 1 3 6 2 1 (-58880) (-2560),
    T 4 0 3 6 2 1 (44800) (57600), T 1 2 4 5 2 1 (-8192) (-11264), T 0 2 4 5 2 1 (18432) (-8192), T 2 1 4 5 2 1 (158720) (215040),
    T 4 0 4 5 2 1 (-409600) (-208000), T 1 2 5 4 2 1 (-96256) (-59392), T 3 1 5 4 2 1 (-6400) (128000), T 0 3 6 3 2 1 (6144) (2048),
    T 1 2 6 3 2 1 (5120) (5120), T 3 1 6 3 2 1 (53760) (-186880), T 5 0 6 3 2 1 (288000) (-32000), T 0 3 7 2 2 1 (0) (6144),
    T 2 2 7 2 2 1 (-40960) (-53760), T 0 3 8 1 2 1 (4096) (-4096), T 2 2 8 1 2 1 (40960) (76800), T 4 1 8 1 2 1 (-51200) (25600),
    T 1 3 9 0 2 1 (-3072) (-1024), T 1 1 1 9 1 1 (4096) (8192), T 3 0 1 9 1 1 (-20480) (-15360), T 0 2 2 8 1 1 (0) (-12288),
    T 2 1 2 8 1 1 (102400) (-122880), T 4 0 2 8 1 1 (128000) (-230400), T 0 2 3 7 1 1 (8192) (22528), T 2 1 3 7 1 1 (-76800) (84480),
    T 4 0 3 7 1 1 (70400) (86400), T 1 2 4 6 1 1 (-16384) (-22528), T 3 1 4 6 1 1 (-55040) (107520), T 1 2 5 5 1 1 (-47104) (-22528),
    T 3 1 5 5 1 1 (-7680) (-28160), T 5 0 5 5 1 1 (-176000) (80000), T 0 3 6 4 1 1 (12288) (4096), T 2 2 6 4 1 1 (0) (-5120),
    T 0 3 7 3 1 1 (2048) (8192), T 2 2 7 3 1 1 (-33280) (-12800), T 4 1 7 3 1 1 (153600) (-76800), T 1 3 8 2 1 1 (15360) (5120),
    T 1 3 9 1 1 1 (4096) (8192), T 3 2 9 1 1 1 (25600) (51200), T 0 2 2 9 0 1 (0) (-4096), T 2 1 2 9 0 1 (51200) (-61440),
    T 4 0 2 9 0 1 (128000) (-230400), T 1 2 4 7 0 1 (-8192) (-11264), T 3 1 4 7 0 1 (-55040) (107520), T 5 0 4 7 0 1 (-160000) (304000),
    T 0 3 6 5 0 1 (6144) (2048), T 2 2 6 5 0 1 (0) (-5120), T 4 1 6 5 0 1 (28800) (-134400), T 1 3 8 3 0 1 (15360) (5120),
    T 3 2 8 3 0 1 (12800) (-6400), T 2 3 10 1 0 1 (5120) (10240), T 0 0 0 2 10 0 (20480) (12288), T 0 0 1 1 10 0 (-65536) (-40960),
    T 0 0 2 0 10 0 (53248) (32768), T 1 0 0 3 9 0 (-57344) (-32768), T 0 0 0 3 9 0 (-8192) (-8192), T 1 0 1 2 9 0 (311296) (192512),
    T 0 0 1 2 9 0 (-16384) (-8192), T 1 0 2 1 9 0 (-655360) (-409600), T 1 0 3 0 9 0 (487424) (299008), T 2 0 0 4 8 0 (40960) (20480),
    T 1 0 0 4 8 0 (-57344) (-12288), T 0 0 0 4 8 0 (-28672) (-20480), T 0 1 1 3 8 0 (24576) (16384), T 2 0 1 3 8 0 (-307200) (-184320),
    T 1 0 1 3 8 0 (274432) (118784), T 0 1 2 2 8 0 (-65536) (-40960), T 2 0 2 2 8 0 (1233920) (778240), T 1 0 2 2 8 0 (-307200) (-163840),
    T 0 1 3 1 8 0 (-8192) (-8192), T 2 0 3 1 8 0 (-2447360) (-1525760), T 0 1 4 0 8 0 (81920) (49152), T 2 0 4 0 8 0 (1853440) (1131520),
    T 2 0 0 5 7 0 (102400) (20480), T 1 0 0 5 7 0 (131072) (98304), T 1 1 1 4 7 0 (-32768) (-24576), T 0 1 1 4 7 0 (8192) (16384),
    T 2 0 1 4 7 0 (-727040) (-245760), T 1 0 1 4 7 0 (-110592) (-98304), T 1 1 2 3 7 0 (167936) (110592), T 0 1 2 3 7 0 (-147456) (-114688),
    T 3 0 2 3 7 0 (-307200) (-204800), T 2 0 2 3 7 0 (1812480) (839680), T 1 1 3 2 7 0 (-253952) (-139264), T 0 1 3 2 7 0 (73728) (57344),
    T 3 0 3 2 7 0 (1843200) (1177600), T 2 0 3 2 7 0 (-1648640) (-880640), T 1 1 4 1 7 0 (-249856) (-172032), T 3 0 4 1 7 0 (-4372480) (-2703360),
    T 1 1 5 0 7 0 (638976) (376832), T 3 0 5 0 7 0 (3747840) (2273280), T 2 0 0 6 6 0 (-97280) (-61440), T 1 0 0 6 6 0 (131072) (77824),
    T 1 1 1 5 6 0 (-45056) (-69632), T 0 1 1 5 6 0 (-57344) (-16384), T 3 0 1 5 6 0 (184320) (-40960), T 2 0 1 5 6 0 (30720) (153600),
    T 0 2 2 4 6 0 (8192) (4096), T 1 1 2 4 6 0 (409600) (430080), T 0 1 2 4 6 0 (-81920) (-73728), T 3 0 2 4 6 0 (-1382400) (-358400),
    T 2 0 2 4 6 0 (20480) (-122880), T 0 2 3 3 6 0 (-16384) (-8192), T 2 1 3 3 6 0 (143360) (61440), T 1 1 3 3 6 0 (-741376) (-704512),
    T 3 0 3 3 6 0 (4080640) (1863680), T 0 2 4 2 6 0 (-40960) (-20480), T 2 1 4 2 6 0 (-194560) (-51200), T 1 1 4 2 6 0 (335872) (323584),
    T 4 0 4 2 6 0 (947200) (588800), T 3 0 4 2 6 0 (-4121600) (-2176000), T 0 2 5 1 6 0 (49152) (24576), T 2 1 5 1 6 0 (-1044480) (-645120),
    T 4 0 5 1 6 0 (-3788800) (-2304000), T 0 2 6 0 6 0 (49152) (24576), T 2 1 6 0 6 0 (1986560) (1146880), T 4 0 6 0 6 0 (4249600) (2560000),
    T 3 0 0 7 5 0 (81920) (-40960), T 2 0 0 7 5 0 (-337920) (-163840), T 1 1 1 6 5 0 (94208) (4096), T 0 1 1 6 5 0 (-40960) (-16384),
    T 3 0 1 6 5 0 (51200) (0), T 2 0 1 6 5 0 (450560) (276480), T 0 2 2 5 5 0 (16384) (0), T 2 1 2 5 5 0 (-102400) (-225280),
    T 1 1 2 5 5 0 (397312) (446464), T 3 0 2 5 5 0 (-491520) (143360), T 0 2 3 4 5 0 (-131072) (-40960), T 2 1 3 4 5 0 (624640) (972800),
    T 1 1 3 4 5 0 (-602112) (-548864), T 4 0 3 4 5 0 (-819200) (-256000), T 3 0 3 4 5 0 (752640) (97280), T 1 2 4 3 5 0 (32768) (4096),
    T 0 2 4 3 5 0 (-16384) (-57344), T 2 1 4 3 5 0 (-1351680) (-1617920), T 4 0 4 3 5 0 (4044800) (1843200), T 1 2 5 2 5 0 (-192512) (-77824),
    T 0 2 5 2 5 0 (81920) (73728), T 3 1 5 2 5 0 (71680) (40960), T 2 1 5 2 5 0 (522240) (747520), T 4 0 5 2 5 0 (-5427200) (-2816000),
    T 1 2 6 1 5 0 (135168) (86016), T 3 1 6 1 5 0 (-1556480) (-860160), T 5 0 6 1 5 0 (-1280000) (-768000), T 1 2 7 0 5 0 (319488) (147456),
    T 3 1 7 0 5 0 (3072000) (1740800), T 5 0 7 0 5 0 (2560000) (1536000), T 3 0 0 8 4 0 (204800) (0), T 2 0 0 8 4 0 (-179200) (-102400),
    T 2 1 1 7 4 0 (0) (-81920), T 1 1 1 7 4 0 (192512) (118784), T 3 0 1 7 4 0 (-506880) (-143360), T 0 2 2 6 4 0 (0) (-24576),
    T 2 1 2 6 4 0 (-409600) (-327680), T 1 1 2 6 4 0 (155648) (126976), T 4 0 2 6 4 0 (-25600) (-281600), T 3 0 2 6 4 0 (721920) (522240),
    T 1 2 3 5 4 0 (122880) (20480), T 0 2 3 5 4 0 (-212992) (-57344), T 2 1 3 5 4 0 (1320960) (1382400), T 4 0 3 5 4 0 (-844800) (281600),
    T 1 2 4 4 4 0 (-225280) (61440), T 0 2 4 4 4 0 (24576) (-36864), T 3 1 4 4 4 0 (624640) (686080), T 2 1 4 4 4 0 (-1863680) (-1638400),
    T 4 0 4 4 4 0 (1568000) (281600), T 0 3 5 3 4 0 (-8192) (-8192), T 1 2 5 3 4 0 (-77824) (-319488), T 3 1 5 3 4 0 (-1402880) (-1730560),
    T 5 0 5 3 4 0 (1561600) (691200), T 0 3 6 2 4 0 (0) (8192), T 2 2 6 2 4 0 (-133120) (-97280), T 1 2 6 2 4 0 (372736) (376832),
    T 3 1 6 2 4 0 (296960) (926720), T 5 0 6 2 4 0 (-3686400) (-1868800), T 0 3 7 1 4 0 (24576) (16384), T 2 2 7 1 4 0 (30720) (122880),
    T 4 1 7 1 4 0 (-768000) (-409600), T 0 3 8 0 4 0 (16384) (0), T 2 2 8 0 4 0 (768000) (337920), T 4 1 8 0 4 0 (2355200) (1331200),
    T 6 0 8 0 4 0 (640000) (384000), T 3 0 0 9 3 0 (194560) (81920), T 2 1 1 8 3 0 (-40960) (-204800), T 1 1 1 8 3 0 (86016) (69632),
    T 4 0 1 8 3 0 (204800) (-204800), T 3 0 1 8 3 0 (-404480) (-143360), T 1 2 2 7 3 0 (16384) (-8192), T 0 2 2 7 3 0 (-16384) (-32768),
    T 2 1 2 7 3 0 (-430080) (-122880), T 4 0 2 7 3 0 (-691200) (-230400), T 1 2 3 6 3 0 (352256) (151552), T 0 2 3 6 3 0 (-98304) (-24576),
    T 3 1 3 6 3 0 (-20480) (-92160), T 2 1 3 6 3 0 (798720) (573440), T 4 0 3 6 3 0 (678400) (563200), T 0 3 4 5 3 0 (-16384) (-16384),
    T 1 2 4 5 3 0 (-491520) (-20480), T 3 1 4 5 3 0 (1817600) (1766400), T 5 0 4 5 3 0 (-179200) (409600), T 0 3 5 4 3 0 (-40960) (-8192),
    T 2 2 5 4 3 0 (-286720) (-61440), T 1 2 5 4 3 0 (57344) (-192512), T 3 1 5 4 3 0 (-2969600) (-2508800), T 5 0 5 4 3 0 (1254400) (12800),
    T 0 3 6 3 3 0 (32768) (0), T 2 2 6 3 3 0 (-40960) (-378880), T 4 1 6 3 3 0 (-665600) (-819200), T 1 3 7 2 3 0 (-8192) (-16384),
    T 0 3 7 2 3 0 (24576) (32768), T 2 2 7 2 3 0 (655360) (727040), T 4 1 7 2 3 0 (0) (665600), T 6 0 7 2 3 0 (-1024000) (-512000),
    T 1 3 8 1 3 0 (49152) (77824), T 3 2 8 1 3 0 (-61440) (30720), T 1 3 9 0 3 0 (81920) (0), T 3 2 9 0 3 0 (798720) (368640),
    T 5 1 9 0 3 0 (716800) (409600), T 3 0 0 10 2 0 (71680) (40960), T 2 1 1 9 2 0 (-81920) (-163840), T 4 0 1 9 2 0 (307200) (-204800),
    T 1 2 2 8 2 0 (49152) (-24576), T 0 2 2 8 2 0 (-8192) (-12288), T 3 1 2 8 2 0 (40960) (-122880), T 2 1 2 8 2 0 (-122880) (-20480),
    T 4 0 2 8 2 0 (-608000) (-102400), T 1 2 3 7 2 0 (335872) (241664), T 3 1 3 7 2 0 (-199680) (35840), T 5 0 3 7 2 0 (-307200) (25600),
    T 0 3 4 6 2 0 (-49152) (-49152), T 2 2 4 6 2 0 (51200) (46080), T 1 2 4 6 2 0 (-233472) (-77824), T 3 1 4 6 2 0 (1351680) (1064960),
    T 5 0 4 6 2 0 (601600) (371200), T 0 3 5 5 2 0 (-57344) (8192), T 2 2 5 5 2 0 (-624640) (-235520), T 4 1 5 5 2 0 (486400) (537600),
    T 1 3 6 4 2 0 (-4096) (12288), T 0 3 6 4 2 0 (32768) (-8192), T 2 2 6 4 2 0 (-61440) (-307200), T 4 1 6 4 2 0 (-2137600) (-1907200),
    T 6 0 6 4 2 0 (288000) (-160000), T 1 3 7 3 2 0 (65536) (-12288), T 3 2 7 3 2 0 (-10240) (-199680), T 0 4 8 2 2 0 (4096) (0),
    T 1 3 8 2 2 0 (86016) (110592), T 3 2 8 2 2 0 (547840) (686080), T 5 1 8 2 2 0 (-25600) (204800), T 0 4 9 1 2 0 (0) (8192),
    T 2 3 9 1 2 0 (30720) (51200), T 0 4 10 0 2 0 (4096) (-4096), T 2 3 10 0 2 0 (122880) (20480), T 4 2 10 0 2 0 (307200) (153600),
    T 2 1 1 10 1 0 (-40960) (-40960), T 4 0 1 10 1 0 (102400) (0), T 1 2 2 9 1 0 (49152) (-24576), T 3 1 2 9 1 0 (81920) (-245760),
    T 5 0 2 9 1 0 (153600) (-204800), T 1 2 3 8 1 0 (106496) (110592), T 3 1 3 8 1 0 (-179200) (128000), T 5 0 3 8 1 0 (-345600) (-51200),
    T 0 3 4 7 1 0 (-49152) (-49152), T 2 2 4 7 1 0 (102400) (92160), T 4 1 4 7 1 0 (-128000) (179200), T 0 3 5 6 1 0 (-24576) (8192),
    T 2 2 5 6 1 0 (-337920) (-174080), T 4 1 5 6 1 0 (857600) (473600), T 6 0 5 6 1 0 (128000) (192000), T 1 3 6 5 1 0 (-8192) (24576),
    T 3 2 6 5 1 0 (-102400) (-76800), T 1 3 7 4 1 0 (73728) (4096), T 3 2 7 4 1 0 (-302080) (-296960), T 5 1 7 4 1 0 (-473600) (-563200),
    T 0 4 8 3 1 0 (8192) (0), T 2 3 8 3 1 0 (81920) (20480), T 0 4 9 2 1 0 (0) (8192), T 2 3 9 2 1 0 (92160) (122880),
    T 4 2 9 2 1 0 (204800) (256000), T 1 4 10 1 1 0 (4096) (8192), T 1 4 11 0 1 0 (8192) (-4096), T 3 3 11 0 1 0 (61440) (20480),
    T 1 2 2 10 0 0 (16384) (-8192), T 3 1 2 10 0 0 (40960) (-122880), T 5 0 2 10 0 0 (153600) (-204800), T 0 3 4 8 0 0 (-16384) (-16384),
    T 2 2 4 8 0 0 (51200) (46080), T 4 1 4 8 0 0 (-128000) (179200), T 6 0 4 8 0 0 (-224000) (256000), T 1 3 6 6 0 0 (-4096) (12288),
    T 3 2 6 6 0 0 (-102400) (-76800), T 5 1 6 6 0 0 (268800) (-38400), T 0 4 8 4 0 0 (4096) (0), T 2 3 8 4 0 0 (81920) (20480),
    T 4 2 8 4 0 0 (-166400) (-121600), T 1 4 10 2 0 0 (4096) (8192), T 3 3 10 2 0 0 (35840) (46080), T 2 4 12 0 0 0 (5120) (0)
  ]

private def pt_k1 : ZPPoly := [
    T 0 0 4 0 3 5 (-20) (-12), T 0 0 3 2 2 5 (12) (12), T 0 0 4 1 2 5 (-8) (0), T 0 0 2 4 1 5 (-12) (12),
    T 0 0 3 3 1 5 (-16) (32), T 1 0 5 1 1 5 (20) (-20), T 0 0 1 6 0 5 (-12) (20), T 0 0 2 5 0 5 (-40) (64),
    T 1 0 4 3 0 5 (60) (-100), T 0 1 6 1 0 5 (-16) (24), T 0 1 7 0 0 5 (16) (-16), T 2 0 7 0 0 5 (-20) (20),
    T 0 0 3 0 5 4 (336) (208), T 0 0 2 2 4 4 (-240) (-144), T 0 0 3 1 4 4 (544) (352), T 0 0 4 0 4 4 (-160) (-96),
    T 0 0 1 4 3 4 (48) (48), T 0 0 2 3 3 4 (-368) (-96), T 0 0 3 2 3 4 (224) (224), T 1 0 4 1 3 4 (-432) (-304),
    T 1 0 5 0 3 4 (-64) (-48), T 0 0 0 6 2 4 (-16) (16), T 0 0 1 5 2 4 (-64) (224), T 0 0 2 4 2 4 (-224) (160),
    T 1 0 3 3 2 4 (80) (160), T 1 0 4 2 2 4 (-96) (-112), T 0 1 5 1 2 4 (144) (160), T 0 1 6 0 2 4 (-160) (-96),
    T 2 0 6 0 2 4 (320) (160), T 0 0 0 7 1 4 (16) (-32), T 0 0 1 6 1 4 (32) (-32), T 1 0 2 5 1 4 (-576) (928),
    T 1 0 3 4 1 4 (-640) (1040), T 0 1 4 3 1 4 (32) (-192), T 0 1 5 2 1 4 (-288) (512), T 2 0 5 2 1 4 (1040) (-1440),
    T 0 1 6 1 1 4 (128) (-192), T 2 0 6 1 1 4 (-160) (240), T 1 1 7 0 1 4 (16) (32), T 1 0 1 7 0 4 (-288) (464),
    T 1 0 2 6 0 4 (-1168) (1904), T 0 1 3 5 0 4 (-48) (96), T 0 1 4 4 0 4 (-64) (96), T 2 0 4 4 0 4 (1760) (-2880),
    T 0 1 5 3 0 4 (-192) (192), T 2 0 5 3 0 4 (240) (-240), T 1 1 6 2 0 4 (-384) (512), T 1 1 7 1 0 4 (640) (-640),
    T 3 0 7 1 0 4 (-800) (800), T 0 2 8 0 0 4 (-32) (32), T 0 0 2 1 6 3 (-4160) (-2560), T 0 0 3 0 6 3 (1344) (832),
    T 0 0 1 3 5 3 (1920) (1280), T 0 0 2 2 5 3 (-5952) (-3520), T 1 0 3 1 5 3 (4512) (2784), T 0 0 3 1 5 3 (2048) (1280),
    T 1 0 4 0 5 3 (-3136) (-1952), T 0 0 0 5 4 3 (-320) (0), T 0 0 1 4 4 3 (1984) (1792), T 1 0 2 3 4 3 (-544) (32),
    T 0 0 2 3 4 3 (-2688) (-1536), T 1 0 3 2 4 3 (9856) (6272), T 0 1 4 1 4 3 (-3584) (-2176), T 1 0 4 1 4 3 (-832) (-384),
    T 0 1 5 0 4 3 (896) (576), T 2 0 5 0 4 3 (-6880) (-4320), T 0 0 0 6 3 3 (-64) (-384), T 1 0 1 5 3 3 (-1120) (1120),
    T 0 0 1 5 3 3 (1024) (0), T 1 0 2 4 3 3 (-3616) (2688), T 0 1 3 3 3 3 (1728) (640), T 1 0 3 3 3 3 (832) (2944),
    T 0 1 4 2 3 3 (-3904) (-1536), T 2 0 4 2 3 3 (-160) (-2560), T 0 1 5 1 3 3 (768) (256), T 1 1 6 0 3 3 (-1376) (-832),
    T 0 1 6 0 3 3 (256) (256), T 2 0 6 0 3 3 (-320) (-320), T 1 0 0 7 2 3 (-288) (544), T 0 0 0 7 2 3 (0) (-128),
    T 1 0 1 6 2 3 (-2752) (4096), T 0 1 2 5 2 3 (-640) (384), T 1 0 2 5 2 3 (-2176) (4288), T 0 1 3 4 2 3 (2368) (-192),
    T 2 0 3 4 2 3 (-3360) (1760), T 0 1 4 3 2 3 (-1664) (1920), T 2 0 4 3 2 3 (-1920) (-5920), T 1 1 5 2 2 3 (3520) (3520),
    T 0 1 5 2 2 3 (0) (-768), T 2 0 5 2 2 3 (0) (960), T 1 1 6 1 2 3 (-3968) (-2816), T 3 0 6 1 2 3 (9120) (4640),
    T 0 2 7 0 2 3 (128) (128), T 1 1 7 0 2 3 (768) (896), T 3 0 7 0 2 3 (-960) (-1120), T 1 0 0 8 1 3 (224) (-352),
    T 0 1 1 7 1 3 (-64) (128), T 1 0 1 7 1 3 (0) (-320), T 0 1 2 6 1 3 (-832) (768), T 2 0 2 6 1 3 (-8320) (14560),
    T 0 1 3 5 1 3 (2560) (-2816), T 2 0 3 5 1 3 (-10240) (15680), T 1 1 4 4 1 3 (1312) (-3136), T 0 1 4 4 1 3 (-768) (1536),
    T 2 0 4 4 1 3 (960) (-1920), T 1 1 5 3 1 3 (-9024) (14272), T 3 0 5 3 1 3 (18400) (-28000), T 0 2 6 2 1 3 (-256) (-320),
    T 1 1 6 2 1 3 (3328) (-6144), T 3 0 6 2 1 3 (-4160) (7680), T 0 2 7 1 1 3 (512) (256), T 2 1 7 1 1 3 (-320) (-320),
    T 0 2 8 0 1 3 (0) (256), T 2 1 8 0 1 3 (640) (320), T 4 0 8 0 1 3 (-800) (-800), T 0 1 1 8 0 3 (-64) (128),
    T 2 0 1 8 0 3 (-2720) (4320), T 0 1 2 7 0 3 (-512) (768), T 2 0 2 7 0 3 (-13280) (21600), T 1 1 3 6 0 3 (-960) (1600),
    T 0 1 3 6 0 3 (768) (-768), T 2 0 3 6 0 3 (-960) (960), T 1 1 4 5 0 3 (-448) (1024), T 3 0 4 5 0 3 (20000) (-32000),
    T 0 2 5 4 0 3 (0) (192), T 1 1 5 4 0 3 (-5760) (5760), T 3 0 5 4 0 3 (7200) (-7200), T 0 2 6 3 0 3 (-256) (256),
    T 2 1 6 3 0 3 (-3360) (4160), T 0 2 7 2 0 3 (256) (0), T 2 1 7 2 0 3 (9280) (-10240), T 4 0 7 2 0 3 (-12000) (12800),
    T 1 2 8 1 0 3 (-896) (448), T 1 2 9 0 0 3 (128) (256), T 3 1 9 0 0 3 (-160) (-320), T 0 0 1 2 7 2 (14336) (8960),
    T 0 0 2 1 7 2 (3328) (2048), T 0 0 3 0 7 2 (-10752) (-6656), T 0 0 0 4 6 2 (-3584) (-1792), T 1 0 1 3 6 2 (-6400) (-3840),
    T 0 0 1 3 6 2 (13824) (8704), T 1 0 2 2 6 2 (-19200) (-11520), T 0 0 2 2 6 2 (4608) (2560), T 1 0 3 1 6 2 (40704) (25088),
    T 1 0 4 0 6 2 (-38912) (-24064), T 1 0 0 5 5 2 (1280) (1280), T 0 0 0 5 5 2 (-2560) (-2816), T 1 0 1 4 5 2 (-20480) (-7680),
    T 0 0 1 4 5 2 (4608) (1024), T 0 1 2 3 5 2 (2048) (1024), T 1 0 2 3 5 2 (-59136) (-33792), T 0 1 3 2 5 2 (25600) (16128),
    T 2 0 3 2 5 2 (47680) (29120), T 1 0 3 2 5 2 (58368) (36096), T 0 1 4 1 5 2 (-4608) (-2816), T 2 0 4 1 5 2 (-11520) (-8000),
    T 0 1 5 0 5 2 (-9728) (-6144), T 2 0 5 0 5 2 (-27520) (-16640), T 1 0 0 6 4 2 (2560) (6400), T 0 0 0 6 4 2 (-512) (-1024),
    T 0 1 1 5 4 2 (0) (1024), T 1 0 1 5 4 2 (-9216) (-512), T 0 1 2 4 4 2 (-8704) (-7168), T 2 0 2 4 4 2 (1600) (13120),
    T 1 0 2 4 4 2 (-28928) (-22016), T 0 1 3 3 4 2 (38144) (28160), T 2 0 3 3 4 2 (39040) (16640), T 1 1 4 2 4 2 (-36480) (-21760),
    T 0 1 4 2 4 2 (-14336) (-13312), T 2 0 4 2 4 2 (44800) (38400), T 1 1 5 1 4 2 (48000) (30080), T 0 1 5 1 4 2 (3072) (3072),
    T 3 0 5 1 4 2 (-84160) (-54720), T 2 0 5 1 4 2 (-3840) (-3840), T 1 1 6 0 4 2 (-25344) (-16128), T 3 0 6 0 4 2 (33280) (21760),
    T 1 0 0 7 3 2 (4352) (-256), T 0 1 1 6 3 2 (-512) (4352), T 2 0 1 6 3 2 (-14400) (19520), T 1 0 1 6 3 2 (3328) (-7424),
    T 0 1 2 5 3 2 (-15360) (-15616), T 2 0 2 5 3 2 (15040) (57600), T 1 1 3 4 3 2 (-3200) (-7680), T 0 1 3 4 3 2 (26112) (13824),
    T 2 0 3 4 3 2 (-32640) (-3200), T 1 1 4 3 3 2 (-52480) (-6400), T 0 1 4 3 3 2 (-5120) (-4096), T 3 0 4 3 3 2 (-14720) (-56640),
    T 2 0 4 3 3 2 (6400) (5120), T 0 2 5 2 3 2 (11776) (7168), T 1 1 5 2 3 2 (4608) (-13824), T 3 0 5 2 3 2 (-5760) (23680),
    T 0 2 6 1 3 2 (-3328) (-1792), T 2 1 6 1 3 2 (35520) (21120), T 1 1 6 1 3 2 (16896) (18432), T 3 0 6 1 3 2 (-21120) (-23040),
    T 0 2 7 0 3 2 (-2560) (-2048), T 2 1 7 0 3 2 (-6400) (-3840), T 4 0 7 0 3 2 (35200) (22400), T 2 0 0 8 2 2 (-2880) (4800),
    T 1 0 0 8 2 2 (1536) (-768), T 0 1 1 7 2 2 (-2048) (5888), T 2 0 1 7 2 2 (-29440) (35840), T 1 1 2 6 2 2 (-6016) (13568),
    T 0 1 2 6 2 2 (-7680) (-9728), T 2 0 2 6 2 2 (3840) (43520), T 1 1 3 5 2 2 (17408) (-31104), T 0 1 3 5 2 2 (3072) (3072),
    T 3 0 3 5 2 2 (-16640) (30720), T 2 0 3 5 2 2 (-3840) (-3840), T 0 2 4 4 2 2 (-4096) (-2816), T 1 1 4 4 2 2 (-1536) (53248),
    T 3 0 4 4 2 2 (-34560) (-93120), T 0 2 5 3 2 2 (8192) (11520), T 2 1 5 3 2 2 (1280) (4480), T 1 1 5 3 2 2 (-15360) (-30720),
    T 3 0 5 3 2 2 (19200) (38400), T 0 2 6 2 2 2 (-1536) (-9216), T 2 1 6 2 2 2 (-38400) (-23040), T 4 0 6 2 2 2 (62400) (43200),
    T 1 2 7 1 2 2 (14336) (10112), T 0 2 7 1 2 2 (0) (3072), T 2 1 7 1 2 2 (30720) (30720), T 4 0 7 1 2 2 (-38400) (-43200),
    T 1 2 8 0 2 2 (-4608) (-4096), T 3 1 8 0 2 2 (14080) (8960), T 2 0 0 9 1 2 (960) (-960), T 1 1 1 8 1 2 (-1152) (1536),
    T 0 1 1 8 1 2 (-2560) (3584), T 2 0 1 8 1 2 (-1280) (640), T 1 1 2 7 1 2 (-11264) (20992), T 0 1 2 7 1 2 (0) (-3072),
    T 3 0 2 7 1 2 (-60480) (90240), T 2 0 2 7 1 2 (0) (3840), T 0 2 3 6 1 2 (0) (768), T 1 1 3 6 1 2 (37888) (-56064),
    T 3 0 3 6 1 2 (-80000) (121600), T 0 2 4 5 1 2 (-3584) (-2560), T 2 1 4 5 1 2 (27200) (-21120), T 1 1 4 5 1 2 (-9216) (35328),
    T 3 0 4 5 1 2 (11520) (-44160), T 0 2 5 4 1 2 (-2048) (2048), T 2 1 5 4 1 2 (-85760) (142720), T 4 0 5 4 1 2 (156800) (-224000),
    T 1 2 6 3 1 2 (-5888) (-5376), T 0 2 6 3 1 2 (3072) (-3072), T 2 1 6 3 1 2 (11520) (-80640), T 4 0 6 3 1 2 (-19200) (105600),
    T 1 2 7 2 1 2 (12544) (3328), T 3 1 7 2 1 2 (-27520) (-13440), T 0 3 8 1 1 2 (-512) (0), T 1 2 8 1 1 2 (1536) (10752),
    T 3 1 8 1 1 2 (17280) (5760), T 5 0 8 1 1 2 (-24000) (-24000), T 0 3 9 0 1 2 (0) (-512), T 2 2 9 0 1 2 (0) (-640),
    T 1 1 1 9 0 2 (-1152) (1536), T 0 1 1 9 0 2 (-1024) (1024), T 3 0 1 9 0 2 (-12160) (20480), T 2 0 1 9 0 2 (1280) (-1280),
    T 1 1 2 8 0 2 (-7936) (13568), T 3 0 2 8 0 2 (-74560) (118080), T 0 2 3 7 0 2 (0) (768), T 2 1 3 7 0 2 (-7680) (9600),
    T 1 1 3 7 0 2 (15360) (-15360), T 3 0 3 7 0 2 (-19200) (19200), T 0 2 4 6 0 2 (-1024) (1024), T 2 1 4 6 0 2 (5120) (-3840),
    T 4 0 4 6 0 2 (108800) (-174400), T 1 2 5 5 0 2 (0) (1920), T 0 2 5 5 0 2 (-3072) (0), T 2 1 5 5 0 2 (-53760) (65280),
    T 4 0 5 5 0 2 (72000) (-81600), T 1 2 6 4 0 2 (-2048) (2304), T 3 1 6 4 0 2 (-9920) (21760), T 0 3 7 3 0 2 (256) (256),
    T 1 2 7 3 0 2 (6144) (-3072), T 3 1 7 3 0 2 (56320) (-79360), T 5 0 7 3 0 2 (-80000) (104000), T 0 3 8 2 0 2 (-1024) (0),
    T 2 2 8 2 0 2 (-10240) (1280), T 2 2 9 1 0 2 (3840) (7680), T 4 1 9 1 0 2 (-4800) (-9600), T 1 3 10 0 0 2 (-256) (-512),
    T 0 0 0 3 8 1 (-15360) (-9216), T 0 0 1 2 8 1 (-40960) (-25600), T 0 0 2 1 8 1 (53248) (32768), T 1 0 0 4 7 1 (15360) (10240),
    T 0 0 0 4 7 1 (-5120) (-5120), T 1 0 1 3 7 1 (77824) (50688), T 0 0 1 3 7 1 (-36864) (-24576), T 1 0 2 2 7 1 (-238080) (-148480),
    T 1 0 3 1 7 1 (236544) (145408), T 0 1 0 5 6 1 (-4096) (-2048), T 1 0 0 5 6 1 (28672) (24064), T 0 0 0 5 6 1 (2048) (0),
    T 0 1 1 4 6 1 (14336) (8192), T 2 0 1 4 6 1 (-43520) (-23040), T 1 0 1 4 6 1 (259072) (149504), T 0 1 2 3 6 1 (-96256) (-57344),
    T 2 0 2 3 6 1 (39680) (28160), T 1 0 2 3 6 1 (-323584) (-211968), T 0 1 3 2 6 1 (-5120) (-4096), T 2 0 3 2 6 1 (-344320) (-216320),
    T 0 1 4 1 6 1 (81920) (49152), T 2 0 4 1 6 1 (448000) (279040), T 0 1 0 6 5 1 (-10240) (-4096), T 2 0 0 6 5 1 (-7680) (2560),
    T 1 0 0 6 5 1 (2048) (-8704), T 0 1 1 5 5 1 (31744) (15360), T 2 0 1 5 5 1 (-222720) (-76800), T 1 0 1 5 5 1 (161792) (77824),
    T 1 1 2 4 5 1 (71680) (40960), T 0 1 2 4 5 1 (-99328) (-50176), T 2 0 2 4 5 1 (449280) (231680), T 1 1 3 3 5 1 (-40960) (-15360),
    T 0 1 3 3 5 1 (-16384) (-32768), T 3 0 3 3 5 1 (278400) (169600), T 2 0 3 3 5 1 (-706560) (-424960), T 1 1 4 2 5 1 (-127488) (-78336),
    T 0 1 4 2 5 1 (12288) (12288), T 3 0 4 2 5 1 (-544000) (-355200), T 2 0 4 2 5 1 (-15360) (-15360), T 1 1 5 1 5 1 (257024) (150528),
    T 3 0 5 1 5 1 (645120) (419840), T 0 1 0 7 4 1 (-2048) (0), T 2 0 0 7 4 1 (-24320) (28160), T 1 0 0 7 4 1 (-5120) (-10240),
    T 1 1 1 6 4 1 (-9216) (12288), T 0 1 1 6 4 1 (5120) (3072), T 2 0 1 6 4 1 (-326400) (-171520), T 1 1 2 5 4 1 (171008) (60416),
    T 0 1 2 5 4 1 (0) (10240), T 3 0 2 5 4 1 (-22400) (124800), T 2 0 2 5 4 1 (424960) (181760), T 0 2 3 4 4 1 (-2048) (-2048),
    T 1 1 3 4 4 1 (131072) (185344), T 0 1 3 4 4 1 (-28672) (-24576), T 3 0 3 4 4 1 (768000) (230400), T 2 0 3 4 4 1 (35840) (30720),
    T 0 2 4 3 4 1 (-72704) (-41984), T 2 1 4 3 4 1 (-307200) (-181760), T 1 1 4 3 4 1 (-368640) (-384000), T 3 0 4 3 4 1 (-943360) (-350720),
    T 0 2 5 2 4 1 (24576) (17408), T 2 1 5 2 4 1 (220160) (136960), T 1 1 5 2 4 1 (98304) (104448), T 4 0 5 2 4 1 (-566400) (-387200),
    T 3 0 5 2 4 1 (-122880) (-130560), T 0 2 6 1 4 1 (40960) (20480), T 2 1 6 1 4 1 (194560) (115200), T 4 0 6 1 4 1 (742400) (499200),
    T 0 1 0 8 3 1 (14336) (4096), T 2 0 0 8 3 1 (-3840) (10240), T 1 1 1 7 3 1 (-41984) (44032), T 0 1 1 7 3 1 (-24576) (-4096),
    T 3 0 1 7 3 1 (-46720) (120960), T 2 0 1 7 3 1 (-97280) (-117760), T 0 2 2 6 3 1 (-2048) (2048), T 1 1 2 6 3 1 (79872) (-75776),
    T 0 1 2 6 3 1 (24576) (12288), T 3 0 2 6 3 1 (-132480) (202240), T 2 0 2 6 3 1 (-30720) (-15360), T 0 2 3 5 3 1 (22528) (-6144),
    T 2 1 3 5 3 1 (-55040) (-28160), T 1 1 3 5 3 1 (250880) (240640), T 3 0 3 5 3 1 (459520) (138240), T 0 2 4 4 3 1 (-119808) (-25600),
    T 2 1 4 4 3 1 (-83200) (92160), T 1 1 4 4 3 1 (-180224) (-176128), T 4 0 4 4 3 1 (75200) (-379200), T 3 0 4 4 3 1 (225280) (220160),
    T 1 2 5 3 3 1 (44032) (24064), T 0 2 5 3 3 1 (61440) (-12288), T 2 1 5 3 3 1 (-563200) (-583680), T 4 0 5 3 3 1 (-601600) (102400),
    T 1 2 6 2 3 1 (-76288) (-29696), T 0 2 6 2 3 1 (0) (12288), T 3 1 6 2 3 1 (342400) (185600), T 2 1 6 2 3 1 (291840) (307200),
    T 4 0 6 2 3 1 (-364800) (-403200), T 1 2 7 1 3 1 (77824) (27648), T 3 1 7 1 3 1 (0) (25600), T 5 0 7 1 3 1 (384000) (256000),
    T 0 1 0 9 2 1 (14336) (2048), T 3 0 0 9 2 1 (-12160) (17280), T 2 0 0 9 2 1 (-7680) (0), T 1 1 1 8 2 1 (-60416) (58368),
    T 0 1 1 8 2 1 (-12288) (0), T 3 0 1 8 2 1 (-42240) (197120), T 2 0 1 8 2 1 (15360) (0), T 0 2 2 7 2 1 (-6144) (6144),
    T 2 1 2 7 2 1 (-46080) (79360), T 1 1 2 7 2 1 (-37888) (-116736), T 3 0 2 7 2 1 (-76800) (147200), T 0 2 3 6 2 1 (57344) (-12288),
    T 2 1 3 6 2 1 (-44800) (-252160), T 1 1 3 6 2 1 (116736) (110592), T 4 0 3 6 2 1 (-142400) (88000), T 3 0 3 6 2 1 (-145920) (-138240),
    T 1 2 4 5 2 1 (11264) (9728), T 0 2 4 5 2 1 (-90112) (22528), T 2 1 4 5 2 1 (343040) (524800), T 4 0 4 5 2 1 (54400) (-534400),
    T 1 2 5 4 2 1 (9216) (95232), T 0 2 5 4 2 1 (12288) (-24576), T 3 1 5 4 2 1 (172800) (-19200), T 2 1 5 4 2 1 (-384000) (-445440),
    T 4 0 5 4 2 1 (460800) (595200), T 0 3 6 3 2 1 (-16384) (-12288), T 1 2 6 3 2 1 (17408) (-164864), T 3 1 6 3 2 1 (-473600) (-179200),
    T 5 0 6 3 2 1 (176000) (304000), T 0 3 7 2 2 1 (5120) (10240), T 2 2 7 2 2 1 (33280) (30720), T 1 2 7 2 2 1 (6144) (73728),
    T 3 1 7 2 2 1 (376320) (330240), T 5 0 7 2 2 1 (-480000) (-528000), T 0 3 8 1 2 1 (8192) (0), T 2 2 8 1 2 1 (-38400) (-40960),
    T 4 1 8 1 2 1 (12800) (25600), T 0 1 0 10 1 1 (4096) (0), T 3 0 0 10 1 1 (-1920) (-640), T 2 0 0 10 1 1 (-5120) (0),
    T 2 1 1 9 1 1 (-3840) (7680), T 1 1 1 9 1 1 (-37888) (36864), T 3 0 1 9 1 1 (28160) (24320), T 0 2 2 8 1 1 (-6144) (6144),
    T 2 1 2 8 1 1 (-72960) (128000), T 1 1 2 8 1 1 (-24576) (-49152), T 4 0 2 8 1 1 (-161600) (280000), T 3 0 2 8 1 1 (30720) (61440),
    T 1 2 3 7 1 1 (-6144) (3072), T 0 2 3 7 1 1 (45056) (-8192), T 2 1 3 7 1 1 (133120) (-343040), T 4 0 3 7 1 1 (-390400) (416000),
    T 1 2 4 6 1 1 (13312) (8704), T 0 2 4 6 1 1 (-24576) (12288), T 3 1 4 6 1 1 (37760) (-154880), T 2 1 4 6 1 1 (107520) (322560),
    T 4 0 4 6 1 1 (-96000) (-422400), T 0 3 5 5 1 1 (3072) (3072), T 1 2 5 5 1 1 (-117760) (35840), T 3 1 5 5 1 1 (-52480) (656640),
    T 5 0 5 5 1 1 (584000) (-840000), T 0 3 6 4 1 1 (-13312) (-11264), T 2 2 6 4 1 1 (64000) (16640), T 1 2 6 4 1 1 (49152) (-86016),
    T 3 1 6 4 1 1 (-240640) (-506880), T 5 0 6 4 1 1 (224000) (768000), T 0 3 7 3 1 1 (12288) (8192), T 2 2 7 3 1 1 (30720) (-56320),
    T 4 1 7 3 1 1 (-160000) (32000), T 1 3 8 2 1 1 (-30208) (-11776), T 2 2 8 2 1 1 (30720) (138240), T 4 1 8 2 1 1 (153600) (19200),
    T 6 0 8 2 1 1 (-240000) (-240000), T 1 3 9 1 1 1 (7168) (-6144), T 3 2 9 1 1 1 (-76800) (-51200), T 2 1 1 10 0 1 (-3840) (7680),
    T 1 1 1 10 0 1 (-10240) (10240), T 4 0 1 10 0 1 (-30400) (46400), T 3 0 1 10 0 1 (12800) (-12800), T 0 2 2 9 0 1 (-2048) (2048),
    T 2 1 2 9 0 1 (-46080) (71680), T 4 0 2 9 0 1 (-192000) (323200), T 1 2 3 8 0 1 (-6144) (3072), T 0 2 3 8 0 1 (12288) (0),
    T 3 1 3 8 0 1 (-11520) (34560), T 2 1 3 8 0 1 (61440) (-107520), T 4 0 3 8 0 1 (-96000) (134400), T 1 2 4 7 0 1 (2048) (14336),
    T 3 1 4 7 0 1 (16640) (-81920), T 5 0 4 7 0 1 (280000) (-472000), T 0 3 5 6 0 1 (3072) (3072), T 2 2 5 6 0 1 (-15360) (-3840),
    T 1 2 5 6 0 1 (-55296) (12288), T 3 1 5 6 0 1 (-122880) (330240), T 5 0 5 6 0 1 (240000) (-432000), T 0 3 6 5 0 1 (-2048) (0),
    T 2 2 6 5 0 1 (25600) (12800), T 4 1 6 5 0 1 (-3200) (73600), T 1 3 7 4 0 1 (7168) (4096), T 2 2 7 4 0 1 (46080) (-61440),
    T 4 1 7 4 0 1 (102400) (-275200), T 6 0 7 4 0 1 (-200000) (440000), T 1 3 8 3 0 1 (-21504) (-7168), T 3 2 8 3 0 1 (-25600) (19200),
    T 3 2 9 2 0 1 (38400) (76800), T 5 1 9 2 0 1 (-48000) (-96000), T 2 3 10 1 0 1 (-12800) (-12800), T 0 0 0 3 9 0 (61440) (36864),
    T 0 0 1 2 9 0 (-65536) (-40960), T 1 0 0 4 8 0 (-147456) (-90112), T 0 0 0 4 8 0 (40960) (24576), T 1 0 1 3 8 0 (393216) (233472),
    T 1 0 2 2 8 0 (-344064) (-217088), T 0 1 0 5 7 0 (16384) (8192), T 2 0 0 5 7 0 (81920) (61440), T 1 0 0 5 7 0 (-348160) (-225280),
    T 0 1 1 4 7 0 (-20480) (-8192), T 2 0 1 4 7 0 (-317440) (-194560), T 1 0 1 4 7 0 (450560) (266240), T 0 1 2 3 7 0 (192512) (114688),
    T 2 0 2 3 7 0 (931840) (542720), T 0 1 3 2 7 0 (-204800) (-131072), T 2 0 3 2 7 0 (-880640) (-552960), T 1 1 0 6 6 0 (-24576) (-8192),
    T 0 1 0 6 6 0 (32768) (8192), T 2 0 0 6 6 0 (399360) (296960), T 1 0 0 6 6 0 (-167936) (-110592), T 1 1 1 5 6 0 (94208) (45056),
    T 0 1 1 5 6 0 (-4096) (24576), T 3 0 1 5 6 0 (-51200) (0), T 2 0 1 5 6 0 (-1136640) (-798720), T 1 1 2 4 6 0 (-612352) (-354304),
    T 0 1 2 4 6 0 (73728) (24576), T 3 0 2 4 6 0 (-409600) (-256000), T 2 0 2 4 6 0 (1464320) (870400), T 1 1 3 3 6 0 (1310720) (788480),
    T 0 1 3 3 6 0 (16384) (16384), T 3 0 3 3 6 0 (1346560) (747520), T 2 0 3 3 6 0 (-20480) (-20480), T 1 1 4 2 6 0 (-1064960) (-696320),
    T 3 0 4 2 6 0 (-1469440) (-865280), T 1 1 0 7 5 0 (-86016) (-8192), T 0 1 0 7 5 0 (0) (-24576), T 3 0 0 7 5 0 (-71680) (-40960),
    T 2 0 0 7 5 0 (604160) (399360), T 0 2 1 6 5 0 (8192) (8192), T 1 1 1 6 5 0 (169984) (-18432), T 0 1 1 6 5 0 (65536) (81920),
    T 3 0 1 6 5 0 (122880) (399360), T 2 0 1 6 5 0 (-860160) (-655360), T 0 2 2 5 5 0 (-24576) (-24576), T 2 1 2 5 5 0 (296960) (184320),
    T 1 1 2 5 5 0 (-962560) (-368640), T 0 1 2 5 5 0 (-49152) (-49152), T 3 0 2 5 5 0 (-1884160) (-1643520), T 2 0 2 5 5 0 (61440) (61440),
    T 0 2 3 4 5 0 (94208) (65536), T 2 1 3 4 5 0 (-1136640) (-660480), T 1 1 3 4 5 0 (974848) (352256), T 4 0 3 4 5 0 (243200) (153600),
    T 3 0 3 4 5 0 (2795520) (1930240), T 0 2 4 3 5 0 (86016) (57344), T 2 1 4 3 5 0 (2892800) (1740800), T 1 1 4 3 5 0 (172032) (180224),
    T 4 0 4 3 5 0 (563200) (160000), T 3 0 4 3 5 0 (-215040) (-225280), T 0 2 5 2 5 0 (-188416) (-131072), T 2 1 5 2 5 0 (-2641920) (-1720320),
    T 4 0 5 2 5 0 (-1292800) (-588800), T 1 1 0 8 4 0 (-77824) (49152), T 0 1 0 8 4 0 (-32768) (-40960), T 3 0 0 8 4 0 (-307200) (-153600),
    T 2 0 0 8 4 0 (276480) (184320), T 0 2 1 7 4 0 (16384) (32768), T 2 1 1 7 4 0 (-10240) (40960), T 1 1 1 7 4 0 (-71680) (-296960),
    T 0 1 1 7 4 0 (49152) (49152), T 3 0 1 7 4 0 (870400) (947200), T 2 0 1 7 4 0 (-61440) (-61440), T 0 2 2 6 4 0 (-24576) (-90112),
    T 2 1 2 6 4 0 (931840) (419840), T 1 1 2 6 4 0 (98304) (421888), T 4 0 2 6 4 0 (294400) (691200), T 3 0 2 6 4 0 (-2140160) (-2001920),
    T 1 2 3 5 4 0 (-86016) (-49152), T 0 2 3 5 4 0 (102400) (155648), T 2 1 3 5 4 0 (-2380800) (-921600), T 1 1 3 5 4 0 (-425984) (-442368),
    T 4 0 3 5 4 0 (-1126400) (-1984000), T 3 0 3 5 4 0 (532480) (552960), T 1 2 4 4 4 0 (-61440) (-40960), T 0 2 4 4 4 0 (16384) (-40960),
    T 3 1 4 4 4 0 (-1297920) (-752640), T 2 1 4 4 4 0 (2560000) (675840), T 4 0 4 4 4 0 (3238400) (3212800), T 1 2 5 3 4 0 (641024) (442368),
    T 0 2 5 3 4 0 (0) (16384), T 3 1 5 3 4 0 (3837440) (2234880), T 2 1 5 3 4 0 (716800) (757760), T 5 0 5 3 4 0 (-441600) (-467200),
    T 4 0 5 3 4 0 (-896000) (-972800), T 1 2 6 2 4 0 (-794624) (-585728), T 3 1 6 2 4 0 (-4162560) (-2539520), T 5 0 6 2 4 0 (-153600) (204800),
    T 1 1 0 9 3 0 (36864) (114688), T 0 1 0 9 3 0 (-16384) (-16384), T 3 0 0 9 3 0 (-394240) (-276480), T 2 0 0 9 3 0 (20480) (20480),
    T 0 2 1 8 3 0 (-16384) (49152), T 2 1 1 8 3 0 (0) (168960), T 1 1 1 8 3 0 (-294912) (-364544), T 4 0 1 8 3 0 (-166400) (153600),
    T 3 0 1 8 3 0 (844800) (691200), T 1 2 2 7 3 0 (-4096) (12288), T 0 2 2 7 3 0 (73728) (-122880), T 2 1 2 7 3 0 (604160) (-97280),
    T 1 1 2 7 3 0 (368640) (368640), T 4 0 2 7 3 0 (1228800) (1753600), T 3 0 2 7 3 0 (-460800) (-460800), T 1 2 3 6 3 0 (-176128) (-229376),
    T 0 2 3 6 3 0 (-40960) (139264), T 3 1 3 6 3 0 (-7680) (163840), T 2 1 3 6 3 0 (-51200) (757760), T 4 0 3 6 3 0 (-3072000) (-3430400),
    T 0 3 4 5 3 0 (-8192) (0), T 1 2 4 5 3 0 (-303104) (172032), T 0 2 4 5 3 0 (16384) (-49152), T 3 1 4 5 3 0 (-2723840) (-1530880),
    T 2 1 4 5 3 0 (-1433600) (-1454080), T 5 0 4 5 3 0 (-838400) (-1868800), T 4 0 4 5 3 0 (1766400) (1894400), T 0 3 5 4 3 0 (77824) (32768),
    T 2 2 5 4 3 0 (122880) (66560), T 1 2 5 4 3 0 (704512) (57344), T 3 1 5 4 3 0 (3553280) (1269760), T 5 0 5 4 3 0 (2521600) (3539200),
    T 0 3 6 3 3 0 (-20480) (8192), T 2 2 6 3 3 0 (706560) (517120), T 1 2 6 3 3 0 (8192) (139264), T 4 1 6 3 3 0 (2233600) (1164800),
    T 3 1 6 3 3 0 (1474560) (1464320), T 5 0 6 3 3 0 (-1856000) (-2048000), T 0 3 7 2 3 0 (-65536) (-57344), T 2 2 7 2 3 0 (-1454080) (-1064960),
    T 4 1 7 2 3 0 (-3712000) (-2022400), T 6 0 7 2 3 0 (320000) (320000), T 1 1 0 10 2 0 (86016) (90112), T 4 0 0 10 2 0 (-12800) (25600),
    T 3 0 0 10 2 0 (-209920) (-163840), T 0 2 1 9 2 0 (-65536) (32768), T 2 1 1 9 2 0 (51200) (240640), T 1 1 1 9 2 0 (-147456) (-131072),
    T 4 0 1 9 2 0 (-307200) (140800), T 3 0 1 9 2 0 (184320) (163840), T 1 2 2 8 2 0 (-12288) (36864), T 0 2 2 8 2 0 (122880) (-73728),
    T 3 1 2 8 2 0 (-110080) (138240), T 2 1 2 8 2 0 (-440320) (-645120), T 4 0 2 8 2 0 (1318400) (1548800), T 1 2 3 7 2 0 (57344) (-315392),
    T 0 2 3 7 2 0 (-49152) (49152), T 3 1 3 7 2 0 (148480) (-23040), T 2 1 3 7 2 0 (1044480) (983040), T 5 0 3 7 2 0 (198400) (396800),
    T 4 0 3 7 2 0 (-1228800) (-1305600), T 0 3 4 6 2 0 (-24576) (0), T 2 2 4 6 2 0 (20480) (30720), T 1 2 4 6 2 0 (-401408) (446464),
    T 3 1 4 6 2 0 (-394240) (184320), T 5 0 4 6 2 0 (-2521600) (-3443200), T 0 3 5 5 2 0 (118784) (40960), T 2 2 5 5 2 0 (-368640) (138240),
    T 1 2 5 5 2 0 (98304) (-294912), T 4 1 5 5 2 0 (-313600) (-870400), T 3 1 5 5 2 0 (-2273280) (-2088960), T 5 0 5 5 2 0 (2688000) (3072000),
    T 1 3 6 4 2 0 (10240) (-10240), T 0 3 6 4 2 0 (-65536) (-16384), T 2 2 6 4 2 0 (1361920) (20480), T 4 1 6 4 2 0 (2419200) (2035200),
    T 6 0 6 4 2 0 (1440000) (1760000), T 1 3 7 3 2 0 (81920) (112640), T 3 2 7 3 2 0 (440320) (253440), T 2 2 7 3 2 0 (61440) (430080),
    T 4 1 7 3 2 0 (1459200) (1126400), T 6 0 7 3 2 0 (-1920000) (-2080000), T 1 3 8 2 2 0 (-196608) (-188416), T 3 2 8 2 2 0 (-1582080) (-1013760),
    T 5 1 8 2 2 0 (-1280000) (-640000), T 1 1 0 11 1 0 (32768) (24576), T 4 0 0 11 1 0 (0) (6400), T 3 0 0 11 1 0 (-40960) (-30720),
    T 0 2 1 10 1 0 (-57344) (8192), T 3 1 1 10 1 0 (-7680) (10240), T 2 1 1 10 1 0 (61440) (153600), T 4 0 1 10 1 0 (-115200) (-76800),
    T 1 2 2 9 1 0 (-12288) (36864), T 0 2 2 9 1 0 (49152) (-16384), T 3 1 2 9 1 0 (-168960) (225280), T 2 1 2 9 1 0 (-348160) (-327680),
    T 5 0 2 9 1 0 (-198400) (307200), T 4 0 2 9 1 0 (358400) (435200), T 2 2 3 8 1 0 (0) (15360), T 1 2 3 8 1 0 (262144) (-151552),
    T 3 1 3 8 1 0 (-51200) (-537600), T 5 0 3 8 1 0 (89600) (1043200), T 0 3 4 7 1 0 (-24576) (0), T 2 2 4 7 1 0 (10240) (15360),
    T 1 2 4 7 1 0 (-221184) (172032), T 4 1 4 7 1 0 (185600) (-192000), T 3 1 4 7 1 0 (1198080) (1167360), T 5 0 4 7 1 0 (-1152000) (-1728000),
    T 1 3 5 6 1 0 (-18432) (-6144), T 0 3 5 6 1 0 (40960) (8192), T 2 2 5 6 1 0 (-583680) (256000), T 4 1 5 6 1 0 (-550400) (64000),
    T 6 0 5 6 1 0 (160000) (-1600000), T 1 3 6 5 1 0 (65536) (8192), T 3 2 6 5 1 0 (-40960) (-107520), T 2 2 6 5 1 0 (184320) (-552960),
    T 4 1 6 5 1 0 (-1510400) (-1228800), T 6 0 6 5 1 0 (1600000) (2400000), T 0 4 7 4 1 0 (12288) (8192), T 1 3 7 4 1 0 (16384) (53248),
    T 3 2 7 4 1 0 (1008640) (250880), T 5 1 7 4 1 0 (672000) (1024000), T 0 4 8 3 1 0 (-8192) (-4096), T 2 3 8 3 1 0 (-15360) (15360),
    T 3 2 8 3 1 0 (153600) (563200), T 5 1 8 3 1 0 (448000) (-64000), T 7 0 8 3 1 0 (-800000) (-800000), T 0 4 9 2 1 0 (-8192) (-8192),
    T 2 3 9 2 1 0 (-204800) (-184320), T 4 2 9 2 1 0 (-768000) (-448000), T 0 2 1 11 0 0 (-16384) (0), T 3 1 1 11 0 0 (-7680) (10240),
    T 2 1 1 11 0 0 (20480) (40960), T 5 0 1 11 0 0 (-25600) (44800), T 4 0 1 11 0 0 (0) (-51200), T 1 2 2 10 0 0 (-4096) (12288),
    T 3 1 2 10 0 0 (-76800) (128000), T 5 0 2 10 0 0 (-217600) (332800), T 2 2 3 9 0 0 (0) (15360), T 1 2 3 9 0 0 (114688) (-16384),
    T 4 1 3 9 0 0 (-32000) (25600), T 3 1 3 9 0 0 (-143360) (-286720), T 5 0 3 9 0 0 (0) (384000), T 0 3 4 8 0 0 (-8192) (0),
    T 2 2 4 8 0 0 (-40960) (0), T 4 1 4 8 0 0 (153600) (-115200), T 6 0 4 8 0 0 (320000) (-480000), T 1 3 5 7 0 0 (-18432) (-6144),
    T 3 2 5 7 0 0 (30720) (23040), T 2 2 5 7 0 0 (-245760) (122880), T 4 1 5 7 0 0 (307200) (614400), T 6 0 5 7 0 0 (0) (-960000),
    T 1 3 6 6 0 0 (69632) (36864), T 3 2 6 6 0 0 (-71680) (-92160), T 5 1 6 6 0 0 (-160000) (0), T 0 4 7 5 0 0 (12288) (8192),
    T 2 3 7 5 0 0 (-35840) (-25600), T 3 2 7 5 0 0 (102400) (-307200), T 5 1 7 5 0 0 (-128000) (-256000), T 7 0 7 5 0 0 (0) (800000),
    T 0 4 8 4 0 0 (-16384) (-8192), T 2 3 8 4 0 0 (0) (20480), T 4 2 8 4 0 0 (192000) (192000), T 1 4 9 3 0 0 (14336) (8192),
    T 4 2 9 3 0 0 (128000) (256000), T 6 1 9 3 0 0 (-160000) (-320000), T 1 4 10 2 0 0 (-16384) (-12288), T 3 3 10 2 0 0 (-102400) (-76800)
  ]

private def pQ_KM0 : ZPPoly := [
    T 0 0 4 0 0 4 (1) (-1), T 0 0 3 0 2 3 (-4) (-4), T 0 0 2 2 1 3 (-12) (12), T 0 0 3 1 1 3 (0) (-8),
    T 0 0 1 4 0 3 (-12) (20), T 0 0 2 3 0 3 (8) (-16), T 1 0 4 1 0 3 (20) (-20), T 0 0 1 2 3 2 (64) (64),
    T 0 0 2 1 3 2 (-48) (-32), T 0 0 3 0 3 2 (-64) (-32), T 0 0 0 4 2 2 (-16) (16), T 0 0 1 3 2 2 (96) (64),
    T 0 0 2 2 2 2 (80) (0), T 1 0 3 1 2 2 (-152) (-104), T 1 0 4 0 2 2 (-144) (-48), T 0 0 0 5 1 2 (16) (-32),
    T 0 0 1 4 1 2 (32) (-32), T 1 0 2 3 1 2 (-184) (312), T 1 0 3 2 1 2 (112) (-176), T 0 1 4 1 1 2 (-16) (0),
    T 0 1 5 0 1 2 (-32) (0), T 2 0 5 0 1 2 (-80) (0), T 0 0 0 6 0 2 (32) (-48), T 1 0 1 5 0 2 (-168) (264),
    T 1 0 2 4 0 2 (96) (-208), T 0 1 3 3 0 2 (-48) (96), T 0 1 4 2 0 2 (112) (-112), T 2 0 4 2 0 2 (80) (-80),
    T 1 1 6 0 0 2 (-32) (16), T 0 0 0 2 5 1 (-320) (-192), T 0 0 1 1 5 1 (1024) (640), T 0 0 2 0 5 1 (-832) (-512),
    T 0 0 0 3 4 1 (-896) (-512), T 0 0 1 2 4 1 (1152) (576), T 1 0 2 1 4 1 (1408) (896), T 0 0 2 1 4 1 (384) (256),
    T 1 0 3 0 4 1 (-2304) (-1408), T 0 0 0 4 3 1 (-576) (-576), T 1 0 1 3 3 1 (-512) (256), T 0 0 1 3 3 1 (-128) (-128),
    T 1 0 2 2 3 1 (2880) (1280), T 0 1 3 1 3 1 (384) (256), T 1 0 3 1 3 1 (128) (256), T 0 1 4 0 3 1 (-640) (-384),
    T 2 0 4 0 3 1 (-1600) (-960), T 1 0 0 5 2 1 (-128) (384), T 0 0 0 5 2 1 (0) (-256), T 1 0 1 4 2 1 (-256) (-512),
    T 0 1 2 3 2 1 (-384) (0), T 1 0 2 3 2 1 (768) (-64), T 0 1 3 2 2 1 (768) (128), T 2 0 3 2 2 1 (1040) (720),
    T 0 1 4 1 2 1 (512) (256), T 2 0 4 1 2 1 (-1600) (-320), T 1 1 5 0 2 1 (-896) (-512), T 1 0 0 6 1 1 (64) (128),
    T 1 0 1 5 1 1 (512) (-896), T 0 1 2 4 1 1 (-512) (-128), T 2 0 2 4 1 1 (-1040) (1360), T 0 1 3 3 1 1 (128) (-384),
    T 2 0 3 3 1 1 (960) (-480), T 1 1 4 2 1 1 (704) (768), T 1 1 5 1 1 1 (384) (128), T 3 0 5 1 1 1 (-1600) (0),
    T 0 2 6 0 1 1 (-128) (-64), T 1 0 0 7 0 1 (192) (-256), T 2 0 1 6 0 1 (-720) (1200), T 0 1 2 5 0 1 (-128) (-128),
    T 2 0 2 5 0 1 (800) (-1280), T 1 1 3 4 0 1 (-576) (768), T 1 1 4 3 0 1 (1216) (-1088), T 3 0 4 3 0 1 (-400) (400),
    T 0 2 5 2 0 1 (0) (192), T 0 2 6 1 0 1 (256) (-128), T 2 1 6 1 0 1 (-640) (320), T 0 0 0 2 6 0 (1280) (768),
    T 0 0 1 1 6 0 (-4096) (-2560), T 0 0 2 0 6 0 (3328) (2048), T 1 0 0 3 5 0 (-384) (-128), T 0 0 0 3 5 0 (3328) (1792),
    T 1 0 1 2 5 0 (2816) (1792), T 0 0 1 2 5 0 (-5120) (-3072), T 1 0 2 1 5 0 (-12160) (-7680), T 1 0 3 0 5 0 (13824) (8448),
    T 1 0 0 4 4 0 (-1280) (0), T 0 0 0 4 4 0 (2048) (1024), T 0 1 1 3 4 0 (768) (512), T 1 0 1 3 4 0 (7168) (2176),
    T 0 1 2 2 4 0 (-2048) (-1280), T 2 0 2 2 4 0 (1280) (1280), T 1 0 2 2 4 0 (-15104) (-8448), T 0 1 3 1 4 0 (-1024) (-768),
    T 2 0 3 1 4 0 (-10240) (-6400), T 0 1 4 0 4 0 (3840) (2304), T 2 0 4 0 4 0 (19200) (11520), T 0 1 0 5 3 0 (256) (0),
    T 1 0 0 5 3 0 (-1408) (-896), T 0 1 1 4 3 0 (1536) (1536), T 2 0 1 4 3 0 (-2560) (1280), T 1 0 1 4 3 0 (5120) (1280),
    T 0 1 2 3 3 0 (-1792) (-2048), T 2 0 2 3 3 0 (9280) (640), T 1 1 3 2 3 0 (-3328) (-1536), T 0 1 3 2 3 0 (-3584) (-2048),
    T 2 0 3 2 3 0 (-16640) (-7040), T 1 1 4 1 3 0 (768) (256), T 3 0 4 1 3 0 (-1920) (-640), T 1 1 5 0 3 0 (10752) (6144),
    T 3 0 5 0 3 0 (8960) (5120), T 0 1 0 6 2 0 (768) (0), T 2 0 0 6 2 0 (-960) (960), T 1 0 0 6 2 0 (-512) (-1024),
    T 0 1 1 5 2 0 (768) (1536), T 2 0 1 5 2 0 (-1920) (-1280), T 1 1 2 4 2 0 (-1280) (1280), T 0 1 2 4 2 0 (256) (-768),
    T 2 0 2 4 2 0 (8640) (640), T 1 1 3 3 2 0 (-3584) (-5888), T 3 0 3 3 2 0 (6240) (2080), T 0 2 4 2 2 0 (-1024) (-512),
    T 1 1 4 2 2 0 (-4096) (-1792), T 3 0 4 2 2 0 (-13120) (-2240), T 0 2 5 1 2 0 (1024) (512), T 2 1 5 1 2 0 (2560) (2560),
    T 0 2 6 0 2 0 (1536) (768), T 2 1 6 0 2 0 (7680) (3840), T 0 1 0 7 1 0 (768) (0), T 2 0 0 7 1 0 (-960) (640),
    T 0 1 1 6 1 0 (0) (512), T 2 0 1 6 1 0 (640) (-3200), T 1 1 2 5 1 0 (-2560) (1280), T 3 0 2 5 1 0 (-160) (2080),
    T 1 1 3 4 1 0 (1280) (-3840), T 3 0 3 4 1 0 (6080) (960), T 0 2 4 3 1 0 (-1280) (-768), T 2 1 4 3 1 0 (960) (0),
    T 0 2 5 2 1 0 (-512) (-512), T 2 1 5 2 1 0 (-640) (1280), T 4 0 5 2 1 0 (-8000) (0), T 1 2 6 1 1 0 (1792) (1664),
    T 1 2 7 0 1 0 (2304) (768), T 0 1 0 8 0 0 (256) (0), T 2 0 0 8 0 0 (0) (-320), T 3 0 1 7 0 0 (-1120) (1760),
    T 1 1 2 6 0 0 (-1280) (0), T 3 0 2 6 0 0 (2560) (-2880), T 2 1 3 5 0 0 (-960) (1920), T 0 2 4 4 0 0 (-256) (-256),
    T 2 1 4 4 0 0 (4800) (-3520), T 4 0 4 4 0 0 (-2000) (2000), T 1 2 5 3 0 0 (-768) (384), T 1 2 6 2 0 0 (1024) (-512),
    T 3 1 6 2 0 0 (-3200) (1600), T 0 3 7 1 0 0 (256) (256), T 0 3 8 0 0 0 (256) (0)
  ]


private theorem chk_m0_2 : zpMul pM00 pM00 = pm0_2 := rfl
private theorem chk_m1_2 : zpMul pM01 pM01 = pm1_2 := rfl
private theorem chk_m2_2 : zpMul pM02 pM02 = pm2_2 := rfl
private theorem chk_m3_2 : zpMul pM03 pM03 = pm3_2 := rfl
private theorem chk_m0_3 : zpMul pM00 pm0_2 = pm0_3 := rfl
private theorem chk_m1_3 : zpMul pM01 pm1_2 = pm1_3 := rfl
private theorem chk_m2_3 : zpMul pM02 pm2_2 = pm2_3 := rfl
private theorem chk_m0m2 : zpMul pM00 pM02 = pm0m2 := rfl
private theorem chk_m1m2 : zpMul pM01 pM02 = pm1m2 := rfl
private theorem chk_K2_m : zpSub pm1_2 (zpMul (zpC 4) pm0m2) = pK2_m := rfl
private theorem chk_K1_m :
    zpMul (zpC (-2)) (
      zpAdd (zpMul (zpC 2) (zpMul pf0 pm0_3))
      (zpAdd (zpMul pf1 (zpMul pM01 pm0_2))
      (zpAdd (zpMul pf3 (zpMul pM00 pm1m2))
      (zpAdd (zpMul pf5 (zpMul pM01 pm2_2))
             (zpMul (zpC 2) pm2_3))))) = pK1_m := rfl
private theorem chk_t0_a :
    zpAdd (zpMul (zpMul pf1 pf1) (zpMul pm0_2 pm0_2))
    (zpAdd (zpMul (zpC (-4)) (zpMul (zpMul pf0 pf3) (zpMul pM01 pm0_3)))
    (zpAdd (zpMul (zpC (-2)) (zpMul (zpMul pf1 pf3) (zpMul pM02 pm0_3)))
           (zpMul (zpC 4) (zpMul (zpMul pf0 pf5) (zpMul pm0_2 pm1m2))))) = pt0_a := rfl
private theorem chk_t0_b :
    zpAdd (zpMul (zpSub (zpAdd (zpMul pf3 pf3) (zpMul (zpC 2) (zpMul pf1 pf5))) (zpMul (zpC 4) pf0)) (zpMul pm0_2 pm2_2))
    (zpAdd (zpMul (zpC (-4)) (zpMul (zpMul pf0 pf5) (zpMul pM00 pm1_3)))
    (zpAdd (zpMul (zpSub (zpMul (zpC 8) pf0) (zpMul (zpC 4) (zpMul pf1 pf5))) (zpMul pM00 (zpMul pM02 pm1_2)))
           (zpMul (zpC 4) (zpMul pf1 (zpMul pM00 (zpMul pM01 pm2_2)))))) = pt0_b := rfl
private theorem chk_t0_c :
    zpAdd (zpMul (zpC (-2)) (zpMul (zpMul pf3 pf5) (zpMul pM00 pm2_3)))
    (zpAdd (zpMul (zpC (-4)) (zpMul pf0 (zpMul pm1_2 pm1_2)))
    (zpAdd (zpMul (zpC (-4)) (zpMul pf1 (zpMul pM02 pm1_3)))
    (zpAdd (zpMul (zpC (-4)) (zpMul pf3 (zpMul pM01 pm2_3)))
           (zpMul (zpMul pf5 pf5) (zpMul pm2_2 pm2_2))))) = pt0_c := rfl
private theorem chk_t_k2 : zpMul pK2_m pm3_2 = pt_k2 := rfl
private theorem chk_t_k1 : zpMul pM03 pK1_m = pt_k1 := rfl
private theorem chk_KM0_div_K :
    zpSub (zpAdd pt_k2 (zpAdd pt_k1 (zpAdd pt0_a (zpAdd pt0_b pt0_c)))) (zpMul pK pQ_KM0) = [] := rfl

/-- Exact polynomial cofactor identity: whenever phi^2 + phi - 1 = 0 in ANY CommRing R,
    K(a, b, M_00, M_01, M_02, M_03) = Q_KM0(a, b, phi, k) * K(a, b, k). -/
theorem kummer_M_preserves_quartic_cofactor {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R)
    (hphi : phi ^ 2 + phi - 1 = 0) :
    K_quartic a b
      (M_mat a b phi k1 k2 k3 k4 0 0)
      (M_mat a b phi k1 k2 k3 k4 0 1)
      (M_mat a b phi k1 k2 k3 k4 0 2)
      (M_mat a b phi k1 k2 k3 k4 0 3) =
    zpEval a b phi k1 k2 k3 k4 pQ_KM0 * K_quartic a b k1 k2 k3 k4 := by
  let ev := zpEval a b phi k1 k2 k3 k4
  have hAdd : ∀ p q, ev (zpAdd p q) = ev p + ev q := zpEval_add a b phi k1 k2 k3 k4
  have hSub : ∀ p q, ev (zpSub p q) = ev p - ev q := zpEval_sub a b phi k1 k2 k3 k4
  have hMul : ∀ p q, ev (zpMul p q) = ev p * ev q := zpEval_mul a b phi k1 k2 k3 k4 hphi
  have hC : ∀ n, ev (zpC n) = ic n := zpEval_zpC a b phi k1 k2 k3 k4
  have h00 : M00 a b phi k1 k2 k3 k4 = ev pM00 := eval_pM00 a b phi k1 k2 k3 k4
  have h01 : M01 a b phi k1 k2 k3 k4 = ev pM01 := eval_pM01 a b phi k1 k2 k3 k4
  have h02 : M02 a b phi k1 k2 k3 k4 = ev pM02 := eval_pM02 a b phi k1 k2 k3 k4
  have h03 : M03 a b phi k1 k2 k3 k4 = ev pM03 := eval_pM03 a b phi k1 k2 k3 k4
  have hf0 : 5 * a ^ 2 - 4 * b = ev pf0 := eval_pf0 a b phi k1 k2 k3 k4
  have hf1 : -4 * b = ev pf1 := eval_pf1 a b phi k1 k2 k3 k4
  have hf3 : 10 * a = ev pf3 := eval_pf3 a b phi k1 k2 k3 k4
  have hf5 : (-4 : R) = ev pf5 := eval_pf5 a b phi k1 k2 k3 k4
  have hK  : K_quartic a b k1 k2 k3 k4 = ev pK := eval_pK a b phi k1 k2 k3 k4
  have hm0_2 : ev pm0_2 = ev pM00 * ev pM00 := by rw [← chk_m0_2, hMul]
  have hm1_2 : ev pm1_2 = ev pM01 * ev pM01 := by rw [← chk_m1_2, hMul]
  have hm2_2 : ev pm2_2 = ev pM02 * ev pM02 := by rw [← chk_m2_2, hMul]
  have hm3_2 : ev pm3_2 = ev pM03 * ev pM03 := by rw [← chk_m3_2, hMul]
  have hm0_3 : ev pm0_3 = ev pM00 * ev pm0_2 := by rw [← chk_m0_3, hMul]
  have hm1_3 : ev pm1_3 = ev pM01 * ev pm1_2 := by rw [← chk_m1_3, hMul]
  have hm2_3 : ev pm2_3 = ev pM02 * ev pm2_2 := by rw [← chk_m2_3, hMul]
  have hm0m2 : ev pm0m2 = ev pM00 * ev pM02 := by rw [← chk_m0m2, hMul]
  have hm1m2 : ev pm1m2 = ev pM01 * ev pM02 := by rw [← chk_m1m2, hMul]
  have hK2m : ev pK2_m = ev pm1_2 - ic 4 * ev pm0m2 := by rw [← chk_K2_m, hSub, hMul, hC]
  have hK1m : ev pK1_m = ic (-2) * (ic 2 * (ev pf0 * ev pm0_3) + (ev pf1 * (ev pM01 * ev pm0_2) +
      (ev pf3 * (ev pM00 * ev pm1m2) + (ev pf5 * (ev pM01 * ev pm2_2) + ic 2 * ev pm2_3)))) := by
    rw [← chk_K1_m]; simp only [hAdd, hMul, hC]
  have ht0a : ev pt0_a = (ev pf1 * ev pf1) * (ev pm0_2 * ev pm0_2) +
      (ic (-4) * ((ev pf0 * ev pf3) * (ev pM01 * ev pm0_3)) +
      (ic (-2) * ((ev pf1 * ev pf3) * (ev pM02 * ev pm0_3)) +
       ic 4 * ((ev pf0 * ev pf5) * (ev pm0_2 * ev pm1m2)))) := by
    rw [← chk_t0_a]; simp only [hAdd, hMul, hC]
  have ht0b : ev pt0_b = ((ev pf3 * ev pf3 + ic 2 * (ev pf1 * ev pf5)) - ic 4 * ev pf0) * (ev pm0_2 * ev pm2_2) +
      (ic (-4) * ((ev pf0 * ev pf5) * (ev pM00 * ev pm1_3)) +
      ((ic 8 * ev pf0 - ic 4 * (ev pf1 * ev pf5)) * (ev pM00 * (ev pM02 * ev pm1_2)) +
       ic 4 * (ev pf1 * (ev pM00 * (ev pM01 * ev pm2_2))))) := by
    rw [← chk_t0_b]; simp only [hAdd, hSub, hMul, hC]
  have ht0c : ev pt0_c = ic (-2) * ((ev pf3 * ev pf5) * (ev pM00 * ev pm2_3)) +
      (ic (-4) * (ev pf0 * (ev pm1_2 * ev pm1_2)) +
      (ic (-4) * (ev pf1 * (ev pM02 * ev pm1_3)) +
      (ic (-4) * (ev pf3 * (ev pM01 * ev pm2_3)) +
       (ev pf5 * ev pf5) * (ev pm2_2 * ev pm2_2)))) := by
    rw [← chk_t0_c]; simp only [hAdd, hMul, hC]
  have htk2 : ev pt_k2 = ev pK2_m * ev pm3_2 := by rw [← chk_t_k2, hMul]
  have htk1 : ev pt_k1 = ev pM03 * ev pK1_m := by rw [← chk_t_k1, hMul]
  have hMain := zpEval_eq_of_sub_nil a b phi k1 k2 k3 k4 _ _ chk_KM0_div_K
  change ev (zpAdd pt_k2 (zpAdd pt_k1 (zpAdd pt0_a (zpAdd pt0_b pt0_c)))) = ev (zpMul pK pQ_KM0) at hMain
  rw [hAdd, hAdd, hAdd, hAdd, hMul] at hMain
  have hLHS : K_quartic a b (M_mat a b phi k1 k2 k3 k4 0 0) (M_mat a b phi k1 k2 k3 k4 0 1)
                (M_mat a b phi k1 k2 k3 k4 0 2) (M_mat a b phi k1 k2 k3 k4 0 3) =
              ev pt_k2 + (ev pt_k1 + (ev pt0_a + (ev pt0_b + ev pt0_c))) := by
    unfold M_mat K_quartic K2_cf K1_cf K0_cf
    rw [h00, h01, h02, h03, hf0, hf1, hf3, hf5]
    rw [htk2, htk1, hK2m, hK1m, ht0a, ht0b, ht0c,
        hm0_3, hm1_3, hm2_3, hm0m2, hm1m2, hm0_2, hm1_2, hm2_2, hm3_2]
    unfold ic
    grind
  rw [hLHS, hMain, hK]
  grind

/-- Theorem 4 (Kummer quartic preservation):
    Row 0 of M(k) maps the Kummer quartic K(a, b, k) = 0 into itself over ANY CommRing R! -/
theorem kummer_M_preserves_quartic {R : Type} [CommRing R] (a b phi k1 k2 k3 k4 : R)
    (hphi : phi ^ 2 + phi - 1 = 0)
    (hK : K_quartic a b k1 k2 k3 k4 = 0) :
    K_quartic a b
      (M_mat a b phi k1 k2 k3 k4 0 0)
      (M_mat a b phi k1 k2 k3 k4 0 1)
      (M_mat a b phi k1 k2 k3 k4 0 2)
      (M_mat a b phi k1 k2 k3 k4 0 3) = 0 := by
  rw [kummer_M_preserves_quartic_cofactor a b phi k1 k2 k3 k4 hphi, hK]
  grind

end ZPPolyEngine

-- ============================================================================
-- THEOREM 5: INFINITE ORDER OF THE RM UNIT phi (ZERO POLLARD-RHO SPEEDUP)
-- ============================================================================

section InfiniteOrder

/-- Fibonacci sequence F_0 = 0, F_1 = 1, F_{n+2} = F_{n+1} + F_n. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

private theorem fib_pos (n : Nat) (hn : n ≥ 1) : fib n ≥ 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      change fib (m + 1) + fib m ≥ 1
      have h1 := ih (by omega)
      omega

/-- Exact ring Z[phi] = Z[X]/(X^2 + X - 1), represented as pairs (a, b) = a + b*phi. -/
structure ZPhi where
  a : Int
  b : Int
  deriving DecidableEq

def ZPhi.zero : ZPhi := ⟨0, 0⟩
def ZPhi.one : ZPhi := ⟨1, 0⟩
def ZPhi.negOne : ZPhi := ⟨-1, 0⟩
def ZPhi.phi : ZPhi := ⟨0, 1⟩

def ZPhi.add (x y : ZPhi) : ZPhi := ⟨x.a + y.a, x.b + y.b⟩
def ZPhi.sub (x y : ZPhi) : ZPhi := ⟨x.a - y.a, x.b - y.b⟩
def ZPhi.mul (x y : ZPhi) : ZPhi :=
  ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩

def ZPhi.pow (x : ZPhi) : Nat → ZPhi
  | 0 => ZPhi.one
  | n + 1 => ZPhi.mul (ZPhi.pow x n) x

/-- Field norm N_{Q(sqrt 5)/Q}(a + b*phi) = a^2 - a*b - b^2. -/
def ZPhi.norm (x : ZPhi) : Int :=
  x.a ^ 2 - x.a * x.b - x.b ^ 2

/-- Verification that phi satisfies phi^2 + phi - 1 = 0 in Z[phi]. -/
private theorem ZPhi.phi_quad :
    ZPhi.sub (ZPhi.add (ZPhi.mul ZPhi.phi ZPhi.phi) ZPhi.phi) ZPhi.one = ZPhi.zero := rfl

/-- Exact Fibonacci closed form for all positive powers of phi in Z[phi]:
    phi^n = (-1)^n * F_{n-1} + (-1)^(n-1) * F_n * phi. -/
theorem ZPhi.phi_pow_fib (n : Nat) (hn : n ≥ 1) :
    ZPhi.pow ZPhi.phi n =
      ⟨(-1 : Int) ^ n * (fib (n - 1) : Int), (-1 : Int) ^ (n - 1) * (fib n : Int)⟩ := by
  cases n with
  | zero => omega
  | succ k =>
    induction k with
    | zero => rfl
    | succ m ih =>
      have hm := ih (by omega)
      show ZPhi.mul (ZPhi.pow ZPhi.phi (m + 1)) ZPhi.phi =
           ⟨(-1 : Int) ^ (m + 2) * (fib (m + 1) : Int),
            (-1 : Int) ^ (m + 1) * (fib (m + 2) : Int)⟩
      rw [hm]
      unfold ZPhi.mul ZPhi.phi
      have hfib : (fib (m + 2) : Int) = (fib (m + 1) : Int) + (fib m : Int) := by
        simp [fib]
      have hsign1 : (-1 : Int) ^ (m + 2) = -((-1 : Int) ^ (m + 1)) := by
        rw [Int.pow_succ]; omega
      have hsign2 : (-1 : Int) ^ (m + 1) = -((-1 : Int) ^ m) := by
        rw [Int.pow_succ]; omega
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub]
      congr 1 <;> grind

/-- Multiplicativity of the norm on Z[phi] and unit norm N(phi^n) = (-1)^n (Cassini's identity). -/
private theorem ZPhi.norm_mul (x y : ZPhi) :
    ZPhi.norm (ZPhi.mul x y) = ZPhi.norm x * ZPhi.norm y := by
  unfold ZPhi.norm ZPhi.mul; grind

theorem ZPhi.norm_phi_pow (n : Nat) :
    ZPhi.norm (ZPhi.pow ZPhi.phi n) = (-1 : Int) ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change ZPhi.norm (ZPhi.mul (ZPhi.pow ZPhi.phi k) ZPhi.phi) = (-1 : Int) ^ (k + 1)
    rw [ZPhi.norm_mul, ih]
    have hphi : ZPhi.norm ZPhi.phi = -1 := rfl
    rw [hphi, Int.pow_succ]

/-- Theorem 5a (Infinite order of phi in Z[phi]):
    For every integer n >= 1, phi^n != 1 and phi^n != -1 in Z[phi].
    Cryptographic consequence: unlike secp256k1's zeta_3^3 = 1, the real multiplication unit
    phi in O_5 generates an infinite cyclic subgroup of End(J) and gives ZERO finite-automorphism
    Pollard-rho speedup beyond +-1. -/
theorem kummer_phi_infinite_order (n : Nat) (hn : n ≥ 1) :
    ZPhi.pow ZPhi.phi n ≠ ZPhi.one ∧ ZPhi.pow ZPhi.phi n ≠ ZPhi.negOne := by
  have hfib := ZPhi.phi_pow_fib n hn
  have hpos : (fib n : Int) ≥ 1 := by
    have := fib_pos n hn; omega
  have hsign_ne : (-1 : Int) ^ (n - 1) ≠ 0 := by
    induction (n - 1) with
    | zero => decide
    | succ k ih => rw [Int.pow_succ]; omega
  have hb_ne : (ZPhi.pow ZPhi.phi n).b ≠ 0 := by
    rw [hfib]
    exact Int.mul_ne_zero hsign_ne (by omega)
  constructor
  · intro heq; rw [heq] at hb_ne; exact hb_ne rfl
  · intro heq; rw [heq] at hb_ne; exact hb_ne rfl

/-- Theorem 5b (Abstract CommRing version):
    In ANY CommRing R containing a root phi of phi^2 + phi - 1 = 0 that is Z-linearly
    independent from 1 (i.e. phi not in Z), every positive power phi^n equals
    (-1)^n * F_{n-1} + (-1)^(n-1) * F_n * phi and satisfies phi^n != 1 and phi^n != -1. -/
theorem kummer_phi_pow_ring {R : Type} [CommRing R] (phi : R)
    (hphi : phi ^ 2 + phi - 1 = 0) (n : Nat) (hn : n ≥ 1) :
    phi ^ n =
      ic ((-1 : Int) ^ n * (fib (n - 1) : Int)) +
      ic ((-1 : Int) ^ (n - 1) * (fib n : Int)) * phi := by
  cases n with
  | zero => omega
  | succ k =>
    induction k with
    | zero =>
      have hzero : (-1 : Int) ^ (0 + 1) * (fib (0 + 1 - 1) : Int) = 0 := rfl
      have hone : (-1 : Int) ^ (0 + 1 - 1) * (fib (0 + 1) : Int) = 1 := rfl
      rw [hzero, hone, ic_zero, show ic (R := R) 1 = 1 from Ring.intCast_one]
      grind
    | succ m ih =>
      have hm := ih (by omega)
      have hpow : phi ^ (m + 2) = phi ^ (m + 1) * phi := Semiring.pow_succ phi (m + 1)
      have hsub1 : m + 1 - 1 = m := by omega
      have hsub2 : m + 1 + 1 - 1 = m + 1 := by omega
      change phi ^ (m + 2) =
        ic ((-1 : Int) ^ (m + 2) * (fib (m + 1 + 1 - 1) : Int)) +
        ic ((-1 : Int) ^ (m + 1 + 1 - 1) * (fib (m + 2) : Int)) * phi
      rw [hpow, hm, hsub1, hsub2]
      have hfib : (fib (m + 2) : Int) = (fib (m + 1) : Int) + (fib m : Int) := by
        simp [fib]
      have hsign1 : (-1 : Int) ^ (m + 2) = -((-1 : Int) ^ (m + 1)) := by
        rw [Int.pow_succ]; omega
      have hsign2 : (-1 : Int) ^ (m + 1) = -((-1 : Int) ^ m) := by
        rw [Int.pow_succ]; omega
      have ha : (-1 : Int) ^ (m + 2) * (fib (m + 1) : Int) =
                (-1 : Int) ^ m * (fib (m + 1) : Int) := by grind
      have hb : (-1 : Int) ^ (m + 1) * (fib (m + 2) : Int) =
                (-1 : Int) ^ (m + 1) * (fib m : Int) - (-1 : Int) ^ m * (fib (m + 1) : Int) := by grind
      rw [ha, hb, ic_sub]
      grind

theorem kummer_phi_infinite_order_ring {R : Type} [CommRing R] (phi : R)
    (hphi : phi ^ 2 + phi - 1 = 0)
    (hIrr : ∀ c d : Int, ic (R := R) c + ic (R := R) d * phi = 0 → d = 0)
    (n : Nat) (hn : n ≥ 1) :
    phi ^ n ≠ 1 ∧ phi ^ n ≠ -1 := by
  have hpow := kummer_phi_pow_ring phi hphi n hn
  have hpos : (fib n : Int) ≥ 1 := by have := fib_pos n hn; omega
  have hsign_ne : (-1 : Int) ^ (n - 1) ≠ 0 := by
    induction (n - 1) with
    | zero => decide
    | succ k ih => rw [Int.pow_succ]; omega
  have hd_ne : (-1 : Int) ^ (n - 1) * (fib n : Int) ≠ 0 := Int.mul_ne_zero hsign_ne (by omega)
  constructor
  · intro heq
    have h0 : ic (R := R) ((-1 : Int) ^ n * (fib (n - 1) : Int) - 1) +
              ic (R := R) ((-1 : Int) ^ (n - 1) * (fib n : Int)) * phi = 0 := by
      rw [ic_sub, show ic (R := R) 1 = 1 from Ring.intCast_one]
      grind
    exact hd_ne (hIrr _ _ h0)
  · intro heq
    have h0 : ic (R := R) ((-1 : Int) ^ n * (fib (n - 1) : Int) + 1) +
              ic (R := R) ((-1 : Int) ^ (n - 1) * (fib n : Int)) * phi = 0 := by
      rw [ic_add, show ic (R := R) 1 = 1 from Ring.intCast_one]
      grind
    exact hd_ne (hIrr _ _ h0)

end InfiniteOrder

end KummerRM5Endomorphism

-- Verify ZERO custom axioms, ZERO native_decide, and ZERO sorryAx!
#print axioms kummer_M_galois_transpose
#print axioms kummer_M_origin_nonvanishing
#print axioms kummer_M_rank1_on_quartic
#print axioms kummer_M_preserves_quartic_cofactor
#print axioms kummer_M_preserves_quartic
#print axioms ZPhi.phi_pow_fib
#print axioms ZPhi.norm_phi_pow
#print axioms kummer_phi_infinite_order
#print axioms kummer_phi_pow_ring
#print axioms kummer_phi_infinite_order_ring
