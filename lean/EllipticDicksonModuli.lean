/-
  EllipticDicksonModuli.lean
  Standalone, zero-dependency, zero-`sorry`, zero-custom-axiom Lean 4.36 formalization
  of the core algebraic theorems for the n = 5 and n = 7 Elliptic Dickson Moduli project.
-/

section EllipticDicksonModuli

open Lean.Grind

-- ============================================================================
-- PART I: n = 5 FORMAL THEOREMS
-- ============================================================================

section N5

/-- The Dickson-to-hyperelliptic sextic F_6(X; r, s) for n = 5. -/
def F6 {R : Type} [CommRing R] (r s X : R) : R :=
  (r^2 - 4*r + 4*s)*X^6 - 4*(r^2 + r - s)*X^5 + 10*r*s*X^3 - 4*s^2*X + s^2

/-- Quadratic relation coefficients A(X), B(X), C(X) for A*u^2 + B*u + C = 0. -/
def n5_A {R : Type} [CommRing R] (r X : R) : R :=
  X^5 + 5*X^2*r - 5*X*r + r^2 + r

def n5_B {R : Type} [CommRing R] (r s X : R) : R :=
  2*(X^5 + 5*X^4*r - 5*X^3*r + 5*X^2*r^2 - 5*X^2*r + 5*X^2*s
     - 5*X*r^2 + 5*X*r - 5*X*s + r^3 + 2*r*s - r + s)

def n5_C {R : Type} [CommRing R] (r s X : R) : R :=
  -X^5*r^2 + 4*X^5*r - 4*X^5*s + X^5
  + 10*X^4*r^2 - 10*X^4*r + 20*X^4*s
  - 10*X^3*r^2 + 10*X^3*r - 20*X^3*s
  + 5*X^2*r^3 - 10*X^2*r^2 + 10*X^2*r*s + 5*X^2*r - 10*X^2*s
  - 5*X*r^3 + 10*X*r^2 - 10*X*r*s - 5*X*r + 10*X*s
  + r^4 - r^3 + 4*r^2*s - r^2 - 2*r*s + r + 4*s^2 - 2*s

/-- Theorem 5.1a: Exact discriminant of the quadratic relation A(X)*u^2 + B(X)*u + C(X) = 0. -/
theorem n5_birational_discriminant {R : Type} [CommRing R] (r s X : R) :
    (n5_B r s X)^2 - 4 * (n5_A r X) * (n5_C r s X) =
      4 * (X^2 - 3*X + 1)^2 * F6 r s X := by
  unfold n5_A n5_B n5_C F6
  grind

/-- Helper functions for the singular Dickson plane model for n = 5. -/
def n5_m_tilde {R : Type} [CommRing R] (r s u : R) : R :=
  2 * (r*u + r^2 - r + 2*s)

def n5_S2 {R : Type} [CommRing R] (r s u : R) : R :=
  (u + 1)^2 - (r^2 - 4*r + 4*s)

def n5_C1 {R : Type} [CommRing R] (r s u V : R) : R :=
  -V^2 + (u + r + 1)*V + n5_m_tilde r s u

def n5_q4 {R : Type} [CommRing R] (r s u : R) : R :=
  u^4 + 2*u^3 + (-2*r^2 + 14*r - 8*s)*u^2 + (14*r^2 + 4*r + 8*s - 2)*u
  + (r^4 + 2*r^3 + 8*r^2*s + 8*r^2 - 8*r*s - 10*r + 16*s^2 + 16*s - 1)

def n5_F_dickson {R : Type} [CommRing R] (r s u V : R) : R :=
  let m := n5_m_tilde r s u
  V^5 - 5*m*V^3 + 5*m^2*V + (r*u + r^2 - r + 2*s) * n5_q4 r s u

def n5_N0 {R : Type} [CommRing R] (r s X : R) : R :=
  2*r*X^5 - 5*r*X^4 + (r^2 - 4*r + 2*s)*X^3 - (2*r^2 - 8*r + 4*s)*X^2
  - (2*r^2 + 2*r - s)*X + r*s

/-- Theorem 5.1b: Under the birational map (X, Y) -> (u, V) on Y^2 = F6(X),
    the defining rational function relation C1(u, V) = X * S2(u) holds identically. -/
theorem n5_birational_pullback_C1 {R : Type} [CommRing R] (r s X Y u V : R)
    (hY : Y^2 = F6 r s X)
    (hu : 2 * n5_A r X * u = -n5_B r s X + 2 * (X^2 - 3*X + 1) * Y)
    (hV : n5_A r X * V = -(n5_N0 r s X + (2*X^2 - X + r) * Y)) :
    4 * (n5_A r X)^2 * (n5_C1 r s u V - X * n5_S2 r s u) = 0 := by
  have h1 : 4 * (n5_A r X)^2 * (n5_C1 r s u V - X * n5_S2 r s u) =
      -4 * (n5_A r X * V)^2
      + 2 * (2 * n5_A r X * u) * (n5_A r X * V)
      + 4 * (r + 1) * (n5_A r X) * (n5_A r X * V)
      + 4 * r * (n5_A r X) * (2 * n5_A r X * u)
      + 8 * (r^2 - r + 2*s) * (n5_A r X)^2
      - X * ((2 * n5_A r X * u)^2 + 4 * (n5_A r X) * (2 * n5_A r X * u)
             + 4 * (1 - r^2 + 4*r - 4*s) * (n5_A r X)^2) := by
    unfold n5_C1 n5_m_tilde n5_S2
    grind
  rw [h1, hu, hV]
  clear h1 hu hV u V
  unfold n5_A n5_B n5_N0 F6 at *
  grind

/-- Theorem 5.1c: Under the birational map (X, Y) -> (u, V) on Y^2 = F6(X),
    the quadratic relation A(X)*u^2 + B(X)*u + C(X) = 0 holds identically. -/
theorem n5_birational_pullback_quad {R : Type} [CommRing R] (r s X Y u : R)
    (hY : Y^2 = F6 r s X)
    (hu : 2 * n5_A r X * u = -n5_B r s X + 2 * (X^2 - 3*X + 1) * Y) :
    4 * (n5_A r X) * (n5_A r X * u^2 + n5_B r s X * u + n5_C r s X) = 0 := by
  have h1 : 4 * (n5_A r X) * (n5_A r X * u^2 + n5_B r s X * u + n5_C r s X) =
      (2 * n5_A r X * u + n5_B r s X)^2 - ((n5_B r s X)^2 - 4 * n5_A r X * n5_C r s X) := by
    grind
  rw [h1, hu, n5_birational_discriminant]
  clear h1 hu u
  grind

/-- General sparse sextic discriminant for P(X) = a6*X^6 + a5*X^5 + a3*X^3 + a1*X + a0. -/
def disc6_sparse {R : Type} [CommRing R] (a6 a5 a3 a1 a0 : R) : R :=
  -46656*a0^5*a6^5 + 38880*a0^4*a1*a5*a6^4 + 34992*a0^4*a3^2*a6^4
  + 27000*a0^4*a3*a5^3*a6^2 + 3125*a0^4*a5^6 + 540*a0^3*a1^2*a5^2*a6^3
  + 15552*a0^3*a1*a3^2*a5*a6^3 + 2250*a0^3*a1*a3*a5^4*a6 - 8748*a0^3*a3^4*a6^3
  - 1350*a0^3*a3^3*a5^3*a6 + 27000*a0^2*a1^3*a3*a6^4 + 410*a0^2*a1^3*a5^3*a6^2
  + 15417*a0^2*a1^2*a3^2*a5^2*a6^2 + 2000*a0^2*a1^2*a3*a5^5 - 6318*a0^2*a1*a3^4*a5*a6^2
  - 900*a0^2*a1*a3^3*a5^4 + 729*a0^2*a3^6*a6^2 + 108*a0^2*a3^5*a5^3
  + 2250*a0*a1^4*a3*a5*a6^3 + 320*a0*a1^4*a5^4*a6 - 1350*a0*a1^3*a3^3*a6^3
  - 208*a0*a1^3*a3^2*a5^3*a6 + 3125*a1^6*a6^4 + 2000*a1^5*a3*a5^2*a6^2
  + 256*a1^5*a5^5 - 900*a1^4*a3^3*a5*a6^2 - 128*a1^4*a3^2*a5^4
  + 108*a1^3*a3^5*a6^2 + 16*a1^3*a3^4*a5^3

/-- Discriminant Delta_E of the Tate normal form E_{r,s}: Y^2 + (1+r)XY + sY = X^3 + sX^2. -/
def Delta_E_n5 {R : Type} [CommRing R] (r s : R) : R :=
  let b2 := (1 + r)^2 + 4*s
  let b4 := (1 + r)*s
  let b6 := s^2
  let b8 := s^3
  (-b2^2 * b8 - 8 * b4^3 - 27 * b6^2 + 9 * b2 * b4 * b6)

/-- Theorem 5.2: Exact discriminant factorization of F_6(X; r, s). -/
theorem n5_F6_discriminant {R : Type} [CommRing R] (r s : R) :
    disc6_sparse (r^2 - 4*r + 4*s) (-4*(r^2 + r - s)) (10*r*s) (-4*s^2) (s^2) =
      2^12 * 5^5 * s^2 * (r - s)^4 * (Delta_E_n5 r s)^2 := by
  unfold disc6_sparse Delta_E_n5
  grind

private theorem inv_step_delta' {K : Type} [Field K] (r s delta alpha mu r' s' : K)
    (hdelta_def : delta = r^2 - 4*r + 4*s)
    (hs_ne : s ≠ 0)
    (hmu_def : mu * s * (s - r) = delta * alpha^3 - r*s)
    (hr'_def : r' = mu * r)
    (hs'_def : s' * s = mu * delta * alpha^3) :
    r'^2 - 4*r' + 4*s' = mu^2 * delta := by
  have h1 : s * (r'^2 - 4*r' + 4*s' - mu^2 * delta) =
      mu * (mu * s * (r^2 - delta) - 4*r*s + 4*delta*alpha^3) := by
    clear hdelta_def hs_ne hmu_def
    grind
  have h2 : r^2 - delta = -4 * (s - r) := by
    clear hs_ne hmu_def hr'_def hs'_def h1
    grind
  have h3 : s * (r'^2 - 4*r' + 4*s' - mu^2 * delta) = 0 := by
    rw [h1, h2]
    clear hdelta_def hs_ne hr'_def hs'_def h1 h2
    grind
  clear hdelta_def hmu_def hr'_def hs'_def h1 h2
  grind

private theorem inv_step_num_alpha' {K : Type} [Field K] (r s delta alpha mu r' s' : K)
    (hs_ne : s ≠ 0)
    (halpha_def : alpha * delta = r^2 + r - s)
    (hmu_def : mu * s * (s - r) = delta * alpha^3 - r*s)
    (hr'_def : r' = mu * r)
    (hs'_def : s' * s = mu * delta * alpha^3) :
    r'^2 + r' - s' = alpha * (mu^2 * delta) := by
  have h1 : s * (r'^2 + r' - s' - alpha * (mu^2 * delta)) =
      mu * (mu * s * (r^2 - alpha * delta) - (delta * alpha^3 - r*s)) := by
    clear hs_ne halpha_def hmu_def
    grind
  have h2 : r^2 - alpha * delta = s - r := by
    clear hs_ne hmu_def hr'_def hs'_def h1
    grind
  have h3 : s * (r'^2 + r' - s' - alpha * (mu^2 * delta)) = 0 := by
    rw [h1, h2]
    clear hs_ne halpha_def hr'_def hs'_def h1 h2
    grind
  clear halpha_def hmu_def hr'_def hs'_def h1 h2
  grind

private theorem inv_step_sr' {K : Type} [Field K] (r s delta alpha mu r' s' : K)
    (hs_ne : s ≠ 0)
    (hmu_def : mu * s * (s - r) = delta * alpha^3 - r*s)
    (hr'_def : r' = mu * r)
    (hs'_def : s' * s = mu * delta * alpha^3) :
    s' - r' = mu^2 * (s - r) := by
  have h1 : s * (s' - r') = mu * (delta * alpha^3 - r * s) := by
    clear hs_ne hmu_def
    grind
  have h2 : s * (s' - r') = s * (mu^2 * (s - r)) := by
    rw [h1, ← hmu_def]
    clear hs_ne hmu_def hr'_def hs'_def h1
    grind
  clear hmu_def hr'_def hs'_def h1
  grind

private theorem inv_step_mu'_num {K : Type} [Field K] (r s delta alpha mu r' s' : K)
    (hs_ne : s ≠ 0)
    (hr'_def : r' = mu * r)
    (hs'_def : s' * s = mu * delta * alpha^3) :
    (mu^2 * delta) * alpha^3 - r' * s' = mu * s' * (s - r) := by
  have h1 : s * ((mu^2 * delta) * alpha^3 - r' * s' - mu * s' * (s - r)) = 0 := by
    clear hs_ne
    grind
  clear hr'_def hs'_def
  grind

private theorem div_eq_of_eq_mul {K : Type} [Field K] (a b c : K) (hc : c ≠ 0) (h : a = b * c) :
    a / c = b := by
  grind

private theorem mul_div_eq_one {K : Type} [Field K] (mu s' sr : K)
    (hmu : mu ≠ 0) (hs' : s' ≠ 0) (hsr : sr ≠ 0) :
    mu * ((mu * s' * sr) / (s' * (mu^2 * sr))) = 1 := by
  grind

private theorem field_mul_ne_zero {K : Type} [Field K] (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b ≠ 0 := by
  grind

private theorem field_cancel_left {K : Type} [Field K] (a b c : K) (ha : a ≠ 0) (h : a * b = a * c) :
    b = c := by
  grind

/-- Theorem 5.3a: Exact moduli involution tau_mod^2 = id on (r, s). -/
theorem n5_moduli_involution {K : Type} [Field K] (r s delta alpha mu r' s' : K)
    (hdelta_def : delta = r^2 - 4*r + 4*s)
    (hdelta_ne : delta ≠ 0)
    (hs_ne : s ≠ 0)
    (hsr_ne : s - r ≠ 0)
    (halpha_ne : alpha ≠ 0)
    (halpha_def : alpha * delta = r^2 + r - s)
    (hmu_ne : mu ≠ 0)
    (hmu_def : mu * s * (s - r) = delta * alpha^3 - r*s)
    (hr'_def : r' = mu * r)
    (hs'_def : s' * s = mu * delta * alpha^3) :
    let delta' := r'^2 - 4*r' + 4*s'
    let alpha' := (r'^2 + r' - s') / delta'
    let mu' := (delta' * alpha'^3 - r'*s') / (s' * (s' - r'))
    delta' = mu^2 * delta ∧ alpha' = alpha ∧ mu * mu' = 1 ∧
      mu' * r' = r ∧ mu' * delta' * alpha'^3 / s' = s := by
  intro delta' alpha' mu'
  have h_delta' : delta' = mu^2 * delta :=
    inv_step_delta' r s delta alpha mu r' s' hdelta_def hs_ne hmu_def hr'_def hs'_def
  have h_delta'_ne : delta' ≠ 0 := by
    rw [h_delta']; exact field_mul_ne_zero (mu^2) delta (by clear hdelta_def hdelta_ne hs_ne hsr_ne halpha_ne halpha_def hmu_def hr'_def hs'_def h_delta'; grind) hdelta_ne
  have h_num_alpha' : r'^2 + r' - s' = alpha * delta' := by
    rw [h_delta']; exact inv_step_num_alpha' r s delta alpha mu r' s' hs_ne halpha_def hmu_def hr'_def hs'_def
  have h_alpha' : alpha' = alpha :=
    div_eq_of_eq_mul (r'^2 + r' - s') alpha delta' h_delta'_ne h_num_alpha'
  have h_s'_ne : s' ≠ 0 := by
    clear hdelta_def hsr_ne halpha_def hmu_def hr'_def h_delta' h_delta'_ne h_num_alpha' h_alpha'
    grind
  have h_sr' : s' - r' = mu^2 * (s - r) :=
    inv_step_sr' r s delta alpha mu r' s' hs_ne hmu_def hr'_def hs'_def
  have h_num_mu' : delta' * alpha'^3 - r' * s' = mu * s' * (s - r) := by
    rw [h_delta', h_alpha']
    exact inv_step_mu'_num r s delta alpha mu r' s' hs_ne hr'_def hs'_def
  have h_mumu' : mu * mu' = 1 := by
    dsimp only [mu']
    rw [h_num_mu', h_sr']
    exact mul_div_eq_one mu s' (s - r) hmu_ne h_s'_ne hsr_ne
  refine ⟨h_delta', h_alpha', h_mumu', ?_, ?_⟩
  · rw [hr'_def]
    clear hdelta_def hdelta_ne hs_ne hsr_ne halpha_ne halpha_def hmu_ne hmu_def hr'_def hs'_def h_delta' h_delta'_ne h_num_alpha' h_alpha' h_s'_ne h_sr' h_num_mu'
    grind
  · rw [h_delta', h_alpha']
    clear hdelta_def hdelta_ne hs_ne hsr_ne halpha_ne halpha_def hmu_ne hmu_def hr'_def h_delta' h_delta'_ne h_num_alpha' h_alpha' h_sr' h_num_mu'
    grind

private theorem twist_cleared_id {K : Type} [Field K] (r s delta alpha mu r' s' X : K)
    (hdelta_def : delta = r^2 - 4*r + 4*s)
    (halpha_def : alpha * delta = r^2 + r - s)
    (h_delta' : r'^2 - 4*r' + 4*s' = mu^2 * delta)
    (h_num' : r'^2 + r' - s' = alpha * (mu^2 * delta))
    (hr'_def : r' = mu * r)
    (hs'_def : s' * s = mu * delta * alpha^3)
    (hX_ne : X ≠ 0) :
    s^2 * X^6 * F6 r' s' (alpha / X) = mu^2 * delta * alpha^6 * F6 r s X := by
  have hX6 : X^6 * (alpha / X)^6 = alpha^6 := by clear hdelta_def halpha_def h_delta' h_num' hr'_def hs'_def; grind
  have hX5 : X^6 * (alpha / X)^5 = alpha^5 * X := by clear hdelta_def halpha_def h_delta' h_num' hr'_def hs'_def hX6; grind
  have hX3 : X^6 * (alpha / X)^3 = alpha^3 * X^3 := by clear hdelta_def halpha_def h_delta' h_num' hr'_def hs'_def hX6 hX5; grind
  have hX1 : X^6 * (alpha / X) = alpha * X^5 := by clear hdelta_def halpha_def h_delta' h_num' hr'_def hs'_def hX6 hX5 hX3; grind
  have hs'2 : s^2 * s'^2 = mu^2 * delta^2 * alpha^6 := by
    clear hdelta_def halpha_def h_delta' h_num' hr'_def hX_ne hX6 hX5 hX3 hX1; grind
  have hrs' : s * (r' * s') = mu^2 * r * delta * alpha^3 := by
    clear hdelta_def halpha_def h_delta' h_num' hX_ne hX6 hX5 hX3 hX1 hs'2; grind
  unfold F6
  rw [h_delta', h_num', ← hdelta_def, ← halpha_def]
  clear hdelta_def halpha_def h_delta' h_num' hr'_def hs'_def hX_ne
  -- Replace all X^6*(alpha/X)^k and s^2*s'^2 and s*(r'*s') directly!
  have hstep : s^2 * X^6 * (mu^2 * delta * (alpha / X)^6 - 4 * (alpha * (mu^2 * delta)) * (alpha / X)^5
        + 10 * r' * s' * (alpha / X)^3 - 4 * s'^2 * (alpha / X) + s'^2) =
      s^2 * (mu^2 * delta) * (X^6 * (alpha / X)^6)
      - 4 * s^2 * (alpha * (mu^2 * delta)) * (X^6 * (alpha / X)^5)
      + 10 * s * (s * (r' * s')) * (X^6 * (alpha / X)^3)
      - 4 * (s^2 * s'^2) * (X^6 * (alpha / X))
      + (s^2 * s'^2) * X^6 := by
    clear hX6 hX5 hX3 hX1 hs'2 hrs'
    grind
  rw [hstep, hX6, hX5, hX3, hX1, hs'2, hrs']
  clear hstep hX6 hX5 hX3 hX1 hs'2 hrs'
  grind

/-- Theorem 5.3b: Exact twist-isomorphism F_6(alpha/X; r', s') = (mu^2 * delta * alpha^6 / s^2) * X^{-6} * F_6(X; r, s). -/
theorem n5_moduli_twist_isomorphism {K : Type} [Field K] (r s delta alpha mu r' s' X : K)
    (hdelta_def : delta = r^2 - 4*r + 4*s)
    (hs_ne : s ≠ 0)
    (halpha_def : alpha * delta = r^2 + r - s)
    (hmu_def : mu * s * (s - r) = delta * alpha^3 - r*s)
    (hr'_def : r' = mu * r)
    (hs'_def : s' * s = mu * delta * alpha^3)
    (hX_ne : X ≠ 0) :
    F6 r' s' (alpha / X) = (mu^2 * delta * alpha^6 / s^2) * F6 r s X / X^6 := by
  have h_delta' : r'^2 - 4*r' + 4*s' = mu^2 * delta :=
    inv_step_delta' r s delta alpha mu r' s' hdelta_def hs_ne hmu_def hr'_def hs'_def
  have h_num' : r'^2 + r' - s' = alpha * (mu^2 * delta) :=
    inv_step_num_alpha' r s delta alpha mu r' s' hs_ne halpha_def hmu_def hr'_def hs'_def
  have h_cleared := twist_cleared_id r s delta alpha mu r' s' X
    hdelta_def halpha_def h_delta' h_num' hr'_def hs'_def hX_ne
  clear hdelta_def halpha_def hmu_def hr'_def hs'_def h_delta' h_num'
  grind

/-- Theorem 5.4: Tautz-Top-Verberkmoes boundary theorem at delta = 0 (s = r - r^2/4). -/
def D5 {R : Type} [CommRing R] (X a : R) : R :=
  X^5 - 5*a*X^3 + 5*a^2*X

theorem n5_ttv_boundary_ring {R : Type} [CommRing R] (r s a X : R)
    (hdelta : 4*s = 4*r - r^2)
    (ha : 5*r*a = 2*s) :
    F6 r s X = -5 * r^2 * D5 X a + s^2 := by
  unfold F6 D5
  grind

theorem n5_ttv_boundary_field {K : Type} [Field K] (r X : K)
    (hr : r ≠ 0) (h4 : (4 : K) ≠ 0) (h5 : (5 : K) ≠ 0) :
    let s := r - r^2 / 4
    F6 r s X = -5 * r^2 * D5 X (2*s / (5*r)) + s^2 := by
  intro s
  unfold F6 D5
  grind

/-- Theorem 5.5: Real multiplication (RM) quadratic factorization of D_5(T, m) - D_5(v, m)
    over Z[phi]/(phi^2 + phi - 1). -/
theorem n5_rm_quadratic_factorization {R : Type} [CommRing R] (T v m phi : R)
    (hphi : phi^2 + phi - 1 = 0) :
    D5 T m - D5 v m =
      (T - v) * (T^2 - phi*T*v + v^2 - (3 + phi)*m)
              * (T^2 + (1 + phi)*T*v + v^2 - (2 - phi)*m) := by
  unfold D5
  grind

end N5

-- ============================================================================
-- PART II: n = 7 FORMAL THEOREMS
-- ============================================================================

section N7

/-- The universal n = 7 canonical plane quartic Q_{E,T}(Z1, Z2, Z3) parameterized by
    (p2, p3, p4h, p5, fp) where p4 = p2 * p4h. -/
def Q_n7 {R : Type} [CommRing R] (p2 p3 p4h p5 fp Z1 Z2 Z3 : R) : R :=
  let p4 := p2 * p4h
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

/-- Theorem 7.0: Exact Weierstrass equation of E in terms of p2 = x - xT and
    p3_tilde = 2*yT*(y + yT) + f'(xT)*(x - xT). -/
theorem n7_weierstrass_p2_p3_equation {R : Type} [CommRing R]
    (a2 a4 a6 x y xT yT : R)
    (hT : yT^2 = xT^3 + a2*xT^2 + a4*xT + a6) :
    let f  := x^3 + a2*x^2 + a4*x + a6
    let fp := 3*xT^2 + 2*a2*xT + a4
    let A2 := a2 + 3*xT
    let psi2 := 2*yT
    let psi3 := 4*A2*yT^2 - fp^2
    let p2_fn := x - xT
    let p3_fn := 2*yT*(y + yT) + fp*(x - xT)
    p3_fn^2 - 2*fp*p2_fn*p3_fn - psi2^2*p3_fn - psi2^2*p2_fn^3 - psi3*p2_fn^2 =
      4 * yT^2 * (y^2 - f) := by
  grind

/-- The 7 coefficients C_{-3}, C_{-2}, C_{-1}, C_0, C_1, C_2, C_3 in the direct
    basis decomposition of m^14 * Q_{E,T}(Z1, Z2, Z3) on C: w1*w2 = m, w1^7 = G1, w2^7 = G2. -/
def n7_comp_m3 {R : Type} [CommRing R] (p2s p3s p4hs _p5s fps p2 p3 q1 q2 q3 m G1 G2 : R) : R :=
  2*G1^2*fps*p2s^2*p4hs*q2*q3^3 - G1^2*p2s^2*p3s^2*q2*q3^3 + 3*G1*m^6*p2s^2*q1^2*q3
  + 2*G1*m^6*p3s*q1*q2^2 - 4*G1*m^5*p2*p2s^2*p3s*q1*q2*q3 - 4*G1*m^5*p2*p3s^2*q2^3
  + G1*m^5*p2s^4*q3^2 + 6*G1*m^4*p2s^2*p3*p4hs*q1*q3^2 + 2*G1*m^4*p3*p3s*p4hs*q2^2*q3
  - G2*m^4*p2^2*p3^2*p3s*p4hs - 2*G2*m^4*p2s^2*p3^3*p4hs + 3*m^9*p2^2*p4hs*q2
  + 2*m^8*p2^3*p2s^2*p4hs*q3 + 4*m^8*p2*p3*p3s^2*q3 - 2*m^8*p3^2*p3s^2*q1*q2

def n7_comp_m2 {R : Type} [CommRing R] (p2s p3s p4hs p5s fps p2 p3 q1 q2 q3 m G1 G2 : R) : R :=
  G1^2*p5s*q3^4 - 6*G1*fps*m^4*p2s^2*p3*p4hs*q2*q3^2 + G1*m^6*p4hs*q2^3
  + 6*G1*m^5*p2*p2s^2*p4hs*q2^2*q3 + 2*G1*m^5*p2*p3s^2*q1*q3^2 + 3*G1*m^4*p2s^2*p3*p3s^2*q2*q3^2
  - 2*G2*m^5*p2^3*p2s^2*p3*p4hs - 2*G2*m^5*p2*p3^2*p3s^2 - m^10*p2^2*p3s*q1^2
  + 2*m^10*p2*p3s*q2 - 3*m^10*p2s^2*p3*q1^2 - 2*m^9*p2^2*p2s^2*p3s*q3
  + 4*m^9*p2*p2s^2*p3*p3s*q1*q2 - 2*m^9*p2s^4*p3*q3 - 6*m^8*p2s^2*p3^2*p4hs*q1*q3
  - m^8*p3^2*p3s*p4hs*q2^2

def n7_comp_m1 {R : Type} [CommRing R] (p2s p3s p4hs p5s fps p2 p3 q1 q2 q3 m G1 G2 : R) : R :=
  -G1*m^7*p2s^2*q1^3*q3 - G1*m^7*p3s*q1^2*q2^2 - 2*G1*m^6*p2s^4*q1*q3^2
  - 2*G1*m^6*p2s^2*p3s*q2^2*q3 + 2*G1*m^5*p2*p3s*p4hs*q2*q3^2 - 4*G1*m^4*p3*p5s*q3^3
  + G2*m^6*p2^4*p3s^2 + 2*G2*m^6*p2^2*p2s^2*p3*p3s + G2*m^6*p2s^4*p3^2
  + 2*G2*m^5*p2s^2*p3^3*p4hs*q1 + 6*fps*m^8*p2s^2*p3^2*p4hs*q2*q3 - 3*m^10*p2^2*p4hs*q1*q2
  - 6*m^9*p2*p2s^2*p3*p4hs*q2^2 - 4*m^9*p2*p3*p3s^2*q1*q3 - 3*m^8*p2s^2*p3^2*p3s^2*q2*q3

def n7_comp_0 {R : Type} [CommRing R] (p2s p3s p4hs p5s fps p2 p3 q1 q2 q3 m G1 G2 : R) : R :=
  -2*G1*fps*m^5*p2*p2s^2*p4hs*q3^3 - G1*m^7*p4hs*q1*q2^3 + 2*G1*m^6*p3s^2*q2*q3^2
  + G1*m^5*p2*p2s^2*p3s^2*q3^3 - 2*G2*fps*m^5*p2s^2*p3^3*p4hs*q2 - G2*m^7*p2^3*p4hs
  + 2*G2*m^6*p2*p3^2*p3s^2*q1 + G2*m^5*p2s^2*p3^3*p3s^2*q2 - 4*m^11*p2*p3s*q1*q2
  + m^11*p2s^2*p3*q1^3 + m^11*p2s^2*q3 + 2*m^10*p2^2*p2s^2*p3s*q1*q3
  + 6*m^10*p2^2*p3s^2*q2^2 + 4*m^10*p2s^4*p3*q1*q3 + 2*m^10*p2s^2*p3*p3s*q2^2
  - 4*m^9*p2*p3*p3s*p4hs*q2*q3 + 6*m^8*p3^2*p5s*q3^2

def n7_comp_p1 {R : Type} [CommRing R] (p2s p3s p4hs p5s fps p2 p3 q1 q2 q3 m G1 G2 : R) : R :=
  G1*m^6*p2s^4*q1^2*q3^2 + 2*G1*m^6*p2s^2*p3s*q1*q2^2*q3 + G1*m^6*p3s^2*q2^4
  + 2*G1*m^5*p2s^2*p4hs*q3^3 - G2*m^7*p2^2*p3s - G2*m^7*p2s^2*p3
  - 2*G2*m^6*p2^2*p2s^2*p3*p3s*q1 - 2*G2*m^6*p2s^4*p3^2*q1 + 2*G2*m^5*p2*p3^2*p3s*p4hs*q2
  - 4*G2*m^4*p3^3*p5s*q3 + 6*fps*m^8*p2*p2s^2*p3*p4hs*q3^2 - 3*m^10*p2*p4hs*q2^2
  - 6*m^9*p2^2*p2s^2*p4hs*q2*q3 - 4*m^9*p3*p3s^2*q2*q3 - 3*m^8*p2*p2s^2*p3*p3s^2*q3^2

def n7_comp_p2 {R : Type} [CommRing R] (p2s p3s p4hs p5s fps p2 p3 q1 q2 q3 m G1 G2 : R) : R :=
  -2*G1*m^5*p2s^2*p4hs*q2^3*q3 - 2*G1*m^5*p3s^2*q1*q2*q3^2 + G2^2*p3^4*p5s
  - 6*G2*fps*m^4*p2*p2s^2*p3^2*p4hs*q3 + G2*m^6*p2^3*p4hs*q1 + 6*G2*m^5*p2^2*p2s^2*p3*p4hs*q2
  + 2*G2*m^5*p3^2*p3s^2*q2 + 3*G2*m^4*p2*p2s^2*p3^2*p3s^2*q3 + 2*m^10*p2*p3s*q1^2*q2
  - 3*m^10*p2s^2*q1*q3 - m^10*p3s*q2^2 + 4*m^9*p2*p2s^2*p3s*q2*q3
  - 2*m^9*p2s^4*p3*q1^2*q3 - 2*m^9*p2s^2*p3*p3s*q1*q2^2 - m^8*p2^2*p3s*p4hs*q3^2
  - 6*m^8*p2s^2*p3*p4hs*q3^2

def n7_comp_p3 {R : Type} [CommRing R] (p2s p3s p4hs _p5s fps p2 p3 q1 q2 q3 m G1 G2 : R) : R :=
  -2*G1*m^4*p2s^2*p4hs*q1*q3^3 - G1*m^4*p3s*p4hs*q2^2*q3^2 + 2*G2^2*fps*p2*p2s^2*p3^3*p4hs
  - G2^2*p2*p2s^2*p3^3*p3s^2 + 2*G2*m^6*p2^2*p3s*q1 + 3*G2*m^6*p2s^2*p3*q1
  - 4*G2*m^5*p2^3*p3s^2*q2 - 4*G2*m^5*p2*p2s^2*p3*p3s*q2 + G2*m^5*p2s^4*p3^2*q1^2
  + 2*G2*m^4*p2^2*p3*p3s*p4hs*q3 + 6*G2*m^4*p2s^2*p3^2*p4hs*q3 + 3*m^9*p2*p4hs*q1*q2^2
  - 2*m^8*p2*p3s^2*q3^2 + 2*m^8*p2s^2*p3*p4hs*q2^3 + 4*m^8*p3*p3s^2*q1*q2*q3

/-- Theorem 7.1a: Universal direct algebraic decomposition of Q_{E,T}(Z1, Z2, Z3) on the
    cyclic 7-cover C: w1*w2 = m, w1^7 = G1, w2^7 = G2 in the 7-basis
    {1, w1, w1^2, w1^3, w2, w2^2, w2^3}, completely bypassing tau(u) and Dickson polynomials! -/
theorem n7_quartic_w_basis_decomposition {R : Type} [CommRing R]
    (p2s p3s p4hs p5s fps p2 p3 q1 q2 q3 m G1 G2 w1 w2 Z1 Z2 Z3 : R)
    (hm : w1 * w2 = m)
    (hw1 : w1^7 = G1)
    (hw2 : w2^7 = G2)
    (hZ1 : m * Z1 = w2 - q1 * w1)
    (hZ2 : m^2 * Z2 = p2 * w2^2 - q2 * w1^2)
    (hZ3 : m^3 * Z3 = p3 * w2^3 - q3 * w1^3) :
    m^14 * Q_n7 p2s p3s p4hs p5s fps Z1 Z2 Z3 =
      n7_comp_0  p2s p3s p4hs p5s fps p2 p3 q1 q2 q3 m G1 G2
    + n7_comp_p1 p2s p3s p4hs p5s fps p2 p3 q1 q2 q3 m G1 G2 * w1
    + n7_comp_p2 p2s p3s p4hs p5s fps p2 p3 q1 q2 q3 m G1 G2 * w1^2
    + n7_comp_p3 p2s p3s p4hs p5s fps p2 p3 q1 q2 q3 m G1 G2 * w1^3
    + n7_comp_m1 p2s p3s p4hs p5s fps p2 p3 q1 q2 q3 m G1 G2 * w2
    + n7_comp_m2 p2s p3s p4hs p5s fps p2 p3 q1 q2 q3 m G1 G2 * w2^2
    + n7_comp_m3 p2s p3s p4hs p5s fps p2 p3 q1 q2 q3 m G1 G2 * w2^3 := by
  have hclear : m^14 * Q_n7 p2s p3s p4hs p5s fps Z1 Z2 Z3 =
      let p4s := p2s * p4hs
      (- p2s^2 * m^8 * (m * Z1)^3 * (m^3 * Z3)
       + p2s^4 * m^6 * (m * Z1)^2 * (m^3 * Z3)^2
       - 2 * p2s * p4s * m^4 * (m * Z1) * (m^3 * Z3)^3
       + p5s * m^2 * (m^3 * Z3)^4
       - p3s * m^8 * (m * Z1)^2 * (m^2 * Z2)^2
       - p4hs * m^7 * (m * Z1) * (m^2 * Z2)^3
       + p3s^2 * m^6 * (m^2 * Z2)^4
       + 2 * p2s^2 * p3s * m^6 * (m * Z1) * (m^2 * Z2)^2 * (m^3 * Z3)
       - 2 * p3s^2 * m^5 * (m * Z1) * (m^2 * Z2) * (m^3 * Z3)^2
       - 2 * p2s * p4s * m^5 * (m^2 * Z2)^3 * (m^3 * Z3)
       - p3s * p4hs * m^4 * (m^2 * Z2)^2 * (m^3 * Z3)^2
       + (-p2s^2 * p3s^2 + 2 * p2s * p4s * fps) * m^3 * (m^2 * Z2) * (m^3 * Z3)^3) := by
    unfold Q_n7
    grind only
  rw [hclear, hZ1, hZ2, hZ3, ← hm, ← hw1, ← hw2]
  clear hclear hZ1 hZ2 hZ3 hm hw1 hw2 Z1 Z2 Z3 m G1 G2
  unfold n7_comp_0 n7_comp_p1 n7_comp_p2 n7_comp_p3 n7_comp_m1 n7_comp_m2 n7_comp_m3
  grind only

-- Concrete smooth elliptic curve E: y^2 = x^3 - x^2 + 1, T = (0, 1) helpers (note variable order (y x) so y^2 reduces directly!).
section ConcreteN7

def cE_D {R : Type} [CommRing R] (x : R) : R := 9*x - 28
def cE_xpD2 {R : Type} [CommRing R] (y x : R) : R := 252*x^2 + 280*x - 750*y + 162
def cE_ypD3 {R : Type} [CommRing R] (y x : R) : R :=
  -3375*x^3 - 24750*x^2 + 16632*x*y + 21000*x + 10756*y - 13500
def cE_mD {R : Type} [CommRing R] (y x : R) : R := 304*x - 168*y - 168
def cE_G1 {R : Type} [CommRing R] (y x : R) : R :=
  4096*x^3 - 3584*x^2*y - 6656*x^2 - 2048*x*y - 2048*x + 6144*y + 6144
def cE_G2 {R : Type} [CommRing R] (y x : R) : R :=
  1053894094848*x^7 + 54824000974848*x^6 - 12144874807296*x^5*y
  + 34487807864832*x^5 - 115634520981504*x^4*y - 266330109898752*x^4
  + 167569267138560*x^3*y + 520728764112896*x^3 - 156652521734144*x^2*y
  - 424628621246464*x^2 + 19373775192064*x*y + 216698502053888*x
  - 19672689770496*y - 19672689770496

private theorem cE_Vp_on_E {R : Type} [CommRing R] (y x : R) (hE : y^2 = x^3 - x^2 + 1) :
    (cE_ypD3 y x)^2 = (cE_xpD2 y x)^3 - (cE_xpD2 y x)^2 * (cE_D x)^2 + (cE_D x)^6 := by
  unfold cE_D cE_xpD2 cE_ypD3; grind

private theorem cE_norm_eq {R : Type} [CommRing R] (y x : R) (hE : y^2 = x^3 - x^2 + 1) :
    cE_G1 y x * cE_G2 y x = (cE_mD y x)^7 := by
  unfold cE_G1 cE_G2 cE_mD; grind

private theorem cE_hc0 {R : Type} [CommRing R] (y x : R) (hE : y^2 = x^3 - x^2 + 1) :
    n7_comp_0 2 (-4) (-16) (-192) 0 x (2*(y+1)) (cE_D x) (cE_xpD2 y x)
      (2*(cE_ypD3 y x + (cE_D x)^3)) (cE_mD y x) (cE_G1 y x) (cE_G2 y x) = 0 := by
  unfold n7_comp_0 cE_D cE_xpD2 cE_ypD3 cE_mD cE_G1 cE_G2; grind

private theorem cE_hcp1 {R : Type} [CommRing R] (y x : R) (hE : y^2 = x^3 - x^2 + 1) :
    n7_comp_p1 2 (-4) (-16) (-192) 0 x (2*(y+1)) (cE_D x) (cE_xpD2 y x)
      (2*(cE_ypD3 y x + (cE_D x)^3)) (cE_mD y x) (cE_G1 y x) (cE_G2 y x) = 0 := by
  unfold n7_comp_p1 cE_D cE_xpD2 cE_ypD3 cE_mD cE_G1 cE_G2; grind

private theorem cE_hcp2 {R : Type} [CommRing R] (y x : R) (hE : y^2 = x^3 - x^2 + 1) :
    n7_comp_p2 2 (-4) (-16) (-192) 0 x (2*(y+1)) (cE_D x) (cE_xpD2 y x)
      (2*(cE_ypD3 y x + (cE_D x)^3)) (cE_mD y x) (cE_G1 y x) (cE_G2 y x) = 0 := by
  unfold n7_comp_p2 cE_D cE_xpD2 cE_ypD3 cE_mD cE_G1 cE_G2; grind

private theorem cE_hcp3 {R : Type} [CommRing R] (y x : R) (hE : y^2 = x^3 - x^2 + 1) :
    n7_comp_p3 2 (-4) (-16) (-192) 0 x (2*(y+1)) (cE_D x) (cE_xpD2 y x)
      (2*(cE_ypD3 y x + (cE_D x)^3)) (cE_mD y x) (cE_G1 y x) (cE_G2 y x) = 0 := by
  unfold n7_comp_p3 cE_D cE_xpD2 cE_ypD3 cE_mD cE_G1 cE_G2; grind

private theorem cE_hcm1 {R : Type} [CommRing R] (y x : R) (hE : y^2 = x^3 - x^2 + 1) :
    n7_comp_m1 2 (-4) (-16) (-192) 0 x (2*(y+1)) (cE_D x) (cE_xpD2 y x)
      (2*(cE_ypD3 y x + (cE_D x)^3)) (cE_mD y x) (cE_G1 y x) (cE_G2 y x) = 0 := by
  unfold n7_comp_m1 cE_D cE_xpD2 cE_ypD3 cE_mD cE_G1 cE_G2; grind

private theorem cE_hcm2 {R : Type} [CommRing R] (y x : R) (hE : y^2 = x^3 - x^2 + 1) :
    n7_comp_m2 2 (-4) (-16) (-192) 0 x (2*(y+1)) (cE_D x) (cE_xpD2 y x)
      (2*(cE_ypD3 y x + (cE_D x)^3)) (cE_mD y x) (cE_G1 y x) (cE_G2 y x) = 0 := by
  unfold n7_comp_m2 cE_D cE_xpD2 cE_ypD3 cE_mD cE_G1 cE_G2; grind

private theorem cE_hcm3 {R : Type} [CommRing R] (y x : R) (hE : y^2 = x^3 - x^2 + 1) :
    n7_comp_m3 2 (-4) (-16) (-192) 0 x (2*(y+1)) (cE_D x) (cE_xpD2 y x)
      (2*(cE_ypD3 y x + (cE_D x)^3)) (cE_mD y x) (cE_G1 y x) (cE_G2 y x) = 0 := by
  unfold n7_comp_m3 cE_D cE_xpD2 cE_ypD3 cE_mD cE_G1 cE_G2; grind

/-- Theorem 7.1b: Direct end-to-end algebraic proof of Q_{E,T}(Z1, Z2, Z3) = 0 on the cyclic 7-cover
    C: w1^7 = c*G_T(V), w2 = m(V)/w1 for E: y^2 = x^3 - x^2 + 1, T = (0, 1) over ANY CommRing R! -/
theorem n7_canonical_quartic_on_C_concrete {R : Type} [CommRing R] (y x w1 w2s Z1 Z2 Z3 : R)
    (hE : y^2 = x^3 - x^2 + 1)
    (hm : w1 * w2s = cE_mD y x)
    (hw1 : w1^7 = cE_G1 y x)
    (hw2 : w2s^7 = cE_G2 y x)
    (hZ1 : cE_mD y x * Z1 = w2s - cE_D x * w1)
    (hZ2 : (cE_mD y x)^2 * Z2 = x * w2s^2 - cE_xpD2 y x * w1^2)
    (hZ3 : (cE_mD y x)^3 * Z3 = 2*(y + 1) * w2s^3 - 2*(cE_ypD3 y x + (cE_D x)^3) * w1^3) :
    ((cE_ypD3 y x)^2 = (cE_xpD2 y x)^3 - (cE_xpD2 y x)^2 * (cE_D x)^2 + (cE_D x)^6) ∧
    (cE_G1 y x * cE_G2 y x = (cE_mD y x)^7) ∧
    ((cE_mD y x)^14 * Q_n7 2 (-4) (-16) (-192) 0 Z1 Z2 Z3 = 0) := by
  refine ⟨cE_Vp_on_E y x hE, cE_norm_eq y x hE, ?_⟩
  rw [n7_quartic_w_basis_decomposition 2 (-4) (-16) (-192) 0 x (2*(y+1)) (cE_D x) (cE_xpD2 y x)
        (2*(cE_ypD3 y x + (cE_D x)^3)) (cE_mD y x) (cE_G1 y x) (cE_G2 y x)
        w1 w2s Z1 Z2 Z3 hm hw1 hw2 hZ1 hZ2 hZ3]
  rw [cE_hc0 y x hE, cE_hcp1 y x hE, cE_hcp2 y x hE, cE_hcp3 y x hE,
      cE_hcm1 y x hE, cE_hcm2 y x hE, cE_hcm3 y x hE]
  grind only

end ConcreteN7

/-- Theorem 7.2: Along the universal Tate 7-torsion family E_d (where psi_7(T) = 0),
    the canonical quartic Q_{E_d, T}(Z1, Z2, Z3) factors explicitly into two conics! -/
theorem n7_tate_7torsion_conic_factorization {R : Type} [CommRing R] (d Z1 Z2 Z3 : R) :
    let c := d^2 - d
    let b := d^3 - d^2
    let yT := 4*b
    let a2 := (1 - c)^2 - 4*b
    let a4 := -8*b*(1 - c)
    let p2 := 2*yT
    let p3 := 4*a2*yT^2 - a4^2
    let p4h := 2*(a4*p3 - 8*yT^4)
    let p4 := p2 * p4h
    let p5 := p4 * p2^3 - p3^3
    let p7 := p5 * p3^3 - p2 * p4^3
    let C1 := Z1*Z3 - 4*b*Z2^2 - 16*b*c*Z2*Z3 + 64*b*c^2*Z3^2
    let C2 := -Z1^2 - 16*b*c*Z1*Z2 + 64*b^2*d*Z1*Z3
              - 256*b^3*Z2^2 - 1024*b^3*c*Z2*Z3 + 4096*b^3*c^2*d*Z3^2
    p7 = 0 ∧ Q_n7 p2 p3 p4h p5 a4 Z1 Z2 Z3 = p2^2 * C1 * C2 := by
  intro c b yT a2 a4 p2 p3 p4h p4 p5 p7 C1 C2
  have hp2 : p2 = 8*b := by dsimp only [p2, yT]; grind only
  have hp3 : p3 = -256*b^3 := by dsimp only [p3, a2, a4, yT, b, c]; grind only
  have hp4h : p4h = -4096*b^4*c := by
    dsimp only [p4h]; rw [hp3]; dsimp only [a4, yT, b, c]; grind only
  have hp4 : p4 = -32768*b^5*c := by dsimp only [p4]; rw [hp2, hp4h]; grind only
  have hp5 : p5 = 16777216*b^7*c^3 := by
    dsimp only [p5]; rw [hp2, hp3, hp4]; dsimp only [b, c]; grind only
  constructor
  · dsimp only [p7]; rw [hp2, hp3, hp4, hp5]; grind only
  · unfold Q_n7
    rw [hp2, hp3, hp4h, hp5]
    dsimp only [a4, C1, C2, b, c]
    grind only

/-- Theorem 7.3: Real multiplication (RM) cubic factorization of D_7(T, m) - D_7(v, m)
    over Z[alpha]/(alpha^3 + alpha^2 - 2*alpha - 1). -/
def D7 {R : Type} [CommRing R] (X m : R) : R :=
  X^7 - 7*m*X^5 + 14*m^2*X^3 - 7*m^3*X

theorem n7_rm_cubic_factorization {R : Type} [CommRing R] (T v m alpha : R)
    (halpha : alpha^3 + alpha^2 - 2*alpha - 1 = 0) :
    let a1 := alpha
    let a2 := alpha^2 - 2
    let a3 := -alpha^2 - alpha + 1
    D7 T m - D7 v m =
      (T - v)
      * (T^2 - a1*T*v + v^2 - (4 - alpha^2)*m)
      * (T^2 - a2*T*v + v^2 - (alpha^2 + alpha + 1)*m)
      * (T^2 - a3*T*v + v^2 - (2 - alpha)*m) := by
  unfold D7
  grind

end N7

end EllipticDicksonModuli

-- Verify ZERO custom axioms and ZERO sorryAx!
#print axioms n5_birational_discriminant
#print axioms n5_birational_pullback_C1
#print axioms n5_birational_pullback_quad
#print axioms n5_F6_discriminant
#print axioms n5_moduli_involution
#print axioms n5_moduli_twist_isomorphism
#print axioms n5_ttv_boundary_ring
#print axioms n5_ttv_boundary_field
#print axioms n5_rm_quadratic_factorization
#print axioms n7_weierstrass_p2_p3_equation
#print axioms n7_quartic_w_basis_decomposition
#print axioms n7_canonical_quartic_on_C_concrete
#print axioms n7_tate_7torsion_conic_factorization
#print axioms n7_rm_cubic_factorization
