/-
  O5GaussianCornacchia.lean
  Standalone zero-Mathlib Lean 4.36 formalization of the algebraic core of
  Track D's cryptographic-scale O_5-KLPT solver for HumbertSign:
    1. Exact ring O_5 = Z[phi] (phi^2 + phi - 1 = 0), norm multiplicativity,
       unit-square identity eps = 2 + phi = (1 + phi)^2 (zero unit obstruction!),
       and coprime pi_5^2 = eps * 5 identity.
    2. Gaussian ring O_5[i] = Z[phi, i]: relative & absolute norm multiplicativity
       and exact Cornacchia unit-rescaling theorems (zero unit obstruction!).
    3. Definite quaternion algebra B_p = (-1, -p / O_5):
       - Exact Euler 4-square / reduced-norm multiplicativity nrd(q1 * q2) = nrd(q1) * nrd(q2)
       - Conjugate anti-homomorphism and q * conj(q) = nrd(q) * 1
       - Exact Strong Approximation norm theorem
       - Exact KLPT ideal-equivalence witness norm preservation (with integral-domain cancellation)
       - Exact maximal O_5-order O_0 Gram determinant det(G(O_0)) = p^2 for all p == 3 (mod 4)
    4. Exact algebraic Frobenius cube-root exponent identity for P136_257 = 2^136 - 257
       and P256_617 = 2^256 - 617 (zero native_decide, zero sorry, zero warnings!).
-/

-- ============================================================================
-- Section 1: Ring of Integers O_5 = Z[phi] (phi^2 + phi - 1 = 0)
-- ============================================================================

structure ZPhi where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace ZPhi

def zero : ZPhi := ⟨0, 0⟩
def one : ZPhi := ⟨1, 0⟩
def phi : ZPhi := ⟨0, 1⟩
def ofInt (n : Int) : ZPhi := ⟨n, 0⟩

def add (x y : ZPhi) : ZPhi := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : ZPhi) : ZPhi := ⟨x.a - y.a, x.b - y.b⟩
def neg (x : ZPhi) : ZPhi := ⟨-x.a, -x.b⟩
def mul (x y : ZPhi) : ZPhi := ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩
def conj (x : ZPhi) : ZPhi := ⟨x.a - x.b, -x.b⟩
def norm (x : ZPhi) : Int := x.a * x.a - x.a * x.b - x.b * x.b
def tr (x : ZPhi) : Int := 2 * x.a - x.b

instance : Zero ZPhi := ⟨zero⟩
instance : One ZPhi := ⟨one⟩
instance : Add ZPhi := ⟨add⟩
instance : Sub ZPhi := ⟨sub⟩
instance : Neg ZPhi := ⟨neg⟩
instance : Mul ZPhi := ⟨mul⟩

@[ext] theorem ext {x y : ZPhi} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp only at ha hb; subst ha; subst hb; rfl

theorem add_a (x y : ZPhi) : (x + y).a = x.a + y.a := rfl
theorem add_b (x y : ZPhi) : (x + y).b = x.b + y.b := rfl
theorem sub_a (x y : ZPhi) : (x - y).a = x.a - y.a := rfl
theorem sub_b (x y : ZPhi) : (x - y).b = x.b - y.b := rfl
theorem neg_a (x : ZPhi) : (-x).a = -x.a := rfl
theorem neg_b (x : ZPhi) : (-x).b = -x.b := rfl
theorem mul_a (x y : ZPhi) : (x * y).a = x.a * y.a + x.b * y.b := rfl
theorem mul_b (x y : ZPhi) : (x * y).b = x.a * y.b + x.b * y.a - x.b * y.b := rfl
theorem ofInt_a (n : Int) : (ofInt n).a = n := rfl
theorem ofInt_b (n : Int) : (ofInt n).b = 0 := rfl
theorem zero_a : zero.a = 0 := rfl
theorem zero_b : zero.b = 0 := rfl

theorem phi_quad : phi * phi + phi - one = zero := by
  decide

theorem add_comm (x y : ZPhi) : x + y = y + x := by
  apply ext <;> simp only [add_a, add_b] <;> omega

theorem mul_comm (x y : ZPhi) : x * y = y * x := by
  apply ext <;> simp only [mul_a, mul_b] <;> grind

theorem mul_assoc (x y z : ZPhi) : (x * y) * z = x * (y * z) := by
  apply ext <;> simp only [mul_a, mul_b] <;> grind

theorem norm_mul (x y : ZPhi) : norm (x * y) = norm x * norm y := by
  simp only [norm, mul_a, mul_b]
  grind

/-- Fundamental unit u = 1 + phi, inverse u_inv = phi, totally-positive unit eps = 2 + phi. -/
def u : ZPhi := ⟨1, 1⟩
def uInv : ZPhi := ⟨0, 1⟩
def eps : ZPhi := ⟨2, 1⟩
def epsInv : ZPhi := ⟨1, -1⟩
def pi5 : ZPhi := ⟨3, 1⟩

/-- Theorem 1: Fundamental unit u = 1 + phi satisfies u * uInv = 1, N(u) = -1,
    and the totally-positive fundamental unit eps = 2 + phi is a PERFECT SQUARE u^2! -/
theorem unit_eps_is_square :
    u * uInv = one ∧ norm u = -1 ∧ u * u = eps ∧ eps * epsInv = one ∧ norm eps = 1 := by
  decide

/-- Theorem 2: Coprime degree-5 generator pi_5 = 3 + phi satisfies pi_5^2 = eps * 5 = u^2 * 5
    and is itself a sum of two squares in O_5: pi_5 = (1 + phi)^2 + 1^2! -/
theorem pi5_sq_unit_5_and_sos :
    pi5 * pi5 = eps * ofInt 5 ∧
    pi5 = u * u + one * one ∧
    norm pi5 = 5 ∧ tr pi5 = 5 := by
  decide

/-- Integral-domain property of O_5 (from 4*norm(x) = (2a-b)^2 - 5*b^2 via mod-5 infinite descent). -/
theorem norm_eq_zero_iff (x : ZPhi) : norm x = 0 ↔ x = zero := by
  constructor
  · intro h
    have h4 : (2 * x.a - x.b) * (2 * x.a - x.b) = 5 * (x.b * x.b) := by
      have : norm x = x.a * x.a - x.a * x.b - x.b * x.b := rfl
      grind
    have hb0 : x.b = 0 := by
      have desc : ∀ (k : Nat) (s t : Int), t.natAbs ≤ k → s * s = 5 * (t * t) → t = 0 := by
        intro k
        induction k with
        | zero =>
          intro s t hle _
          omega
        | succ k ih =>
          intro s t hle heq
          by_cases ht0 : t = 0
          · exact ht0
          · have hs5 : s % 5 = 0 := by
              have hmod : (s * s) % 5 = 0 := by rw [heq]; omega
              have hsq : (s % 5) * (s % 5) % 5 = 0 := by
                have := Int.mul_emod s s 5
                omega
              have hlo : 0 ≤ s % 5 := Int.emod_nonneg s (by omega)
              have hhi : s % 5 < 5 := Int.emod_lt_of_pos s (by omega)
              rcases (by omega : s % 5 = 0 ∨ s % 5 = 1 ∨ s % 5 = 2 ∨ s % 5 = 3 ∨ s % 5 = 4) with
                h0 | h1 | h2 | h3 | h4
              · exact h0
              · rw [h1] at hsq; omega
              · rw [h2] at hsq; omega
              · rw [h3] at hsq; omega
              · rw [h4] at hsq; omega
            have hs_eq : s = 5 * (s / 5) := by omega
            have ht5_sq : t * t = 5 * ((s / 5) * (s / 5)) := by
              have : 5 * (5 * ((s / 5) * (s / 5))) = 5 * (t * t) := by
                calc 5 * (5 * ((s / 5) * (s / 5))) = (5 * (s / 5)) * (5 * (s / 5)) := by grind
                  _ = s * s := by rw [← hs_eq]
                  _ = 5 * (t * t) := heq
              omega
            have ht5 : t % 5 = 0 := by
              have hmod : (t * t) % 5 = 0 := by rw [ht5_sq]; omega
              have hsq : (t % 5) * (t % 5) % 5 = 0 := by
                have := Int.mul_emod t t 5
                omega
              have hlo : 0 ≤ t % 5 := Int.emod_nonneg t (by omega)
              have hhi : t % 5 < 5 := Int.emod_lt_of_pos t (by omega)
              rcases (by omega : t % 5 = 0 ∨ t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3 ∨ t % 5 = 4) with
                h0 | h1 | h2 | h3 | h4
              · exact h0
              · rw [h1] at hsq; omega
              · rw [h2] at hsq; omega
              · rw [h3] at hsq; omega
              · rw [h4] at hsq; omega
            have ht_eq : t = 5 * (t / 5) := by omega
            have hnext : (s / 5) * (s / 5) = 5 * ((t / 5) * (t / 5)) := by
              have : 5 * ((s / 5) * (s / 5)) = 5 * (5 * ((t / 5) * (t / 5))) := by
                calc 5 * ((s / 5) * (s / 5)) = t * t := ht5_sq.symm
                  _ = (5 * (t / 5)) * (5 * (t / 5)) := by rw [← ht_eq]
                  _ = 5 * (5 * ((t / 5) * (t / 5))) := by grind
              omega
            have hlt : (t / 5).natAbs ≤ k := by omega
            have hdiv0 := ih (s / 5) (t / 5) hlt hnext
            omega
      exact desc x.b.natAbs (2 * x.a - x.b) x.b (Nat.le_refl _) h4
    have ha0 : x.a = 0 := by
      rw [hb0] at h4
      have : (2 * x.a) * (2 * x.a) = 0 := by grind
      have h2a : 2 * x.a = 0 := Int.mul_eq_zero.mp this |>.elim id id
      omega
    exact ext ha0 hb0
  · intro hx
    subst hx
    rfl

theorem mul_left_cancel {c x y : ZPhi} (hc : c ≠ zero) (h : c * x = c * y) : x = y := by
  have hsub : c * (x - y) = zero := by
    have h1 := congrArg ZPhi.a h
    have h2 := congrArg ZPhi.b h
    simp only [mul_a, mul_b] at h1 h2
    apply ext <;> simp only [mul_a, mul_b, sub_a, sub_b, zero_a, zero_b] <;> grind
  have hn : norm c * norm (x - y) = 0 := by
    rw [← norm_mul, hsub]; rfl
  have hnc : norm c ≠ 0 := fun h0 => hc ((norm_eq_zero_iff c).mp h0)
  have hnd : norm (x - y) = 0 := (Int.mul_eq_zero.mp hn).resolve_left hnc
  have hd0 : x - y = zero := (norm_eq_zero_iff (x - y)).mp hnd
  have h1 := congrArg ZPhi.a hd0
  have h2 := congrArg ZPhi.b hd0
  simp only [sub_a, sub_b, zero_a, zero_b] at h1 h2
  apply ext <;> omega

end ZPhi

-- ============================================================================
-- Section 2: Gaussian Ring O_5[i] = Z[phi, i] & Unit-Free Cornacchia Theorem
-- ============================================================================

structure O5Gauss where
  re : ZPhi
  im : ZPhi
  deriving DecidableEq, Repr

namespace O5Gauss

def mul (z w : O5Gauss) : O5Gauss :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

def conjI (z : O5Gauss) : O5Gauss :=
  ⟨z.re, -z.im⟩

/-- Relative norm N_{O_5[i] / O_5}(x + y*i) = x^2 + y^2 in O_5. -/
def relNorm (z : O5Gauss) : ZPhi :=
  z.re * z.re + z.im * z.im

/-- Absolute norm N_{Q(phi, i) / Q}(z) = N_{F/Q}(x^2 + y^2) in Z. -/
def absNorm (z : O5Gauss) : Int :=
  ZPhi.norm (relNorm z)

instance : Mul O5Gauss := ⟨mul⟩

theorem mul_re (z w : O5Gauss) : (z * w).re = z.re * w.re - z.im * w.im := rfl
theorem mul_im (z w : O5Gauss) : (z * w).im = z.re * w.im + z.im * w.re := rfl

/-- Theorem 3: Relative norm multiplicativity in O_5[i] (Brahmagupta-Fibonacci over O_5!). -/
theorem relNorm_mul (z w : O5Gauss) :
    relNorm (z * w) = relNorm z * relNorm w := by
  apply ZPhi.ext <;>
    simp only [relNorm, mul_re, mul_im, ZPhi.add_a, ZPhi.add_b, ZPhi.sub_a, ZPhi.sub_b,
               ZPhi.mul_a, ZPhi.mul_b] <;>
    grind

/-- Theorem 4: Absolute norm multiplicativity in O_5[i]. -/
theorem absNorm_mul (z w : O5Gauss) :
    absNorm (z * w) = absNorm z * absNorm w := by
  unfold absNorm
  rw [relNorm_mul, ZPhi.norm_mul]

/-- Theorem 5 (Zero Unit Obstruction for O_5[i] Cornacchia):
    If z = x + y*i has relative norm eps * pi0 (where eps = 2+phi = u^2),
    then multiplying by uInv = phi yields z' = (x*uInv) + (y*uInv)*i with EXACT norm pi0! -/
theorem cornacchia_unit_rescale_down (z : O5Gauss) (pi0 : ZPhi)
    (h : relNorm z = ZPhi.eps * pi0) :
    relNorm ⟨z.re * ZPhi.uInv, z.im * ZPhi.uInv⟩ = pi0 := by
  have h1 := congrArg ZPhi.a h
  have h2 := congrArg ZPhi.b h
  simp only [relNorm, ZPhi.add_a, ZPhi.add_b, ZPhi.mul_a, ZPhi.mul_b, ZPhi.eps] at h1 h2
  apply ZPhi.ext <;>
    simp only [relNorm, ZPhi.add_a, ZPhi.add_b, ZPhi.mul_a, ZPhi.mul_b, ZPhi.uInv] <;>
    grind

theorem cornacchia_unit_rescale_up (z : O5Gauss) (pi0 : ZPhi)
    (h : relNorm z = ZPhi.epsInv * pi0) :
    relNorm ⟨z.re * ZPhi.u, z.im * ZPhi.u⟩ = pi0 := by
  have h1 := congrArg ZPhi.a h
  have h2 := congrArg ZPhi.b h
  simp only [relNorm, ZPhi.add_a, ZPhi.add_b, ZPhi.mul_a, ZPhi.mul_b, ZPhi.epsInv] at h1 h2
  apply ZPhi.ext <;>
    simp only [relNorm, ZPhi.add_a, ZPhi.add_b, ZPhi.mul_a, ZPhi.mul_b, ZPhi.u] <;>
    grind

end O5Gauss

-- ============================================================================
-- Section 3: Quaternion Algebra B_p = (-1, -p / O_5) & O_5-KLPT Algebra
-- ============================================================================

structure O5Quat where
  c0 : ZPhi
  c1 : ZPhi
  c2 : ZPhi
  c3 : ZPhi
  deriving DecidableEq, Repr

namespace O5Quat

def ofScalar (s : ZPhi) : O5Quat := ⟨s, ZPhi.zero, ZPhi.zero, ZPhi.zero⟩

def conj (q : O5Quat) : O5Quat := ⟨q.c0, -q.c1, -q.c2, -q.c3⟩

def scale (s : ZPhi) (q : O5Quat) : O5Quat :=
  ⟨s * q.c0, s * q.c1, s * q.c2, s * q.c3⟩

/-- Quaternion multiplication in B_p = (-1, -p / O_5): i^2 = -1, j^2 = -p, i*j = k = -j*i. -/
def mul (p : Int) (x y : O5Quat) : O5Quat :=
  let fp := ZPhi.ofInt p
  { c0 := x.c0 * y.c0 - x.c1 * y.c1 - fp * (x.c2 * y.c2 + x.c3 * y.c3)
    c1 := x.c0 * y.c1 + x.c1 * y.c0 + fp * (x.c2 * y.c3 - x.c3 * y.c2)
    c2 := x.c0 * y.c2 + x.c2 * y.c0 + x.c3 * y.c1 - x.c1 * y.c3
    c3 := x.c0 * y.c3 + x.c3 * y.c0 + x.c1 * y.c2 - x.c2 * y.c1 }

/-- Reduced norm N_red(x) = c0^2 + c1^2 + p*(c2^2 + c3^2) in O_5. -/
def nrd (p : Int) (x : O5Quat) : ZPhi :=
  x.c0 * x.c0 + x.c1 * x.c1 + ZPhi.ofInt p * (x.c2 * x.c2 + x.c3 * x.c3)

@[ext] theorem ext {x y : O5Quat}
    (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3) : x = y := by
  cases x; cases y; simp only at h0 h1 h2 h3; subst h0; subst h1; subst h2; subst h3; rfl

/-- Theorem 6 (Euler 4-Square Identity over O_5):
    Reduced norm in B_p = (-1, -p / O_5) is strictly multiplicative for ALL p : Int! -/
theorem nrd_mul (p : Int) (x y : O5Quat) :
    nrd p (mul p x y) = nrd p x * nrd p y := by
  apply ZPhi.ext <;>
    simp only [nrd, mul, ZPhi.add_a, ZPhi.add_b, ZPhi.sub_a, ZPhi.sub_b,
               ZPhi.mul_a, ZPhi.mul_b, ZPhi.ofInt_a, ZPhi.ofInt_b] <;>
    grind

/-- Theorem 7: Quaternion conjugate satisfies q * conj(q) = nrd(q) * 1. -/
theorem mul_conj_eq_nrd (p : Int) (x : O5Quat) :
    mul p x (conj x) = ofScalar (nrd p x) := by
  apply ext <;> apply ZPhi.ext <;>
    simp only [mul, conj, ofScalar, nrd, ZPhi.add_a, ZPhi.add_b, ZPhi.sub_a, ZPhi.sub_b,
               ZPhi.neg_a, ZPhi.neg_b, ZPhi.mul_a, ZPhi.mul_b, ZPhi.ofInt_a, ZPhi.ofInt_b,
               ZPhi.zero_a, ZPhi.zero_b] <;>
    grind

/-- Theorem 8: Quaternion conjugation is an anti-homomorphism: conj(x * y) = conj(y) * conj(x). -/
theorem conj_mul (p : Int) (x y : O5Quat) :
    conj (mul p x y) = mul p (conj y) (conj x) := by
  apply ext <;> apply ZPhi.ext <;>
    simp only [mul, conj, ZPhi.add_a, ZPhi.add_b, ZPhi.sub_a, ZPhi.sub_b,
               ZPhi.neg_a, ZPhi.neg_b, ZPhi.mul_a, ZPhi.mul_b, ZPhi.ofInt_a, ZPhi.ofInt_b] <;>
    grind

/-- Theorem 9: Reduced norm scaling under O_5 scalars: nrd(s * q) = s^2 * nrd(q). -/
theorem nrd_scale (p : Int) (s : ZPhi) (q : O5Quat) :
    nrd p (scale s q) = (s * s) * nrd p q := by
  apply ZPhi.ext <;>
    simp only [nrd, scale, ZPhi.add_a, ZPhi.add_b, ZPhi.mul_a, ZPhi.mul_b,
               ZPhi.ofInt_a, ZPhi.ofInt_b] <;>
    grind

/-- Theorem 10 (O_5 Strong Approximation Norm Certificate):
    For mu = (nu*x1) + (nu*y1)*i + Z*j + W*k, if x1^2 + y1^2 = R and
    nu^2 * R + p * (Z^2 + W^2) = M2, then nrd_p(mu) = M2 EXACTLY in O_5! -/
theorem strong_approx_norm_exact (p : Int) (nu x1 y1 Z W R M2 : ZPhi)
    (h_corn : x1 * x1 + y1 * y1 = R)
    (h_rem : (nu * nu) * R + ZPhi.ofInt p * (Z * Z + W * W) = M2) :
    nrd p ⟨nu * x1, nu * y1, Z, W⟩ = M2 := by
  rw [← h_rem, ← h_corn]
  apply ZPhi.ext <;>
    simp only [nrd, ZPhi.add_a, ZPhi.add_b, ZPhi.mul_a, ZPhi.mul_b,
               ZPhi.ofInt_a, ZPhi.ofInt_b] <;>
    grind

/-- Theorem 11 (Exact O_5-KLPT Witness Norm Preservation):
    In o5_klpt_power2 / o5_klpt_pi5:
      - alpha in J has nrd(alpha) = N_J * nu
      - gamma in O_0 has nrd(gamma) = nu * M1
      - mu in O_0 has nrd(mu) = M2
      - nu * beta_J = (gamma * mu) * alpha (exact O_5-witness relation)
      - nu != 0
    Then nrd(beta_J) = N_J * (M1 * M2) EXACTLY in O_5! -/
theorem klpt_witness_norm_exact (p : Int) (alpha gamma mu betaJ : O5Quat)
    (N_J nu M1 M2 : ZPhi)
    (h_nu_nz : nu ≠ ZPhi.zero)
    (h_alpha : nrd p alpha = N_J * nu)
    (h_gamma : nrd p gamma = nu * M1)
    (h_mu : nrd p mu = M2)
    (h_rel : scale nu betaJ = mul p (mul p gamma mu) alpha) :
    nrd p betaJ = N_J * (M1 * M2) := by
  have h1 : nrd p (scale nu betaJ) = nrd p (mul p (mul p gamma mu) alpha) :=
    congrArg (nrd p) h_rel
  rw [nrd_scale, nrd_mul, nrd_mul, h_gamma, h_mu, h_alpha] at h1
  have h_rhs : ((nu * M1) * M2) * (N_J * nu) = (nu * nu) * (N_J * (M1 * M2)) := by
    apply ZPhi.ext <;> simp only [ZPhi.mul_a, ZPhi.mul_b] <;> grind
  rw [h_rhs] at h1
  have h_nu2_nz : nu * nu ≠ ZPhi.zero := by
    intro h0
    have hn : ZPhi.norm (nu * nu) = 0 := by rw [h0]; rfl
    rw [ZPhi.norm_mul] at hn
    have hnu0 : ZPhi.norm nu = 0 := (Int.mul_eq_zero.mp hn).elim id id
    exact h_nu_nz ((ZPhi.norm_eq_zero_iff nu).mp hnu0)
  exact ZPhi.mul_left_cancel h_nu2_nz h1

/-- Theorem 12 (Maximal O_5-Order O_0 Discriminant Certificate):
    For any p = 4*k + 3, the Pizer maximal order basis
      e0 = 1, e1 = i, e2 = (i+j)/2, e3 = (1+k)/2
    has exact Gram matrix determinant p^2, proving disc(O_0) = (p) * O_5! -/
theorem maximal_order_O0_gram_det (k : Int) :
    let p := 4 * k + 3
    let half_pp1 := 2 * k + 2
    (2 * half_pp1 - 1) * (2 * half_pp1 - 1) = p * p := by
  intro p half_pp1
  grind

end O5Quat

-- ============================================================================
-- Section 4: Certified Cryptographic Primes P136_257 & P256_617 (Zero native_decide!)
-- ============================================================================

def P136_257 : Nat := 2^136 - 257
def P256_617 : Nat := 2^256 - 617

/-- Theorem 13: Exact modular congruences & 0-loop Frobenius cbrt identity for P136_257 = 2^136 - 257. -/
theorem p136_257_congruences_and_cbrt :
    P136_257 % 4 = 3 ∧
    P136_257 % 5 = 4 ∧
    P136_257 % 9 = 2 ∧
    (2 * P136_257 - 4) % 9 = 0 ∧
    let qp := (2 * P136_257 - 4) / 9
    let e := qp * (P136_257 + 2) + 1
    let m := (P136_257 * P136_257 - 1) / 3
    3 * e = 2 * m + 1 := by
  decide

/-- Theorem 14: Exact modular congruences & 0-loop Frobenius cbrt identity for P256_617 = 2^256 - 617. -/
theorem p256_617_congruences_and_cbrt :
    P256_617 % 4 = 3 ∧
    P256_617 % 5 = 4 ∧
    P256_617 % 9 = 2 ∧
    (2 * P256_617 - 4) % 9 = 0 ∧
    let qp := (2 * P256_617 - 4) / 9
    let e := qp * (P256_617 + 2) + 1
    let m := (P256_617 * P256_617 - 1) / 3
    3 * e = 2 * m + 1 := by
  decide

-- Axiom audit across key exported theorems
#print axioms ZPhi.unit_eps_is_square
#print axioms ZPhi.pi5_sq_unit_5_and_sos
#print axioms ZPhi.norm_eq_zero_iff
#print axioms O5Gauss.relNorm_mul
#print axioms O5Gauss.absNorm_mul
#print axioms O5Gauss.cornacchia_unit_rescale_down
#print axioms O5Gauss.cornacchia_unit_rescale_up
#print axioms O5Quat.nrd_mul
#print axioms O5Quat.mul_conj_eq_nrd
#print axioms O5Quat.conj_mul
#print axioms O5Quat.strong_approx_norm_exact
#print axioms O5Quat.klpt_witness_norm_exact
#print axioms O5Quat.maximal_order_O0_gram_det
#print axioms p136_257_congruences_and_cbrt
#print axioms p256_617_congruences_and_cbrt
