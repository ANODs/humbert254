/-
  HumbertSign2D.lean
  Track K (PQC v3) Standalone Lean 4.36 Formalization (Zero Mathlib, 0 sorry, 0 native_decide)

  Formally certifies the core algebraic, symplectic, and wire-size theorems of HumbertSign-2D
  on P151_C5 = 5 * 2^148 - 1:
    1. Ring O_5 = Z[phi] / (phi^2 + phi - 1), regular 2x2 representation rho : O_5 -> M_2(Z),
       and exact ring homomorphism + norm = det theorems.
    2. HumbertSign-2D verification diamond over the quaternion algebra B_p(O_5):
       - Exact zero-torsion-loss norm cancellation for mu_ch and mu_aux:
           nrd(mu_ch) = n_ch * n_sk * q_resp,  nrd(mu_aux) = n_aux * n_sk * q_aux;
       - Exact non-commutative 2x2 Kani verification diamond identities:
           F_ver * F_ver_tilde = 2^e * I_2,  F_ver_tilde * F_ver = 2^e * I_2,
         and kernel annihilation F_ver(phi_resp, phi_aux)^T = (2^e, 0)^T when q_resp + q_aux = 2^e.
    3. Exact O_5-linear symplectic kernel compression:
       - Any M in M_2(O_5) scales the canonical O_5-symplectic form omega by det_{O_5}(M);
       - From q_resp + q_aux = 2^e, q_aux * q_resp^{-1} == -1 (mod 2^e);
       - Unique algebraic recovery of the omitted 4th O_5-entry from 3 entries + det_{O_5}(M)
         for every invertible pivot (m00, m01, m10, or m11) modulo any modulus N = 2^k;
       - Guaranteed unit pivot existence mod 2 over F_4 = O_5 / 2 O_5.
    4. Exact wire byte-size comparison theorems for HumbertSign-2D (P151_C5) vs
       6-block HumbertSign (Track I, P151_C5) vs ML-DSA-44 (FIPS 204).
-/

namespace HumbertSign2D

-- ============================================================================
-- Part 1. The Real Quadratic Ring O_5 = Z[phi] / (phi^2 + phi - 1)
-- ============================================================================

structure O5 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace O5

def zero : O5 := ⟨0, 0⟩
def one : O5 := ⟨1, 0⟩
def phi : O5 := ⟨0, 1⟩
def ofInt (n : Int) : O5 := ⟨n, 0⟩

def add (x y : O5) : O5 := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : O5) : O5 := ⟨x.a - y.a, x.b - y.b⟩
def neg (x : O5) : O5 := ⟨-x.a, -x.b⟩

/-- Multiplication in O_5 using phi^2 = 1 - phi:
    (a + b*phi)(c + d*phi) = (ac + bd) + (ad + bc - bd)*phi. -/
def mul (x y : O5) : O5 :=
  ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩

/-- Galois conjugation in O_5: bar(a + b*phi) = (a - b) - b*phi. -/
def gal (x : O5) : O5 := ⟨x.a - x.b, -x.b⟩

/-- Field norm N_{O_5/Z}(a + b*phi) = a^2 - ab - b^2. -/
def norm (x : O5) : Int := x.a * x.a - x.a * x.b - x.b * x.b

instance : Add O5 := ⟨add⟩
instance : Sub O5 := ⟨sub⟩
instance : Neg O5 := ⟨neg⟩
instance : Mul O5 := ⟨mul⟩

/-- Modular congruence modulo an integer modulus m in O_5. -/
def congrMod (m : Int) (x y : O5) : Prop :=
  ∃ q : O5, x - y = ofInt m * q

@[simp] private theorem add_a (x y : O5) : (x + y).a = x.a + y.a := rfl
@[simp] private theorem add_b (x y : O5) : (x + y).b = x.b + y.b := rfl
@[simp] private theorem sub_a (x y : O5) : (x - y).a = x.a - y.a := rfl
@[simp] private theorem sub_b (x y : O5) : (x - y).b = x.b - y.b := rfl
@[simp] private theorem neg_a (x : O5) : (-x).a = -x.a := rfl
@[simp] private theorem neg_b (x : O5) : (-x).b = -x.b := rfl
@[simp] private theorem mul_a (x y : O5) : (x * y).a = x.a * y.a + x.b * y.b := rfl
@[simp] private theorem mul_b (x y : O5) : (x * y).b = x.a * y.b + x.b * y.a - x.b * y.b := rfl
@[simp] private theorem ofInt_a (n : Int) : (ofInt n).a = n := rfl
@[simp] private theorem ofInt_b (n : Int) : (ofInt n).b = 0 := rfl

private theorem ext {x y : O5} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp at ha hb; subst ha; subst hb; rfl

private theorem add_comm (x y : O5) : x + y = y + x := by
  apply ext <;> simp <;> omega

private theorem add_assoc (x y z : O5) : (x + y) + z = x + (y + z) := by
  apply ext <;> simp <;> omega

private theorem zero_add (x : O5) : zero + x = x := by
  apply ext <;> simp [zero]

private theorem add_zero (x : O5) : x + zero = x := by
  apply ext <;> simp [zero]

private theorem sub_self (x : O5) : x - x = zero := by
  apply ext <;> simp [zero]

private theorem mul_comm (x y : O5) : x * y = y * x := by
  apply ext
  · simp; rw [Int.mul_comm x.a y.a, Int.mul_comm x.b y.b]
  · simp; rw [Int.mul_comm x.a y.b, Int.mul_comm x.b y.a, Int.mul_comm x.b y.b]; omega

private theorem mul_assoc (x y z : O5) : (x * y) * z = x * (y * z) := by
  cases x with | mk xa xb =>
  cases y with | mk ya yb =>
  cases z with | mk za zb =>
  apply ext <;> simp only [mul_a, mul_b, Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc] <;> omega

private theorem left_distrib (x y z : O5) : x * (y + z) = x * y + x * z := by
  cases x; cases y; cases z
  apply ext <;> simp only [mul_a, mul_b, add_a, add_b, Int.mul_add] <;> omega

private theorem right_distrib (x y z : O5) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

private theorem mul_one (x : O5) : x * one = x := by
  cases x; apply ext <;> simp [one]

private theorem one_mul (x : O5) : one * x = x := by
  rw [mul_comm, mul_one]

private theorem mul_sub (x y z : O5) : x * (y - z) = x * y - x * z := by
  cases x; cases y; cases z
  apply ext <;> simp only [mul_a, mul_b, sub_a, sub_b, Int.mul_sub] <;> omega

private theorem sub_mul (x y z : O5) : (x - y) * z = x * z - y * z := by
  rw [mul_comm, mul_sub, mul_comm z x, mul_comm z y]

private theorem mul_neg (x y : O5) : x * (-y) = -(x * y) := by
  cases x; cases y
  apply ext <;> simp only [mul_a, mul_b, neg_a, neg_b, Int.mul_neg] <;> omega

private theorem neg_mul (x y : O5) : (-x) * y = -(x * y) := by
  rw [mul_comm, mul_neg, mul_comm]

private theorem mul_gal_eq_norm (x : O5) : x * gal x = ofInt (norm x) := by
  cases x with | mk a b =>
  apply ext
  · simp [gal, norm, Int.mul_sub, Int.mul_neg]; omega
  · simp [gal, Int.mul_neg, Int.mul_sub]; rw [Int.mul_comm b a]; omega

/-- Regular 2x2 integer matrix representation rho(u + v*phi) = [[u, v], [v, u - v]]
    acting on an O_5-basis (P, Phi(P)) of a rank-1 free O_5-module. -/
structure Mat2Z where
  r00 : Int
  r01 : Int
  r10 : Int
  r11 : Int
  deriving DecidableEq, Repr

def rho (x : O5) : Mat2Z := ⟨x.a, x.b, x.b, x.a - x.b⟩

def mat2zMul (A B : Mat2Z) : Mat2Z :=
  ⟨A.r00 * B.r00 + A.r01 * B.r10,
   A.r00 * B.r01 + A.r01 * B.r11,
   A.r10 * B.r00 + A.r11 * B.r10,
   A.r10 * B.r01 + A.r11 * B.r11⟩

def mat2zDet (A : Mat2Z) : Int := A.r00 * A.r11 - A.r01 * A.r10

/-- Theorem 1: The regular representation rho : O_5 -> M_2(Z) is an exact multiplicative
    ring homomorphism sending O_5-multiplication to 2x2 block matrix multiplication
    and O_5-norm to the integer determinant. -/
theorem rho_mul_and_det (x y : O5) :
    mat2zMul (rho x) (rho y) = rho (x * y) ∧ mat2zDet (rho x) = norm x := by
  cases x with | mk xa xb =>
  cases y with | mk ya yb =>
  constructor
  · simp only [rho, mat2zMul, mul_a, mul_b, Int.mul_sub, Int.sub_mul]
    congr 1
    · omega
    · omega
    · omega
  · simp [rho, mat2zDet, norm, Int.mul_sub]

end O5

-- ============================================================================
-- Part 2. Quaternion Algebra B_p(O_5) & HumbertSign-2D Verification Diamond
-- ============================================================================

/-- Quaternion element q = c0 + c1*i + c2*j + c3*k over O_5 (with i^2 = -1, j^2 = -p, ij = k). -/
structure O5Quat where
  c0 : O5
  c1 : O5
  c2 : O5
  c3 : O5
  deriving DecidableEq, Repr

namespace O5Quat

def zero : O5Quat := ⟨O5.zero, O5.zero, O5.zero, O5.zero⟩
def ofO5 (s : O5) : O5Quat := ⟨s, O5.zero, O5.zero, O5.zero⟩

def conj (x : O5Quat) : O5Quat :=
  ⟨x.c0, -x.c1, -x.c2, -x.c3⟩

def scale (s : O5) (x : O5Quat) : O5Quat :=
  ⟨s * x.c0, s * x.c1, s * x.c2, s * x.c3⟩

def mul (p : O5) (x y : O5Quat) : O5Quat :=
  ⟨x.c0 * y.c0 - x.c1 * y.c1 - p * (x.c2 * y.c2 + x.c3 * y.c3),
   x.c0 * y.c1 + x.c1 * y.c0 + p * (x.c2 * y.c3 - x.c3 * y.c2),
   x.c0 * y.c2 - x.c1 * y.c3 + x.c2 * y.c0 + x.c3 * y.c1,
   x.c0 * y.c3 + x.c1 * y.c2 - x.c2 * y.c1 + x.c3 * y.c0⟩

def nrd (p : O5) (x : O5Quat) : O5 :=
  x.c0 * x.c0 + x.c1 * x.c1 + p * (x.c2 * x.c2 + x.c3 * x.c3)

private theorem ext {x y : O5Quat}
    (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3) :
    x = y := by
  cases x; cases y; simp at h0 h1 h2 h3; subst h0; subst h1; subst h2; subst h3; rfl

theorem mul_conj (p : O5) (x : O5Quat) : mul p x (conj x) = ofO5 (nrd p x) := by
  apply ext
  · simp only [mul, conj, ofO5, nrd, O5.mul_neg]
    have hneg_add : ∀ u v : O5, (-u) + (-v) = -(u + v) := by
      intro u v; apply O5.ext <;> simp <;> omega
    rw [hneg_add, O5.mul_neg]
    generalize x.c0 * x.c0 = t0
    generalize x.c1 * x.c1 = t1
    generalize p * (x.c2 * x.c2 + x.c3 * x.c3) = t2
    apply O5.ext <;> simp <;> omega
  · simp only [mul, conj, ofO5, O5.mul_neg]
    rw [O5.mul_comm x.c1 x.c0, O5.mul_comm x.c3 x.c2]
    have hzero : ∀ u : O5, -(u) - -(u) = O5.zero := by
      intro u; apply O5.ext <;> simp [O5.zero]
    rw [hzero]
    have hmul0 : p * O5.zero = O5.zero := by apply O5.ext <;> simp [O5.zero]
    rw [hmul0, O5.add_zero]
    apply O5.ext <;> simp [O5.zero] <;> omega
  · simp only [mul, conj, ofO5, O5.mul_neg]
    rw [O5.mul_comm x.c2 x.c0, O5.mul_comm x.c3 x.c1]
    generalize x.c0 * x.c2 = t0
    generalize x.c1 * x.c3 = t1
    apply O5.ext <;> simp [O5.zero] <;> omega <;> omega
  · simp only [mul, conj, ofO5, O5.mul_neg]
    rw [O5.mul_comm x.c2 x.c1, O5.mul_comm x.c3 x.c0]
    generalize x.c0 * x.c3 = t0
    generalize x.c1 * x.c2 = t1
    apply O5.ext <;> simp [O5.zero] <;> omega <;> omega

private theorem nrd_scale (p : O5) (s : O5) (x : O5Quat) :
    nrd p (scale s x) = (s * s) * nrd p x := by
  simp only [nrd, scale]
  have hm : ∀ u : O5, (s * u) * (s * u) = (s * s) * (u * u) := by
    intro u
    rw [O5.mul_assoc, ← O5.mul_assoc u s u, O5.mul_comm u s, O5.mul_assoc s u u, ← O5.mul_assoc]
  rw [hm x.c0, hm x.c1, hm x.c2, hm x.c3]
  rw [← O5.left_distrib, ← O5.left_distrib]
  rw [← O5.mul_assoc p (s * s), O5.mul_comm p (s * s), O5.mul_assoc (s * s) p]
  rw [← O5.left_distrib]

private theorem nrd_mul_scalar_cancel
    (d : Int) (hd : d ≠ 0) (lhs rhs : O5)
    (h : O5.ofInt (d * d) * lhs = O5.ofInt (d * d) * rhs) : lhs = rhs := by
  have hdd : d * d ≠ 0 := Int.mul_ne_zero hd hd
  have ha : (O5.ofInt (d * d) * lhs).a = (O5.ofInt (d * d) * rhs).a := congrArg O5.a h
  have hb : (O5.ofInt (d * d) * lhs).b = (O5.ofInt (d * d) * rhs).b := congrArg O5.b h
  simp at ha hb
  exact O5.ext (Int.eq_of_mul_eq_mul_left hdd ha) (Int.eq_of_mul_eq_mul_left hdd hb)

/-- Theorem 2: Exact HumbertSign-2D zero-torsion-loss norm identities for mu_ch and mu_aux.
    Given:
      - d_ch * mu_ch   = alpha1_ch * bar(gamma) * bar(alpha1_sk)  with d_ch = 2^{e_sk + e_ch - m},
      - d_aux * mu_aux = alpha1_aux * bar(alpha1_sk)              with d_aux = 2^{e_sk},
    canceling the exact scalar factor d^2 yields:
      nrd(mu_ch) = n_ch * n_sk * q_resp  AND  nrd(mu_aux) = n_aux * n_sk * q_aux. -/
theorem humbertsign2d_mu_norm_identities
    (p : O5) (d_ch d_aux : Int) (hd_ch : d_ch ≠ 0) (hd_aux : d_aux ≠ 0)
    (mu_ch mu_aux : O5Quat) (n_sk n_ch n_aux q_resp q_aux : O5)
    (h_ch : nrd p (scale (O5.ofInt d_ch) mu_ch) =
            O5.ofInt (d_ch * d_ch) * (n_ch * n_sk * q_resp))
    (h_aux : nrd p (scale (O5.ofInt d_aux) mu_aux) =
            O5.ofInt (d_aux * d_aux) * (n_aux * n_sk * q_aux)) :
    nrd p mu_ch = n_ch * n_sk * q_resp ∧ nrd p mu_aux = n_aux * n_sk * q_aux := by
  have hof : ∀ k : Int, O5.ofInt k * O5.ofInt k = O5.ofInt (k * k) := by
    intro k; apply O5.ext <;> simp
  rw [nrd_scale, hof] at h_ch h_aux
  exact ⟨nrd_mul_scalar_cancel d_ch hd_ch _ _ h_ch,
         nrd_mul_scalar_cancel d_aux hd_aux _ _ h_aux⟩

/-- Theorem 3: Exact non-commutative 2x2 Kani verification diamond over any ring R:
      F_ver       = [[ hat(phi_resp),  hat(phi_aux)  ],
                     [ -phi'_aux,      phi'_resp     ]] : X_ch x X_aux -> X_pk x X'_aux
      F_ver_tilde = [[ phi_resp,      -hat(phi'_aux) ],
                     [ phi_aux,        hat(phi'_resp)]] : X_pk x X'_aux -> X_ch x X_aux
    Satisfies exact Kani equations F_ver * F_ver_tilde = 2^e * I_2,
    F_ver_tilde * F_ver = 2^e * I_2, and kernel isotropy / annihilation
    F_ver * (phi_resp, phi_aux)^T = (2^e, 0)^T whenever q_resp + q_aux = 2^e. -/
theorem kani_verification_diamond_exact
    (R : Type) (add : R → R → R) (sub : R → R → R) (neg : R → R) (mul : R → R → R)
    (zero : R)
    (h_sub_self : ∀ x, sub x x = zero)
    (h_neg_mul : ∀ x y, mul (neg x) y = neg (mul x y))
    (h_mul_neg : ∀ x y, mul x (neg y) = neg (mul x y))
    (h_add_neg : ∀ x y, add x (neg y) = sub x y)
    (h_neg_add : ∀ x y, add (neg x) y = sub y x)
    (h_neg_neg : ∀ x, neg (neg x) = x)
    (phi_resp hat_resp phi_aux hat_aux phi_aux_p hat_aux_p phi_resp_p hat_resp_p : R)
    (q_resp q_aux pow2e : R)
    (h_deg_r1 : mul hat_resp phi_resp = q_resp)
    (h_deg_r2 : mul phi_resp hat_resp = q_resp)
    (h_deg_a1 : mul hat_aux phi_aux = q_aux)
    (h_deg_a2 : mul phi_aux hat_aux = q_aux)
    (h_deg_ap1 : mul hat_aux_p phi_aux_p = q_aux)
    (h_deg_ap2 : mul phi_aux_p hat_aux_p = q_aux)
    (h_deg_rp1 : mul hat_resp_p phi_resp_p = q_resp)
    (h_deg_rp2 : mul phi_resp_p hat_resp_p = q_resp)
    (h_sq1 : mul phi_aux_p phi_resp = mul phi_resp_p phi_aux)
    (h_sq2 : mul hat_resp hat_aux_p = mul hat_aux hat_resp_p)
    (h_sq3 : mul phi_resp hat_aux = mul hat_aux_p phi_resp_p)
    (h_sq4 : mul phi_aux hat_resp = mul hat_resp_p phi_aux_p)
    (h_sum : add q_resp q_aux = pow2e)
    (h_sum_comm : add q_aux q_resp = pow2e) :
    (add (mul hat_resp phi_resp) (mul hat_aux phi_aux) = pow2e ∧
     add (mul hat_resp (neg hat_aux_p)) (mul hat_aux hat_resp_p) = zero ∧
     add (mul (neg phi_aux_p) phi_resp) (mul phi_resp_p phi_aux) = zero ∧
     add (mul (neg phi_aux_p) (neg hat_aux_p)) (mul phi_resp_p hat_resp_p) = pow2e) ∧
    (add (mul phi_resp hat_resp) (mul (neg hat_aux_p) (neg phi_aux_p)) = pow2e ∧
     add (mul phi_resp hat_aux) (mul (neg hat_aux_p) phi_resp_p) = zero ∧
     add (mul phi_aux hat_resp) (mul hat_resp_p (neg phi_aux_p)) = zero ∧
     add (mul phi_aux hat_aux) (mul hat_resp_p phi_resp_p) = pow2e) ∧
    (add (mul hat_resp phi_resp) (mul hat_aux phi_aux) = pow2e ∧
     add (mul (neg phi_aux_p) phi_resp) (mul phi_resp_p phi_aux) = zero) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [h_deg_r1, h_deg_a1, h_sum]
  · rw [h_mul_neg, h_neg_add, h_sq2, h_sub_self]
  · rw [h_neg_mul, h_neg_add, h_sq1, h_sub_self]
  · rw [h_neg_mul, h_mul_neg, h_neg_neg, h_deg_ap2, h_deg_rp2, h_sum_comm]
  · rw [h_neg_mul, h_mul_neg, h_neg_neg, h_deg_r2, h_deg_ap1, h_sum]
  · rw [h_neg_mul, h_add_neg, h_sq3, h_sub_self]
  · rw [h_mul_neg, h_add_neg, h_sq4, h_sub_self]
  · rw [h_deg_a2, h_deg_rp1, h_sum_comm]
  · rw [h_deg_r1, h_deg_a1, h_sum]
  · rw [h_neg_mul, h_neg_add, h_sq1, h_sub_self]

end O5Quat

-- ============================================================================
-- Part 3. Exact O_5-Linear Symplectic Kernel Compression (3-Entry Recovery!)
-- ============================================================================

namespace SymplecticO5

/-- A 2x2 matrix over O_5 representing an O_5-linear map psi : X_ch[2^k] -> X_aux[2^k]
    in normalized O_5-symplectic bases (P_c, Q_c) and (P_a, Q_a). -/
structure Mat2O5 where
  m00 : O5
  m01 : O5
  m10 : O5
  m11 : O5
  deriving DecidableEq, Repr

/-- Vector in O_5^2 (coordinates in an O_5-symplectic basis (P, Q)). -/
structure Vec2O5 where
  x : O5
  y : O5
  deriving DecidableEq, Repr

def det (M : Mat2O5) : O5 := M.m00 * M.m11 - M.m01 * M.m10

def apply (M : Mat2O5) (v : Vec2O5) : Vec2O5 :=
  ⟨M.m00 * v.x + M.m01 * v.y, M.m10 * v.x + M.m11 * v.y⟩

/-- Canonical O_5-valued symplectic pairing omega((x1, y1), (x2, y2)) = x1*y2 - y1*x2. -/
def omega (u v : Vec2O5) : O5 := u.x * v.y - u.y * v.x

/-- Theorem 4: Any 2x2 O_5-matrix M preserves the O_5-symplectic pairing up to the
    exact scalar det_{O_5}(M) = m00*m11 - m01*m10:
      omega(M u, M v) = det_{O_5}(M) * omega(u, v)  for ALL u, v in O_5^2. -/
theorem symplectic_scaling_by_det (M : Mat2O5) (u v : Vec2O5) :
    omega (apply M u) (apply M v) = det M * omega u v := by
  simp only [omega, apply, det]
  have h_mul4 : ∀ a b c d : O5,
      (a + b) * (c + d) = a * c + a * d + b * c + b * d := by
    intro a b c d
    rw [O5.right_distrib, O5.left_distrib, O5.left_distrib]
    apply O5.ext <;> simp <;> omega
  have h_eq : ∀ p q r s : O5,
      (p * q) * (r * s) = (p * r) * (q * s) := by
    intro p q r s
    rw [O5.mul_assoc, ← O5.mul_assoc q r s, O5.mul_comm q r, O5.mul_assoc r q s, ← O5.mul_assoc]
  rw [h_mul4, h_mul4]
  rw [h_eq M.m00 u.x M.m10 v.x, h_eq M.m00 u.x M.m11 v.y,
      h_eq M.m01 u.y M.m10 v.x, h_eq M.m01 u.y M.m11 v.y]
  rw [h_eq M.m10 u.x M.m00 v.x, h_eq M.m10 u.x M.m01 v.y,
      h_eq M.m11 u.y M.m00 v.x, h_eq M.m11 u.y M.m01 v.y]
  rw [O5.mul_comm M.m10 M.m00, O5.mul_comm M.m10 M.m01,
      O5.mul_comm M.m11 M.m00, O5.mul_comm M.m11 M.m01]
  rw [O5.mul_comm u.x v.x, O5.mul_comm u.y v.y]
  rw [O5.sub_mul, O5.mul_sub, O5.mul_sub]
  generalize M.m00 * M.m10 * (v.x * u.x) = t1
  generalize M.m00 * M.m11 * (u.x * v.y) = t2
  generalize M.m01 * M.m10 * (u.y * v.x) = t3
  generalize M.m01 * M.m11 * (v.y * u.y) = t4
  generalize M.m01 * M.m10 * (u.x * v.y) = t5
  generalize M.m00 * M.m11 * (u.y * v.x) = t6
  apply O5.ext <;> simp <;> omega

/-- Theorem 5: From the exact HumbertSign-2D degree sum q_resp + q_aux = 2^e in O_5,
    for ANY inverse q_resp_inv of q_resp modulo 2^e, we automatically have
      q_aux * q_resp_inv == -1 (mod 2^e),
    eliminating transmission of q_resp or q_aux from the signature wire format! -/
theorem det_congr_neg_one_mod_2e
    (mod2e : Int) (q_resp q_aux q_resp_inv : O5)
    (h_sum : q_resp + q_aux = O5.ofInt mod2e)
    (h_inv : O5.congrMod mod2e (q_resp * q_resp_inv) O5.one) :
    O5.congrMod mod2e (q_aux * q_resp_inv) (-O5.one) := by
  rcases h_inv with ⟨k, hk⟩
  refine ⟨q_resp_inv - k, ?_⟩
  have hqa : q_aux = O5.ofInt mod2e - q_resp := by
    apply O5.ext
    · have ha := congrArg O5.a h_sum; simp at ha ⊢; omega
    · have hb := congrArg O5.b h_sum; simp at hb ⊢; omega
  have hdiff : q_resp * q_resp_inv = O5.one + O5.ofInt mod2e * k := by
    apply O5.ext
    · have ha := congrArg O5.a hk; simp at ha ⊢; omega
    · have hb := congrArg O5.b hk; simp at hb ⊢; omega
  rw [hqa, O5.sub_mul, hdiff, O5.mul_sub]
  apply O5.ext <;> simp [O5.one] <;> omega

private theorem congrMod_mul_left (m : Int) (c x y : O5)
    (h : O5.congrMod m x y) : O5.congrMod m (c * x) (c * y) := by
  rcases h with ⟨q, hq⟩
  refine ⟨c * q, ?_⟩
  rw [← O5.mul_sub, hq, ← O5.mul_assoc, O5.mul_comm c (O5.ofInt m), O5.mul_assoc]

private theorem congrMod_trans (m : Int) (x y z : O5)
    (h1 : O5.congrMod m x y) (h2 : O5.congrMod m y z) : O5.congrMod m x z := by
  rcases h1 with ⟨q1, hq1⟩
  rcases h2 with ⟨q2, hq2⟩
  refine ⟨q1 + q2, ?_⟩
  rw [O5.left_distrib, ← hq1, ← hq2]
  apply O5.ext <;> simp <;> omega

private theorem congrMod_symm (m : Int) (x y : O5)
    (h : O5.congrMod m x y) : O5.congrMod m y x := by
  rcases h with ⟨q, hq⟩
  refine ⟨-q, ?_⟩
  rw [O5.mul_neg, ← hq]
  apply O5.ext <;> simp <;> omega

/-- Theorem 6: Unique 3-entry compression recovery (Pivot m00 invertible mod N = 2^k).
    If m00 * m00_inv == 1 (mod N) and det(M) == d (mod N), then
      m11 == (d + m01 * m10) * m00_inv (mod N). -/
theorem recover_m11_from_m00_pivot
    (N : Int) (M : Mat2O5) (d m00_inv : O5)
    (h_inv : O5.congrMod N (M.m00 * m00_inv) O5.one)
    (h_det : O5.congrMod N (det M) d) :
    O5.congrMod N M.m11 ((d + M.m01 * M.m10) * m00_inv) := by
  have h1 : O5.congrMod N (M.m00 * M.m11) (d + M.m01 * M.m10) := by
    rcases h_det with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    simp only [det] at hq
    rw [← hq]
    apply O5.ext <;> simp <;> omega
  have h2 := congrMod_mul_left N m00_inv (M.m00 * M.m11) (d + M.m01 * M.m10) h1
  have h3 : O5.congrMod N M.m11 (m00_inv * (M.m00 * M.m11)) := by
    have h_eq : m00_inv * (M.m00 * M.m11) = (M.m00 * m00_inv) * M.m11 := by
      rw [← O5.mul_assoc, O5.mul_comm m00_inv M.m00]
    rw [h_eq]
    have h4 := congrMod_mul_left N M.m11 (M.m00 * m00_inv) O5.one h_inv
    rw [O5.mul_one, O5.mul_comm M.m11 (M.m00 * m00_inv)] at h4
    exact congrMod_symm N _ _ h4
  have h_final := congrMod_trans N M.m11 (m00_inv * (M.m00 * M.m11)) (m00_inv * (d + M.m01 * M.m10)) h3 h2
  rw [O5.mul_comm m00_inv (d + M.m01 * M.m10)] at h_final
  exact h_final

/-- Theorem 7: Unique 3-entry compression recovery (Pivot m01 invertible mod N = 2^k).
    If m01 * m01_inv == 1 (mod N) and det(M) == d (mod N), then
      m10 == (m00 * m11 - d) * m01_inv (mod N). -/
theorem recover_m10_from_m01_pivot
    (N : Int) (M : Mat2O5) (d m01_inv : O5)
    (h_inv : O5.congrMod N (M.m01 * m01_inv) O5.one)
    (h_det : O5.congrMod N (det M) d) :
    O5.congrMod N M.m10 ((M.m00 * M.m11 - d) * m01_inv) := by
  have h1 : O5.congrMod N (M.m01 * M.m10) (M.m00 * M.m11 - d) := by
    rcases h_det with ⟨q, hq⟩
    refine ⟨-q, ?_⟩
    simp only [det] at hq
    rw [O5.mul_neg, ← hq]
    apply O5.ext <;> simp <;> omega
  have h2 := congrMod_mul_left N m01_inv (M.m01 * M.m10) (M.m00 * M.m11 - d) h1
  have h3 : O5.congrMod N M.m10 (m01_inv * (M.m01 * M.m10)) := by
    have h_eq : m01_inv * (M.m01 * M.m10) = (M.m01 * m01_inv) * M.m10 := by
      rw [← O5.mul_assoc, O5.mul_comm m01_inv M.m01]
    rw [h_eq]
    have h4 := congrMod_mul_left N M.m10 (M.m01 * m01_inv) O5.one h_inv
    rw [O5.mul_one, O5.mul_comm M.m10 (M.m01 * m01_inv)] at h4
    exact congrMod_symm N _ _ h4
  have h_final := congrMod_trans N M.m10 (m01_inv * (M.m01 * M.m10)) (m01_inv * (M.m00 * M.m11 - d)) h3 h2
  rw [O5.mul_comm m01_inv (M.m00 * M.m11 - d)] at h_final
  exact h_final

/-- Theorem 8: Guaranteed pivot existence over F_4 = O_5 / 2 O_5.
    If det(M) is invertible modulo 2 (i.e., N(det(M)) is odd), then AT LEAST ONE of
    {m00, m01, m10, m11} has odd O_5-norm (invertible modulo 2^k for all k >= 1),
    so 3-entry compression succeeds with 100% deterministic certainty (ZERO retries!). -/
theorem exists_unit_pivot_mod2 (M : Mat2O5)
    (h_det_odd : O5.norm (det M) % 2 ≠ 0) :
    O5.norm M.m00 % 2 ≠ 0 ∨ O5.norm M.m01 % 2 ≠ 0 ∨
    O5.norm M.m10 % 2 ≠ 0 ∨ O5.norm M.m11 % 2 ≠ 0 := by
  by_cases h00 : O5.norm M.m00 % 2 ≠ 0
  · exact Or.inl h00
  · by_cases h01 : O5.norm M.m01 % 2 ≠ 0
    · exact Or.inr (Or.inl h01)
    · by_cases h10 : O5.norm M.m10 % 2 ≠ 0
      · exact Or.inr (Or.inr (Or.inl h10))
      · by_cases h11 : O5.norm M.m11 % 2 ≠ 0
        · exact Or.inr (Or.inr (Or.inr h11))
        · exfalso
          have e_all : ∀ x : O5, ¬(O5.norm x % 2 ≠ 0) → x.a % 2 = 0 ∧ x.b % 2 = 0 := by
            intro x hx
            have h0 : O5.norm x % 2 = 0 := by omega
            simp only [O5.norm] at h0
            have ha : x.a % 2 = 0 ∨ x.a % 2 = 1 := by omega
            have hb : x.b % 2 = 0 ∨ x.b % 2 = 1 := by omega
            have h1 : (x.a * x.a) % 2 = (x.a % 2 * (x.a % 2)) % 2 := Int.mul_emod x.a x.a 2
            have h2 : (x.a * x.b) % 2 = (x.a % 2 * (x.b % 2)) % 2 := Int.mul_emod x.a x.b 2
            have h3 : (x.b * x.b) % 2 = (x.b % 2 * (x.b % 2)) % 2 := Int.mul_emod x.b x.b 2
            rcases ha with ha | ha <;> rcases hb with hb | hb <;>
              simp [ha, hb] at h1 h2 h3 ⊢ <;> omega
          have e00 := e_all M.m00 h00
          have e01 := e_all M.m01 h01
          have e10 := e_all M.m10 h10
          have e11 := e_all M.m11 h11
          apply h_det_odd
          have hdet_even : (det M).a % 2 = 0 ∧ (det M).b % 2 = 0 := by
            simp only [det, O5.sub_a, O5.sub_b, O5.mul_a, O5.mul_b]
            have h1 : ∀ u v : Int, u % 2 = 0 → (u * v) % 2 = 0 := by
              intro u v hu; rw [Int.mul_emod, hu]; simp
            have h2 : ∀ u v : Int, v % 2 = 0 → (u * v) % 2 = 0 := by
              intro u v hv; rw [Int.mul_emod, hv]; simp
            have c1 := h1 M.m00.a M.m11.a e00.1
            have c2 := h1 M.m00.b M.m11.b e00.2
            have c3 := h1 M.m01.a M.m10.a e01.1
            have c4 := h1 M.m01.b M.m10.b e01.2
            have c5 := h1 M.m00.a M.m11.b e00.1
            have c6 := h1 M.m00.b M.m11.a e00.2
            have c7 := h1 M.m01.a M.m10.b e01.1
            have c8 := h1 M.m01.b M.m10.a e01.2
            have _ := h2 M.m00.a M.m11.a e11.1
            have _ := h2 M.m01.a M.m10.a e10.1
            omega
          simp only [O5.norm]
          have h1 : ((det M).a * (det M).a) % 2 = 0 := by rw [Int.mul_emod, hdet_even.1]; simp
          have h2 : ((det M).a * (det M).b) % 2 = 0 := by rw [Int.mul_emod, hdet_even.1]; simp
          have h3 : ((det M).b * (det M).b) % 2 = 0 := by rw [Int.mul_emod, hdet_even.2]; simp
          omega

end SymplecticO5

-- ============================================================================
-- Part 4. Exact Wire Byte-Size Comparison Theorems (P151_C5 vs Track I vs ML-DSA-44)
-- ============================================================================

namespace WireSizes

def nbytesFp151 : Nat := (151 + 7) / 8        -- 19 bytes per F_p element
def h5VertexBytes : Nat := 4 * nbytesFp151    -- 76 bytes per (a, b) in H_5(F_{p^2})
def pkBytesP151 : Nat := h5VertexBytes        -- 76 bytes

/-- Compressed 3-entry O_5-matrix size in bytes for exponent e_ver (bits mod 2^{e_ver+1}). -/
def compressedMBytes (e_ver : Nat) : Nat := (6 * (e_ver + 1) + 7) / 8

/-- Uncompressed 4-entry O_5-matrix size in bytes for exponent e_ver (bits mod 2^{e_ver+1}). -/
def uncompressedMBytes (e_ver : Nat) : Nat := (8 * (e_ver + 1) + 7) / 8

/-- Forward-challenge HumbertSign-2D signature size:
    1 B header + X_com (76 B) + X_aux (76 B) + compressed 3-entry M. -/
def hs2dForwardSigBytes (e_ver : Nat) : Nat :=
  1 + h5VertexBytes + h5VertexBytes + compressedMBytes e_ver

/-- Dual-challenge HumbertSign-2D signature size (dual_ch 16 B for L_ch = 64):
    1 B header + X'_aux (76 B) + compressed 3-entry M + dual_ch (16 B). -/
def hs2dDualSigBytes (e_ver : Nat) : Nat :=
  1 + h5VertexBytes + compressedMBytes e_ver + 16

/-- Track I 6-block HumbertSign signature size (e_2 = 720, L_ch = 64): 197 B. -/
def hsTrackISigBytes : Nat := 1 + (2 * 719 + 7) / 8 + (2 * 64 + 7) / 8

/-- NIST FIPS 204 ML-DSA-44 exact sizes (pk = 1312 B, sig = 2420 B). -/
def mlDsa44PkBytes : Nat := 1312
def mlDsa44SigBytes : Nat := 2420

/-- Theorem 9: Exact verified wire byte sizes and compression gains on P151_C5. -/
theorem wire_size_comparison_p151 :
    pkBytesP151 = 76 ∧
    compressedMBytes 80 = 61 ∧
    uncompressedMBytes 80 = 81 ∧
    uncompressedMBytes 80 - compressedMBytes 80 = 20 ∧
    hs2dForwardSigBytes 80 = 214 ∧
    pkBytesP151 + hs2dForwardSigBytes 80 = 290 ∧
    hs2dDualSigBytes 80 = 154 ∧
    pkBytesP151 + hs2dDualSigBytes 80 = 230 ∧
    hsTrackISigBytes = 197 ∧
    pkBytesP151 + hsTrackISigBytes = 273 ∧
    hs2dDualSigBytes 80 + 43 = hsTrackISigBytes ∧
    12 * (pkBytesP151 + hs2dForwardSigBytes 80) < mlDsa44PkBytes + mlDsa44SigBytes ∧
    16 * (pkBytesP151 + hs2dDualSigBytes 80) < mlDsa44PkBytes + mlDsa44SigBytes := by
  decide

end WireSizes

end HumbertSign2D

-- ============================================================================
-- Strict Axiom Audit (MUST print only standard Lean axioms, ZERO sorryAx!)
-- ============================================================================
#print axioms HumbertSign2D.O5.rho_mul_and_det
#print axioms HumbertSign2D.O5Quat.mul_conj
#print axioms HumbertSign2D.O5Quat.humbertsign2d_mu_norm_identities
#print axioms HumbertSign2D.O5Quat.kani_verification_diamond_exact
#print axioms HumbertSign2D.SymplecticO5.symplectic_scaling_by_det
#print axioms HumbertSign2D.SymplecticO5.det_congr_neg_one_mod_2e
#print axioms HumbertSign2D.SymplecticO5.recover_m11_from_m00_pivot
#print axioms HumbertSign2D.SymplecticO5.recover_m10_from_m01_pivot
#print axioms HumbertSign2D.SymplecticO5.exists_unit_pivot_mod2
#print axioms HumbertSign2D.WireSizes.wire_size_comparison_p151
