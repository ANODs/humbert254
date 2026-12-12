/-
  DLPBarriers.lean
  Standalone, zero-dependency, zero-`sorry`, zero-`native_decide`, zero-custom-axiom
  Lean 4.36 formalization of algebraic degree, symmetry, group-theoretic, Hölder,
  and linear equality decision-tree sanity checks associated with five specific
  sub-sqrt(W) ECDLP attack models:
    1. Semaev-Coppersmith 1D-slice & oriented-system rational-exponent inequalities
       (checks arithmetic consequences assuming Coppersmith/Riemann-Roch degree bounds;
       does NOT formalize Semaev polynomials or Coppersmith's lattice theorem)
    2. Abstract group homomorphism vanishing & additive cocycle masking
       (checks n-torsion -> n-torsion-free vanishing and telescopic coboundary sums
       over abstract AddGrp/AddCommGrp; does NOT construct Q_p or E(F_p))
    3. Prime-modulus orbit transitivity & conditional affine-folding root counting
       (checks Z/nZ orbit transitivity via Bezout egcd and conditional counting given
       an assumed fiber/root bound; does NOT formalize elliptic-curve rational functions)
    4. Discrete l2-l3 Holder inequality (sum n_i^3)^2 <= (sum n_i^2)^3 and its FMM I/O corollary
    5. Constructive linear equality decision-tree depth lower bound >= C(B, k)
       for the abstract k-SUM problem over Z^B (via Cauchy moment-curve hyperplane avoidance)

  SCOPE NOTICE: These are self-contained finite algebraic, combinatorial, and
  model-restricted decision-tree results. They are NOT asymptotic lower bounds
  or impossibility proofs for the general Elliptic Curve Discrete Logarithm Problem (ECDLP).
-/

section DLPBarriers

-- ============================================================================
-- THEOREM 1: SEMAEV-COPPERSMITH 1D-SLICE CEILING & ORIENTED SYSTEM BARRIER
-- ============================================================================

section SemaevCoppersmith

/-- Denominator of the exact global 1D-slice Coppersmith supremum
    gamma_sym^max(m) = 2 / ((m + 1) * 2^(m - 1)) for Semaev polynomials F_{m+1}. -/
def semaevGammaDenom (m : Nat) : Nat :=
  (m + 1) * 2 ^ (m - 1)

private theorem pow2_ge_two_of_ge_one (k : Nat) (hk : k ≥ 1) : 2 ^ k ≥ 2 := by
  induction k with
  | zero => omega
  | succ k' ih =>
    cases k' with
    | zero => decide
    | succ k'' =>
      have h1 : 2 ^ (k'' + 1) ≥ 2 := ih (by omega)
      have h2 : 2 ^ (k'' + 1 + 1) = 2 ^ (k'' + 1) * 2 := Nat.pow_succ 2 (k'' + 1)
      omega

/-- Internal helper: rearranges cleared-denominator product for the 1D-slice bound. -/
private theorem semaev_1d_slice_symmetrized_derivation (m b D : Nat)
    (hSlice : m * (m + 1) * b * 2 ^ (m - 1) < 2 * D) :
    m * b * semaevGammaDenom m < 2 * D := by
  unfold semaevGammaDenom
  have hEq : m * b * ((m + 1) * 2 ^ (m - 1)) = m * (m + 1) * b * 2 ^ (m - 1) := by
    grind
  omega

/-- Theorem 1a: Global 1D-slice Coppersmith ceiling strictly below 1 for all m >= 2,
    together with exact deficit ratios at m = 3 (1/8), m = 4 (1/20), m = 7 (1/256), m = 8 (1/576). -/
theorem semaev_coppersmith_1d_slice_ceiling :
    (∀ m : Nat, m ≥ 2 → 2 < semaevGammaDenom m) ∧
    (∀ m : Nat, m ≥ 2 → 6 ≤ semaevGammaDenom m) ∧
    (semaevGammaDenom 3 = 16 ∧ 2 * 8 = semaevGammaDenom 3) ∧
    (semaevGammaDenom 4 = 40 ∧ 2 * 20 = semaevGammaDenom 4) ∧
    (semaevGammaDenom 7 = 512 ∧ 2 * 256 = semaevGammaDenom 7) ∧
    (semaevGammaDenom 8 = 1152 ∧ 2 * 576 = semaevGammaDenom 8) := by
  have h6 : ∀ m : Nat, m ≥ 2 → 6 ≤ semaevGammaDenom m := by
    intro m hm
    unfold semaevGammaDenom
    have hpow : 2 ^ (m - 1) ≥ 2 := pow2_ge_two_of_ge_one (m - 1) (by omega)
    have hmul : (m + 1) * 2 ^ (m - 1) ≥ 3 * 2 := Nat.mul_le_mul (by omega) hpow
    omega
  refine ⟨fun m hm => by have := h6 m hm; omega, h6, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide

/-- Theorem 1b: Oriented Riemann-Roch system (Phi_{m+1}, g_1, ..., g_m) empty-base barrier.
    For m >= 2 and rational exponents beta_x = bx/D, beta_y = by/D >= 0 (D > 0),
    the complete-intersection bound 3*beta_x + 2*beta_y < 1 + 12 / (m^2 * (m + 3))
    implies beta_x + beta_y < 4/5 < 1 (and < 11/18 for m >= 3). -/
theorem semaev_oriented_system_empty_base (m bx by_ D : Nat)
    (hm : m ≥ 2)
    (hBound : (3 * bx + 2 * by_) * (m ^ 2 * (m + 3)) < D * (m ^ 2 * (m + 3) + 12)) :
    5 * (bx + by_) < 4 * D ∧ bx + by_ < D := by
  let M := m ^ 2 * (m + 3)
  have hm2 : m ^ 2 ≥ 4 := by
    have : m * m ≥ 2 * 2 := Nat.mul_le_mul hm hm
    simpa [Nat.pow_succ, Nat.pow_zero] using this
  have hM : M ≥ 20 := by
    have : m ^ 2 * (m + 3) ≥ 4 * 5 := Nat.mul_le_mul hm2 (by omega)
    exact this
  have h1 : 2 * (bx + by_) * M < D * (M + 12) := by
    have hle : 2 * (bx + by_) ≤ 3 * bx + 2 * by_ := by omega
    have hmul := Nat.mul_le_mul_right M hle
    exact Nat.lt_of_le_of_lt hmul hBound
  have h5 : 5 * (2 * (bx + by_) * M) < 5 * (D * (M + 12)) :=
    Nat.mul_lt_mul_of_pos_left h1 (by omega)
  have hstep : 5 * (D * (M + 12)) ≤ 8 * D * M := by
    have h60 : 5 * (M + 12) ≤ 8 * M := by omega
    have hmul := Nat.mul_le_mul_left D h60
    have hL : 5 * (D * (M + 12)) = D * (5 * (M + 12)) := by grind
    have hR : 8 * D * M = D * (8 * M) := by grind
    omega
  have hcomb : (5 * (bx + by_)) * (2 * M) < (4 * D) * (2 * M) := by
    have hL : (5 * (bx + by_)) * (2 * M) = 5 * (2 * (bx + by_) * M) := by grind
    have hR : (4 * D) * (2 * M) = 8 * D * M := by grind
    omega
  have h45 : 5 * (bx + by_) < 4 * D := Nat.lt_of_mul_lt_mul_right hcomb
  exact ⟨h45, by omega⟩

theorem semaev_oriented_system_m3_sharper (m bx by_ D : Nat)
    (hm : m ≥ 3)
    (hBound : (3 * bx + 2 * by_) * (m ^ 2 * (m + 3)) < D * (m ^ 2 * (m + 3) + 12)) :
    18 * (bx + by_) < 11 * D := by
  let M := m ^ 2 * (m + 3)
  have hm2 : m ^ 2 ≥ 9 := by
    have : m * m ≥ 3 * 3 := Nat.mul_le_mul hm hm
    simpa [Nat.pow_succ, Nat.pow_zero] using this
  have hM : M ≥ 54 := by
    have : m ^ 2 * (m + 3) ≥ 9 * 6 := Nat.mul_le_mul hm2 (by omega)
    exact this
  have h1 : 2 * (bx + by_) * M < D * (M + 12) := by
    have hle : 2 * (bx + by_) ≤ 3 * bx + 2 * by_ := by omega
    have hmul := Nat.mul_le_mul_right M hle
    exact Nat.lt_of_le_of_lt hmul hBound
  have h9 : 9 * (2 * (bx + by_) * M) < 9 * (D * (M + 12)) :=
    Nat.mul_lt_mul_of_pos_left h1 (by omega)
  have hstep : 9 * (D * (M + 12)) ≤ 11 * D * M := by
    have h108 : 9 * (M + 12) ≤ 11 * M := by omega
    have hmul := Nat.mul_le_mul_left D h108
    have hL : 9 * (D * (M + 12)) = D * (9 * (M + 12)) := by grind
    have hR : 11 * D * M = D * (11 * M) := by grind
    omega
  have hcomb : (18 * (bx + by_)) * M < (11 * D) * M := by
    have hL : (18 * (bx + by_)) * M = 9 * (2 * (bx + by_) * M) := by grind
    have hR : (11 * D) * M = 11 * D * M := by grind
    omega
  exact Nat.lt_of_mul_lt_mul_right hcomb

end SemaevCoppersmith

-- ============================================================================
-- THEOREM 2: UNIVERSAL p-ADIC HOMOMORPHISM VANISHING & COBOUNDARY MASKING
-- ============================================================================

section PadicObstruction

/-- Minimal standalone additive group. -/
class AddGrp (G : Type) where
  zero : G
  add : G → G → G
  neg : G → G
  add_assoc : ∀ a b c : G, add (add a b) c = add a (add b c)
  zero_add : ∀ a : G, add zero a = a
  add_zero : ∀ a : G, add a zero = a
  add_left_neg : ∀ a : G, add (neg a) a = zero

/-- Minimal standalone additive abelian group. -/
class AddCommGrp (G : Type) extends AddGrp G where
  add_comm : ∀ a b : G, add a b = add b a

/-- Natural-number scalar multiplication k • g in an additive group. -/
def nsmul {G : Type} [AddGrp G] : Nat → G → G
  | 0, _ => AddGrp.zero
  | k + 1, g => AddGrp.add (nsmul k g) g

/-- Additive group homomorphism. -/
structure AddGrpHom (G M : Type) [AddGrp G] [AddGrp M] where
  toFun : G → M
  map_add : ∀ x y : G, toFun (AddGrp.add x y) = AddGrp.add (toFun x) (toFun y)

private theorem add_left_cancel {G : Type} [AddGrp G] {a b c : G}
    (h : AddGrp.add a b = AddGrp.add a c) : b = c := by
  have h1 : AddGrp.add (AddGrp.neg a) (AddGrp.add a b) =
            AddGrp.add (AddGrp.neg a) (AddGrp.add a c) := by rw [h]
  rw [← AddGrp.add_assoc, ← AddGrp.add_assoc, AddGrp.add_left_neg,
      AddGrp.zero_add, AddGrp.zero_add] at h1
  exact h1

private theorem AddGrpHom.map_zero {G M : Type} [AddGrp G] [AddGrp M] (f : AddGrpHom G M) :
    f.toFun AddGrp.zero = AddGrp.zero := by
  have h : AddGrp.add (f.toFun AddGrp.zero) (f.toFun AddGrp.zero) =
           AddGrp.add (f.toFun AddGrp.zero) AddGrp.zero := by
    rw [← f.map_add, AddGrp.zero_add, AddGrp.add_zero]
  exact add_left_cancel h

private theorem AddGrpHom.map_nsmul {G M : Type} [AddGrp G] [AddGrp M] (f : AddGrpHom G M)
    (k : Nat) (g : G) :
    f.toFun (nsmul k g) = nsmul k (f.toFun g) := by
  induction k with
  | zero => exact f.map_zero
  | succ k ih =>
    simp only [nsmul]
    rw [f.map_add, ih]

/-- Theorem 2a (Universal p-adic homomorphism vanishing):
    Every homomorphism from an n-torsion group G (e.g. E(F_p) of prime order n)
    to an n-torsion-free abelian group M (e.g. Q_p^d, Z_p, Z/p^r Z, 1 + p Z_p with gcd(n,p)=1)
    is identically zero. -/
theorem padic_hom_vanishing {G M : Type} [AddGrp G] [AddGrp M] (n : Nat)
    (hG : ∀ g : G, nsmul n g = AddGrp.zero)
    (hM : ∀ x : M, nsmul n x = AddGrp.zero → x = AddGrp.zero)
    (f : AddGrpHom G M) :
    ∀ g : G, f.toFun g = AddGrp.zero := by
  intro g
  apply hM
  rw [← f.map_nsmul, hG g, f.map_zero]

/-- Cumulative coboundary sum sum_{j=1}^{k-1} delta(j*G0, G0) along the scalar chain. -/
def coboundarySum {G M : Type} [AddGrp G] [AddGrp M]
    (delta : G → G → M) (G0 : G) : Nat → M
  | 0 => AddGrp.zero
  | 1 => AddGrp.zero
  | k + 2 => AddGrp.add (coboundarySum delta G0 (k + 1)) (delta (nsmul (k + 1) G0) G0)

/-- Theorem 2b (Exact coboundary masking):
    If F : G -> M satisfies F(0) = 0 and F(P + Q) = F(P) + F(Q) + delta(P, Q),
    then for every k : Nat, F(k*G0) = k*F(G0) + sum_{j=1}^{k-1} delta(j*G0, G0). -/
theorem padic_coboundary_masking {G M : Type} [AddGrp G] [AddCommGrp M]
    (F : G → M) (delta : G → G → M)
    (hF0 : F AddGrp.zero = AddGrp.zero)
    (hCocycle : ∀ P Q : G, F (AddGrp.add P Q) = AddGrp.add (AddGrp.add (F P) (F Q)) (delta P Q))
    (G0 : G) (k : Nat) :
    F (nsmul k G0) = AddGrp.add (nsmul k (F G0)) (coboundarySum delta G0 k) := by
  cases k with
  | zero =>
    simp only [nsmul, coboundarySum, AddGrp.add_zero]
    exact hF0
  | succ k' =>
    induction k' with
    | zero =>
      simp only [nsmul, coboundarySum, AddGrp.zero_add, AddGrp.add_zero]
    | succ m ih =>
      change F (AddGrp.add (nsmul (m + 1) G0) G0) =
        AddGrp.add (AddGrp.add (nsmul (m + 1) (F G0)) (F G0))
                   (AddGrp.add (coboundarySum delta G0 (m + 1)) (delta (nsmul (m + 1) G0) G0))
      rw [hCocycle, ih]
      rw [AddGrp.add_assoc, AddGrp.add_assoc]
      have hswap : AddGrp.add (coboundarySum delta G0 (m + 1))
                     (AddGrp.add (F G0) (delta (nsmul (m + 1) G0) G0)) =
                   AddGrp.add (F G0)
                     (AddGrp.add (coboundarySum delta G0 (m + 1)) (delta (nsmul (m + 1) G0) G0)) := by
        rw [← AddGrp.add_assoc, AddCommGrp.add_comm (coboundarySum delta G0 (m + 1)) (F G0),
            AddGrp.add_assoc]
      rw [hswap, ← AddGrp.add_assoc]

end PadicObstruction

-- ============================================================================
-- THEOREM 3: MULTI-STEP AFFINE FOLDING ROOT BOUND (TRACK 3 THEOREM 1)
-- ============================================================================

section AffineFolding

open Lean.Grind

/-- Standalone primality predicate on Nat. -/
def IsPrime (n : Nat) : Prop :=
  n ≥ 2 ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

/-- Internal helper: cross-multiplication for equality of two fractions over a field. -/
private theorem rational_gluing_cross_poly {K : Type} [Field K] (Px Qx Px' Qx' : K)
    (hQ : Qx ≠ 0) (hQ' : Qx' ≠ 0) (hEq : Px / Qx = Px' / Qx') :
    Px * Qx' - Px' * Qx = 0 := by
  grind

private theorem step_iterate_const {n : Nat} {α : Type} (hn : n > 0) (M : Nat)
    (g : Fin n → α)
    (hStep : ∀ j : Fin n, g ⟨(j.val + M) % n, Nat.mod_lt _ hn⟩ = g j) :
    ∀ t : Nat, g ⟨(t * M) % n, Nat.mod_lt _ hn⟩ = g ⟨0, hn⟩ := by
  intro t
  induction t with
  | zero => simp
  | succ t' ih =>
    have hmod : ((t' + 1) * M) % n = ((t' * M) % n + M) % n := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mod_add_mod]
    have hfin : (⟨((t' + 1) * M) % n, Nat.mod_lt _ hn⟩ : Fin n) =
                ⟨(((t' * M) % n) + M) % n, Nat.mod_lt _ hn⟩ :=
      Fin.ext hmod
    rw [hfin]
    exact (hStep ⟨(t' * M) % n, Nat.mod_lt _ hn⟩).trans ih

/-- Standalone extended Euclidean algorithm returning Bezout coefficients (u, v)
    with (a : Int) * u + (b : Int) * v = Nat.gcd a b. -/
private def egcd (a : Nat) : Nat → Int × Int
  | 0 => (1, 0)
  | b + 1 =>
    let res := egcd (b + 1) (a % (b + 1))
    (res.2, res.1 - (a / (b + 1) : Nat) * res.2)
termination_by b => b
decreasing_by
  exact Nat.mod_lt a (Nat.succ_pos b)

private theorem egcd_spec (a : Nat) : ∀ b : Nat,
    (a : Int) * (egcd a b).1 + (b : Int) * (egcd a b).2 = (Nat.gcd a b : Int)
  | 0 => by simp [egcd]
  | b + 1 => by
    unfold egcd
    have ih := egcd_spec (b + 1) (a % (b + 1))
    have hgcd : Nat.gcd a (b + 1) = Nat.gcd (b + 1) (a % (b + 1)) := by
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
    rw [hgcd, ← ih]
    have hdiv : (a : Int) = ((b + 1 : Nat) : Int) * (a / (b + 1) : Nat) + (a % (b + 1) : Nat) := by
      have := Nat.div_add_mod a (b + 1)
      omega
    grind
termination_by b => b
decreasing_by
  exact Nat.mod_lt a (Nat.succ_pos b)

private theorem coprime_mul_mod_surj (n M : Nat) (hPrime : IsPrime n) (hM : M % n ≠ 0)
    (j : Nat) : ∃ t : Nat, (t * M) % n = j % n := by
  have hn : n > 0 := by have := hPrime.1; omega
  have hgcd_dvd : Nat.gcd M n ∣ n := Nat.gcd_dvd_right M n
  have hgcd1 : Nat.gcd M n = 1 := by
    rcases hPrime.2 (Nat.gcd M n) hgcd_dvd with h1 | hn'
    · exact h1
    · exfalso
      have hdvd : n ∣ M := hn' ▸ Nat.gcd_dvd_left M n
      exact hM (Nat.mod_eq_zero_of_dvd hdvd)
  have hbez := egcd_spec M n
  rw [hgcd1] at hbez
  let u := (egcd M n).1
  let v := (egcd M n).2
  let aInt : Int := u % (n : Int)
  have haNonneg : 0 ≤ aInt := Int.emod_nonneg _ (by omega)
  let aNat : Nat := aInt.toNat
  have haCast : (aNat : Int) = aInt := Int.toNat_of_nonneg haNonneg
  refine ⟨j * aNat, ?_⟩
  have hIntEq : (((j * aNat * M : Nat) : Int)) % (n : Int) = ((j : Int)) % (n : Int) := by
    have h1 : (aInt * (M : Int)) % (n : Int) = 1 % (n : Int) := by
      have h2 : (u * (M : Int)) % (n : Int) = 1 % (n : Int) := by
        have h4 : u * (M : Int) = 1 + (-v) * (n : Int) := by grind
        rw [h4, Int.add_mul_emod_self_right]
      calc (aInt * (M : Int)) % (n : Int)
          = ((u % (n : Int)) * (M : Int)) % (n : Int) := rfl
        _ = (u * (M : Int)) % (n : Int) := by
              rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
        _ = 1 % (n : Int) := h2
    have hcast : ((j * aNat * M : Nat) : Int) = (j : Int) * (aInt * (M : Int)) := by
      push_cast [haCast]
      grind
    rw [hcast, Int.mul_emod, h1, ← Int.mul_emod, Int.mul_one]
  omega

/-- Orbit transitivity on Z/nZ for prime n and M != 0 mod n:
    both shift invariance (+ case) and reflection+evenness (- case) force g to be constant. -/
theorem prime_shift_orbit_constant {n : Nat} {α : Type}
    (hPrime : IsPrime n) (M : Nat) (hM : M % n ≠ 0) (g : Fin n → α)
    (hInv : (∀ j : Fin n, g ⟨(j.val + M) % n, Nat.mod_lt _ (by have := hPrime.1; omega)⟩ = g j) ∨
            ((∀ j : Fin n, g ⟨(n - j.val) % n, Nat.mod_lt _ (by have := hPrime.1; omega)⟩ = g j) ∧
             (∀ j : Fin n, g ⟨(M + n - j.val) % n, Nat.mod_lt _ (by have := hPrime.1; omega)⟩ = g j))) :
    ∀ j : Fin n, g j = g ⟨0, by have := hPrime.1; omega⟩ := by
  have hn : n > 0 := by have := hPrime.1; omega
  have hShift : ∀ j : Fin n, g ⟨(j.val + M) % n, Nat.mod_lt _ hn⟩ = g j := by
    rcases hInv with hPlus | ⟨hEven, hRefl⟩
    · exact hPlus
    · intro j
      have h1 := hRefl ⟨(n - j.val) % n, Nat.mod_lt _ hn⟩
      have h2 := hEven j
      have hmod : (M + n - (n - j.val) % n) % n = (j.val + M) % n := by
        by_cases hj0 : j.val = 0
        · rw [hj0]
          simp only [Nat.sub_zero, Nat.mod_self, Nat.zero_add]
          rw [Nat.add_mod_right]
        · have hlt : n - j.val < n := by omega
          rw [Nat.mod_eq_of_lt hlt]
          have hsub : M + n - (n - j.val) = j.val + M := by omega
          rw [hsub]
      have hfin : (⟨(j.val + M) % n, Nat.mod_lt _ hn⟩ : Fin n) =
                  ⟨(M + n - (n - j.val) % n) % n, Nat.mod_lt _ hn⟩ :=
        Fin.ext hmod.symm
      rw [hfin, h1, h2]
  intro j
  obtain ⟨t, ht⟩ := coprime_mul_mod_surj n M hPrime hM j.val
  have hmodj : j.val % n = j.val := Nat.mod_eq_of_lt j.isLt
  have hfin : j = ⟨(t * M) % n, Nat.mod_lt _ hn⟩ := Fin.ext (by show j.val = (t * M) % n; omega)
  rw [hfin]
  exact step_iterate_const hn M g hShift t

/-- Helper: count elements of Fin n satisfying a boolean predicate. -/
def countFin {n : Nat} (p : Fin n → Bool) : Nat :=
  (List.finRange n).countP p

private theorem countFin_true {n : Nat} : countFin (n := n) (fun _ => true) = n := by
  unfold countFin
  rw [List.countP_eq_length.mpr (by intro _ _; rfl), List.length_finRange]

/-- Theorem 3 (Affine folding root bound — algebraic core of Track 3 Theorem 1):
    Let n be prime, D a degree with 2*D < n, M != 0 (mod n), and g : Fin n -> alpha
    representing h(x(j*G)) with fiber bound |{j | g j = c}| <= 2*D and cross-polynomial
    root bound: if g(j) != g(pi(j)) for at least one j, then at most 4*D indices j
    satisfy g(j) = g(pi(j)).
    Then for both pi(j) = j + M (mod n) and pi(j) = M - j (mod n) (with g even),
    the number of glued indices is strictly <= 4*D. -/
theorem affine_folding_root_bound {n : Nat} {α : Type} [DecidableEq α]
    (hPrime : IsPrime n) (D M : Nat) (hD : 2 * D < n) (hM : M % n ≠ 0)
    (g : Fin n → α)
    (hFiber : ∀ c : α, countFin (fun j => decide (g j = c)) ≤ 2 * D)
    (pi : Fin n → Fin n)
    (hPi : (∀ j : Fin n, pi j = ⟨(j.val + M) % n, Nat.mod_lt _ (by have := hPrime.1; omega)⟩) ∨
           ((∀ j : Fin n, g ⟨(n - j.val) % n, Nat.mod_lt _ (by have := hPrime.1; omega)⟩ = g j) ∧
            ∀ j : Fin n, pi j = ⟨(M + n - j.val) % n, Nat.mod_lt _ (by have := hPrime.1; omega)⟩))
    (hRootBound : (∃ j : Fin n, g j ≠ g (pi j)) →
                  countFin (fun j => decide (g j = g (pi j))) ≤ 4 * D) :
    countFin (fun j => decide (g j = g (pi j))) ≤ 4 * D := by
  apply hRootBound
  by_cases hEx : ∃ j : Fin n, g j ≠ g (pi j)
  · exact hEx
  · exfalso
    have hAll : ∀ j : Fin n, g (pi j) = g j := by
      intro j
      by_cases hEq : g j = g (pi j)
      · exact hEq.symm
      · exact absurd ⟨j, hEq⟩ hEx
    have hInv : (∀ j : Fin n, g ⟨(j.val + M) % n, Nat.mod_lt _ (by have := hPrime.1; omega)⟩ = g j) ∨
                ((∀ j : Fin n, g ⟨(n - j.val) % n, Nat.mod_lt _ (by have := hPrime.1; omega)⟩ = g j) ∧
                 (∀ j : Fin n, g ⟨(M + n - j.val) % n, Nat.mod_lt _ (by have := hPrime.1; omega)⟩ = g j)) := by
      rcases hPi with hPlus | ⟨hEven, hMinus⟩
      · left; intro j; rw [← hPlus j]; exact hAll j
      · right; refine ⟨hEven, ?_⟩; intro j; rw [← hMinus j]; exact hAll j
    have hConst := prime_shift_orbit_constant hPrime M hM g hInv
    have hn : n > 0 := by have := hPrime.1; omega
    let c0 := g ⟨0, hn⟩
    have hCountAll : countFin (fun j => decide (g j = c0)) = n := by
      have hFun : (fun j : Fin n => decide (g j = c0)) = (fun _ => true) := by
        funext j
        simp [hConst j, c0]
      rw [hFun]
      exact countFin_true
    have hFib := hFiber c0
    omega

end AffineFolding

-- ============================================================================
-- THEOREM 4: FMM I/O LOWER BOUND (DISCRETE l2-l3 HOLDER INEQUALITY)
-- ============================================================================

section FMMIOBound

/-- Sum of squares sum_i n_i^2 (I/O cost of matrix multiplications even at omega = 2). -/
def sumSq : List Nat → Nat
  | [] => 0
  | x :: xs => x ^ 2 + sumSq xs

/-- Sum of cubes sum_i n_i^3 (total number of triples covered by n_i x n_i matmuls). -/
def sumCube : List Nat → Nat
  | [] => 0
  | x :: xs => x ^ 3 + sumCube xs

private theorem nat_le_of_sq_le_sq {a b : Nat} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_cases hlt : a ≤ b
  · exact hlt
  · have hgt : b < a := by omega
    have h1 : b * b < a * a := Nat.mul_lt_mul_of_lt_of_lt hgt hgt
    have h2 : a ^ 2 = a * a := by simp [Nat.pow_succ]
    have h3 : b ^ 2 = b * b := by simp [Nat.pow_succ]
    omega

/-- Discrete l2-l3 Holder inequality over Nat: (sum n_i^3)^2 <= (sum n_i^2)^3. -/
theorem holder_l2_l3_nat (ns : List Nat) : (sumCube ns) ^ 2 ≤ (sumSq ns) ^ 3 := by
  induction ns with
  | nil => simp [sumSq, sumCube]
  | cons a xs ih =>
    simp only [sumSq, sumCube]
    let S2 := sumSq xs
    let S3 := sumCube xs
    have hSq : (2 * S3 * a ^ 3) ^ 2 ≤ (S2 ^ 2 * a ^ 2 + S2 * a ^ 4) ^ 2 := by
      have hInt : ((S2 ^ 2 * a ^ 2 + S2 * a ^ 4 : Int)) ^ 2 - ((2 * S3 * a ^ 3 : Int)) ^ 2 =
          ((S2 ^ 2 * a ^ 2 - S2 * a ^ 4 : Int)) ^ 2 + 4 * (a : Int) ^ 6 * ((S2 : Int) ^ 3 - (S3 : Int) ^ 2) := by
        grind
      have hDiff : (0 : Int) ≤ (S2 : Int) ^ 3 - (S3 : Int) ^ 2 := by
        have : (S3 : Int) ^ 2 ≤ (S2 : Int) ^ 3 := by exact_mod_cast ih
        omega
      have hSq1 : (0 : Int) ≤ ((S2 ^ 2 * a ^ 2 - S2 * a ^ 4 : Int)) ^ 2 := by
        let z : Int := (S2 ^ 2 * a ^ 2 - S2 * a ^ 4 : Int)
        have hz : 0 ≤ z * z := by
          by_cases hpos : 0 ≤ z
          · exact Int.mul_nonneg hpos hpos
          · have hneg : 0 ≤ -z := by omega
            have hmul : 0 ≤ (-z) * (-z) := Int.mul_nonneg hneg hneg
            have heq : (-z) * (-z) = z * z := by grind
            omega
        have heq2 : z ^ 2 = z * z := by grind
        show 0 ≤ z ^ 2
        omega
      have hPow6 : (0 : Int) ≤ (a : Int) ^ 6 := by
        have : (0 : Int) ≤ (a : Int) := Int.natCast_nonneg a
        have h2 : (0 : Int) ≤ (a : Int) * (a : Int) := Int.mul_nonneg this this
        have h4 : (0 : Int) ≤ ((a : Int) * (a : Int)) * ((a : Int) * (a : Int)) := Int.mul_nonneg h2 h2
        have h6 : (0 : Int) ≤ (((a : Int) * (a : Int)) * ((a : Int) * (a : Int))) * ((a : Int) * (a : Int)) :=
          Int.mul_nonneg h4 h2
        have heq : (a : Int) ^ 6 = (((a : Int) * (a : Int)) * ((a : Int) * (a : Int))) * ((a : Int) * (a : Int)) := by
          grind
        omega
      have hTerm2 : (0 : Int) ≤ 4 * (a : Int) ^ 6 * ((S2 : Int) ^ 3 - (S3 : Int) ^ 2) :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) hPow6) hDiff
      have hIntLe : ((2 * S3 * a ^ 3 : Int)) ^ 2 ≤ ((S2 ^ 2 * a ^ 2 + S2 * a ^ 4 : Int)) ^ 2 := by
        omega
      exact_mod_cast hIntLe
    have hAMGM : 2 * S3 * a ^ 3 ≤ S2 ^ 2 * a ^ 2 + S2 * a ^ 4 := nat_le_of_sq_le_sq hSq
    have hExpL : (a ^ 3 + S3) ^ 2 = a ^ 6 + 2 * S3 * a ^ 3 + S3 ^ 2 := by grind
    have hExpR : (a ^ 2 + S2) ^ 3 = a ^ 6 + 3 * (S2 * a ^ 4) + 3 * (S2 ^ 2 * a ^ 2) + S2 ^ 3 := by grind
    have hih : S3 ^ 2 ≤ S2 ^ 3 := ih
    change (a ^ 3 + S3) ^ 2 ≤ (a ^ 2 + S2) ^ 3
    omega

/-- Theorem 4 (FMM I/O lower bound — Track 2 Gate):
    If a collection of matrix multiplications of sizes n_i covers T >= B*p triples
    (sum n_i^3 >= B*p), then even at omega = 2 the total I/O cost C = sum n_i^2 satisfies:
      (1) C^3 >= (B * p)^2  (i.e. C >= (B * p)^(2/3)),
      (2) C^6 >= B^4 * p^4,
      (3) whenever B >= 1, p >= 1, and B^4 * p > 1, we have C^6 > p^3 = (sqrt(p))^6,
          ruling out beating O(sqrt(p)) via FMM batching. -/
theorem fmm_io_lower_bound (ns : List Nat) (B p : Nat)
    (hCover : B * p ≤ sumCube ns) :
    (B * p) ^ 2 ≤ (sumSq ns) ^ 3 ∧
    B ^ 4 * p ^ 4 ≤ (sumSq ns) ^ 6 ∧
    (B ≥ 1 → p ≥ 1 → B ^ 4 * p > 1 → p ^ 3 < (sumSq ns) ^ 6) := by
  have hHolder := holder_l2_l3_nat ns
  have hSqCover : (B * p) ^ 2 ≤ (sumCube ns) ^ 2 := Nat.pow_le_pow_left hCover 2
  have h1 : (B * p) ^ 2 ≤ (sumSq ns) ^ 3 := Nat.le_trans hSqCover hHolder
  have h2 : B ^ 4 * p ^ 4 ≤ (sumSq ns) ^ 6 := by
    have hPow := Nat.pow_le_pow_left h1 2
    have hL : ((B * p) ^ 2) ^ 2 = B ^ 4 * p ^ 4 := by grind
    have hR : ((sumSq ns) ^ 3) ^ 2 = (sumSq ns) ^ 6 := by grind
    omega
  refine ⟨h1, h2, ?_⟩
  intro _ hp hBp
  have hp3_pos : p ^ 3 > 0 := Nat.pow_pos hp
  have hStrict : p ^ 3 < B ^ 4 * p ^ 4 := by
    have hmul := Nat.mul_lt_mul_of_pos_right hBp hp3_pos
    have hL : 1 * p ^ 3 = p ^ 3 := Nat.one_mul _
    have hR : (B ^ 4 * p) * p ^ 3 = B ^ 4 * p ^ 4 := by grind
    omega
  omega

end FMMIOBound

-- ============================================================================
-- THEOREM 5: KLM EQUALITY DECISION TREE LOWER BOUND >= C(B, k)
-- ============================================================================

section KLMEqualityTree

/-- Integer vector in Z^n. -/
abbrev Vec (n : Nat) := Fin n → Int

/-- Dot product sum_{i=0}^{n-1} u_i * v_i. -/
def dotAux {n : Nat} (u v : Vec n) : (m : Nat) → m ≤ n → Int
  | 0, _ => 0
  | m + 1, hm => dotAux u v m (by omega) + u ⟨m, hm⟩ * v ⟨m, hm⟩

def dot {n : Nat} (u v : Vec n) : Int :=
  dotAux u v n (Nat.le_refl n)

/-- Equality decision tree querying linear forms <q, x> = 0. -/
inductive EqTree (n : Nat) where
  | leaf (ans : Bool) : EqTree n
  | node (q : Vec n) (yes no : EqTree n) : EqTree n

def EqTree.depth {n : Nat} : EqTree n → Nat
  | .leaf _ => 0
  | .node _ y r => 1 + max y.depth r.depth

def EqTree.eval {n : Nat} : EqTree n → Vec n → Bool
  | .leaf b, _ => b
  | .node q y r, x => if dot q x = 0 then y.eval x else r.eval x

/-- Two vectors are proportional if some nontrivial integer linear combination vanishes. -/
def Proportional {n : Nat} (u v : Vec n) : Prop :=
  ∃ a b : Int, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ i : Fin n, a * u i = b * v i

/-- Nonzero vector predicate. -/
def Nonzero {n : Nat} (v : Vec n) : Prop :=
  ∃ i : Fin n, v i ≠ 0

private def vecMaxAbsAux {n : Nat} (v : Vec n) : (m : Nat) → m ≤ n → Nat
  | 0, _ => 0
  | m + 1, hm => max (vecMaxAbsAux v m (by omega)) (v ⟨m, hm⟩).natAbs

private def vecMaxAbs {n : Nat} (v : Vec n) : Nat :=
  vecMaxAbsAux v n (Nat.le_refl n)

private theorem natAbs_le_vecMaxAbsAux {n : Nat} (v : Vec n) (m : Nat) (hm : m ≤ n)
    (i : Fin n) (hi : i.val < m) : (v i).natAbs ≤ vecMaxAbsAux v m hm := by
  induction m with
  | zero => omega
  | succ m' ih =>
    simp only [vecMaxAbsAux]
    by_cases hEq : i.val = m'
    · have hfin : i = ⟨m', hm⟩ := Fin.ext hEq
      rw [hfin]
      exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega) (by omega)) (Nat.le_max_left _ _)

private theorem natAbs_le_vecMaxAbs {n : Nat} (v : Vec n) (i : Fin n) :
    (v i).natAbs ≤ vecMaxAbs v :=
  natAbs_le_vecMaxAbsAux v n (Nat.le_refl n) i i.isLt

private def listMaxAbs {n : Nat} : List (Vec n) → Nat
  | [] => 0
  | v :: vs => max (vecMaxAbs v) (listMaxAbs vs)

private theorem vecMaxAbs_le_listMaxAbs {n : Nat} {v : Vec n} {vs : List (Vec n)}
    (hv : v ∈ vs) : vecMaxAbs v ≤ listMaxAbs vs := by
  induction vs with
  | nil => cases hv
  | cons w ws ih =>
    simp only [listMaxAbs]
    rcases List.mem_cons.mp hv with rfl | hmem
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

private theorem dotAux_moment_bound {n : Nat} (v : Vec n) (t : Nat) (ht : t ≥ 2)
    (hBound : ∀ i : Fin n, (v i).natAbs ≤ t - 1)
    (m : Nat) (hm : m ≤ n) :
    (dotAux v (fun i => (t : Int) ^ i.val) m hm).natAbs ≤ t ^ m - 1 := by
  induction m with
  | zero => simp [dotAux]
  | succ m' ih =>
    simp only [dotAux]
    have hprev := ih (by omega)
    have hcoeff : (v ⟨m', hm⟩).natAbs ≤ t - 1 := hBound ⟨m', hm⟩
    have hterm : (v ⟨m', hm⟩ * (t : Int) ^ m').natAbs ≤ (t - 1) * t ^ m' := by
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      exact Nat.mul_le_mul_right (t ^ m') hcoeff
    have htri := Int.natAbs_add_le (dotAux v (fun i => (t : Int) ^ i.val) m' (by omega))
                                   (v ⟨m', hm⟩ * (t : Int) ^ m')
    have hpow_pos : t ^ m' ≥ 1 := Nat.pow_pos (by omega)
    have hsum : (t ^ m' - 1) + (t - 1) * t ^ m' = t ^ (m' + 1) - 1 := by
      have h1 : (t - 1) * t ^ m' + t ^ m' = t * t ^ m' := by
        have := Nat.add_mul (t - 1) 1 (t ^ m')
        rw [Nat.sub_add_cancel (by omega), Nat.one_mul] at this
        exact this.symm
      have h2 : t * t ^ m' = t ^ (m' + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      omega
    omega

private theorem dotAux_eq_of_zero_above {n : Nat} (v w : Vec n) (d m : Nat)
    (hm : m ≤ n) (hd : d ≤ m)
    (hZero : ∀ i : Fin n, d ≤ i.val → i.val < m → v i = 0) :
    dotAux v w m hm = dotAux v w d (by omega) := by
  induction m with
  | zero =>
    have : d = 0 := by omega
    subst this; rfl
  | succ m' ih =>
    by_cases hdm : d ≤ m'
    · simp only [dotAux]
      have hz : v ⟨m', hm⟩ = 0 := hZero ⟨m', hm⟩ (by show d ≤ m'; omega) (by show m' < m' + 1; omega)
      rw [hz, Int.zero_mul, Int.add_zero]
      exact ih (by omega) hdm (fun i h1 h2 => hZero i h1 (by omega))
    · have : d = m' + 1 := by omega
      subst this; rfl

private theorem exists_top_nonzero {n : Nat} (v : Vec n) (hNz : Nonzero v) :
    ∃ d : Fin n, v d ≠ 0 ∧ ∀ i : Fin n, d.val < i.val → v i = 0 := by
  have aux : ∀ m : Nat, m ≤ n → (∃ i : Fin n, i.val < m ∧ v i ≠ 0) →
      ∃ d : Fin n, d.val < m ∧ v d ≠ 0 ∧ ∀ i : Fin n, d.val < i.val → i.val < m → v i = 0 := by
    intro m hm
    induction m with
    | zero => intro ⟨i, hi, _⟩; omega
    | succ m' ih =>
      intro hEx
      by_cases hTop : v ⟨m', hm⟩ ≠ 0
      · exact ⟨⟨m', hm⟩, Nat.lt_succ_self m', hTop, fun i h1 h2 => by
          have h1' : m' < i.val := h1; omega⟩
      · have hZeroTop : v ⟨m', hm⟩ = 0 := by
          by_cases hEq : v ⟨m', hm⟩ = 0
          · exact hEq
          · exact absurd hEq hTop
        have hPrev : ∃ i : Fin n, i.val < m' ∧ v i ≠ 0 := by
          rcases hEx with ⟨i, hi, hne⟩
          by_cases heq : i.val = m'
          · exfalso; exact hne (by have : i = ⟨m', hm⟩ := Fin.ext heq; rw [this]; exact hZeroTop)
          · exact ⟨i, by omega, hne⟩
        rcases ih (by omega) hPrev with ⟨d, hd, hdnz, hmax⟩
        refine ⟨d, by omega, hdnz, fun i h1 h2 => ?_⟩
        by_cases heq : i.val = m'
        · have : i = ⟨m', hm⟩ := Fin.ext heq; rw [this]; exact hZeroTop
        · exact hmax i h1 (by omega)
  rcases hNz with ⟨i0, hi0⟩
  rcases aux n (Nat.le_refl n) ⟨i0, i0.isLt, hi0⟩ with ⟨d, _, hdnz, hmax⟩
  exact ⟨d, hdnz, fun i hi => hmax i hi i.isLt⟩

/-- Constructive hyperplane avoidance over Z^n using the moment curve x(t) = (1, t, ..., t^(n-1))
    and Cauchy's bound: no finite list of nonzero hyperplanes covers Z^n. -/
theorem cauchy_avoid_hyperplanes {n : Nat} (vs : List (Vec n))
    (hNz : ∀ v ∈ vs, Nonzero v) :
    ∃ x : Vec n, ∀ v ∈ vs, dot v x ≠ 0 := by
  let t : Nat := listMaxAbs vs + 2
  have ht : t ≥ 2 := by omega
  let x : Vec n := fun i => (t : Int) ^ i.val
  refine ⟨x, fun v hv => ?_⟩
  obtain ⟨d, hdnz, htop⟩ := exists_top_nonzero v (hNz v hv)
  have hBound : ∀ i : Fin n, (v i).natAbs ≤ t - 1 := by
    intro i
    have h1 := natAbs_le_vecMaxAbs v i
    have h2 := vecMaxAbs_le_listMaxAbs hv
    omega
  have hDotEq : dot v x = dotAux v x d.val (by omega) + v d * (t : Int) ^ d.val := by
    unfold dot
    rw [dotAux_eq_of_zero_above v x (d.val + 1) n (Nat.le_refl n) d.isLt
          (fun i h1 _ => htop i (by omega))]
    simp only [dotAux, x]
  have hTail : (dotAux v x d.val (by omega)).natAbs ≤ t ^ d.val - 1 :=
    dotAux_moment_bound v t ht hBound d.val (by omega)
  have hLead : (v d * (t : Int) ^ d.val).natAbs ≥ t ^ d.val := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    have hvd1 : (v d).natAbs ≥ 1 := by
      have : (v d).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hdnz
      omega
    have := Nat.mul_le_mul_right (t ^ d.val) hvd1
    simpa using this
  have hPowPos : t ^ d.val ≥ 1 := Nat.pow_pos (by omega)
  intro hZero
  rw [hDotEq] at hZero
  have hNeg : dotAux v x d.val (by omega) = -(v d * (t : Int) ^ d.val) := by omega
  have hAbsEq : (dotAux v x d.val (by omega)).natAbs = (v d * (t : Int) ^ d.val).natAbs := by
    rw [hNeg, Int.natAbs_neg]
  omega

private theorem dotAux_linear {n : Nat} (u v w : Vec n) (a b : Int) (m : Nat) (hm : m ≤ n) :
    dotAux (fun i => a * u i - b * v i) w m hm =
    a * dotAux u w m hm - b * dotAux v w m hm := by
  induction m with
  | zero => simp [dotAux]
  | succ m' ih =>
    simp only [dotAux]
    rw [ih (by omega)]
    grind

private theorem dotAux_proj {n : Nat} (q L y : Vec n) (p : Fin n) (m : Nat) (hm : m ≤ n) :
    dotAux q (fun i => L p * y i - (if i = p then dot L y else 0)) m hm =
    L p * dotAux q y m hm - (if p.val < m then q p * dot L y else 0) := by
  induction m with
  | zero => simp [dotAux]
  | succ m' ih =>
    simp only [dotAux]
    rw [ih (by omega)]
    by_cases hEq : p.val = m'
    · have hfin : (⟨m', hm⟩ : Fin n) = p := Fin.ext hEq.symm
      have hlt1 : ¬ (p.val < m') := by omega
      have hlt2 : p.val < m' + 1 := by omega
      simp only [hfin, ite_true, hlt1, hlt2, ite_false]
      grind
    · have hne : (⟨m', hm⟩ : Fin n) ≠ p := fun h => hEq (congrArg Fin.val h).symm
      have hiff : (p.val < m' + 1) ↔ (p.val < m') := by omega
      simp only [hne, ite_false, hiff]
      grind

/-- Given a nonzero form L and a list of queries qs none of which is proportional to L,
    construct x in Z^n on the hyperplane <L, x> = 0 that avoids every query <q, x> != 0. -/
theorem hyperplane_witness {n : Nat} (L : Vec n) (hL : Nonzero L)
    (qs : List (Vec n)) (hNotProp : ∀ q ∈ qs, ¬ Proportional q L) :
    ∃ x : Vec n, dot L x = 0 ∧ ∀ q ∈ qs, dot q x ≠ 0 := by
  obtain ⟨p, hp⟩ := hL
  let c : Int := L p
  let projVec : Vec n → Vec n := fun q i => c * q i - q p * L i
  let qs' : List (Vec n) := qs.map projVec
  have hNz' : ∀ v ∈ qs', Nonzero v := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨q, hq, rfl⟩
    by_cases hEx : ∃ i : Fin n, projVec q i ≠ 0
    · exact hEx
    · exfalso
      apply hNotProp q hq
      refine ⟨c, q p, Or.inl hp, fun i => ?_⟩
      have h0 : projVec q i = 0 := by
        by_cases hne : projVec q i = 0
        · exact hne
        · exact absurd ⟨i, hne⟩ hEx
      dsimp only [projVec] at h0
      omega
  obtain ⟨y, hy⟩ := cauchy_avoid_hyperplanes qs' hNz'
  let x : Vec n := fun i => c * y i - if i = p then dot L y else 0
  have hDotProj : ∀ q : Vec n, dot q x = dot (projVec q) y := by
    intro q
    unfold dot
    rw [dotAux_proj q L y p n (Nat.le_refl n)]
    rw [ite_eq_left_iff.mpr (fun h => absurd p.isLt h)]
    rw [dotAux_linear q L y c (q p) n (Nat.le_refl n)]
    rfl
  refine ⟨x, ?_, ?_⟩
  · rw [hDotProj L]
    have hZero : dot (projVec L) y = 0 := by
      unfold dot
      rw [dotAux_linear L L y c (L p) n (Nat.le_refl n)]
      dsimp only [c]
      omega
    exact hZero
  · intro q hq
    rw [hDotProj q]
    exact hy (projVec q) (List.mem_map.mpr ⟨q, hq, rfl⟩)

/-- Adversary path following the "no" branch on every nonzero query and "yes" on zero queries.
    Returns (list of nonzero queries taken as "no", leaf answer). -/
noncomputable def adversaryPath {n : Nat} : EqTree n → List (Vec n) × Bool
  | .leaf b => ([], b)
  | .node q y r =>
      haveI := Classical.propDecidable (Nonzero q)
      if Nonzero q then
        let res := adversaryPath r
        (q :: res.1, res.2)
      else
        adversaryPath y

private theorem adversaryPath_length_le_depth {n : Nat} (T : EqTree n) :
    (adversaryPath T).1.length ≤ T.depth := by
  induction T with
  | leaf b => simp [adversaryPath, EqTree.depth]
  | node q y r ihy ihr =>
    simp only [adversaryPath, EqTree.depth]
    split
    · simp only [List.length_cons]
      omega
    · omega

private theorem adversaryPath_eval_eq {n : Nat} (T : EqTree n) (x : Vec n)
    (hAvoid : ∀ q ∈ (adversaryPath T).1, dot q x ≠ 0) :
    T.eval x = (adversaryPath T).2 := by
  induction T with
  | leaf b => simp [adversaryPath, EqTree.eval]
  | node q y r ihy ihr =>
    simp only [adversaryPath] at hAvoid ⊢
    split at hAvoid
    · rename_i hNz
      simp only [hNz, ite_true]
      have hq : dot q x ≠ 0 := hAvoid q (by simp)
      have hr : ∀ q' ∈ (adversaryPath r).1, dot q' x ≠ 0 :=
        fun q' hq' => hAvoid q' (by simp [hq'])
      simp only [EqTree.eval, hq, ite_false]
      exact ihr hr
    · rename_i hZero
      simp only [hZero, ite_false]
      have hq0 : dot q x = 0 := by
        have hAllZero : ∀ i : Fin n, q i = 0 := by
          intro i
          by_cases hi : q i = 0
          · exact hi
          · exact absurd ⟨i, hi⟩ hZero
        have aux : ∀ m (hm : m ≤ n), dotAux q x m hm = 0 := by
          intro m hm
          induction m with
          | zero => rfl
          | succ m' ih => simp [dotAux, hAllZero ⟨m', hm⟩, ih (by omega)]
        exact aux n (Nat.le_refl n)
      simp only [EqTree.eval, hq0, ite_true]
      exact ihy hAvoid

private theorem adversaryPath_all_nonzero {n : Nat} (T : EqTree n) :
    ∀ q ∈ (adversaryPath T).1, Nonzero q := by
  induction T with
  | leaf _ => intro q hq; cases hq
  | node q y r ihy ihr =>
    simp only [adversaryPath]
    split
    · rename_i hNz
      intro q' hq'
      rcases List.mem_cons.mp hq' with rfl | hmem
      · exact hNz
      · exact ihr q' hmem
    · exact ihy

private theorem proportional_symm {n : Nat} {u v : Vec n} (h : Proportional u v) :
    Proportional v u := by
  rcases h with ⟨a, b, hab, hEq⟩
  exact ⟨b, a, hab.symm, fun i => (hEq i).symm⟩

private theorem proportional_nonzero_coeffs {n : Nat} {u v : Vec n}
    (hu : Nonzero u) (hv : Nonzero v) {a b : Int} (hab : a ≠ 0 ∨ b ≠ 0)
    (hEq : ∀ i : Fin n, a * u i = b * v i) : a ≠ 0 ∧ b ≠ 0 := by
  constructor
  · intro ha
    have hb : b ≠ 0 := by rcases hab with h | h; exact absurd ha h; exact h
    rcases hv with ⟨i0, hi0⟩
    have h0 := hEq i0
    rw [ha, Int.zero_mul] at h0
    rcases Int.mul_eq_zero.mp h0.symm with h | h
    · exact hb h
    · exact hi0 h
  · intro hb
    have ha : a ≠ 0 := by rcases hab with h | h; exact h; exact absurd hb h
    rcases hu with ⟨i0, hi0⟩
    have h0 := hEq i0
    rw [hb, Int.zero_mul] at h0
    rcases Int.mul_eq_zero.mp h0 with h | h
    · exact ha h
    · exact hi0 h

private theorem proportional_trans {n : Nat} {u v w : Vec n}
    (hu : Nonzero u) (hv : Nonzero v) (hw : Nonzero w)
    (h1 : Proportional u v) (h2 : Proportional v w) :
    Proportional u w := by
  rcases h1 with ⟨a1, b1, hab1, hEq1⟩
  rcases h2 with ⟨a2, b2, hab2, hEq2⟩
  have ⟨ha1, _⟩ := proportional_nonzero_coeffs hu hv hab1 hEq1
  have ⟨ha2, _⟩ := proportional_nonzero_coeffs hv hw hab2 hEq2
  refine ⟨a1 * a2, b1 * b2, Or.inl (Int.mul_ne_zero ha1 ha2), fun i => ?_⟩
  have hi1 := hEq1 i
  have hi2 := hEq2 i
  calc (a1 * a2) * u i = a2 * (a1 * u i) := by grind
    _ = a2 * (b1 * v i) := by rw [hi1]
    _ = b1 * (a2 * v i) := by grind
    _ = b1 * (b2 * w i) := by rw [hi2]
    _ = (b1 * b2) * w i := by grind

/-- Pigeonhole on lists: if every element of Ls is proportional to some nonzero element of qs,
    and Ls are nonzero and pairwise non-proportional, then Ls.length <= qs.length. -/
private theorem pigeonhole_nonprop {n : Nat} (Ls qs : List (Vec n))
    (hNz : ∀ L ∈ Ls, Nonzero L)
    (hqsNz : ∀ q ∈ qs, Nonzero q)
    (hPair : Ls.Pairwise (fun u v => ¬ Proportional u v))
    (hHit : ∀ L ∈ Ls, ∃ q ∈ qs, Proportional q L) :
    Ls.length ≤ qs.length := by
  induction Ls generalizing qs with
  | nil => exact Nat.zero_le _
  | cons L Ls' ih =>
    simp only [List.pairwise_cons] at hPair
    rcases hHit L (by simp) with ⟨q, hqMem, hqProp⟩
    haveI : DecidableEq (Vec n) := fun x y => Classical.propDecidable (x = y)
    let qs' := qs.erase q
    have hLen : qs'.length + 1 = qs.length := by
      have h1 : qs'.length = qs.length - 1 := List.length_erase_of_mem hqMem
      have hpos : qs.length ≥ 1 := List.length_pos_of_mem hqMem
      omega
    have hqs'Nz : ∀ q' ∈ qs', Nonzero q' :=
      fun q' hq' => hqsNz q' (List.mem_of_mem_erase hq')
    have hHit' : ∀ L' ∈ Ls', ∃ q' ∈ qs', Proportional q' L' := by
      intro L' hL'
      rcases hHit L' (by simp [hL']) with ⟨q', hq'Mem, hq'Prop⟩
      by_cases hqq' : q' = q
      · exfalso
        rw [hqq'] at hq'Prop
        have hPropLL' : Proportional L L' :=
          proportional_trans (hNz L (by simp)) (hqsNz q hqMem) (hNz L' (by simp [hL']))
            (proportional_symm hqProp) hq'Prop
        exact hPair.1 L' hL' hPropLL'
      · exact ⟨q', (List.mem_erase_of_ne hqq').mpr hq'Mem, hq'Prop⟩
    have hSub := ih qs' (fun L' hL' => hNz L' (by simp [hL'])) hqs'Nz hPair.2 hHit'
    simp only [List.length_cons]
    omega

/-- Theorem 5a (Abstract KLM equality decision tree lower bound):
    Any equality decision tree over Z^n that correctly decides whether some form in Ls
    vanishes on x (for a list Ls of nonzero, pairwise non-proportional linear forms)
    must have depth >= Ls.length. -/
theorem klm_equality_tree_lower_bound {n : Nat} (Ls : List (Vec n))
    (hNz : ∀ L ∈ Ls, Nonzero L)
    (hPair : Ls.Pairwise (fun u v => ¬ Proportional u v))
    (T : EqTree n)
    (hCorrect : ∀ x : Vec n, T.eval x = true ↔ ∃ L ∈ Ls, dot L x = 0) :
    Ls.length ≤ T.depth := by
  let qs := (adversaryPath T).1
  have hqsLen : qs.length ≤ T.depth := adversaryPath_length_le_depth T
  have hqsNz : ∀ q ∈ qs, Nonzero q := adversaryPath_all_nonzero T
  suffices hLsLe : Ls.length ≤ qs.length by omega
  by_cases hAllHit : ∀ L ∈ Ls, ∃ q ∈ qs, Proportional q L
  · exact pigeonhole_nonprop Ls qs hNz hqsNz hPair hAllHit
  · exfalso
    -- There exists an unqueried witness form L* in Ls not proportional to any q in qs
    have hUnqueried : ∃ L ∈ Ls, ∀ q ∈ qs, ¬ Proportional q L := by
      by_cases hEx : ∃ L ∈ Ls, ∀ q ∈ qs, ¬ Proportional q L
      · exact hEx
      · exfalso
        apply hAllHit
        intro L hL
        by_cases hQ : ∃ q ∈ qs, Proportional q L
        · exact hQ
        · exfalso
          apply hEx
          exact ⟨L, hL, fun q hq hProp => hQ ⟨q, hq, hProp⟩⟩
    obtain ⟨Lstar, hLstarMem, hLstarNotProp⟩ := hUnqueried
    -- Construct x0 avoiding all queries qs AND all target forms Ls (so T.eval x0 = false)
    have hAllNz : ∀ v ∈ qs ++ Ls, Nonzero v := by
      intro v hv
      rcases List.mem_append.mp hv with h | h
      · exact hqsNz v h
      · exact hNz v h
    obtain ⟨x0, hx0⟩ := cauchy_avoid_hyperplanes (qs ++ Ls) hAllNz
    have hx0_qs : ∀ q ∈ qs, dot q x0 ≠ 0 := fun q hq => hx0 q (List.mem_append_left Ls hq)
    have hx0_Ls : ∀ L ∈ Ls, dot L x0 ≠ 0 := fun L hL => hx0 L (List.mem_append_right qs hL)
    -- Construct x1 on hyperplane <Lstar, x1> = 0 avoiding all queries qs (so T.eval x1 = true)
    obtain ⟨x1, hx1_L, hx1_qs⟩ := hyperplane_witness Lstar (hNz Lstar hLstarMem) qs hLstarNotProp
    -- Both x0 and x1 follow the exact same adversary path!
    have heval0 : T.eval x0 = (adversaryPath T).2 := adversaryPath_eval_eq T x0 hx0_qs
    have heval1 : T.eval x1 = (adversaryPath T).2 := adversaryPath_eval_eq T x1 hx1_qs
    have hTrue1 : T.eval x1 = true := (hCorrect x1).mpr ⟨Lstar, hLstarMem, hx1_L⟩
    have hTrue0 : T.eval x0 = true := by rw [heval0, ← heval1, hTrue1]
    obtain ⟨L0, hL0Mem, hL0Zero⟩ := (hCorrect x0).mp hTrue0
    exact hx0_Ls L0 hL0Mem hL0Zero

-- Instantiate Theorem 5a with the C(B, k) distinct k-subset sum linear forms!

/-- Standalone binomial coefficient C(n, k). -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- All k-subsets of {0, ..., n - 1}, represented as indicator lists of Booleans of length n
    with exactly k `true` entries. -/
def kSubsets : (n k : Nat) → List (List Bool)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, 0 => [List.replicate (n + 1) false]
  | n + 1, k + 1 =>
      (kSubsets n k).map (fun s => true :: s) ++
      (kSubsets n (k + 1)).map (fun s => false :: s)

private theorem kSubsets_length (n k : Nat) : (kSubsets n k).length = binom n k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [kSubsets, binom]
  | succ n ih =>
    cases k with
    | zero => simp [kSubsets, binom]
    | succ k' =>
      simp [kSubsets, binom, List.length_append, List.length_map, ih k', ih (k' + 1)]

private theorem kSubsets_mem_length {n k : Nat} {s : List Bool} (hs : s ∈ kSubsets n k) :
    s.length = n := by
  induction n generalizing k s with
  | zero =>
    cases k with
    | zero => simp [kSubsets] at hs; subst hs; rfl
    | succ _ => simp [kSubsets] at hs
  | succ n ih =>
    cases k with
    | zero =>
      simp [kSubsets] at hs; subst hs; simp
    | succ k' =>
      simp only [kSubsets, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · simp [ih ht]
      · simp [ih ht]

private theorem count_true_replicate_false (m : Nat) :
    (List.replicate m false).count true = 0 := by
  induction m with
  | zero => rfl
  | succ m' ih => simp [List.replicate, ih]

private theorem kSubsets_mem_count {n k : Nat} {s : List Bool} (hs : s ∈ kSubsets n k) :
    s.count true = k := by
  induction n generalizing k s with
  | zero =>
    cases k with
    | zero => simp [kSubsets] at hs; subst hs; rfl
    | succ _ => simp [kSubsets] at hs
  | succ n ih =>
    cases k with
    | zero =>
      simp [kSubsets] at hs; subst hs
      exact count_true_replicate_false (n + 1)
    | succ k' =>
      simp only [kSubsets, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · simp [ih ht]
      · simp [ih ht]

private theorem kSubsets_nodup (n k : Nat) : (kSubsets n k).Pairwise (· ≠ ·) := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [kSubsets]
  | succ n ih =>
    cases k with
    | zero => simp [kSubsets]
    | succ k' =>
      simp only [kSubsets, List.pairwise_append]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.pairwise_map]
        exact (ih k').imp (fun h heq => h (List.cons.inj heq).2)
      · rw [List.pairwise_map]
        exact (ih (k' + 1)).imp (fun h heq => h (List.cons.inj heq).2)
      · intro a ha b hb heq
        rcases List.mem_map.mp ha with ⟨s, _, rfl⟩
        rcases List.mem_map.mp hb with ⟨t, _, rfl⟩
        cases heq

/-- Convert a Boolean indicator list into a 0/1 linear form vector in Z^B. -/
def indicatorVec (B : Nat) (s : List Bool) : Vec B :=
  fun i => if s.getD i.val false then 1 else 0

/-- All C(B, k) k-tuple sum linear forms over Z^B. -/
def kSubsetForms (B k : Nat) : List (Vec B) :=
  (kSubsets B k).map (indicatorVec B)

private theorem exists_true_of_count_pos (s : List Bool) (h : s.count true ≥ 1) :
    ∃ idx : Nat, idx < s.length ∧ s.getD idx false = true := by
  induction s with
  | nil => simp at h
  | cons b tl ih =>
    cases b with
    | true => exact ⟨0, by simp, rfl⟩
    | false =>
      have htl : tl.count true ≥ 1 := by
        have heq : (false :: tl).count true = tl.count true := by simp
        omega
      obtain ⟨idx, hlt, hval⟩ := ih htl
      exact ⟨idx + 1, by simp; omega, hval⟩

private theorem exists_diff_of_ne_same_count (s t : List Bool)
    (hlen : s.length = t.length) (hcnt : s.count true = t.count true) (hne : s ≠ t) :
    (∃ i : Nat, i < s.length ∧ s.getD i false = true ∧ t.getD i false = false) ∧
    (∃ j : Nat, j < s.length ∧ s.getD j false = false ∧ t.getD j false = true) := by
  have aux : ∀ (s t : List Bool), s.length = t.length →
      (s.count true + (List.zip s t).count (false, true) =
       t.count true + (List.zip s t).count (true, false)) ∧
      ((true, false) ∈ List.zip s t →
        ∃ i, i < s.length ∧ s.getD i false = true ∧ t.getD i false = false) ∧
      ((false, true) ∈ List.zip s t →
        ∃ j, j < s.length ∧ s.getD j false = false ∧ t.getD j false = true) ∧
      (s ≠ t → (true, false) ∈ List.zip s t ∨ (false, true) ∈ List.zip s t) := by
    intro s
    induction s with
    | nil =>
      intro t ht
      cases t with
      | nil => simp
      | cons _ _ => simp at ht
    | cons a s' ih =>
      intro t ht
      cases t with
      | nil => simp at ht
      | cons b t' =>
        simp only [List.length_cons] at ht
        rcases ih t' (by omega) with ⟨hbal, htf, hft, hne'⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · cases a <;> cases b <;> simp [List.zip_cons_cons] <;> omega
        · intro hmem
          cases a <;> cases b <;> simp [List.zip_cons_cons] at hmem
          · obtain ⟨i, hi, hs, ht'⟩ := htf hmem; exact ⟨i + 1, by simp; omega, hs, ht'⟩
          · obtain ⟨i, hi, hs, ht'⟩ := htf hmem; exact ⟨i + 1, by simp; omega, hs, ht'⟩
          · exact ⟨0, by simp, rfl, rfl⟩
          · obtain ⟨i, hi, hs, ht'⟩ := htf hmem; exact ⟨i + 1, by simp; omega, hs, ht'⟩
        · intro hmem
          cases a <;> cases b <;> simp [List.zip_cons_cons] at hmem
          · obtain ⟨j, hj, hs, ht'⟩ := hft hmem; exact ⟨j + 1, by simp; omega, hs, ht'⟩
          · exact ⟨0, by simp, rfl, rfl⟩
          · obtain ⟨j, hj, hs, ht'⟩ := hft hmem; exact ⟨j + 1, by simp; omega, hs, ht'⟩
          · obtain ⟨j, hj, hs, ht'⟩ := hft hmem; exact ⟨j + 1, by simp; omega, hs, ht'⟩
        · intro hneq
          cases a <;> cases b <;> simp [List.zip_cons_cons]
          · exact hne' (fun h => hneq (by rw [h]))
          · exact hne' (fun h => hneq (by rw [h]))
  rcases aux s t hlen with ⟨hbal, htf, hft, hne'⟩
  have hOr := hne' hne
  have htfPos : (List.zip s t).count (true, false) > 0 := by
    rcases hOr with h | h
    · exact List.count_pos_iff.mpr h
    · have : (List.zip s t).count (false, true) > 0 := List.count_pos_iff.mpr h
      omega
  have hftPos : (List.zip s t).count (false, true) > 0 := by omega
  exact ⟨htf (List.count_pos_iff.mp htfPos), hft (List.count_pos_iff.mp hftPos)⟩

/-- Theorem 5b (KLM k-tuple zero-sum equality tree lower bound):
    For any 1 <= k <= B, any equality decision tree over Z^B deciding whether
    some k-tuple sum sum_{i in S} x_i equals 0 (over all C(B, k) k-subsets S)
    requires depth >= C(B, k). -/
theorem klm_ksum_equality_tree_lower_bound (B k : Nat) (hk1 : 1 ≤ k)
    (T : EqTree B)
    (hCorrect : ∀ x : Vec B, T.eval x = true ↔ ∃ L ∈ kSubsetForms B k, dot L x = 0) :
    binom B k ≤ T.depth := by
  have hLen : (kSubsetForms B k).length = binom B k := by
    unfold kSubsetForms
    rw [List.length_map, kSubsets_length]
  rw [← hLen]
  refine klm_equality_tree_lower_bound (kSubsetForms B k) ?_ ?_ T hCorrect
  · intro L hL
    rcases List.mem_map.mp hL with ⟨s, hs, rfl⟩
    have hslen := kSubsets_mem_length hs
    have hscnt := kSubsets_mem_count hs
    obtain ⟨idx, hlt, hval⟩ := exists_true_of_count_pos s (by omega)
    refine ⟨⟨idx, by omega⟩, ?_⟩
    show (if s.getD idx false then (1 : Int) else 0) ≠ 0
    rw [hval]
    decide
  · unfold kSubsetForms
    rw [List.pairwise_map]
    have hnd := kSubsets_nodup B k
    refine List.Pairwise.imp_of_mem ?_ hnd
    intro s t hs ht hne hProp
    have hslen := kSubsets_mem_length hs
    have htlen := kSubsets_mem_length ht
    have hscnt := kSubsets_mem_count hs
    have htcnt := kSubsets_mem_count ht
    obtain ⟨⟨i, hi, hsi, hti⟩, ⟨j, hj, hsj, htj⟩⟩ :=
      exists_diff_of_ne_same_count s t (by omega) (by omega) hne
    rcases hProp with ⟨a, b, hab, hEq⟩
    have h1 := hEq ⟨i, by omega⟩
    have h2 := hEq ⟨j, by omega⟩
    change a * (if s.getD i false then (1 : Int) else 0) =
           b * (if t.getD i false then (1 : Int) else 0) at h1
    change a * (if s.getD j false then (1 : Int) else 0) =
           b * (if t.getD j false then (1 : Int) else 0) at h2
    rw [hsi, hti] at h1
    rw [hsj, htj] at h2
    simp at h1 h2
    omega

end KLMEqualityTree

end DLPBarriers

-- Verify ZERO custom axioms and ZERO sorryAx!
#print axioms semaev_coppersmith_1d_slice_ceiling
#print axioms semaev_oriented_system_empty_base
#print axioms semaev_oriented_system_m3_sharper
#print axioms padic_hom_vanishing
#print axioms padic_coboundary_masking
#print axioms prime_shift_orbit_constant
#print axioms affine_folding_root_bound
#print axioms holder_l2_l3_nat
#print axioms fmm_io_lower_bound
#print axioms cauchy_avoid_hyperplanes
#print axioms hyperplane_witness
#print axioms klm_equality_tree_lower_bound
#print axioms klm_ksum_equality_tree_lower_bound
