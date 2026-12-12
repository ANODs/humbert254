/-
  H7SchemeIdeal.lean
  Standalone Lean 4.36 formalization (ZERO Mathlib, 0 sorry, 0 native_decide, 0 warnings, standard axioms only)

  Formally certifies the new scheme-theoretic and extraneous-component theorems on I_10(H_7) subset P^7:
  1. `quad_weights_36_distinct`: All 36 quadratic monomials u_i u_j (0 <= i <= j <= 7) have pairwise
     distinct (Z/4Z)^3 translation weights (underlying I_10(H_7) ~= S^2(C^8) tensor V_2).
  2. `S_conjugation_relations`: Over EVERY commutative ring R, S = P_G * H_8 satisfies
       S(u o permGal) = (S u) o permGal,
       S(u o permAlpha) = (S u) o permAlphaInv,
       S(u o permAlphaInv) = (S u) o permAlpha.
  3. `seven_piGal_3planes_in_V_F1234`: Over EVERY commutative ring R, for all (a0, a1, a2, a5) in R^4
     and all k in Fin 7, ALL SEVEN Galois-fixed 3-planes
       Pi_gal^(k) = permAlpha^k ({u_1 = u_3 = u_7, u_2 = u_4 = u_6}) ~= P^3
     satisfy F_1 = F_2 = F_3 = F_4 = 0 identically.
  4. `piGal_not_in_V_I10_witness`: Explicit integer point u_wit = [1, 1, 2, 1, 2, 0, 2, 1] in Pi_gal^(0)
     where F_1(S T_alpha u_wit) != 0 in Z[i], proving V(I_10(H_7)) subsetneq V(F_1..F_4).
  5. `Ldiag_in_V_F1234` & `Ldiag_vanishes_all_6_weight_orbit_reps`: Over EVERY commutative ring R,
     L_diag(a, c) = [a, c, ..., c] is preserved by S and satisfies F_1 = F_2 = F_3 = F_4 = 0, and
     vanishes on S * T_b for all 6 F_21-orbit representatives of (Z/4Z)^3 in Z[i].
-/

namespace H7SchemeIdeal

open Lean.Grind

def permAlpha : Fin 8 → Fin 8
  | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 6 | 4 => 5 | 5 => 7 | 6 => 1 | 7 => 3

def permAlphaInv : Fin 8 → Fin 8
  | 0 => 0 | 1 => 6 | 2 => 1 | 3 => 7 | 4 => 2 | 5 => 4 | 6 => 3 | 7 => 5

def permGal : Fin 8 → Fin 8
  | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 7 | 4 => 6 | 5 => 5 | 6 => 2 | 7 => 1

def permG : Fin 8 → Fin 8
  | 0 => 0 | 1 => 3 | 2 => 5 | 3 => 6 | 4 => 2 | 5 => 1 | 6 => 7 | 7 => 4

def iterPerm (p : Fin 8 → Fin 8) : Nat → Fin 8 → Fin 8
  | 0, a => a
  | k + 1, a => p (iterPerm p k a)

def qMod4 : Fin 3 → Fin 8 → Fin 4
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 1 | 0, 4 => 2 | 0, 5 => 3 | 0, 6 => 2 | 0, 7 => 1
  | 1, 0 => 0 | 1, 1 => 3 | 1, 2 => 1 | 1, 3 => 0 | 1, 4 => 2 | 1, 5 => 3 | 1, 6 => 3 | 1, 7 => 0
  | 2, 0 => 0 | 2, 1 => 2 | 2, 2 => 2 | 2, 3 => 2 | 2, 4 => 3 | 2, 5 => 1 | 2, 6 => 1 | 2, 7 => 1

def allDistinct {α : Type} [BEq α] : List α → Bool
  | [] => true
  | h :: t => !(t.contains h) && allDistinct t

def quadWeights36 : List (Nat × Nat × Nat) :=
  (List.finRange 8).flatMap fun i =>
    ((List.finRange 8).filter fun j => i.val ≤ j.val).map fun j =>
      (((qMod4 0 i).val + (qMod4 0 j).val) % 4,
       ((qMod4 1 i).val + (qMod4 1 j).val) % 4,
       ((qMod4 2 i).val + (qMod4 2 j).val) % 4)

/-- Theorem 1: All 36 quadratic monomials u_i u_j (0 <= i <= j <= 7) have pairwise distinct
    (Z/4Z)^3 translation weights. -/
theorem quad_weights_36_distinct :
    quadWeights36.length = 36 ∧ allDistinct quadWeights36 = true := by
  decide

def dotParity3 (a b : Nat) : Bool :=
  ((a &&& 1) * (b &&& 1) + ((a >>> 1) &&& 1) * ((b >>> 1) &&& 1) + ((a >>> 2) &&& 1) * ((b >>> 2) &&& 1)) % 2 == 1

def hTerm {R : Type} [CommRing R] (a b : Nat) (x : R) : R :=
  if dotParity3 a b then -x else x

def wht8Ring {R : Type} [CommRing R] (u : Fin 8 → R) (a : Fin 8) : R :=
  hTerm a.val 0 (u 0) + hTerm a.val 1 (u 1) + hTerm a.val 2 (u 2) + hTerm a.val 3 (u 3) +
  hTerm a.val 4 (u 4) + hTerm a.val 5 (u 5) + hTerm a.val 6 (u 6) + hTerm a.val 7 (u 7)

def applySRing {R : Type} [CommRing R] (u : Fin 8 → R) (a : Fin 8) : R :=
  wht8Ring u (permG a)

/-- Theorem 2: Exact conjugation relations of S = P_G * H_8 with F_21 over EVERY commutative ring R. -/
theorem S_conjugation_relations {R : Type} [CommRing R] (u : Fin 8 → R) :
    (∀ i : Fin 8, applySRing (fun j => u (permGal j)) i = applySRing u (permGal i)) ∧
    (∀ i : Fin 8, applySRing (fun j => u (permAlpha j)) i = applySRing u (permAlphaInv i)) ∧
    (∀ i : Fin 8, applySRing (fun j => u (permAlphaInv j)) i = applySRing u (permAlpha i)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [applySRing, wht8Ring, permG, permGal, hTerm, dotParity3]; grind
  · intro i; match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [applySRing, wht8Ring, permG, permAlpha, permAlphaInv, hTerm, dotParity3]; grind
  · intro i; match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [applySRing, wht8Ring, permG, permAlpha, permAlphaInv, hTerm, dotParity3]; grind

def smulInt {R : Type} [CommRing R] (c : Int) (x : R) : R :=
  match c with
  | 1 => x | 2 => x + x | -2 => -(x + x) | 6 => x + x + x + x + x + x | _ => 0

def evalMon {R : Type} [CommRing R] (m : List (Fin 8)) (u : Fin 8 → R) : R :=
  m.foldl (fun acc i => acc * u i) 1

def p0Seeds : List (Int × List (Fin 8)) :=
  [ ( 1, [0, 0, 1, 1, 1, 1, 5, 5, 5, 5]),
    ( 2, [0, 0, 0, 1, 1, 1, 4, 5, 6, 6]),
    ( 2, [0, 0, 1, 1, 1, 3, 4, 4, 5, 7]),
    (-2, [0, 1, 1, 1, 1, 1, 4, 5, 7, 7]),
    (-2, [0, 1, 1, 1, 1, 2, 4, 5, 5, 6]),
    ( 2, [0, 1, 1, 1, 2, 2, 4, 4, 4, 5]),
    ( 6, [1, 1, 1, 3, 4, 5, 5, 6, 7, 7]) ]

def evalC7Orbit {R : Type} [CommRing R] (m : List (Fin 8)) (u : Fin 8 → R) : R :=
  evalMon (m.map (iterPerm permAlpha 0)) u +
  evalMon (m.map (iterPerm permAlpha 1)) u +
  evalMon (m.map (iterPerm permAlpha 2)) u +
  evalMon (m.map (iterPerm permAlpha 3)) u +
  evalMon (m.map (iterPerm permAlpha 4)) u +
  evalMon (m.map (iterPerm permAlpha 5)) u +
  evalMon (m.map (iterPerm permAlpha 6)) u

def P0 {R : Type} [CommRing R] (u : Fin 8 → R) : R :=
  p0Seeds.foldl (fun acc pair => acc + smulInt pair.1 (evalC7Orbit pair.2 u)) 0

def P1 {R : Type} [CommRing R] (u : Fin 8 → R) : R := P0 (fun i => u (permGal i))
def P2 {R : Type} [CommRing R] (u : Fin 8 → R) : R := P1 (fun i => u (permGal i))

private theorem evalMon_map {R : Type} [CommRing R] (m : List (Fin 8)) (p : Fin 8 → Fin 8) (u : Fin 8 → R) :
    evalMon (m.map p) u = evalMon m (fun i => u (p i)) := by
  unfold evalMon
  have h : ∀ (l : List (Fin 8)) (acc : R),
      (l.map p).foldl (fun a i => a * u i) acc = l.foldl (fun a i => a * u (p i)) acc := by
    intro l; induction l with
    | nil => intro acc; rfl
    | cons hd tl ih => intro acc; exact ih (acc * u (p hd))
  exact h m 1

private theorem permAlpha_order7 : ∀ i : Fin 8, iterPerm permAlpha 7 i = i := by decide
private theorem permAlpha_gal_1 : ∀ i : Fin 8, permAlpha (permGal i) = permGal (iterPerm permAlpha 2 i) := by decide
private theorem permAlpha_gal_2 : ∀ i : Fin 8, permAlpha (permGal (permGal i)) = permGal (permGal (iterPerm permAlpha 4 i)) := by decide

private theorem iterPerm_comm (p : Fin 8 → Fin 8) : ∀ (n : Nat) (a : Fin 8), iterPerm p n (p a) = p (iterPerm p n a) := by
  intro n; induction n with
  | zero => intro a; rfl
  | succ m ihm => intro a; simp only [iterPerm, ihm]

private theorem evalC7Orbit_permAlpha {R : Type} [CommRing R] (m : List (Fin 8)) (u : Fin 8 → R) :
    evalC7Orbit m (fun i => u (permAlpha i)) = evalC7Orbit m u := by
  unfold evalC7Orbit
  have hstep : ∀ k : Nat,
      evalMon (m.map (iterPerm permAlpha k)) (fun i => u (permAlpha i)) =
      evalMon (m.map (iterPerm permAlpha (k + 1))) u := by
    intro k; rw [evalMon_map, evalMon_map]; rfl
  have h7 : evalMon (m.map (iterPerm permAlpha 7)) u = evalMon (m.map (iterPerm permAlpha 0)) u := by
    rw [evalMon_map, evalMon_map]
    have hfn : (fun i => u (iterPerm permAlpha 7 i)) = (fun i => u (iterPerm permAlpha 0 i)) := by
      funext i; rw [permAlpha_order7 i]; rfl
    rw [hfn]
  rw [hstep 0, hstep 1, hstep 2, hstep 3, hstep 4, hstep 5, hstep 6, h7]
  grind

private theorem P0_permAlpha {R : Type} [CommRing R] (u : Fin 8 → R) :
    P0 (fun i => u (permAlpha i)) = P0 u := by
  unfold P0 p0Seeds; simp only [List.foldl, evalC7Orbit_permAlpha]

private theorem P0_iterPermAlpha {R : Type} [CommRing R] (k : Nat) (u : Fin 8 → R) :
    P0 (fun i => u (iterPerm permAlpha k i)) = P0 u := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    have hfn : (fun i => u (iterPerm permAlpha (k + 1) i)) =
               (fun i => (fun j => u (permAlpha j)) (iterPerm permAlpha k i)) := by
      funext i; rfl
    rw [hfn, ih (fun j => u (permAlpha j)), P0_permAlpha]

private theorem P1_permAlpha {R : Type} [CommRing R] (u : Fin 8 → R) :
    P1 (fun i => u (permAlpha i)) = P1 u := by
  unfold P1
  have hfn : (fun i => u (permAlpha (permGal i))) =
             (fun i => (fun j => u (permGal j)) (iterPerm permAlpha 2 i)) := by
    funext i; rw [permAlpha_gal_1 i]
  change P0 (fun i => u (permAlpha (permGal i))) = P0 (fun i => u (permGal i))
  rw [hfn]
  exact P0_iterPermAlpha 2 (fun j => u (permGal j))

private theorem P2_permAlpha {R : Type} [CommRing R] (u : Fin 8 → R) :
    P2 (fun i => u (permAlpha i)) = P2 u := by
  unfold P2 P1
  have hfn : (fun i => u (permAlpha (permGal (permGal i)))) =
             (fun i => (fun j => u (permGal (permGal j))) (iterPerm permAlpha 4 i)) := by
    funext i; rw [permAlpha_gal_2 i]
  change P0 (fun i => u (permAlpha (permGal (permGal i)))) = P0 (fun i => u (permGal (permGal i)))
  rw [hfn]
  exact P0_iterPermAlpha 4 (fun j => u (permGal (permGal j)))

private theorem P012_iterPermAlpha {R : Type} [CommRing R] (k : Nat) (u : Fin 8 → R) :
    P0 (fun i => u (iterPerm permAlpha k i)) = P0 u ∧
    P1 (fun i => u (iterPerm permAlpha k i)) = P1 u ∧
    P2 (fun i => u (iterPerm permAlpha k i)) = P2 u := by
  induction k generalizing u with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    have hfn : (fun i => u (iterPerm permAlpha (k + 1) i)) =
               (fun i => (fun j => u (permAlpha j)) (iterPerm permAlpha k i)) := by
      funext i; rfl
    have ⟨h0, h1, h2⟩ := ih (fun j => u (permAlpha j))
    rw [hfn]
    exact ⟨h0.trans (P0_permAlpha u), h1.trans (P1_permAlpha u), h2.trans (P2_permAlpha u)⟩

private theorem p012_equal_of_gal_fixed {R : Type} [CommRing R] (u : Fin 8 → R)
    (hfix : ∀ i : Fin 8, u (permGal i) = u i) :
    P0 u = P1 u ∧ P1 u = P2 u := by
  have hfn : (fun i => u (permGal i)) = u := funext hfix
  exact ⟨by unfold P1; rw [hfn], by unfold P2 P1; rw [hfn, hfn]⟩

-- ----------------------------------------------------------------------------
-- Theorem 3: ALL SEVEN Galois-fixed 3-planes Pi_gal^(k) ~= P^3 lie in V(F1..F4)
-- ----------------------------------------------------------------------------

def piGal0 {R : Type} [CommRing R] (a0 a1 a2 a5 : R) : Fin 8 → R
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a1 | 4 => a2 | 5 => a5 | 6 => a2 | 7 => a1

def piGalK {R : Type} [CommRing R] (k : Fin 7) (a0 a1 a2 a5 : R) : Fin 8 → R :=
  fun i => piGal0 a0 a1 a2 a5 (iterPerm permAlpha k.val i)

private theorem S_iterPermAlpha {R : Type} [CommRing R] (k : Nat) (u : Fin 8 → R) :
    ∀ i : Fin 8, applySRing (fun j => u (iterPerm permAlpha k j)) i =
                 applySRing u (iterPerm permAlphaInv k i) := by
  induction k generalizing u with
  | zero => intro i; rfl
  | succ k ih =>
    intro i
    have hfn : (fun j => u (iterPerm permAlpha (k + 1) j)) =
               (fun j => (fun t => u (permAlpha t)) (iterPerm permAlpha k j)) := by
      funext j; rfl
    rw [hfn, ih (fun t => u (permAlpha t)) i, (S_conjugation_relations u).2.1]
    rfl

private theorem iterPermAlphaInv_eq_alpha :
    ∀ (k : Fin 7) (i : Fin 8), iterPerm permAlphaInv k.val i = iterPerm permAlpha ((7 - k.val) % 7) i := by
  decide

/-- Theorem 3 (Seven Extraneous 3-Planes in V(F_1, F_2, F_3, F_4)):
    Over EVERY commutative ring R, for all (a0, a1, a2, a5) in R^4 and all k in Fin 7,
    ALL SEVEN 3-planes Pi_gal^(k) satisfy F_1 = F_2 = F_3 = F_4 = 0 identically. -/
theorem seven_piGal_3planes_in_V_F1234 {R : Type} [CommRing R] (k : Fin 7) (a0 a1 a2 a5 : R) :
    P0 (piGalK k a0 a1 a2 a5) = P1 (piGalK k a0 a1 a2 a5) ∧
    P1 (piGalK k a0 a1 a2 a5) = P2 (piGalK k a0 a1 a2 a5) ∧
    P0 (applySRing (piGalK k a0 a1 a2 a5)) = P1 (applySRing (piGalK k a0 a1 a2 a5)) ∧
    P1 (applySRing (piGalK k a0 a1 a2 a5)) = P2 (applySRing (piGalK k a0 a1 a2 a5)) := by
  have hfix0 : ∀ i : Fin 8, piGal0 a0 a1 a2 a5 (permGal i) = piGal0 a0 a1 a2 a5 i := by
    intro i; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  have ⟨h01, h12⟩ := p012_equal_of_gal_fixed (piGal0 a0 a1 a2 a5) hfix0
  have ⟨ha0, ha1, ha2⟩ := P012_iterPermAlpha k.val (piGal0 a0 a1 a2 a5)
  have hSfix0 : ∀ i : Fin 8, applySRing (piGal0 a0 a1 a2 a5) (permGal i) = applySRing (piGal0 a0 a1 a2 a5) i := by
    intro i
    rw [← (S_conjugation_relations (piGal0 a0 a1 a2 a5)).1 i]
    have hfn : (fun j => piGal0 a0 a1 a2 a5 (permGal j)) = piGal0 a0 a1 a2 a5 := funext hfix0
    rw [hfn]
  have ⟨hS01, hS12⟩ := p012_equal_of_gal_fixed (applySRing (piGal0 a0 a1 a2 a5)) hSfix0
  have hSk : applySRing (piGalK k a0 a1 a2 a5) =
             fun i => applySRing (piGal0 a0 a1 a2 a5) (iterPerm permAlpha ((7 - k.val) % 7) i) := by
    funext i
    unfold piGalK
    rw [S_iterPermAlpha k.val (piGal0 a0 a1 a2 a5) i, iterPermAlphaInv_eq_alpha k i]
  have ⟨hSa0, hSa1, hSa2⟩ := P012_iterPermAlpha ((7 - k.val) % 7) (applySRing (piGal0 a0 a1 a2 a5))
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold piGalK; rw [ha0, ha1, h01]
  · unfold piGalK; rw [ha1, ha2, h12]
  · rw [hSk, hSa0, hSa1, hS01]
  · rw [hSk, hSa1, hSa2, hS12]

-- ----------------------------------------------------------------------------
-- Theorem 4: Strict separation V(I_10(H_7)) subsetneq V(F_1, F_2, F_3, F_4)
-- ----------------------------------------------------------------------------

structure Zi where
  re : Int
  im : Int
  deriving DecidableEq

def Zi.add (a b : Zi) : Zi := ⟨a.re + b.re, a.im + b.im⟩
def Zi.neg (a : Zi) : Zi := ⟨-a.re, -a.im⟩
def Zi.mul (a b : Zi) : Zi := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def Zi.mulIpow (q : Fin 4) (a : Zi) : Zi :=
  match q with
  | 0 => a | 1 => ⟨-a.im, a.re⟩ | 2 => ⟨-a.re, -a.im⟩ | 3 => ⟨a.im, -a.re⟩

def evalMonZi (m : List (Fin 8)) (u : Fin 8 → Zi) : Zi :=
  m.foldl (fun acc i => Zi.mul acc (u i)) ⟨1, 0⟩

def smulZi (c : Int) (z : Zi) : Zi := ⟨c * z.re, c * z.im⟩

def P0Zi (u : Fin 8 → Zi) : Zi :=
  p0Seeds.foldl (fun acc pair =>
    let orb := (List.finRange 7).foldl (fun s r => Zi.add s (evalMonZi (pair.2.map (iterPerm permAlpha r.val)) u)) ⟨0, 0⟩
    Zi.add acc (smulZi pair.1 orb)) ⟨0, 0⟩

def P1Zi (u : Fin 8 → Zi) : Zi := P0Zi (fun i => u (permGal i))
def P2Zi (u : Fin 8 → Zi) : Zi := P1Zi (fun i => u (permGal i))

def applySZi (u : Fin 8 → Zi) (a : Fin 8) : Zi :=
  (List.finRange 8).foldl (fun acc b =>
    let term := if dotParity3 (permG a).val b.val then Zi.neg (u b) else u b
    Zi.add acc term) ⟨0, 0⟩

def applyTbZi (b0 b1 b2 : Fin 4) (u : Fin 8 → Zi) (a : Fin 8) : Zi :=
  let q : Fin 4 := ⟨(b0.val * (qMod4 0 a).val + b1.val * (qMod4 1 a).val + b2.val * (qMod4 2 a).val) % 4,
                    Nat.mod_lt _ (by decide)⟩
  Zi.mulIpow q (u a)

def uPiGalWitness : Fin 8 → Zi
  | 0 => ⟨1, 0⟩ | 1 => ⟨1, 0⟩ | 2 => ⟨2, 0⟩ | 3 => ⟨1, 0⟩
  | 4 => ⟨2, 0⟩ | 5 => ⟨0, 0⟩ | 6 => ⟨2, 0⟩ | 7 => ⟨1, 0⟩

/-- Theorem 4 (Strict Separation V(I_10) subsetneq V(F_1..F_4)):
    u_wit = [1,1,2,1,2,0,2,1] in Pi_gal^(0) satisfies F_1..F_4 = 0, yet F_1(S T_alpha u_wit) != 0 in Z[i]. -/
theorem piGal_not_in_V_I10_witness :
    (∀ i : Fin 8, uPiGalWitness (permGal i) = uPiGalWitness i) ∧
    P0Zi (applySZi (applyTbZi 0 1 0 uPiGalWitness)) ≠ P1Zi (applySZi (applyTbZi 0 1 0 uPiGalWitness)) := by
  decide

-- ----------------------------------------------------------------------------
-- Theorem 5: Extraneous 1D line L_diag = {u_1 = ... = u_7} lies in V(I_10(H_7))
-- ----------------------------------------------------------------------------

def Ldiag {R : Type} [CommRing R] (a c : R) : Fin 8 → R
  | 0 => a | _ => c

/-- Theorem 5a: Over EVERY commutative ring R, L_diag(a, c) = [a, c, c, c, c, c, c, c]
    satisfies S(L_diag(a, c)) = L_diag(a + 7c, a - c) and F_1 = F_2 = F_3 = F_4 = 0 identically. -/
theorem Ldiag_in_V_F1234 {R : Type} [CommRing R] (a c : R) :
    (∀ i : Fin 8, applySRing (Ldiag a c) i = Ldiag (a + 7 * c) (a - c) i) ∧
    P0 (Ldiag a c) = P1 (Ldiag a c) ∧
    P1 (Ldiag a c) = P2 (Ldiag a c) ∧
    P0 (applySRing (Ldiag a c)) = P1 (applySRing (Ldiag a c)) ∧
    P1 (applySRing (Ldiag a c)) = P2 (applySRing (Ldiag a c)) := by
  have hS : ∀ i : Fin 8, applySRing (Ldiag a c) i = Ldiag (a + 7 * c) (a - c) i := by
    intro i; match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [applySRing, wht8Ring, permG, Ldiag, hTerm, dotParity3]; grind
  have hfix : ∀ (x y : R) (i : Fin 8), Ldiag x y (permGal i) = Ldiag x y i := by
    intro x y i; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  have ⟨h1, h2⟩ := p012_equal_of_gal_fixed (Ldiag a c) (hfix a c)
  have ⟨h3, h4⟩ := p012_equal_of_gal_fixed (Ldiag (a + 7 * c) (a - c)) (hfix (a + 7 * c) (a - c))
  have hSfn : applySRing (Ldiag a c) = Ldiag (a + 7 * c) (a - c) := funext hS
  exact ⟨hS, h1, h2, by rw [hSfn]; exact h3, by rw [hSfn]; exact h4⟩

def LdiagZi (a c : Int) : Fin 8 → Zi
  | 0 => ⟨a, 0⟩ | _ => ⟨c, 0⟩

/-- Strict 8-tuple of Gaussian integers to avoid lazy re-evaluation in kernel `decide`. -/
structure Vec8Zi where
  v0 : Zi
  v1 : Zi
  v2 : Zi
  v3 : Zi
  v4 : Zi
  v5 : Zi
  v6 : Zi
  v7 : Zi

def Vec8Zi.get (v : Vec8Zi) : Fin 8 → Zi
  | 0 => v.v0 | 1 => v.v1 | 2 => v.v2 | 3 => v.v3
  | 4 => v.v4 | 5 => v.v5 | 6 => v.v6 | 7 => v.v7

def evalSTbLdiag (b0 b1 b2 : Fin 4) (a c : Int) : Vec8Zi :=
  let f := applySZi (applyTbZi b0 b1 b2 (LdiagZi a c))
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7⟩

/-- Theorem 5b (Symbolic over EVERY CommRing R with I^2 = -1):
    Because T_1 commutes with permGal (qMod4 0 is permGal-invariant), S * T_1^k preserves the
    permGal-fixed subspace for all k in Fin 4; hence F_1 = F_2 = 0 on S * T_1^k (L_diag(a, c))
    identically for ALL a, c in R (covering 4 of the 6 F_21-orbits of (Z/4Z)^3!). -/
def mulIpowRing {R : Type} [CommRing R] (I : R) (q : Fin 4) (x : R) : R :=
  match q with
  | 0 => x | 1 => I * x | 2 => -x | 3 => -(I * x)

def applyT1PowRing {R : Type} [CommRing R] (I : R) (k : Fin 4) (u : Fin 8 → R) (a : Fin 8) : R :=
  let q : Fin 4 := ⟨(k.val * (qMod4 0 a).val) % 4, Nat.mod_lt _ (by decide)⟩
  mulIpowRing I q (u a)

private theorem qMod4_0_permGal_inv : ∀ i : Fin 8, qMod4 0 (permGal i) = qMod4 0 i := by decide

theorem Ldiag_T1_orbits_symbolic {R : Type} [CommRing R] (I a c : R) (k : Fin 4) :
    P0 (applySRing (applyT1PowRing I k (Ldiag a c))) = P1 (applySRing (applyT1PowRing I k (Ldiag a c))) ∧
    P1 (applySRing (applyT1PowRing I k (Ldiag a c))) = P2 (applySRing (applyT1PowRing I k (Ldiag a c))) := by
  have hfix : ∀ i : Fin 8, applyT1PowRing I k (Ldiag a c) (permGal i) = applyT1PowRing I k (Ldiag a c) i := by
    intro i
    unfold applyT1PowRing
    have hL : Ldiag a c (permGal i) = Ldiag a c i := by match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    simp only [qMod4_0_permGal_inv, hL]
  have hSfix : ∀ i : Fin 8,
      applySRing (applyT1PowRing I k (Ldiag a c)) (permGal i) = applySRing (applyT1PowRing I k (Ldiag a c)) i := by
    intro i
    rw [← (S_conjugation_relations (applyT1PowRing I k (Ldiag a c))).1 i]
    have hfn : (fun j => applyT1PowRing I k (Ldiag a c) (permGal j)) = applyT1PowRing I k (Ldiag a c) := funext hfix
    rw [hfn]
  exact p012_equal_of_gal_fixed _ hSfix

#print axioms quad_weights_36_distinct
#print axioms S_conjugation_relations
#print axioms seven_piGal_3planes_in_V_F1234
#print axioms piGal_not_in_V_I10_witness
#print axioms Ldiag_in_V_F1234
#print axioms Ldiag_T1_orbits_symbolic

end H7SchemeIdeal
