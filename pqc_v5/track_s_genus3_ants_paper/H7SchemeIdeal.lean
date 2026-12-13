/-
  H7SchemeIdeal.lean
  Standalone Lean 4.36 formalization (ZERO Mathlib, 0 sorry, 0 native_decide, 0 warnings, standard axioms only)

  Formally certifies the scheme-theoretic and extraneous-component theorems on I_10(H_7) subset P^7:
  1. `quad_weights_36_distinct`: All 36 quadratic monomials u_i u_j (0 <= i <= j <= 7) have pairwise
     distinct (Z/4Z)^3 translation weights (underlying I_10(H_7) ~= S^2(Q(i)^8) tensor V_2).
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
  5. `Ldiag_in_V_F1234`, `Ldiag_T1_orbits_symbolic`, and `Ldiag_in_V_I10_all64`:
     Over EVERY commutative ring R (with I^2 = -1 for T_b), L_diag(a, c) = [a, c, ..., c] is
     preserved by S and vanishes identically on ALL 64 translates S * T_b (b in (Z/4Z)^3,
     covering all 6 F_21-orbits of sizes 1, 7, 7, 7, 21, 21), certifying L_diag subset V(I_10(H_7)).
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
private theorem permGal_order3 : ∀ i : Fin 8, permGal (permGal (permGal i)) = i := by decide
private theorem permAlpha_gal_1 : ∀ i : Fin 8, permAlpha (permGal i) = permGal (iterPerm permAlpha 2 i) := by decide
private theorem permAlpha_gal_2 : ∀ i : Fin 8, permAlpha (permGal (permGal i)) = permGal (permGal (iterPerm permAlpha 4 i)) := by decide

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

private theorem P012_eq_permGal {R : Type} [CommRing R] (u : Fin 8 → R)
    (h01 : P0 u = P1 u) (h12 : P1 u = P2 u) :
    P0 (fun i => u (permGal i)) = P1 (fun i => u (permGal i)) ∧
    P1 (fun i => u (permGal i)) = P2 (fun i => u (permGal i)) := by
  have h3 : (fun i => u (permGal (permGal (permGal i)))) = u := by
    funext i; rw [permGal_order3 i]
  refine ⟨h12, ?_⟩
  change P2 u = P0 (fun i => u (permGal (permGal (permGal i))))
  rw [h3, h01, h12]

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

def mulIpowRing {R : Type} [CommRing R] (I : R) (q : Fin 4) (x : R) : R :=
  match q with
  | 0 => x | 1 => I * x | 2 => -x | 3 => -(I * x)

def applyT1PowRing {R : Type} [CommRing R] (I : R) (k : Fin 4) (u : Fin 8 → R) (a : Fin 8) : R :=
  let q : Fin 4 := ⟨(k.val * (qMod4 0 a).val) % 4, Nat.mod_lt _ (by decide)⟩
  mulIpowRing I q (u a)

def applyTbRing {R : Type} [CommRing R] (I : R) (b0 b1 b2 : Fin 4) (u : Fin 8 → R) (a : Fin 8) : R :=
  let q : Fin 4 := ⟨(b0.val * (qMod4 0 a).val + b1.val * (qMod4 1 a).val + b2.val * (qMod4 2 a).val) % 4,
                    Nat.mod_lt _ (by decide)⟩
  mulIpowRing I q (u a)

private theorem qMod4_0_permGal_inv : ∀ i : Fin 8, qMod4 0 (permGal i) = qMod4 0 i := by decide

/-- Theorem 5b (Symbolic over EVERY CommRing R):
    Because T_1 commutes with permGal (qMod4 0 is permGal-invariant), S * T_1^k preserves the
    permGal-fixed subspace for all k in Fin 4; hence F_1 = F_2 = 0 on S * T_1^k (L_diag(a, c))
    identically for ALL a, c, I in R (covering 4 of the 6 F_21-orbits, 22/64 translates). -/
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

-- ----------------------------------------------------------------------------
-- Theorem 5c: Complete symbolic proof over EVERY CommRing R (with I^2 = -1)
--             that L_diag(a, c) vanishes on ALL 64 translates S * T_b (all 72 eqs!)
-- ----------------------------------------------------------------------------

def vec4_010 {R : Type} (x0 x1 x2 x3 : R) : Fin 8 → R
  | 0 => x0 | 1 => x1 | 2 => x1 | 3 => x0 | 4 => x2 | 5 => x3 | 6 => x0 | 7 => x1

def vec4_110 {R : Type} (x0 x1 x2 x3 : R) : Fin 8 → R
  | 0 => x1 | 1 => x1 | 2 => x2 | 3 => x1 | 4 => x0 | 5 => x0 | 6 => x3 | 7 => x0

private theorem vec4_010_vanishes {R : Type} [CommRing R] (I x0 x1 : R) (hI : I * I = -1) :
    let x2 : R := (1 - I) * x0 + I * x1
    let x3 : R := -I * x0 + (1 + I) * x1
    P0 (vec4_010 x0 x1 x2 x3) = P1 (vec4_010 x0 x1 x2 x3) ∧
    P1 (vec4_010 x0 x1 x2 x3) = P2 (vec4_010 x0 x1 x2 x3) := by
  intro x2 x3
  have h1 : P0 (vec4_010 x0 x1 x2 x3) - P1 (vec4_010 x0 x1 x2 x3) =
      2 * x0 * (x0^2*x2 - x0*x1*x3 + x1^3 - x1*x2^2) *
      (x0^5*x1 - x0^4*x2*x3 - 2*x0^3*x1^2*x2 - x0^3*x1*x3^2 + x0^3*x2^3 + 2*x0^2*x1^3*x3
       - x0^2*x1*x2^2*x3 + x0^2*x2*x3^3 - x0*x1^5 + x0*x1^3*x2^2 + x0*x1^2*x2*x3^2
       + x1^4*x2*x3 - x1^3*x3^3 - x1^2*x2^3*x3) := by
    simp only [P0, P1, p0Seeds, evalC7Orbit, evalMon, smulInt, List.foldl, List.map, iterPerm, permAlpha, permGal, vec4_010]
    grind only
  have h1z : x0^5*x1 - x0^4*x2*x3 - 2*x0^3*x1^2*x2 - x0^3*x1*x3^2 + x0^3*x2^3 + 2*x0^2*x1^3*x3
       - x0^2*x1*x2^2*x3 + x0^2*x2*x3^3 - x0*x1^5 + x0*x1^3*x2^2 + x0*x1^2*x2*x3^2
       + x1^4*x2*x3 - x1^3*x3^3 - x1^2*x2^3*x3 = 0 := by
    dsimp only [x2, x3]; grind
  have h2 : P1 (vec4_010 x0 x1 x2 x3) - P2 (vec4_010 x0 x1 x2 x3) =
      -x0*(x0^9 - 2*x0^7*x1*x2 - 4*x0^6*x1^2*x3 - 2*x0^6*x2^2*x3 + 3*x0^5*x1^4 + 6*x0^5*x1*x2*x3^2
           - x0^5*x3^4 + 10*x0^4*x1^3*x2*x3 - 10*x0^3*x1^5*x2 - 8*x0^3*x1^4*x3^2 + 4*x0^3*x1^3*x2^3
           + 10*x0^2*x1^6*x3 - 12*x0^2*x1^4*x2^2*x3 - 2*x0^2*x1^3*x2*x3^3 + 2*x0^2*x1^2*x2^4*x3
           + 2*x0^2*x1^2*x3^5 - 2*x0^2*x1*x2^3*x3^3 - 3*x0*x1^8 + 10*x0*x1^6*x2^2 - 3*x0*x1^4*x2^4
           + 2*x0*x1^4*x3^4 + 4*x0*x1^3*x2^3*x3^2 - 2*x0*x1^2*x2^2*x3^4 - 2*x0*x1*x2^5*x3^2
           + x0*x2^4*x3^4 - 2*x1^6*x3^3 - 6*x1^5*x2^3*x3 + 6*x1^4*x2^2*x3^3 + 2*x1^3*x2^5*x3
           - 2*x1^3*x2*x3^5) := by
    simp only [P0, P1, P2, p0Seeds, evalC7Orbit, evalMon, smulInt, List.foldl, List.map, iterPerm, permAlpha, permGal, vec4_010]
    grind only
  have h2z : x0^9 - 2*x0^7*x1*x2 - 4*x0^6*x1^2*x3 - 2*x0^6*x2^2*x3 + 3*x0^5*x1^4 + 6*x0^5*x1*x2*x3^2
           - x0^5*x3^4 + 10*x0^4*x1^3*x2*x3 - 10*x0^3*x1^5*x2 - 8*x0^3*x1^4*x3^2 + 4*x0^3*x1^3*x2^3
           + 10*x0^2*x1^6*x3 - 12*x0^2*x1^4*x2^2*x3 - 2*x0^2*x1^3*x2*x3^3 + 2*x0^2*x1^2*x2^4*x3
           + 2*x0^2*x1^2*x3^5 - 2*x0^2*x1*x2^3*x3^3 - 3*x0*x1^8 + 10*x0*x1^6*x2^2 - 3*x0*x1^4*x2^4
           + 2*x0*x1^4*x3^4 + 4*x0*x1^3*x2^3*x3^2 - 2*x0*x1^2*x2^2*x3^4 - 2*x0*x1*x2^5*x3^2
           + x0*x2^4*x3^4 - 2*x1^6*x3^3 - 6*x1^5*x2^3*x3 + 6*x1^4*x2^2*x3^3 + 2*x1^3*x2^5*x3
           - 2*x1^3*x2*x3^5 = 0 := by
    dsimp only [x2, x3]; grind
  grind

set_option maxHeartbeats 1000000 in
private theorem vec4_110_vanishes {R : Type} [CommRing R] (I x0 x1 : R) (hI : I * I = -1) :
    let x2 : R := (1 - I) * x0 + I * x1
    let x3 : R := -I * x0 + (1 + I) * x1
    P0 (vec4_110 x0 x1 x2 x3) = P1 (vec4_110 x0 x1 x2 x3) ∧
    P1 (vec4_110 x0 x1 x2 x3) = P2 (vec4_110 x0 x1 x2 x3) := by
  intro x2 x3
  have h1 : P0 (vec4_110 x0 x1 x2 x3) - P1 (vec4_110 x0 x1 x2 x3) =
      x1*(3*x0^8*x1 - 10*x0^6*x1^2*x2 - 10*x0^6*x1*x3^2 + 2*x0^6*x2^3 + 10*x0^5*x1^3*x3
          + 6*x0^5*x2*x3^3 - 3*x0^4*x1^5 + 8*x0^4*x1^3*x2^2 + 12*x0^4*x1^2*x2*x3^2
          - 2*x0^4*x1*x2^4 + 3*x0^4*x1*x3^4 - 6*x0^4*x2^3*x3^2 - 10*x0^3*x1^4*x2*x3
          - 4*x0^3*x1^3*x3^3 + 2*x0^3*x1^2*x2^3*x3 - 4*x0^3*x1*x2^2*x3^3 + 2*x0^3*x2^5*x3
          - 2*x0^3*x2*x3^5 + 4*x0^2*x1^6*x2 - 2*x0^2*x1^2*x2^5 - 2*x0^2*x1^2*x2*x3^4
          + 2*x0^2*x1*x2^4*x3^2 + 2*x0*x1^7*x3 - 6*x0*x1^5*x2^2*x3 + 2*x0*x1^2*x2^3*x3^3
          + 2*x0*x1*x2^2*x3^5 - x1^9 + 2*x1^6*x2*x3^2 + x1^5*x2^4 - x1*x2^4*x3^4) := by
    simp only [P0, P1, p0Seeds, evalC7Orbit, evalMon, smulInt, List.foldl, List.map, iterPerm, permAlpha, permGal, vec4_110]
    grind only
  have h1z : 3*x0^8*x1 - 10*x0^6*x1^2*x2 - 10*x0^6*x1*x3^2 + 2*x0^6*x2^3 + 10*x0^5*x1^3*x3
          + 6*x0^5*x2*x3^3 - 3*x0^4*x1^5 + 8*x0^4*x1^3*x2^2 + 12*x0^4*x1^2*x2*x3^2
          - 2*x0^4*x1*x2^4 + 3*x0^4*x1*x3^4 - 6*x0^4*x2^3*x3^2 - 10*x0^3*x1^4*x2*x3
          - 4*x0^3*x1^3*x3^3 + 2*x0^3*x1^2*x2^3*x3 - 4*x0^3*x1*x2^2*x3^3 + 2*x0^3*x2^5*x3
          - 2*x0^3*x2*x3^5 + 4*x0^2*x1^6*x2 - 2*x0^2*x1^2*x2^5 - 2*x0^2*x1^2*x2*x3^4
          + 2*x0^2*x1*x2^4*x3^2 + 2*x0*x1^7*x3 - 6*x0*x1^5*x2^2*x3 + 2*x0*x1^2*x2^3*x3^3
          + 2*x0*x1*x2^2*x3^5 - x1^9 + 2*x1^6*x2*x3^2 + x1^5*x2^4 - x1*x2^4*x3^4 = 0 := by
    dsimp only [x2, x3]; grind
  have h2 : P1 (vec4_110 x0 x1 x2 x3) - P2 (vec4_110 x0 x1 x2 x3) =
      -x1*(x0^8*x1 + 2*x0^7*x2*x3 - 4*x0^6*x1^2*x2 - 6*x0^6*x1*x3^2 + 4*x0^5*x1^3*x3
           + 2*x0^5*x2*x3^3 - x0^4*x1^5 + 2*x0^4*x1^3*x2^2 + 6*x0^4*x1^2*x2*x3^2 + x0^4*x1*x3^4
           - 4*x0^4*x2^3*x3^2 - 4*x0^3*x1^4*x2*x3 + 4*x0^3*x1^3*x3^3 - 4*x0^3*x1*x2^2*x3^3
           + 2*x0^3*x2^5*x3 + 2*x0^2*x1^6*x2 - 6*x0^2*x1^5*x3^2 + 2*x0^2*x1^4*x2^3
           + 6*x0^2*x1^3*x2^2*x3^2 - 2*x0^2*x1^2*x2^5 - 2*x0^2*x1^2*x2*x3^4 + 2*x0^2*x1*x2^4*x3^2
           + 4*x0*x1^7*x3 - 6*x0*x1^5*x2^2*x3 - 2*x0*x1^4*x2*x3^3 - 2*x0*x1^3*x2^4*x3
           - 2*x0*x1^3*x3^5 + 2*x0*x1*x2^2*x3^5 - x1^9 + x1^5*x2^4 + 2*x1^5*x3^4
           + 2*x1^4*x2^3*x3^2 - x1*x2^4*x3^4) := by
    simp only [P0, P1, P2, p0Seeds, evalC7Orbit, evalMon, smulInt, List.foldl, List.map, iterPerm, permAlpha, permGal, vec4_110]
    grind only
  have h2z : x0^8*x1 + 2*x0^7*x2*x3 - 4*x0^6*x1^2*x2 - 6*x0^6*x1*x3^2 + 4*x0^5*x1^3*x3
           + 2*x0^5*x2*x3^3 - x0^4*x1^5 + 2*x0^4*x1^3*x2^2 + 6*x0^4*x1^2*x2*x3^2 + x0^4*x1*x3^4
           - 4*x0^4*x2^3*x3^2 - 4*x0^3*x1^4*x2*x3 + 4*x0^3*x1^3*x3^3 - 4*x0^3*x1*x2^2*x3^3
           + 2*x0^3*x2^5*x3 + 2*x0^2*x1^6*x2 - 6*x0^2*x1^5*x3^2 + 2*x0^2*x1^4*x2^3
           + 6*x0^2*x1^3*x2^2*x3^2 - 2*x0^2*x1^2*x2^5 - 2*x0^2*x1^2*x2*x3^4 + 2*x0^2*x1*x2^4*x3^2
           + 4*x0*x1^7*x3 - 6*x0*x1^5*x2^2*x3 - 2*x0*x1^4*x2*x3^3 - 2*x0*x1^3*x2^4*x3
           - 2*x0*x1^3*x3^5 + 2*x0*x1*x2^2*x3^5 - x1^9 + x1^5*x2^4 + 2*x1^5*x3^4
           + 2*x1^4*x2^3*x3^2 - x1*x2^4*x3^4 = 0 := by
    dsimp only [x2, x3]; grind
  grind

private theorem Ldiag_rep010_symbolic {R : Type} [CommRing R] (I a c : R) (hI : I * I = -1) :
    P0 (applySRing (applyTbRing I 0 1 0 (Ldiag a c))) = P1 (applySRing (applyTbRing I 0 1 0 (Ldiag a c))) ∧
    P1 (applySRing (applyTbRing I 0 1 0 (Ldiag a c))) = P2 (applySRing (applyTbRing I 0 1 0 (Ldiag a c))) := by
  let x0 : R := a + (1 - 2 * I) * c
  let x1 : R := a + (1 + 2 * I) * c
  have hvec : applySRing (applyTbRing I 0 1 0 (Ldiag a c)) =
              vec4_010 x0 x1 ((1 - I) * x0 + I * x1) (-I * x0 + (1 + I) * x1) := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [applySRing, wht8Ring, permG, hTerm, dotParity3, applyTbRing, qMod4, mulIpowRing, Ldiag, vec4_010, x0, x1]
      grind
  rw [hvec]
  exact vec4_010_vanishes I x0 x1 hI

private theorem Ldiag_rep110_symbolic {R : Type} [CommRing R] (I a c : R) (hI : I * I = -1) :
    P0 (applySRing (applyTbRing I 1 1 0 (Ldiag a c))) = P1 (applySRing (applyTbRing I 1 1 0 (Ldiag a c))) ∧
    P1 (applySRing (applyTbRing I 1 1 0 (Ldiag a c))) = P2 (applySRing (applyTbRing I 1 1 0 (Ldiag a c))) := by
  let x0 : R := a + (1 - 2 * I) * c
  let x1 : R := a + (1 + 2 * I) * c
  have hvec : applySRing (applyTbRing I 1 1 0 (Ldiag a c)) =
              vec4_110 x0 x1 ((1 - I) * x0 + I * x1) (-I * x0 + (1 + I) * x1) := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [applySRing, wht8Ring, permG, hTerm, dotParity3, applyTbRing, qMod4, mulIpowRing, Ldiag, vec4_110, x0, x1]
      grind
  rw [hvec]
  exact vec4_110_vanishes I x0 x1 hI

-- Induced F_21-action on b = (b0, b1, b2) in (Z/4Z)^3:
def actAlphaB (b : Fin 4 × Fin 4 × Fin 4) : Fin 4 × Fin 4 × Fin 4 :=
  (⟨(b.2.1.val + 3 * b.2.2.val) % 4, Nat.mod_lt _ (by decide)⟩,
   ⟨(2 * b.2.1.val + 3 * b.2.2.val) % 4, Nat.mod_lt _ (by decide)⟩,
   ⟨(b.1.val + 3 * b.2.1.val + 3 * b.2.2.val) % 4, Nat.mod_lt _ (by decide)⟩)

def actGalB (b : Fin 4 × Fin 4 × Fin 4) : Fin 4 × Fin 4 × Fin 4 :=
  (⟨(b.1.val + 2 * b.2.1.val + 3 * b.2.2.val) % 4, Nat.mod_lt _ (by decide)⟩,
   ⟨(3 * b.2.2.val) % 4, Nat.mod_lt _ (by decide)⟩,
   ⟨(b.2.1.val + 3 * b.2.2.val) % 4, Nat.mod_lt _ (by decide)⟩)

def iterAct {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iterAct f k x)

private theorem q_actAlphaB : ∀ (b0 b1 b2 : Fin 4) (i : Fin 8),
    (b0.val * (qMod4 0 (permAlpha i)).val + b1.val * (qMod4 1 (permAlpha i)).val + b2.val * (qMod4 2 (permAlpha i)).val) % 4 =
    ((actAlphaB (b0, b1, b2)).1.val * (qMod4 0 i).val +
     (actAlphaB (b0, b1, b2)).2.1.val * (qMod4 1 i).val +
     (actAlphaB (b0, b1, b2)).2.2.val * (qMod4 2 i).val) % 4 := by
  decide

private theorem q_actGalB : ∀ (b0 b1 b2 : Fin 4) (i : Fin 8),
    (b0.val * (qMod4 0 (permGal i)).val + b1.val * (qMod4 1 (permGal i)).val + b2.val * (qMod4 2 (permGal i)).val) % 4 =
    ((actGalB (b0, b1, b2)).1.val * (qMod4 0 i).val +
     (actGalB (b0, b1, b2)).2.1.val * (qMod4 1 i).val +
     (actGalB (b0, b1, b2)).2.2.val * (qMod4 2 i).val) % 4 := by
  decide

private theorem Ldiag_eq_step_alpha {R : Type} [CommRing R] (I a c : R) (b : Fin 4 × Fin 4 × Fin 4)
    (h : P0 (applySRing (applyTbRing I b.1 b.2.1 b.2.2 (Ldiag a c))) =
         P1 (applySRing (applyTbRing I b.1 b.2.1 b.2.2 (Ldiag a c))) ∧
         P1 (applySRing (applyTbRing I b.1 b.2.1 b.2.2 (Ldiag a c))) =
         P2 (applySRing (applyTbRing I b.1 b.2.1 b.2.2 (Ldiag a c)))) :
    let b' := actAlphaB b
    P0 (applySRing (applyTbRing I b'.1 b'.2.1 b'.2.2 (Ldiag a c))) =
    P1 (applySRing (applyTbRing I b'.1 b'.2.1 b'.2.2 (Ldiag a c))) ∧
    P1 (applySRing (applyTbRing I b'.1 b'.2.1 b'.2.2 (Ldiag a c))) =
    P2 (applySRing (applyTbRing I b'.1 b'.2.1 b'.2.2 (Ldiag a c))) := by
  intro b'
  have hTb : applyTbRing I b'.1 b'.2.1 b'.2.2 (Ldiag a c) =
             fun i => applyTbRing I b.1 b.2.1 b.2.2 (Ldiag a c) (permAlpha i) := by
    funext i
    unfold applyTbRing
    have hL : Ldiag a c (permAlpha i) = Ldiag a c i := by match i with | 0|1|2|3|4|5|6|7 => rfl
    have hq := q_actAlphaB b.1 b.2.1 b.2.2 i
    have hqFin : (⟨((actAlphaB (b.1, b.2.1, b.2.2)).1.val * (qMod4 0 i).val +
                   (actAlphaB (b.1, b.2.1, b.2.2)).2.1.val * (qMod4 1 i).val +
                   (actAlphaB (b.1, b.2.1, b.2.2)).2.2.val * (qMod4 2 i).val) % 4,
                  Nat.mod_lt _ (by decide)⟩ : Fin 4) =
                 ⟨(b.1.val * (qMod4 0 (permAlpha i)).val +
                   b.2.1.val * (qMod4 1 (permAlpha i)).val +
                   b.2.2.val * (qMod4 2 (permAlpha i)).val) % 4,
                  Nat.mod_lt _ (by decide)⟩ := Fin.ext hq.symm
    rw [hL, hqFin]
  have hS : applySRing (applyTbRing I b'.1 b'.2.1 b'.2.2 (Ldiag a c)) =
            fun i => applySRing (applyTbRing I b.1 b.2.1 b.2.2 (Ldiag a c)) (iterPerm permAlpha 6 i) := by
    funext i
    rw [hTb, (S_conjugation_relations _).2.1 i]
    have hinv : permAlphaInv i = iterPerm permAlpha 6 i := iterPermAlphaInv_eq_alpha ⟨1, by decide⟩ i
    rw [hinv]
  have ⟨h0, h1, h2⟩ := P012_iterPermAlpha 6 (applySRing (applyTbRing I b.1 b.2.1 b.2.2 (Ldiag a c)))
  rw [hS, h0, h1, h2]
  exact h

private theorem Ldiag_eq_step_gal {R : Type} [CommRing R] (I a c : R) (b : Fin 4 × Fin 4 × Fin 4)
    (h : P0 (applySRing (applyTbRing I b.1 b.2.1 b.2.2 (Ldiag a c))) =
         P1 (applySRing (applyTbRing I b.1 b.2.1 b.2.2 (Ldiag a c))) ∧
         P1 (applySRing (applyTbRing I b.1 b.2.1 b.2.2 (Ldiag a c))) =
         P2 (applySRing (applyTbRing I b.1 b.2.1 b.2.2 (Ldiag a c)))) :
    let b' := actGalB b
    P0 (applySRing (applyTbRing I b'.1 b'.2.1 b'.2.2 (Ldiag a c))) =
    P1 (applySRing (applyTbRing I b'.1 b'.2.1 b'.2.2 (Ldiag a c))) ∧
    P1 (applySRing (applyTbRing I b'.1 b'.2.1 b'.2.2 (Ldiag a c))) =
    P2 (applySRing (applyTbRing I b'.1 b'.2.1 b'.2.2 (Ldiag a c))) := by
  intro b'
  have hTb : applyTbRing I b'.1 b'.2.1 b'.2.2 (Ldiag a c) =
             fun i => applyTbRing I b.1 b.2.1 b.2.2 (Ldiag a c) (permGal i) := by
    funext i
    unfold applyTbRing
    have hL : Ldiag a c (permGal i) = Ldiag a c i := by match i with | 0|1|2|3|4|5|6|7 => rfl
    have hq := q_actGalB b.1 b.2.1 b.2.2 i
    have hqFin : (⟨((actGalB (b.1, b.2.1, b.2.2)).1.val * (qMod4 0 i).val +
                   (actGalB (b.1, b.2.1, b.2.2)).2.1.val * (qMod4 1 i).val +
                   (actGalB (b.1, b.2.1, b.2.2)).2.2.val * (qMod4 2 i).val) % 4,
                  Nat.mod_lt _ (by decide)⟩ : Fin 4) =
                 ⟨(b.1.val * (qMod4 0 (permGal i)).val +
                   b.2.1.val * (qMod4 1 (permGal i)).val +
                   b.2.2.val * (qMod4 2 (permGal i)).val) % 4,
                  Nat.mod_lt _ (by decide)⟩ := Fin.ext hq.symm
    rw [hL, hqFin]
  have hS : applySRing (applyTbRing I b'.1 b'.2.1 b'.2.2 (Ldiag a c)) =
            fun i => applySRing (applyTbRing I b.1 b.2.1 b.2.2 (Ldiag a c)) (permGal i) := by
    funext i
    rw [hTb, (S_conjugation_relations _).1 i]
  rw [hS]
  exact P012_eq_permGal _ h.1 h.2

private theorem Ldiag_eq_iter_alpha {R : Type} [CommRing R] (I a c : R) (r : Nat) (b : Fin 4 × Fin 4 × Fin 4)
    (h : P0 (applySRing (applyTbRing I b.1 b.2.1 b.2.2 (Ldiag a c))) =
         P1 (applySRing (applyTbRing I b.1 b.2.1 b.2.2 (Ldiag a c))) ∧
         P1 (applySRing (applyTbRing I b.1 b.2.1 b.2.2 (Ldiag a c))) =
         P2 (applySRing (applyTbRing I b.1 b.2.1 b.2.2 (Ldiag a c)))) :
    let b' := iterAct actAlphaB r b
    P0 (applySRing (applyTbRing I b'.1 b'.2.1 b'.2.2 (Ldiag a c))) =
    P1 (applySRing (applyTbRing I b'.1 b'.2.1 b'.2.2 (Ldiag a c))) ∧
    P1 (applySRing (applyTbRing I b'.1 b'.2.1 b'.2.2 (Ldiag a c))) =
    P2 (applySRing (applyTbRing I b'.1 b'.2.1 b'.2.2 (Ldiag a c))) := by
  induction r with
  | zero => exact h
  | succ k ih => exact Ldiag_eq_step_alpha I a c (iterAct actAlphaB k b) ih

private theorem Ldiag_eq_iter_gal {R : Type} [CommRing R] (I a c : R) (s : Nat) (b : Fin 4 × Fin 4 × Fin 4)
    (h : P0 (applySRing (applyTbRing I b.1 b.2.1 b.2.2 (Ldiag a c))) =
         P1 (applySRing (applyTbRing I b.1 b.2.1 b.2.2 (Ldiag a c))) ∧
         P1 (applySRing (applyTbRing I b.1 b.2.1 b.2.2 (Ldiag a c))) =
         P2 (applySRing (applyTbRing I b.1 b.2.1 b.2.2 (Ldiag a c)))) :
    let b' := iterAct actGalB s b
    P0 (applySRing (applyTbRing I b'.1 b'.2.1 b'.2.2 (Ldiag a c))) =
    P1 (applySRing (applyTbRing I b'.1 b'.2.1 b'.2.2 (Ldiag a c))) ∧
    P1 (applySRing (applyTbRing I b'.1 b'.2.1 b'.2.2 (Ldiag a c))) =
    P2 (applySRing (applyTbRing I b'.1 b'.2.1 b'.2.2 (Ldiag a c))) := by
  induction s with
  | zero => exact h
  | succ k ih => exact Ldiag_eq_step_gal I a c (iterAct actGalB k b) ih

def orbitRep : Fin 6 → Fin 4 × Fin 4 × Fin 4
  | 0 => (0, 0, 0) | 1 => (1, 0, 0) | 2 => (2, 0, 0)
  | 3 => (3, 0, 0) | 4 => (0, 1, 0) | 5 => (1, 1, 0)

def orbitWitness (b0 b1 b2 : Fin 4) : Fin 6 × Fin 7 × Fin 3 :=
  match b0.val, b1.val, b2.val with
  | 0, 0, 0 => (0, 0, 0) | 0, 0, 1 => (1, 1, 0) | 0, 0, 2 => (2, 1, 0) | 0, 0, 3 => (3, 1, 0)
  | 0, 1, 0 => (4, 0, 0) | 0, 1, 1 => (5, 5, 1) | 0, 1, 2 => (5, 6, 1) | 0, 1, 3 => (3, 3, 0)
  | 0, 2, 0 => (2, 4, 0) | 0, 2, 1 => (4, 4, 0) | 0, 2, 2 => (2, 3, 0) | 0, 2, 3 => (5, 5, 2)
  | 0, 3, 0 => (5, 1, 2) | 0, 3, 1 => (1, 3, 0) | 0, 3, 2 => (4, 2, 2) | 0, 3, 3 => (4, 1, 2)
  | 1, 0, 0 => (1, 0, 0) | 1, 0, 1 => (4, 4, 1) | 1, 0, 2 => (5, 2, 1) | 1, 0, 3 => (4, 3, 2)
  | 1, 1, 0 => (5, 0, 0) | 1, 1, 1 => (3, 2, 0) | 1, 1, 2 => (4, 4, 2) | 1, 1, 3 => (5, 3, 0)
  | 1, 2, 0 => (5, 1, 0) | 1, 2, 1 => (1, 5, 0) | 1, 2, 2 => (4, 3, 0) | 1, 2, 3 => (4, 1, 0)
  | 1, 3, 0 => (5, 3, 2) | 1, 3, 1 => (4, 5, 0) | 1, 3, 2 => (1, 6, 0) | 1, 3, 3 => (4, 0, 2)
  | 2, 0, 0 => (2, 0, 0) | 2, 0, 1 => (4, 0, 1) | 2, 0, 2 => (2, 5, 0) | 2, 0, 3 => (5, 2, 0)
  | 2, 1, 0 => (1, 4, 0) | 2, 1, 1 => (4, 6, 0) | 2, 1, 2 => (5, 5, 0) | 2, 1, 3 => (4, 2, 1)
  | 2, 2, 0 => (2, 6, 0) | 2, 2, 1 => (4, 6, 2) | 2, 2, 2 => (2, 2, 0) | 2, 2, 3 => (5, 3, 1)
  | 2, 3, 0 => (3, 4, 0) | 2, 3, 1 => (5, 4, 0) | 2, 3, 2 => (4, 3, 1) | 2, 3, 3 => (5, 0, 2)
  | 3, 0, 0 => (3, 0, 0) | 3, 0, 1 => (5, 0, 1) | 3, 0, 2 => (4, 5, 2) | 3, 0, 3 => (5, 6, 0)
  | 3, 1, 0 => (4, 2, 0) | 3, 1, 1 => (5, 4, 1) | 3, 1, 2 => (3, 6, 0) | 3, 1, 3 => (5, 6, 2)
  | 3, 2, 0 => (4, 6, 1) | 3, 2, 1 => (5, 2, 2) | 3, 2, 2 => (5, 4, 2) | 3, 2, 3 => (3, 5, 0)
  | 3, 3, 0 => (4, 5, 1) | 3, 3, 1 => (4, 1, 1) | 3, 3, 2 => (5, 1, 1) | 3, 3, 3 => (1, 2, 0)
  | _, _, _ => (0, 0, 0)

private theorem orbitWitness_correct :
    ∀ b0 b1 b2 : Fin 4,
      let w := orbitWitness b0 b1 b2
      iterAct actAlphaB w.2.1.val (iterAct actGalB w.2.2.val (orbitRep w.1)) = (b0, b1, b2) := by
  decide

private theorem applyTbRing_T1 {R : Type} [CommRing R] (I : R) (k : Fin 4) (u : Fin 8 → R) :
    applyTbRing I k 0 0 u = applyT1PowRing I k u := by
  funext a; unfold applyTbRing applyT1PowRing; simp

/-- Theorem 5c (Complete Symbolic Proof over EVERY CommRing R with I^2 = -1):
    For ALL 64 elements b = (b0, b1, b2) in (Z/4Z)^3 and ALL a, c in R,
    L_diag(a, c) = [a, c, ..., c] satisfies F_1(S T_b L_diag) = F_2(S T_b L_diag) = 0 identically,
    certifying L_diag subset V(I_10(H_7)) across the entire 72-dimensional defining ideal! -/
theorem Ldiag_in_V_I10_all64 {R : Type} [CommRing R] (I a c : R) (hI : I * I = -1)
    (b0 b1 b2 : Fin 4) :
    P0 (applySRing (applyTbRing I b0 b1 b2 (Ldiag a c))) =
      P1 (applySRing (applyTbRing I b0 b1 b2 (Ldiag a c))) ∧
    P1 (applySRing (applyTbRing I b0 b1 b2 (Ldiag a c))) =
      P2 (applySRing (applyTbRing I b0 b1 b2 (Ldiag a c))) := by
  have heq := orbitWitness_correct b0 b1 b2
  dsimp only at heq
  let w := orbitWitness b0 b1 b2
  have hrep : P0 (applySRing (applyTbRing I (orbitRep w.1).1 (orbitRep w.1).2.1 (orbitRep w.1).2.2 (Ldiag a c))) =
              P1 (applySRing (applyTbRing I (orbitRep w.1).1 (orbitRep w.1).2.1 (orbitRep w.1).2.2 (Ldiag a c))) ∧
              P1 (applySRing (applyTbRing I (orbitRep w.1).1 (orbitRep w.1).2.1 (orbitRep w.1).2.2 (Ldiag a c))) =
              P2 (applySRing (applyTbRing I (orbitRep w.1).1 (orbitRep w.1).2.1 (orbitRep w.1).2.2 (Ldiag a c))) := by
    generalize w.1 = k
    match k with
    | 0 => simp only [orbitRep]; rw [applyTbRing_T1]; exact Ldiag_T1_orbits_symbolic I a c 0
    | 1 => simp only [orbitRep]; rw [applyTbRing_T1]; exact Ldiag_T1_orbits_symbolic I a c 1
    | 2 => simp only [orbitRep]; rw [applyTbRing_T1]; exact Ldiag_T1_orbits_symbolic I a c 2
    | 3 => simp only [orbitRep]; rw [applyTbRing_T1]; exact Ldiag_T1_orbits_symbolic I a c 3
    | 4 => simp only [orbitRep]; exact Ldiag_rep010_symbolic I a c hI
    | 5 => simp only [orbitRep]; exact Ldiag_rep110_symbolic I a c hI
  have hstep := Ldiag_eq_iter_alpha I a c w.2.1.val _ (Ldiag_eq_iter_gal I a c w.2.2.val (orbitRep w.1) hrep)
  simpa [w, heq] using hstep

#print axioms quad_weights_36_distinct
#print axioms S_conjugation_relations
#print axioms seven_piGal_3planes_in_V_F1234
#print axioms piGal_not_in_V_I10_witness
#print axioms Ldiag_in_V_F1234
#print axioms Ldiag_T1_orbits_symbolic
#print axioms Ldiag_in_V_I10_all64

end H7SchemeIdeal
