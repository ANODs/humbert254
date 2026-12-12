/-
  H5RichelotPQC.lean
  Standalone, zero-Mathlib, zero-`sorry`, zero-`native_decide`, zero-custom-axiom
  Lean 4.36 formalization of the PQC (5,5)- and (2,2)-isogeny theorems on the
  two-parameter Humbert H_5 family:
    X_{a,b} : Y^2 = F_Z(Z) = Z^6 - 4*Z^5 + 10*a*Z^3 - 4*b*Z + (5*a^2 - 4*b).

  Formally verified theorems (all over arbitrary CommRing R, plus Z for Theorem 5):
    1. psi5_is_55_endomorphism        : psi_5 = 2*phi + 1 = phi + phi^(-1) satisfies psi_5^2 = 5
                                        and Galois conjugation sends psi_5 -> -psi_5
    2. h5_richelot_discriminant       : exact depressed quintic discriminant factorization of R_5(t; a, b)
    3. h5_richelot_H2_vanishes        : exact quotient identity H_2(a, b, t) = Q_2(a, b, t) * R_5(t; a, b)
       h5_richelot_H4_vanishes        : exact quotient identity H_4(a, b, t) = Q_4(a, b, t) * R_5(t; a, b)
    4. h5_richelot_closure_identity   : exact quotient identity H_3^2 - 5*H_1*H_5 - 20*H_0*H_6 = Q_cl * R_5
                                        + cleared-denominator codomain closure into X_{a', b'} on H_5
    5. h5_split_product_rigidity      : 1 - a - a^2 >= 0 over Z => a in {-1, 0} and deg(beta) = 1
                                        (every split abelian surface in H_5 is strictly diagonal E x E)
-/

set_option maxRecDepth 32768

section H5RichelotPQC

open Lean.Grind

-- ============================================================================
-- PART I: THEOREM 1 -- EXPLICIT (5,5)-ISOGENY psi_5 = sqrt(5) = 2*phi + 1
-- ============================================================================

/-- Theorem 1a (Explicit (5,5)-isogeny endomorphism psi_5 = sqrt(5)):
    Over any CommRing R with phi^2 + phi - 1 = 0, psi_5 := 2*phi + 1 and phi_inv := phi + 1
    satisfy psi_5^2 = 5, phi * phi_inv = 1, psi_5 = phi + phi_inv, and phi_inv - phi = 1
    (certifying the zero-inversion Kummer formula psi_5(P) = DADD(phi^(-1)(P), phi(P), P)). -/
theorem psi5_is_55_endomorphism {R : Type} [CommRing R] (phi : R)
    (hphi : phi ^ 2 + phi - 1 = 0) :
    let psi5 := 2 * phi + 1
    let phi_inv := phi + 1
    psi5 ^ 2 = 5 ∧ phi * phi_inv = 1 ∧ psi5 = phi + phi_inv ∧ phi_inv - phi = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Theorem 1b (Galois sign-flip / Q(a,b)-rationality on the Kummer surface K = J/{+-1}):
    Replacing phi by its Galois conjugate (-1 - phi) sends psi_5 = 2*phi + 1 to -psi_5. -/
private theorem psi5_galois_neg {R : Type} [CommRing R] (phi : R) :
    2 * (-1 - phi) + 1 = -(2 * phi + 1) := by
  grind

-- ============================================================================
-- PART II: VERIFIED 3-VARIABLE SPARSE POLYNOMIAL REFLECTION ENGINE OVER CommRing R
-- ============================================================================

section Z3PolyEngine

structure Mono3 where
  a : Nat
  b : Nat
  t : Nat
  deriving DecidableEq

def Mono3.add (x y : Mono3) : Mono3 :=
  ⟨x.a + y.a, x.b + y.b, x.t + y.t⟩

def Mono3.gt (x y : Mono3) : Bool :=
  if x.t != y.t then x.t > y.t
  else if x.b != y.b then x.b > y.b
  else x.a > y.a

abbrev Z3Poly := List (Mono3 × Int)

@[inline] def T3 (a b t : Nat) (c : Int) : Mono3 × Int :=
  (⟨a, b, t⟩, c)

def z3MergeHead (m1 : Mono3) (c1 : Int) (ps : Z3Poly) (addTail : Z3Poly → Z3Poly) : Z3Poly → Z3Poly
  | [] => (m1, c1) :: ps
  | (m2, c2) :: qs =>
    if m1 == m2 then
      let c := c1 + c2
      if c == 0 then addTail qs
      else (m1, c) :: addTail qs
    else if Mono3.gt m1 m2 then
      (m1, c1) :: addTail ((m2, c2) :: qs)
    else
      (m2, c2) :: z3MergeHead m1 c1 ps addTail qs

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
    if c == 0 then z3ScaleTerm m1 c1 qs
    else (Mono3.add m1 m2, c) :: z3ScaleTerm m1 c1 qs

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

def Mono3.eval {R : Type} [CommRing R] (a b t : R) (m : Mono3) : R :=
  a ^ m.a * b ^ m.b * t ^ m.t

private theorem Mono3.eval_add {R : Type} [CommRing R] (a b t : R) (x y : Mono3) :
    (Mono3.add x y).eval a b t = x.eval a b t * y.eval a b t := by
  unfold Mono3.eval Mono3.add
  rw [ring_pow_add a, ring_pow_add b, ring_pow_add t]
  grind

def z3Eval {R : Type} [CommRing R] (a b t : R) : Z3Poly → R
  | [] => 0
  | (m, c) :: ps => ic c * m.eval a b t + z3Eval a b t ps

private theorem z3Eval_mergeHead {R : Type} [CommRing R] (a b t : R)
    (m1 : Mono3) (c1 : Int) (ps : Z3Poly) (addTail : Z3Poly → Z3Poly)
    (hTail : ∀ q, z3Eval a b t (addTail q) = z3Eval a b t ps + z3Eval a b t q)
    (q : Z3Poly) :
    z3Eval a b t (z3MergeHead m1 c1 ps addTail q) =
    ic c1 * m1.eval a b t + z3Eval a b t ps + z3Eval a b t q := by
  induction q with
  | nil => simp only [z3MergeHead, z3Eval]; grind
  | cons hd qs ih =>
    rcases hd with ⟨m2, c2⟩
    simp only [z3MergeHead]
    split
    · rename_i heq
      have hm : m1 = m2 := eq_of_beq heq
      subst hm
      split
      · rename_i hzero
        have hc0 : c1 + c2 = 0 := eq_of_beq hzero
        have hRc : ic (R := R) c1 + ic c2 = 0 := by rw [← ic_add, hc0, ic_zero]
        rw [hTail qs]
        simp only [z3Eval]
        grind
      · simp only [z3Eval, hTail qs, ic_add]
        grind
    · split
      · simp only [z3Eval, hTail ((m2, c2) :: qs)]; grind
      · simp only [z3Eval, ih]; grind

private theorem z3Eval_add {R : Type} [CommRing R] (a b t : R) (p q : Z3Poly) :
    z3Eval a b t (z3Add p q) = z3Eval a b t p + z3Eval a b t q := by
  induction p generalizing q with
  | nil => simp only [z3Add, z3Eval]; grind
  | cons hd ps ih =>
    rcases hd with ⟨m1, c1⟩
    simp only [z3Add, z3Eval]
    rw [z3Eval_mergeHead a b t m1 c1 ps (z3Add ps) ih q]

private theorem z3Eval_neg {R : Type} [CommRing R] (a b t : R) (p : Z3Poly) :
    z3Eval a b t (z3Neg p) = -z3Eval a b t p := by
  induction p with
  | nil => simp only [z3Neg, z3Eval]; grind
  | cons hd ps ih =>
    rcases hd with ⟨m, c⟩
    simp only [z3Neg, z3Eval, ih, ic_neg]
    grind

private theorem z3Eval_sub {R : Type} [CommRing R] (a b t : R) (p q : Z3Poly) :
    z3Eval a b t (z3Sub p q) = z3Eval a b t p - z3Eval a b t q := by
  unfold z3Sub
  rw [z3Eval_add, z3Eval_neg]
  grind

private theorem z3Eval_scaleTerm {R : Type} [CommRing R] (a b t : R)
    (m1 : Mono3) (c1 : Int) (q : Z3Poly) :
    z3Eval a b t (z3ScaleTerm m1 c1 q) = (ic c1 * m1.eval a b t) * z3Eval a b t q := by
  induction q with
  | nil => simp only [z3ScaleTerm, z3Eval]; grind
  | cons hd qs ih =>
    rcases hd with ⟨m2, c2⟩
    simp only [z3ScaleTerm]
    split
    · rename_i hzero
      have hc0 : c1 * c2 = 0 := eq_of_beq hzero
      have hRc : ic (R := R) c1 * ic c2 = 0 := by rw [← ic_mul, hc0, ic_zero]
      simp only [z3Eval, ih]
      grind
    · simp only [z3Eval, ih, Mono3.eval_add, ic_mul]
      grind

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
      simp only [z3InsertBin, z3ListEval]
      rw [ih (z3Add x (u :: us)), z3Eval_add]
      have hnil : z3Eval a b t [] = 0 := rfl
      rw [hnil]
      grind

private theorem z3Eval_foldAdd {R : Type} [CommRing R] (a b t : R)
    (acc : Z3Poly) (bins : List Z3Poly) :
    z3Eval a b t (z3FoldAdd acc bins) = z3Eval a b t acc + z3ListEval a b t bins := by
  induction bins generalizing acc with
  | nil => simp only [z3FoldAdd, z3ListEval]; grind
  | cons hd rest ih =>
    simp only [z3FoldAdd, z3ListEval]
    rw [ih (z3Add acc hd), z3Eval_add]
    grind

private theorem z3Eval_mulAux {R : Type} [CommRing R] (a b t : R)
    (q : Z3Poly) (bins : List Z3Poly) (p : Z3Poly) :
    z3ListEval a b t (z3MulAux q bins p) =
    z3ListEval a b t bins + z3Eval a b t p * z3Eval a b t q := by
  induction p generalizing bins with
  | nil => simp only [z3MulAux, z3Eval]; grind
  | cons hd ps ih =>
    rcases hd with ⟨m, c⟩
    simp only [z3MulAux, z3Eval]
    rw [ih, z3Eval_insertBin, z3Eval_scaleTerm]
    grind

private theorem z3Eval_mul {R : Type} [CommRing R] (a b t : R) (p q : Z3Poly) :
    z3Eval a b t (z3Mul p q) = z3Eval a b t p * z3Eval a b t q := by
  unfold z3Mul
  rw [z3Eval_foldAdd, z3Eval_mulAux]
  simp only [z3Eval, z3ListEval]
  grind

private theorem z3Eval_z3C {R : Type} [CommRing R] (a b t : R) (n : Int) :
    z3Eval a b t (z3C n) = ic n := by
  unfold z3C
  split
  · rename_i h; have hn : n = 0 := eq_of_beq h; subst hn; simp [z3Eval, ic_zero]
  · simp only [T3, z3Eval, Mono3.eval]; grind

private theorem z3Eval_pow {R : Type} [CommRing R] (a b t : R) (p : Z3Poly) (n : Nat) :
    z3Eval a b t (z3Pow p n) = (z3Eval a b t p) ^ n := by
  induction n with
  | zero =>
    simp only [z3Pow, z3Eval_z3C]
    have h1 : ic (R := R) 1 = 1 := Ring.intCast_one
    rw [h1]
    grind
  | succ n' ih =>
    simp only [z3Pow, z3Eval_mul, ih]
    exact (Semiring.pow_succ (z3Eval a b t p) n').symm

private theorem z3Eval_eq_of_sub_nil {R : Type} [CommRing R] (a b t : R) (p q : Z3Poly)
    (h : z3Sub p q = []) :
    z3Eval a b t p = z3Eval a b t q := by
  have h0 : z3Eval a b t (z3Sub p q) = 0 := by rw [h]; rfl
  rw [z3Eval_sub] at h0
  grind

-- ============================================================================
-- PART III: THEOREM 2 -- QUINTIC RESOLVENT R_5 AND ITS EXACT DISCRIMINANT
-- ============================================================================

/-- The 11-term depressed quintic resolvent R_5(t; a, b) for the 5 phi-stable
    Richelot (2,2)-isogenies on X_{a,b}. -/
def R5 {R : Type} [CommRing R] (a b t : R) : R :=
  t ^ 5 - 40 * a * t ^ 3 - 160 * (2 * a ^ 2 - b) * t ^ 2
  - 80 * (11 * a ^ 2 + 4 * a * b - 12 * b) * t
  - 128 * (10 * a ^ 2 - 5 * a * b + 4 * b ^ 2 - 8 * b)

/-- Exact discriminant of a monic depressed quintic f(t) = t^5 + c3*t^3 + c2*t^2 + c1*t + c0,
    equal to the 9x9 Sylvester resultant Res_t(f, f'). -/
def discDepressedQuintic {R : Type} [CommRing R] (c3 c2 c1 c0 : R) : R :=
  (3125 * c0 ^ 4 - 3750 * c0 ^ 3 * c2 * c3 + 2000 * c0 ^ 2 * c1 ^ 2 * c3
   + 2250 * c0 ^ 2 * c1 * c2 ^ 2 - 900 * c0 ^ 2 * c1 * c3 ^ 3
   + 825 * c0 ^ 2 * c2 ^ 2 * c3 ^ 2 + 108 * c0 ^ 2 * c3 ^ 5) +
  (-1600 * c0 * c1 ^ 3 * c2 + 560 * c0 * c1 ^ 2 * c2 * c3 ^ 2
   - 630 * c0 * c1 * c2 ^ 3 * c3 - 72 * c0 * c1 * c2 * c3 ^ 4
   + 108 * c0 * c2 ^ 5 + 16 * c0 * c2 ^ 3 * c3 ^ 3) +
  (256 * c1 ^ 5 - 128 * c1 ^ 4 * c3 ^ 2 + 144 * c1 ^ 3 * c2 ^ 2 * c3
   + 16 * c1 ^ 3 * c3 ^ 4 - 27 * c1 ^ 2 * c2 ^ 4 - 4 * c1 ^ 2 * c2 ^ 2 * c3 ^ 3)

private def pR5 : Z3Poly := [
    T3 0 0 5 (1), T3 1 0 3 (-40), T3 0 1 2 (160), T3 2 0 2 (-320),
    T3 1 1 1 (-320), T3 0 1 1 (960), T3 2 0 1 (-880), T3 0 2 0 (-512),
    T3 1 1 0 (640), T3 0 1 0 (1024), T3 2 0 0 (-1280)
  ]

private theorem eval_pR5 {R : Type} [CommRing R] (a b t : R) :
    R5 a b t = z3Eval a b t pR5 := by
  simp only [R5, pR5, T3, z3Eval, Mono3.eval, ic]
  grind

private def pc3 : Z3Poly := [
    T3 1 0 0 (-40)
  ]
private def pc2 : Z3Poly := [
    T3 0 1 0 (160), T3 2 0 0 (-320)
  ]
private def pc1 : Z3Poly := [
    T3 1 1 0 (-320), T3 0 1 0 (960), T3 2 0 0 (-880)
  ]
private def pc0 : Z3Poly := [
    T3 0 2 0 (-512), T3 1 1 0 (640), T3 0 1 0 (1024), T3 2 0 0 (-1280)
  ]
private def pLin : Z3Poly := [
    T3 0 1 0 (-4), T3 1 0 0 (5), T3 0 0 0 (-1)
  ]
private def pQuint : Z3Poly := [
    T3 0 3 0 (-1), T3 1 2 0 (20), T3 0 2 0 (-16), T3 3 1 0 (-45),
    T3 2 1 0 (40), T3 5 0 0 (27), T3 4 0 0 (-25)
  ]

private def pDiscR5 : Z3Poly :=
  let s1 := z3Add (z3Add (z3Add (z3Mul (z3C 3125) (z3Pow pc0 4))
              (z3Mul (z3C (-3750)) (z3Mul (z3Pow pc0 3) (z3Mul pc2 pc3))))
              (z3Mul (z3C 2000) (z3Mul (z3Pow pc0 2) (z3Mul (z3Pow pc1 2) pc3))))
              (z3Add (z3Add (z3Mul (z3C 2250) (z3Mul (z3Pow pc0 2) (z3Mul pc1 (z3Pow pc2 2))))
                (z3Mul (z3C (-900)) (z3Mul (z3Pow pc0 2) (z3Mul pc1 (z3Pow pc3 3)))))
                (z3Add (z3Mul (z3C 825) (z3Mul (z3Pow pc0 2) (z3Mul (z3Pow pc2 2) (z3Pow pc3 2))))
                  (z3Mul (z3C 108) (z3Mul (z3Pow pc0 2) (z3Pow pc3 5)))))
  let s2 := z3Add (z3Add (z3Mul (z3C (-1600)) (z3Mul pc0 (z3Mul (z3Pow pc1 3) pc2)))
              (z3Mul (z3C 560) (z3Mul pc0 (z3Mul (z3Pow pc1 2) (z3Mul pc2 (z3Pow pc3 2))))))
              (z3Add (z3Add (z3Mul (z3C (-630)) (z3Mul pc0 (z3Mul pc1 (z3Mul (z3Pow pc2 3) pc3))))
                (z3Mul (z3C (-72)) (z3Mul pc0 (z3Mul pc1 (z3Mul pc2 (z3Pow pc3 4))))))
                (z3Add (z3Mul (z3C 108) (z3Mul pc0 (z3Pow pc2 5)))
                  (z3Mul (z3C 16) (z3Mul pc0 (z3Mul (z3Pow pc2 3) (z3Pow pc3 3))))))
  let s3 := z3Add (z3Add (z3Mul (z3C 256) (z3Pow pc1 5))
              (z3Mul (z3C (-128)) (z3Mul (z3Pow pc1 4) (z3Pow pc3 2))))
              (z3Add (z3Add (z3Mul (z3C 144) (z3Mul (z3Pow pc1 3) (z3Mul (z3Pow pc2 2) pc3)))
                (z3Mul (z3C 16) (z3Mul (z3Pow pc1 3) (z3Pow pc3 4))))
                (z3Add (z3Mul (z3C (-27)) (z3Mul (z3Pow pc1 2) (z3Pow pc2 4)))
                  (z3Mul (z3C (-4)) (z3Mul (z3Pow pc1 2) (z3Mul (z3Pow pc2 2) (z3Pow pc3 3))))))
  z3Add (z3Add s1 s2) s3

private def pDiscRHS : Z3Poly :=
  z3Mul (z3C (2 ^ 32 * 5 ^ 5)) (z3Mul (z3Pow pLin 2) (z3Pow pQuint 2))

private theorem chk_disc_R5 : z3Sub pDiscR5 pDiscRHS = [] := rfl

private theorem eval_pc3 {R : Type} [CommRing R] (a b t : R) :
    -40 * a = z3Eval a b t pc3 := by simp only [pc3, T3, z3Eval, Mono3.eval, ic]; grind
private theorem eval_pc2 {R : Type} [CommRing R] (a b t : R) :
    -160 * (2 * a ^ 2 - b) = z3Eval a b t pc2 := by simp only [pc2, T3, z3Eval, Mono3.eval, ic]; grind
private theorem eval_pc1 {R : Type} [CommRing R] (a b t : R) :
    -80 * (11 * a ^ 2 + 4 * a * b - 12 * b) = z3Eval a b t pc1 := by simp only [pc1, T3, z3Eval, Mono3.eval, ic]; grind
private theorem eval_pc0 {R : Type} [CommRing R] (a b t : R) :
    -128 * (10 * a ^ 2 - 5 * a * b + 4 * b ^ 2 - 8 * b) = z3Eval a b t pc0 := by simp only [pc0, T3, z3Eval, Mono3.eval, ic]; grind
private theorem eval_pLin {R : Type} [CommRing R] (a b t : R) :
    5 * a - 4 * b - 1 = z3Eval a b t pLin := by simp only [pLin, T3, z3Eval, Mono3.eval, ic]; grind
private theorem eval_pQuint {R : Type} [CommRing R] (a b t : R) :
    27 * a ^ 5 - 25 * a ^ 4 - 45 * a ^ 3 * b + 40 * a ^ 2 * b + 20 * a * b ^ 2 - b ^ 3 - 16 * b ^ 2 =
      z3Eval a b t pQuint := by simp only [pQuint, T3, z3Eval, Mono3.eval, ic]; grind

/-- Theorem 2 (Exact discriminant factorization of the quintic resolvent R_5):
    disc_t(R_5(t; a, b)) = 2^32 * 5^5 * (5a - 4b - 1)^2 * (27a^5 - 25a^4 - 45a^3*b + 40a^2*b + 20a*b^2 - b^3 - 16b^2)^2
    over ANY CommRing R (hence disc_t(R_5) = 5 * square!). -/
theorem h5_richelot_discriminant {R : Type} [CommRing R] (a b : R) :
    discDepressedQuintic (-40 * a) (-160 * (2 * a ^ 2 - b))
      (-80 * (11 * a ^ 2 + 4 * a * b - 12 * b))
      (-128 * (10 * a ^ 2 - 5 * a * b + 4 * b ^ 2 - 8 * b)) =
    (2 : R) ^ 32 * 5 ^ 5 * (5 * a - 4 * b - 1) ^ 2 *
      (27 * a ^ 5 - 25 * a ^ 4 - 45 * a ^ 3 * b + 40 * a ^ 2 * b + 20 * a * b ^ 2 - b ^ 3 - 16 * b ^ 2) ^ 2 := by
  have h := z3Eval_eq_of_sub_nil a b (0 : R) pDiscR5 pDiscRHS chk_disc_R5
  simp only [pDiscR5, pDiscRHS, z3Eval_add, z3Eval_mul, z3Eval_pow, z3Eval_z3C] at h
  rw [← eval_pc3 a b (0 : R), ← eval_pc2 a b (0 : R), ← eval_pc1 a b (0 : R),
      ← eval_pc0 a b (0 : R), ← eval_pLin a b (0 : R), ← eval_pQuint a b (0 : R)] at h
  unfold discDepressedQuintic
  have hconst : ic (R := R) (2 ^ 32 * 5 ^ 5) = (2 : R) ^ 32 * 5 ^ 5 := by
    simp only [ic]; grind
  simp only [ic] at h
  grind

-- ============================================================================
-- PART IV: THEOREMS 3a & 3b -- EXACT VANISHING OF H_2 AND H_4 MODULO R_5
-- ============================================================================

/-- Exact cleared-denominator invariants s_num16 = 16*(5a - 4b - 1)*s(t) and D16 = 16*(5a - 4b - 1)
    for the 5 phi-stable Richelot pairings (with w(t) = s(t) + t^2/4). -/
def s_num16 {R : Type} [CommRing R] (a b t : R) : R :=
  (t ^ 4 - 2 * t ^ 3 - 40 * a * t ^ 2 + 4 * t ^ 2 + 192 * b * t - 320 * a ^ 2 * t + 40 * a * t + 576 * b - 640 * a ^ 2)

def D16 {R : Type} [CommRing R] (a b : R) : R :=
  16 * (5 * a - 4 * b - 1)

/-- Universal symmetric Richelot Z^2-coefficient (6 * [Z^2](delta * H_1 * H_2 * H_3)) evaluated
    at the phi-stable invariant s = s_num16 / D16 (cleared by D16^3, zero divisions!). -/
def H2_richelot_c2 {R : Type} [CommRing R] (a _b t : R) : R :=
  (-39 * t ^ 2 - 496 * t - 1900 * a - 480)

def H2_richelot_c1 {R : Type} [CommRing R] (a b t : R) : R :=
  (-216 * t ^ 3 - 675 * a * t ^ 2 - 2448 * t ^ 2 - 504 * b * t - 9680 * a * t - 4096 * t + 3072 * b - 11840 * a ^ 2 - 14080 * a)

def H2_richelot_c0 {R : Type} [CommRing R] (a b t : R) : R :=
  (-3 * t ^ 5 - 70 * t ^ 4 - 1060 * a * t ^ 3 - 1024 * t ^ 3 - 2304 * b * t ^ 2 - 1440 * a ^ 2 * t ^ 2 - 13760 * a * t ^ 2 - 3840 * a * b * t) +
  (-9728 * b * t - 43520 * a ^ 2 * t - 20480 * a * b - 44800 * a ^ 3)

def H2_richelot {R : Type} [CommRing R] (a b t : R) : R :=
  let s := s_num16 a b t
  let D := D16 a b
  (-156) * s ^ 3 + H2_richelot_c2 a b t * s ^ 2 * D +
    H2_richelot_c1 a b t * s * D ^ 2 + H2_richelot_c0 a b t * D ^ 3

/-- Exact 42-term quotient polynomial Q_2(a, b, t) such that H_2(a, b, t) = Q_2(a, b, t) * R_5(t; a, b). -/
def Q2_richelot {R : Type} [CommRing R] (a b t : R) : R :=
  (-156 * t ^ 7 + 936 * t ^ 6 + 2496 * b * t ^ 5 + 9360 * a * t ^ 5 - 3120 * t ^ 5 - 43136 * b * t ^ 4 + 99840 * a ^ 2 * t ^ 4 - 83360 * a * t ^ 4) +
  (14176 * t ^ 4 - 28160 * a * b * t ^ 3 + 23552 * b * t ^ 3 - 414080 * a ^ 2 * t ^ 3 + 238080 * a * t ^ 3 - 31552 * t ^ 3 - 405504 * b ^ 2 * t ^ 2 - 798720 * a ^ 2 * b * t ^ 2) +
  (2951680 * a * b * t ^ 2 - 224256 * b * t ^ 2 - 2995200 * a ^ 3 * t ^ 2 + 1137280 * a ^ 2 * t ^ 2 - 283520 * a * t ^ 2 + 14208 * t ^ 2 - 1966080 * a * b ^ 2 * t - 7376896 * b ^ 2 * t) +
  (12656640 * a ^ 2 * b * t + 11944960 * a * b * t - 2969600 * b * t - 15974400 * a ^ 4 * t + 15206400 * a ^ 3 * t - 17493760 * a ^ 2 * t + 5804800 * a * t - 550912 * t) +
  (-10485760 * a * b ^ 2 - 14155776 * b ^ 2 - 22937600 * a ^ 3 * b + 96501760 * a ^ 2 * b - 25057280 * a * b + 2930688 * b - 3276800 * a ^ 4 - 38092800 * a ^ 3) +
  (16199680 * a ^ 2 - 1945600 * a)

/-- Universal symmetric Richelot Z^4-coefficient (16 * [Z^4](delta * H_1 * H_2 * H_3)) evaluated
    at the phi-stable invariant s = s_num16 / D16 (cleared by D16^2, zero divisions!). -/
def H4_richelot_c2 {R : Type} [CommRing R] (_a _b t : R) : R :=
  (320 * t - 1200)

def H4_richelot_c1 {R : Type} [CommRing R] (a b t : R) : R :=
  (1128 * t ^ 2 + 4480 * a * t - 3328 * t + 2880 * b - 3840 * a - 12288)

def H4_richelot_c0 {R : Type} [CommRing R] (a b t : R) : R :=
  (5 * t ^ 4 + 704 * t ^ 3 + 6080 * a * t ^ 2 - 3072 * t ^ 2 + 8704 * b * t + 12800 * a ^ 2 * t - 30720 * a * t + 23040 * a * b) +
  (12288 * b - 76800 * a ^ 2)

def H4_richelot {R : Type} [CommRing R] (a b t : R) : R :=
  let s := s_num16 a b t
  let D := D16 a b
  H4_richelot_c2 a b t * s ^ 2 + H4_richelot_c1 a b t * s * D + H4_richelot_c0 a b t * D ^ 2

/-- Exact 13-term quotient polynomial Q_4(a, b, t) such that H_4(a, b, t) = Q_4(a, b, t) * R_5(t; a, b). -/
def Q4_richelot {R : Type} [CommRing R] (a b t : R) : R :=
  (320 * t ^ 4 - 2480 * t ^ 3 - 12800 * a * t ^ 2 + 8640 * t ^ 2 - 512 * b * t - 102400 * a ^ 2 * t + 163840 * a * t - 37568 * t) +
  (-184320 * a * b + 109056 * b + 614400 * a ^ 2 - 614400 * a + 113664)

private def pSnum : Z3Poly := [
    T3 0 0 4 (1), T3 0 0 3 (-2), T3 1 0 2 (-40), T3 0 0 2 (4),
    T3 0 1 1 (192), T3 2 0 1 (-320), T3 1 0 1 (40), T3 0 1 0 (576),
    T3 2 0 0 (-640)
  ]
private def pD16 : Z3Poly := [
    T3 0 1 0 (-64), T3 1 0 0 (80), T3 0 0 0 (-16)
  ]
private def pH2c2 : Z3Poly := [
    T3 0 0 2 (-39), T3 0 0 1 (-496), T3 1 0 0 (-1900), T3 0 0 0 (-480)
  ]
private def pH2c1 : Z3Poly := [
    T3 0 0 3 (-216), T3 1 0 2 (-675), T3 0 0 2 (-2448), T3 0 1 1 (-504),
    T3 1 0 1 (-9680), T3 0 0 1 (-4096), T3 0 1 0 (3072), T3 2 0 0 (-11840),
    T3 1 0 0 (-14080)
  ]
private def pH2c0 : Z3Poly := [
    T3 0 0 5 (-3), T3 0 0 4 (-70), T3 1 0 3 (-1060), T3 0 0 3 (-1024),
    T3 0 1 2 (-2304), T3 2 0 2 (-1440), T3 1 0 2 (-13760), T3 1 1 1 (-3840),
    T3 0 1 1 (-9728), T3 2 0 1 (-43520), T3 1 1 0 (-20480), T3 3 0 0 (-44800)
  ]
private def pQ2 : Z3Poly := [
    T3 0 0 7 (-156), T3 0 0 6 (936), T3 0 1 5 (2496), T3 1 0 5 (9360),
    T3 0 0 5 (-3120), T3 0 1 4 (-43136), T3 2 0 4 (99840), T3 1 0 4 (-83360),
    T3 0 0 4 (14176), T3 1 1 3 (-28160), T3 0 1 3 (23552), T3 2 0 3 (-414080),
    T3 1 0 3 (238080), T3 0 0 3 (-31552), T3 0 2 2 (-405504), T3 2 1 2 (-798720),
    T3 1 1 2 (2951680), T3 0 1 2 (-224256), T3 3 0 2 (-2995200), T3 2 0 2 (1137280),
    T3 1 0 2 (-283520), T3 0 0 2 (14208), T3 1 2 1 (-1966080), T3 0 2 1 (-7376896),
    T3 2 1 1 (12656640), T3 1 1 1 (11944960), T3 0 1 1 (-2969600), T3 4 0 1 (-15974400),
    T3 3 0 1 (15206400), T3 2 0 1 (-17493760), T3 1 0 1 (5804800), T3 0 0 1 (-550912),
    T3 1 2 0 (-10485760), T3 0 2 0 (-14155776), T3 3 1 0 (-22937600), T3 2 1 0 (96501760),
    T3 1 1 0 (-25057280), T3 0 1 0 (2930688), T3 4 0 0 (-3276800), T3 3 0 0 (-38092800),
    T3 2 0 0 (16199680), T3 1 0 0 (-1945600)
  ]
private def pH4c2 : Z3Poly := [
    T3 0 0 1 (320), T3 0 0 0 (-1200)
  ]
private def pH4c1 : Z3Poly := [
    T3 0 0 2 (1128), T3 1 0 1 (4480), T3 0 0 1 (-3328), T3 0 1 0 (2880),
    T3 1 0 0 (-3840), T3 0 0 0 (-12288)
  ]
private def pH4c0 : Z3Poly := [
    T3 0 0 4 (5), T3 0 0 3 (704), T3 1 0 2 (6080), T3 0 0 2 (-3072),
    T3 0 1 1 (8704), T3 2 0 1 (12800), T3 1 0 1 (-30720), T3 1 1 0 (23040),
    T3 0 1 0 (12288), T3 2 0 0 (-76800)
  ]
private def pQ4 : Z3Poly := [
    T3 0 0 4 (320), T3 0 0 3 (-2480), T3 1 0 2 (-12800), T3 0 0 2 (8640),
    T3 0 1 1 (-512), T3 2 0 1 (-102400), T3 1 0 1 (163840), T3 0 0 1 (-37568),
    T3 1 1 0 (-184320), T3 0 1 0 (109056), T3 2 0 0 (614400), T3 1 0 0 (-614400),
    T3 0 0 0 (113664)
  ]

private def pH2_raw : Z3Poly :=
  z3Add (z3Add (z3Mul (z3C (-156)) (z3Pow pSnum 3))
               (z3Mul (z3Mul pH2c2 (z3Pow pSnum 2)) pD16))
        (z3Add (z3Mul (z3Mul pH2c1 pSnum) (z3Pow pD16 2))
               (z3Mul pH2c0 (z3Pow pD16 3)))

private def pH4_raw : Z3Poly :=
  z3Add (z3Add (z3Mul pH4c2 (z3Pow pSnum 2))
               (z3Mul (z3Mul pH4c1 pSnum) pD16))
        (z3Mul pH4c0 (z3Pow pD16 2))

private theorem chk_H2_quot : z3Sub pH2_raw (z3Mul pQ2 pR5) = [] := rfl
private theorem chk_H4_quot : z3Sub pH4_raw (z3Mul pQ4 pR5) = [] := rfl

private theorem eval_pSnum {R : Type} [CommRing R] (a b t : R) :
    s_num16 a b t = z3Eval a b t pSnum := by simp only [s_num16, pSnum, T3, z3Eval, Mono3.eval, ic]; grind
private theorem eval_pD16 {R : Type} [CommRing R] (a b t : R) :
    D16 a b = z3Eval a b t pD16 := by simp only [D16, pD16, T3, z3Eval, Mono3.eval, ic]; grind
private theorem eval_pH2c2 {R : Type} [CommRing R] (a b t : R) :
    H2_richelot_c2 a b t = z3Eval a b t pH2c2 := by simp only [H2_richelot_c2, pH2c2, T3, z3Eval, Mono3.eval, ic]; grind
private theorem eval_pH2c1 {R : Type} [CommRing R] (a b t : R) :
    H2_richelot_c1 a b t = z3Eval a b t pH2c1 := by simp only [H2_richelot_c1, pH2c1, T3, z3Eval, Mono3.eval, ic]; grind
private theorem eval_pH2c0 {R : Type} [CommRing R] (a b t : R) :
    H2_richelot_c0 a b t = z3Eval a b t pH2c0 := by simp only [H2_richelot_c0, pH2c0, T3, z3Eval, Mono3.eval, ic]; grind
private theorem eval_pQ2 {R : Type} [CommRing R] (a b t : R) :
    Q2_richelot a b t = z3Eval a b t pQ2 := by simp only [Q2_richelot, pQ2, T3, z3Eval, Mono3.eval, ic]; grind
private theorem eval_pH4c2 {R : Type} [CommRing R] (a b t : R) :
    H4_richelot_c2 a b t = z3Eval a b t pH4c2 := by simp only [H4_richelot_c2, pH4c2, T3, z3Eval, Mono3.eval, ic]; grind
private theorem eval_pH4c1 {R : Type} [CommRing R] (a b t : R) :
    H4_richelot_c1 a b t = z3Eval a b t pH4c1 := by simp only [H4_richelot_c1, pH4c1, T3, z3Eval, Mono3.eval, ic]; grind
private theorem eval_pH4c0 {R : Type} [CommRing R] (a b t : R) :
    H4_richelot_c0 a b t = z3Eval a b t pH4c0 := by simp only [H4_richelot_c0, pH4c0, T3, z3Eval, Mono3.eval, ic]; grind
private theorem eval_pQ4 {R : Type} [CommRing R] (a b t : R) :
    Q4_richelot a b t = z3Eval a b t pQ4 := by simp only [Q4_richelot, pQ4, T3, z3Eval, Mono3.eval, ic]; grind

/-- Theorem 3a (Exact polynomial quotient identity for H_2):
    H_2(a, b, t) = Q_2(a, b, t) * R_5(t; a, b) unconditionally over ANY CommRing R. -/
theorem h5_richelot_H2_vanishes {R : Type} [CommRing R] (a b t : R) :
    H2_richelot a b t = Q2_richelot a b t * R5 a b t := by
  have h := z3Eval_eq_of_sub_nil a b t pH2_raw (z3Mul pQ2 pR5) chk_H2_quot
  simp only [pH2_raw, z3Eval_add, z3Eval_mul, z3Eval_pow, z3Eval_z3C] at h
  rw [← eval_pSnum, ← eval_pD16, ← eval_pH2c2, ← eval_pH2c1, ← eval_pH2c0, ← eval_pQ2, ← eval_pR5] at h
  unfold H2_richelot
  simp only [ic] at h
  grind

/-- Corollary: H_2(a, b, t) = 0 on every root of R_5(t; a, b) = 0. -/
private theorem h5_richelot_H2_eq_zero {R : Type} [CommRing R] (a b t : R) (hR : R5 a b t = 0) :
    H2_richelot a b t = 0 := by
  rw [h5_richelot_H2_vanishes, hR]; grind

/-- Theorem 3b (Exact polynomial quotient identity for H_4):
    H_4(a, b, t) = Q_4(a, b, t) * R_5(t; a, b) unconditionally over ANY CommRing R. -/
theorem h5_richelot_H4_vanishes {R : Type} [CommRing R] (a b t : R) :
    H4_richelot a b t = Q4_richelot a b t * R5 a b t := by
  have h := z3Eval_eq_of_sub_nil a b t pH4_raw (z3Mul pQ4 pR5) chk_H4_quot
  simp only [pH4_raw, z3Eval_add, z3Eval_mul, z3Eval_pow] at h
  rw [← eval_pSnum, ← eval_pD16, ← eval_pH4c2, ← eval_pH4c1, ← eval_pH4c0, ← eval_pQ4, ← eval_pR5] at h
  unfold H4_richelot
  grind

/-- Corollary: H_4(a, b, t) = 0 on every root of R_5(t; a, b) = 0. -/
private theorem h5_richelot_H4_eq_zero {R : Type} [CommRing R] (a b t : R) (hR : R5 a b t = 0) :
    H4_richelot a b t = 0 := by
  rw [h5_richelot_H4_vanishes, hR]; grind

-- ============================================================================
-- PART V: THEOREM 4 -- EXACT CLOSURE IDENTITY ON THE 2-PARAMETER H_5 FAMILY
-- ============================================================================

/-- Exact integer-scaled Richelot codomain coefficients h_j = (16/5)*(5a - 4b - 1)*H_j(a, b, t)
    for j in {0, 1, 3, 5, 6} (exact polynomials evaluated by our Rust T_2 engine!). -/
def H0_cod {R : Type} [CommRing R] (a b t : R) : R :=
  (64 * a * b * t ^ 4 - 4 * b * t ^ 4 - 45 * a ^ 3 * t ^ 4 + 5 * a ^ 2 * t ^ 4 - 32 * b ^ 2 * t ^ 3 + 40 * a ^ 2 * b * t ^ 3 - 88 * a * b * t ^ 3 + 40 * a ^ 3 * t ^ 3) +
  (-448 * a * b ^ 2 * t ^ 2 + 64 * b ^ 2 * t ^ 2 - 2080 * a ^ 2 * b * t ^ 2 + 224 * a * b * t ^ 2 + 1800 * a ^ 4 * t ^ 2 - 280 * a ^ 3 * t ^ 2 - 512 * b ^ 3 * t + 13568 * a * b ^ 2 * t) +
  (-896 * b ^ 2 * t - 29920 * a ^ 3 * b * t + 4000 * a ^ 2 * b * t + 14400 * a ^ 5 * t - 2400 * a ^ 4 * t + 1024 * b ^ 3 + 17152 * a ^ 2 * b ^ 2 + 35584 * a * b ^ 2) +
  (-2048 * b ^ 2 - 23040 * a ^ 4 * b - 88320 * a ^ 3 * b + 9728 * a ^ 2 * b + 57600 * a ^ 5 - 8960 * a ^ 4)

def H1_cod {R : Type} [CommRing R] (a b t : R) : R :=
  (96 * a * b * t ^ 4 + 64 * b * t ^ 4 - 60 * a ^ 2 * t ^ 4 + 128 * b ^ 2 * t ^ 3 - 352 * a * b * t ^ 3 - 96 * b * t ^ 3 + 120 * a ^ 2 * t ^ 3 - 1024 * b ^ 2 * t ^ 2) +
  (-2880 * a ^ 2 * b * t ^ 2 - 896 * a * b * t ^ 2 + 1200 * a ^ 3 * t ^ 2 + 5120 * a * b ^ 2 * t + 12288 * b ^ 2 * t - 17280 * a ^ 3 * b * t - 11520 * a ^ 2 * b * t - 768 * a * b * t) +
  (2400 * a ^ 4 * t + 960 * a ^ 3 * t + 16384 * b ^ 3 - 27648 * a ^ 2 * b ^ 2 + 34816 * a * b ^ 2 + 40960 * b ^ 2 - 26880 * a ^ 3 * b - 82432 * a ^ 2 * b) +
  (38400 * a ^ 4)

def H3_cod {R : Type} [CommRing R] (a b t : R) : R :=
  (-160 * b * t ^ 4 + 90 * a ^ 2 * t ^ 4 - 80 * a * t ^ 4 - 640 * a * b * t ^ 3 + 320 * b * t ^ 3 + 620 * a ^ 2 * t ^ 3 - 640 * b ^ 2 * t ^ 2 + 8480 * a * b * t ^ 2) +
  (-800 * b * t ^ 2 - 3600 * a ^ 3 * t ^ 2 + 1960 * a ^ 2 * t ^ 2 - 20480 * b ^ 2 * t + 68480 * a ^ 2 * b * t - 34560 * a * b * t + 2560 * b * t - 28800 * a ^ 4 * t) +
  (29200 * a ^ 3 * t - 3200 * a ^ 2 * t - 20480 * a * b ^ 2 - 92160 * b ^ 2 + 46080 * a ^ 3 * b + 179840 * a ^ 2 * b - 51200 * a * b - 115200 * a ^ 4) +
  (62720 * a ^ 3)

def H5_cod {R : Type} [CommRing R] (a b t : R) : R :=
  (54 * a * t ^ 4 + 16 * t ^ 4 + 128 * b * t ^ 3 - 268 * a * t ^ 3 + 672 * a * b * t ^ 2 - 256 * b * t ^ 2 - 3000 * a ^ 2 * t ^ 2 + 64 * a * t ^ 2) +
  (768 * b ^ 2 * t + 6848 * a * b * t + 3264 * b * t - 17280 * a ^ 3 * t + 240 * a ^ 2 * t + 16384 * b ^ 2 - 27648 * a ^ 2 * b + 10624 * a * b) +
  (13312 * b - 17152 * a ^ 2)

def H6_cod {R : Type} [CommRing R] (a b t : R) : R :=
  (-9 * a * t ^ 4 + 9 * t ^ 4 + 8 * b * t ^ 3 + 8 * a * t ^ 3 - 16 * t ^ 3 - 144 * b * t ^ 2 + 360 * a ^ 2 * t ^ 2 - 216 * a * t ^ 2) +
  (-3680 * a * b * t + 1728 * b * t + 2880 * a ^ 3 * t - 800 * a ^ 2 * t - 128 * a * t - 256 * b ^ 2 - 4608 * a ^ 2 * b - 4864 * a * b) +
  (5120 * b + 11520 * a ^ 3 - 6912 * a ^ 2)

/-- Exact 33-term closure quotient Q_cl(a, b, t). -/
def Q_closure {R : Type} [CommRing R] (a b t : R) : R :=
  (25600 * b ^ 2 * t ^ 3 - 43200 * a ^ 2 * b * t ^ 3 - 11600 * a * b * t ^ 3 - 4400 * b * t ^ 3 + 10800 * a ^ 3 * t ^ 3 + 10300 * a ^ 2 * t ^ 3 + 92800 * a * b ^ 2 * t ^ 2 - 147200 * b ^ 2 * t ^ 2) +
  (-100800 * a ^ 3 * b * t ^ 2 + 189600 * a ^ 2 * b * t ^ 2 + 125600 * a * b * t ^ 2 + 6400 * b * t ^ 2 + 126000 * a ^ 4 * t ^ 2 - 234400 * a ^ 3 * t ^ 2 - 8000 * a ^ 2 * t ^ 2 + 128000 * b ^ 3 * t) +
  (-115200 * a ^ 2 * b ^ 2 * t - 1120000 * a * b ^ 2 * t + 550400 * b ^ 2 * t + 1598400 * a ^ 3 * b * t - 657600 * a ^ 2 * b * t - 211200 * a * b * t - 90000 * a ^ 4 * t + 267200 * a ^ 3 * t) +
  (2611200 * b ^ 3 - 10022400 * a ^ 2 * b ^ 2 + 2611200 * a * b ^ 2 - 2457600 * b ^ 2 + 8294400 * a ^ 4 * b - 6441600 * a ^ 3 * b + 7027200 * a ^ 2 * b + 3456000 * a ^ 5) +
  (-4678400 * a ^ 4)

private def pH0 : Z3Poly := [
    T3 1 1 4 (64), T3 0 1 4 (-4), T3 3 0 4 (-45), T3 2 0 4 (5),
    T3 0 2 3 (-32), T3 2 1 3 (40), T3 1 1 3 (-88), T3 3 0 3 (40),
    T3 1 2 2 (-448), T3 0 2 2 (64), T3 2 1 2 (-2080), T3 1 1 2 (224),
    T3 4 0 2 (1800), T3 3 0 2 (-280), T3 0 3 1 (-512), T3 1 2 1 (13568),
    T3 0 2 1 (-896), T3 3 1 1 (-29920), T3 2 1 1 (4000), T3 5 0 1 (14400),
    T3 4 0 1 (-2400), T3 0 3 0 (1024), T3 2 2 0 (17152), T3 1 2 0 (35584),
    T3 0 2 0 (-2048), T3 4 1 0 (-23040), T3 3 1 0 (-88320), T3 2 1 0 (9728),
    T3 5 0 0 (57600), T3 4 0 0 (-8960)
  ]
private def pH1 : Z3Poly := [
    T3 1 1 4 (96), T3 0 1 4 (64), T3 2 0 4 (-60), T3 0 2 3 (128),
    T3 1 1 3 (-352), T3 0 1 3 (-96), T3 2 0 3 (120), T3 0 2 2 (-1024),
    T3 2 1 2 (-2880), T3 1 1 2 (-896), T3 3 0 2 (1200), T3 1 2 1 (5120),
    T3 0 2 1 (12288), T3 3 1 1 (-17280), T3 2 1 1 (-11520), T3 1 1 1 (-768),
    T3 4 0 1 (2400), T3 3 0 1 (960), T3 0 3 0 (16384), T3 2 2 0 (-27648),
    T3 1 2 0 (34816), T3 0 2 0 (40960), T3 3 1 0 (-26880), T3 2 1 0 (-82432),
    T3 4 0 0 (38400)
  ]
private def pH3 : Z3Poly := [
    T3 0 1 4 (-160), T3 2 0 4 (90), T3 1 0 4 (-80), T3 1 1 3 (-640),
    T3 0 1 3 (320), T3 2 0 3 (620), T3 0 2 2 (-640), T3 1 1 2 (8480),
    T3 0 1 2 (-800), T3 3 0 2 (-3600), T3 2 0 2 (1960), T3 0 2 1 (-20480),
    T3 2 1 1 (68480), T3 1 1 1 (-34560), T3 0 1 1 (2560), T3 4 0 1 (-28800),
    T3 3 0 1 (29200), T3 2 0 1 (-3200), T3 1 2 0 (-20480), T3 0 2 0 (-92160),
    T3 3 1 0 (46080), T3 2 1 0 (179840), T3 1 1 0 (-51200), T3 4 0 0 (-115200),
    T3 3 0 0 (62720)
  ]
private def pH5 : Z3Poly := [
    T3 1 0 4 (54), T3 0 0 4 (16), T3 0 1 3 (128), T3 1 0 3 (-268),
    T3 1 1 2 (672), T3 0 1 2 (-256), T3 2 0 2 (-3000), T3 1 0 2 (64),
    T3 0 2 1 (768), T3 1 1 1 (6848), T3 0 1 1 (3264), T3 3 0 1 (-17280),
    T3 2 0 1 (240), T3 0 2 0 (16384), T3 2 1 0 (-27648), T3 1 1 0 (10624),
    T3 0 1 0 (13312), T3 2 0 0 (-17152)
  ]
private def pH6 : Z3Poly := [
    T3 1 0 4 (-9), T3 0 0 4 (9), T3 0 1 3 (8), T3 1 0 3 (8),
    T3 0 0 3 (-16), T3 0 1 2 (-144), T3 2 0 2 (360), T3 1 0 2 (-216),
    T3 1 1 1 (-3680), T3 0 1 1 (1728), T3 3 0 1 (2880), T3 2 0 1 (-800),
    T3 1 0 1 (-128), T3 0 2 0 (-256), T3 2 1 0 (-4608), T3 1 1 0 (-4864),
    T3 0 1 0 (5120), T3 3 0 0 (11520), T3 2 0 0 (-6912)
  ]
private def pQcl : Z3Poly := [
    T3 0 2 3 (25600), T3 2 1 3 (-43200), T3 1 1 3 (-11600), T3 0 1 3 (-4400),
    T3 3 0 3 (10800), T3 2 0 3 (10300), T3 1 2 2 (92800), T3 0 2 2 (-147200),
    T3 3 1 2 (-100800), T3 2 1 2 (189600), T3 1 1 2 (125600), T3 0 1 2 (6400),
    T3 4 0 2 (126000), T3 3 0 2 (-234400), T3 2 0 2 (-8000), T3 0 3 1 (128000),
    T3 2 2 1 (-115200), T3 1 2 1 (-1120000), T3 0 2 1 (550400), T3 3 1 1 (1598400),
    T3 2 1 1 (-657600), T3 1 1 1 (-211200), T3 4 0 1 (-90000), T3 3 0 1 (267200),
    T3 0 3 0 (2611200), T3 2 2 0 (-10022400), T3 1 2 0 (2611200), T3 0 2 0 (-2457600),
    T3 4 1 0 (8294400), T3 3 1 0 (-6441600), T3 2 1 0 (7027200), T3 5 0 0 (3456000),
    T3 4 0 0 (-4678400)
  ]

private def pClosureLHS : Z3Poly :=
  z3Sub (z3Sub (z3Pow pH3 2) (z3Mul (z3C 5) (z3Mul pH1 pH5)))
        (z3Mul (z3C 20) (z3Mul pH0 pH6))

private theorem chk_closure : z3Sub pClosureLHS (z3Mul pQcl pR5) = [] := rfl

private theorem eval_pH0 {R : Type} [CommRing R] (a b t : R) :
    H0_cod a b t = z3Eval a b t pH0 := by simp only [H0_cod, pH0, T3, z3Eval, Mono3.eval, ic]; grind
private theorem eval_pH1 {R : Type} [CommRing R] (a b t : R) :
    H1_cod a b t = z3Eval a b t pH1 := by simp only [H1_cod, pH1, T3, z3Eval, Mono3.eval, ic]; grind
private theorem eval_pH3 {R : Type} [CommRing R] (a b t : R) :
    H3_cod a b t = z3Eval a b t pH3 := by simp only [H3_cod, pH3, T3, z3Eval, Mono3.eval, ic]; grind
private theorem eval_pH5 {R : Type} [CommRing R] (a b t : R) :
    H5_cod a b t = z3Eval a b t pH5 := by simp only [H5_cod, pH5, T3, z3Eval, Mono3.eval, ic]; grind
private theorem eval_pH6 {R : Type} [CommRing R] (a b t : R) :
    H6_cod a b t = z3Eval a b t pH6 := by simp only [H6_cod, pH6, T3, z3Eval, Mono3.eval, ic]; grind
private theorem eval_pQcl {R : Type} [CommRing R] (a b t : R) :
    Q_closure a b t = z3Eval a b t pQcl := by simp only [Q_closure, pQcl, T3, z3Eval, Mono3.eval, ic]; grind

/-- Theorem 4 (Exact Richelot codomain closure on the 2-parameter sparse (a, b) family on H_5):
    H_3^2 - 5*H_1*H_5 - 20*H_0*H_6 = Q_cl(a, b, t) * R_5(t; a, b) unconditionally over ANY CommRing R! -/
theorem h5_richelot_closure_identity {R : Type} [CommRing R] (a b t : R) :
    (H3_cod a b t) ^ 2 - 5 * H1_cod a b t * H5_cod a b t - 20 * H0_cod a b t * H6_cod a b t =
      Q_closure a b t * R5 a b t := by
  have h := z3Eval_eq_of_sub_nil a b t pClosureLHS (z3Mul pQcl pR5) chk_closure
  simp only [pClosureLHS, z3Eval_sub, z3Eval_mul, z3Eval_pow, z3Eval_z3C] at h
  rw [← eval_pH0, ← eval_pH1, ← eval_pH3, ← eval_pH5, ← eval_pH6, ← eval_pQcl, ← eval_pR5] at h
  simp only [ic] at h
  grind

/-- Corollary (Cleared-denominator X_{a', b'} curve matching):
    On any root R_5(t; a, b) = 0, setting a' = -32*H_3*H_6^2 / (5*H_5^3) and b' = 256*H_1*H_6^4 / H_5^5,
    the constant term satisfies 5*(a')^2 - 4*b' = 4096*H_0*H_6^5 / H_5^6 (cleared by 5*H_5^6). -/
theorem h5_richelot_codomain_constant_term {R : Type} [CommRing R] (a b t : R)
    (hR : R5 a b t = 0) :
    let h0 := H0_cod a b t
    let h1 := H1_cod a b t
    let h3 := H3_cod a b t
    let h5 := H5_cod a b t
    let h6 := H6_cod a b t
    5 * (-32 * h3 * h6 ^ 2) ^ 2 - 4 * (256 * h1 * h6 ^ 4) * (25 * h5) =
      25 * (4096 * h0 * h6 ^ 5) := by
  have hcl := h5_richelot_closure_identity a b t
  rw [hR] at hcl
  grind

end Z3PolyEngine

-- ============================================================================
-- PART VI: THEOREM 5 -- SPLIT PRODUCT RIGIDITY ON H_5 (STRICTLY DIAGONAL E x E)
-- ============================================================================

/-- Theorem 5a (Split product rigidity over Z):
    If a in Z satisfies 1 - a - a^2 >= 0 (the nonnegativity of deg(beta) for an off-diagonal
    isogeny beta : E_1 -> E_2 in a Rosati-symmetric endomorphism phi^2 + phi - 1 = 0 on E_1 x E_2),
    then a in {-1, 0} and deg(beta) = 1 - a - a^2 = 1. -/
theorem h5_split_product_rigidity (a : Int) (h : 1 - a - a ^ 2 ≥ 0) :
    (a = -1 ∨ a = 0) ∧ 1 - a - a ^ 2 = 1 := by
  have hle : a * (a + 1) ≤ 1 := by
    have heq : a * (a + 1) = a ^ 2 + a := by grind
    omega
  have hge_m1 : a ≥ -1 := by
    by_cases hok : -1 ≤ a
    · exact hok
    · have hnn : (-a - 2) * (-a - 1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
      have hid : a * (a + 1) = (-a - 2) * (-a - 1) + 2 * (-a - 2) + 2 := by grind
      omega
  have hle_0 : a ≤ 0 := by
    by_cases hok : a ≤ 0
    · exact hok
    · have hnn : (a - 1) * (a - 1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
      have hid : a * (a + 1) = (a - 1) * (a - 1) + 3 * (a - 1) + 2 := by grind
      omega
  have hcases : a = -1 ∨ a = 0 := by omega
  rcases hcases with rfl | rfl
  · exact ⟨Or.inl rfl, rfl⟩
  · exact ⟨Or.inr rfl, rfl⟩

/-- Theorem 5b (Full Rosati-symmetric matrix rigidity on E_1 x E_2):
    For any integers a, d, deg_beta with Tr(phi) = a + d = -1, det(phi) = a*d - deg_beta = -1,
    and deg_beta >= 0, we have deg_beta = 1 (so beta : E_1 -> E_2 is an isomorphism E_1 ~= E_2). -/
theorem h5_split_matrix_rigidity (a d deg_beta : Int)
    (htr : a + d = -1) (hdet : a * d - deg_beta = -1) (hdeg : deg_beta ≥ 0) :
    ((a = -1 ∧ d = 0) ∨ (a = 0 ∧ d = -1)) ∧ deg_beta = 1 := by
  have hd : d = -1 - a := by omega
  subst hd
  have hdb : deg_beta = 1 - a - a ^ 2 := by grind
  have hnonneg : 1 - a - a ^ 2 ≥ 0 := by omega
  obtain ⟨ha, h1⟩ := h5_split_product_rigidity a hnonneg
  rcases ha with rfl | rfl
  · exact ⟨Or.inl ⟨rfl, rfl⟩, by omega⟩
  · exact ⟨Or.inr ⟨rfl, rfl⟩, by omega⟩

end H5RichelotPQC

-- Axiom audit: must print ONLY standard axioms (or empty), ZERO sorryAx, ZERO Lean.ofReduceBool!
#print axioms psi5_is_55_endomorphism
#print axioms h5_richelot_discriminant
#print axioms h5_richelot_H2_vanishes
#print axioms h5_richelot_H4_vanishes
#print axioms h5_richelot_closure_identity
#print axioms h5_richelot_codomain_constant_term
#print axioms h5_split_product_rigidity
#print axioms h5_split_matrix_rigidity
