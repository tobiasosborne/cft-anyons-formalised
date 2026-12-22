/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockGate
public import CftAnyons.Defs.RingHamiltonian
public import CftAnyons.Defs.RingSpace
public import CftAnyons.Defs.UnitWord

/-!
# The clock on the punctured ring

A block `B` with one map from the unit for every decorated letter of the sparse unit clock carries
the matrices of the clock as endomorphisms of `B` and `B ⊗ B`. The clock Hamiltonian of the ring
with `N = n * R` blocks round a puncture `z` is the sum of the arc operators of these
endomorphisms. It is defined once for all `z`.

On the ring round the unit of the centre, words of letters are states. The comparison map sends a
spin word to the uniform superposition of the idle words that carry it.

## Main definitions

* `CategoryTheory.wordGate`: the endomorphism of `B^k` given by a matrix on words of length `k`.
* `CategoryTheory.groupCopies`: the idle words on a group of `R` blocks.
* `CategoryTheory.Center.unusedAt`: the unused projection of a block.
* `CategoryTheory.Center.clockSiteTerm`, `clockBondTerm`: the terms on one and two blocks.
* `CategoryTheory.Center.clockHamiltonian`: the clock Hamiltonian of the ring.
* `CategoryTheory.Center.ringClockSelector`, `ringClockRemainder`: its two parts.
* `CategoryTheory.Center.idleComparison`, `wordToRing`: the maps into the neutral ring.
-/

@[expose] public section

universe v u

open scoped CategoryTheory.DaggerCategory InnerProductSpace
open CftAnyons CftAnyons.UnitChart

noncomputable section

namespace CategoryTheory

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The word of idle letters on a group of `R` blocks: the spin letter `p.1` sits at the block `0`,
the other blocks are blank, and the mark sits at the block `p.2` if there is one.
`db: group-copies` -/
def groupCopies {B : C} {n R d : ℕ} (b : Letter n R (Fin d) → (𝟙_ C ⟶ B))
    (p : Fin d × Option (Fin R)) : 𝟙_ C ⟶ tensorPow B R :=
  unitWord b R fun i ↦ idleLetter (p.2 = some i) (if i.val = 0 then some p.1 else none)

variable [Preadditive C] [Linear ℂ C] [DaggerCategory C]

/-- The endomorphism `∑ t p q • b_q b_p†` of `B^k` given by a matrix `t` on the words of length `k`,
with the unit words `b_p`. The first index of `t` is the input. `db: word-gate` -/
def wordGate {B : C} {I : Type*} [Fintype I] (b : I → (𝟙_ C ⟶ B)) (k : ℕ)
    (t : Matrix (Fin k → I) (Fin k → I) ℂ) : tensorPow B k ⟶ tensorPow B k :=
  ∑ p, ∑ q, t p q • ((unitWord b k p)† ≫ unitWord b k q)

section

variable {B : C} {I : Type*} [Fintype I] (b : I → (𝟙_ C ⟶ B)) (k : ℕ)
  (s t : Matrix (Fin k → I) (Fin k → I) ℂ)

/-- The gate is additive in the matrix. `db: word-gate` -/
theorem wordGate_add : wordGate b k (s + t) = wordGate b k s + wordGate b k t := by
  simp only [wordGate, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

/-- The gate is homogeneous in the matrix. `db: word-gate` -/
theorem wordGate_smul (c : ℂ) : wordGate b k (c • t) = c • wordGate b k t := by
  simp only [wordGate, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

end

end CategoryTheory

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing ContinuousLinearMap

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- The arc operator of `1 - ∑ b_l b_l†` on the block `j` of the ring: for unit copies `b_l` it
projects onto the states whose block `j` carries no letter. `db: unused-projection` -/
def unusedAt (z : Center C) (a' B B' : C) [ExactPairing z.1 a'] [ExactPairing B B']
    {I : Type*} [Fintype I] (b : I → (𝟙_ C ⟶ B)) {N : ℕ} (h : 1 ≤ N) (j : ℤ) :
    RingSpace z a' B N →L[ℂ] RingSpace z a' B N :=
  ringOp a' (arcOp z B B' (show 1 + (N - 1) = N by omega) j (𝟙 _ - (∑ l, (b l)† ≫ b l) ▷ 𝟙_ C))

/-- The term of the clock Hamiltonian on the block `j`: the penalty `s ^ 54` off the letter code,
the mark cost with its share of the scalar at the weight `s ^ 20`, and the program at `j`. Here
`s = N ^ 2`. `db: clock-site-term` -/
def clockSiteTerm {B : C} {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (b : Letter n R V → (𝟙_ C ⟶ B))
    (K : EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) (j : Fin (n * R)) :
    tensorPow B 1 ⟶ tensorPow B 1 :=
  let N : ℝ := (n * R : ℕ)
  let s := N ^ 2
  let unused : tensorPow B 1 ⟶ tensorPow B 1 := 𝟙 _ - (∑ l, (b l)† ≫ b l) ▷ 𝟙_ C
  ((s ^ 54 : ℝ) : ℂ) • unused +
    ((s ^ 20 : ℝ) : ℂ) • (wordGate b 1 markSite -
      (((2 * (1 - (clockNorm (n * R))⁻¹) - s⁻¹) / N : ℝ) : ℂ) • 𝟙 _) +
    wordGate b 1 (programSite K j)

/-- The term of the clock Hamiltonian on two neighbouring blocks: the selector pair at the weight
`s ^ 54` and the hopping pair at the weight `s ^ 20`, `s = N ^ 2`. It is the same for every bond.
`db: clock-bond-term` -/
def clockBondTerm {B : C} {n R : ℕ} {V : Type*} [Fintype V] (b : Letter n R V → (𝟙_ C ⟶ B)) :
    tensorPow B 2 ⟶ tensorPow B 2 :=
  let s := ((n * R : ℕ) : ℝ) ^ 2
  ((s ^ 54 : ℝ) : ℂ) • wordGate b 2 (selectorPair s⁻¹) +
    ((s ^ 20 : ℝ) : ℂ) • wordGate b 2 hoppingPair

section Ring

variable (z : Center C) (a' B B' : C) [ExactPairing z.1 a'] [ExactPairing B B']
  {n R : ℕ} {V : Type*} [Fintype V]

/-- The clock Hamiltonian of the ring with `n * R` blocks round the puncture `z`: the sum over `j`
of the arc operators from the block `j` of the term on one block at `j` and of the term on two
blocks. The last bond is the seam. `db: ring-clock-hamiltonian` -/
def clockHamiltonian [DecidableEq V] (b : Letter n R V → (𝟙_ C ⟶ B)) (h : 2 ≤ n * R)
    (K : EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) :
    RingSpace z a' B (n * R) →L[ℂ] RingSpace z a' B (n * R) :=
  ∑ j : Fin (n * R),
    (ringOp a' (arcOp z B B' (show 1 + (n * R - 1) = n * R by omega) (j : ℤ)
        (clockSiteTerm b K j)) +
      ringOp a' (arcOp z B B' (show 2 + (n * R - 2) = n * R by omega) (j : ℤ) (clockBondTerm b)))

/-- The clock selector of the ring: the unused projections of all blocks plus the selector pair on
all bonds. `db: ring-clock-selector` -/
def ringClockSelector (b : Letter n R V → (𝟙_ C ⟶ B)) (h : 2 ≤ n * R) :
    RingSpace z a' B (n * R) →L[ℂ] RingSpace z a' B (n * R) :=
  ∑ j : Fin (n * R), unusedAt z a' B B' b (show 1 ≤ n * R by omega) (j : ℤ) +
    ringOp a' (ringHamiltonian z B B' (show 2 + (n * R - 2) = n * R by omega)
      (wordGate b 2 (selectorPair (((n * R : ℕ) : ℝ) ^ 2)⁻¹)))

/-- The part of the clock Hamiltonian that the penalty dominates: the mark cost and the hopping with
the scalar at the weight `s ^ 20`, `s = N ^ 2`, and the program. `db: ring-clock-remainder` -/
def ringClockRemainder [DecidableEq V] (b : Letter n R V → (𝟙_ C ⟶ B)) (h : 2 ≤ n * R)
    (K : EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) :
    RingSpace z a' B (n * R) →L[ℂ] RingSpace z a' B (n * R) :=
  let s := ((n * R : ℕ) : ℝ) ^ 2
  s ^ 20 • (ringOp a' (ringHamiltonian z B B' (show 1 + (n * R - 1) = n * R by omega)
      (wordGate b 1 markSite)) +
    ringOp a' (ringHamiltonian z B B' (show 2 + (n * R - 2) = n * R by omega)
      (wordGate b 2 hoppingPair)) - (2 * (1 - (clockNorm (n * R))⁻¹) - s⁻¹) • 1) +
  ∑ j : Fin (n * R), ringOp a' (arcOp z B B' (show 1 + (n * R - 1) = n * R by omega) (j : ℤ)
    (wordGate b 1 (programSite K j)))

end Ring

section Neutral

variable (B : C) [ExactPairing (𝟙_ (Center C)).1 (𝟙_ C)]

/-- The comparison map from the spin words of length `n` to the ring of `n * R` blocks round the
unit of the centre. It sends the basis vector of a spin word to the normalised sum, over the
position of the mark, of the idle words that carry the spin word at the offset `0`.
`db: idle-comparison` -/
def idleComparison {n R d : ℕ} [NeZero n] (hR : 0 < R) (b : Letter n R (Fin d) → (𝟙_ C ⟶ B)) :
    SpinWords n d →L[ℂ] RingSpace (𝟙_ (Center C)) (𝟙_ C) B (n * R) :=
  ∑ w : ZMod n → Fin d,
    let vec : RingSpace (𝟙_ (Center C)) (𝟙_ C) B (n * R) :=
      ∑ j : Fin (n * R), unitWord b (n * R) (fun i ↦
        idleLetter (i = j) (sparseWord ⟨0, hR⟩ (w ∘ ZMod.finEquiv n) i))
    toSpanSingleton ℂ (((Real.sqrt (n * R : ℕ))⁻¹ : ℝ) • vec) ∘L
      innerSL ℂ (EuclideanSpace.single w (1 : ℂ) : SpinWords n d)

/-- The comparison map on the basis vector of a spin word. `db: idle-comparison` -/
theorem idleComparison_single {n R d : ℕ} [NeZero n] (hR : 0 < R)
    (b : Letter n R (Fin d) → (𝟙_ C ⟶ B)) (w : ZMod n → Fin d) :
    idleComparison B hR b (EuclideanSpace.single w 1) =
      ((Real.sqrt (n * R : ℕ))⁻¹ : ℝ) •
        (∑ j : Fin (n * R), unitWord b (n * R) (fun i ↦
          idleLetter (i = j) (sparseWord ⟨0, hR⟩ (w ∘ ZMod.finEquiv n) i)) :
          RingSpace (𝟙_ (Center C)) (𝟙_ C) B (n * R)) := by
  classical
  simp only [idleComparison, sum_apply]
  rw [Finset.sum_eq_single w]
  · simp
  · intro v _ hv
    simp [EuclideanSpace.inner_single_left, hv]
  · simp

open Classical in
/-- The map from the space of decorated words to the ring of `n * R` blocks round the unit of the
centre that sends the basis vector of a word to its unit word. `db: word-ring-map` -/
def wordToRing {n R : ℕ} {V : Type*} [Fintype V] (b : Letter n R V → (𝟙_ C ⟶ B)) :
    Words n R V →L[ℂ] RingSpace (𝟙_ (Center C)) (𝟙_ C) B (n * R) :=
  ∑ w : Fin (n * R) → ClockLetter Unit (n * R), ∑ x : ∀ i, Payload n R V (w i),
    (toSpanSingleton ℂ (unitWord b (n * R) (fun i ↦ ⟨w i, x i⟩) :
        RingSpace (𝟙_ (Center C)) (𝟙_ C) B (n * R))) ∘L
      innerSL ℂ (PiLp.single 2 w (EuclideanSpace.single x 1) : Words n R V)

open Classical in
/-- The map on the basis vector of a decorated word. `db: word-ring-map` -/
theorem wordToRing_single {n R : ℕ} {V : Type*} [Fintype V] (b : Letter n R V → (𝟙_ C ⟶ B))
    (w : Fin (n * R) → ClockLetter Unit (n * R)) (x : ∀ i, Payload n R V (w i)) :
    wordToRing B b (PiLp.single 2 w (EuclideanSpace.single x 1)) =
      unitWord b (n * R) (fun i ↦ ⟨w i, x i⟩) := by
  have hin (v : Fin (n * R) → ClockLetter Unit (n * R)) (y : ∀ i, Payload n R V (v i))
      (c : Words n R V) :
      ⟪(PiLp.single 2 v (EuclideanSpace.single y 1) : Words n R V), c⟫_ℂ = c v y := by
    rw [PiLp.inner_apply, Finset.sum_eq_single v]
    · simp [EuclideanSpace.inner_single_left]
    · intro u _ hu
      simp [hu]
    · simp
  have key (v : Fin (n * R) → ClockLetter Unit (n * R)) (y : ∀ i, Payload n R V (v i))
      (u : RingSpace (𝟙_ (Center C)) (𝟙_ C) B (n * R)) (c : Words n R V) :
      (toSpanSingleton ℂ u ∘L
        innerSL ℂ (PiLp.single 2 v (EuclideanSpace.single y 1) : Words n R V)) c = c v y • u :=
    congrArg (· • u) (hin v y c)
  have hsum (c : Words n R V) : wordToRing B b c =
      ∑ v, ∑ y, c v y • (unitWord b (n * R) (fun i ↦ ⟨v i, y i⟩) :
        RingSpace (𝟙_ (Center C)) (𝟙_ C) B (n * R)) := by
    simp only [wordToRing, sum_apply]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun y _ ↦ key v y _ c
  rw [hsum, Finset.sum_eq_single w, Finset.sum_eq_single x]
  · exact (congrArg (· • _) (by simp)).trans (one_smul ℂ _)
  · intro y _ hy
    simp [hy]
  · simp
  · intro v _ hv
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    simp [hv]
  · simp

end Neutral

end CategoryTheory.Center
