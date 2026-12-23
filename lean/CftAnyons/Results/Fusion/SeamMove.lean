/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Fusion.BendFullTurn
public import CftAnyons.Results.Fusion.RingRotation
public import CftAnyons.Defs.RingHamiltonian
public import CftAnyons.Results.Fusion.SeamPath

/-!
# The seam move is the bend round the puncture

Module `seam-move`. The move of a strand of the word across the seam acts on the block of a puncture
`z` as the bend map of `z`. So the turn of the ring with a seam is the inverse rotation of the
punctured ring, its full turn is the inverse twist, and its Hamiltonian is the Hamiltonian of the
punctured ring.

## Main results

* `CategoryTheory.seamMove_apply_eq_sum`: the seam move with any isometric fusion basis.
* `CategoryTheory.Center.seamMove_seamInsert`: the seam move on the block of a puncture.
* `CategoryTheory.seamMove_unitary`, `CategoryTheory.seamMove_seamMove`: it is unitary, and the moves
  of two strands compose to the move of their tensor product.
* `CategoryTheory.Center.seamTurn_seamInsert`, `CategoryTheory.Center.seamTurn_pow_seamInsert`,
  `CategoryTheory.Center.seamHamiltonian_seamInsert`: the turn, the full turn and the Hamiltonian.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory ExactPairing Center
open scoped DaggerCategory TensorProduct

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {n : ℕ} (S S' : Fin n → C) [∀ i, ExactPairing (S i) (S' i)] [∀ i, IsStandard (S i) (S' i)]
  (hS : ∀ i, Simple (S i)) (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
  (hall : ∀ s : C, Simple s → ∃ i, Nonempty (s ≅ S i))
  (d d' : C) [ExactPairing d d']

include hS in
/-- The seam move written with any family of isometric fusion bases.
`module: seam-move.formula` -/
theorem seamMove_apply_eq_sum (Y V : C) (j : Fin n) {K : Fin n → Type} [∀ i, Fintype (K i)]
    [∀ i, DecidableEq (K i)] (γ : ∀ i, K i → (S j ⟶ S i ⊗ Y))
    (hγ : ∀ i k l, γ i k ≫ (γ i l)† = if k = l then 𝟙 (S j) else 0)
    (hγ' : ∀ i (x : S j ⟶ S i ⊗ Y), ∑ k, (x ≫ (γ i k)†) ≫ γ i k = x)
    (f : SeamSpace S S' d d' (Y ⊗ V)) :
    (seamMove S S' d d' Y V f j : d ⊗ S j ⟶ S j ⊗ V ⊗ Y) =
      ∑ i, ∑ k, ((√(objDim (S i) (S' i) / objDim (S j) (S' j)) : ℝ) : ℂ) •
        (d ◁ γ i k ⊗≫ (f i : d ⊗ S i ⟶ S i ⊗ Y ⊗ V) ▷ Y ⊗≫ (γ i k)† ▷ (V ⊗ Y)) := by
  sorry

include hS hinj hall in
/-- The seam move acts on the block of a puncture as the bend map. `module: seam-move.bend` -/
theorem Center.seamMove_seamInsert (z : Center C) (hz : z.2.IsUnitary) (z' Y Y' V : C)
    [ExactPairing z.1 z'] [ExactPairing Y Y'] [IsStandard Y Y'] (k : z.1 ⟶ Y ⊗ V) (ψ : d ⟶ z.1) :
    seamMove S S' d d' Y V (seamInsert S S' d d' z z' (Y ⊗ V)
        ((k : HomSpace z.1 z' (Y ⊗ V)) ⊗ₜ[ℂ] (ψ : HomSpace d d' z.1))) =
      seamInsert S S' d d' z z' (V ⊗ Y)
        ((bend ℂ z Y Y' V k : HomSpace z.1 z' (V ⊗ Y)) ⊗ₜ[ℂ] (ψ : HomSpace d d' z.1)) := by
  sorry

include hS hinj hall in
/-- The seam move is unitary. `module: seam-move.unitary` -/
theorem seamMove_unitary [IsStandard d d'] (Y V : C) :
    Function.Bijective (seamMove S S' d d' Y V) ∧
      ∀ f g, inner ℂ (seamMove S S' d d' Y V f) (seamMove S S' d d' Y V g) = inner ℂ f g := by
  sorry

include hS hinj hall in
/-- The moves of two strands compose to the move of their tensor product.
`module: seam-move.compose` -/
theorem seamMove_seamMove [IsStandard d d'] (X Y V : C) (f : SeamSpace S S' d d' (X ⊗ Y ⊗ V)) :
    seamPost S S' d d' (α_ V X Y).hom (seamMove S S' d d' Y (V ⊗ X)
        (seamPost S S' d d' (α_ Y V X).hom (seamMove S S' d d' X (Y ⊗ V) f))) =
      seamMove S S' d d' (X ⊗ Y) V (seamPost S S' d d' (α_ X Y V).inv f) := by
  sorry

include hS hinj hall in
/-- The turn of the ring with a seam is unitary. `module: seam-move.turn_unitary` -/
theorem seamTurn_unitary [IsStandard d d'] (Y : C) (M : ℕ) :
    LinearMap.adjoint (seamTurn S S' d d' Y M) ∘ₗ seamTurn S S' d d' Y M = LinearMap.id ∧
      seamTurn S S' d d' Y M ∘ₗ LinearMap.adjoint (seamTurn S S' d d' Y M) = LinearMap.id := by
  sorry

include hS hinj hall in
/-- The turn of the ring with a seam acts on the block of a puncture as the inverse rotation.
`module: seam-move.turn` -/
theorem Center.seamTurn_seamInsert (z : Center C) (hz : z.2.IsUnitary) (z' Y Y' : C)
    [ExactPairing z.1 z'] [ExactPairing Y Y'] [IsStandard Y Y'] (M : ℕ) (k : z.1 ⟶ tensorPow Y M)
    (ψ : d ⟶ z.1) :
    seamTurn S S' d d' Y M (seamInsert S S' d d' z z' (tensorPow Y M)
        ((k : HomSpace z.1 z' (tensorPow Y M)) ⊗ₜ[ℂ] (ψ : HomSpace d d' z.1))) =
      seamInsert S S' d d' z z' (tensorPow Y M)
        (((ringRotation z Y Y' M).symm k : HomSpace z.1 z' (tensorPow Y M)) ⊗ₜ[ℂ]
          (ψ : HomSpace d d' z.1)) := by
  sorry

include hS hinj hall in
/-- The full turn of the ring with a seam acts on the block of a puncture as the inverse twist.
`module: seam-move.full_turn` -/
theorem Center.seamTurn_pow_seamInsert (z : Center C) (hz : z.2.IsUnitary) (z' Y : C)
    [ExactPairing z.1 z'] [IsStandard z.1 z'] (M : ℕ) (hM : 0 < M) (k : z.1 ⟶ tensorPow Y M)
    (ψ : d ⟶ z.1) :
    (seamTurn S S' d d' Y M ^ M) (seamInsert S S' d d' z z' (tensorPow Y M)
        ((k : HomSpace z.1 z' (tensorPow Y M)) ⊗ₜ[ℂ] (ψ : HomSpace d d' z.1))) =
      seamInsert S S' d d' z z' (tensorPow Y M)
        ((inverseTwist z z' ≫ k : HomSpace z.1 z' (tensorPow Y M)) ⊗ₜ[ℂ]
          (ψ : HomSpace d d' z.1)) := by
  sorry

include hS hinj hall in
/-- The Hamiltonian of the ring with a seam acts on the block of a puncture as the Hamiltonian of
the punctured ring. `module: seam-move.hamiltonian` -/
theorem Center.seamHamiltonian_seamInsert [IsStandard d d'] (z : Center C) (hz : z.2.IsUnitary)
    (z' Y Y' : C) [ExactPairing z.1 z'] [ExactPairing Y Y'] [IsStandard Y Y'] {k m M : ℕ}
    (h : k + m = M) (B : tensorPow Y k ⟶ tensorPow Y k) (x : z.1 ⟶ tensorPow Y M) (ψ : d ⟶ z.1) :
    seamHamiltonian S S' d d' Y h B (seamInsert S S' d d' z z' (tensorPow Y M)
        ((x : HomSpace z.1 z' (tensorPow Y M)) ⊗ₜ[ℂ] (ψ : HomSpace d d' z.1))) =
      seamInsert S S' d d' z z' (tensorPow Y M)
        ((ringHamiltonian z Y Y' h B x : HomSpace z.1 z' (tensorPow Y M)) ⊗ₜ[ℂ]
          (ψ : HomSpace d d' z.1)) := by
  sorry

end CategoryTheory
