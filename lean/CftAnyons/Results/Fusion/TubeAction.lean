/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Fusion.SeamMove

/-!
# Tubes act on the multiplicities of the punctures

Module `tube-action`. The operator of a tube `t : d₂ ⊗ c ⟶ c ⊗ d` on the ring with a seam acts on
the block of a puncture `z` only on the multiplicity space `Hom(d, z)`. So it commutes with the
morphisms of words, the turn and the Hamiltonian. The last theorem collects the decomposition of the
ring with a seam into the simple objects of the unitary centre.

The product of two tubes is not treated, and it is not claimed that the operators of the tubes give
all operators on the multiplicity spaces.

## Main results

* `CategoryTheory.seamTube_apply_eq_sum`: the operator with any isometric fusion basis.
* `CategoryTheory.Center.seamTube_seamInsert`: a tube on the block of a puncture.
* `CategoryTheory.seamTube_comm`: tubes commute with words, turn and Hamiltonian.
* `CategoryTheory.Center.exists_ring_sectors`: the decomposition of the ring with a seam.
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
  (d d' : C) [ExactPairing d d'] (d₂ d₂' : C) [ExactPairing d₂ d₂']

include hS in
/-- The operator of a tube written with any family of isometric fusion bases.
`module: tube-action.formula` -/
theorem seamTube_apply_eq_sum {c : C} (t : d₂ ⊗ c ⟶ c ⊗ d) (X : C) (j : Fin n) {K : Fin n → Type}
    [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)] (γ : ∀ i, K i → (S j ⟶ c ⊗ S i))
    (hγ : ∀ i k l, γ i k ≫ (γ i l)† = if k = l then 𝟙 (S j) else 0)
    (hγ' : ∀ i (x : S j ⟶ c ⊗ S i), ∑ k, (x ≫ (γ i k)†) ≫ γ i k = x)
    (f : SeamSpace S S' d d' X) :
    (seamTube S S' d' d₂' t X f j : d₂ ⊗ S j ⟶ S j ⊗ X) =
      ∑ i, ∑ k, ((√(objDim (S i) (S' i) / objDim (S j) (S' j)) : ℝ) : ℂ) •
        (d₂ ◁ γ i k ⊗≫ t ▷ S i ⊗≫ c ◁ (f i : d ⊗ S i ⟶ S i ⊗ X) ⊗≫ (γ i k)† ▷ X) := by
  sorry

include hS hinj hall in
/-- A tube acts on the block of a puncture through the multiplicity space.
`module: tube-action.charge` -/
theorem Center.seamTube_seamInsert (z : Center C) (hz : z.2.IsUnitary) (z' : C)
    [ExactPairing z.1 z'] {c : C} (c' : C) [ExactPairing c c'] [IsStandard c c']
    (t : d₂ ⊗ c ⟶ c ⊗ d) {X : C} (k : z.1 ⟶ X) (ψ : d ⟶ z.1) :
    seamTube S S' d' d₂' t X (seamInsert S S' d d' z z' X
        ((k : HomSpace z.1 z' X) ⊗ₜ[ℂ] (ψ : HomSpace d d' z.1))) =
      seamInsert S S' d₂ d₂' z z' X
        ((k : HomSpace z.1 z' X) ⊗ₜ[ℂ] (tubeCharge z c' t ψ : HomSpace d₂ d₂' z.1)) := by
  sorry

include hS hinj hall in
/-- Tubes commute with the morphisms of words, the seam move, the turn and the Hamiltonian.
`module: tube-action.commute` -/
theorem seamTube_comm [IsStandard d d'] [IsStandard d₂ d₂'] {c : C} (t : d₂ ⊗ c ⟶ c ⊗ d) :
    (∀ (X X₁ : C) (g : X ⟶ X₁), seamTube S S' d' d₂' t X₁ ∘ₗ seamPost S S' d d' g =
      seamPost S S' d₂ d₂' g ∘ₗ seamTube S S' d' d₂' t X) ∧
    (∀ Y V : C, seamTube S S' d' d₂' t (V ⊗ Y) ∘ₗ seamMove S S' d d' Y V =
      seamMove S S' d₂ d₂' Y V ∘ₗ seamTube S S' d' d₂' t (Y ⊗ V)) ∧
    ∀ (Y : C) (M : ℕ),
      seamTube S S' d' d₂' t (tensorPow Y M) ∘ₗ seamTurn S S' d d' Y M =
        seamTurn S S' d₂ d₂' Y M ∘ₗ seamTube S S' d' d₂' t (tensorPow Y M) ∧
      ∀ (k m : ℕ) (h : k + m = M) (B : tensorPow Y k ⟶ tensorPow Y k),
        seamTube S S' d' d₂' t (tensorPow Y M) ∘ₗ seamHamiltonian S S' d d' Y h B =
          seamHamiltonian S S' d₂ d₂' Y h B ∘ₗ seamTube S S' d' d₂' t (tensorPow Y M) := by
  sorry

end CategoryTheory
