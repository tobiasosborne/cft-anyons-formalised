/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Fusion.InverseTwistScalar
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
* `CategoryTheory.Center.ring_sectors`: the decomposition of the ring with a seam.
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

omit [∀ i, IsStandard (S i) (S' i)] in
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
theorem Center.seamTube_seamInsert (z : Center C) (z' : C)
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
  obtain ⟨c', _, _⟩ := hasStandardDuals C c
  have hpost (X X₁ : C) (g : X ⟶ X₁) : seamTube S S' d' d₂' t X₁ ∘ₗ seamPost S S' d d' g =
      seamPost S S' d₂ d₂' g ∘ₗ seamTube S S' d' d₂' t X := by
    refine seamSpace_hom_ext S S' hS hinj hall d d' fun z hz z' _ _ k ψ ↦ ?_
    simp only [LinearMap.comp_apply]
    rw [seamPost_seamInsert, seamTube_seamInsert S S' hS hinj hall d d' d₂ d₂' z z' c',
      seamTube_seamInsert S S' hS hinj hall d d' d₂ d₂' z z' c', seamPost_seamInsert]
  have hmove (Y V : C) : seamTube S S' d' d₂' t (V ⊗ Y) ∘ₗ seamMove S S' d d' Y V =
      seamMove S S' d₂ d₂' Y V ∘ₗ seamTube S S' d' d₂' t (Y ⊗ V) := by
    obtain ⟨Y', _, _⟩ := hasStandardDuals C Y
    refine seamSpace_hom_ext S S' hS hinj hall d d' fun z hz z' _ _ k ψ ↦ ?_
    simp only [LinearMap.comp_apply]
    rw [seamMove_seamInsert S S' hS hinj hall d d' z z' Y Y',
      seamTube_seamInsert S S' hS hinj hall d d' d₂ d₂' z z' c',
      seamTube_seamInsert S S' hS hinj hall d d' d₂ d₂' z z' c',
      seamMove_seamInsert S S' hS hinj hall d₂ d₂' z z' Y Y']
  have hturn (Y V W : C) (u : V ⊗ Y ⟶ W) :
      seamTube S S' d' d₂' t W ∘ₗ (seamPost S S' d d' u ∘ₗ seamMove S S' d d' Y V) =
        (seamPost S S' d₂ d₂' u ∘ₗ seamMove S S' d₂ d₂' Y V) ∘ₗ
          seamTube S S' d' d₂' t (Y ⊗ V) := by
    rw [← LinearMap.comp_assoc, hpost, LinearMap.comp_assoc, hmove, LinearMap.comp_assoc]
  refine ⟨hpost, hmove, fun Y M ↦ ⟨?_, fun k m h B ↦ ?_⟩⟩
  · cases M with
    | zero => rfl
    | succ m =>
      exact hturn Y (tensorPow Y m) (tensorPow Y (m + 1)) _
  · obtain ⟨Y', _, _⟩ := hasStandardDuals C Y
    refine seamSpace_hom_ext S S' hS hinj hall d d' fun z hz z' _ _ x ψ ↦ ?_
    simp only [LinearMap.comp_apply]
    rw [seamHamiltonian_seamInsert S S' hS hinj hall d d' z z' Y Y',
      seamTube_seamInsert S S' hS hinj hall d d' d₂ d₂' z z' c',
      seamTube_seamInsert S S' hS hinj hall d d' d₂ d₂' z z' c',
      seamHamiltonian_seamInsert S S' hS hinj hall d₂ d₂' z z' Y Y']

omit d d' d₂ d₂' [ExactPairing d d'] [ExactPairing d₂ d₂'] in
include hS hinj hall in
/-- The ring with a seam line `d` and the word `X` is the orthogonal sum over the simple objects `z`
of the unitary centre of the punctured rings `Hom(z, X)`, each with the multiplicity space
`Hom(d, z)`. The unitary is the insertion of the punctures. Morphisms of words, the seam move, the
turn and the Hamiltonian act on the punctured rings only, the full turn is a phase on each summand,
and tubes act on the multiplicity spaces only. A summand is zero if `Hom(d, z) = 0`. It is not
claimed that the summands are irreducible or inequivalent. `module: tube-action.sectors` -/
theorem Center.ring_sectors {m : ℕ} (Z : Fin m → (Center.isUnitary C).FullSubcategory)
    (Z' : Fin m → C) [∀ i, ExactPairing (Z i).obj.1 (Z' i)] [∀ i, IsStandard (Z i).obj.1 (Z' i)]
    (hZ : ∀ i, Simple (Z i)) (hZinj : ∀ i j, Nonempty (Z i ≅ Z j) → i = j)
    (hZall : ∀ z : (Center.isUnitary C).FullSubcategory, Simple z → ∃ i, Nonempty (z ≅ Z i)) :
    ∃ Ψ : ∀ (d d' X : C) [ExactPairing d d'] [IsStandard d d'],
        (PiLp 2 fun i ↦ HomSpace (Z i).obj.1 (Z' i) X ⊗[ℂ] HomSpace d d' (Z i).obj.1) ≃ₗᵢ[ℂ]
          SeamSpace S S' d d' X,
      ∀ (d d' : C) [ExactPairing d d'] [IsStandard d d'],
        (∀ X x, Ψ d d' X x = seamMap S S' d d' (fun i ↦ (Z i).obj) Z' X x) ∧
        (∀ j, ∃ ω : ℂ, ‖ω‖ = 1 ∧ ω • inverseTwist (Z j).obj (Z' j) = 𝟙 (Z j).obj.1 ∧
          ∀ (Y : C) (M : ℕ), 0 < M → ∀ x,
            (seamTurn S S' d d' Y M ^ M) (Ψ d d' (tensorPow Y M) (PiLp.single 2 j x)) =
              ω⁻¹ • Ψ d d' (tensorPow Y M) (PiLp.single 2 j x)) ∧
        ∀ (j : Fin m) (ψ : HomSpace d d' (Z j).obj.1),
          (∀ (X X₁ : C) (t : X ⟶ X₁) (k : (Z j).obj.1 ⟶ X),
            seamPost S S' d d' t (Ψ d d' X
                (PiLp.single 2 j ((k : HomSpace (Z j).obj.1 (Z' j) X) ⊗ₜ[ℂ] ψ))) =
              Ψ d d' X₁ (PiLp.single 2 j
                ((k ≫ t : HomSpace (Z j).obj.1 (Z' j) X₁) ⊗ₜ[ℂ] ψ))) ∧
          (∀ (Y Y' V : C) [ExactPairing Y Y'] [IsStandard Y Y'] (k : (Z j).obj.1 ⟶ Y ⊗ V),
            seamMove S S' d d' Y V (Ψ d d' (Y ⊗ V)
                (PiLp.single 2 j ((k : HomSpace (Z j).obj.1 (Z' j) (Y ⊗ V)) ⊗ₜ[ℂ] ψ))) =
              Ψ d d' (V ⊗ Y) (PiLp.single 2 j
                ((bend ℂ (Z j).obj Y Y' V k : HomSpace (Z j).obj.1 (Z' j) (V ⊗ Y)) ⊗ₜ[ℂ] ψ))) ∧
          (∀ (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] (M : ℕ)
              (k : (Z j).obj.1 ⟶ tensorPow Y M),
            seamTurn S S' d d' Y M (Ψ d d' (tensorPow Y M)
                (PiLp.single 2 j ((k : HomSpace (Z j).obj.1 (Z' j) (tensorPow Y M)) ⊗ₜ[ℂ] ψ))) =
              Ψ d d' (tensorPow Y M) (PiLp.single 2 j
                (((ringRotation (Z j).obj Y Y' M).symm k :
                  HomSpace (Z j).obj.1 (Z' j) (tensorPow Y M)) ⊗ₜ[ℂ] ψ)) ∧
            ∀ (r l : ℕ) (h : r + l = M) (B : tensorPow Y r ⟶ tensorPow Y r),
              seamHamiltonian S S' d d' Y h B (Ψ d d' (tensorPow Y M)
                  (PiLp.single 2 j ((k : HomSpace (Z j).obj.1 (Z' j) (tensorPow Y M)) ⊗ₜ[ℂ] ψ))) =
                Ψ d d' (tensorPow Y M) (PiLp.single 2 j
                  ((ringHamiltonian (Z j).obj Y Y' h B k :
                    HomSpace (Z j).obj.1 (Z' j) (tensorPow Y M)) ⊗ₜ[ℂ] ψ))) ∧
          ∀ (d₂ d₂' c c' : C) [ExactPairing d₂ d₂'] [IsStandard d₂ d₂'] [ExactPairing c c']
              [IsStandard c c'] (t : d₂ ⊗ c ⟶ c ⊗ d) (X : C) (k : (Z j).obj.1 ⟶ X),
            seamTube S S' d' d₂' t X (Ψ d d' X
                (PiLp.single 2 j ((k : HomSpace (Z j).obj.1 (Z' j) X) ⊗ₜ[ℂ] ψ))) =
              Ψ d₂ d₂' X (PiLp.single 2 j ((k : HomSpace (Z j).obj.1 (Z' j) X) ⊗ₜ[ℂ]
                (tubeCharge (Z j).obj c' t ψ : HomSpace d₂ d₂' (Z j).obj.1))) := by
  choose Ψ hΨ using fun (d d' X : C) (_ : ExactPairing d d') (_ : IsStandard d d') ↦
    exists_seamMap_unitary S S' hS hinj hall d d' Z Z' hZ hZinj hZall X
  refine ⟨fun d d' X i₁ i₂ ↦ Ψ d d' X i₁ i₂, ?_⟩
  intro d d' i₁ i₂
  refine ⟨fun X x ↦ hΨ d d' X i₁ i₂ x, ?_, ?_⟩
  · intro j
    obtain ⟨ω, hω, hω'⟩ := exists_smul_inverseTwist_eq (Z j).obj (Z j).property (Z' j) fun h ↦ by
      obtain ⟨c, hc⟩ := (((exists_simple_objects C).2.2 (Z j)).1 (hZ j)).2 (ObjectProperty.homMk h)
      exact ⟨c, congrArg (fun g : Z j ⟶ Z j ↦ g.hom.f) hc⟩
    refine ⟨ω, hω, hω', fun Y M hM x ↦ ?_⟩
    have hω₀ : ω ≠ 0 := by rintro rfl; simp at hω
    have ht : inverseTwist (Z j).obj (Z' j) = ω⁻¹ • 𝟙 (Z j).obj.1 := by
      rw [← hω', smul_smul, inv_mul_cancel₀ hω₀, one_smul]
    simp only [hΨ, seamMap_single]
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy, smul_add]
    | tmul k ψ =>
      have hk : inverseTwist (Z j).obj (Z' j) ≫ (k : (Z j).obj.1 ⟶ tensorPow Y M) =
          ω⁻¹ • (k : (Z j).obj.1 ⟶ tensorPow Y M) :=
        (congrArg (· ≫ (k : (Z j).obj.1 ⟶ tensorPow Y M)) ht).trans
          ((Linear.smul_comp _ _ _ _ _ _).trans (congrArg _ (Category.id_comp _)))
      refine (seamTurn_pow_seamInsert S S' hS hinj hall d d' (Z j).obj (Z j).property (Z' j) Y M hM
        k ψ).trans ((congrArg (fun l : HomSpace (Z j).obj.1 (Z' j) (tensorPow Y M) ↦
          seamInsert S S' d d' (Z j).obj (Z' j) (tensorPow Y M) (l ⊗ₜ[ℂ] ψ)) hk).trans ?_)
      exact (congrArg _ (TensorProduct.smul_tmul' ω⁻¹
        (k : HomSpace (Z j).obj.1 (Z' j) (tensorPow Y M)) ψ).symm).trans (map_smul _ _ _)
  · intro j ψ
    simp only [hΨ, seamMap_single]
    exact ⟨fun X X₁ t k ↦ seamPost_seamInsert S S' d d' _ _ t k ψ,
      fun Y Y' V _ _ k ↦ seamMove_seamInsert S S' hS hinj hall d d' _ _ Y Y' V k ψ,
      fun Y Y' _ _ M k ↦ ⟨seamTurn_seamInsert S S' hS hinj hall d d' _ _ Y Y' M k ψ,
        fun r l h B ↦ seamHamiltonian_seamInsert S S' hS hinj hall d d' _ _ Y Y' h B k ψ⟩,
      fun d₂ d₂' c c' _ _ _ _ t X k ↦
        seamTube_seamInsert S S' hS hinj hall d d' d₂ d₂' _ _ c' t k ψ⟩

end CategoryTheory
