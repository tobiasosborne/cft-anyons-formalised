/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.UnitaryFusion.Trace
public import CftAnyons.Results.Fusion.OrthogonalDecomposition
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Standard solutions of the conjugate equations exist

Module `standard-duals-exist`. For a simple object the two traces of the identity are positive, and
a positive rescaling of a given pairing makes them equal. For an orthogonal direct sum
`u i : S i ⟶ X` of simple objects take an orthogonal direct sum `v i : S' i ⟶ X'` of their duals and
sum the evaluations and coevaluations. Orthogonality eliminates the off-diagonal terms in the
triangle identities and in both traces.

## Main results

* `CategoryTheory.ExactPairing.exists_isStandard_of_simple`: a simple object has a standard pairing
  with any of its duals.
* `CategoryTheory.hasStandardDuals`: every object has a standard pairing.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory
open scoped DaggerCategory ComplexOrder

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

namespace ExactPairing

section Simple

/-- The pairing with evaluation `t • ε` and coevaluation `t⁻¹ • η`. -/
@[implicit_reducible]
private noncomputable def rescale (X X' : C) [ExactPairing X X'] (t : ℂ) (ht : t ≠ 0) :
    ExactPairing X X' where
  coevaluation' := t⁻¹ • η_ X X'
  evaluation' := t • ε_ X X'
  coevaluation_evaluation' := by
    simp [smul_smul, ht]
  evaluation_coevaluation' := by
    simp [smul_smul, ht]

/-- For `q ≠ 0` the endomorphism `q† ∘ q` of the unit is a positive number. -/
private theorem exists_pos_comp_dagger_eq {X : C} {q : 𝟙_ C ⟶ X} (hq : q ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ q ≫ q† = (a : ℂ) • 𝟙 (𝟙_ C) := by
  obtain ⟨h₀, h₁⟩ := Complex.nonneg_iff.1 (unitScalar_comp_dagger_nonneg q)
  have h : q ≫ q† = ((unitScalar (q ≫ q†)).re : ℂ) • 𝟙 (𝟙_ C) := by
    conv_lhs => rw [← unitScalar_smul_id (q ≫ q†)]
    exact congrArg (· • 𝟙 (𝟙_ C)) (Complex.ext rfl h₁.symm)
  refine ⟨_, h₀.lt_of_ne fun h₂ ↦ hq (DaggerCategory.comp_dagger_eq_zero_iff.1 ?_), h⟩
  rw [h, ← h₂, Complex.ofReal_zero, zero_smul]

/-- If `X` is simple and `X'` is a dual of `X`, then some pairing of `X` with `X'` is standard.
`module: standard-duals-exist.simple` -/
theorem exists_isStandard_of_simple (X X' : C) [Simple X] [ExactPairing X X'] :
    ∃ p : ExactPairing X X', @IsStandard C _ _ _ X X' p := by
  have key : 𝟙 X = (λ_ X).inv ≫ (η_ X X' ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ ε_ X X') ≫ (ρ_ X).hom := by
    simp
  have hη : η_ X X' ≠ 0 := fun h ↦ id_ne_zero X (by rw [key, h]; simp)
  have hε : (ε_ X X')† ≠ 0 := fun h ↦
    id_ne_zero X (by rw [key, DaggerCategory.dagger_eq_zero.1 h]; simp)
  obtain ⟨a, ha, haε⟩ := exists_pos_comp_dagger_eq hε
  obtain ⟨b, hb, hbη⟩ := exists_pos_comp_dagger_eq hη
  rw [DaggerCategory.dagger_dagger] at haε
  obtain ⟨t, ht, htab⟩ : ∃ t : ℝ, 0 < t ∧ t ^ 4 = b / a :=
    ⟨(b / a) ^ ((4 : ℕ) : ℝ)⁻¹, by positivity, Real.rpow_inv_natCast_pow (by positivity) (by simp)⟩
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  refine ⟨rescale X X' t ht', @IsStandard.mk _ _ _ _ _ _ (_) fun f ↦ ?_⟩
  obtain ⟨c, rfl⟩ := endomorphism_simple_eq_smul_id ℂ f
  have hab : (t : ℂ) * (t * a) = (t : ℂ)⁻¹ * ((t : ℂ)⁻¹ * b) := by
    have : b = t ^ 4 * a := by rw [htab]; field_simp
    rw [this]; push_cast; field_simp
  change ((t : ℂ) • ε_ X X')† ≫ X' ◁ (c • 𝟙 X) ≫ ((t : ℂ) • ε_ X X') =
    ((t : ℂ)⁻¹ • η_ X X') ≫ (c • 𝟙 X) ▷ X' ≫ ((t : ℂ)⁻¹ • η_ X X')†
  simp [haε, hbη, smul_smul, mul_right_comm _ c, hab, -Complex.coe_smul]

end Simple

section Sum

variable {ι : Type*} [Fintype ι] {X Y : C} {S S' : ι → C} [∀ i, ExactPairing (S i) (S' i)]
  (u : ∀ i, S i ⟶ X) (v : ∀ i, S' i ⟶ Y)

/-- The sum of the evaluations of the `S i`, as an evaluation for `X` and `Y`. -/
private def sumEvaluation : Y ⊗ X ⟶ 𝟙_ C :=
  ∑ i, ((v i)† ⊗ₘ (u i)†) ≫ ε_ (S i) (S' i)

/-- The sum of the coevaluations of the `S i`, as a coevaluation for `X` and `Y`. -/
private def sumCoevaluation : 𝟙_ C ⟶ X ⊗ Y :=
  ∑ i, η_ (S i) (S' i) ≫ (u i ⊗ₘ v i)

variable {u v}

omit [Linear ℂ C] [DaggerCategory C] [IsUnitaryFusionCategory C] in
/-- Morphisms out of `Z ⊗ X` agree if they agree on every summand of `X`. -/
private theorem eq_of_forall_whiskerLeft [MonoidalPreadditive C] {Z W : C} {q : ∀ i, X ⟶ S i}
    (h : ∑ i, q i ≫ u i = 𝟙 X) {f g : Z ⊗ X ⟶ W} (hfg : ∀ i, Z ◁ u i ≫ f = Z ◁ u i ≫ g) :
    f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← whiskerLeft_id, ← h]
  simp [whiskerLeft_sum, Preadditive.sum_comp, hfg]

omit [Linear ℂ C] [DaggerCategory C] [IsUnitaryFusionCategory C] in
/-- Morphisms out of `X ⊗ Z` agree if they agree on every summand of `X`. -/
private theorem eq_of_forall_whiskerRight [MonoidalPreadditive C] {Z W : C} {q : ∀ i, X ⟶ S i}
    (h : ∑ i, q i ≫ u i = 𝟙 X) {f g : X ⊗ Z ⟶ W} (hfg : ∀ i, u i ▷ Z ≫ f = u i ▷ Z ≫ g) :
    f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← id_whiskerRight, ← h]
  simp [sum_whiskerRight, Preadditive.sum_comp, hfg]

private theorem whiskerLeft_sumEvaluation (hu : ∀ i, u i ≫ (u i)† = 𝟙 (S i))
    (hu' : ∀ i j, i ≠ j → u i ≫ (u j)† = 0) (k : ι) :
    Y ◁ u k ≫ sumEvaluation u v = (v k)† ▷ S k ≫ ε_ (S k) (S' k) := by
  rw [sumEvaluation, Preadditive.comp_sum, Finset.sum_eq_single k]
  · simp [tensorHom_def, hu, whisker_exchange_assoc, ← whiskerLeft_comp_assoc]
  · intro i _ hi
    simp [tensorHom_def, whisker_exchange_assoc, ← whiskerLeft_comp_assoc, hu' k i hi.symm]
  · simp

private theorem whiskerRight_sumEvaluation (hv : ∀ i, v i ≫ (v i)† = 𝟙 (S' i))
    (hv' : ∀ i j, i ≠ j → v i ≫ (v j)† = 0) (k : ι) :
    v k ▷ X ≫ sumEvaluation u v = S' k ◁ (u k)† ≫ ε_ (S k) (S' k) := by
  rw [sumEvaluation, Preadditive.comp_sum, Finset.sum_eq_single k]
  · simp [tensorHom_def, hv, ← comp_whiskerRight_assoc]
  · intro i _ hi
    simp [tensorHom_def, ← comp_whiskerRight_assoc, hv' k i hi.symm]
  · simp

private theorem sumCoevaluation_whiskerLeft (hv : ∀ i, v i ≫ (v i)† = 𝟙 (S' i))
    (hv' : ∀ i j, i ≠ j → v i ≫ (v j)† = 0) (k : ι) :
    sumCoevaluation u v ≫ X ◁ (v k)† = η_ (S k) (S' k) ≫ u k ▷ S' k := by
  rw [sumCoevaluation, Preadditive.sum_comp, Finset.sum_eq_single k]
  · simp [tensorHom_def, hv, ← whiskerLeft_comp]
  · intro i _ hi
    simp [tensorHom_def, ← whiskerLeft_comp, hv' i k hi]
  · simp

private theorem sumCoevaluation_whiskerRight (hu : ∀ i, u i ≫ (u i)† = 𝟙 (S i))
    (hu' : ∀ i j, i ≠ j → u i ≫ (u j)† = 0) (k : ι) :
    sumCoevaluation u v ≫ (u k)† ▷ Y = η_ (S k) (S' k) ≫ S k ◁ v k := by
  rw [sumCoevaluation, Preadditive.sum_comp, Finset.sum_eq_single k]
  · simp [tensorHom_def', hu, ← comp_whiskerRight]
  · intro i _ hi
    simp [tensorHom_def', ← comp_whiskerRight, hu' i k hi]
  · simp

/-- The pairing of two orthogonal direct sums, given pairings of the summands. -/
@[implicit_reducible]
private def sumPairing (hu : ∀ i, u i ≫ (u i)† = 𝟙 (S i))
    (hu' : ∀ i j, i ≠ j → u i ≫ (u j)† = 0) (hu₁ : ∑ i, (u i)† ≫ u i = 𝟙 X)
    (hv : ∀ i, v i ≫ (v i)† = 𝟙 (S' i)) (hv' : ∀ i j, i ≠ j → v i ≫ (v j)† = 0)
    (hv₁ : ∑ i, (v i)† ≫ v i = 𝟙 Y) : ExactPairing X Y where
  coevaluation' := sumCoevaluation u v
  evaluation' := sumEvaluation u v
  coevaluation_evaluation' := by
    refine eq_of_forall_whiskerRight hv₁ fun k ↦ ?_
    calc
      v k ▷ 𝟙_ C ≫ Y ◁ sumCoevaluation u v ≫ (α_ _ _ _).inv ≫ sumEvaluation u v ▷ Y
        = S' k ◁ sumCoevaluation u v ≫ (α_ _ _ _).inv ≫ (v k ▷ X ≫ sumEvaluation u v) ▷ Y := by
          rw [← whisker_exchange_assoc]; simp
      _ = S' k ◁ (sumCoevaluation u v ≫ (u k)† ▷ Y) ≫ (α_ _ _ _).inv ≫
            ε_ (S k) (S' k) ▷ Y := by
          rw [whiskerRight_sumEvaluation hv hv']; simp
      _ = (S' k ◁ η_ (S k) (S' k) ≫ (α_ _ _ _).inv ≫ ε_ (S k) (S' k) ▷ S' k) ≫
            𝟙_ C ◁ v k := by
          rw [sumCoevaluation_whiskerRight hu hu', Category.assoc, Category.assoc,
            ← whisker_exchange]
          simp
      _ = v k ▷ 𝟙_ C ≫ (ρ_ Y).hom ≫ (λ_ Y).inv := by
          rw [coevaluation_evaluation]; simp
  evaluation_coevaluation' := by
    refine eq_of_forall_whiskerLeft hu₁ fun k ↦ ?_
    calc
      𝟙_ C ◁ u k ≫ sumCoevaluation u v ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ sumEvaluation u v
        = sumCoevaluation u v ▷ S k ≫ (α_ _ _ _).hom ≫ X ◁ (Y ◁ u k ≫ sumEvaluation u v) := by
          rw [whisker_exchange_assoc]; simp
      _ = (sumCoevaluation u v ≫ X ◁ (v k)†) ▷ S k ≫ (α_ _ _ _).hom ≫
            X ◁ ε_ (S k) (S' k) := by
          rw [whiskerLeft_sumEvaluation hu hu']; simp
      _ = (η_ (S k) (S' k) ▷ S k ≫ (α_ _ _ _).hom ≫ S k ◁ ε_ (S k) (S' k)) ≫ u k ▷ 𝟙_ C := by
          rw [sumCoevaluation_whiskerLeft hv hv', Category.assoc, Category.assoc,
            whisker_exchange]
          simp
      _ = 𝟙_ C ◁ u k ≫ (λ_ X).hom ≫ (ρ_ X).inv := by
          rw [evaluation_coevaluation]; simp

private theorem isStandard_sumPairing [∀ i, IsStandard (S i) (S' i)]
    (hu : ∀ i, u i ≫ (u i)† = 𝟙 (S i))
    (hu' : ∀ i j, i ≠ j → u i ≫ (u j)† = 0) (hu₁ : ∑ i, (u i)† ≫ u i = 𝟙 X)
    (hv : ∀ i, v i ≫ (v i)† = 𝟙 (S' i)) (hv' : ∀ i j, i ≠ j → v i ≫ (v j)† = 0)
    (hv₁ : ∑ i, (v i)† ≫ v i = 𝟙 Y) :
    @IsStandard C _ _ _ X Y (sumPairing hu hu' hu₁ hv hv' hv₁) := by
  refine @IsStandard.mk C _ _ _ X Y (sumPairing hu hu' hu₁ hv hv' hv₁) fun f ↦ ?_
  change (sumEvaluation u v)† ≫ Y ◁ f ≫ sumEvaluation u v =
    sumCoevaluation u v ≫ f ▷ Y ≫ (sumCoevaluation u v)†
  calc
    _ = ∑ i, trace (S i) (S' i) (u i ≫ f ≫ (u i)†) := by
      conv_lhs => enter [1]; rw [sumEvaluation]
      simp only [DaggerCategory.dagger_sum, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h := whiskerRight_sumEvaluation (X := X) (u := u) hv hv' i
      simp [tensorHom_def', trace, ← whisker_exchange_assoc, h]
    _ = ∑ i, η_ (S i) (S' i) ≫ (u i ≫ f ≫ (u i)†) ▷ S' i ≫ (η_ (S i) (S' i))† :=
      Finset.sum_congr rfl fun i _ ↦ IsStandard.trace_eq _
    _ = _ := by
      conv_rhs => enter [2, 2]; rw [sumCoevaluation]
      simp only [DaggerCategory.dagger_sum, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h := sumCoevaluation_whiskerLeft (X := X) (u := u) hv hv' i
      simp [tensorHom_def', ← whisker_exchange_assoc, reassoc_of% h]

end Sum

end ExactPairing

variable (C) in
/-- Every object of a unitary fusion category has a standard solution of the conjugate equations.
`module: standard-duals-exist.exists` -/
theorem hasStandardDuals : ExactPairing.HasStandardDuals C := by
  intro X
  obtain ⟨n, S, u, hS, hu, hu', hu₁⟩ := exists_orthogonal_decomposition X
  have hdual (i : Fin n) :
      ∃ (S' : C) (_ : ExactPairing (S i) S'), ExactPairing.IsStandard (S i) S' := by
    let : Simple (S i) := hS i
    obtain ⟨⟨S', _⟩⟩ := IsFusionCategory.nonempty_hasRightDual (S i)
    exact ⟨S', ExactPairing.exists_isStandard_of_simple (S i) S'⟩
  choose S' p hp using hdual
  let : ∀ i, ExactPairing (S i) (S' i) := p
  let : ∀ i, @ExactPairing.IsStandard C _ _ _ (S i) (S' i) (p i) := hp
  obtain ⟨Y, v, hv, hv', hv₁⟩ := exists_orthogonal_biproduct n S'
  exact ⟨Y, ExactPairing.sumPairing hu hu' hu₁ hv hv' hv₁,
    ExactPairing.isStandard_sumPairing hu hu' hu₁ hv hv' hv₁⟩

end CategoryTheory
