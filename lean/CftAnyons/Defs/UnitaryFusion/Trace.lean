/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.Dagger.Dual
public import CftAnyons.Defs.FusionCategory
public import CftAnyons.ForMathlib.CategoryTheory.EndSimple
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The trace of a unitary fusion category

The endomorphisms of the unit object are the complex numbers. So the trace of a pairing gives a
sesquilinear form `⟨f, g⟩ = Tr_X (f† ∘ g)` on `X ⟶ Y`. It is positive definite for every pairing.

The theorems on standard pairings, such as cyclicity of the trace, are in
`CftAnyons.Results.Fusion.SphericalTrace`.

## Main definitions

* `CategoryTheory.unitScalar`: the number `c` with `c • 𝟙 = f` for an endomorphism `f` of the unit.
* `CategoryTheory.ExactPairing.traceForm`: the form `⟨f, g⟩ = Tr_X (f† ∘ g)`.

## Main results

* `CategoryTheory.unitScalar_comp_dagger_nonneg`: `u† ∘ u` is a nonnegative number for `u : 𝟙 ⟶ X`.
* `CategoryTheory.ExactPairing.traceForm_self_nonneg`, `traceForm_self_eq_zero_iff`: positivity and
  faithfulness of the trace.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory
open scoped DaggerCategory ComplexOrder

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]

section Scalar

variable [IsFusionCategory C]

/-- The complex number `c` with `c • 𝟙 = f`, for an endomorphism `f` of the unit object.
`db: unit-scalar` -/
noncomputable def unitScalar : (𝟙_ C ⟶ 𝟙_ C) →ₗ[ℂ] ℂ :=
  (endAlgEquivOfSimple ℂ (𝟙_ C)).toLinearMap ∘ₗ (End.linearEquiv (R := ℂ)).symm.toLinearMap

theorem unitScalar_smul_id (f : 𝟙_ C ⟶ 𝟙_ C) : unitScalar f • 𝟙 (𝟙_ C) = f :=
  endAlgEquivOfSimple_smul_id ℂ (End.of f)

theorem unitScalar_injective : Function.Injective (unitScalar : (𝟙_ C ⟶ 𝟙_ C) → ℂ) := fun f g h ↦ by
  rw [← unitScalar_smul_id f, h, unitScalar_smul_id]

@[simp]
theorem unitScalar_id : unitScalar (𝟙 (𝟙_ C)) = 1 :=
  map_one (endAlgEquivOfSimple ℂ (𝟙_ C))

end Scalar

variable [DaggerCategory C] [IsUnitaryFusionCategory C]

theorem unitScalar_dagger (f : 𝟙_ C ⟶ 𝟙_ C) : unitScalar (f†) = star (unitScalar f) := by
  conv_lhs => rw [← unitScalar_smul_id f]
  simp

theorem unitScalar_comp_dagger_nonneg {X : C} (u : 𝟙_ C ⟶ X) : 0 ≤ unitScalar (u ≫ u†) := by
  obtain ⟨g, hg⟩ := DaggerPositive.exists_end_comp_dagger_eq u
  rw [← hg, ← unitScalar_smul_id g]
  simpa using star_mul_self_nonneg (unitScalar g)

namespace ExactPairing

section Form

variable {X Y : C} (X' : C) [ExactPairing X X']

/-- The form `⟨f, g⟩ = Tr_X (f† ∘ g)` on `X ⟶ Y`. `db: trace-form` -/
noncomputable def traceForm (f g : X ⟶ Y) : ℂ := unitScalar (trace X X' (g ≫ f†))

/-- Postcomposition by a unitary isomorphism preserves the trace form.
`db: trace-form` -/
theorem traceForm_comp_hom {Z : C} {i : Y ≅ Z} (hi : i.IsUnitary) (f g : X ⟶ Y) :
    traceForm X' (f ≫ i.hom) (g ≫ i.hom) = traceForm X' f g := by
  simp [traceForm, hi.dagger_hom]

theorem trace_comp_dagger (f : X ⟶ Y) :
    trace X X' (f ≫ f†) = ((ε_ X X')† ≫ X' ◁ f) ≫ ((ε_ X X')† ≫ X' ◁ f)† := by
  simp [trace]

/-- The trace form is positive. -/
theorem traceForm_self_nonneg (f : X ⟶ Y) : 0 ≤ traceForm X' f f := by
  rw [traceForm, trace_comp_dagger]
  exact unitScalar_comp_dagger_nonneg _

/-- The trace is faithful. -/
theorem trace_comp_dagger_eq_zero_iff {f : X ⟶ Y} : trace X X' (f ≫ f†) = 0 ↔ f = 0 := by
  rw [trace_comp_dagger, DaggerCategory.comp_dagger_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h' : X' ◁ f† ≫ ε_ X X' = 0 := by simpa using congrArg DaggerCategory.dagger h
  rw [← DaggerCategory.dagger_eq_zero]
  calc
    f† = 𝟙 _ ⊗≫ (η_ X X' ▷ Y ≫ (X ⊗ X') ◁ f†) ⊗≫ X ◁ ε_ X X' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      calc
        _ = f† ⊗≫ (η_ X X' ▷ X ⊗≫ X ◁ ε_ X X') ⊗≫ 𝟙 _ := by
          rw [evaluation_coevaluation'']; monoidal
        _ = _ := by monoidal
    _ = 𝟙 _ ⊗≫ η_ X X' ▷ Y ⊗≫ X ◁ (X' ◁ f† ≫ ε_ X X') ⊗≫ 𝟙 _ := by monoidal
    _ = 0 := by rw [h']; simp [monoidalComp]

theorem traceForm_self_eq_zero_iff {f : X ⟶ Y} : traceForm X' f f = 0 ↔ f = 0 := by
  rw [traceForm, ← trace_comp_dagger_eq_zero_iff X']
  exact map_eq_zero_iff _ unitScalar_injective

end Form

end ExactPairing

end CategoryTheory
