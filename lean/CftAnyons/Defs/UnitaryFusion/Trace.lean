/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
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
For standard pairings the trace is cyclic, and transposition commutes with the adjoint.

These facts are parts of input (S) of the annulus. They are proved here for any standard pairings.
The remaining part of (S), a standard pairing for every object, is
`ExactPairing.HasStandardDuals C`, which a module is to prove.

## Main definitions

* `CategoryTheory.unitScalar`: the number `c` with `c • 𝟙 = f` for an endomorphism `f` of the unit.
* `CategoryTheory.ExactPairing.traceForm`: the form `⟨f, g⟩ = Tr_X (f† ∘ g)`.

## Main results

* `CategoryTheory.ExactPairing.traceForm_self_nonneg`, `traceForm_self_eq_zero_iff`: positivity and
  faithfulness of the trace.
* `CategoryTheory.ExactPairing.dagger_transpose`: `(fᵛ)† = (f†)ᵛ` for standard pairings.
* `CategoryTheory.ExactPairing.trace_comp_comm`: the trace of standard pairings is cyclic.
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

section Cyclic

variable {X Y : C} (X' Y' : C) [ExactPairing X X'] [ExactPairing Y Y']

omit [Linear ℂ C] [DaggerCategory C] [IsUnitaryFusionCategory C] in
theorem transpose_sub [MonoidalPreadditive C] (f g : X ⟶ Y) :
    transpose X' Y' (f - g) = transpose X' Y' f - transpose X' Y' g := by
  refine whiskerRight_comp_evaluation_injective (X := X) ?_
  have sub_whisker {A B : C} (k l : A ⟶ B) : (k - l) ▷ X = k ▷ X - l ▷ X :=
    (tensorRight X).map_sub
  have whisker_sub {A B : C} (k l : A ⟶ B) : Y' ◁ (k - l) = Y' ◁ k - Y' ◁ l :=
    (tensorLeft Y').map_sub
  simp only [transpose_comp_evaluation, sub_whisker, whisker_sub, Preadditive.sub_comp]

variable {X' Y'}

/-- Sliding a morphism round the trace produces the adjoint of the transpose of its adjoint. -/
private theorem trace_comp_eq_of_transpose_eq {f : X ⟶ Y} {g d : Y ⟶ X}
    (h : transpose Y' X' d = (transpose X' Y' g†)†) :
    trace Y Y' (g ≫ f) = trace X X' (f ≫ d) := by
  have h₁ : (ε_ Y Y')† ≫ Y' ◁ g = (ε_ X X')† ≫ transpose Y' X' d ▷ X := by
    simpa [h] using congrArg DaggerCategory.dagger (transpose_comp_evaluation X' Y' g†).symm
  calc
    _ = ((ε_ Y Y')† ≫ Y' ◁ g) ≫ Y' ◁ f ≫ ε_ Y Y' := by simp [trace]
    _ = (ε_ X X')† ≫ (transpose Y' X' d ▷ X ≫ Y' ◁ f) ≫ ε_ Y Y' := by rw [h₁]; simp
    _ = (ε_ X X')† ≫ X' ◁ f ≫ transpose Y' X' d ▷ Y ≫ ε_ Y Y' := by
      rw [← whisker_exchange]; simp
    _ = _ := by rw [transpose_comp_evaluation]; simp [trace]

private theorem rightTrace_comp_eq_of_transpose_eq {f e : X ⟶ Y} {g : Y ⟶ X}
    (h : transpose X' Y' e = (transpose Y' X' f†)†) :
    η_ Y Y' ≫ (g ≫ f) ▷ Y' ≫ (η_ Y Y')† = η_ X X' ≫ (e ≫ g) ▷ X' ≫ (η_ X X')† := by
  have h₁ : f ▷ Y' ≫ (η_ Y Y')† = X ◁ transpose X' Y' e ≫ (η_ X X')† := by
    simpa [h] using congrArg DaggerCategory.dagger (coevaluation_comp_transpose Y' X' f†).symm
  calc
    _ = η_ Y Y' ≫ g ▷ Y' ≫ f ▷ Y' ≫ (η_ Y Y')† := by simp
    _ = η_ Y Y' ≫ (g ▷ Y' ≫ X ◁ transpose X' Y' e) ≫ (η_ X X')† := by rw [h₁]; simp
    _ = (η_ Y Y' ≫ Y ◁ transpose X' Y' e) ≫ g ▷ X' ≫ (η_ X X')† := by
      rw [← whisker_exchange]; simp
    _ = _ := by rw [coevaluation_comp_transpose]; simp

variable [IsStandard X X'] [IsStandard Y Y']

private theorem eq_of_transpose_eq_of_transpose_eq {f e k : X ⟶ Y} {l : Y ⟶ X}
    (h : transpose X' Y' e = (transpose Y' X' f†)†) (hk : transpose X' Y' k = (transpose Y' X' e†)†)
    (hl : l = (k - f)†) : k = f := by
  -- `Tr (g ≫ e) = Tr (f ≫ g)` and `Tr (k ≫ g) = Tr (g ≫ e)` for every `g`
  have h₁ (g : Y ⟶ X) : trace X X' (f ≫ g) = trace Y Y' (g ≫ e) :=
    trace_comp_eq_of_transpose_eq h
  have h₂ (g : Y ⟶ X) : trace Y Y' (g ≫ e) = trace X X' (k ≫ g) := by
    rw [IsStandard.trace_eq, IsStandard.trace_eq]
    exact rightTrace_comp_eq_of_transpose_eq hk
  rw [← sub_eq_zero, ← trace_comp_dagger_eq_zero_iff X', ← hl, Preadditive.sub_comp]
  have : trace X X' (k ≫ l - f ≫ l) = trace X X' (k ≫ l) - trace X X' (f ≫ l) := by
    have whisker_sub {A B : C} (k l : A ⟶ B) : X' ◁ (k - l) = X' ◁ k - X' ◁ l :=
      (tensorLeft X').map_sub
    simp [trace, whisker_sub]
  rw [this, h₁, h₂, sub_self]

/-- For standard pairings transposition commutes with the adjoint: `(fᵛ)† = (f†)ᵛ`. -/
theorem dagger_transpose (f : X ⟶ Y) : (transpose X' Y' f)† = transpose Y' X' f† := by
  obtain ⟨e, he⟩ := transpose_surjective (X := X) (Y := Y) X' Y' (transpose Y' X' f†)†
  obtain ⟨k, hk⟩ := transpose_surjective (X := X) (Y := Y) X' Y' (transpose Y' X' e†)†
  obtain rfl : k = f := eq_of_transpose_eq_of_transpose_eq he hk rfl
  -- the modular map sends `h = e - k` to `-h`, and it is positive
  have hneg : transpose X' Y' (k - e) = (transpose Y' X' (e - k)†)† := by
    simp [transpose_sub, he, hk]
  have h₁ : trace X X' ((e - k) ≫ (e - k)†) = - trace Y Y' ((e - k)† ≫ ((e - k)†)†) := by
    have trace_neg (m : Y ⟶ Y) : trace Y Y' (-m) = -trace Y Y' m := by
      have : Y' ◁ (-m) = -(Y' ◁ m) := (tensorLeft Y').map_neg
      simp [trace, this]
    rw [trace_comp_eq_of_transpose_eq hneg, DaggerCategory.dagger_dagger, ← neg_sub e k,
      Preadditive.comp_neg, trace_neg]
  have h₂ : traceForm X' (e - k) (e - k) = 0 := by
    refine le_antisymm ?_ (traceForm_self_nonneg X' _)
    rw [traceForm, h₁, map_neg, neg_nonpos]
    exact traceForm_self_nonneg Y' (e - k)†
  have h₃ : e = k := sub_eq_zero.1 ((traceForm_self_eq_zero_iff X').1 h₂)
  rw [← DaggerCategory.dagger_inj, DaggerCategory.dagger_dagger, ← he, h₃]

/-- The trace of standard pairings is cyclic. -/
theorem trace_comp_comm (f : X ⟶ Y) (g : Y ⟶ X) :
    trace Y Y' (g ≫ f) = trace X X' (f ≫ g) :=
  trace_comp_eq_of_transpose_eq (by rw [dagger_transpose, DaggerCategory.dagger_dagger])

/-- The second transpose identity of input (S), `(fᵛ ⊗ 1) R_Y = (1 ⊗ f) R_X`. -/
@[reassoc]
theorem dagger_evaluation_comp_transpose (f : X ⟶ Y) :
    (ε_ Y Y')† ≫ transpose X' Y' f ▷ Y = (ε_ X X')† ≫ X' ◁ f := by
  have h := congrArg DaggerCategory.dagger (transpose_comp_evaluation Y' X' f†)
  simpa [← dagger_transpose] using h

end Cyclic

end ExactPairing

end CategoryTheory
