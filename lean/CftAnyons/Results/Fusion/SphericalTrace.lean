/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.UnitaryFusion.Trace

/-!
# Transpose, trace and partial trace for standard solutions

Module `spherical-trace`. The pairings are given. That every object has a standard one is the module
`standard-duals-exist`.

## Main results

* `CategoryTheory.ExactPairing.transpose_identities`: the two identities of the transpose.
* `CategoryTheory.ExactPairing.trace_comp_comm`: the trace of standard pairings is cyclic.
* `CategoryTheory.ExactPairing.traceForm_pos`: the trace is positive and faithful.
* `CategoryTheory.ExactPairing.trace_tensor`, `trace_tensor_dual`: the trace of a nested pairing is
  an iterated trace.
* `CategoryTheory.ExactPairing.isStandard_tensor`: nested standard pairings are standard.
* `CategoryTheory.ExactPairing.isStandard_daggerSwap`: so is the adjoint of a standard pairing.

On the way `CategoryTheory.ExactPairing.dagger_transpose` shows that transposition commutes with the
adjoint for standard pairings.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory
open scoped DaggerCategory ComplexOrder

namespace ExactPairing

section DaggerMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C] [DaggerMonoidal C]

/-- A standard pairing of `X` with `X'` gives a standard pairing of `X'` with `X`.
`module: spherical-trace.swap` -/
theorem isStandard_daggerSwap (X X' : C) [ExactPairing X X'] [IsStandard X X'] :
    letI := daggerSwap X X'
    IsStandard X' X := by
  let := daggerSwap X X'
  refine ⟨fun k ↦ ?_⟩
  obtain ⟨f, rfl⟩ := transpose_surjective (X := X) (Y := X) X' X' k
  change ((η_ X X')†)† ≫ X ◁ _ ≫ (η_ X X')† = (ε_ X X')† ≫ _ ▷ X ≫ ((ε_ X X')†)†
  rw [DaggerCategory.dagger_dagger, DaggerCategory.dagger_dagger, transpose_comp_evaluation,
    coevaluation_comp_transpose_assoc]
  exact (IsStandard.trace_eq f).symm

variable {X X' Y Y' : C} [ExactPairing X X'] [ExactPairing Y Y']

/-- The trace for the nested pairing of `X ⊗ Y` is the trace over `Y` of the partial trace over
`X`. `module: spherical-trace.partial_left` -/
theorem trace_tensor (h : X ⊗ Y ⟶ X ⊗ Y) :
    trace (X ⊗ Y) (Y' ⊗ X') h =
      trace Y Y' (𝟙 Y ⊗≫ (ε_ X X')† ▷ Y ⊗≫ X' ◁ h ⊗≫ ε_ X X' ▷ Y ⊗≫ 𝟙 Y) := by
  simp only [trace, tensor_evaluation_eq, DaggerCategory.dagger_comp,
    DaggerMonoidal.dagger_whiskerLeft, DaggerMonoidal.dagger_whiskerRight,
    DaggerCategory.dagger_associator_inv, DaggerCategory.dagger_associator_hom,
    DaggerCategory.dagger_leftUnitor_hom]
  monoidal

/-- If the pairing of `Y` is standard, the trace for the nested pairing of `X ⊗ Y` is the trace over
`X` of the partial trace over `Y` on the right. -/
theorem trace_tensor' [IsStandard Y Y'] (h : X ⊗ Y ⟶ X ⊗ Y) :
    trace (X ⊗ Y) (Y' ⊗ X') h =
      trace X X' (𝟙 X ⊗≫ X ◁ η_ Y Y' ⊗≫ h ▷ Y' ⊗≫ X ◁ (η_ Y Y')† ⊗≫ 𝟙 X) := by
  calc
    _ = η_ Y Y' ≫ (𝟙 Y ⊗≫ (ε_ X X')† ▷ Y ⊗≫ X' ◁ h ⊗≫ ε_ X X' ▷ Y ⊗≫ 𝟙 Y) ▷ Y' ≫
          (η_ Y Y')† := by
      rw [trace_tensor, IsStandard.trace_eq]
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ Y Y' ≫ (ε_ X X')† ▷ (Y ⊗ Y')) ⊗≫ X' ◁ h ▷ Y' ⊗≫
          (ε_ X X' ▷ (Y ⊗ Y') ≫ 𝟙_ C ◁ (η_ Y Y')†) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [whisker_exchange (ε_ X X')† (η_ Y Y'), ← whisker_exchange (ε_ X X') (η_ Y Y')†, trace]
      monoidal

/-- The nested pairing of two standard pairings is standard. `module: spherical-trace.nested` -/
instance isStandard_tensor [IsStandard X X'] [IsStandard Y Y'] :
    IsStandard (X ⊗ Y) (Y' ⊗ X') where
  trace_eq h := by
    rw [trace_tensor', IsStandard.trace_eq, tensor_coevaluation_eq]
    simp only [DaggerCategory.dagger_comp, DaggerMonoidal.dagger_whiskerLeft,
      DaggerMonoidal.dagger_whiskerRight, DaggerCategory.dagger_associator_inv,
      DaggerCategory.dagger_associator_hom, DaggerCategory.dagger_leftUnitor_inv]
    monoidal

/-- The trace for the nested pairing of `W ⊗ X'` with `X ⊗ W'` is the trace over `W` of the partial
trace over `X'` on the right. `module: spherical-trace.partial_right` -/
theorem trace_tensor_dual {W W' : C} [ExactPairing W W'] [IsStandard X X'] (k : W ⊗ X' ⟶ W ⊗ X') :
    letI := daggerSwap X X'
    trace (W ⊗ X') (X ⊗ W') k =
      trace W W' (𝟙 W ⊗≫ W ◁ (ε_ X X')† ⊗≫ k ▷ X ⊗≫ W ◁ ε_ X X' ⊗≫ 𝟙 W) := by
  let := daggerSwap X X'
  have := isStandard_daggerSwap X X'
  rw [trace_tensor']
  change trace W W' (𝟙 W ⊗≫ W ◁ (ε_ X X')† ⊗≫ k ▷ X ⊗≫ W ◁ ((ε_ X X')†)† ⊗≫ 𝟙 W) = _
  rw [DaggerCategory.dagger_dagger]

end DaggerMonoidal

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

section Cyclic

variable {X Y : C} (X' Y' : C) [ExactPairing X X'] [ExactPairing Y Y']

omit [Linear ℂ C] [DaggerCategory C] [IsUnitaryFusionCategory C] in
/-- Transposition is additive in the morphism, so it preserves subtraction. -/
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

/-- The trace of standard pairings is cyclic. `module: spherical-trace.cyclic` -/
theorem trace_comp_comm (f : X ⟶ Y) (g : Y ⟶ X) :
    trace Y Y' (g ≫ f) = trace X X' (f ≫ g) :=
  trace_comp_eq_of_transpose_eq (by rw [dagger_transpose, DaggerCategory.dagger_dagger])

/-- The second transpose identity of input (S), `(fᵛ ⊗ 1) R_Y = (1 ⊗ f) R_X`. -/
@[reassoc]
theorem dagger_evaluation_comp_transpose (f : X ⟶ Y) :
    (ε_ Y Y')† ≫ transpose X' Y' f ▷ Y = (ε_ X X')† ≫ X' ◁ f := by
  have h := congrArg DaggerCategory.dagger (transpose_comp_evaluation Y' X' f†)
  simpa [← dagger_transpose] using h

/-- The two identities of the transpose, `R_Y† (1 ⊗ f) = R_X† (fᵛ ⊗ 1)` and
`(fᵛ ⊗ 1) R_Y = (1 ⊗ f) R_X`. The first holds for any pairings, see `transpose_comp_evaluation`.
`module: spherical-trace.transpose` -/
theorem transpose_identities (f : X ⟶ Y) :
    Y' ◁ f ≫ ε_ Y Y' = transpose X' Y' f ▷ X ≫ ε_ X X' ∧
      (ε_ Y Y')† ≫ transpose X' Y' f ▷ Y = (ε_ X X')† ≫ X' ◁ f :=
  ⟨(transpose_comp_evaluation X' Y' f).symm, dagger_evaluation_comp_transpose f⟩

end Cyclic

/-- The trace form of any pairing is positive definite. `module: spherical-trace.positive` -/
theorem traceForm_pos {X Y : C} (X' : C) [ExactPairing X X'] (f : X ⟶ Y) :
    0 ≤ traceForm X' f f ∧ (traceForm X' f f = 0 ↔ f = 0) :=
  ⟨traceForm_self_nonneg X' f, traceForm_self_eq_zero_iff X'⟩

end ExactPairing

end CategoryTheory
