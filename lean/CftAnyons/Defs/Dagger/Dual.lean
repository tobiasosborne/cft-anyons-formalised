/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.Dagger.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Duals in a dagger monoidal category

A solution of the conjugate equations for `X` with conjugate `X'` consists of `R : 𝟙_ C ⟶ X' ⊗ X`
and `R' : 𝟙_ C ⟶ X ⊗ X'`. In a dagger monoidal category this is the same as Mathlib's
`ExactPairing X X'`, with
```
R = (ε_ X X')†,    R† = ε_ X X',    R' = η_ X X'.
```
So the pairing is the data, no new structure is introduced, and being a standard solution is a
property of it. The nested solution for a tensor product is Mathlib's instance `ExactPairing.tensor`.
There `X ⊗ Y` has the conjugate `Y' ⊗ X'`.

The conjugate is an explicit argument everywhere. Neither `HasRightDual` nor `RigidCategory` is used as
an instance, so a chosen dual of `X ⊗ Y` cannot compete with the nested one. If a choice of duals is
given by `RightRigidCategory C`, everything here applies with `X' = Xᘁ`.

## Main definitions

* `CategoryTheory.ExactPairing.transpose`: the transpose `Y' ⟶ X'` of `f : X ⟶ Y`.
* `CategoryTheory.ExactPairing.daggerSwap`: the pairing of `X'` with `X` given by the adjoints.
* `CategoryTheory.ExactPairing.trace`: `R† ∘ (1 ⊗ f) ∘ R`, an endomorphism of the unit.
* `CategoryTheory.ExactPairing.IsStandard`: the left and the right trace agree on `X ⟶ X`.

## Main results

* `CategoryTheory.ExactPairing.isStandard_tensor`: nested standard pairings are standard.
* `CategoryTheory.ExactPairing.trace_tensor`: the trace of the nested pairing is an iterated trace.

## References

* [D. Penneys, *Unitary dual functors for unitary multitensor categories*][arXiv:1808.00323],
  Def. 3.21 for `IsStandard`, called a balanced dual there.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory
open scoped DaggerCategory

namespace ExactPairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Transpose

variable {X Y Z : C} (X' Y' : C) [ExactPairing X X'] [ExactPairing Y Y']

/-- The transpose of `f : X ⟶ Y` with respect to given duals `X'` and `Y'`. This is Mathlib's
`CategoryTheory.rightAdjointMate` for these duals. `db: transpose` -/
def transpose (f : X ⟶ Y) : Y' ⟶ X' :=
  letI : HasRightDual X := ⟨X'⟩
  letI : HasRightDual Y := ⟨Y'⟩
  fᘁ

@[reassoc]
theorem transpose_comp_evaluation (f : X ⟶ Y) :
    transpose X' Y' f ▷ X ≫ ε_ X X' = Y' ◁ f ≫ ε_ Y Y' :=
  letI : HasRightDual X := ⟨X'⟩
  letI : HasRightDual Y := ⟨Y'⟩
  rightAdjointMate_comp_evaluation f

@[reassoc]
theorem coevaluation_comp_transpose (f : X ⟶ Y) :
    η_ Y Y' ≫ Y ◁ transpose X' Y' f = η_ X X' ≫ f ▷ X' :=
  letI : HasRightDual X := ⟨X'⟩
  letI : HasRightDual Y := ⟨Y'⟩
  coevaluation_comp_rightAdjointMate f

variable {X' Y'} in
theorem whiskerRight_comp_evaluation_injective :
    Function.Injective fun k : Z ⟶ X' ↦ k ▷ X ≫ ε_ X X' := by
  have key (k : Z ⟶ X') : k = 𝟙 _ ⊗≫ Z ◁ η_ X X' ⊗≫ (k ▷ X ≫ ε_ X X') ▷ X' ⊗≫ 𝟙 _ := by
    symm
    calc
      _ = 𝟙 _ ⊗≫ (Z ◁ η_ X X' ≫ k ▷ (X ⊗ X')) ⊗≫ ε_ X X' ▷ X' ⊗≫ 𝟙 _ := by monoidal
      _ = k ⊗≫ (X' ◁ η_ X X' ⊗≫ ε_ X X' ▷ X') ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
      _ = _ := by rw [coevaluation_evaluation'']; monoidal
  intro k l h
  rw [key k, key l]
  exact congrArg (fun m ↦ 𝟙 _ ⊗≫ Z ◁ η_ X X' ⊗≫ m ▷ X' ⊗≫ 𝟙 _) h

theorem transpose_surjective : Function.Surjective (transpose X' Y' : (X ⟶ Y) → _) := by
  intro k
  refine ⟨𝟙 _ ⊗≫ η_ Y Y' ▷ X ⊗≫ Y ◁ (k ▷ X ≫ ε_ X X') ⊗≫ 𝟙 _,
    whiskerRight_comp_evaluation_injective (X := X) ?_⟩
  simp only [transpose_comp_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ Y' ◁ η_ Y Y' ▷ X ⊗≫
          ((Y' ⊗ Y) ◁ (k ▷ X ≫ ε_ X X') ≫ ε_ Y Y' ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (Y' ◁ η_ Y Y' ⊗≫ ε_ Y Y' ▷ Y') ▷ X ⊗≫ k ▷ X ≫ ε_ X X' := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [coevaluation_evaluation'']; monoidal

end Transpose

section Tensor

variable {X X' Y Y' : C} [ExactPairing X X'] [ExactPairing Y Y']

theorem tensor_evaluation_eq :
    ε_ (X ⊗ Y) (Y' ⊗ X') =
      (α_ _ _ _).hom ≫ Y' ◁ ((α_ _ _ _).inv ≫ ε_ X X' ▷ Y ≫ (λ_ Y).hom) ≫ ε_ Y Y' := by
  rw [tensor_evaluation]; monoidal

theorem tensor_coevaluation_eq :
    η_ (X ⊗ Y) (Y' ⊗ X') =
      η_ X X' ≫ X ◁ ((λ_ X').inv ≫ η_ Y Y' ▷ X' ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv := by
  rw [tensor_coevaluation]; monoidal

end Tensor

variable [DaggerCategory C]

section Defs

variable (X X' : C) [ExactPairing X X']

/-- The pairing of `X'` with `X` whose coevaluation and evaluation are the adjoints of the evaluation
and coevaluation of the given pairing. This is the choice `R_{X'} = R'_X` and `R'_{X'} = R_X`.

It is not an instance: applied twice it returns the given pairing only up to a propositional equality.
`db: adjoint-pairing` -/
@[implicit_reducible]
def daggerSwap [DaggerMonoidal C] : ExactPairing X' X where
  coevaluation' := (ε_ X X')†
  evaluation' := (η_ X X')†
  coevaluation_evaluation' := by
    have h := congrArg DaggerCategory.dagger (evaluation_coevaluation X X')
    simpa [-evaluation_coevaluation] using h
  evaluation_coevaluation' := by
    have h := congrArg DaggerCategory.dagger (coevaluation_evaluation X X')
    simpa [-coevaluation_evaluation] using h

/-- The trace `R† ∘ (1 ⊗ f) ∘ R` of an endomorphism `f` of `X`, where `R = (ε_ X X')†`. It is an
endomorphism of the unit object. `db: categorical-trace` -/
def trace (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  (ε_ X X')† ≫ X' ◁ f ≫ ε_ X X'

/-- A pairing is a standard solution of the conjugate equations if the trace
`R† ∘ (1 ⊗ f) ∘ R` equals the trace `R'† ∘ (f ⊗ 1) ∘ R'` on the other side, for every endomorphism `f`
of `X`. `db: standard-solution` -/
class IsStandard : Prop where
  trace_eq (f : X ⟶ X) : trace X X' f = η_ X X' ≫ f ▷ X' ≫ (η_ X X')†

variable (C) in
/-- Every object has a standard solution of the conjugate equations. For unitary fusion categories this
is a literature result, [Penneys, Prop. 3.24]. It enters a theorem as an explicit hypothesis.
`db: standard-duals` -/
def HasStandardDuals : Prop :=
  ∀ X : C, ∃ (X' : C) (_ : ExactPairing X X'), IsStandard X X'

end Defs

variable [DaggerMonoidal C]

/-- The unit object is its own standard dual. -/
instance isStandard_tensorUnit : IsStandard (𝟙_ C) (𝟙_ C) where
  trace_eq f := by
    change ((ρ_ (𝟙_ C)).hom)† ≫ 𝟙_ C ◁ f ≫ (ρ_ (𝟙_ C)).hom =
      (ρ_ (𝟙_ C)).inv ≫ f ▷ 𝟙_ C ≫ ((ρ_ (𝟙_ C)).inv)†
    simp [unitors_equal, unitors_inv_equal]

/-- A standard pairing of `X` with `X'` gives a standard pairing of `X'` with `X`. -/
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

/-- The trace for the nested pairing of `X ⊗ Y` is the trace over `Y` of the partial trace over `X`. -/
theorem trace_tensor (h : X ⊗ Y ⟶ X ⊗ Y) :
    trace (X ⊗ Y) (Y' ⊗ X') h =
      trace Y Y' (𝟙 Y ⊗≫ (ε_ X X')† ▷ Y ⊗≫ X' ◁ h ⊗≫ ε_ X X' ▷ Y ⊗≫ 𝟙 Y) := by
  simp only [trace, tensor_evaluation_eq, DaggerCategory.dagger_comp,
    DaggerMonoidal.dagger_whiskerLeft, DaggerMonoidal.dagger_whiskerRight,
    DaggerCategory.dagger_associator_inv, DaggerCategory.dagger_associator_hom,
    DaggerCategory.dagger_leftUnitor_hom]
  monoidal

/-- If the pairings of `X` and `Y` are standard, then so is the trace over the nested pairing of
`X ⊗ Y`, taken first over `Y` on the right. -/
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

/-- The nested pairing of two standard pairings is standard. -/
instance isStandard_tensor [IsStandard X X'] [IsStandard Y Y'] :
    IsStandard (X ⊗ Y) (Y' ⊗ X') where
  trace_eq h := by
    rw [trace_tensor', IsStandard.trace_eq, tensor_coevaluation_eq]
    simp only [DaggerCategory.dagger_comp, DaggerMonoidal.dagger_whiskerLeft,
      DaggerMonoidal.dagger_whiskerRight, DaggerCategory.dagger_associator_inv,
      DaggerCategory.dagger_associator_hom, DaggerCategory.dagger_leftUnitor_inv]
    monoidal

/-- The trace for the nested pairing of `W ⊗ X'` with `X ⊗ W'` is the trace over `W` of the partial
trace over `X'` on the right. -/
theorem trace_tensor_dual {W W' : C} [ExactPairing W W'] [IsStandard X X'] (k : W ⊗ X' ⟶ W ⊗ X') :
    letI := daggerSwap X X'
    trace (W ⊗ X') (X ⊗ W') k =
      trace W W' (𝟙 W ⊗≫ W ◁ (ε_ X X')† ⊗≫ k ▷ X ⊗≫ W ◁ ε_ X X' ⊗≫ 𝟙 W) := by
  let := daggerSwap X X'
  have := isStandard_daggerSwap X X'
  rw [trace_tensor']
  change trace W W' (𝟙 W ⊗≫ W ◁ (ε_ X X')† ⊗≫ k ▷ X ⊗≫ W ◁ ((ε_ X X')†)† ⊗≫ 𝟙 W) = _
  rw [DaggerCategory.dagger_dagger]

end ExactPairing

end CategoryTheory
