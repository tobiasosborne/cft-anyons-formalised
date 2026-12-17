/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BendMap
public import CftAnyons.Defs.UnitaryCentre
public import CftAnyons.Results.Fusion.SphericalTrace

/-!
# The bend map is unitary, covariant and compatible with tensor products

Module `bend-unitary`. Let `z = (a, e)` be an object of the centre with unitary half-braiding. The
bend map `L_X : Hom(a, X ⊗ V) → Hom(a, V ⊗ X)` is the composite of three steps: bend `X` down on the
left, move it past `a` by `e`, let it rise on the right. Each step preserves the trace form if the
space in the middle carries the trace of the nested pairing.

## Main results

* `CategoryTheory.Center.bend_unitary`: the bend map is bijective and preserves the trace form.
* `CategoryTheory.Center.bend_comp_tensorHom`: it is covariant under endomorphisms of `X` and `V`.
* `CategoryTheory.Center.bend_centre_comp`: it commutes with endomorphisms of `z` in the centre.
* `CategoryTheory.Center.bend_bend`: bending `X` and then `Y` is bending `X ⊗ Y`.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

section Isometry

/-- The trace form does not change if both morphisms are composed with a unitary. -/
theorem traceForm_comp_hom {X Y Z : C} (X' : C) [ExactPairing X X'] {i : Y ≅ Z} (hi : i.IsUnitary)
    (f g : X ⟶ Y) : traceForm X' (f ≫ i.hom) (g ≫ i.hom) = traceForm X' f g := by
  simp [traceForm, hi.dagger_hom]

/-- The first step of the bend map preserves the trace, for any pairings. -/
private theorem trace_bendLeft {a X V : C} (a' X' : C) [ExactPairing a a'] [ExactPairing X X']
    (f g : a ⟶ X ⊗ V) :
    letI := daggerSwap X X'
    trace (X' ⊗ a) (a' ⊗ X) (bendLeft X' g ≫ (bendLeft X' f)†) = trace a a' (g ≫ f†) := by
  let := daggerSwap X X'
  rw [trace_tensor]
  congr 1
  change 𝟙 a ⊗≫ ((η_ X X')†)† ▷ a ⊗≫ X ◁ (bendLeft X' g ≫ (bendLeft X' f)†) ⊗≫
    (η_ X X')† ▷ a ⊗≫ 𝟙 a = _
  have hf := congrArg DaggerCategory.dagger (coevaluation_bendLeft X' f)
  simp only [monoidalComp, DaggerCategory.dagger_comp, DaggerMonoidal.dagger_whiskerLeft,
    DaggerMonoidal.dagger_whiskerRight] at hf
  conv_rhs => rw [← coevaluation_bendLeft X' g, ← hf]
  simp [monoidalComp]

/-- The last step of the bend map preserves the trace, for any pairing of `a`. -/
private theorem trace_bendRight {a X V : C} (a' X' : C) [ExactPairing a a'] [ExactPairing X X']
    [IsStandard X X'] (p q : a ⊗ X' ⟶ V) :
    letI := daggerSwap X X'
    trace a a' ((𝟙 a ⊗≫ a ◁ (ε_ X X')† ⊗≫ q ▷ X) ≫ (𝟙 a ⊗≫ a ◁ (ε_ X X')† ⊗≫ p ▷ X)†) =
      trace (a ⊗ X') (X ⊗ a') (q ≫ p†) := by
  let := daggerSwap X X'
  rw [trace_tensor_dual]
  congr 1
  simp [monoidalComp]

/-- The bend map `L_X` is unitary: it is bijective and preserves the trace form.
`module: bend-unitary.unitary` -/
theorem bend_unitary (z : Center C) (hz : z.2.IsUnitary) (a' X X' V : C) [ExactPairing z.1 a']
    [IsStandard z.1 a'] [ExactPairing X X'] [IsStandard X X'] :
    Function.Bijective (bend ℂ z X X' V) ∧
      ∀ f g, traceForm a' (bend ℂ z X X' V f) (bend ℂ z X X' V g) = traceForm a' f g := by
  refine ⟨(bendEquiv z X X' V).bijective, fun f g ↦ congrArg unitScalar ?_⟩
  let := daggerSwap X X'
  have := isStandard_daggerSwap X X'
  calc
    _ = trace (z.1 ⊗ X') (X ⊗ a')
          (((z.2.β X').hom ≫ bendLeft X' g) ≫ ((z.2.β X').hom ≫ bendLeft X' f)†) :=
      trace_bendRight a' X' _ _
    _ = trace (z.1 ⊗ X') (X ⊗ a')
          ((z.2.β X').hom ≫ (bendLeft X' g ≫ (bendLeft X' f)†) ≫ (z.2.β X').inv) := by
      rw [DaggerCategory.dagger_comp, (hz X').dagger_hom]; simp only [Category.assoc]
    _ = trace (X' ⊗ z.1) (a' ⊗ X) (bendLeft X' g ≫ (bendLeft X' f)†) := by
      simpa using trace_comp_comm (X' := a' ⊗ X) (Y' := X ⊗ a') (z.2.β X').inv
        ((z.2.β X').hom ≫ bendLeft X' g ≫ (bendLeft X' f)†)
    _ = _ := trace_bendLeft a' X' f g

end Isometry

/-- The bend map is covariant: `L_X ((S ⊗ T) f) = (T ⊗ S) L_X f`.
`module: bend-unitary.covariance` -/
theorem bend_comp_tensorHom (z : Center C) (_hz : z.2.IsUnitary) (X X' V : C) [ExactPairing X X']
    [IsStandard X X'] (f : z.1 ⟶ X ⊗ V) (S : X ⟶ X) (T : V ⟶ V) :
    bend ℂ z X X' V (f ≫ (S ⊗ₘ T)) = bend ℂ z X X' V f ≫ (T ⊗ₘ S) := by
  have hS : bendLeft X' (f ≫ S ▷ V) = transpose X' X' S ▷ z.1 ≫ bendLeft X' f := by
    calc
      _ = X' ◁ f ⊗≫ (X' ◁ S ≫ ε_ X X') ▷ V ⊗≫ 𝟙 V := by rw [bendLeft]; monoidal
      _ = (X' ◁ f ≫ transpose X' X' S ▷ (X ⊗ V)) ⊗≫ ε_ X X' ▷ V ⊗≫ 𝟙 V := by
        rw [← transpose_comp_evaluation X' X']; monoidal
      _ = _ := by rw [whisker_exchange, bendLeft]; monoidal
  have key : bend ℂ z X X' V (f ≫ S ▷ V) = bend ℂ z X X' V f ≫ V ◁ S := by
    calc
      _ = 𝟙 z.1 ⊗≫ z.1 ◁ ((ε_ X X')† ≫ transpose X' X' S ▷ X) ⊗≫
            ((z.2.β X').hom ≫ bendLeft X' f) ▷ X := by
        change 𝟙 z.1 ⊗≫ z.1 ◁ (ε_ X X')† ⊗≫ ((z.2.β X').hom ≫ bendLeft X' (f ≫ S ▷ V)) ▷ X = _
        rw [hS, ← HalfBraiding.naturality_assoc]; monoidal
      _ = 𝟙 z.1 ⊗≫ z.1 ◁ (ε_ X X')† ⊗≫
            ((z.1 ⊗ X') ◁ S ≫ ((z.2.β X').hom ≫ bendLeft X' f) ▷ X) := by
        rw [dagger_evaluation_comp_transpose]; monoidal
      _ = (𝟙 z.1 ⊗≫ z.1 ◁ (ε_ X X')† ⊗≫ ((z.2.β X').hom ≫ bendLeft X' f) ▷ X) ≫ V ◁ S := by
        rw [whisker_exchange]; monoidal
  rw [tensorHom_def, ← Category.assoc, bend_comp_whiskerLeft, key, tensorHom_def', Category.assoc]

/-- The bend map commutes with endomorphisms of `z` in the centre. `module: bend-unitary.source` -/
theorem bend_centre_comp (z : Center C) (_hz : z.2.IsUnitary) (X X' V : C) [ExactPairing X X']
    [IsStandard X X'] (f : z.1 ⟶ X ⊗ V) (h : z ⟶ z) :
    bend ℂ z X X' V (h.f ≫ f) = h.f ≫ bend ℂ z X X' V f := by
  calc
    _ = 𝟙 z.1 ⊗≫ z.1 ◁ (ε_ X X')† ⊗≫ ((z.2.β X').hom ≫ X' ◁ h.f ≫ bendLeft X' f) ▷ X := by
      rw [← bendLeft_comp]; rfl
    _ = 𝟙 z.1 ⊗≫ (z.1 ◁ (ε_ X X')† ≫ h.f ▷ (X' ⊗ X)) ⊗≫
          ((z.2.β X').hom ≫ bendLeft X' f) ▷ X := by
      rw [← Hom.comm_assoc]; monoidal
    _ = h.f ≫ (𝟙 z.1 ⊗≫ z.1 ◁ (ε_ X X')† ⊗≫ ((z.2.β X').hom ≫ bendLeft X' f) ▷ X) := by
      rw [whisker_exchange]; monoidal

/-- Bending `X` and then `Y` is bending `X ⊗ Y` with the nested dual. `module: bend-unitary.compose`
-/
theorem bend_bend (z : Center C) (_hz : z.2.IsUnitary) (X X' Y Y' V : C) [ExactPairing X X']
    [IsStandard X X'] [ExactPairing Y Y'] [IsStandard Y Y'] (f : z.1 ⟶ X ⊗ Y ⊗ V) :
    bend ℂ z Y Y' (V ⊗ X) (bend ℂ z X X' (Y ⊗ V) f ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).hom =
      bend ℂ z (X ⊗ Y) (Y' ⊗ X') V (f ≫ (α_ _ _ _).inv) := by
  symm
  calc
    _ = 𝟙 z.1 ⊗≫ z.1 ◁ (ε_ Y Y')† ⊗≫
          ((z.1 ⊗ Y') ◁ (ε_ X X')† ≫ (z.2.β Y').hom ▷ (X' ⊗ X)) ▷ Y ⊗≫
          Y' ◁ (z.2.β X').hom ▷ X ▷ Y ⊗≫ Y' ◁ X' ◁ f ▷ X ▷ Y ⊗≫
          Y' ◁ ε_ X X' ▷ Y ▷ V ▷ X ▷ Y ⊗≫ ε_ Y Y' ▷ V ▷ X ▷ Y ⊗≫ 𝟙 _ := by
      rw [bend_apply, HalfBraiding.monoidal, tensor_evaluation_eq]
      simp only [DaggerCategory.dagger_comp, DaggerMonoidal.dagger_whiskerLeft,
        DaggerMonoidal.dagger_whiskerRight, DaggerCategory.dagger_associator_inv,
        DaggerCategory.dagger_associator_hom, DaggerCategory.dagger_leftUnitor_hom]
      monoidal
    _ = _ := by
      rw [whisker_exchange, bend_apply, bend_apply]
      monoidal

end CategoryTheory.Center
