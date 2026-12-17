/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BendMap
public import CftAnyons.Defs.UnitaryCentre
public import CftAnyons.Defs.UnitaryFusion.Trace

/-!
# Tests of the definition of a unitary fusion category

Consequences that the definition must have, the paths between instances, and the form in which the
first categorical modules can be stated. No module depends on this file.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory Limits
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

namespace UnitaryFusionTests

/-! ### Instances: one path to every parent -/

section Instances

variable (X : C)

example : (StarRing.toStarMul.toInvolutiveStar.toStar : Star (End X)) =
    (inferInstance : Star (End X)) := rfl
example : (StarMul.toInvolutiveStar.toStar : Star (End X)) =
    (inferInstance : Star (End X)) := rfl
example : (Algebra.toModule : Module ℂ (End X)) = (inferInstance : Module ℂ (End X)) := rfl
example : (Semiring.toMonoidWithZero.toMonoid : Monoid (End X)) = End.monoid := rfl
example : (Ring.toSemiring : Semiring (End X)) = (inferInstance : Semiring (End X)) := rfl
example : StarModule ℂ (End X) := inferInstance
example (X' : C) [ExactPairing X X'] (Y Y' : C) [ExactPairing Y Y'] :
    (inferInstance : ExactPairing (X ⊗ Y) (Y' ⊗ X')) = ExactPairing.tensor := rfl
/-- A chosen dual feeds the same classes. -/
example [RightRigidCategory C] : ExactPairing X Xᘁ := inferInstance

end Instances

/-! ### Instances on the unitary centre

The unitary centre is a braided `ℂ`-linear dagger category. Its structure is that of `C` on the
underlying morphisms `f.hom.f`, by definition. -/

section UnitaryCentre

variable (z w : (Center.isUnitary C).FullSubcategory) (f g : z ⟶ w) (c : ℂ)

noncomputable example : BraidedCategory (Center.isUnitary C).FullSubcategory := inferInstance
example : DaggerMonoidal (Center.isUnitary C).FullSubcategory := inferInstance
example : DaggerPreadditive (Center.isUnitary C).FullSubcategory := inferInstance
example : DaggerLinear ℂ (Center.isUnitary C).FullSubcategory := inferInstance
example : MonoidalPreadditive (Center.isUnitary C).FullSubcategory := inferInstance
example : MonoidalLinear ℂ (Center.isUnitary C).FullSubcategory := inferInstance

example : (f†).hom.f = (f.hom.f)† := rfl
example : (f + g).hom.f = f.hom.f + g.hom.f := rfl
example : (-f).hom.f = -f.hom.f := rfl
example : (f - g).hom.f = f.hom.f - g.hom.f := rfl
example : (0 : z ⟶ w).hom.f = 0 := rfl
example : (c • f).hom.f = c • f.hom.f := rfl
example (n : ℕ) : (n • f).hom.f = n • f.hom.f := rfl
example (n : ℤ) : (n • f).hom.f = n • f.hom.f := rfl

example : (inferInstance : Preadditive (Center.isUnitary C).FullSubcategory) =
    Preadditive.fullSubcategory (Center.isUnitary C) := rfl
example : (inferInstance : Linear ℂ (Center.isUnitary C).FullSubcategory) =
    Linear.fullSubcategory (Center.isUnitary C) := rfl
/-- The multiples from the additive group agree with those defined through `C`. -/
example (n : ℕ) (f : z.obj ⟶ w.obj) : NSMul.nsmul n f = n • f := rfl
example (n : ℤ) (f : z.obj ⟶ w.obj) : ZSMul.zsmul n f = n • f := rfl
example : (Algebra.toModule : Module ℂ (End z)) = (inferInstance : Module ℂ (End z)) := rfl
example : (StarRing.toStarMul.toInvolutiveStar.toStar : Star (End z)) =
    (inferInstance : Star (End z)) := rfl
example : StarModule ℂ (End z) := inferInstance

end UnitaryCentre

/-! ### Test (a): Schur's lemma -/

theorem finrank_hom_of_iso {X Y : C} [Simple X] [Simple Y] (i : X ≅ Y) :
    Module.finrank ℂ (X ⟶ Y) = 1 :=
  (finrank_hom_simple_simple_eq_one_iff ℂ X Y).2 ⟨i⟩

theorem finrank_hom_of_not_iso {X Y : C} [Simple X] [Simple Y] (h : IsEmpty (X ≅ Y)) :
    Module.finrank ℂ (X ⟶ Y) = 0 :=
  (finrank_hom_simple_simple_eq_zero_iff ℂ X Y).2 h

theorem hom_eq_zero_of_not_iso {X Y : C} [Simple X] [Simple Y] (h : IsEmpty (X ≅ Y))
    (f : X ⟶ Y) : f = 0 :=
  have := Module.finrank_zero_iff.1 (finrank_hom_of_not_iso h)
  Subsingleton.elim f 0

/-! ### Test (b): the star algebra of endomorphisms -/

example (X : C) (a : End X) (h : star a * a = 0) : a = 0 := End.star_mul_self_eq_zero_iff.1 h

example (X : C) : FiniteDimensional ℂ (End X) :=
  Module.Finite.equiv (End.linearEquiv (R := ℂ)).symm

/-- The star algebra of endomorphisms of a simple object is `ℂ`. -/
noncomputable example (X : C) [Simple X] : End X ≃⋆ₐ[ℂ] ℂ :=
  StarAlgEquiv.ofAlgEquiv (endAlgEquivOfSimple ℂ X) fun a ↦ by
    obtain ⟨c, rfl⟩ := (algebraMap_end_bijective_of_simple ℂ X).2 a
    rw [← algebraMap_star_comm, AlgEquiv.commutes, AlgEquiv.commutes]
    rfl

/-! ### Input (S) of the annulus

Every part of (S) except the existence of standard duals is a theorem about given standard pairings.
The existence is `HasStandardDuals C`, which a module is to prove. -/

section InputS

open ExactPairing

variable {X X' Y Y' W W' : C} [ExactPairing X X'] [ExactPairing Y Y'] [ExactPairing W W']
  [IsStandard X X'] [IsStandard Y Y'] [IsStandard W W']

/-- (T) -/
example (f : X ⟶ Y) : Y' ◁ f ≫ ε_ Y Y' = transpose X' Y' f ▷ X ≫ ε_ X X' ∧
    (ε_ Y Y')† ≫ transpose X' Y' f ▷ Y = (ε_ X X')† ≫ X' ◁ f :=
  ⟨(transpose_comp_evaluation X' Y' f).symm, dagger_evaluation_comp_transpose f⟩

/-- The trace is cyclic, positive and faithful. -/
example (f : X ⟶ Y) (g : Y ⟶ X) : trace Y Y' (g ≫ f) = trace X X' (f ≫ g) := trace_comp_comm f g

open scoped ComplexOrder in
example (f : X ⟶ Y) : 0 ≤ traceForm X' f f ∧ (traceForm X' f f = 0 ↔ f = 0) :=
  ⟨traceForm_self_nonneg X' f, traceForm_self_eq_zero_iff X'⟩

/-- (P), first identity -/
example (h : X ⊗ Y ⟶ X ⊗ Y) : trace (X ⊗ Y) (Y' ⊗ X') h =
    trace Y Y' (𝟙 Y ⊗≫ (ε_ X X')† ▷ Y ⊗≫ X' ◁ h ⊗≫ ε_ X X' ▷ Y ⊗≫ 𝟙 Y) := trace_tensor h

/-- (P), second identity -/
example (k : W ⊗ X' ⟶ W ⊗ X') : letI := daggerSwap X X'
    trace (W ⊗ X') (X ⊗ W') k =
      trace W W' (𝟙 W ⊗≫ W ◁ (ε_ X X')† ⊗≫ k ▷ X ⊗≫ W ◁ ε_ X X' ⊗≫ 𝟙 W) := trace_tensor_dual k

end InputS

/-! ### Test (d): the bend map, and the statement of module A1 -/

section Bend

open ExactPairing Center

example (z : Center C) (X X' V : C) [ExactPairing X X'] (c : ℂ) (f g : z.1 ⟶ X ⊗ V) :
    bend ℂ z X X' V (c • f + g) = c • bend ℂ z X X' V f + bend ℂ z X X' V g := by
  rw [map_add, map_smul]

/-- A1 (1): the bend map is unitary for the trace form. -/
example : Prop :=
  ∀ (z : Center C), z.2.IsUnitary → ∀ (a' X X' V : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
    [ExactPairing X X'] [IsStandard X X'],
    Function.Bijective (bend ℂ z X X' V) ∧
    ∀ f g, traceForm a' (bend ℂ z X X' V f) (bend ℂ z X X' V g) = traceForm a' f g

/-- A1 (2): covariance, also for endomorphisms of `z` in the centre. -/
example : Prop :=
  ∀ (z : Center C), z.2.IsUnitary → ∀ (X X' V : C) [ExactPairing X X'] [IsStandard X X'],
    (∀ (f : z.1 ⟶ X ⊗ V) (S : X ⟶ X) (T : V ⟶ V),
      bend ℂ z X X' V (f ≫ (S ⊗ₘ T)) = bend ℂ z X X' V f ≫ (T ⊗ₘ S)) ∧
    ∀ (f : z.1 ⟶ X ⊗ V) (h : z ⟶ z), bend ℂ z X X' V (h.f ≫ f) = h.f ≫ bend ℂ z X X' V f

/-- A1 (3): composition, with the nested dual of `X ⊗ Y`. -/
example : Prop :=
  ∀ (z : Center C), z.2.IsUnitary → ∀ (X X' Y Y' V : C) [ExactPairing X X'] [IsStandard X X']
    [ExactPairing Y Y'] [IsStandard Y Y'] (f : z.1 ⟶ X ⊗ Y ⊗ V),
    bend ℂ z Y Y' (V ⊗ X) (bend ℂ z X X' (Y ⊗ V) f ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).hom =
      bend ℂ z (X ⊗ Y) (Y' ⊗ X') V (f ≫ (α_ _ _ _).inv)

/-- A1 (4): the full turn. For `z = (a, e)` the bend map with `V = 1` is precomposition with
`τ = (ev_a e_{a'} ⊗ 1) (1 ⊗ R_a)`, and `τ` is the left partial trace of the inverse of the braiding
`c_{z,z} = e_a`. This partial trace is the inverse twist of `z`. -/
example : Prop :=
  ∀ (z : Center C), z.2.IsUnitary → ∀ (a' X X' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
    [ExactPairing X X'] [IsStandard X X'],
    let τ : z.1 ⟶ z.1 :=
      𝟙 z.1 ⊗≫ z.1 ◁ (ε_ z.1 a')† ⊗≫ ((z.2.β a').hom ≫ ε_ z.1 a') ▷ z.1 ⊗≫ 𝟙 z.1
    (∀ f : z.1 ⟶ X, bend ℂ z X X' (𝟙_ C) (f ≫ (ρ_ X).inv) ≫ (λ_ X).hom = τ ≫ f) ∧
    τ = 𝟙 z.1 ⊗≫ (ε_ z.1 a')† ▷ z.1 ⊗≫ a' ◁ (z.2.β z.1).inv ⊗≫ ε_ z.1 a' ▷ z.1 ⊗≫ 𝟙 z.1

end Bend

end UnitaryFusionTests

end CategoryTheory
