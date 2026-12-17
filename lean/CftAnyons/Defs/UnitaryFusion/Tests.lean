/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BendMap
public import CftAnyons.Defs.UnitaryCentre
public import CftAnyons.Defs.UnitaryFusion.Trace

/-!
# Tests of the definition of a unitary fusion category

Consequences that the definition must have and the paths between instances. No module depends on
this file.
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

/-! ### Test (c): the trace form

It is positive definite for every pairing. The other parts of input (S) of the annulus need standard
pairings and are the modules `spherical-trace` and `standard-duals-exist`. -/

open scoped ComplexOrder in
example {X Y : C} (X' : C) [ExactPairing X X'] (f : X ⟶ Y) : 0 ≤ ExactPairing.traceForm X' f f ∧
    (ExactPairing.traceForm X' f f = 0 ↔ f = 0) :=
  ⟨ExactPairing.traceForm_self_nonneg X' f, ExactPairing.traceForm_self_eq_zero_iff X'⟩

/-! ### Test (d): the bend map

It is linear. Its other properties are the modules `bend-unitary` and `bend-full-turn`. -/

section Bend

open Center

example (z : Center C) (X X' V : C) [ExactPairing X X'] (c : ℂ) (f g : z.1 ⟶ X ⊗ V) :
    bend ℂ z X X' V (c • f + g) = c • bend ℂ z X X' V f + bend ℂ z X X' V g := by
  rw [map_add, map_smul]

end Bend

end UnitaryFusionTests

end CategoryTheory
