/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.StageAlgebra

/-! # The projection of the natural families to the component at a puncture

The block of a natural family at one puncture, on the algebra of natural families and on the stage
algebra. For the unit puncture these are `neutralProjection` and `stageProjection`. -/

@[expose] public section

noncomputable section

universe v u

open CategoryTheory MonoidalCategory ExactPairing

namespace CategoryTheory.Center

/-- The projection to the component at the puncture `p`: the block of a natural family at `p`.
`db: puncture-projection` -/
def punctureProjection {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (p : Puncture C) (Y : C) (n : ℕ) : naturalFamilyAlgebra C Y n →⋆ₐ[ℂ]
    (RingSpace p.obj.obj p.dual Y n →L[ℂ] RingSpace p.obj.obj p.dual Y n) where
  toFun T := block (T : PunctureSum C Y n →L[ℂ] _) p p
  map_one' := block_one (Y := Y) (n := n) p
  map_mul' S T := by
    change block ((S : PunctureSum C Y n →L[ℂ] _) * (T : PunctureSum C Y n →L[ℂ] _)) p p = _
    exact block_mul _ _ p p T.property.1.1
  map_zero' := block_zero (Y := Y) (n := n) p p
  map_add' S T := by
    change block ((S : PunctureSum C Y n →L[ℂ] _) + (T : PunctureSum C Y n →L[ℂ] _)) p p = _
    rw [block_add]
  commutes' c := by
    change block (algebraMap ℂ (PunctureSum C Y n →L[ℂ] _) c) p p = _
    simp only [Algebra.algebraMap_eq_smul_one, block_smul, block_one]
  map_star' T := by
    change block (star (T : PunctureSum C Y n →L[ℂ] _)) p p =
      (block (T : PunctureSum C Y n →L[ℂ] _) p p).adjoint
    rw [block_star]

/-- The projection of the stage algebra to the operators on the ring space at the puncture `p`. The
stage algebra does not depend on `p`. `db: stage-puncture-projection` -/
@[irreducible] def stagePunctureProjection {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (p : Puncture C) (Y : C) (M : ℕ) : StageAlgebra C Y M →⋆ₐ[ℂ]
    (RingSpace p.obj.obj p.dual Y M →L[ℂ] RingSpace p.obj.obj p.dual Y M) :=
  (punctureProjection p Y M).comp (StarAlgHom.ofClass (stageEquiv Y M))

end CategoryTheory.Center
