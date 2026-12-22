/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.NeutralRing

/-! # The stage algebra of a lattice tower

The algebra of natural families under a name that does not unfold. The tower structures are too slow
on the algebra itself. Every rule crosses over through `stageEquiv`. -/

@[expose] public section

noncomputable section

universe v u

open CategoryTheory MonoidalCategory ExactPairing
open scoped CategoryTheory.DaggerCategory

namespace CategoryTheory.Center

/-- The stage algebra: the algebra of natural families under a name that does not unfold.
`db: stage-algebra` -/
@[irreducible] def StageAlgebra (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y : C) (M : ℕ) : Type _ := naturalFamilyAlgebra C Y M

unseal StageAlgebra in
/-- The stage algebra is a unital C⋆-algebra, with the structure of the algebra of natural families.
`db: stage-algebra` -/
instance instCStarAlgebraStageAlgebra {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y : C) (M : ℕ) : CStarAlgebra (StageAlgebra C Y M) :=
  inferInstanceAs (CStarAlgebra (naturalFamilyAlgebra C Y M))

unseal StageAlgebra in
/-- The identity, as a star isomorphism from the stage algebra to the algebra of natural
families. `db: stage-algebra-equivalence` -/
@[irreducible] def stageEquiv {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y : C) (M : ℕ) : StageAlgebra C Y M ≃⋆ₐ[ℂ] naturalFamilyAlgebra C Y M :=
  StarAlgEquiv.refl ℂ _

/-- The projection of the stage algebra to the operators on the neutral ring space.
`db: stage-projection` -/
@[irreducible] def stageProjection {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y : C) (M : ℕ) : StageAlgebra C Y M →⋆ₐ[ℂ] (NeutralRing C Y M →L[ℂ] NeutralRing C Y M) :=
  (neutralProjection Y M).comp (StarAlgHom.ofClass (stageEquiv Y M))

/-- The arc subalgebra of a run of cells inside the stage algebra.
`db: stage-arc-subalgebra` -/
def stageArc {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {m n M : ℕ} [NeZero M]
    (h : m + n = M) (j : ZMod M) : StarSubalgebra ℂ (StageAlgebra C Y M) :=
  (arcSubalgebra Y Y' h j).comap (StarAlgHom.ofClass (stageEquiv Y M))

end CategoryTheory.Center
