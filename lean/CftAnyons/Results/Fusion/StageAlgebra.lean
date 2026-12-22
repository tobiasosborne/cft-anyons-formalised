/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.StageAlgebra
public import CftAnyons.Results.Fusion.BankEmbedding
public import CftAnyons.Results.Fusion.NaturalArcAlgebra
import CftAnyons.Defs.StageComparison
import Mathlib.Analysis.CStarAlgebra.Hom

/-! # Rules of the stage algebra

The neutral projection, the norm, the arc subalgebras and the star homomorphisms of the algebras of
natural families, carried over to the stage algebras. -/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons
open scoped CategoryTheory.DaggerCategory InnerProductSpace

namespace CategoryTheory.Center

/-- The projection of the stage algebra is the neutral projection of the corresponding family.
`module: stage-algebra.projection` -/
theorem stageProjection_apply {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y : C) (M : ℕ) (a : StageAlgebra C Y M) :
    stageProjection Y M a = neutralProjection Y M (stageEquiv Y M a) := by
  unfold stageProjection
  rfl

/-- The isomorphism with the algebra of natural families preserves the norm.
`module: stage-algebra.norm` -/
theorem norm_stageEquiv {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y : C) (M : ℕ) (a : StageAlgebra C Y M) : ‖stageEquiv Y M a‖ = ‖a‖ :=
  NonUnitalStarAlgHom.norm_map (stageEquiv Y M) (EquivLike.injective _) a

/-- Every operator on the neutral ring space is the projection of an element of the stage algebra.
`module: stage-algebra.surjective` -/
theorem stageProjection_surjective {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y : C) (M : ℕ) : Function.Surjective (stageProjection Y M) := by
  intro A
  obtain ⟨T, hT⟩ := neutralProjection_surjective Y M A
  refine ⟨(stageEquiv Y M).symm T, ?_⟩
  rw [stageProjection_apply]
  exact (congrArg (neutralProjection Y M) ((stageEquiv Y M).apply_symm_apply T)).trans hT

/-- An element lies in the arc subalgebra of a run if the corresponding family does.
`module: stage-algebra.mem` -/
theorem mem_stageArc {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y'] {m n M : ℕ} [NeZero M]
    {h : m + n = M} {j : ZMod M} {a : StageAlgebra C Y M} :
    a ∈ stageArc Y Y' h j ↔ stageEquiv Y M a ∈ arcSubalgebra Y Y' h j := Iff.rfl

/-- Isotony of the arc subalgebras of the stage algebra.
`module: stage-algebra.mono` -/
theorem stageArc_mono {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {m n m' n' M : ℕ} [NeZero M]
    (h : m + n = M) (h' : m' + n' = M) (i j : ZMod M) (hm : m' < M)
    (hij : cyclicArc M m i ⊆ cyclicArc M m' j) : stageArc Y Y' h i ≤ stageArc Y Y' h' j :=
  StarSubalgebra.comap_mono (arcSubalgebra_mono Y Y' h h' i j hm hij)

/-- Elements of the arc subalgebras of disjoint runs commute.
`module: stage-algebra.commute` -/
theorem stageArc_commute {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {m n m' n' M : ℕ}
    [NeZero M] (h : m + n = M) (h' : m' + n' = M) (i j : ZMod M)
    (hij : Disjoint (cyclicArc M m i) (cyclicArc M m' j)) (a b : StageAlgebra C Y M)
    (ha : a ∈ stageArc Y Y' h i) (hb : b ∈ stageArc Y Y' h' j) : Commute a b := by
  refine EquivLike.injective (stageEquiv Y M) ?_
  have := commute_of_mem_arcSubalgebra Y Y' h h' i j hij _ (mem_stageArc.1 ha) _ (mem_stageArc.1 hb)
  simpa only [map_mul] using this.eq

/-- Every star homomorphism of the algebras of natural families is one of the stage algebras.
`module: stage-algebra.hom` -/
theorem exists_stageHom {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {Y : C} {N M : ℕ} (α : naturalFamilyAlgebra C Y N →⋆ₐ[ℂ] naturalFamilyAlgebra C Y M) :
    ∃ β : StageAlgebra C Y N →⋆ₐ[ℂ] StageAlgebra C Y M,
      (∀ a, stageEquiv Y M (β a) = α (stageEquiv Y N a)) ∧
      (Function.Injective α → Function.Injective β) := by
  let β := (StarAlgHom.ofClass (stageEquiv Y M).symm).comp
    (α.comp (StarAlgHom.ofClass (stageEquiv Y N)))
  have hβ (a) : stageEquiv Y M (β a) = α (stageEquiv Y N a) := (stageEquiv Y M).apply_symm_apply _
  refine ⟨β, hβ, fun hα a b h ↦ ?_⟩
  have h' := congrArg (stageEquiv Y M) h
  rw [hβ, hβ] at h'
  exact EquivLike.injective (stageEquiv Y N) (hα h')

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

-- The observable tower elaborates on the stage algebras at the default heartbeat limit.
noncomputable example (Y : C) (M : ℕ → ℕ) {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
    [CompleteSpace 𝓗] (T : StageTower (fun k ↦ NeutralRing C Y (M k)) 𝓗)
    (α : ∀ k, StageAlgebra C Y (M k) →⋆ₐ[ℂ] StageAlgebra C Y (M (k + 1)))
    (hα : ∀ k, Function.Injective (α k))
    (hV : ∀ k a, stageProjection Y (M (k + 1)) (α k a) ∘L (T.V k).toContinuousLinearMap =
      (T.V k).toContinuousLinearMap ∘L stageProjection Y (M k) a) : T.Observables where
  𝔄 k := StageAlgebra C Y (M k)
  α := α
  injective_α := hα
  π k := stageProjection Y (M k)
  π_α_comp_V := hV

end CategoryTheory.Center
