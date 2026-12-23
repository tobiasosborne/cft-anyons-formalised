/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FixedPointNet
public import CftAnyons.Defs.SplitProperty
import CftAnyons.Results.Nets.ChargedIsometries
import CftAnyons.Results.Nets.CircleNetConsequences
import CftAnyons.Results.Nets.ReehSchlieder
import CftAnyons.Results.Nets.SpatialSplit

/-!
# Strong additivity of the net of fixed points

Skeleton: statements only.
-/

@[expose] public section

open Set

namespace CftAnyons

/-- Open. `module: fixed-point-additive.limit` -/
theorem LocalMobiusNet.exists_mobius_shrink {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : LocalMobiusNet H}
    (hhaag : A.toCircleNet.IsHaagDual) (hadd : A.toCircleNet.IsStronglyAdditive)
    (hs : A.toCircleNet.HasSplitProperty) [TopologicalSpace.SeparableSpace H]
    {I I₁ I₂ : ProperArc} {p : OnePoint ℝ} (hp : p ∈ I)
    (hI : (I : Set (OnePoint ℝ)) \ {p} = (I₁ : Set (OnePoint ℝ)) ∪ I₂) :
    ∃ m : ℕ → Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ,
      (∀ n, m n • I₁ ≤ I₁) ∧ (∀ n, m n • I₂ ≤ I₂) ∧
      ∀ z ∈ A.algebras I, ∀ ξ η : H, Filter.Tendsto
        (fun n ↦ inner ℂ ξ (((A.U (m n) : H →L[ℂ] H) * z * star (A.U (m n) : H →L[ℂ] H)) η))
        Filter.atTop (nhds (inner ℂ A.vacuum (z A.vacuum) * inner ℂ ξ η)) := by
  sorry

/-- Open. `module: fixed-point-additive.main` -/
theorem IsFixedPointNet.isStronglyAdditive {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))} {j : K →ₗᵢ[ℂ] H}
    {B : LocalMobiusNet K}
    [TopologicalSpace.SeparableSpace H] [Finite G]
    (hG : A.IsSymmetryGroup G) (h : IsFixedPointNet A G j B) (hhaag : A.toCircleNet.IsHaagDual)
    (hadd : A.toCircleNet.IsStronglyAdditive) (hs : A.toCircleNet.HasSplitProperty) :
    B.toCircleNet.IsStronglyAdditive := by
  sorry

end CftAnyons
