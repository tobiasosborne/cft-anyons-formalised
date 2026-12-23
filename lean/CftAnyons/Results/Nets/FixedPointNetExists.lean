/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FixedPointNet
public import CftAnyons.Defs.RotationWeightSpace
import CftAnyons.Results.Nets.FixedPointCommutant
import CftAnyons.Results.Nets.ReehSchlieder

/-!
# The net of fixed points of a finite symmetry group

Skeleton: statements only.
-/

@[expose] public section

open Set

namespace CftAnyons

/-- Open. `module: fixed-point-net-exists.exists` -/
theorem LocalMobiusNet.IsSymmetryGroup.exists_isFixedPointNet {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))} {j : K →ₗᵢ[ℂ] H}
    [Finite G] (hG : A.IsSymmetryGroup G)
    (hj : range j = {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ}) :
    ∃ B : LocalMobiusNet K, IsFixedPointNet A G j B := by
  sorry

/-- Open. `module: fixed-point-net-exists.unique` -/
theorem IsFixedPointNet.unique {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))} {j : K →ₗᵢ[ℂ] H}
    {B : LocalMobiusNet K}
    {B' : LocalMobiusNet K} (h : IsFixedPointNet A G j B)
    (h' : IsFixedPointNet A G j B') : B = B' := by
  sorry

/-- Open. `module: fixed-point-net-exists.haag` -/
theorem IsFixedPointNet.isHaagDual {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))} {j : K →ₗᵢ[ℂ] H}
    {B : LocalMobiusNet K}
    [Finite G] (hG : A.IsSymmetryGroup G)
    (h : IsFixedPointNet A G j B) (hA : A.toCircleNet.IsHaagDual) : B.toCircleNet.IsHaagDual := by
  sorry

/-- Open. `module: fixed-point-net-exists.vacuum` -/
theorem IsFixedPointNet.hasUniqueVacuum {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))} {j : K →ₗᵢ[ℂ] H}
    {B : LocalMobiusNet K}
    (h : IsFixedPointNet A G j B) (hA : A.HasUniqueVacuum) :
    B.HasUniqueVacuum := by
  sorry

/-- Open. `module: fixed-point-net-exists.heat` -/
theorem IsFixedPointNet.hasTraceClassRotationHeat {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))} {j : K →ₗᵢ[ℂ] H}
    {B : LocalMobiusNet K}
    (h : IsFixedPointNet A G j B)
    (hA : HasTraceClassRotationHeat A.U) : HasTraceClassRotationHeat B.U := by
  sorry

end CftAnyons
