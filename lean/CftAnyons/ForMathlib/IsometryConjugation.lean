/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.CfcIsometryComp
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Conjugation of an operator by an isometry

For a linear isometry `V` and an operator `S`, the conjugate `V S V†` has the
same operator norm and the same range dimension as `S`, and it is a star
projection when `S` is one. Two star projections at distance less than `1`
have ranges of the same finite dimension.
-/

@[expose] public section

open scoped InnerProductSpace

namespace LinearIsometry

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

private theorem adjoint_toContinuousLinearMap_apply (V : H →ₗᵢ[ℂ] G) (x : H) :
    ContinuousLinearMap.adjoint V.toContinuousLinearMap (V x) = x := by
  have h := DFunLike.congr_fun (LinearIsometry.adjoint_comp_self V) x
  rw [ContinuousLinearMap.comp_apply] at h
  exact h

/-- Conjugating an operator by an isometry preserves the operator norm. -/
theorem norm_toContinuousLinearMap_comp_adjoint (V : H →ₗᵢ[ℂ] G) (S : H →L[ℂ] H) :
    ‖V.toContinuousLinearMap ∘L S ∘L
      ContinuousLinearMap.adjoint V.toContinuousLinearMap‖ = ‖S‖ := by
  set Vc := V.toContinuousLinearMap with hVc
  set Vd := ContinuousLinearMap.adjoint Vc with hVd
  have hnormVd : ‖Vd‖ ≤ 1 := by
    have hn : ‖Vd‖ = ‖Vc‖ := LinearIsometryEquiv.norm_map _ _
    rw [hn]
    exact V.opNorm_toContinuousLinearMap_le_one
  have hpt : ∀ x : H, Vd (Vc x) = x := fun x ↦ adjoint_toContinuousLinearMap_apply V x
  have hnormVc : ∀ x : H, ‖Vc x‖ = ‖x‖ := fun x ↦ V.norm_map x
  refine le_antisymm ?_ ?_
  · calc ‖Vc ∘L S ∘L Vd‖ ≤ ‖Vc‖ * ‖S ∘L Vd‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖Vc‖ * (‖S‖ * ‖Vd‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ 1 * (‖S‖ * 1) :=
        mul_le_mul V.opNorm_toContinuousLinearMap_le_one
          (mul_le_mul_of_nonneg_left hnormVd (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      _ = ‖S‖ := by simp
  · refine S.opNorm_le_bound (norm_nonneg _) fun x ↦ ?_
    have h1 : ‖S x‖ = ‖Vc (S x)‖ := (hnormVc (S x)).symm
    have h2 : Vc (S x) = (Vc ∘L S ∘L Vd) (Vc x) := by
      simp only [ContinuousLinearMap.comp_apply, hpt]
    calc ‖S x‖ = ‖(Vc ∘L S ∘L Vd) (Vc x)‖ := by rw [h1, h2]
      _ ≤ ‖Vc ∘L S ∘L Vd‖ * ‖Vc x‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖Vc ∘L S ∘L Vd‖ * ‖x‖ := by rw [hnormVc x]

private theorem range_toContinuousLinearMap_comp_adjoint (V : H →ₗᵢ[ℂ] G) (S : H →L[ℂ] H) :
    LinearMap.range (V.toContinuousLinearMap ∘L S ∘L
        ContinuousLinearMap.adjoint V.toContinuousLinearMap).toLinearMap =
      (LinearMap.range S.toLinearMap).map V.toLinearMap := by
  have hrVd : LinearMap.range (ContinuousLinearMap.adjoint
      V.toContinuousLinearMap).toLinearMap = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro x
    exact ⟨V x, adjoint_toContinuousLinearMap_apply V x⟩
  calc LinearMap.range (V.toContinuousLinearMap ∘L S ∘L
          ContinuousLinearMap.adjoint V.toContinuousLinearMap).toLinearMap
      = (LinearMap.range (S ∘L ContinuousLinearMap.adjoint
          V.toContinuousLinearMap).toLinearMap).map V.toContinuousLinearMap.toLinearMap :=
        LinearMap.range_comp _ _
    _ = (LinearMap.range S.toLinearMap).map V.toContinuousLinearMap.toLinearMap := by
        congr 1
        exact LinearMap.range_comp_of_range_eq_top _ hrVd
    _ = (LinearMap.range S.toLinearMap).map V.toLinearMap := rfl

/-- Conjugating an operator by an isometry preserves the dimension of its range. -/
theorem finrank_range_toContinuousLinearMap_comp_adjoint (V : H →ₗᵢ[ℂ] G)
    (S : H →L[ℂ] H) :
    Module.finrank ℂ (LinearMap.range (V.toContinuousLinearMap ∘L S ∘L
        ContinuousLinearMap.adjoint V.toContinuousLinearMap).toLinearMap) =
      Module.finrank ℂ (LinearMap.range S.toLinearMap) := by
  rw [range_toContinuousLinearMap_comp_adjoint]
  exact ((Submodule.equivMapOfInjective V.toLinearMap
    V.injective _).finrank_eq).symm

/-- The range of a conjugate `V S V†` is finite-dimensional when the range
of `S` is. -/
theorem finiteDimensional_range_toContinuousLinearMap_comp_adjoint (V : H →ₗᵢ[ℂ] G)
    (S : H →L[ℂ] H) [FiniteDimensional ℂ (LinearMap.range S.toLinearMap)] :
    FiniteDimensional ℂ (LinearMap.range (V.toContinuousLinearMap ∘L S ∘L
      ContinuousLinearMap.adjoint V.toContinuousLinearMap).toLinearMap) := by
  rw [range_toContinuousLinearMap_comp_adjoint]
  exact (Submodule.equivMapOfInjective V.toLinearMap V.injective _).finiteDimensional

/-- The conjugate of a star projection by an isometry is a star projection. -/
theorem isStarProjection_toContinuousLinearMap_comp_adjoint (V : H →ₗᵢ[ℂ] G)
    {S : H →L[ℂ] H} (hS : IsStarProjection S) :
    IsStarProjection (V.toContinuousLinearMap ∘L S ∘L
      ContinuousLinearMap.adjoint V.toContinuousLinearMap) := by
  set Vc := V.toContinuousLinearMap with hVc
  set Vd := ContinuousLinearMap.adjoint Vc with hVd
  set T : G →L[ℂ] G := Vc ∘L S ∘L Vd with hT
  have hSS : ∀ y : H, S (S y) = S y := by
    intro y
    have h : (S * S) y = S y := by rw [hS.isIdempotentElem]
    rwa [mul_apply_eq_comp] at h
  have hpt : ∀ x : H, Vd (Vc x) = x := fun x ↦ adjoint_toContinuousLinearMap_apply V x
  refine ⟨?_, ?_⟩
  · change IsIdempotentElem T
    rw [IsIdempotentElem]
    ext x
    rw [mul_apply_eq_comp]
    simp only [hT, ContinuousLinearMap.comp_apply, hpt, hSS]
  · change IsSelfAdjoint T
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, hT]
    have hSadj : ContinuousLinearMap.adjoint S = S := by
      have h := hS.isSelfAdjoint
      rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint] at h
      exact h
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hSadj,
      ContinuousLinearMap.adjoint_adjoint]
    exact (ContinuousLinearMap.comp_assoc _ _ _).symm

end LinearIsometry

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem finrank_range_le_of_isStarProjection_of_norm_sub_lt_one {p q : H →L[ℂ] H}
    (hp : IsStarProjection p) (_hq : IsStarProjection q)
    [FiniteDimensional ℂ (LinearMap.range p.toLinearMap)]
    [FiniteDimensional ℂ (LinearMap.range q.toLinearMap)] (h : ‖p - q‖ < 1) :
    Module.finrank ℂ (LinearMap.range p.toLinearMap) ≤
      Module.finrank ℂ (LinearMap.range q.toLinearMap) := by
  have hpp : ∀ x ∈ LinearMap.range p.toLinearMap, p x = x := by
    rintro x ⟨y, rfl⟩
    have h1 : (p * p) y = p y := by rw [hp.isIdempotentElem]
    rw [mul_apply_eq_comp] at h1
    exact h1
  set L : (LinearMap.range p.toLinearMap) →ₗ[ℂ] (LinearMap.range q.toLinearMap) :=
    LinearMap.codRestrict (LinearMap.range q.toLinearMap)
      (q.toLinearMap.comp (LinearMap.range p.toLinearMap).subtype)
      (fun x ↦ LinearMap.mem_range_self q.toLinearMap x.1) with hL
  have hLval : ∀ x : LinearMap.range p.toLinearMap, ((L x : LinearMap.range q.toLinearMap) : H) =
      q x.1 := fun x ↦ rfl
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot]
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hqx : q x.1 = 0 := by
      have h1 : ((L x : LinearMap.range q.toLinearMap) : H) = 0 := by rw [hx]; rfl
      rwa [hLval x] at h1
    apply Subtype.ext
    by_contra hx0
    have hnx : 0 < ‖x.1‖ := norm_pos_iff.mpr (fun h0 ↦ hx0 (by
      simp only [Submodule.coe_zero]
      exact h0))
    have hle : ‖x.1‖ ≤ ‖p - q‖ * ‖x.1‖ := by
      have h1 : ‖x.1‖ = ‖(p - q) x.1‖ := by
        rw [sub_apply, hqx, hpp x.1 x.2, sub_zero]
      calc ‖x.1‖ = ‖(p - q) x.1‖ := h1
        _ ≤ ‖p - q‖ * ‖x.1‖ := le_opNorm _ _
    have h2 : (1 : ℝ) ≤ ‖p - q‖ := by
      have h3 : (1 : ℝ) * ‖x.1‖ ≤ ‖p - q‖ * ‖x.1‖ := by simpa using hle
      exact le_of_mul_le_mul_right h3 hnx
    exact (not_le.mpr h) h2
  exact L.finrank_le_finrank_of_injective hinj

/-- Two star projections at distance less than `1` have ranges of the same
finite dimension. -/
theorem finrank_range_eq_of_isStarProjection_of_norm_sub_lt_one {p q : H →L[ℂ] H}
    (hp : IsStarProjection p) (_hq : IsStarProjection q)
    [FiniteDimensional ℂ (LinearMap.range p.toLinearMap)]
    [FiniteDimensional ℂ (LinearMap.range q.toLinearMap)] (h : ‖p - q‖ < 1) :
    Module.finrank ℂ (LinearMap.range p.toLinearMap) =
      Module.finrank ℂ (LinearMap.range q.toLinearMap) := by
  refine le_antisymm (finrank_range_le_of_isStarProjection_of_norm_sub_lt_one hp hq h) ?_
  have h' : ‖q - p‖ < 1 := by rw [norm_sub_rev]; exact h
  exact finrank_range_le_of_isStarProjection_of_norm_sub_lt_one hq hp h'

end ContinuousLinearMap
