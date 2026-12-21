/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Carrier.ReducingSector

/-! # The common kernel of the unused-summand projections -/

@[expose] public section

open ContinuousLinearMap NormedSpace Module
open scoped InnerProduct InnerProductSpace

namespace CftAnyons

private theorem exists_commonKernelProjection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {ι : Type*} (P : ι → H →L[ℂ] H)
    (hP : ∀ i, IsStarProjection (P i)) (hc : ∀ i j, Commute (P i) (P j)) (s : Finset ι) :
    ∃ B : H →L[ℂ] H, IsStarProjection B ∧
      (∀ x, B x = x ↔ ∀ i ∈ s, P i x = 0) ∧
      (∀ T : H →L[ℂ] H, (∀ i ∈ s, Commute T (P i)) → Commute T B) ∧
      1 - B ≤ ∑ i ∈ s, P i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, IsStarProjection.one _, by simp, fun T _ ↦ Commute.one_right T, by simp⟩
  | @insert k s hk ih =>
    obtain ⟨B, hB, hfix, hcomm, hle⟩ := ih
    have hcB := hcomm (P k) fun j _ ↦ hc k j
    have hc' : Commute (1 - P k) B := (Commute.one_left B).sub_left hcB
    refine ⟨(1 - P k) * B, (hP k).one_sub.mul hB hc', ?_, ?_, ?_⟩
    · intro x
      simp only [Finset.forall_mem_insert]
      constructor
      · intro hx
        have hBx : B x = x := by
          calc
            B x = B (((1 - P k) * B) x) := congrArg (B ·) hx.symm
            _ = ((1 - P k) * B) x := by
              change (B * ((1 - P k) * B)) x = _
              rw [← mul_assoc, ← hc'.eq, mul_assoc, hB.isIdempotentElem.eq]
            _ = x := hx
        exact ⟨by simpa [mul_apply, sub_apply, hBx, sub_eq_self] using hx, (hfix x).mp hBx⟩
      · rintro ⟨hkx, hsx⟩
        simp [sub_apply, (hfix x).mpr hsx, hkx]
    · intro T hT
      exact ((Commute.one_right T).sub_right (hT k (Finset.mem_insert_self _ _))).mul_right
        (hcomm T fun j hj ↦ hT j (Finset.mem_insert_of_mem hj))
    · have hp : IsStarProjection (P k * (1 - B)) := (hP k).mul hB.one_sub
        ((Commute.one_right (P k)).sub_right hcB)
      calc
        1 - (1 - P k) * B = P k + (1 - B) - P k * (1 - B) := by noncomm_ring
        _ ≤ P k + (1 - B) := sub_le_self _ hp.nonneg
        _ ≤ ∑ i ∈ insert k s, P i := by rw [Finset.sum_insert hk]; exact add_le_add_right hle _

/-- Commuting projections have total form at least one off their common kernel.
`module: unused-sector.union` -/
theorem le_re_inner_sum_of_commute
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {ι : Type*} [Fintype ι] (P : ι → H →L[ℂ] H)
    (hP : ∀ i, IsStarProjection (P i)) (hc : ∀ i j, Commute (P i) (P j)) :
    ∀ x ∈ (⨅ i, LinearMap.ker (P i : H →ₗ[ℂ] H))ᗮ, ‖x‖ ^ 2 ≤ RCLike.re ⟪x, (∑ i, P i) x⟫_ℂ := by
  obtain ⟨B, hB, hfix, -, hle⟩ := exists_commonKernelProjection P hP hc Finset.univ
  have hrange : B.range = ⨅ i, LinearMap.ker (P i : H →ₗ[ℂ] H) := by
    ext x
    rw [Submodule.mem_iInf, ← show (B x = x ↔ ∀ i, x ∈ LinearMap.ker (P i : H →ₗ[ℂ] H)) by
      simpa only [Finset.mem_univ, forall_const, LinearMap.mem_ker, coe_coe] using hfix x]
    constructor
    · rintro ⟨y, rfl⟩
      exact DFunLike.congr_fun hB.isIdempotentElem.eq y
    · intro hx
      exact ⟨x, hx⟩
  intro x hx
  obtain ⟨_, hproj⟩ := isStarProjection_iff_eq_starProjection_range.mp hB
  have hBx : B x = 0 := by
    rw [hproj, Submodule.starProjection_apply_eq_zero_iff, hrange]
    exact hx
  have h := (le_def.mp hle).re_inner_nonneg_right x
  simpa only [sub_apply, one_apply_eq_self, hBx, sub_zero, inner_sub_right, map_sub,
    inner_self_eq_norm_sq, sub_nonneg] using h

/-- An unused sector has form gap at least `A₁ - ‖X‖`, with the corresponding heat bound.
`module: unused-sector.sector` -/
theorem unusedSector
    {H H₁ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [FiniteDimensional ℂ H₁]
    {ι : Type*} [Fintype ι] (P : ι → H →L[ℂ] H)
    (hP : ∀ i, IsStarProjection (P i)) (hc : ∀ i j, Commute (P i) (P j))
    (C X : H →L[ℂ] H) (hC : IsSelfAdjoint C) (hX : IsSelfAdjoint X)
    (hCP : ∀ i, Commute C (P i)) (hXP : ∀ i, Commute X (P i)) (hle : ∑ i, P i ≤ C)
    (A₁ : ℝ) (hA₁ : 0 ≤ A₁) (J : H₁ →L[ℂ] H) (hJ : J† ∘L J = 1)
    (hran : J.range = ⨅ i, LinearMap.ker (P i : H →ₗ[ℂ] H)) :
    let T := A₁ • C + X
    Commute T (J ∘L J†) ∧
      (∀ x ∈ J.rangeᗮ, (A₁ - ‖X‖) * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_ℂ) ∧
      ∀ (Y : H₁ →L[ℂ] H₁) (t : ℝ), 0 ≤ t →
        traceNorm (exp (-t • T) - J ∘L Y ∘L J†) ≤
          traceNorm (exp (-t • (J† ∘L T ∘L J)) - Y) +
            ((finrank ℂ H : ℝ) - finrank ℂ H₁) * Real.exp (-t * (A₁ - ‖X‖)) := by
  intro T
  obtain ⟨B, hB, hfix, hcomm, -⟩ := exists_commonKernelProjection P hP hc Finset.univ
  have hrange : B.range = J.range := by
    rw [hran]
    ext x
    rw [Submodule.mem_iInf, ← show (B x = x ↔ ∀ i, x ∈ LinearMap.ker (P i : H →ₗ[ℂ] H)) by
      simpa only [Finset.mem_univ, forall_const, LinearMap.mem_ker, coe_coe] using hfix x]
    constructor
    · rintro ⟨y, rfl⟩
      exact DFunLike.congr_fun hB.isIdempotentElem.eq y
    · intro hx
      exact ⟨x, hx⟩
  have hJ' : IsStarProjection (J ∘L J†) :=
    ⟨by change (J ∘L J†) ∘L (J ∘L J†) = J ∘L J†
        simp [comp_assoc, ← comp_assoc (J†) J, hJ, one_def, id_comp],
      by change (J ∘L J†)† = J ∘L J†
         rw [adjoint_comp, adjoint_adjoint]⟩
  have hBJ : B = J ∘L J† := hB.ext hJ' (hrange.trans
    (LinearMap.range_self_comp_adjoint J.toLinearMap).symm)
  have hc' : Commute T (J ∘L J†) := by
    rw [← hBJ]
    exact hcomm T fun i _ ↦ (hCP i).smul_left A₁ |>.add_left (hXP i)
  have hgap : ∀ x ∈ J.rangeᗮ, (A₁ - ‖X‖) * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_ℂ := by
    intro x hx
    have hsum := le_re_inner_sum_of_commute P hP hc x (hran ▸ hx)
    have hCform := (le_def.mp hle).re_inner_nonneg_right x
    simp only [sub_apply, inner_sub_right, map_sub] at hCform
    have hXform : |RCLike.re ⟪x, X x⟫_ℂ| ≤ ‖X‖ * ‖x‖ ^ 2 :=
      (RCLike.abs_re_le_norm _).trans <| (norm_inner_le_norm _ _).trans <| by
        nlinarith [X.le_opNorm x, norm_nonneg x]
    simp only [T, add_apply, smul_apply, ← Complex.coe_smul, inner_smul_right, inner_add_right,
      map_add, RCLike.re_to_complex, Complex.re_ofReal_mul]
    rw [sub_mul, sub_eq_add_neg]
    exact add_le_add (mul_le_mul_of_nonneg_left (hsum.trans (sub_nonneg.mp hCform)) hA₁)
      ((neg_le_neg hXform).trans (neg_abs_le _))
  exact ⟨hc', hgap, fun Y t ht ↦ Sector.traceNorm_heat_sub_le J hJ T
    (((IsSelfAdjoint.all A₁).smul hC).add hX) hc' _ hgap Y t ht⟩

end CftAnyons
