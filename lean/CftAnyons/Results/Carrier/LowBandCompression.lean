/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Carrier.LowBandAngles
public import CftAnyons.Results.Carrier.PolarIsometry

/-!
# Dimension-free comparison of a perturbed low band with the compressed perturbation

In the low-band setting `LowBand U A B β Γ` on finite-dimensional spaces let `β ≤ c < Γ - β`, let
`Q` be the spectral projection of `A + B` below `c` and let `V = polarIsometry U Q`. Then `V` is an
isometry onto the range of `Q`, it is close to `U`, and the compression `V† (A + B) V` of the
perturbed operator to its low band agrees with `U† B U` up to second order in `β`. No constant
depends on a dimension.

## Main results

* `CftAnyons.LowBand.polarIsometry_spec`
* `CftAnyons.LowBand.norm_polarIsometry_sub_le`
* `CftAnyons.LowBand.norm_compression_sub_le`
-/

public section

open scoped InnerProduct

namespace CftAnyons.LowBand

variable {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  {U : K →L[ℂ] H} {A B : H →L[ℂ] H} {β Γ c : ℝ}

attribute [local instance] FiniteDimensional.completeSpace_complex

/-- An isometry has norm at most `1`. -/
private theorem norm_le_one_of_adjoint_comp_self {V : K →L[ℂ] H} (hV : V† ∘L V = 1) : ‖V‖ ≤ 1 :=
  V.opNorm_le_bound zero_le_one fun k ↦ by
    rw [V.norm_map_iff_adjoint_comp_self.2 hV, one_mul]

/-- The range of `U` leaves the low band by at most `2 β / Γ ≤ 1 / 2`. -/
private theorem norm_compl_comp_le (h : LowBand U A B β Γ) (hc : β ≤ c) (hc' : c < Γ - β) :
    0 ≤ 2 * β / Γ ∧ 2 * β / Γ ≤ 1 / 2 ∧
      ‖(1 - (spectralSubspaceLE (A + B) c).starProjection) ∘L U‖ ≤ 2 * β / Γ := by
  have hβ := h.nonneg
  have hΓ := h.gap_pos
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ hΓ]
    linarith [h.four_mul_lt]
  · have hPU : (U ∘L U†) ∘L U = U := by
      rw [ContinuousLinearMap.comp_assoc, h.adjoint_comp_self]
      exact U.comp_id
    obtain ⟨h₁, h₂⟩ := h.norm_proj_compl_comp_le hc hc'
    nth_rw 1 [← hPU]
    rw [← ContinuousLinearMap.comp_assoc]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (norm_le_one_of_adjoint_comp_self h.adjoint_comp_self)).trans (h₁.trans h₂)

/-- The polar isometry `V` of `U` into the low band is defined, `V† V = 1`, and `V V†` is the
spectral projection onto the low band. `module: low-band-compression.isometry` -/
theorem polarIsometry_spec (h : LowBand U A B β Γ) (hc : β ≤ c) (hc' : c < Γ - β) :
    letI Q := (spectralSubspaceLE (A + B) c).starProjection
    letI V := polarIsometry U Q
    IsUnit (U† ∘L Q ∘L U) ∧ V† ∘L V = 1 ∧ V ∘L V† = Q := by
  obtain ⟨hε, hε', hQU⟩ := h.norm_compl_comp_le hc hc'
  have hQ : IsStarProjection (spectralSubspaceLE (A + B) c).starProjection :=
    isStarProjection_starProjection
  refine ⟨(polarIsometry_gram_bounds U h.adjoint_comp_self _ hQ _ hε hε' hQU).2.2,
    adjoint_comp_polarIsometry U h.adjoint_comp_self _ hQ _ hε hε' hQU,
    polarIsometry_comp_adjoint U h.adjoint_comp_self _ hQ _ hε hε' hQU ?_⟩
  rw [Submodule.range_starProjection, (h.finrank_eq hc hc').2.1]

/-- The polar isometry of `U` into the low band is within `4 β / Γ` of `U`.
`module: low-band-compression.close` -/
theorem norm_polarIsometry_sub_le (h : LowBand U A B β Γ) (hc : β ≤ c) (hc' : c < Γ - β) :
    ‖polarIsometry U (spectralSubspaceLE (A + B) c).starProjection - U‖ ≤ 4 * β / Γ := by
  obtain ⟨hε, hε', hQU⟩ := h.norm_compl_comp_le hc hc'
  obtain ⟨h₁, h₂⟩ := CftAnyons.norm_polarIsometry_sub_le U h.adjoint_comp_self _
    isStarProjection_starProjection _ hε hε' hQU
  exact (h₁.trans h₂).trans_eq (by ring)

/-- The perturbed operator, compressed to its low band by the polar isometry `V`, agrees with the
compressed perturbation `U† B U` up to `8 β ^ 2 / Γ`. The constant depends on no dimension.
`module: low-band-compression.compression` -/
theorem norm_compression_sub_le (h : LowBand U A B β Γ) (hc : β ≤ c) (hc' : c < Γ - β) :
    letI V := polarIsometry U (spectralSubspaceLE (A + B) c).starProjection
    ‖V† ∘L (A + B) ∘L V - U† ∘L B ∘L U‖ ≤ 8 * β ^ 2 / Γ := by
  have hV := (h.polarIsometry_spec hc hc').2.1
  have hclose := h.norm_polarIsometry_sub_le hc hc'
  have hQV := comp_polarIsometry U _
    (isStarProjection_starProjection (U := spectralSubspaceLE (A + B) c))
  have hlow := h.norm_comp_proj_le hc hc'
  have hβ := h.nonneg
  set Q := (spectralSubspaceLE (A + B) c).starProjection
  set V := polarIsometry U Q
  have hTV : ‖(A + B) ∘L V‖ ≤ β := by
    rw [← hQV, ← ContinuousLinearMap.comp_assoc]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_le_one_of_adjoint_comp_self hV)).trans hlow
  have hAU : A ∘L U = 0 := by
    have h₁ := congrArg (· ∘L U) h.comp_proj
    simpa [ContinuousLinearMap.comp_assoc, h.adjoint_comp_self, ContinuousLinearMap.one_def]
      using h₁
  have hUA : U† ∘L A = 0 := by
    simpa [ContinuousLinearMap.adjoint_comp, h.isSelfAdjoint_left.adjoint_eq] using
      congrArg ContinuousLinearMap.adjoint hAU
  have hdecomp : V† ∘L (A + B) ∘L V - U† ∘L B ∘L U =
      (V - U)† ∘L ((A + B) ∘L V) + U† ∘L (B ∘L (V - U)) := by
    have h₁ : U† ∘L (A ∘L V) = 0 := by
      rw [← ContinuousLinearMap.comp_assoc, hUA, ContinuousLinearMap.zero_comp]
    simp only [map_sub, ContinuousLinearMap.sub_comp, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_add, h₁]
    abel
  have h₁ : ‖(V - U)† ∘L ((A + B) ∘L V)‖ ≤ 4 * β / Γ * β := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    gcongr
    exact (norm_nonneg _).trans hclose
  have h₂ : ‖U† ∘L (B ∘L (V - U))‖ ≤ 1 * (β * (4 * β / Γ)) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    gcongr
    · exact norm_le_one_of_adjoint_comp_self h.adjoint_comp_self
    · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      gcongr
      exact h.norm_le
  rw [hdecomp]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end CftAnyons.LowBand
