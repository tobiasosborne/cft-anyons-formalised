/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Restriction of operators to the range of an isometry

Let `j : K → H` be an isometry of Hilbert spaces. An operator on `H` that maps the range of `j` into
itself restricts to an operator on `K`. If the adjoint restricts as well, and `Y` commutes with the
restriction, then `j Y j†` commutes with the operator.
-/

@[expose] public section

namespace LinearIsometry

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

open ContinuousLinearMap

/-- The adjoint of an isometry is a left inverse.
Auxiliary to `module: fixed-point-additive.main`. -/
theorem adjoint_toContinuousLinearMap_apply (j : K →ₗᵢ[ℂ] H) (ξ : K) :
    adjoint j.toContinuousLinearMap (j ξ) = ξ :=
  ext_inner_left ℂ fun ζ ↦ by
    rw [adjoint_inner_right]
    exact j.inner_map_map ζ ξ

/-- An operator that maps the range of an isometry into itself restricts to an operator on the
source. Auxiliary to `module: fixed-point-additive.main`. -/
theorem exists_restrict_of_mem_range (j : K →ₗᵢ[ℂ] H) {b : H →L[ℂ] H}
    (hb : ∀ ξ, b (j ξ) ∈ Set.range j) : ∃ T : K →L[ℂ] K, ∀ ξ, j (T ξ) = b (j ξ) := by
  refine ⟨adjoint j.toContinuousLinearMap ∘L b ∘L j.toContinuousLinearMap, fun ξ ↦ ?_⟩
  obtain ⟨η, hη⟩ := hb ξ
  simp only [comp_apply, coe_toContinuousLinearMap, ← hη, adjoint_toContinuousLinearMap_apply]

/-- If an operator and its adjoint restrict to the range of an isometry `j`, and `Y` commutes with
the restriction, then `j Y j†` commutes with the operator.
Auxiliary to `module: fixed-point-additive.main`. -/
theorem commute_comp_comp_adjoint_of_restrict {j : K →ₗᵢ[ℂ] H} {b : H →L[ℂ] H}
    {T T' Y : K →L[ℂ] K} (hT : ∀ ξ, j (T ξ) = b (j ξ)) (hT' : ∀ ξ, j (T' ξ) = star b (j ξ))
    (hY : Commute T Y) :
    Commute b (j.toContinuousLinearMap ∘L Y ∘L adjoint j.toContinuousLinearMap) := by
  have hadj (η : K) : adjoint T η = T' η := ext_inner_right ℂ fun ζ ↦ by
    rw [adjoint_inner_left, ← j.inner_map_map, ← j.inner_map_map, hT, hT', star_eq_adjoint,
      adjoint_inner_left]
  have hstar (ξ : H) : adjoint j.toContinuousLinearMap (b ξ) =
      T (adjoint j.toContinuousLinearMap ξ) :=
    ext_inner_left ℂ fun η ↦ by
      rw [adjoint_inner_right, ← adjoint_inner_left T, hadj, adjoint_inner_right,
        coe_toContinuousLinearMap, hT', star_eq_adjoint, adjoint_inner_left]
  ext ξ
  simp only [mul_apply_eq_comp, comp_apply, coe_toContinuousLinearMap, hstar, ← hT]
  exact congrArg j (DFunLike.congr_fun hY.eq _)

end LinearIsometry
