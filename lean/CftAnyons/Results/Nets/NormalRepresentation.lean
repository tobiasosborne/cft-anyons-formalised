/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.NormalMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Normal representations of all bounded operators

A normal unital representation of `B(E)` on a space `K ≠ 0` contains the identity representation:
there is an isometry `s : E → K` with `π a ∘ s = s ∘ a`. Neither space is assumed separable. The
isometry is `s x = π(|x⟩⟨ω|) ζ`, where `ω` is a unit vector and `ζ` a unit vector in the range of
the projection `π(|ω⟩⟨ω|)`, which is not `0` because `π` is normal.
-/

public section

open Set Filter Topology InnerProduct InnerProductSpace ContinuousLinearMap

namespace CftAnyons

/-- A normal unital `*`-homomorphism from the bounded operators on `E` to those on `K ≠ 0` is
intertwined with the identity representation by an isometry `E → K`.
`module: normal-representation-isometry.isometry` -/
theorem IsNormalOn.exists_isometry {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
    (π : (E →L[ℂ] E) →⋆ₐ[ℂ] (K →L[ℂ] K)) (hπ : IsNormalOn Set.univ π) :
    ∃ s : E →L[ℂ] K, s† ∘L s = 1 ∧ ∀ a, π a ∘L s = s ∘L a := by
  have hmul (x y z w : E) :
      rankOne ℂ x y * rankOne ℂ z w = inner ℂ y z • rankOne ℂ x w := by
    ext v
    simp [rankOne_apply, smul_smul, mul_comm]
  have hstar (x y : E) : star (rankOne ℂ x y) = rankOne ℂ y x := by
    rw [ContinuousLinearMap.star_eq_adjoint, adjoint_rankOne]
  have hcomp (a : E →L[ℂ] E) (x y : E) : a * rankOne ℂ x y = rankOne ℂ (a x) y := by
    ext v
    simp [rankOne_apply]
  have hE : Nontrivial E := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have h1 : (1 : E →L[ℂ] E) = 0 := Subsingleton.elim _ _
    have h2 : (1 : K →L[ℂ] K) = 0 := by rw [← map_one π, h1, map_zero]
    exact one_ne_zero h2
  obtain ⟨ω, hω⟩ := exists_norm_eq E zero_le_one
  have hωω : inner ℂ ω ω = 1 := by simp [inner_self_eq_norm_sq_to_K, hω]
  have hq : π (rankOne ℂ ω ω) ≠ 0 := by
    intro h0
    have hall : ∀ x y : E, π (rankOne ℂ x y) = 0 := by
      intro x y
      have : rankOne ℂ x y = rankOne ℂ x ω * rankOne ℂ ω ω * rankOne ℂ ω y := by
        rw [hmul, hωω, one_smul, hmul, hωω, one_smul]
      rw [this, map_mul, map_mul, h0, mul_zero, zero_mul]
    obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℂ E
    let P : Finset w → E →L[ℂ] E := fun F ↦ ∑ i ∈ F, rankOne ℂ (b i) (b i)
    have hPa : ∀ F v, P F v = ∑ i ∈ F, b.repr v i • b i := by
      intro F v
      simp [P, rankOne_apply, HilbertBasis.repr_apply_apply]
    have hPn : ∀ F, ‖P F‖ ≤ 1 := by
      intro F
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      rw [one_mul]
      have hsq : ‖P F v‖ ^ 2 = ∑ i ∈ F, ‖inner ℂ (b i) v‖ ^ 2 := by
        have h1 : P F v = ∑ i ∈ F, (inner ℂ (b i) v : ℂ) • b i := by simp [P, rankOne_apply]
        have h2 : (inner ℂ (P F v) (P F v) : ℂ) = ∑ i ∈ F, ((‖inner ℂ (b i) v‖ ^ 2 : ℝ) : ℂ) := by
          rw [h1, b.orthonormal.inner_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Complex.conj_mul']; push_cast; rfl
        rw [inner_self_eq_norm_sq_to_K] at h2
        refine Complex.ofReal_injective ?_
        push_cast at h2 ⊢
        simpa using h2
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (hsq ▸ b.orthonormal.sum_inner_products_le v)
    have hPt : ∀ v, Tendsto (fun F ↦ P F v) atTop (𝓝 ((1 : E →L[ℂ] E) v)) := by
      intro v
      simp only [hPa]
      exact b.hasSum_repr v
    obtain ⟨ξ, hξ⟩ := exists_ne (0 : K)
    have ht := hπ.tendsto_apply (r := 1) (a := P) (b := 1) (l := atTop)
      (.of_forall fun F ↦ ⟨mem_univ _, hPn F⟩) ⟨mem_univ _, norm_id_le⟩ hPt ξ
    have hz : ∀ F, π (P F) = 0 := fun F ↦ by simp [P, hall]
    simp only [hz, map_one] at ht
    exact hξ (tendsto_nhds_unique ht tendsto_const_nhds)
  obtain ⟨η, hη⟩ : ∃ η, π (rankOne ℂ ω ω) η ≠ 0 := by
    by_contra! h
    exact hq (ContinuousLinearMap.ext h)
  set q := π (rankOne ℂ ω ω) with hqdef
  have hqq : q * q = q := by rw [hqdef, ← map_mul, hmul, hωω, one_smul]
  let ζ : K := ((‖q η‖⁻¹ : ℝ) : ℂ) • q η
  have hζ : ‖ζ‖ = 1 := by
    simp [ζ, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hη)]
  have hqζ : q ζ = ζ := by
    have := congrArg (fun T : K →L[ℂ] K ↦ T η) hqq
    simp only [mul_apply_eq_comp] at this
    simp only [ζ, map_smul, this]
  clear_value ζ
  let s₀ : E →ₗ[ℂ] K :=
    { toFun := fun x ↦ π (rankOne ℂ x ω) ζ
      map_add' := by intro x y; simp
      map_smul' := by intro c x; simp }
  have hin : ∀ x y, inner ℂ (s₀ x) (s₀ y) = inner ℂ x y := by
    intro x y
    change inner ℂ (π (rankOne ℂ x ω) ζ) (π (rankOne ℂ y ω) ζ) = _
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, hstar, ← mul_apply_eq_comp, ← map_mul, hmul, map_smul,
      _root_.smul_apply, inner_smul_right, ← hqdef, hqζ,
      inner_self_eq_norm_sq_to_K, hζ]
    simp
  let s : E →ₗᵢ[ℂ] K := s₀.isometryOfInner hin
  refine ⟨s.toContinuousLinearMap, ?_, ?_⟩
  · ext x
    refine ext_inner_left ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    exact hin y x
  · intro a
    ext x
    change π a (π (rankOne ℂ x ω) ζ) = π (rankOne ℂ (a x) ω) ζ
    rw [← mul_apply_eq_comp, ← map_mul, hcomp]
end CftAnyons
