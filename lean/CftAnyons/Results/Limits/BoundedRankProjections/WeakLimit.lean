/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.RankBoundedProjection
public import CftAnyons.ForMathlib.ProjectionCoefficients
public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-! # Weak operator limits of rank-bounded projections -/

@[expose] public section

open scoped InnerProductSpace Topology
open ContinuousLinearMap Filter

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "𝓑" => H →L[ℂ] H

omit [CompleteSpace H] in
private theorem exists_coefficient_limit (p : ℕ → 𝓑) (hp : ∀ n, ‖p n‖ ≤ 1)
    (F : Ultrafilter ℕ) (u v : H) :
    ∃ c : ℂ, ‖c‖ ≤ ‖u‖ * ‖v‖ ∧
      Tendsto (fun n ↦ ⟪p n v, u⟫_ℂ) (F : Filter ℕ) (𝓝 c) := by
  let f (n : ℕ) := ⟪p n v, u⟫_ℂ
  have hf (n : ℕ) : f n ∈ Metric.closedBall (0 : ℂ) (‖u‖ * ‖v‖) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_inner_le_norm _ _).trans (by
      rw [mul_comm ‖u‖ ‖v‖]
      gcongr
      simpa only [one_mul] using le_of_opNorm_le (p n) (hp n) v)
  obtain ⟨c, hc, hlim⟩ := (isCompact_closedBall (0 : ℂ) (‖u‖ * ‖v‖)).ultrafilter_le_nhds'
    (F.map f) (Ultrafilter.mem_map.mpr (Filter.Eventually.of_forall hf))
  exact ⟨c, by simpa [Metric.mem_closedBall] using hc, hlim⟩

private theorem exists_weak_operator_limit (p : ℕ → 𝓑) (hp : ∀ n, ‖p n‖ ≤ 1) (F : Ultrafilter ℕ) :
    ∃ x : 𝓑, ∀ u v, Tendsto (fun n ↦ ⟪u, p n v⟫_ℂ) (F : Filter ℕ) (𝓝 ⟪u, x v⟫_ℂ) := by
  choose c hc hlim using exists_coefficient_limit p hp F
  let g (v : H) : H →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun u ↦ c u v
        map_add' := fun u w ↦ tendsto_nhds_unique
          (by simpa only [inner_add_right] using hlim (u + w) v)
          ((hlim u v).add (hlim w v))
        map_smul' := fun s u ↦ tendsto_nhds_unique
          (by simpa only [inner_smul_right] using hlim (s • u) v)
          ((tendsto_const_nhds (x := s)).mul (hlim u v)) }
      ‖v‖ (fun u ↦ by
        change ‖c u v‖ ≤ _
        simpa only [mul_comm] using hc u v)
  let y (v : H) := (InnerProductSpace.toDual ℂ H).symm (g v)
  have hy (u v : H) : ⟪y v, u⟫_ℂ = c u v := InnerProductSpace.toDual_symm_apply
  have hf (u v : H) :
      Tendsto (fun n ↦ ⟪u, p n v⟫_ℂ) (F : Filter ℕ) (𝓝 ⟪u, y v⟫_ℂ) := by
    have := (Complex.continuous_conj.tendsto (c u v)).comp (hlim u v)
    simpa only [Function.comp_def, ← hy u v, inner_conj_symm] using this
  have hyn (v : H) : ‖y v‖ ≤ ‖v‖ := by
    change ‖(InnerProductSpace.toDual ℂ H).symm (g v)‖ ≤ ‖v‖
    rw [(InnerProductSpace.toDual ℂ H).symm.norm_map]
    exact LinearMap.mkContinuous_norm_le _ (norm_nonneg v) _
  let x : 𝓑 := LinearMap.mkContinuous
    { toFun := y
      map_add' := fun v w ↦ ext_inner_left ℂ fun u ↦ by
        rw [inner_add_right]
        exact tendsto_nhds_unique
          (by simpa only [map_add, inner_add_right] using hf u (v + w)) ((hf u v).add (hf u w))
      map_smul' := fun a v ↦ ext_inner_left ℂ fun u ↦ by
        rw [RingHom.id_apply, inner_smul_right]
        exact tendsto_nhds_unique
          (by simpa only [map_smul, inner_smul_right] using hf u (a • v))
          ((tendsto_const_nhds (x := a)).mul (hf u v)) }
    1 fun v ↦ by
      change ‖y v‖ ≤ 1 * ‖v‖
      simpa only [one_mul] using hyn v
  exact ⟨x, hf⟩

/-- If strong convergence fails, an ultrafilter over the tails gives a self-adjoint weak limit
with a strictly positive coefficient on the witnessing vector.
`module: bounded-rank-projections-vanish.strong` -/
theorem exists_positive_weak_limit_of_not_tendsto
    (B : ℕ → StarSubalgebra ℂ 𝓑) (M : VonNeumannAlgebra H)
    (hM : (M : Set 𝓑) = Set.centralizer (Set.centralizer (⋃ n, (B n : Set 𝓑))))
    (r : ℕ) (p : ℕ → 𝓑) (hp : ∀ n, HasRankLE (B n) r (p n)) (ξ : H)
    (h : ¬ Tendsto (fun n ↦ p n ξ) atTop (𝓝 0)) :
    ∃ (F : Ultrafilter ℕ) (x : 𝓑), (F : Filter ℕ) ≤ atTop ∧ x ∈ M ∧ IsSelfAdjoint x ∧
      0 < (⟪ξ, x ξ⟫_ℂ).re ∧
      ∀ u v, Tendsto (fun n ↦ ⟪u, p n v⟫_ℂ) (F : Filter ℕ) (𝓝 ⟪u, x v⟫_ℂ) := by
  have hpj (n : ℕ) := (hp n).isStarProjection
  have hpn (n : ℕ) : ‖p n‖ ≤ 1 := (hpj n).norm_le _
  rw [Metric.tendsto_nhds] at h
  push Not at h
  obtain ⟨ε, hε, hfreq⟩ := h
  have hfreq' : ∃ᶠ n in atTop, ε ≤ ‖p n ξ‖ := by
    simpa [dist_zero_right] using hfreq
  let L : Filter ℕ := atTop ⊓ 𝓟 {n | ε ≤ ‖p n ξ‖}
  let : L.NeBot := frequently_iff_neBot.mp hfreq'
  let F : Ultrafilter ℕ := Ultrafilter.of L
  have hFL : (F : Filter ℕ) ≤ L := Ultrafilter.of_le L
  obtain ⟨x, hx⟩ := exists_weak_operator_limit p hpn F
  have hsym (u v : H) : ⟪x u, v⟫_ℂ = ⟪u, x v⟫_ℂ := by
    have hl := (Complex.continuous_conj.tendsto ⟪v, x u⟫_ℂ).comp (hx v u)
    simp only [Function.comp_def, inner_conj_symm] at hl
    have he (n : ℕ) : ⟪p n u, v⟫_ℂ = ⟪u, p n v⟫_ℂ := by
      rw [← adjoint_inner_right, ← star_eq_adjoint, (hpj n).isSelfAdjoint.star_eq]
    exact tendsto_nhds_unique (by simpa only [he] using hl) (hx u v)
  have hsa : IsSelfAdjoint x := by
    apply isSelfAdjoint_iff'.mpr
    ext1 v
    exact ext_inner_left ℂ fun u ↦ (adjoint_inner_right x _ _).trans (hsym u v)
  have hcoeff : ε ^ 2 ≤ (⟪ξ, x ξ⟫_ℂ).re := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds
      ((Complex.continuous_re.tendsto _).comp (hx ξ ξ))
    filter_upwards [hFL (show {n | ε ≤ ‖p n ξ‖} ∈ L from mem_inf_of_right (mem_principal_self _))]
      with n hn
    change ε ^ 2 ≤ (⟪ξ, p n ξ⟫_ℂ).re
    rw [re_inner_apply_of_isStarProjection (hpj n)]
    exact pow_le_pow_left₀ hε.le hn 2
  have hxm : x ∈ M := by
    change x ∈ (M : Set 𝓑)
    rw [hM]
    intro d hd
    ext1 v
    apply ext_inner_left ℂ
    intro u
    change ⟪u, d (x v)⟫_ℂ = ⟪u, x (d v)⟫_ℂ
    rw [← adjoint_inner_left]
    have he (n : ℕ) : ⟪d.adjoint u, p n v⟫_ℂ = ⟪u, p n (d v)⟫_ℂ := by
      rw [adjoint_inner_left]
      exact congrArg (fun w : H ↦ ⟪u, w⟫_ℂ)
        (DFunLike.congr_fun (hd (p n) (Set.mem_iUnion.mpr ⟨n, (hp n).mem⟩)).symm v)
    exact tendsto_nhds_unique (by simpa only [he] using hx (d.adjoint u) v) (hx u (d v))
  exact ⟨F, x, hFL.trans inf_le_left, hxm, hsa, (by positivity : 0 < ε ^ 2).trans_le hcoeff, hx⟩

end CftAnyons
