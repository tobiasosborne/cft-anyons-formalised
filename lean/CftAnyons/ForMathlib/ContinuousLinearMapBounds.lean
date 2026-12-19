/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.DensePointwiseLimit
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! # Range, norm and convergence estimates for continuous linear maps -/

@[expose] public section

open Filter Set
open scoped InnerProductSpace Topology

namespace ContinuousLinearMap

/-- An injective self-adjoint bounded operator has dense range. -/
theorem _root_.IsSelfAdjoint.denseRange_of_injective {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    {T : E →L[𝕜] E}
    (hT : IsSelfAdjoint T) (hi : Function.Injective T) : DenseRange T := by
  have hk : T.rangeᗮ = ⊥ := by
    rw [T.orthogonal_range, ContinuousLinearMap.isSelfAdjoint_iff'.mp hT, LinearMap.ker_eq_bot]
    exact hi
  have he : T.range.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, hk, Submodule.bot_orthogonal_eq_top]
  rw [DenseRange, dense_iff_closure_eq]
  change closure (T.range : Set E) = univ
  exact congrArg (fun p : Submodule 𝕜 E ↦ (p : Set E)) he

/-- With an eventual uniform operator norm bound on the differences, strong convergence
on the range of a dense map extends to the whole space. -/
theorem tendsto_apply_of_bounded_of_denseRange {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {ι : Type*} {l : Filter ι} {T : ι → E →L[𝕜] F} {S : E →L[𝕜] F} {R : E →L[𝕜] E}
    (hR : DenseRange R) {C : ℝ} (hC : 0 ≤ C) (hT : ∀ᶠ i in l, ‖T i - S‖ ≤ C)
    (hlim : ∀ v, Tendsto (fun i ↦ T i (R v)) l (𝓝 (S (R v)))) (v : E) :
    Tendsto (fun i ↦ T i v) l (𝓝 (S v)) := by
  have hz : Tendsto (fun i ↦ (T i - S) v) l (𝓝 0) := by
    refine hR.tendsto_nhds_const_of_eventually_dist_le hC ?_ ?_ v
    · filter_upwards [hT] with i hi x y
      simp only [dist_eq_norm, ← map_sub]
      exact ((T i - S).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
    · rintro _ ⟨w, rfl⟩
      simpa only [sub_apply, sub_self] using (hlim w).sub_const (S (R w))
  simpa only [sub_apply, sub_add_cancel, zero_add] using hz.add_const (S v)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {X : H →L[ℂ] H}

/-- A pointwise bound on absolute values on the spectrum gives a norm bound on every
vector after applying the real continuous functional calculus. -/
theorem norm_cfc_apply_le_of_abs_le {f g : ℝ → ℝ} (hX : IsSelfAdjoint X)
    (hf : ContinuousOn f (spectrum ℝ X)) (hg : ContinuousOn g (spectrum ℝ X))
    (hfg : ∀ u ∈ spectrum ℝ X, |f u| ≤ |g u|) (v : H) :
    ‖cfc f X v‖ ≤ ‖cfc g X v‖ := by
  have hsq : cfc f X ^ 2 ≤ cfc g X ^ 2 := by
    rw [← cfc_pow f 2 X hf, ← cfc_pow g 2 X hg]
    exact (cfc_le_iff _ _ _ (hf.pow 2) (hg.pow 2)).2 fun u hu ↦
      sq_le_sq.mpr (hfg u hu)
  have hp := (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (sub_nonneg.mpr hsq)).re_inner_nonneg_right v
  have he (k : ℝ → ℝ) : ‖cfc k X v‖ ^ 2 = RCLike.re ⟪v, (cfc k X ^ 2) v⟫_ℂ := by
    have hh := (cfc k X).apply_norm_sq_eq_inner_adjoint_right v
    change ‖cfc k X v‖ ^ 2 = RCLike.re ⟪v, (star (cfc k X) * cfc k X) v⟫_ℂ at hh
    rwa [(IsSelfAdjoint.cfc (f := k) (a := X)).star_eq, ← sq] at hh
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), he, he]
  simpa only [sub_apply, inner_sub_right, map_sub, sub_nonneg] using hp

end ContinuousLinearMap
