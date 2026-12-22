/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.StandardSubspace
import CftAnyons.ForMathlib.PositiveContractionPowers

/-!
# Alternating projections and antilinear maps between real subspaces

Von Neumann's theorem on alternating projections: `(p q) ^ n` converges strongly to the projection
onto the intersection of the ranges of `p` and `q`. It implies that a bounded antilinear map that
sends a closed real subspace `K` with `K ⊓ i K = ⊥` into `Lᗮ` and the symplectic complement of `K`
into `L` vanishes on the closure of `K + i K`.
-/

public section

open Filter Topology ClosedSubmodule

namespace CftAnyons

section Alternating

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The fixed vectors of `p q p` are the vectors in the ranges of both projections. -/
private theorem mem_inf_iff_starProjection_apply (U V : Submodule 𝕜 E)
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (y : E) :
    y ∈ U ⊓ V ↔ U.starProjection (V.starProjection (U.starProjection y)) = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [Submodule.starProjection_eq_self_iff.2 h.1, Submodule.starProjection_eq_self_iff.2 h.2,
      Submodule.starProjection_eq_self_iff.2 h.1]
  · have hU : y ∈ U := h ▸ U.starProjection_apply_mem _
    rw [Submodule.starProjection_eq_self_iff.2 hU] at h
    refine ⟨hU, (V.mem_iff_norm_starProjection y).2 <|
      (V.norm_starProjection_apply_le y).antisymm ?_⟩
    conv_lhs => rw [← h]
    exact U.norm_starProjection_apply_le _

/-- **Von Neumann's theorem on alternating projections.** The powers of the product of the
orthogonal projections onto two closed subspaces converge strongly to the orthogonal projection onto
their intersection. `module: alternating-standard-subspace.alternating` -/
theorem tendsto_starProjection_mul_pow [CompleteSpace E] (U V : Submodule 𝕜 E)
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] [(U ⊓ V).HasOrthogonalProjection]
    (x : E) :
    Tendsto (fun n ↦ ((U.starProjection * V.starProjection) ^ n) x) atTop
      (𝓝 ((U ⊓ V).starProjection x)) := by
  set p := U.starProjection
  set q := V.starProjection
  have hp : p * p = p := U.isIdempotentElem_starProjection
  have hA : (p * q * p).IsPositive :=
    (ContinuousLinearMap.IsPositive.of_isStarProjection isStarProjection_starProjection
      ).conj_starProjection U
  have hn : ‖p * q * p‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
    rw [one_mul]
    exact (U.norm_starProjection_apply_le _).trans
      ((V.norm_starProjection_apply_le _).trans (U.norm_starProjection_apply_le y))
  have hpow (n : ℕ) : (p * q) ^ (n + 1) = (p * q * p) ^ n * (p * q) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, pow_succ (p * q * p)]
      simp only [mul_assoc, ← mul_assoc p p, hp]
  -- the projection onto `U ⊓ V` absorbs `p q`
  have habs : (U ⊓ V).starProjection (p (q x)) = (U ⊓ V).starProjection x := by
    have hU := Submodule.starProjection_comp_starProjection_of_le (inf_le_left : U ⊓ V ≤ U)
    have hV := Submodule.starProjection_comp_starProjection_of_le (inf_le_right : U ⊓ V ≤ V)
    exact congr($hU (q x)).trans congr($hV x)
  rw [← tendsto_add_atTop_iff_nat 1, ← habs]
  simpa only [hpow] using! hA.tendsto_pow_apply hn (mem_inf_iff_starProjection_apply U V) (p (q x))

end Alternating

/-- Membership in `i K`. -/
private theorem mem_mulI_iff {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    (K : ClosedSubmodule ℝ h) (x : h) :
    x ∈ K.mulI ↔ -Complex.I • x ∈ K := by
  rw [mem_mapEquiv_iff, scalarSMulCLE_symm_apply]; simp [Units.smul_def]

/-- If `u` is orthogonal to `u - v` for the real inner product, then `‖u‖ ≤ ‖v‖`. -/
private theorem norm_le_of_mem_orthogonal {h : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {L : ClosedSubmodule ℝ h} {u v : h} (hu : u ∈ Lᗮ)
    (huv : u - v ∈ L) : ‖u‖ ≤ ‖v‖ := by
  have e : inner ℝ (u - v) u = 0 := hu _ huv
  rw [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero] at e
  by_contra! hlt
  nlinarith [real_inner_le_norm v u, norm_nonneg v]

/-- Let `K` be a closed real subspace with `K ⊓ i K = ⊥`. A bounded antilinear map that sends `K`
into the real orthogonal complement of `L` and the symplectic complement of `K` into `L` vanishes on
the closure of `K + i K`. `module: alternating-standard-subspace.antilinear` -/
theorem antilinear_eq_zero_of_orthogonal {h h₂ : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [CompleteSpace h] [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂]
    [CompleteSpace h₂] (K : ClosedSubmodule ℝ h)
    (hK : K ⊓ K.mulI = ⊥) (L : ClosedSubmodule ℝ h₂) (T : h →L⋆[ℂ] h₂) (hT : ∀ x ∈ K, T x ∈ Lᗮ)
    (hT' : ∀ x ∈ K.symplComp, T x ∈ L) : ∀ x ∈ K ⊔ K.mulI, T x = 0 := by
  let p := K.toSubmodule.starProjection
  let q := K.mulI.toSubmodule.starProjection
  have hTI (c : ℂ) (x : h) : T (c • x) = (starRingEnd ℂ) c • T x := map_smulₛₗ T c x
  have key (a b : h) (ha : a ∈ K) (hab : a - b ∈ K.symplComp) : ‖T a‖ ≤ ‖T b‖ :=
    norm_le_of_mem_orthogonal (hT a ha) (map_sub T a b ▸ hT' _ hab)
  -- the two projections do not decrease the norm of the image
  have hq (x : h) (hx : x ∈ K) : ‖T x‖ ≤ ‖T (q x)‖ :=
    key _ _ hx (K.mulI.toSubmodule.sub_starProjection_mem_orthogonal x)
  have hp (x : h) (hx : x ∈ K.mulI) : ‖T x‖ ≤ ‖T (p x)‖ := by
    have h1 : -Complex.I • x - -Complex.I • p x ∈ K.symplComp := by
      rw [← mulI_orthogonal_eq_symplComp, ← smul_sub, mem_mulI_iff, smul_smul]
      simpa using! neg_mem (K.toSubmodule.sub_starProjection_mem_orthogonal x)
    simpa [hTI, norm_smul] using key _ _ ((mem_mulI_iff K x).1 hx) h1
  have hit (n : ℕ) : ∀ x ∈ K, ‖T x‖ ≤ ‖T (((p * q) ^ n) x)‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro x hx
      rw [pow_succ]
      exact (hq x hx).trans ((hp _ (K.mulI.toSubmodule.starProjection_apply_mem x)).trans
        (ih _ (K.toSubmodule.starProjection_apply_mem _)))
  have hbot : K.toSubmodule ⊓ K.mulI.toSubmodule = ⊥ :=
    congrArg ClosedSubmodule.toSubmodule hK
  have hzero (x : h) (hx : x ∈ K) : T x = 0 := by
    have : (K.toSubmodule ⊓ K.mulI.toSubmodule).HasOrthogonalProjection := hbot ▸ inferInstance
    have hlim := tendsto_starProjection_mul_pow K.toSubmodule K.mulI.toSubmodule x
    have h0 : (K.toSubmodule ⊓ K.mulI.toSubmodule).starProjection x = 0 :=
      (Submodule.mem_bot ℝ).1 (hbot.le (Submodule.starProjection_apply_mem _ x))
    rw [h0] at hlim
    have h1 : Tendsto (fun n ↦ ‖T (((p * q) ^ n) x)‖) atTop (𝓝 0) := by
      simpa using! (T.continuous.norm.tendsto 0).comp hlim
    exact norm_le_zero_iff.1 (ge_of_tendsto' h1 fun n ↦ hit n x hx)
  -- the kernel of `T` is a closed real subspace that contains `K` and `i K`
  let N : ClosedSubmodule ℝ h :=
    { carrier := {x | T x = 0}
      add_mem' := fun {a b} ha hb ↦ by simp_all
      zero_mem' := by simp
      smul_mem' := fun c x hx ↦ by
        have : T ((c : ℂ) • x) = 0 := by rw [hTI, show T x = 0 from hx, smul_zero]
        simpa using this
      isClosed' := isClosed_eq T.continuous continuous_const }
  have hN : K ⊔ K.mulI ≤ N := by
    refine sup_le hzero fun x hx ↦ ?_
    have h0 : T x = 0 := by simpa [hTI] using hzero _ ((mem_mulI_iff K x).1 hx)
    exact h0
  exact fun x hx ↦ hN hx

end CftAnyons
