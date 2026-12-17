/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Limits.LocalAverageLimit

import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Scalar central terms

A bump supported away from a coarse locality set yields smeared brackets that eventually
commute with its stage observables. The commutation survives passage to the weak limit.
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped InnerProduct InnerProductSpace Topology

namespace CftAnyons

private theorem norm_inner_apply_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) (x y : E) : ‖⟪x, T y⟫_ℂ‖ ≤ ‖x‖ * (‖T‖ * ‖y‖) :=
  (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (T.le_opNorm y) (norm_nonneg x))

/-- Eventual commutation passes to the limit when one family converges weakly with an eventual
norm bound and the other converges strongly together with its adjoints.
`module: central-term-scalar.commute_limit` -/
theorem mul_comm_of_tendsto_weak_of_tendsto_strongStar {ι 𝓗 : Type*} {l : Filter ι} [l.NeBot]
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
    (X Y : ι → 𝓗 →L[ℂ] 𝓗) (X₀ Y₀ : 𝓗 →L[ℂ] 𝓗)
    (hX : ∀ η ξ, Tendsto (fun i ↦ ⟪η, X i ξ⟫_ℂ) l (𝓝 ⟪η, X₀ ξ⟫_ℂ))
    (hXb : ∃ K, ∀ᶠ i in l, ‖X i‖ ≤ K)
    (hY : ∀ ξ, Tendsto (fun i ↦ Y i ξ) l (𝓝 (Y₀ ξ)))
    (hY' : ∀ ξ, Tendsto (fun i ↦ ((Y i)†) ξ) l (𝓝 ((Y₀†) ξ)))
    (hc : ∀ᶠ i in l, X i * Y i = Y i * X i) : X₀ * Y₀ = Y₀ * X₀ := by
  obtain ⟨K, hK⟩ := hXb
  ext ξ
  refine ext_inner_left ℂ fun η ↦ ?_
  have h₁ : Tendsto (fun i ↦ ⟪η, X i (Y i ξ - Y₀ ξ)⟫_ℂ) l (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun i ↦ ‖η‖ * (K * ‖Y i ξ - Y₀ ξ‖)) ?_ ?_
    · filter_upwards [hK] with i hi
      exact (norm_inner_apply_le _ _ _).trans <|
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi (norm_nonneg _)) (norm_nonneg _)
    · have h := (tendsto_iff_norm_sub_tendsto_zero.mp (hY ξ)).const_mul K
      simpa only [mul_zero] using h.const_mul ‖η‖
  have h₂ : Tendsto (fun i ↦ ⟪((Y i)†) η - (Y₀†) η, X i ξ⟫_ℂ) l (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun i ↦ ‖((Y i)†) η - (Y₀†) η‖ * (K * ‖ξ‖)) ?_ ?_
    · filter_upwards [hK] with i hi
      exact (norm_inner_apply_le _ _ _).trans <|
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi (norm_nonneg _)) (norm_nonneg _)
    · simpa only [zero_mul] using (tendsto_iff_norm_sub_tendsto_zero.mp (hY' η)).mul_const (K * ‖ξ‖)
  have hXY : Tendsto (fun i ↦ ⟪η, (X i * Y i) ξ⟫_ℂ) l (𝓝 ⟪η, (X₀ * Y₀) ξ⟫_ℂ) := by
    simpa only [map_sub, inner_sub_right, sub_add_cancel, zero_add, mul_apply_eq_comp]
      using h₁.add (hX η (Y₀ ξ))
  have hYX : Tendsto (fun i ↦ ⟪η, (Y i * X i) ξ⟫_ℂ) l (𝓝 ⟪η, (Y₀ * X₀) ξ⟫_ℂ) := by
    simpa only [inner_sub_left, sub_add_cancel, zero_add, ContinuousLinearMap.adjoint_inner_left,
      mul_apply_eq_comp] using h₂.add (hX ((Y₀†) η) ξ)
  have heq : (fun i ↦ ⟪η, (Y i * X i) ξ⟫_ℂ) =ᶠ[l] fun i ↦ ⟪η, (X i * Y i) ξ⟫_ℂ := by
    filter_upwards [hc] with i hi
    rw [hi]
  exact tendsto_nhds_unique hXY (hYX.congr' heq)

namespace LocalModeSystem

variable {ι : Type*} {l : Filter ι} {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)] {𝓗 : Type*}
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
  (M : LocalModeSystem l H 𝓗)

private theorem dist_toAddCircle_le {N : ℕ} [NeZero N] (j t : ZMod N) :
    dist (ZMod.toAddCircle j) (ZMod.toAddCircle t) ≤ (j - t).valMinAbs.natAbs / (N : ℝ) := by
  rw [dist_eq_norm, ← map_sub]
  have h := ZMod.toAddCircle_intCast (N := N) (j - t).valMinAbs
  rw [ZMod.coe_valMinAbs] at h
  rw [h]
  simpa only [Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N),
    Nat.cast_natAbs, Int.cast_abs] using
    (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1 : ℝ))
      (m := ((j - t).valMinAbs : ℝ) / N))

private theorem exists_smearedBracket_commute (s : ℤˣ) (A : 𝓗 →L[ℂ] 𝓗) (hA : M.CoarselyLocal A) :
    ∃ (g : C(UnitAddCircle, ℂ)) (Y : ∀ i, H i →L[ℂ] H i), (∫ x, g x) ≠ 0 ∧
      (∀ ξ, Tendsto (fun i ↦ M.S.J i (Y i (M.S.Λ i ξ))) l (𝓝 (A ξ))) ∧
      (∀ ξ, Tendsto (fun i ↦ M.S.J i (star (Y i) (M.S.Λ i ξ))) l (𝓝 (star A ξ))) ∧
      ∀ᶠ i in l, Commute (M.smearedBracket i s g) (Y i) := by
  obtain ⟨I, hI, hproper, Y, _, hY, hY', hlocal⟩ := hA
  obtain ⟨x₀, hx₀⟩ := Set.nonempty_compl.2 hproper
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI.isOpen_compl x₀ hx₀
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  let f (x : UnitAddCircle) : ℝ := max 0 (δ - dist x x₀)
  have hf : Continuous f := by fun_prop
  let g : C(UnitAddCircle, ℂ) := ⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp hf⟩
  have hg : (∫ x, g x) ≠ 0 := by
    change (∫ x, (f x : ℂ)) ≠ 0
    rw [integral_complex_ofReal, Complex.ofReal_ne_zero]
    exact (hf.integral_pos_of_hasCompactSupport_nonneg_ne_zero (HasCompactSupport.of_compactSpace _)
      (fun x ↦ le_max_left _ _) (x := x₀) (by simp [f, hδ.ne', hδ.le])).ne'
  refine ⟨g, Y, hg, hY, hY', ?_⟩
  have hN : Tendsto (fun i ↦ (M.N i : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp M.tendsto_N
  have hsmall : ∀ᶠ i in l, (2 * M.R : ℝ) / M.N i < δ :=
    (tendsto_const_nhds.div_atTop hN).eventually_lt_const hδ
  filter_upwards [hlocal, M.eventually_commRange, hsmall] with i hloc hr hsize
  symm
  unfold smearedBracket
  apply Commute.sum_right
  intro j _
  apply Commute.sum_right
  intro t _
  by_cases hgt : g (ZMod.toAddCircle t) = 0
  · simp [hgt]
  by_cases hjt : (j - t).valMinAbs.natAbs ≤ M.R
  · have ht : dist (ZMod.toAddCircle t) x₀ < δ := by
      by_contra! h
      exact hgt (by simp [g, f, max_eq_left (sub_nonpos.mpr h)])
    have hnear (u v : ZMod (M.N i)) (hu : dist (ZMod.toAddCircle u) (ZMod.toAddCircle t) ≤
        (M.R : ℝ) / M.N i) (hv : (u - v).valMinAbs.natAbs ≤ M.R) :
        ZMod.toAddCircle v ∉ I := by
      apply hball
      rw [Metric.mem_ball]
      have hd : dist (ZMod.toAddCircle v) (ZMod.toAddCircle u) ≤ (M.R : ℝ) / M.N i := by
        rw [dist_comm]
        exact (dist_toAddCircle_le u v).trans (by gcongr)
      have := dist_triangle (ZMod.toAddCircle v) (ZMod.toAddCircle u) x₀
      have := dist_triangle (ZMod.toAddCircle u) (ZMod.toAddCircle t) x₀
      dsimp [δ] at hsize ht
      rw [mul_div_assoc] at hsize
      linarith
    have hj : dist (ZMod.toAddCircle j) (ZMod.toAddCircle t) ≤ (M.R : ℝ) / M.N i :=
      (dist_toAddCircle_le j t).trans (by gcongr)
    have ht' : dist (ZMod.toAddCircle t) (ZMod.toAddCircle t) ≤ (M.R : ℝ) / M.N i := by
      rw [dist_self]
      positivity
    have hcj := hloc s j fun v ↦ hnear j v hj
    have hct := hloc s t fun v ↦ hnear t v ht'
    rw [Ring.lie_def]
    exact ((hcj.mul_right hct).sub_right (hct.mul_right hcj)).smul_right _
  · rw [hr s s j t (lt_of_not_ge hjt), smul_zero]
    exact Commute.zero_right _

private theorem commute_central_limit [l.NeBot] (s : ℤˣ) (B : 𝓗 →L[ℂ] 𝓗)
    (hB : ∀ (g : C(UnitAddCircle, ℂ)) (η ξ : 𝓗),
      Tendsto (fun i ↦ ⟪η, ((M.S.J i).toContinuousLinearMap ∘L
        M.smearedBracket i s g ∘L M.S.Λ i) ξ⟫_ℂ) l (𝓝 (6 * (∫ x, g x) * ⟪η, B ξ⟫_ℂ)))
    (A : 𝓗 →L[ℂ] 𝓗) (hA : M.CoarselyLocal A) : B * A = A * B := by
  obtain ⟨g, Y, hg, hY, hY', hcomm⟩ := M.exists_smearedBracket_commute s A hA
  let X i := (M.S.J i).toContinuousLinearMap ∘L M.smearedBracket i s g ∘L M.S.Λ i
  let Y' i := (M.S.J i).toContinuousLinearMap ∘L Y i ∘L M.S.Λ i
  let a : ℂ := 6 * (∫ x, g x)
  have ha : a ≠ 0 := mul_ne_zero (by norm_num) hg
  suffices h : (a • B) * A = A * (a • B) by
    simpa only [smul_mul_assoc, mul_smul_comm, smul_right_inj ha] using h
  refine mul_comm_of_tendsto_weak_of_tendsto_strongStar X Y' (a • B) A
    (fun η ξ ↦ by simpa only [smul_apply, inner_smul_right] using hB g η ξ) ?_ hY ?_ ?_
  · refine ⟨4 * M.R * M.C ^ 2 * (2 * Real.pi * M.R) ^ 3 * ‖g‖, ?_⟩
    filter_upwards [M.norm_smearedBracket_le s] with i hi
    refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hi g)) fun ξ ↦ ?_
    simp only [X, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometry.norm_map]
    exact ((M.smearedBracket i s g).le_opNorm _).trans
      (mul_le_mul (hi g) (M.S.toStageComparison.norm_Λ_apply_le i ξ) (norm_nonneg _)
        ((norm_nonneg _).trans (hi g)))
  · intro ξ
    have hΛ (i : ι) : (M.S.Λ i)† = (M.S.J i).toContinuousLinearMap := by
      rw [M.S.Λ_eq_adjoint, ContinuousLinearMap.adjoint_adjoint]
    simpa only [Y', ContinuousLinearMap.adjoint_comp, ← M.S.Λ_eq_adjoint, hΛ,
      ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, ContinuousLinearMap.star_eq_adjoint] using hY' ξ
  · filter_upwards [hcomm] with i hi
    ext ξ
    simp only [X, Y', mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, StageEmbedding.Λ_J_apply]
    exact congrArg (fun T : H i →L[ℂ] H i ↦ M.S.J i (T (M.S.Λ i ξ))) hi.eq

private theorem inner_central_im_eq_zero [l.NeBot] (s : ℤˣ) (ξ : M.dom) :
    (⟪(ξ : 𝓗), ((⁅M.L s 2, M.L s (-2)⁆ - (4 : ℂ) • M.L s 0) ξ : 𝓗)⟫_ℂ).im = 0 := by
  have h0 : (⟪(ξ : 𝓗), M.L s 0 ξ⟫_ℂ).im = 0 := by
    have h := M.inner_L_neg s 0 ξ ξ
    rw [neg_zero] at h
    have hi := inner_im_symm (𝕜 := ℂ) (ξ : 𝓗) (M.L s 0 ξ : 𝓗)
    rw [h] at hi
    change (⟪(ξ : 𝓗), M.L s 0 ξ⟫_ℂ).im = -(⟪(ξ : 𝓗), M.L s 0 ξ⟫_ℂ).im at hi
    linarith
  have hpos := M.inner_L_neg s 2 ξ (M.L s (-2) ξ)
  have hneg := M.inner_L_neg s (-2) ξ (M.L s 2 ξ)
  norm_num only [neg_neg] at hneg
  simp only [Ring.lie_def, LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    Submodule.coe_sub, Submodule.coe_smul, inner_sub_right, inner_smul_right, ← hpos, ← hneg,
    Complex.sub_im]
  have him (x : 𝓗) : (⟪x, x⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) x
  have h4 : (4 : ℂ).im = 0 := by norm_num
  simp only [Complex.mul_im, h4, him, h0, mul_zero, zero_mul, add_zero, sub_zero]

/-- An irreducible family of coarsely local operators forces the central coefficient to be a
real scalar on the common domain. `module: central-term-scalar.scalar` -/
theorem exists_central_scalar [l.NeBot] (s : ℤˣ)
    (hW : @IsMobiusWard ℂ (Module.End ℂ M.dom) _ LieRing.ofAssociativeRing
      LieAlgebra.ofAssociativeAlgebra (M.L s)) (𝒜 : Set (𝓗 →L[ℂ] 𝓗))
    (h𝒜 : ∀ T : 𝓗 →L[ℂ] 𝓗, (∀ A ∈ 𝒜, T * A = A * T) → ∃ z : ℂ, T = z • 1)
    (hloc : ∀ A ∈ 𝒜, M.CoarselyLocal A) :
    ∃ b : ℝ, ∀ ξ : M.dom, ((⁅M.L s 2, M.L s (-2)⁆ - (4 : ℂ) • M.L s 0) ξ : 𝓗) =
      ((6 * b : ℝ) : ℂ) • (ξ : 𝓗) := by
  obtain ⟨B, _, hBx, hB⟩ := M.exists_tendsto_smearedBracket s hW
  obtain ⟨z, hz⟩ := h𝒜 B fun A hA ↦ M.commute_central_limit s B hB A (hloc A hA)
  have heq (ξ : M.dom) : ((⁅M.L s 2, M.L s (-2)⁆ - (4 : ℂ) • M.L s 0) ξ : 𝓗) =
      (6 * z) • (ξ : 𝓗) := by
    have h := hBx ξ
    rw [hz, smul_apply, one_apply_eq_self] at h
    rw [← smul_smul, h, smul_smul, mul_inv_cancel₀ (by norm_num : (6 : ℂ) ≠ 0), one_smul]
  refine ⟨z.re, fun ξ ↦ ?_⟩
  by_cases hξ : (ξ : 𝓗) = 0
  · rw [heq, hξ, smul_zero, smul_zero]
  have hreal := M.inner_central_im_eq_zero s ξ
  rw [heq, inner_smul_right, inner_self_eq_norm_sq_to_K] at hreal
  have hre : (z.re : ℂ) = z := by
    have hcast : ((‖(ξ : 𝓗)‖ : ℝ) : ℂ) ^ 2 = ((‖(ξ : 𝓗)‖ ^ 2 : ℝ) : ℂ) :=
      (Complex.ofReal_pow ‖(ξ : 𝓗)‖ 2).symm
    change (((6 * z) * ((‖(ξ : 𝓗)‖ : ℝ) : ℂ) ^ 2) : ℂ).im = 0 at hreal
    rw [hcast, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add,
      Complex.mul_im] at hreal
    norm_num at hreal
    have him : z.im = 0 := hreal.resolve_right (fun h ↦ hξ (by rw [h]; rfl))
    exact Complex.ext (by simp) (by simpa using him.symm)
  rw [heq, Complex.ofReal_mul, Complex.ofReal_ofNat, hre]

end LocalModeSystem

end CftAnyons
