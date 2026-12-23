/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import Mathlib.Analysis.InnerProductSpace.StarOrder
import CftAnyons.ForMathlib.VonNeumannAlgebra
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range

/-!
# Projections of a von Neumann algebra from its self-adjoint elements

The projection onto the closure of the range of an element of a von Neumann algebra lies in the
algebra. Applied to the positive part of `x - δ` it gives a nonzero projection of the algebra on
whose range `x` is at least `δ`, whenever `x` is not at most `δ`. No spectral projections are
needed.
-/

@[expose] public section

open ContinuousLinearMap
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- The quadratic form of a difference with a real scalar. -/
theorem ContinuousLinearMap.reApplyInnerSelf_sub_algebraMap (x : H →L[ℂ] H) (δ : ℝ) (ξ : H) :
    (x - algebraMap ℝ (H →L[ℂ] H) δ).reApplyInnerSelf ξ = x.reApplyInnerSelf ξ - δ * ‖ξ‖ ^ 2 := by
  have : (⟪δ • ξ, ξ⟫_ℂ).re = δ * ‖ξ‖ ^ 2 := by
    rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
    exact congrArg (δ * ·) (inner_self_eq_norm_sq (𝕜 := ℂ) ξ)
  simp only [reApplyInnerSelf_apply, Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply,
    one_apply_eq_self, inner_sub_left, map_sub]
  exact congrArg (_ - ·) this

/-- A self-adjoint operator is at most a real scalar if its quadratic form is. -/
theorem ContinuousLinearMap.le_algebraMap_of_reApplyInnerSelf_le {x : H →L[ℂ] H}
    (hx : IsSelfAdjoint x) {r : ℝ} (h : ∀ ξ, x.reApplyInnerSelf ξ ≤ r * ‖ξ‖ ^ 2) :
    x ≤ algebraMap ℝ (H →L[ℂ] H) r := by
  rw [← sub_nonneg, nonneg_iff_isPositive, isPositive_def']
  refine ⟨(IsSelfAdjoint.algebraMap _ (.all _)).sub hx, fun ξ ↦ ?_⟩
  have := reApplyInnerSelf_sub_algebraMap x r ξ
  rw [← neg_sub, reApplyInnerSelf_apply, neg_apply, inner_neg_left, map_neg,
    ← reApplyInnerSelf_apply] at this
  linarith [h ξ]

namespace VonNeumannAlgebra

variable (M : VonNeumannAlgebra H)

/-- A continuous real function of an element of a von Neumann algebra lies in the algebra. -/
theorem cfc_real_mem (φ : ℝ → ℝ) {x : H →L[ℂ] H} (hx : x ∈ M) : cfc φ x ∈ M := by
  have : IsClosed (M.toStarSubalgebra : Set (H →L[ℂ] H)) := M.isClosed
  exact cfc_mem (𝕜' := ℂ) (s := M.toStarSubalgebra) φ hx

/-- The projection onto the closure of the range of an element of a von Neumann algebra lies in the
algebra. -/
theorem starProjection_topologicalClosure_range_mem {T : H →L[ℂ] H} (hT : T ∈ M) :
    T.range.topologicalClosure.starProjection ∈ M := by
  refine (IsStarProjection.mem_iff isStarProjection_starProjection M).2 fun y hy ↦ ?_
  rw [Submodule.range_starProjection]
  refine fun ξ hξ ↦ map_mem_closure y.continuous hξ ?_
  rintro _ ⟨η, rfl⟩
  exact ⟨y η, congr($(mem_commutant_iff.1 hy T hT) η)⟩

/-- If a self-adjoint element `x` of a von Neumann algebra is not at most `δ > 0`, then the algebra
contains a nonzero projection `f` such that `x` is at least `δ` on the range of `f`. The
range of `f` lies in the closed range of `x`: whatever annihilates `x` from the left annihilates
`f`. -/
theorem exists_isStarProjection_le_inner {x : H →L[ℂ] H} (hx : x ∈ M) (hx' : IsSelfAdjoint x)
    {δ : ℝ} (hδ : 0 < δ) {ζ : H} (hζ : δ * ‖ζ‖ ^ 2 < x.reApplyInnerSelf ζ) :
    ∃ f ∈ M, IsStarProjection f ∧ f ≠ 0 ∧
      (∀ ξ, f ξ = ξ → δ * ‖ξ‖ ^ 2 ≤ x.reApplyInnerSelf ξ) ∧
      ∀ e : H →L[ℂ] H, e * x = 0 → e * f = 0 := by
  let φ (s : ℝ) : ℝ := max (s - δ) 0
  have hφ : Continuous φ := by fun_prop
  let T := cfc φ x
  have hTM : T ∈ M := M.cfc_real_mem φ hx
  have hTs : IsSelfAdjoint T := cfc_predicate φ x
  have hx1 : cfc (fun s : ℝ ↦ s - δ) x = x - algebraMap ℝ _ δ := by
    rw [cfc_sub (fun s : ℝ ↦ s) (fun _ ↦ δ) x, cfc_id' ℝ x, cfc_const δ x]
  have hT : T ≠ 0 := by
    intro h
    have h₁ : x - algebraMap ℝ (H →L[ℂ] H) δ ≤ T := by
      rw [← hx1]
      exact cfc_mono fun s _ ↦ le_max_left _ _
    rw [h, le_def, zero_sub] at h₁
    have h₂ := h₁.re_inner_nonneg_left ζ
    rw [neg_apply, inner_neg_left, map_neg, ← reApplyInnerSelf_apply,
      reApplyInnerSelf_sub_algebraMap] at h₂
    linarith
  let f := T.range.topologicalClosure.starProjection
  have hfT (η : H) : f (T η) = T η := Submodule.starProjection_eq_self_iff.2
    (T.range.le_topologicalClosure ⟨η, rfl⟩)
  refine ⟨f, M.starProjection_topologicalClosure_range_mem hTM, isStarProjection_starProjection,
    fun h ↦ hT (ContinuousLinearMap.ext fun η ↦ by rw [← hfT, h]; rfl), fun ξ hξ ↦ ?_,
    fun e he ↦ ?_⟩
  · have hmem : ξ ∈ closure (T.range : Set H) := Submodule.starProjection_eq_self_iff.1 hξ
    refine closure_minimal (t := {ξ | δ * ‖ξ‖ ^ 2 ≤ x.reApplyInnerSelf ξ}) ?_
      (isClosed_le (by fun_prop) x.reApplyInnerSelf_continuous) hmem
    rintro _ ⟨η, rfl⟩
    have h₁ : 0 ≤ T * (x - algebraMap ℝ (H →L[ℂ] H) δ) * T := by
      rw [← hx1, ← cfc_mul φ _ x, ← cfc_mul _ φ x]
      exact cfc_nonneg fun s _ ↦ by
        rcases le_total s δ with h | h
        · simp [φ, h]
        · have : 0 ≤ s - δ := sub_nonneg.2 h
          simp only [φ, max_eq_left this]
          positivity
    have h₂ := (nonneg_iff_isPositive.1 h₁).re_inner_nonneg_left η
    rw [mul_assoc, mul_apply_eq_comp, ← hTs.star_eq, star_eq_adjoint, adjoint_inner_left,
      ← star_eq_adjoint, hTs.star_eq, mul_apply_eq_comp, ← reApplyInnerSelf_apply,
      reApplyInnerSelf_sub_algebraMap] at h₂
    exact sub_nonneg.1 h₂
  · have hT' : T = x * cfc (fun s ↦ φ s / max s δ) x := by
      have hψ : Continuous fun s ↦ φ s / max s δ :=
        hφ.div (by fun_prop) fun s ↦ (hδ.trans_le (le_max_right _ _)).ne'
      conv_rhs => enter [1]; rw [← cfc_id' ℝ x]
      rw [← cfc_mul (fun s ↦ s) _ x continuousOn_id hψ.continuousOn]
      refine congrArg (cfc · x) (funext fun s ↦ ?_)
      rcases le_total s δ with h | h
      · simp [φ, h]
      · rw [max_eq_left h, mul_div_cancel₀ _ (hδ.trans_le h).ne']
    have heT : e * T = 0 := by rw [hT', ← mul_assoc, he, zero_mul]
    refine ContinuousLinearMap.ext fun η ↦ ?_
    have hmem : f η ∈ closure (T.range : Set H) :=
      Submodule.starProjection_apply_mem T.range.topologicalClosure η
    refine closure_minimal (t := {ξ | e ξ = 0}) ?_
      (isClosed_eq e.continuous continuous_const) hmem
    rintro _ ⟨η, rfl⟩
    exact congr($heT η)

end VonNeumannAlgebra
