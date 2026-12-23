/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.StripUnitary
public import CftAnyons.ForMathlib.ClosedRealSubspace
public import CftAnyons.ForMathlib.CfcSemilinear
public import CftAnyons.ForMathlib.ContinuousLinearMapBounds
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.StandardSubspace

/-! # The modular unitaries of a closed real subspace

Let `P` be the real orthogonal projection onto a closed real subspace `K` of a complex Hilbert
space. Its complex-linear part is `X = (P - i P i) / 2`, with `0 ≤ X ≤ 1`. If `K` is standard, then
`X` and `1 - X` are injective, and `((1 - X) / X) ^ (i t)` is the modular unitary of `K` at time
`t`. For the real projections `P` and `Q` onto `K` and `i K` the operator `R = P + Q` of Rieffel and
Van Daele (Pacific J. Math. 69 (1977), Definition 2.1) is `2 X`. -/

@[expose] public section

open Complex ContinuousLinearMap
open scoped ClosedSubmodule

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The complex-linear part `(P - i P i) / 2` of the real orthogonal projection `P` onto a closed
real subspace. `db: real-projection-linear-part` -/
noncomputable def realProjLinearPart (K : ClosedSubmodule ℝ H) : H →L[ℂ] H where
  toFun x := (2⁻¹ : ℝ) • (K.toSubmodule.starProjection x -
    I • K.toSubmodule.starProjection (I • x))
  map_add' x y := by simp only [smul_add, map_add]; module
  map_smul' c x := by
    have hI (y : H) : I • I • y = -y := by rw [smul_smul, I_mul_I, neg_one_smul]
    have hc (y : H) : c • y = c.re • y + c.im • I • y := by
      rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, re_add_im]
    have hIc (r : ℝ) (y : H) : I • r • y = r • I • y := smul_comm I r y
    simp only [RingHom.id_apply, hc, smul_add, smul_sub, map_add, map_smul, hIc, hI, map_neg,
      smul_neg]
    module
  cont := by fun_prop

/-- The modular unitary `((1 - X) / X) ^ (i t)` of a standard subspace, where `X` is the
complex-linear part of the real projection onto it. `db: modular-unitary` -/
noncomputable def modularUnitary (K : StandardSubspace H) (t : ℝ) : H →L[ℂ] H :=
  stripUnitary (1 - realProjLinearPart K.toClosedSubmodule) (-t) *
    stripUnitary (realProjLinearPart K.toClosedSubmodule) t

section LinearPart

variable (K : ClosedSubmodule ℝ H)

/-- The defining formula of the complex-linear part. `db: real-projection-linear-part` -/
theorem realProjLinearPart_apply (x : H) :
    realProjLinearPart K x = (2⁻¹ : ℝ) • (K.toSubmodule.starProjection x -
      I • K.toSubmodule.starProjection (I • x)) := rfl

/-- The real projection onto the symplectic complement. `db: symplectic-complement` -/
theorem starProjection_symplComp_apply (x : H) :
    K.symplComp.toSubmodule.starProjection x = x + I • K.toSubmodule.starProjection (I • x) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · refine ClosedSubmodule.mem_symplComp_iff.mpr fun y hy ↦ ?_
    have h := K.toSubmodule.starProjection_inner_eq_zero (I • x) y hy
    rw [real_inner_comm, ClosedSubmodule.inner_real_eq_re_inner, inner_sub_right,
      inner_smul_right] at h
    rw [inner_add_right, inner_smul_right]
    simp at h ⊢
    linarith
  · intro w hw
    have h := ClosedSubmodule.mem_symplComp_iff.mp hw _
      (K.toSubmodule.starProjection_apply_mem (I • x))
    rw [ClosedSubmodule.inner_real_eq_re_inner, sub_add_cancel_left, inner_neg_left,
      inner_smul_left]
    simp [h]

/-- The linear part for the symplectic complement. `db: real-projection-linear-part` -/
theorem realProjLinearPart_symplComp :
    realProjLinearPart K.symplComp = 1 - realProjLinearPart K := by
  ext x
  have hI (y : H) : I • I • y = -y := by rw [smul_smul, I_mul_I, neg_one_smul]
  simp only [realProjLinearPart_apply, starProjection_symplComp_apply, sub_apply,
    one_apply_eq_self, hI, map_neg, smul_add, smul_neg]
  module

private theorem re_inner_starProjection_self (x : H) :
    (inner ℂ (K.toSubmodule.starProjection x) x).re = ‖K.toSubmodule.starProjection x‖ ^ 2 := by
  have h := K.toSubmodule.inner_starProjection_left_eq_right (K.toSubmodule.starProjection x) x
  rw [Submodule.starProjection_eq_self_iff.mpr (K.toSubmodule.starProjection_apply_mem x),
    real_inner_self_eq_norm_sq] at h
  exact h

private theorem inner_realProjLinearPart_self (x : H) :
    inner ℂ (realProjLinearPart K x) x = ((2⁻¹ * (‖K.toSubmodule.starProjection x‖ ^ 2 +
      ‖K.toSubmodule.starProjection (I • x)‖ ^ 2) : ℝ) : ℂ) := by
  have h1 := re_inner_starProjection_self K x
  have h2 := re_inner_starProjection_self K (I • x)
  have h3 := K.toSubmodule.inner_starProjection_left_eq_right x (I • x)
  rw [ClosedSubmodule.inner_real_eq_re_inner, ClosedSubmodule.inner_real_eq_re_inner,
    ← inner_conj_symm x, conj_re, inner_smul_right] at h3
  rw [inner_smul_right] at h2
  rw [realProjLinearPart_apply, ← Complex.coe_smul, inner_smul_left, inner_sub_left,
    inner_smul_left]
  apply Complex.ext
  · rw [ofReal_re, ← h1, ← h2]
    simp
  · rw [ofReal_im]
    simp at h3 ⊢
    linarith

/-- The linear part of a real projection is nonnegative. `db: real-projection-linear-part` -/
theorem realProjLinearPart_nonneg : 0 ≤ realProjLinearPart K := by
  rw [nonneg_iff_isPositive, isPositive_iff_complex]
  intro x
  rw [inner_realProjLinearPart_self]
  exact ⟨rfl, by rw [RCLike.re_to_complex, ofReal_re]; positivity⟩

/-- The linear part of a real projection is at most `1`. `db: real-projection-linear-part` -/
theorem realProjLinearPart_le_one : realProjLinearPart K ≤ 1 := by
  rw [← sub_nonneg, ← realProjLinearPart_symplComp]
  exact realProjLinearPart_nonneg _

/-- The linear part of the projection onto a standard subspace is injective.
`db: real-projection-linear-part` -/
theorem realProjLinearPart_injective (K : StandardSubspace H) :
    Function.Injective (realProjLinearPart K.toClosedSubmodule) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  have h := inner_realProjLinearPart_self K.toClosedSubmodule x
  rw [hx, inner_zero_left, eq_comm, ofReal_eq_zero] at h
  have h1 : K.toClosedSubmodule.toSubmodule.starProjection x = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff]
    nlinarith [sq_nonneg ‖K.toClosedSubmodule.toSubmodule.starProjection x‖,
      sq_nonneg ‖K.toClosedSubmodule.toSubmodule.starProjection (I • x)‖]
  have h2 : K.toClosedSubmodule.toSubmodule.starProjection (I • x) = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff]
    nlinarith [sq_nonneg ‖K.toClosedSubmodule.toSubmodule.starProjection x‖,
      sq_nonneg ‖K.toClosedSubmodule.toSubmodule.starProjection (I • x)‖]
  have hk (k : H) (hk : k ∈ K.toClosedSubmodule) : inner ℂ k x = 0 := by
    have h3 := K.toClosedSubmodule.toSubmodule.starProjection_inner_eq_zero x k hk
    have h4 := K.toClosedSubmodule.toSubmodule.starProjection_inner_eq_zero (I • x) k hk
    rw [real_inner_comm, ClosedSubmodule.inner_real_eq_re_inner, h1, sub_zero] at h3
    rw [real_inner_comm, ClosedSubmodule.inner_real_eq_re_inner, h2, sub_zero,
      inner_smul_right] at h4
    exact Complex.ext h3 (by simpa using h4)
  refine K.dense_span.eq_zero_of_inner_right ℂ fun v hv ↦ ?_
  induction hv using Submodule.span_induction with
  | mem k hk' => exact hk k hk'
  | zero => exact inner_zero_left _
  | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
  | smul a v _ hv => rw [inner_smul_left, hv, mul_zero]

/-- The complement of the linear part of the projection onto a standard subspace is injective.
`db: real-projection-linear-part` -/
theorem one_sub_realProjLinearPart_injective (K : StandardSubspace H) :
    Function.Injective (1 - realProjLinearPart K.toClosedSubmodule : H →L[ℂ] H) := by
  rw [← realProjLinearPart_symplComp]
  exact realProjLinearPart_injective K.symplComp

end LinearPart

section Intertwining

/-- **Semilinear intertwiners carry strip unitaries to strip unitaries.** Let `A` be linear or
antilinear with `A X = Y A` for self-adjoint `X`, `Y` and injective `X`. Then `A` carries the strip
unitary of `X` at time `t` to that of `Y` at time `t'`, where `t' = t` in the linear case and
`t' = -t` in the antilinear case. `db: strip-unitary` -/
private theorem map_stripUnitary_apply {σ : ℂ →+* ℂ} (hσ : Continuous σ) {X Y : H →L[ℂ] H}
    (hX : IsSelfAdjoint X) (hi : Function.Injective X) (hY : IsSelfAdjoint Y) (A : H →SL[σ] H)
    (h : ∀ x, A (X x) = Y (A x)) {t t' : ℝ}
    (ht : ∀ r : ℝ, σ (exp (-(t * r) * I)) = exp (-(t' * r) * I)) (x : H) :
    A (stripUnitary X t x) = stripUnitary Y t' (A x) := by
  refine congrFun (Continuous.ext_on (hX.denseRange_of_injective hi)
    (f := fun x ↦ A (stripUnitary X t x)) (g := fun x ↦ stripUnitary Y t' (A x))
    (by fun_prop) (by fun_prop) ?_) x
  rintro _ ⟨v, rfl⟩
  have hc (s : ℝ) := continuous_stripUnitary_symbol s
  have h1 := DFunLike.congr_fun (stripUnitary_comp X t (exists_stripUnitary X t)) v
  have h2 := DFunLike.congr_fun (stripUnitary_comp Y t' (exists_stripUnitary Y t')) (A v)
  rw [ContinuousLinearMap.comp_apply] at h1 h2
  change A (stripUnitary X t (X v)) = stripUnitary Y t' (A (X v))
  rw [h1, h, h2, map_cfc_apply_of_semiconj hσ hX hY A h (hc t).continuousOn (hc t).continuousOn]
  refine DFunLike.congr_fun (cfc_congr fun z hz ↦ ?_) (A v)
  simp only [map_mul, ht]
  rw [hY.mem_spectrum_eq_re hz, Complex.map_ofReal_of_continuous hσ]

/-- A linear intertwiner of `X` and `Y` intertwines their strip unitaries. `db: strip-unitary` -/
theorem mul_stripUnitary_of_semiconj {X Y A : H →L[ℂ] H} (hX : IsSelfAdjoint X)
    (hi : Function.Injective X) (hY : IsSelfAdjoint Y) (h : A * X = Y * A) (t : ℝ) :
    A * stripUnitary X t = stripUnitary Y t * A :=
  ext fun x ↦ map_stripUnitary_apply (σ := .id ℂ) continuous_id hX hi hY A (DFunLike.congr_fun h)
    (fun _ ↦ rfl) x

/-- An operator that commutes with `X` commutes with its strip unitaries. `db: strip-unitary` -/
theorem commute_stripUnitary {X A : H →L[ℂ] H} (hX : IsSelfAdjoint X)
    (hi : Function.Injective X) (h : Commute A X) (t : ℝ) : Commute A (stripUnitary X t) :=
  mul_stripUnitary_of_semiconj hX hi hX h t

/-- An antilinear intertwiner of `X` and `Y` reverses the time of the strip unitaries.
`db: strip-unitary` -/
theorem map_stripUnitary_of_antilinear {X Y : H →L[ℂ] H} (hX : IsSelfAdjoint X)
    (hi : Function.Injective X) (hY : IsSelfAdjoint Y) (B : H →SL[starRingEnd ℂ] H)
    (h : ∀ x, B (X x) = Y (B x)) (t : ℝ) (x : H) :
    B (stripUnitary X t x) = stripUnitary Y (-t) (B x) :=
  map_stripUnitary_apply continuous_conj hX hi hY B h (fun r ↦ by
    rw [← exp_conj]; congr 1; simp) x

end Intertwining

end CftAnyons
