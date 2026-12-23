/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.FiniteOperatorAlgebra
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

/-!
# The change of variable `2x / (1 + x²)` for self-adjoint operators

It takes all self-adjoint operators to contractions, and every self-adjoint contraction `b` is of
the form `2c / (1 + c²)` with `c` in the functional calculus of `b`.
-/

@[expose] public section

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every self-adjoint contraction `b` is `2c / (1 + c²)` for a self-adjoint `c` that commutes with
everything that commutes with `b`. -/
theorem exists_two_smul_eq_mul_one_add_sq {b : H →L[ℂ] H} (hb : IsSelfAdjoint b) (hb1 : ‖b‖ ≤ 1) :
    ∃ c : H →L[ℂ] H, IsSelfAdjoint c ∧ (∀ a, Commute a b → Commute a c) ∧
      (2 : ℂ) • c = b * (1 + c * c) := by
  have hs (t : ℝ) (ht : t ∈ spectrum ℝ b) : 0 ≤ 1 - t ^ 2 := by
    have h : ‖t‖ ≤ 1 := (spectrum.norm_le_norm_mul_of_mem ht).trans
      ((mul_le_of_le_one_right (norm_nonneg _) norm_id_le).trans hb1)
    rw [Real.norm_eq_abs] at h
    nlinarith [abs_nonneg t, sq_abs t]
  let g (t : ℝ) : ℝ := t / (1 + √(1 - t ^ 2))
  have hd (t : ℝ) : 1 + √(1 - t ^ 2) ≠ 0 := by positivity
  have hg : Continuous g := by
    refine continuous_id.div (by fun_prop) hd
  have hg2 (t : ℝ) (ht : t ∈ spectrum ℝ b) : 2 * g t = t * (1 + g t * g t) := by
    have h := Real.sq_sqrt (hs t ht)
    have := hd t
    simp only [g]
    field_simp
    linear_combination (-t) * h
  refine ⟨cfc g b, cfc_predicate g b, fun a ha ↦ (ha.symm.cfc_real g).symm, ?_⟩
  have h2 : (2 : ℂ) • cfc g b = cfc (fun t ↦ 2 * g t) b := by
    rw [cfc_const_mul 2 g b hg.continuousOn]
    ext x
    simp [two_smul]
  rw [h2, cfc_congr hg2, cfc_mul (fun t ↦ t) _ b continuousOn_id (by fun_prop), cfc_id' ℝ b,
    cfc_add (a := b) (fun _ ↦ (1 : ℝ)) (fun t ↦ g t * g t) (by fun_prop) (by fun_prop),
    cfc_const_one ℝ b, cfc_mul g g b hg.continuousOn hg.continuousOn]

end ContinuousLinearMap

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- For a self-adjoint `x` in a finite-dimensional star subalgebra also the inverse `r` of `1 + x²`
and the self-adjoint contraction `2rx` are in the subalgebra. -/
theorem StarSubalgebra.exists_inverse_one_add_sq (D : StarSubalgebra ℂ (K →L[ℂ] K))
    {x : K →L[ℂ] K} (hx : x ∈ D) (hs : IsSelfAdjoint x) :
    ∃ r T : K →L[ℂ] K, T ∈ D ∧ IsSelfAdjoint T ∧ ‖T‖ ≤ 1 ∧ ‖r‖ ≤ 1 ∧
      r * (1 + x * x) = 1 ∧ T = (2 : ℂ) • (r * x) := by
  let f (t : ℝ) : ℝ := (1 + t ^ 2)⁻¹
  have hd (t : ℝ) : 1 + t ^ 2 ≠ 0 := by positivity
  have hf : Continuous f := Continuous.inv₀ (by fun_prop) hd
  refine ⟨cfc f x, cfc (fun t ↦ 2 * (f t * t)) x, D.cfc_mem_of_finiteDimensional _ hx,
    cfc_predicate _ x, norm_cfc_le zero_le_one fun t _ ↦ ?_, norm_cfc_le zero_le_one fun t _ ↦ ?_,
    ?_, ?_⟩
  · have h : 0 < 1 + t ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_le]
    simp only [f]
    constructor <;> field_simp <;> nlinarith [sq_nonneg (t + 1), sq_nonneg (t - 1)]
  · rw [Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])
  · have h1 : 1 + x * x = cfc (fun t : ℝ ↦ 1 + t * t) x := by
      rw [cfc_add (a := x) (fun _ ↦ (1 : ℝ)) (fun t ↦ t * t) (by fun_prop) (by fun_prop),
        cfc_const_one ℝ x, cfc_mul (fun t ↦ t) (fun t ↦ t) x, cfc_id' ℝ x]
    rw [h1, ← cfc_mul f _ x hf.continuousOn (by fun_prop), ← cfc_const_one ℝ x]
    refine cfc_congr fun t _ ↦ ?_
    simp only [f]
    rw [← sq, inv_mul_cancel₀ (hd t)]
  · rw [cfc_const_mul 2 _ x (by fun_prop), cfc_mul f (fun t ↦ t) x hf.continuousOn, cfc_id' ℝ x]
    ext v
    simp [two_smul]
