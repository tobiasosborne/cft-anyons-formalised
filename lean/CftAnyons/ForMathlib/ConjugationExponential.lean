/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.UnitaryExponential
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Conjugation with `exp (i t h)`

For a self-adjoint element `h` of a C⋆-algebra, conjugation with `exp (i t h)` preserves the norm.
Its derivative in `t` is the commutator with `i h`. If `B` commutes with a self-adjoint part `h₀` of
`h`, then the commutator of `B` with the conjugate of `A` equals in norm a function whose derivative
contains only the commutator with `h - h₀`. The conjugations with two elements are compared by
Duhamel's formula.
-/

@[expose] public section

open Complex (I)

namespace NormedSpace

variable {𝔄 : Type*} [CStarAlgebra 𝔄]

/-- The elements `exp (i t h)` and `exp (-i t h)` are inverse to each other. -/
theorem exp_I_smul_mul_exp_neg (h : 𝔄) (t : ℝ) :
    exp (((t : ℂ) * I) • h) * exp ((((-t : ℝ) : ℂ) * I) • h) = 1 := by
  let _ : NormedAlgebra ℚ 𝔄 := .restrictScalars ℚ ℂ _
  have e : (((-t : ℝ) : ℂ) * I) • h = -(((t : ℂ) * I) • h) := by
    rw [← neg_smul]; push_cast; ring_nf
  rw [e, ← exp_add_of_commute (Commute.neg_right (Commute.refl _)), add_neg_cancel, exp_zero]

/-- The elements `exp (-i t h)` and `exp (i t h)` are inverse to each other. -/
theorem exp_neg_mul_exp_I_smul (h : 𝔄) (t : ℝ) :
    exp ((((-t : ℝ) : ℂ) * I) • h) * exp (((t : ℂ) * I) • h) = 1 := by
  simpa only [neg_neg] using exp_I_smul_mul_exp_neg h (-t)

/-- Conjugation with `exp (i t h)` preserves the norm. -/
theorem norm_conj_exp {h : 𝔄} (hh : IsSelfAdjoint h) (x : 𝔄) (t : ℝ) :
    ‖exp (((t : ℂ) * I) • h) * x * exp ((((-t : ℝ) : ℂ) * I) • h)‖ = ‖x‖ := by
  refine (norm_conj_exp_le hh le_rfl t).antisymm ?_
  have h1 := norm_conj_exp_le hh
    (le_refl ‖exp (((t : ℂ) * I) • h) * x * exp ((((-t : ℝ) : ℂ) * I) • h)‖) (-t)
  rw [neg_neg] at h1
  convert h1 using 2
  simp only [mul_assoc, exp_neg_mul_exp_I_smul, mul_one]
  rw [← mul_assoc, exp_neg_mul_exp_I_smul, one_mul]

/-- The derivative of `exp (i t h)`, with the generator on the left. -/
theorem hasDerivAt_exp_I_smul (h : 𝔄) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ exp (((u : ℂ) * I) • h)) (I • h * exp (((t : ℂ) * I) • h)) t := by
  have e (u : ℝ) : ((u : ℂ) * I) • h = u • (I • h) := by rw [mul_smul, Complex.coe_smul]
  simp only [e]
  exact hasDerivAt_exp_smul_const' (I • h) t

/-- The derivative of `exp (i t h)`, with the generator on the right. -/
theorem hasDerivAt_exp_I_smul' (h : 𝔄) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ exp (((u : ℂ) * I) • h)) (exp (((t : ℂ) * I) • h) * I • h) t := by
  have e (u : ℝ) : ((u : ℂ) * I) • h = u • (I • h) := by rw [mul_smul, Complex.coe_smul]
  simp only [e]
  exact hasDerivAt_exp_smul_const (I • h) t

/-- The derivative of a conjugation with `exp (i θ(u) h)`, where the time `θ` and the conjugated
element depend on `u`. -/
theorem hasDerivAt_conj_exp (h : 𝔄) {θ : ℝ → ℝ} {x : ℝ → 𝔄} {c u : ℝ} {x' : 𝔄}
    (hθ : HasDerivAt θ c u) (hx : HasDerivAt x x' u) :
    HasDerivAt (fun v ↦ exp (((θ v : ℂ) * I) • h) * x v * exp ((((-θ v : ℝ) : ℂ) * I) • h))
      (exp (((θ u : ℂ) * I) • h) * (c • I • ⁅h, x u⁆ + x') *
        exp ((((-θ u : ℝ) : ℂ) * I) • h)) u := by
  have h1 := (hasDerivAt_exp_I_smul' h (θ u)).scomp u hθ
  have h2 := (hasDerivAt_exp_I_smul h (-θ u)).scomp u hθ.neg
  refine ((h1.mul hx).mul h2).congr_deriv ?_
  simp only [Function.comp_apply, Pi.mul_apply, Pi.neg_apply, Ring.lie_def, smul_sub, mul_add,
    add_mul, mul_sub, sub_mul, neg_smul, mul_neg, smul_mul_assoc, mul_smul_comm, mul_assoc]
  abel

/-- The derivative of the conjugation of a fixed element with `exp (i s u h)`. -/
theorem hasDerivAt_conj_exp_const (h A : 𝔄) (s u : ℝ) :
    HasDerivAt
      (fun v : ℝ ↦ exp ((((s * v : ℝ) : ℂ) * I) • h) * A * exp ((((-(s * v) : ℝ) : ℂ) * I) • h))
      (s • I • ⁅h, exp ((((s * u : ℝ) : ℂ) * I) • h) * A *
        exp ((((-(s * u) : ℝ) : ℂ) * I) • h)⁆) u := by
  have hθ : HasDerivAt (fun v ↦ s * v) s u := by simpa using (hasDerivAt_id u).const_mul s
  refine (hasDerivAt_conj_exp h hθ (hasDerivAt_const u A)).congr_deriv ?_
  have hl : Commute h (exp ((((s * u : ℝ) : ℂ) * I) • h)) :=
    ((Commute.refl h).smul_right _).exp_right
  have hr : Commute h (exp ((((-(s * u) : ℝ) : ℂ) * I) • h)) :=
    ((Commute.refl h).smul_right _).exp_right
  simp only [add_zero, Ring.lie_def, smul_sub, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  congr 3
  · simp only [← mul_assoc, hl.eq]
  · simp only [mul_assoc, hr.eq]

/-- **Moving frame.** Let `a u` be the conjugate of `A` with `exp (i s u h)`, and let `B` commute
with the self-adjoint element `h₀`. Then the commutator of `B` with `a u` has the norm of a function
whose derivative has the norm of the commutator of `B` with `[h - h₀, a u]`, up to the factor `|s|`.
-/
theorem exists_norm_lie_conj_exp_eq {h h₀ B : 𝔄} (h₀_sa : IsSelfAdjoint h₀) (hB : Commute B h₀)
    (A : 𝔄) (s : ℝ) {a : ℝ → 𝔄}
    (ha : ∀ u, a u =
      exp ((((s * u : ℝ) : ℂ) * I) • h) * A * exp ((((-(s * u) : ℝ) : ℂ) * I) • h)) :
    ∃ E E' : ℝ → 𝔄, (∀ u, HasDerivAt E (E' u) u) ∧ (∀ u, ‖E u‖ = ‖⁅B, a u⁆‖) ∧
      ∀ u, ‖E' u‖ = |s| * ‖⁅B, ⁅h - h₀, a u⁆⁆‖ := by
  have hθ (u : ℝ) : HasDerivAt (fun v ↦ -(s * v)) (-s) u := by
    simpa using ((hasDerivAt_id u).const_mul s).fun_neg
  have ha' (u : ℝ) : HasDerivAt a (s • I • ⁅h, a u⁆) u := by
    rw [funext ha]
    exact hasDerivAt_conj_exp_const h A s u
  have hF (u : ℝ) : HasDerivAt (fun v ↦ ⁅B, a v⁆) (s • I • ⁅B, ⁅h, a u⁆⁆) u := by
    simp only [Ring.lie_def B]
    refine (((ha' u).const_mul B).sub ((ha' u).mul_const B)).congr_deriv ?_
    simp only [mul_smul_comm, smul_mul_assoc, smul_sub]
  refine ⟨_, _, fun u ↦ hasDerivAt_conj_exp h₀ (hθ u) (hF u), fun u ↦ norm_conj_exp h₀_sa _ _,
    fun u ↦ ?_⟩
  have hj : ⁅h₀, ⁅B, a u⁆⁆ = ⁅B, ⁅h₀, a u⁆⁆ := by
    simp only [Ring.lie_def, mul_sub, sub_mul, ← mul_assoc, hB.eq]
    simp only [mul_assoc, hB.eq]
    abel
  have hd : ⁅B, ⁅h, a u⁆⁆ - ⁅B, ⁅h₀, a u⁆⁆ = ⁅B, ⁅h - h₀, a u⁆⁆ := by
    simp only [Ring.lie_def, mul_sub, sub_mul]
    abel
  rw [norm_conj_exp h₀_sa, hj, neg_smul, neg_add_eq_sub, ← smul_sub, ← smul_sub, hd, norm_smul,
    norm_smul, Complex.norm_I, one_mul, Real.norm_eq_abs]

/-- **Duhamel estimate.** The conjugates of `A` with `exp (i t h)` and `exp (i t h')` differ by at
most `|t|` times a bound of the commutators of `h' - h` with the conjugates for `h'` at the times
between `0` and `t`. -/
theorem norm_conj_exp_sub_conj_exp_le {h : 𝔄} (hh : IsSelfAdjoint h) (h' A : 𝔄) (t : ℝ) {C : ℝ}
    (hC : ∀ u ∈ Set.Ico (0 : ℝ) 1, ‖⁅h' - h, exp ((((t * u : ℝ) : ℂ) * I) • h') * A *
      exp ((((-(t * u) : ℝ) : ℂ) * I) • h')⁆‖ ≤ C) :
    ‖exp (((t : ℂ) * I) • h) * A * exp ((((-t : ℝ) : ℂ) * I) • h) -
      exp (((t : ℂ) * I) • h') * A * exp ((((-t : ℝ) : ℂ) * I) • h')‖ ≤ |t| * C := by
  have hθ (u : ℝ) : HasDerivAt (fun v ↦ t * (1 - v)) (-t) u := by
    simpa using ((hasDerivAt_id u).const_sub 1).const_mul t
  have hf (u : ℝ) := hasDerivAt_conj_exp h (hθ u) (hasDerivAt_conj_exp_const h' A t u)
  have key := norm_image_sub_le_of_norm_deriv_right_le_segment (a := 0) (b := 1) (C := |t| * C)
    (fun u _ ↦ (hf u).continuousAt.continuousWithinAt) (fun u _ ↦ (hf u).hasDerivWithinAt)
    (fun u hu ↦ ?_) 1 ⟨zero_le_one, le_rfl⟩
  · rw [norm_sub_rev]
    simpa using key
  · have hd (x : 𝔄) : ⁅h', x⁆ - ⁅h, x⁆ = ⁅h' - h, x⁆ := by
      simp only [Ring.lie_def, mul_sub, sub_mul]
      abel
    rw [norm_conj_exp hh, neg_smul, neg_add_eq_sub, ← smul_sub, ← smul_sub, hd, norm_smul,
      norm_smul, Complex.norm_I, one_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC u hu) (abs_nonneg t)

end NormedSpace
