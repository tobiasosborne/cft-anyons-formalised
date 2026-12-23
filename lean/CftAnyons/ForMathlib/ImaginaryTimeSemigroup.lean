/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import CftAnyons.ForMathlib.UpperHalfPlaneUniqueness
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.ReImTopology

/-!
# One-parameter groups at imaginary time

Let `T z` be bounded operators for `0 ≤ Im z` whose orbits are continuous there and holomorphic
inside. Relations between the operators `T a` with real `a` pass to the imaginary axis, by the
uniqueness of the continuation.

## Main results

* `ContinuousLinearMap.apply_add_mul_I`: a one-parameter group becomes a semigroup.
* `ContinuousLinearMap.isSelfAdjoint_apply_mul_I`: a unitary group becomes self-adjoint.
* `ContinuousLinearMap.mul_apply_mul_I_mul`: a scaling relation stays the same.
-/

public section

open Complex Set
open scoped InnerProductSpace

namespace ContinuousLinearMap

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {T : ℂ → E →L[ℂ] E}

/-- If the operators `T a` with real `a` are a one-parameter group, the operators `T (x * I)` with
`x ≥ 0` are a semigroup. -/
theorem apply_add_mul_I (hT : ∀ ξ, DiffContOnCl ℂ (fun z ↦ T z ξ) {z | 0 < z.im})
    (hadd : ∀ a b : ℝ, T (a + b : ℝ) = T a * T b) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    T ((x + y : ℝ) * I) = T (x * I) * T (y * I) := by
  have h1 (s : ℝ) (ξ : E) : T (x * I + s) ξ = T (x * I) (T s ξ) :=
    eq_mul_I_of_forall_ofReal_eq (f := fun z ↦ T (z + s) ξ) (g := fun z ↦ T z (T s ξ))
      ((hT ξ).comp (Differentiable.diffContOnCl (by fun_prop)) fun z hz ↦ by simpa using hz)
      (hT _) (fun a ↦ by simpa using congr($(hadd a s) ξ)) hx
  ext ξ
  have h2 := eq_mul_I_of_forall_ofReal_eq (f := fun z ↦ T (x * I + z) ξ)
    (g := fun z ↦ T (x * I) (T z ξ))
    ((hT ξ).comp (Differentiable.diffContOnCl (by fun_prop))
      fun z (hz : 0 < z.im) ↦ by simpa using add_pos_of_nonneg_of_pos hx hz)
    ((T (x * I)).differentiable.comp_diffContOnCl (hT ξ)) (fun s ↦ h1 s ξ) hy
  simpa [add_mul] using h2

/-- A relation `A * T a * B = T' (r * a)` for real `a`, with `r > 0`, holds on the imaginary
axis. -/
theorem mul_apply_mul_I_mul {T' : ℂ → E →L[ℂ] E}
    (hT : ∀ ξ, DiffContOnCl ℂ (fun z ↦ T z ξ) {z | 0 < z.im})
    (hT' : ∀ ξ, DiffContOnCl ℂ (fun z ↦ T' z ξ) {z | 0 < z.im}) {A B : E →L[ℂ] E} {r : ℝ}
    (hr : 0 < r) (h : ∀ a : ℝ, A * T a * B = T' (r * a : ℝ)) {y : ℝ} (hy : 0 ≤ y) :
    A * T (y * I) * B = T' ((r * y : ℝ) * I) := by
  ext ξ
  have h1 := eq_mul_I_of_forall_ofReal_eq (f := fun z ↦ A (T z (B ξ))) (g := fun z ↦ T' (r * z) ξ)
    (A.differentiable.comp_diffContOnCl (hT _))
    ((hT' ξ).comp (Differentiable.diffContOnCl (by fun_prop))
      fun z (hz : 0 < z.im) ↦ by simpa using mul_pos hr hz)
    (fun a ↦ by simpa using congr($(h a) ξ)) hy
  simpa [mul_assoc] using h1

end NormedSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : ℂ → H →L[ℂ] H}

/-- If `T (-a)` is the adjoint of `T a` for every real `a`, the operators `T (y * I)` with `y ≥ 0`
are self-adjoint. -/
theorem isSelfAdjoint_apply_mul_I (hT : ∀ ξ, DiffContOnCl ℂ (fun z ↦ T z ξ) {z | 0 < z.im})
    (hstar : ∀ a : ℝ, star (T a) = T (-a : ℝ)) {y : ℝ} (hy : 0 ≤ y) :
    IsSelfAdjoint (T (y * I)) := by
  rw [isSelfAdjoint_iff_isSymmetric]
  intro ξ η
  have hf : DiffContOnCl ℂ (fun z ↦ ⟪η, T z ξ⟫_ℂ) {z | 0 < z.im} :=
    (innerSL ℂ η).differentiable.comp_diffContOnCl (hT ξ)
  have hm : ∀ z ∈ {z : ℂ | 0 < z.im}, -(starRingEnd ℂ z) ∈ {z : ℂ | 0 < z.im} :=
    fun z hz ↦ by simpa using hz
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hg : DiffContOnCl ℂ (fun z ↦ ⟪T (-(starRingEnd ℂ z)) ξ, η⟫_ℂ) {z | 0 < z.im} := by
    have he : (fun z ↦ ⟪T (-(starRingEnd ℂ z)) ξ, η⟫_ℂ) =
        starRingEnd ℂ ∘ (fun z ↦ ⟪η, T (-z) ξ⟫_ℂ) ∘ starRingEnd ℂ := by
      ext z
      simp
    refine ⟨fun z hz ↦ ?_, ?_⟩
    · rw [he]
      refine (differentiableAt_conj_conj_iff.2 ?_).differentiableWithinAt
      exact (hf.differentiableAt ho (hm z hz)).comp (starRingEnd ℂ z) differentiableAt_id.neg
    · have hcont : ContinuousOn (fun z : ℂ ↦ -(starRingEnd ℂ z)) (closure {z | 0 < z.im}) := by
        fun_prop
      rw [he]
      exact continuous_conj.comp_continuousOn
        (hf.continuousOn.comp hcont (MapsTo.closure_of_continuousOn hm hcont))
  have h := eq_mul_I_of_forall_ofReal_eq hg (g := fun z ↦ ⟪ξ, T z η⟫_ℂ)
    ((innerSL ℂ ξ).differentiable.comp_diffContOnCl (hT η)) (fun a ↦ ?_) hy
  · simpa using h
  · have h1 : T (-(starRingEnd ℂ (a : ℂ))) = star (T a) := by rw [hstar]; simp
    rw [h1, star_eq_adjoint, adjoint_inner_left]

end ContinuousLinearMap
