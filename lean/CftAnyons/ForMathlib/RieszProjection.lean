/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Algebra.Star.StarProjection

/-!
# The Riesz projection of a self-adjoint operator in finite dimension

Let `T` be a self-adjoint operator on a finite-dimensional complex Hilbert space without an
eigenvalue on the circle `|w| = ρ`. The normalised circle integral of the resolvent `(w - T)⁻¹` is
the orthogonal projection onto the span of the eigenvectors with eigenvalues inside the circle. It
commutes with `T`, and the integral of `w (w - T)⁻¹` is `T` times this projection.

The file also contains two general facts on circle integrals: they commute with continuous linear
maps, and with series that are dominated by a summable sequence.
-/

@[expose] public section

open Metric Complex
open scoped InnerProductSpace Real

section CircleIntegral

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G]
  [NormedSpace ℂ G] {c : ℂ} {R : ℝ}

/-- Continuous linear maps commute with circle integrals. -/
theorem ContinuousLinearMap.circleIntegral_comp_comm [CompleteSpace F] [CompleteSpace G]
    (L : F →L[ℂ] G) {f : ℂ → F} (hf : CircleIntegrable f c R) :
    ∮ w in C(c, R), L (f w) = L (∮ w in C(c, R), f w) := by
  rw [circleIntegral, circleIntegral, ← L.intervalIntegral_comp_comm hf.out]
  simp only [map_smul]

/-- A series of continuous functions that is dominated by a summable sequence on a circle can be
integrated term by term. -/
theorem circleIntegral.hasSum_integral [CompleteSpace F] (hR : 0 ≤ R) {f : ℕ → ℂ → F} {g : ℂ → F}
    {b : ℕ → ℝ} (hb : Summable b) (hf : ∀ i, ContinuousOn (f i) (sphere c R))
    (hfb : ∀ i, ∀ w ∈ sphere c R, ‖f i w‖ ≤ b i) (hg : ∀ w ∈ sphere c R, HasSum (f · w) (g w)) :
    HasSum (fun i ↦ ∮ w in C(c, R), f i w) (∮ w in C(c, R), g w) := by
  have h := (tendstoUniformlyOn_tsum hb hfb).tendsto_circleIntegral_of_continuousOn hR
    (.of_forall fun s ↦ continuousOn_finsetSum s fun i _ ↦ hf i)
  rw [circleIntegral.integral_congr hR fun w hw ↦ (hg w hw).tsum_eq] at h
  refine h.congr fun s ↦ ?_
  exact circleIntegral.integral_fun_sum fun i _ ↦ (hf i).circleIntegrable hR

end CircleIntegral

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E]

section Normed

variable [NormedSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E} {ρ : ℝ}

/-- The resolvent is continuous on every set where it exists. -/
theorem continuousOn_inverse_smul_one_sub {s : Set ℂ} (hu : ∀ w ∈ s, IsUnit (w • 1 - T)) :
    ContinuousOn (fun w : ℂ ↦ Ring.inverse (w • 1 - T)) s := fun w hw ↦ by
  obtain ⟨u, hu⟩ := hu w hw
  have h := NormedRing.inverse_continuousAt u
  rw [hu] at h
  exact (ContinuousAt.comp (f := fun w : ℂ ↦ w • (1 : E →L[ℂ] E) - T) h
    (by fun_prop)).continuousWithinAt

/-- The normalised circle integral of the resolvent acts on an eigenvector as `1` or `0`, as the
eigenvalue lies inside or outside the circle. -/
theorem circleIntegral_inverse_apply (hρ : 0 < ρ) (hu : ∀ w ∈ sphere (0 : ℂ) ρ, IsUnit (w • 1 - T))
    {z : ℂ} {y : E} (hy : T y = z • y) :
    ((2 * π * I : ℂ)⁻¹ • ∮ w in C(0, ρ), Ring.inverse (w • 1 - T)) y =
      (if ‖z‖ < ρ then 1 else 0 : ℂ) • y := by
  rcases eq_or_ne y 0 with rfl | h0
  · simp
  have hne : ∀ w ∈ sphere (0 : ℂ) ρ, w - z ≠ 0 := by
    intro w hw h
    have h' := congr($(Ring.inverse_mul_cancel _ (hu w hw)) y)
    have h1 : (w • 1 - T) y = 0 := by simp [hy, ← sub_smul, h]
    rw [mul_apply_eq_comp, h1, map_zero, one_apply_eq_self] at h'
    exact h0 h'.symm
  have hinv : ∀ w ∈ sphere (0 : ℂ) ρ, Ring.inverse (w • 1 - T) y = (w - z)⁻¹ • y := by
    intro w hw
    have h : (w • 1 - T) y = (w - z) • y := by simp [hy, sub_smul]
    have h' := congr($(Ring.inverse_mul_cancel _ (hu w hw)) y)
    rw [mul_apply_eq_comp, h, map_smul, one_apply_eq_self] at h'
    rw [← h', smul_smul, inv_mul_cancel₀ (hne w hw), one_smul, h']
  have hint : (∮ w in C(0, ρ), Ring.inverse (w • 1 - T)) y = (∮ w in C(0, ρ), (w - z)⁻¹) • y := by
    rw [← circleIntegral.integral_smul_const, ← circleIntegral.integral_congr hρ.le hinv]
    exact ((ContinuousLinearMap.apply ℂ E y).circleIntegral_comp_comm
      ((continuousOn_inverse_smul_one_sub hu).circleIntegrable hρ.le)).symm
  rw [smul_apply, hint, smul_smul]
  congr 1
  split_ifs with hz
  · rw [circleIntegral.integral_sub_inv_of_mem_ball (by simpa using hz)]
    exact inv_mul_cancel₀ two_pi_I_ne_zero
  · have hz' : ∀ w ∈ closedBall (0 : ℂ) ρ, w - z ≠ 0 := by
      intro w hw h
      rw [sub_eq_zero] at h
      subst h
      exact hne w (by simpa using le_antisymm (by simpa using hw) (not_lt.mp hz)) (sub_self w)
    rw [DiffContOnCl.circleIntegral_eq_zero hρ.le, mul_zero]
    refine DifferentiableOn.diffContOnCl fun w hw ↦ ?_
    rw [closure_ball _ hρ.ne'] at hw
    exact ((differentiableAt_id.sub_const z).inv (hz' w hw)).differentiableWithinAt

/-- The circle integral of `w (w - T)⁻¹` is `T` times that of `(w - T)⁻¹`. -/
theorem circleIntegral_smul_inverse (hρ : 0 < ρ)
    (hu : ∀ w ∈ sphere (0 : ℂ) ρ, IsUnit (w • 1 - T)) :
    ∮ w in C(0, ρ), w • Ring.inverse (w • 1 - T) =
      T * ∮ w in C(0, ρ), Ring.inverse (w • 1 - T) := by
  have hi := (continuousOn_inverse_smul_one_sub hu).circleIntegrable hρ.le
  have e : Set.EqOn (fun w : ℂ ↦ w • Ring.inverse (w • 1 - T))
      (fun w ↦ 1 + ContinuousLinearMap.mul ℂ (E →L[ℂ] E) T (Ring.inverse (w • 1 - T)))
      (sphere 0 ρ) := by
    intro w hw
    have h := Ring.mul_inverse_cancel _ (hu w hw)
    rw [sub_mul, smul_mul_assoc, one_mul, sub_eq_iff_eq_add] at h
    exact h
  have hi' : CircleIntegrable
      (fun w ↦ ContinuousLinearMap.mul ℂ (E →L[ℂ] E) T (Ring.inverse (w • 1 - T))) 0 ρ :=
    ((ContinuousLinearMap.mul ℂ (E →L[ℂ] E) T).continuous.comp_continuousOn
      (continuousOn_inverse_smul_one_sub hu)).circleIntegrable hρ.le
  rw [circleIntegral.integral_congr hρ.le e, circleIntegral.integral_add
    (circleIntegrable_const _ _ _) hi', diffContOnCl_const.circleIntegral_eq_zero hρ.le, zero_add,
    ContinuousLinearMap.circleIntegral_comp_comm _ hi, mul_apply']

end Normed

variable [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E] {T : E →L[ℂ] E} {ρ : ℝ}

/-- **Riesz projection.** The normalised circle integral of the resolvent of a self-adjoint operator
is an orthogonal projection that commutes with the operator. -/
theorem isStarProjection_circleIntegral_inverse (hT : IsSelfAdjoint T) (hρ : 0 < ρ)
    (hu : ∀ w ∈ sphere (0 : ℂ) ρ, IsUnit (w • 1 - T)) :
    IsStarProjection ((2 * π * I : ℂ)⁻¹ • ∮ w in C(0, ρ), Ring.inverse (w • 1 - T)) ∧
      Commute T ((2 * π * I : ℂ)⁻¹ • ∮ w in C(0, ρ), Ring.inverse (w • 1 - T)) := by
  set Q := (2 * π * I : ℂ)⁻¹ • ∮ w in C(0, ρ), Ring.inverse (w • 1 - T)
  let b := hT.isSymmetric.eigenvectorBasis rfl
  let z := hT.isSymmetric.eigenvalues rfl
  have hb (i) : T (b i) = (z i : ℂ) • b i := hT.isSymmetric.apply_eigenvectorBasis rfl i
  have hQ (i) : Q (b i) = (if ‖(z i : ℂ)‖ < ρ then 1 else 0 : ℂ) • b i :=
    circleIntegral_inverse_apply hρ hu (hb i)
  have ext {A B : E →L[ℂ] E} (h : ∀ i, A (b i) = B (b i)) : A = B :=
    coe_injective (b.toBasis.ext fun i ↦ by simpa using h i)
  refine ⟨⟨ext fun i ↦ ?_, ext fun i ↦ ?_⟩, ext fun i ↦ ?_⟩
  · rw [mul_apply_eq_comp, hQ, map_smul, hQ, smul_smul]
    split_ifs <;> simp
  · refine InnerProductSpace.ext_inner_left_basis b.toBasis fun j ↦ ?_
    rw [b.coe_toBasis, star_eq_adjoint, adjoint_inner_right, hQ, hQ, inner_smul_left,
      inner_smul_right, b.inner_eq_ite]
    rcases eq_or_ne j i with rfl | h
    · split_ifs <;> simp
    · simp [h]
  · rw [mul_apply_eq_comp, mul_apply_eq_comp, hb, hQ, map_smul, map_smul, hb, hQ, smul_comm]

end ContinuousLinearMap
