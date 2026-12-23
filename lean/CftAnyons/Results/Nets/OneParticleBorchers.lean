/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ModularUnitary
public import CftAnyons.Defs.UpperExtension
import CftAnyons.ForMathlib.ClosedRealSubspace
import CftAnyons.ForMathlib.HolomorphicPairing
import CftAnyons.ForMathlib.StripRealBoundary
import CftAnyons.Results.Nets.StandardSubspaceModular
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The one-particle theorem of Borchers

For `y` in the standard subspace `K` and `y'` in its symplectic complement with bounded modular
orbits `g` and `h` on the strip `0 ≤ Im z ≤ 1 / 2`, the function
`z ↦ ⟪h (-conj z), S (exp (2 π z) a) (g z)⟫` is bounded and holomorphic with real values on both
boundary lines. So it is constant. The values on the real line and the density of these `y` and `y'`
give the theorem. -/

@[expose] public section

open Complex Set
open scoped InnerProductSpace ComplexConjugate ClosedSubmodule

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem modularUnitary_zero (K : StandardSubspace H) : modularUnitary K 0 = 1 := by
  have h := modularUnitary_add K 0 0
  rw [add_zero] at h
  have hu := Unitary.star_mul_self_of_mem (modularUnitary_mem_unitary K 0)
  rw [← one_mul (modularUnitary K 0), ← hu, mul_assoc, ← h, hu]

private theorem star_modularUnitary (K : StandardSubspace H) (t : ℝ) :
    star (modularUnitary K t) = modularUnitary K (-t) := by
  have h : modularUnitary K t * modularUnitary K (-t) = 1 := by
    rw [← modularUnitary_add, add_neg_cancel, modularUnitary_zero]
  exact left_inv_eq_right_inv
    (Unitary.star_mul_self_of_mem (modularUnitary_mem_unitary K t)) h

private theorem inner_modularUnitary (K : StandardSubspace H) (t : ℝ) (x y : H) :
    ⟪modularUnitary K (-t) x, y⟫_ℂ = ⟪x, modularUnitary K t y⟫_ℂ := by
  rw [← star_modularUnitary, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]

private theorem im_inner_symplComp {K : StandardSubspace H} {k k' : H}
    (hk : k ∈ K.toClosedSubmodule) (hk' : k' ∈ K.symplComp.toClosedSubmodule) :
    (⟪k, k'⟫_ℂ).im = 0 ∧ (⟪k', k⟫_ℂ).im = 0 := by
  have h : (⟪k, k'⟫_ℂ).im = 0 := ClosedSubmodule.mem_symplComp_iff.mp hk' k hk
  exact ⟨h, by rw [← inner_conj_symm, conj_im, h, neg_zero]⟩

/-- `exp (2 π z) a` lies in the closed upper half-plane for `z` in the closed strip. -/
private theorem im_exp_mul (z : ℂ) (a : ℝ) : (exp (2 * Real.pi * z) * a).im =
    Real.exp (2 * Real.pi * z.re) * Real.sin (2 * Real.pi * z.im) * a := by
  simp [exp_im]

omit [CompleteSpace H] in
/-- The operators `S (exp (2 π z) a)` form a strongly holomorphic family of contractions on the
strip. -/
private theorem diffContOnCl_exp_strip {S : ℂ → H →L[ℂ] H} {a : ℝ} (ha : 0 ≤ a)
    (hS : ∀ ξ : H, DiffContOnCl ℂ (fun z ↦ S z ξ) {z | 0 < z.im}) (ξ : H) :
    DiffContOnCl ℂ (fun z ↦ S (exp (2 * Real.pi * z) * a) ξ) (im ⁻¹' Ioo 0 (1 / 2)) := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa using diffContOnCl_const
  refine (hS ξ).comp (g := fun z : ℂ ↦ exp (2 * Real.pi * z) * a)
    (Differentiable.diffContOnCl (by fun_prop)) fun z hz ↦ ?_
  have hz1 : 0 < z.im := hz.1
  have hz2 : z.im < 1 / 2 := hz.2
  rw [mem_ofPred_eq, im_exp_mul]
  have := Real.sin_pos_of_pos_of_lt_pi (x := 2 * Real.pi * z.im) (by positivity)
    (by nlinarith [Real.pi_pos])
  positivity

private theorem im_exp_mul_nonneg {a : ℝ} (ha : 0 ≤ a) {z : ℂ} (hz : z ∈ im ⁻¹' Icc 0 (1 / 2)) :
    0 ≤ (exp (2 * Real.pi * z) * a).im := by
  have hz1 : 0 ≤ z.im := hz.1
  have hz2 : z.im ≤ 1 / 2 := hz.2
  rw [im_exp_mul]
  have := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * Real.pi * z.im) (by positivity)
    (by nlinarith [Real.pi_pos])
  positivity

/-- The matrix element between vectors whose modular orbits continue to the strip does not depend
on the modular time. -/
private theorem inner_modularUnitary_eq {T : ℝ → H →L[ℂ] H} (hT : HasUpperExtension T)
    (hstar : ∀ a, T (-a) = star (T a)) {K : StandardSubspace H}
    (hK : ∀ a : ℝ, 0 ≤ a → ∀ x ∈ K.toClosedSubmodule, T a x ∈ K.toClosedSubmodule)
    {a : ℝ} (ha : 0 ≤ a) {y y' : H} (hy : y ∈ K.toClosedSubmodule)
    (hy' : y' ∈ K.symplComp.toClosedSubmodule) {g h : ℂ → H} {Cg Ch : ℝ}
    (hg : DiffContOnCl ℂ g (im ⁻¹' Ioo 0 (1 / 2))) (hh : DiffContOnCl ℂ h (im ⁻¹' Ioo 0 (1 / 2)))
    (hCg : ∀ z ∈ im ⁻¹' Icc 0 (1 / 2), ‖g z‖ ≤ Cg) (hCh : ∀ z ∈ im ⁻¹' Icc 0 (1 / 2), ‖h z‖ ≤ Ch)
    (hg0 : ∀ t : ℝ, g t = modularUnitary K (-t) y) (hh0 : ∀ t : ℝ, h t = modularUnitary K t y')
    (hg1 : ∀ t : ℝ, g (t + I / 2) ∈ K.symplComp.toClosedSubmodule)
    (hh1 : ∀ t : ℝ, h (t + I / 2) ∈ K.toClosedSubmodule) (t : ℝ) :
    ⟪y', modularUnitary K t (T (Real.exp (2 * Real.pi * t) * a) (modularUnitary K (-t) y))⟫_ℂ =
      ⟪y', T a y⟫_ℂ := by
  obtain ⟨S, hST, hS1, hS⟩ := hT
  have hcl : closure (im ⁻¹' Ioo (0 : ℝ) (1 / 2)) = im ⁻¹' Icc 0 (1 / 2) := by
    rw [closure_preimage_im, closure_Ioo (by norm_num)]
  have hSn (z : ℂ) (hz : z ∈ im ⁻¹' Icc 0 (1 / 2)) : ‖S (exp (2 * Real.pi * z) * a)‖ ≤ 1 :=
    hS1 _ (im_exp_mul_nonneg ha hz)
  let F (z : ℂ) : ℂ := ⟪h (-conj z), S (exp (2 * Real.pi * z) * a) (g z)⟫_ℂ
  have hF : DiffContOnCl ℂ F (im ⁻¹' Ioo 0 (1 / 2)) :=
    hh.inner_neg_conj (isOpen_Ioo.preimage continuous_im) (fun z hz ↦ by simpa using hz)
      (.clm_apply_of_norm_le (diffContOnCl_exp_strip ha hS) (hcl ▸ hSn) hg)
  have hFC (z : ℂ) (hz : z ∈ im ⁻¹' Icc 0 (1 / 2)) : ‖F z‖ ≤ Ch * Cg := by
    have h1 := hCh (-conj z) (by simpa using hz)
    have h2 := ((S (exp (2 * Real.pi * z) * a)).le_of_opNorm_le (hSn z hz) (g z)).trans
      ((one_mul _).trans_le (hCg z hz))
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1))
  have hF0 (t : ℝ) : F t = ⟪modularUnitary K (-t) y',
      T (Real.exp (2 * Real.pi * t) * a) (modularUnitary K (-t) y)⟫_ℂ := by
    simp only [F, conj_ofReal, ← ofReal_neg, hh0, hg0, ← hST]
    push_cast
    rfl
  have hr0 (z : ℂ) (hz : z.im = 0) : (F z).im = 0 := by
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, z = t := ⟨z.re, by apply Complex.ext <;> simp [hz]⟩
    rw [hF0]
    refine (im_inner_symplComp (hK _ (by positivity) _ (modularUnitary_apply_mem K _ hy)) ?_).2
    simpa [modularUnitary_symplComp] using modularUnitary_apply_mem K.symplComp t hy'
  have hr1 (z : ℂ) (hz : z.im = 1 / 2) : (F z).im = 0 := by
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, z = t + I / 2 := ⟨z.re, by apply Complex.ext <;> simp [hz]⟩
    have h1 : -conj ((t : ℂ) + I / 2) = ((-t : ℝ) : ℂ) + I / 2 := by
      simp only [map_add, map_div₀, conj_ofReal, conj_I, conj_ofNat, ofReal_neg]
      ring
    have h2 : exp (2 * Real.pi * (t + I / 2)) * a =
        ((-(Real.exp (2 * Real.pi * t) * a) : ℝ) : ℂ) := by
      rw [show 2 * (Real.pi : ℂ) * (t + I / 2) = 2 * Real.pi * t + Real.pi * I by ring, exp_add,
        exp_pi_mul_I]
      push_cast
      ring
    simp only [F]
    rw [h1, h2, hST, hstar, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    exact (im_inner_symplComp (hK _ (by positivity) _ (hh1 _)) (hg1 t)).1
  obtain ⟨c, hc⟩ := exists_eq_const_of_diffContOnCl_strip (by norm_num) hF hFC hr0 hr1
  have ht := (hc t (by simp)).trans (hc ((0 : ℝ) : ℂ) (by simp)).symm
  rw [hF0, hF0, inner_modularUnitary] at ht
  simpa [modularUnitary_zero] using ht

/-- Step 14 of the proof: the theorem for `a ≥ 0`, solved for `T a`. -/
private theorem modularUnitary_mul_mul_exp {T : ℝ → H →L[ℂ] H} (hT : HasUpperExtension T)
    (hstar : ∀ a, T (-a) = star (T a)) {K : StandardSubspace H}
    (hK : ∀ a : ℝ, 0 ≤ a → ∀ x ∈ K.toClosedSubmodule, T a x ∈ K.toClosedSubmodule)
    {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    modularUnitary K t * T (Real.exp (2 * Real.pi * t) * a) * modularUnitary K (-t) = T a := by
  set B := modularUnitary K t * T (Real.exp (2 * Real.pi * t) * a) * modularUnitary K (-t) with hB
  have key {x x' : H} (hx : x ∈ K.toClosedSubmodule) (hx' : x' ∈ K.symplComp.toClosedSubmodule) :
      ⟪x', B x⟫_ℂ = ⟪x', T a x⟫_ℂ := by
    refine closure_minimal (t := {y | ⟪x', B y⟫_ℂ = ⟪x', T a y⟫_ℂ}) ?_
      (isClosed_eq (by fun_prop) (by fun_prop)) (mem_closure_modular_strip K hx)
    rintro y ⟨hy, g, hg, ⟨Cg, hCg⟩, hg0, hg1⟩
    refine closure_minimal (t := {y' | ⟪y', B y⟫_ℂ = ⟪y', T a y⟫_ℂ}) ?_
      (isClosed_eq (by fun_prop) (by fun_prop)) (mem_closure_modular_strip K.symplComp hx')
    rintro y' ⟨hy', h, hh, ⟨Ch, hCh⟩, hh0, hh1⟩
    simp only [modularUnitary_symplComp, neg_neg] at hh0
    rw [StandardSubspace.symplComp_symplComp_eq] at hh1
    exact inner_modularUnitary_eq hT hstar hK ha hy hy' hg hh hCg hCh hg0 hh0 hg1 hh1 t
  refine ContinuousLinearMap.ext_on K.dense_span fun x hx ↦ ?_
  refine K.symplComp.dense_span.eq_of_inner_right (𝕜 := ℂ) fun v hv ↦ ?_
  induction hv using Submodule.span_induction with
  | mem x' hx' => exact key hx hx'
  | zero => simp
  | add u v _ _ hu hv => rw [inner_add_left, inner_add_left, hu, hv]
  | smul c u _ hu => rw [inner_smul_left, inner_smul_left, hu]

/-- **The one-particle theorem of Borchers.** Let a family of operators with a contractive extension
to the upper half-plane and `T (-a) = (T a)†` map a standard subspace into itself for `a ≥ 0`. Then
the modular unitaries scale the parameter by `exp (-2 π t)`. `module: one-particle-borchers.main` -/
theorem HasUpperExtension.modularUnitary_mul_mul {T : ℝ → H →L[ℂ] H} (hT : HasUpperExtension T)
    (hstar : ∀ a, T (-a) = star (T a)) {K : StandardSubspace H}
    (hK : ∀ a : ℝ, 0 ≤ a → ∀ x ∈ K.toClosedSubmodule, T a x ∈ K.toClosedSubmodule) (t a : ℝ) :
    modularUnitary K t * T a * modularUnitary K (-t) = T (Real.exp (-(2 * Real.pi * t)) * a) := by
  have main (b : ℝ) (hb : 0 ≤ b) : modularUnitary K t * T b * modularUnitary K (-t) =
      T (Real.exp (-(2 * Real.pi * t)) * b) := by
    have h := modularUnitary_mul_mul_exp hT hstar hK
      (a := Real.exp (-(2 * Real.pi * t)) * b) (by positivity) t
    rwa [← mul_assoc (Real.exp _), ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h
  rcases le_total 0 a with ha | ha
  · exact main a ha
  · have h := congrArg star (main (-a) (neg_nonneg.mpr ha))
    rwa [star_mul, star_mul, star_modularUnitary, star_modularUnitary, neg_neg, ← hstar, ← hstar,
      neg_neg, mul_neg, neg_neg, ← mul_assoc] at h

end CftAnyons
