/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.HilbertBasisSum
public import CftAnyons.ForMathlib.HilbertSchmidtSum

/-!
# Real isometries with a Hilbert–Schmidt antilinear part, and the absorption of a second copy

For a bounded real-linear map `R` between complex Hilbert spaces, `R x + I • R (I • x)` is twice the
antilinear part of `R` at `x`.
-/

@[expose] public section

open scoped ENNReal

namespace CftAnyons

section Antilinear

open scoped ClosedSubmodule

variable {ι κ h h₂ h₃ : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂] [NormedAddCommGroup h₃] [InnerProductSpace ℂ h₃]

/-- Multiplication by `I` keeps the norm. -/
private theorem eNorm_I_smul (x : h) : ‖Complex.I • x‖ₑ = ‖x‖ₑ := by
  simp [eNorm_eq_nnNorm, nnNorm_smul]

/-- Multiplication by `I` is antisymmetric for the real inner product. -/
private theorem inner_I_smul_left (x y : h) :
    inner ℝ (Complex.I • x) y = -inner ℝ x (Complex.I • y) := by
  simp [ClosedSubmodule.inner_real_eq_re_inner]

/-- `‖a - b‖² ≤ 2 (‖a‖² + ‖b‖²)` in `[0, ∞]`. -/
private theorem eNorm_sub_sq_le {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a - b‖ₑ ^ 2 ≤ 2 * (‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2) := by
  have : ‖a - b‖₊ ^ 2 ≤ 2 * (‖a‖₊ ^ 2 + ‖b‖₊ ^ 2) :=
    (pow_le_pow_left' (nnNorm_sub_le a b) 2).trans add_sq_le
  simpa [eNorm_eq_nnNorm] using ENNReal.coe_le_coe.mpr this

/-- Twice the antilinear part of a real-linear map, `x ↦ R x + I • R (I • x)`. -/
private noncomputable def antiPart (R : h →L[ℝ] h₂) : h →L[ℝ] h₂ :=
  R + Complex.I • R ∘L (Complex.I • ContinuousLinearMap.id ℝ h)

private theorem antiPart_apply (R : h →L[ℝ] h₂) (x : h) :
    antiPart R x = R x + Complex.I • R (Complex.I • x) := rfl

private theorem antiPart_I_smul (R : h →L[ℝ] h₂) (x : h) :
    antiPart R (Complex.I • x) = -(Complex.I • antiPart R x) := by
  simp [antiPart_apply, smul_smul]

/-- Over a real Hilbert basis the sum is twice the sum over a complex one. -/
private theorem tsum_antiPart_real [CompleteSpace h₂] (e : HilbertBasis ι ℂ h)
    (b : HilbertBasis κ ℝ h) (R : h →L[ℝ] h₂) :
    ∑' k, ‖antiPart R (b k)‖ₑ ^ 2 = 2 * ∑' i, ‖antiPart R (e i)‖ₑ ^ 2 := by
  obtain ⟨c, hc, hc'⟩ := e.exists_real
  rw [(antiPart R).tsum_eNorm_apply_sq_eq b c, Summable.tsum_sum CompleteLattice.summable
    CompleteLattice.summable]
  simp [hc, hc', antiPart_I_smul, eNorm_I_smul, two_mul]

/-- The sum over a Hilbert basis is finite if the sum over some real Hilbert basis is. -/
private theorem summable_antiPart_iff [CompleteSpace h₂] (e : HilbertBasis ι ℂ h)
    (b : HilbertBasis κ ℝ h) (R : h →L[ℝ] h₂) :
    (Summable fun i ↦ ‖R (e i) + Complex.I • R (Complex.I • e i)‖ ^ 2) ↔
      ∑' k, ‖antiPart R (b k)‖ₑ ^ 2 ≠ ∞ := by
  rw [summable_norm_sq_iff_tsum_eNorm_sq_ne_top, tsum_antiPart_real e b]
  simp [antiPart_apply, ENNReal.mul_eq_top]

/-- The antilinear part of the inverse of a real orthogonal map is the adjoint of its antilinear
part. -/
private theorem inner_antiPart_symm (R : h ≃ₗᵢ[ℝ] h₂) (x : h) (y : h₂) :
    inner ℝ (antiPart (R : h →L[ℝ] h₂) x) y = inner ℝ x (antiPart (R.symm : h₂ →L[ℝ] h) y) := by
  have hR (u : h) (v : h₂) : inner ℝ (R u) v = inner ℝ u (R.symm v) := by
    rw [← R.inner_map_map u, R.apply_symm_apply]
  simp [antiPart_apply, inner_add_left, inner_add_right, inner_I_smul_left, hR]

/-- The antilinear part of a product. -/
private theorem antiPart_comp_apply (R : h →L[ℝ] h₂) (S : h₂ →L[ℝ] h₃) (x : h) :
    antiPart (S ∘L R) x = antiPart S (R x) - Complex.I • S (Complex.I • antiPart R x) := by
  simp [antiPart_apply, smul_smul, sub_eq_add_neg]
  abel

end Antilinear

section Outputs

variable {ι κ h h₂ h₃ : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂] [NormedAddCommGroup h₃] [InnerProductSpace ℂ h₃]

open scoped ClosedSubmodule in
/-- The Hilbert–Schmidt sum of the antilinear part of a bounded real-linear map does not depend on
the Hilbert basis. `module: hilbert-schmidt-absorption.basis` -/
theorem tsum_enorm_antilinear_eq [CompleteSpace h₂]
    (e : HilbertBasis ι ℂ h) (e' : HilbertBasis κ ℂ h) (R : h →L[ℝ] h₂) :
    ∑' i, ‖R (e i) + Complex.I • R (Complex.I • e i)‖ₑ ^ 2 =
      ∑' k, ‖R (e' k) + Complex.I • R (Complex.I • e' k)‖ₑ ^ 2 := by
  obtain ⟨b, -, -⟩ := e.exists_real
  have := (tsum_antiPart_real e b R).symm.trans (tsum_antiPart_real e' b R)
  exact (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).mp this

open scoped ClosedSubmodule in
/-- The Hilbert–Schmidt sums of the antilinear parts of a real orthogonal map and of its inverse
agree. `module: hilbert-schmidt-absorption.symm` -/
theorem tsum_enorm_antilinear_symm
    (e : HilbertBasis ι ℂ h) (e₂ : HilbertBasis κ ℂ h₂) (R : h ≃ₗᵢ[ℝ] h₂) :
    ∑' k, ‖R.symm (e₂ k) + Complex.I • R.symm (Complex.I • e₂ k)‖ₑ ^ 2 =
      ∑' i, ‖R (e i) + Complex.I • R (Complex.I • e i)‖ₑ ^ 2 := by
  have := e.completeSpace
  have := e₂.completeSpace
  obtain ⟨b, -, -⟩ := e.exists_real
  obtain ⟨c, -, -⟩ := e₂.exists_real
  have h₁ := b.tsum_eNorm_apply_sq_eq_of_inner_eq c (inner_antiPart_symm R)
  rw [tsum_antiPart_real e b, tsum_antiPart_real e₂ c] at h₁
  exact ((ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).mp h₁).symm

open scoped ClosedSubmodule in
/-- The bounded real-linear maps with a Hilbert–Schmidt antilinear part are closed under
composition. `module: hilbert-schmidt-absorption.comp` -/
theorem summable_antilinear_comp [CompleteSpace h₃]
    (e : HilbertBasis ι ℂ h) (e₂ : HilbertBasis κ ℂ h₂) (R : h →L[ℝ] h₂) (S : h₂ →L[ℝ] h₃)
    (hR : Summable fun i ↦ ‖R (e i) + Complex.I • R (Complex.I • e i)‖ ^ 2)
    (hS : Summable fun k ↦ ‖S (e₂ k) + Complex.I • S (Complex.I • e₂ k)‖ ^ 2) :
    Summable fun i ↦ ‖S (R (e i)) + Complex.I • S (R (Complex.I • e i))‖ ^ 2 := by
  have := e.completeSpace
  have := e₂.completeSpace
  obtain ⟨b, -, -⟩ := e.exists_real
  obtain ⟨c, -, -⟩ := e₂.exists_real
  rw [summable_antiPart_iff e b] at hR
  rw [summable_antiPart_iff e₂ c] at hS
  refine (summable_antiPart_iff e b (S ∘L R)).mpr <| ne_top_of_le_ne_top (b :=
    2 * (‖R‖ₑ ^ 2 * ∑' k, ‖antiPart S (c k)‖ₑ ^ 2 +
      ‖S‖ₑ ^ 2 * ∑' i, ‖antiPart R (b i)‖ₑ ^ 2)) ?_ ?_
  · finiteness
  · refine le_trans ?_ (mul_le_mul_right (add_le_add_left
      ((antiPart S).tsum_eNorm_comp_apply_sq_le_right R b c) _) 2)
    rw [← ENNReal.tsum_mul_left, ← tsum_add, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun i ↦ ?_
    rw [antiPart_comp_apply, ← mul_pow]
    refine (eNorm_sub_sq_le _ _).trans ?_
    gcongr
    · rfl
    · rw [eNorm_I_smul, ← eNorm_I_smul (antiPart R (b i))]
      exact S.le_opENorm _

end Outputs

end CftAnyons
