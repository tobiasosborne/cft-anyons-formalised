/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Carrier.HardcoreRingBound
public import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Hard-core hopping with internal contractions -/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate InnerProductSpace

namespace CftAnyons.Carrier

variable (n k : ℕ) (hn : 2 ≤ n) (F : Set.powersetCard (Fin n) k → Type*)
  [∀ A, NormedAddCommGroup (F A)] [∀ A, InnerProductSpace ℂ (F A)]
  (X : ∀ m : HardcoreMove n k, F m.source →L[ℂ] F m.target) (hX : ∀ m, ‖X m‖ ≤ 1)
  (v : ∀ A, F A)
include hn hX

/-- The hard-core hopping bound holds for arbitrary move-wise contractions between the
configuration spaces. `module: hardcore-hopping.form_ge` -/
theorem hardcore_hopping_form_ge :
    (4 * k * (k ^ 2 - 1) / (3 * n ^ 2) : ℝ) * ∑ A, ‖v A‖ ^ 2 ≤
      2 * k * ∑ A, ‖v A‖ ^ 2 - 2 * ∑ m, RCLike.re ⟪v m.target, X m (v m.source)⟫_ℂ := by
  let ψ (A : Set.powersetCard (Fin n) k) : ℂ := ‖v A‖
  have hb (m : HardcoreMove n k) :
      RCLike.re ⟪v m.target, X m (v m.source)⟫_ℂ ≤ (conj (ψ m.target) * ψ m.source).re := by
    have hm : ‖X m (v m.source)‖ ≤ ‖v m.source‖ := by
      simpa only [one_mul] using (X m).le_of_opNorm_le (hX m) (v m.source)
    rw [show ψ m.target = (‖v m.target‖ : ℂ) from rfl,
      show ψ m.source = (‖v m.source‖ : ℂ) from rfl,
      Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact (re_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hm (norm_nonneg _))
  have hs := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ hb m
  have he := hardcore_ring_bound n k hn ψ
  simp only [ψ, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at he
  linarith only [he, hs]

/-- Subtracting the chemical term leaves a nonnegative form and a gap in every
sector other than one mark. `module: hardcore-hopping.mark_count` -/
theorem hardcore_hopping_mark_count :
    0 ≤ 2 * k * ∑ A, ‖v A‖ ^ 2 - 2 * ∑ m, RCLike.re ⟪v m.target, X m (v m.source)⟫_ℂ
      - ((k : ℝ) - 1) / n ^ 2 * ∑ A, ‖v A‖ ^ 2 ∧
    (k ≠ 1 → 1 / (n : ℝ) ^ 2 * ∑ A, ‖v A‖ ^ 2 ≤
      2 * k * ∑ A, ‖v A‖ ^ 2 - 2 * ∑ m, RCLike.re ⟪v m.target, X m (v m.source)⟫_ℂ
        - ((k : ℝ) - 1) / n ^ 2 * ∑ A, ‖v A‖ ^ 2) := by
  have h := hardcore_hopping_form_ge n k hn F X hX v
  by_cases hk : k = 1
  · subst k
    simpa using h
  have hs : (0 : ℝ) ≤ ∑ A, ‖v A‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hn' : 0 < (n : ℝ) ^ 2 := pow_pos (by exact_mod_cast (show 0 < n by omega)) _
  have hc : ((k : ℝ) - 1) / n ^ 2 + 1 / n ^ 2 ≤ 4 * k * (k ^ 2 - 1) / (3 * n ^ 2) := by
    rw [← add_div, sub_add_cancel]
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · simp
    have htwo : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    have hsq : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    rw [show (4 * k * (k ^ 2 - 1) / (3 * n ^ 2) : ℝ) =
      (4 * k * (k ^ 2 - 1) / 3) / n ^ 2 by ring]
    apply (div_le_div_iff_of_pos_right hn').mpr
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ k by positivity)
      (show 0 ≤ (k : ℝ) ^ 2 - 4 by linarith)]
  have hm := mul_le_mul_of_nonneg_right hc hs
  rw [add_mul] at hm
  have hp : 0 ≤ 1 / (n : ℝ) ^ 2 * ∑ A, ‖v A‖ ^ 2 := by positivity
  exact ⟨by linarith only [h, hm, hp], fun _ ↦ by linarith only [h, hm]⟩

end CftAnyons.Carrier
