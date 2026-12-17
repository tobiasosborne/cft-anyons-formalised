/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Eventual minimizers under uniform approximation -/

@[expose] public section

open Filter

namespace Finset

/-- Under a uniform inverse-square error bound, minimizers over a finite set eventually
minimize the limiting function. -/
theorem exists_eventually_minimizes_of_uniform_error {ι : Type*}
    (T : Finset ι) (F : ℕ → ι → ℝ) (G : ι → ℝ) (m : ℕ) {C : ℝ}
    (h : ∀ n ≥ m, ∀ a ∈ T, |F n a - G a| ≤ C / (n : ℝ) ^ 2) :
    ∃ n₀ ≥ m, ∀ n ≥ n₀, ∀ a ∈ T, (∀ b ∈ T, F n a ≤ F n b) → ∀ b ∈ T, G a ≤ G b := by
  have hp (a) (ha : a ∈ T) (b) (hb : b ∈ T) :
      ∀ᶠ n in atTop, G b < G a → F n b < F n a := by
    by_cases hlt : G b < G a
    · let δ := G a - G b
      have hδ : 0 < δ := sub_pos.mpr hlt
      obtain ⟨k, hk⟩ := exists_nat_gt (2 * C / δ)
      refine eventually_atTop.2 ⟨max m (max 1 k), fun n hn _ ↦ ?_⟩
      have hnm : m ≤ n := (le_max_left _ _).trans hn
      have hn₁ : 1 ≤ n := (le_max_left 1 k).trans ((le_max_right m _).trans hn)
      have hkn : k ≤ n := (le_max_right 1 k).trans ((le_max_right m _).trans hn)
      have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
      have hkr : (k : ℝ) ≤ n := by exact_mod_cast hkn
      have hnr' : (0 : ℝ) < n := by linarith
      have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hgap : 2 * C / (n : ℝ) ^ 2 < δ := by
        apply (div_lt_iff₀ (by positivity)).2
        have hk' := (div_lt_iff₀ hδ).1 (hk.trans_le (hkr.trans hsq))
        simpa only [mul_comm] using hk'
      have h₁ := (abs_le.mp (h n hnm a ha)).1
      have h₂ := (abs_le.mp (h n hnm b hb)).2
      dsimp [δ] at hgap
      rw [mul_div_assoc] at hgap
      linarith
    · exact Eventually.of_forall fun _ h' ↦ (hlt h').elim
  have hall : ∀ᶠ n in atTop, ∀ a ∈ T, ∀ b ∈ T, G b < G a → F n b < F n a :=
    (eventually_all_finset T).2 fun a ha ↦ (eventually_all_finset T).2 fun b hb ↦ hp a ha b hb
  obtain ⟨k, hk⟩ := eventually_atTop.1 hall
  exact ⟨max m k, le_max_left _ _, fun n hn a ha hmin b hb ↦
    le_of_not_gt fun hlt ↦ (hk n ((le_max_right _ _).trans hn) a ha b hb hlt).not_ge (hmin b hb)⟩

end Finset
