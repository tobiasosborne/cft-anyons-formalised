/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.UnitAddCircleDiffeoLift
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Derivative bounds for the lifts of circle diffeomorphisms

The derivatives of a lift are periodic, so they are bounded, and the first one has a positive lower
bound. In a family whose derivatives are jointly continuous, such bounds hold uniformly near a given
parameter. -/

@[expose] public section

open Filter Set Topology

namespace UnitAddCircle.DiffeoLift

private theorem periodic_iteratedDeriv_succ (φ : DiffeoLift) (j : ℕ) :
    Function.Periodic (iteratedDeriv (j + 1) φ.val) 1 := by
  induction j with
  | zero => simpa only [zero_add, iteratedDeriv_one] using φ.periodic_deriv
  | succ j ih =>
    intro t
    rw [iteratedDeriv_succ, ← deriv_comp_add_const, funext ih]

/-- The derivatives of a lift up to the third order are bounded, and the first derivative has a
positive lower bound. The inequalities are strict. -/
theorem exists_deriv_bounds (φ : DiffeoLift) : ∃ c > 0, ∃ M, ∀ t,
    c < deriv φ.val t ∧ deriv φ.val t < M ∧ |iteratedDeriv 2 φ.val t| < M ∧
      |iteratedDeriv 3 φ.val t| < M := by
  have hc (j : ℕ) : Continuous (iteratedDeriv j φ.val) :=
    φ.contDiff.continuous_iteratedDeriv j (by simp)
  have hb (j : ℕ) : ∃ M, ∀ t, |iteratedDeriv (j + 1) φ.val t| ≤ M := by
    obtain ⟨M, hM⟩ := ((φ.periodic_iteratedDeriv_succ j).isBounded_of_continuous one_ne_zero
      (hc _)).exists_norm_le
    exact ⟨M, fun t ↦ hM _ (mem_range_self t)⟩
  obtain ⟨M₁, h₁⟩ := hb 0
  obtain ⟨M₂, h₂⟩ := hb 1
  obtain ⟨M₃, h₃⟩ := hb 2
  obtain ⟨_, ⟨t₀, rfl⟩, h₀⟩ := (φ.periodic_deriv.compact_of_continuous one_ne_zero
    (φ.contDiff.continuous_deriv (by simp))).exists_isLeast (range_nonempty _)
  have hpos := φ.deriv_pos t₀
  refine ⟨deriv φ.val t₀ / 2, half_pos hpos, max M₁ (max M₂ M₃) + 1, fun t ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · exact (half_lt_self hpos).trans_le (h₀ (mem_range_self t))
  · have := (le_abs_self _).trans (h₁ t)
    rw [zero_add, iteratedDeriv_one] at this
    exact this.trans_lt (lt_add_of_le_of_pos (le_max_left _ _) one_pos)
  · exact (h₂ t).trans_lt (lt_add_of_le_of_pos (le_max_of_le_right (le_max_left _ _)) one_pos)
  · exact (h₃ t).trans_lt (lt_add_of_le_of_pos (le_max_of_le_right (le_max_right _ _)) one_pos)

/-- Strict bounds for the derivatives of a lift in a family with jointly continuous derivatives hold
for all lifts near by. -/
theorem eventually_deriv_bounds {S : Type*} [TopologicalSpace S] {φ : S → DiffeoLift}
    (h : ∀ j, Continuous fun p : S × ℝ ↦ iteratedDeriv j (φ p.1).val p.2) {s₀ : S} {c M : ℝ}
    (h₀ : ∀ t, c < deriv (φ s₀).val t ∧ deriv (φ s₀).val t < M ∧
      |iteratedDeriv 2 (φ s₀).val t| < M ∧ |iteratedDeriv 3 (φ s₀).val t| < M) :
    ∀ᶠ s in 𝓝 s₀, ∀ t, c < deriv (φ s).val t ∧ deriv (φ s).val t < M ∧
      |iteratedDeriv 2 (φ s).val t| < M ∧ |iteratedDeriv 3 (φ s).val t| < M := by
  have h₁ := h 1
  simp only [iteratedDeriv_one] at h₁
  have hev : ∀ᶠ s in 𝓝 s₀, ∀ t ∈ Icc (0 : ℝ) 1, c < deriv (φ s).val t ∧ deriv (φ s).val t < M ∧
      |iteratedDeriv 2 (φ s).val t| < M ∧ |iteratedDeriv 3 (φ s).val t| < M := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ ↦ ?_
    obtain ⟨k₁, k₂, k₃, k₄⟩ := h₀ t
    filter_upwards [(isOpen_lt continuous_const h₁).mem_nhds (x := (s₀, t)) k₁,
      (isOpen_lt h₁ continuous_const).mem_nhds (x := (s₀, t)) k₂,
      (isOpen_lt (h 2).abs continuous_const).mem_nhds (x := (s₀, t)) k₃,
      (isOpen_lt (h 3).abs continuous_const).mem_nhds (x := (s₀, t)) k₄] with p q₁ q₂ q₃ q₄
    exact ⟨q₁, q₂, q₃, q₄⟩
  filter_upwards [hev] with s hs t
  have hfr (j : ℕ) : iteratedDeriv (j + 1) (φ s).val (Int.fract t) =
      iteratedDeriv (j + 1) (φ s).val t := by
    rw [← Int.self_sub_floor]
    simpa using ((φ s).periodic_iteratedDeriv_succ j).sub_int_mul_eq ⌊t⌋ (x := t)
  have h₁' := hfr 0
  rw [zero_add, iteratedDeriv_one] at h₁'
  have := hs (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  rwa [h₁', hfr 1, hfr 2] at this

end UnitAddCircle.DiffeoLift
