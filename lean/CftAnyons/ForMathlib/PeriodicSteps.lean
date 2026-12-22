/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Periodic smooth functions from zero to one in small local steps

A periodic smooth partition of unity on the line, added up term by term and divided by a large
integer, leads from the function `0` to the function `1` in finitely many steps. Each step changes
the function only near one point modulo one, and all derivatives stay small. -/

@[expose] public section

open Set Function Finset
open scoped ContDiff

/-- The derivative of a periodic function is periodic. -/
theorem Function.Periodic.deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    {c : ℝ} (hf : Function.Periodic f c) : Function.Periodic (_root_.deriv f) c := fun t ↦ by
  rw [← deriv_comp_add_const, funext hf]

/-- A periodic function of period one that vanishes on `[w, 1 - w]` and is positive on `[0, w)`. -/
private theorem exists_periodic_bump {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 2) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ Periodic β 1 ∧ (∀ t, 0 ≤ β t) ∧
      (∀ t ∈ Set.Icc w (1 - w), β t = 0) ∧ ∀ t ∈ Set.Ico 0 w, 0 < β t := by
  have hπ := Real.pi_pos
  refine ⟨fun t ↦ Real.smoothTransition (Real.cos (2 * Real.pi * t) - Real.cos (2 * Real.pi * w)),
    Real.smoothTransition.contDiff.comp (by fun_prop), fun t ↦ ?_,
    fun t ↦ Real.smoothTransition.nonneg _, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simp only [mul_add, mul_one, Real.cos_add_two_pi]
  · refine Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ?_)
    rcases le_total t (1 / 2) with h | h
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith [ht.1])
    · rw [← Real.cos_two_pi_sub (2 * Real.pi * t)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith [ht.2])
  · refine Real.smoothTransition.pos_of_pos (sub_pos.2 ?_)
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg (by positivity) ht.1) (by nlinarith)
      (by nlinarith [ht.2])

/-- A periodic smooth partition of unity with `q` members, each supported near one of the points
`l / q` modulo one. The members are indexed by all natural numbers, with period `q`. -/
private theorem exists_periodic_partition {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 2) :
    ∃ (q : ℕ) (χ : ℕ → ℝ → ℝ), 0 < q ∧ (∀ l, ContDiff ℝ ∞ (χ l)) ∧ (∀ l, Periodic (χ l) 1) ∧
      (∀ l t, 0 ≤ χ l t) ∧ (∀ l, χ (l + q) = χ l) ∧ (∀ t, ∑ l ∈ range q, χ l t = 1) ∧
      ∀ l : ℕ, ∀ t ∈ Set.Icc ((l : ℝ) / q + w) ((l : ℝ) / q + 1 - w), χ l t = 0 := by
  obtain ⟨β, hβ, hβp, hβ0, hβz, hβpos⟩ := exists_periodic_bump hw hw'
  obtain ⟨q, hq⟩ := exists_nat_gt (1 / w)
  have hq0' : (0 : ℝ) < q := (by positivity : (0 : ℝ) < 1 / w).trans hq
  have hq0 : 0 < q := by exact_mod_cast hq0'
  have hqw : 1 / (q : ℝ) < w := (one_div_lt hq0' hw).2 hq
  let D : ℝ → ℝ := fun t ↦ ∑ l ∈ range q, β (t - (l : ℝ) / q)
  have hD (t : ℝ) : 0 < D t := by
    refine Finset.sum_pos' (fun l _ ↦ hβ0 _) ⟨⌊q * Int.fract t⌋₊, ?_, ?_⟩
    · rw [Finset.mem_range, Nat.floor_lt (by positivity)]
      exact mul_lt_of_lt_one_right hq0' (Int.fract_lt_one t)
    · have hfr : β (t - (⌊q * Int.fract t⌋₊ : ℝ) / q) =
          β (Int.fract t - (⌊q * Int.fract t⌋₊ : ℝ) / q) := by
        have := hβp.int_mul ⌊t⌋ (Int.fract t - (⌊q * Int.fract t⌋₊ : ℝ) / q)
        rw [← this]
        congr 1
        rw [← Int.self_sub_floor]
        ring
      rw [hfr]
      have h₁ := Nat.floor_le (a := q * Int.fract t) (by positivity)
      have h₂ := Nat.lt_floor_add_one (q * Int.fract t)
      refine hβpos _ ⟨sub_nonneg.2 ((div_le_iff₀' hq0').2 h₁), lt_trans ?_ hqw⟩
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀' hq0']
      linarith
  have hDs : ContDiff ℝ ∞ D := ContDiff.sum fun l _ ↦ hβ.comp (contDiff_id.sub contDiff_const)
  have hDp : Periodic D 1 := fun t ↦ Finset.sum_congr rfl fun l _ ↦ by
    rw [add_sub_right_comm, hβp]
  refine ⟨q, fun l t ↦ β (t - (l : ℝ) / q) / D t, hq0, fun l ↦
    (hβ.comp (contDiff_id.sub contDiff_const)).div hDs fun t ↦ (hD t).ne', fun l t ↦ ?_,
    fun l t ↦ div_nonneg (hβ0 _) (hD t).le, fun l ↦ funext fun t ↦ ?_, fun t ↦ ?_,
    fun l t ht ↦ ?_⟩
  · simp only [hDp t, add_sub_right_comm, hβp _]
  · have : t - ((l + q : ℕ) : ℝ) / q = t - (l : ℝ) / q - 1 := by
      push_cast; field_simp; ring
    simp only [this, hβp.sub_eq]
  · rw [← Finset.sum_div]
    exact div_self (hD t).ne'
  · have h : β (t - (l : ℝ) / q) = 0 := hβz _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp only [h, zero_div]

/-- The partial sums of a partition of unity as above have uniformly bounded derivatives. -/
private theorem exists_bound_deriv_sum {q : ℕ} {χ : ℕ → ℝ → ℝ} (hq : 0 < q)
    (hχ : ∀ l, ContDiff ℝ ∞ (χ l)) (hp : ∀ l, Periodic (χ l) 1)
    (hsum : ∀ k t, ∑ l ∈ range (k + q), χ l t = ∑ l ∈ range k, χ l t + 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k t, |deriv (fun t ↦ ∑ l ∈ range k, χ l t) t| ≤ M := by
  have hex (k : ℕ) : ∃ M : ℝ, ∀ t, |deriv (fun t ↦ ∑ l ∈ range k, χ l t) t| ≤ M := by
    have hs : ContDiff ℝ ∞ fun t ↦ ∑ l ∈ range k, χ l t := ContDiff.sum fun l _ ↦ hχ l
    have hper : Periodic (fun t ↦ ∑ l ∈ range k, χ l t) 1 := fun t ↦
      Finset.sum_congr rfl fun l _ ↦ hp l t
    obtain ⟨M, hM⟩ := (hper.deriv.isBounded_of_continuous one_ne_zero
      (hs.continuous_deriv (by simp))).exists_norm_le
    exact ⟨M, fun t ↦ hM _ (mem_range_self t)⟩
  choose M hM using hex
  have hM0 (k : ℕ) : 0 ≤ M k := (abs_nonneg _).trans (hM k 0)
  refine ⟨∑ k ∈ range q, M k, Finset.sum_nonneg fun k _ ↦ hM0 k, fun k ↦ ?_⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro t
    rcases lt_or_ge k q with h | h
    · exact (hM k t).trans (Finset.single_le_sum (fun k _ ↦ hM0 k) (Finset.mem_range.2 h))
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
      simp only [hsum j, deriv_add_const]
      exact ih j (by omega) t

/-- **Small local steps from zero to one.** For `0 < w ≤ 1 / 2` and `0 < η` there are periodic
smooth functions `θ 0 = 0, θ 1, …, θ m = 1` with values in `[0, 1]` and derivatives at most `η`,
such that `θ (k + 1)` agrees with `θ k` at distance at least `w` from one point modulo one. -/
theorem exists_periodic_smooth_steps {w η : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 2) (hη : 0 < η) :
    ∃ (m : ℕ) (x : ℕ → ℝ) (θ : ℕ → ℝ → ℝ), (∀ k, ContDiff ℝ ∞ (θ k)) ∧
      (∀ k, Function.Periodic (θ k) 1) ∧ (∀ t, θ 0 t = 0) ∧ (∀ t, θ m t = 1) ∧
      (∀ k ≤ m, ∀ t, θ k t ∈ Set.Icc 0 1) ∧ (∀ k t, |deriv (θ k) t| ≤ η) ∧
      ∀ k, ∀ t ∈ Set.Icc (x k + w) (x k + 1 - w), θ (k + 1) t = θ k t := by
  obtain ⟨q, χ, hq, hχ, hp, h0, hper, h1, hz⟩ := exists_periodic_partition hw hw'
  have hsum (k : ℕ) (t : ℝ) : ∑ l ∈ range (k + q), χ l t = ∑ l ∈ range k, χ l t + 1 := by
    induction k with
    | zero => simpa using h1 t
    | succ k ih => rw [add_right_comm, Finset.sum_range_succ, ih, hper, Finset.sum_range_succ]; ring
  have hmul (N : ℕ) (t : ℝ) : ∑ l ∈ range (N * q), χ l t = N := by
    induction N with
    | zero => simp
    | succ N ih => rw [add_mul, one_mul, hsum, ih]; push_cast; ring
  obtain ⟨M, hM0, hM⟩ := exists_bound_deriv_sum hq hχ hp hsum
  obtain ⟨N, hN⟩ := exists_nat_gt (M / η)
  have hN0 : (0 : ℝ) < N := (div_nonneg hM0 hη.le).trans_lt hN
  refine ⟨N * q, fun k ↦ (k : ℝ) / q, fun k t ↦ (∑ l ∈ range k, χ l t) / N, fun k ↦
    (ContDiff.sum fun l _ ↦ hχ l).div_const _, fun k t ↦ ?_, fun t ↦ by simp, fun t ↦ ?_,
    fun k hk t ↦ ⟨div_nonneg (Finset.sum_nonneg fun l _ ↦ h0 l t) hN0.le, ?_⟩, fun k t ↦ ?_,
    fun k t ht ↦ ?_⟩
  · simp only [hp _ t]
  · simp only [hmul, div_self hN0.ne']
  · rw [div_le_one hN0, ← hmul N t]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun l _ _ ↦ h0 l t
  · rw [deriv_div_const, abs_div, abs_of_pos hN0, div_le_iff₀ hN0]
    exact (hM k t).trans ((div_lt_iff₀' hη).1 hN).le
  · simp only [Finset.sum_range_succ, hz k t ht, add_zero]
