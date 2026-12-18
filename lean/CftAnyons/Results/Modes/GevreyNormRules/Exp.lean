/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.IteratedDerivMulBound
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic

/-! # Derivatives of the exponential series

The analytic input to the exponential rule for the Gevrey norm: the
derivatives of `exp ∘ f` are computed term by term from the series
`∑ k, f ^ k / k!`, using a summable majorant on a compact interval and
termwise differentiation of series.
-/

@[expose] public section

open scoped ContDiff ENNReal

namespace CftAnyons

/-- A smooth function is `n` times continuously differentiable at every point,
for every `n`. -/
private theorem contDiffAt_nat {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : ℝ) :
    ContDiffAt ℝ n f x := hf.contDiffAt.of_le (by simp)

/-- The Leibniz bound for a product of smooth complex-valued functions, with
the binomial coefficient as a real factor. -/
private theorem norm_iteratedDeriv_fun_mul_le_of_contDiff {f g : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (n : ℕ) (x : ℝ) :
    ‖iteratedDeriv n (fun z => f z * g z) x‖ ≤ ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * ‖iteratedDeriv k f x‖ * ‖iteratedDeriv (n - k) g x‖ := by
  have h := norm_iteratedDeriv_fun_mul_le (contDiffAt_nat hf n x) (contDiffAt_nat hg n x)
  simpa only [Complex.norm_natCast] using h

/-- A summable majorant, uniform on a compact interval around `x`, for the
derivatives of orders at most `n` of the terms `f ^ k / k!` of the exponential
series of a smooth function `f`. -/
private theorem exists_majorant {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : ℝ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ k j : ℕ, j ≤ n → ∀ y ∈ Set.Icc (x - 1) (x + 1),
      ‖iteratedDeriv j (fun z => (f z) ^ k / (k.factorial : ℂ)) y‖ ≤
        (j.factorial : ℝ) * S ^ k / (k.factorial : ℝ) := by
  have hbound : ∀ i : ℕ, ∃ C : ℝ, ∀ y ∈ Set.Icc (x - 1) (x + 1),
      ‖iteratedDeriv i f y‖ ≤ C := fun i =>
    (isCompact_Icc).exists_bound_of_continuousOn
      (hf.continuous_iteratedDeriv i (by simp)).continuousOn
  choose C hC using hbound
  refine ⟨∑ i ∈ Finset.range (n + 1), max (C i) 0 / (i.factorial : ℝ), ?_, ?_⟩
  · exact Finset.sum_nonneg fun i _ =>
      div_nonneg (le_max_right _ _) (by positivity)
  · set S := ∑ i ∈ Finset.range (n + 1), max (C i) 0 / (i.factorial : ℝ) with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ =>
      div_nonneg (le_max_right _ _) (by positivity)
    have hC' : ∀ i : ℕ, ∀ y ∈ Set.Icc (x - 1) (x + 1),
        ‖iteratedDeriv i f y‖ ≤ max (C i) 0 :=
      fun i y hy => (hC i y hy).trans (le_max_left _ _)
    have hpow : ∀ k j : ℕ, j ≤ n → ∀ y ∈ Set.Icc (x - 1) (x + 1),
        ‖iteratedDeriv j (fun z => (f z) ^ k) y‖ ≤ (j.factorial : ℝ) * S ^ k := by
      intro k
      induction k with
      | zero =>
          intro j _ y _
          by_cases hj : j = 0
          · simp [hj]
          · have h0 : iteratedDeriv j (fun z => (f z) ^ 0) y = 0 := by
              obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
              simp [iteratedDeriv_succ']
            rw [h0]
            simp
      | succ k ih =>
          intro j hj y hy
          have hfun : (fun z => (f z) ^ (k + 1))
              = (fun z => (f z) ^ k * f z) := by
            funext z; rw [pow_succ]
          rw [hfun]
          calc ‖iteratedDeriv j (fun z => (f z) ^ k * f z) y‖
              ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
                  ‖iteratedDeriv i (fun z => (f z) ^ k) y‖ *
                  ‖iteratedDeriv (j - i) f y‖ :=
                norm_iteratedDeriv_fun_mul_le_of_contDiff (hf.pow k) hf j y
            _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
                  ((i.factorial : ℝ) * S ^ k) * max (C (j - i)) 0 := by
                refine Finset.sum_le_sum fun i hi => ?_
                have hi' : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
                refine mul_le_mul (mul_le_mul_of_nonneg_left
                  (ih i (hi'.trans hj) y hy) (by positivity))
                  (hC' (j - i) y hy) (norm_nonneg _) ?_
                positivity
            _ = (j.factorial : ℝ) * S ^ k *
                  ∑ i ∈ Finset.range (j + 1),
                    max (C (j - i)) 0 / ((j - i).factorial : ℝ) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i hi => ?_
                have hi' : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
                have hcast : (j.choose i : ℝ) * (i.factorial : ℝ) *
                    ((j - i).factorial : ℝ) = (j.factorial : ℝ) := by
                  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
                field_simp
                linear_combination (S ^ k * max (C (j - i)) 0) * hcast
            _ = (j.factorial : ℝ) * S ^ k *
                  ∑ l ∈ Finset.range (j + 1),
                    max (C l) 0 / (l.factorial : ℝ) := by
                congr 1
                simpa using Finset.sum_range_reflect
                  (fun l => max (C l) 0 / (l.factorial : ℝ)) (j + 1)
            _ ≤ (j.factorial : ℝ) * S ^ k * S := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                refine Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.range_mono (Nat.add_le_add_right hj 1)) fun i _ _ => ?_
                exact div_nonneg (le_max_right _ _) (by positivity)
            _ = (j.factorial : ℝ) * S ^ (k + 1) := by
                rw [pow_succ S k]; ring
    intro k j hj y hy
    have hdiv : iteratedDeriv j (fun z => (f z) ^ k / (k.factorial : ℂ)) y
        = iteratedDeriv j (fun z => (f z) ^ k) y / (k.factorial : ℂ) :=
      iteratedDeriv_div_const _ _
    rw [hdiv, norm_div, Complex.norm_natCast]
    gcongr
    exact hpow k j hj y hy

/-- Termwise differentiation of the exponential series: the `n`-th derivative
of `exp ∘ f` at `x` is the sum of the `n`-th derivatives of the terms
`f ^ k / k!`. -/
theorem iteratedDeriv_cexp_eq_tsum {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (n : ℕ)
    (x : ℝ) :
    iteratedDeriv n (fun z => Complex.exp (f z)) x =
      ∑' k : ℕ, iteratedDeriv n (fun z => (f z) ^ k / (k.factorial : ℂ)) x := by
  obtain ⟨S, hS0, hmaj⟩ := exists_majorant hf n x
  have hmajsum : ∀ j : ℕ, Summable fun k : ℕ =>
      (j.factorial : ℝ) * S ^ k / (k.factorial : ℝ) := fun j => by
    simpa [mul_div_assoc] using
      (NormedSpace.expSeries_div_hasSum_exp S).summable.mul_left (j.factorial : ℝ)
  have hsumK : ∀ j : ℕ, j ≤ n → ∀ y ∈ Set.Icc (x - 1) (x + 1),
      Summable fun k : ℕ => iteratedDeriv j (fun z => (f z) ^ k / (k.factorial : ℂ)) y :=
    fun j hj y hy => Summable.of_norm_bounded (hmajsum j) fun k => hmaj k j hj y hy
  have hxI : x ∈ Set.Ioo (x - 1) (x + 1) := by
    constructor <;> linarith
  have hxK : x ∈ Set.Icc (x - 1) (x + 1) := by
    constructor <;> linarith
  have hD : ∀ j : ℕ, j < n → ∀ y ∈ Set.Ioo (x - 1) (x + 1),
      HasDerivAt (fun z => ∑' k : ℕ,
        iteratedDeriv j (fun z => (f z) ^ k / (k.factorial : ℂ)) z)
        (∑' k : ℕ, iteratedDeriv (j + 1) (fun z => (f z) ^ k / (k.factorial : ℂ)) y) y := by
    intro j hj y hy
    refine hasDerivAt_tsum_of_isPreconnected (hmajsum (j + 1)) isOpen_Ioo
      isPreconnected_Ioo ?_ ?_ hxI (hsumK j hj.le x hxK) hy
    · intro k z _
      have hu : ContDiff ℝ ∞ (fun z => (f z) ^ k / (k.factorial : ℂ)) :=
        (hf.pow k).div_const _
      have hd : Differentiable ℝ
          (iteratedDeriv j (fun z => (f z) ^ k / (k.factorial : ℂ))) :=
        hu.differentiable_iteratedDeriv j (by exact_mod_cast ENat.natCast_lt_top j)
      have hz := (hd z).hasDerivAt
      rw [← iteratedDeriv_succ] at hz
      exact hz
    · intro k z hz
      exact hmaj k (j + 1) hj z (Set.Ioo_subset_Icc_self hz)
  have hexp : ∀ z : ℝ, Complex.exp (f z) =
      ∑' k : ℕ, iteratedDeriv 0 (fun z => (f z) ^ k / (k.factorial : ℂ)) z := by
    intro z
    simp only [iteratedDeriv_zero]
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (f z)).tsum_eq.symm
  have hEq0 : Set.EqOn (iteratedDeriv n (fun z => Complex.exp (f z)))
      (iteratedDeriv n (fun z => ∑' k : ℕ,
        iteratedDeriv 0 (fun z => (f z) ^ k / (k.factorial : ℂ)) z))
      (Set.Ioo (x - 1) (x + 1)) :=
    Set.EqOn.iteratedDeriv_of_isOpen (fun z _ => hexp z) isOpen_Ioo n
  have hE : ∀ j : ℕ, j ≤ n →
      Set.EqOn (iteratedDeriv j (fun z => ∑' k : ℕ,
        iteratedDeriv 0 (fun z => (f z) ^ k / (k.factorial : ℂ)) z))
        (fun z => ∑' k : ℕ,
          iteratedDeriv j (fun z => (f z) ^ k / (k.factorial : ℂ)) z)
        (Set.Ioo (x - 1) (x + 1)) := by
    intro j
    induction j with
    | zero =>
        intro _ y _
        simp [iteratedDeriv_zero]
    | succ j ih =>
        intro hj y hy
        have h1 : deriv (iteratedDeriv j (fun z => ∑' k : ℕ,
            iteratedDeriv 0 (fun z => (f z) ^ k / (k.factorial : ℂ)) z)) y =
            deriv (fun z => ∑' k : ℕ,
              iteratedDeriv j (fun z => (f z) ^ k / (k.factorial : ℂ)) z) y := by
          have h := (ih (Nat.le_of_succ_le hj)).iteratedDeriv_of_isOpen isOpen_Ioo 1 hy
          simpa [iteratedDeriv_one] using h
        have h2 : iteratedDeriv (j + 1) (fun z => ∑' k : ℕ,
            iteratedDeriv 0 (fun z => (f z) ^ k / (k.factorial : ℂ)) z) y =
            deriv (iteratedDeriv j (fun z => ∑' k : ℕ,
              iteratedDeriv 0 (fun z => (f z) ^ k / (k.factorial : ℂ)) z)) y :=
          congrFun iteratedDeriv_succ y
        rw [h2, h1, (hD j (Nat.lt_of_succ_le hj) y hy).deriv]
  exact (hEq0 hxI).trans (hE n le_rfl hxI)

/-- The order-`n` Gevrey term of `exp ∘ f`, for any parameters `s`, `R` and
any set `J`, is at most the sum over `k` of the order-`n` terms of
`f ^ k / k!`. -/
theorem term_cexp_le_tsum (s R : ℝ) (J : Set ℝ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ENNReal.ofReal (R ^ n / (n.factorial : ℝ) ^ s) *
        ⨆ x ∈ J, ‖iteratedDeriv n (fun z => Complex.exp (f z)) x‖ₑ ≤
      ∑' k : ℕ, ENNReal.ofReal (R ^ n / (n.factorial : ℝ) ^ s) *
        ⨆ x ∈ J, ‖iteratedDeriv n (fun z => (f z) ^ k / (k.factorial : ℂ)) x‖ₑ := by
  calc ENNReal.ofReal (R ^ n / (n.factorial : ℝ) ^ s) *
          ⨆ x ∈ J, ‖iteratedDeriv n (fun z => Complex.exp (f z)) x‖ₑ
      = ⨆ x ∈ J, ENNReal.ofReal (R ^ n / (n.factorial : ℝ) ^ s) *
          ‖iteratedDeriv n (fun z => Complex.exp (f z)) x‖ₑ := by
        simp_rw [ENNReal.mul_iSup]
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (R ^ n / (n.factorial : ℝ) ^ s) *
          ⨆ x ∈ J, ‖iteratedDeriv n (fun z => (f z) ^ k / (k.factorial : ℂ)) x‖ₑ :=
        iSup₂_le fun x hx => by
          calc ENNReal.ofReal (R ^ n / (n.factorial : ℝ) ^ s) *
                  ‖iteratedDeriv n (fun z => Complex.exp (f z)) x‖ₑ
              = ENNReal.ofReal (R ^ n / (n.factorial : ℝ) ^ s) *
                  ‖∑' k : ℕ, iteratedDeriv n
                    (fun z => (f z) ^ k / (k.factorial : ℂ)) x‖ₑ := by
                rw [iteratedDeriv_cexp_eq_tsum hf n x]
            _ ≤ ENNReal.ofReal (R ^ n / (n.factorial : ℝ) ^ s) *
                  ∑' k : ℕ, ‖iteratedDeriv n
                    (fun z => (f z) ^ k / (k.factorial : ℂ)) x‖ₑ :=
                mul_le_mul_right eNorm_tsum_le_tsum_eNorm _
            _ = ∑' k : ℕ, ENNReal.ofReal (R ^ n / (n.factorial : ℝ) ^ s) *
                  ‖iteratedDeriv n (fun z => (f z) ^ k / (k.factorial : ℂ)) x‖ₑ :=
                (ENNReal.tsum_mul_left).symm
            _ ≤ ∑' k : ℕ, ENNReal.ofReal (R ^ n / (n.factorial : ℝ) ^ s) *
                  ⨆ y ∈ J, ‖iteratedDeriv n
                    (fun z => (f z) ^ k / (k.factorial : ℂ)) y‖ₑ :=
                tsum_le_tsum fun k => mul_le_mul_right (le_iSup₂
                  (f := fun y _ => ‖iteratedDeriv n
                    (fun z => (f z) ^ k / (k.factorial : ℂ)) y‖ₑ) x hx) _

end CftAnyons
