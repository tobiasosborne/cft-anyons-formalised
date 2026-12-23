/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries

/-! # A fast converging sequence of smooth functions lies on a smooth curve

Let smooth functions `f k` on the line converge to `f₀` so fast that the first `k` derivatives of
`f k - f₀` are at most `2 ^ (-k ^ 2)`. Then there is a smooth function `F` of two variables with
`F (2 ^ (-k)) = f k` and `F 0 = f₀`. It is `f₀ t + ∑' k, χ (2 ^ k * s) • (f k t - f₀ t)` with a bump
function `χ` at `1`. An `i`-th derivative of a summand costs at most a factor `2 ^ (k * i)`. -/

@[expose] public section

open Filter Set
open scoped ContDiff

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The iterated derivatives of a function of one variable after a linear form. -/
private theorem norm_iteratedFDeriv_linearForm_le {g : ℝ → E} (hg : ContDiff ℝ ∞ g) (L : V →L[ℝ] ℝ)
    (i : ℕ) (x : V) :
    ‖iteratedFDeriv ℝ i (fun y ↦ g (L y)) x‖ ≤ ‖iteratedDeriv i g (L x)‖ * ‖L‖ ^ i := by
  change ‖iteratedFDeriv ℝ i (g ∘ L) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hg x (mod_cast le_top),
    ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  simpa using (iteratedFDeriv ℝ i g (L x)).norm_compContinuousLinearMap_le fun _ ↦ L

/-- The bound of the `i`-th derivative of the summand number `k > i`. -/
private theorem norm_iteratedFDeriv_summand_le {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {e : ℝ → E}
    (he : ContDiff ℝ ∞ e) {i k : ℕ} (hik : i < k) {A : ℝ}
    (hA : ∀ l ≤ i, ∀ x, ‖iteratedDeriv l χ x‖ ≤ A)
    (hb : ∀ l ≤ k, ∀ t, ‖iteratedDeriv l e t‖ ≤ (1 / 2) ^ k ^ 2) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ i (fun p : ℝ × ℝ ↦ χ (2 ^ k * p.1) • e p.2) p‖ ≤
      2 ^ i * A * (1 / 2) ^ k := by
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA 0 i.zero_le 0)
  let L : ℝ × ℝ →L[ℝ] ℝ := (2 ^ k : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ
  have hL : ‖L‖ ≤ 2 ^ k := by
    refine L.opNorm_le_bound (by positivity) fun x ↦ ?_
    change ‖(2 : ℝ) ^ k * x.1‖ ≤ _
    rw [norm_mul, norm_pow, Real.norm_ofNat]
    gcongr
    exact norm_fst_le x
  have hterm (l : ℕ) (hl : l ∈ Finset.range (i + 1)) :
      (i.choose l : ℝ) * ‖iteratedFDeriv ℝ l (fun p : ℝ × ℝ ↦ χ (L p)) p‖ *
        ‖iteratedFDeriv ℝ (i - l) (fun p : ℝ × ℝ ↦ e (ContinuousLinearMap.snd ℝ ℝ ℝ p)) p‖ ≤
      i.choose l * (A * (1 / 2) ^ k) := by
    have hl' : l ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have h₁ : ‖iteratedFDeriv ℝ l (fun p : ℝ × ℝ ↦ χ (L p)) p‖ ≤ A * 2 ^ (k * i) := by
      refine (norm_iteratedFDeriv_linearForm_le hχ L l p).trans
        (mul_le_mul (hA l hl' _) ?_ (by positivity) hA₀)
      calc ‖L‖ ^ l ≤ (2 ^ k) ^ l := by gcongr
        _ ≤ (2 ^ k) ^ i := pow_le_pow_right₀ (one_le_pow₀ one_le_two) hl'
        _ = 2 ^ (k * i) := (pow_mul _ _ _).symm
    have h₂ : ‖iteratedFDeriv ℝ (i - l)
        (fun p : ℝ × ℝ ↦ e (ContinuousLinearMap.snd ℝ ℝ ℝ p)) p‖ ≤ (1 / 2) ^ k ^ 2 := by
      refine (norm_iteratedFDeriv_linearForm_le he _ _ p).trans ?_
      refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
          simpa using norm_snd_le x))).trans (hb _ (by lia) _)
    have h₃ : (2 : ℝ) ^ (k * i) * (1 / 2) ^ k ^ 2 ≤ (1 / 2) ^ k := by
      have hk : k * i + k ≤ k ^ 2 := by nlinarith
      calc (2 : ℝ) ^ (k * i) * (1 / 2) ^ k ^ 2
          ≤ 2 ^ (k * i) * (1 / 2) ^ (k * i + k) := by
            gcongr 2 ^ (k * i) * ?_
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
        _ = (1 / 2) ^ k := by
            rw [pow_add, ← mul_assoc, ← mul_pow]
            norm_num
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₃ hA₀
  refine (norm_iteratedFDeriv_smul_le (hχ.comp L.contDiff)
    (he.comp (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff) p (mod_cast le_top)).trans
      ((Finset.sum_le_sum hterm).trans_eq ?_)
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat,
    mul_assoc]

/-- A sequence of smooth functions that converges fast with all derivatives lies on a smooth curve:
there is a smooth `F` with `F (2 ^ (-k)) = f k` and `F 0 = f₀`. -/
theorem exists_contDiff_joining [CompleteSpace E] {f : ℕ → ℝ → E} {f₀ : ℝ → E}
    (hf : ∀ k, ContDiff ℝ ∞ (f k)) (hf₀ : ContDiff ℝ ∞ f₀)
    (hb : ∀ k, ∀ i ≤ k, ∀ t, ‖iteratedDeriv i (f k) t - iteratedDeriv i f₀ t‖ ≤ (1 / 2) ^ k ^ 2) :
    ∃ F : ℝ → ℝ → E, ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ F p.1 p.2) ∧ F 0 = f₀ ∧
      ∀ k : ℕ, F ((1 / 2) ^ k) = f k := by
  let χ : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  have hχ₀ {x : ℝ} (hx : x ≤ 1 / 2 ∨ 2 ≤ x) : χ x = 0 := by
    refine χ.zero_of_le_dist ?_
    change 1 / 2 ≤ |x - 1|
    rw [le_abs]
    rcases hx with hx | hx
    · right; linarith
    · left; linarith
  have hbd (l : ℕ) : ∃ C, ∀ x, ‖iteratedDeriv l χ x‖ ≤ C := by
    simp only [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact (hχ.continuous_iteratedFDeriv (mod_cast le_top)).bounded_above_of_compact_support
      (χ.hasCompactSupport.iteratedFDeriv l)
  choose C hC using hbd
  have hA (i l : ℕ) (hl : l ≤ i) (x : ℝ) :
      ‖iteratedDeriv l χ x‖ ≤ ∑ j ∈ Finset.range (i + 1), C j :=
    (hC l x).trans (Finset.single_le_sum (f := C)
      (fun j _ ↦ (norm_nonneg _).trans (hC j 0)) (Finset.mem_range.mpr (by lia)))
  have he (k : ℕ) : ContDiff ℝ ∞ (f k - f₀) := (hf k).sub hf₀
  have hb' (k i : ℕ) (hi : i ≤ k) (t : ℝ) :
      ‖iteratedDeriv i (f k - f₀) t‖ ≤ (1 / 2) ^ k ^ 2 := by
    rw [iteratedDeriv_sub ((hf k).contDiffAt.of_le (mod_cast le_top))
      (hf₀.contDiffAt.of_le (mod_cast le_top))]
    exact hb k i hi t
  refine ⟨fun s t ↦ f₀ t + ∑' k : ℕ, χ (2 ^ k * s) • (f k - f₀) t, ?_, ?_, fun j ↦ ?_⟩
  · refine (hf₀.comp contDiff_snd).add (contDiff_tsum_of_eventually
      (v := fun i k ↦ 2 ^ i * (∑ j ∈ Finset.range (i + 1), C j) * (1 / 2) ^ k)
      (fun k ↦ (hχ.comp (contDiff_const.mul contDiff_fst)).smul ((he k).comp contDiff_snd))
      (fun i _ ↦ summable_geometric_two.mul_left _) fun i _ ↦ ?_)
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop i] with k hk
    exact norm_iteratedFDeriv_summand_le hχ (he k) hk (hA i) (hb' k)
  · ext t
    simp [hχ₀ (x := 0) (by norm_num)]
  · ext t
    dsimp only
    rw [tsum_eq_single j fun k hk ↦ ?_]
    · have h₁ : (2 : ℝ) ^ j * (1 / 2) ^ j = 1 := by rw [← mul_pow]; norm_num
      rw [h₁, χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le), one_smul,
        Pi.sub_apply, add_sub_cancel]
    · rw [hχ₀, zero_smul]
      rcases hk.lt_or_gt with hk | hk
      · left
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hk
        calc (2 : ℝ) ^ k * (1 / 2) ^ (k + d + 1) = (1 / 2) ^ d * (1 / 2) := by
              rw [add_assoc, pow_add, ← mul_assoc, ← mul_pow, pow_succ]; norm_num
          _ ≤ 1 / 2 := mul_le_of_le_one_left (by norm_num)
              (pow_le_one₀ (by norm_num) (by norm_num))
      · right
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hk
        calc (2 : ℝ) ≤ 2 ^ d * 2 := le_mul_of_one_le_left (by norm_num) (one_le_pow₀ one_le_two)
          _ = 2 ^ (j + d + 1) * (1 / 2) ^ j := by
              rw [add_assoc, pow_add, mul_right_comm, ← mul_pow, pow_succ]; norm_num
