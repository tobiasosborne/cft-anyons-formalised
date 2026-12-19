/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.MomentInterpolation
public import CftAnyons.Results.Limits.OddMomentLocality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Log-convexity and uniform bounds for fine-chain moments -/

@[expose] public section

open scoped InnerProductSpace Nat
open Filter

namespace CftAnyons.FineChain

/-- Each fine-chain moment sequence is log-convex. -/
theorem moment_succ_sq_le {N : ℕ} [NeZero N] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (c : FineChain N H) (q : ZMod (2 * N)) (l : ℕ) :
    c.moment (l + 1) q ^ 2 ≤ c.moment l q * c.moment (l + 2) q := by
  let y (i : Fin 2) := if i = 0 then c.fourier q c.Ω else star (c.fourier q) c.Ω
  have h := (sum_inner_pow_sq_le_mul c.G c.G_nonneg Finset.univ y).2 l
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Fin.sum_univ_two, y, ite_true, h10, ite_false] at h
  have hn : (0 : ℝ) < 2 * N := by
    have := Nat.pos_of_ne_zero (NeZero.ne N)
    positivity
  simp only [moment_eq, Complex.add_re, div_pow, ← mul_div_mul_comm, ← pow_two (2 * (N : ℝ))]
  exact div_le_div_of_nonneg_right h (pow_nonneg hn.le 2)

private noncomputable def oddCoeffBound (n : ℕ) (a u : ℝ) : ℝ :=
  2 * 4 ^ (n + 1) * |a| ^ (2 * n + 1) * u ^ (2 * n + 3) *
    ((2 * n + 1)‼ : ℝ) * ((2 * n + 3)‼ : ℝ)

variable {H : ℕ+ → Type*} [∀ N, NormedAddCommGroup (H N)]
  [∀ N, InnerProductSpace ℂ (H N)] [∀ N, CompleteSpace (H N)]
  (c : ∀ N : ℕ+, FineChain N (H N)) (a u : ℝ)
  (hca : ∀ᶠ N : ℕ+ in atTop, (c N).a = a) (hu : ∀ᶠ N : ℕ+ in atTop, ∀ r, ‖(c N).U r‖ ≤ u)

include hca hu in
private theorem eventually_cos_coeffs (n : ℕ)
    (hT : ∀ᶠ N : ℕ+ in atTop, WordInvariant (c N).U (c N).Ω (2 * n + 3)) :
    ∀ᶠ N : ℕ+ in atTop, ∃ b : ℕ → ℝ, (∀ d, |b d| ≤ oddCoeffBound n a u) ∧
      ∀ q : ZMod (2 * (N : ℕ)), (c N).moment (2 * n + 1) q =
        ∑ d ∈ Finset.range (2 * n + 3), b d * Real.cos (d * (Real.pi * q.val / N)) := by
  filter_upwards [hca, hu, hT] with N hca hu hT
  simpa only [hca, oddCoeffBound] using (c N).exists_moment_odd_eq_sum_cos n hT u hu

include hca hu in
/-- Uniform local interaction bounds give a uniform bound on the odd moments. -/
theorem eventually_moment_odd_le (n : ℕ)
    (hT : ∀ᶠ N : ℕ+ in atTop, WordInvariant (c N).U (c N).Ω (2 * n + 3)) :
    ∃ B > 0, ∀ᶠ N : ℕ+ in atTop, ∀ q, (c N).moment (2 * n + 1) q ≤ B := by
  refine ⟨(2 * n + 3 : ℕ) * |oddCoeffBound n a u| + 1, by positivity, ?_⟩
  filter_upwards [eventually_cos_coeffs c a u hca hu n hT] with N h
  obtain ⟨b, hb, hq⟩ := h
  intro q
  rw [hq]
  calc
    _ ≤ ∑ d ∈ Finset.range (2 * n + 3), |oddCoeffBound n a u| :=
      Finset.sum_le_sum fun d _ ↦ calc
        _ ≤ |b d * Real.cos (d * (Real.pi * q.val / N))| := le_abs_self _
        _ ≤ |oddCoeffBound n a u| := by
          rw [abs_mul]
          exact (mul_le_mul ((hb d).trans (le_abs_self _)) (Real.abs_cos_le_one _)
            (abs_nonneg _) (abs_nonneg _)).trans_eq (mul_one _)
    _ ≤ _ := by simp

include hca hu in
/-- The odd moments vary at most quadratically near the staggered index. -/
theorem eventually_abs_moment_odd_sub_staggered_le (n : ℕ)
    (hT : ∀ᶠ N : ℕ+ in atTop, WordInvariant (c N).U (c N).Ω (2 * n + 3)) :
    ∃ C > 0, ∀ᶠ N : ℕ+ in atTop, ∀ j : ℕ, j < (N : ℕ) →
      |(c N).moment (2 * n + 1) ((N : ℕ) + (j : ZMod (2 * (N : ℕ)))) -
        (c N).moment (2 * n + 1) (N : ℕ)| ≤ C * ((j : ℝ) / N) ^ 2 := by
  let K := |oddCoeffBound n a u|
  let C := (∑ d ∈ Finset.range (2 * n + 3), K * ((d : ℝ) * Real.pi) ^ 2 / 2) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_cos_coeffs c a u hca hu n hT] with N h
  obtain ⟨b, hb, hq⟩ := h
  intro j hj
  have hn : (0 : ℝ) < N := by exact_mod_cast N.pos
  have hval : ((N : ℕ) : ZMod (2 * (N : ℕ))).val = N :=
    ZMod.val_natCast_of_lt (by have := N.pos; omega)
  have hval' : ((N : ℕ) + (j : ZMod (2 * (N : ℕ)))).val = (N : ℕ) + j := by
    rw [← Nat.cast_add, ZMod.val_natCast_of_lt (by omega)]
  rw [hq, hq, hval, hval', Nat.cast_add, mul_div_cancel_right₀ _ hn.ne', ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ d ∈ Finset.range (2 * n + 3), |b d * Real.cos (d * (Real.pi * ((N : ℝ) + j) / N)) -
      b d * Real.cos (d * Real.pi)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Finset.range (2 * n + 3), K * ((d : ℝ) * Real.pi) ^ 2 / 2 *
        ((j : ℝ) / N) ^ 2 := by
      apply Finset.sum_le_sum
      intro d _
      let θ := (d : ℝ) * Real.pi * ((j : ℝ) / N)
      rw [show (d : ℝ) * (Real.pi * ((N : ℝ) + j) / N) = θ + (d : ℝ) * Real.pi by
        dsimp [θ]; field_simp [hn.ne']; ring,
        Real.cos_add_nat_mul_pi, Real.cos_nat_mul_pi, ← mul_sub, ← mul_sub_one, abs_mul,
        abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonpos (sub_nonpos.mpr
          (Real.cos_le_one θ)), neg_sub]
      have hcos : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
        rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul_eq_one_sub]
        nlinarith only [Real.sin_sq_le_sq (x := θ / 2)]
      calc
        _ ≤ K * (θ ^ 2 / 2) := mul_le_mul ((hb d).trans (le_abs_self _)) hcos
          (sub_nonneg.mpr (Real.cos_le_one θ)) (abs_nonneg _)
        _ = _ := by dsimp [θ]; ring
    _ ≤ _ := by
      dsimp [C]
      rw [← Finset.sum_mul, add_mul, one_mul]
      exact le_add_of_nonneg_right (sq_nonneg _)

end CftAnyons.FineChain
