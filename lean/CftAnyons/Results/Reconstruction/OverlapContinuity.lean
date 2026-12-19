/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Reconstruction.OverlapContinuity.Finite

/-! # The trace defect, upper tail, and fractional overlap -/

@[expose] public section

open scoped InnerProductSpace ComplexOrder
open ContinuousLinearMap

namespace CftAnyons

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

local instance : CompleteSpace K := FiniteDimensional.completeSpace ℂ K

private theorem exists_trace_one_eigenbasis (A : K →L[ℂ] K) (hA : 0 ≤ A)
    (ht : LinearMap.trace ℂ K A = 1) :
    ∃ (u : OrthonormalBasis (Fin (Module.finrank ℂ K)) ℂ K)
      (a : Fin (Module.finrank ℂ K) → ℝ),
      (∀ i, 0 ≤ a i) ∧ (∑ i, a i = 1) ∧ ∀ i, A (u i) = (a i : ℂ) • u i := by
  let h := hA.isSelfAdjoint.isSymmetric
  refine ⟨h.eigenvectorBasis rfl, h.eigenvalues rfl, ?_, ?_, h.apply_eigenvectorBasis rfl⟩
  · intro i
    exact eigenvalue_nonneg_of_nonneg (h.hasEigenvalue_eigenvalues rfl i)
      (nonneg_iff_isPositive.mp hA).re_inner_nonneg_right
  · rw [← h.re_trace_eq_sum_eigenvalues rfl, ht]
    rfl

open Filter

/-- The uniform trace-defect test and the fractional-overlap test along an arbitrary filter
are equivalent. `module: overlap-continuity.tests_iff` -/
theorem posPart_test_iff_fractional_overlap_test {α : Type*} (l : Filter α) {K : α → Type*}
    [∀ N, NormedAddCommGroup (K N)] [∀ N, InnerProductSpace ℂ (K N)]
    [∀ N, FiniteDimensional ℂ (K N)]
    (R S : ∀ N, K N →L[ℂ] K N) (hR : ∀ N, 0 ≤ R N) (hS : ∀ N, 0 ≤ S N)
    (hR1 : ∀ N, LinearMap.trace ℂ (K N) (R N) = 1)
    (hS1 : ∀ N, LinearMap.trace ℂ (K N) (S N) = 1) :
    (∀ ε > 0, ∃ L : ℝ, ∀ᶠ N in l,
      (LinearMap.trace ℂ (K N) ((R N - (L : ℂ) • S N)⁺ : K N →L[ℂ] K N)).re ≤ ε) ↔
    (∀ ε > 0, ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ t, 0 < t → t < t₀ → ∀ᶠ N in l,
      1 - ε ≤ (LinearMap.trace ℂ (K N) (R N ^ (1 - t) * S N ^ t : K N →L[ℂ] K N)).re) := by
  choose u r hr hr1 hur using fun N ↦ exists_trace_one_eigenbasis (R N) (hR N) (hR1 N)
  choose v s hs hs1 hvs using fun N ↦ exists_trace_one_eigenbasis (S N) (hS N) (hS1 N)
  let d (N : α) (L : ℝ) :=
    (LinearMap.trace ℂ (K N) ((R N - (L : ℂ) • S N)⁺ : K N →L[ℂ] K N)).re
  let q (N : α) (t : ℝ) :=
    (LinearMap.trace ℂ (K N) (R N ^ (1 - t) * S N ^ t : K N →L[ℂ] K N)).re
  let T (N : α) (k : ℝ) :=
    ∑ i, ∑ j, if k * s N j < r N i then r N i * ‖⟪u N i, v N j⟫_ℂ‖ ^ 2 else 0
  have hd N : Antitone (d N) := by
    intro L M hLM
    have hsa (a : ℝ) : IsSelfAdjoint (R N - (a : ℂ) • S N) :=
      (hR N).isSelfAdjoint.sub ((show IsSelfAdjoint (a : ℂ) from Complex.conj_ofReal a).smul
        (hS N).isSelfAdjoint)
    apply LinearMap.re_trace_posPart_mono (hsa M) (hsa L)
    exact sub_le_sub_left (smul_le_smul_of_nonneg_right
      (show (L : ℂ) ≤ (M : ℂ) by simpa [Complex.le_def] using hLM) (hS N)) _
  have hab N L hL k hk : d N L ≤ T N k + k / L :=
    trace_posPart_le_tail (u N) (v N) (r N) (s N) (hr N) (hs N) (hr1 N) (hs1 N)
      (R N) (S N) (hur N) (hvs N) L hL k hk
  have hba N L hL k hk : √(T N k) ≤ √(d N L) + √(L / k) :=
    sqrt_tail_le (u N) (v N) (r N) (s N) (hr N) (hs N) (hr1 N) (hs1 N)
      (R N) (S N) (hur N) (hvs N) L hL k hk
  have hq N k hk t ht ht' :
      (1 - k ^ (-t)) * T N k - t ≤ 1 - q N t ∧ 1 - q N t ≤ 1 - k ^ (-t) + T N k :=
    (fractional_overlap_bounds (u N) (v N) (r N) (s N) (hr N) (hs N) (hr1 N) (hs1 N)
      (R N) (S N) (hur N) (hvs N) k hk t ht ht').2.2
  change (∀ ε > 0, ∃ L, ∀ᶠ N in l, d N L ≤ ε) ↔
    (∀ ε > 0, ∃ t₀, 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ t, 0 < t → t < t₀ →
      ∀ᶠ N in l, 1 - ε ≤ q N t)
  calc
    _ ↔ ∀ ε > 0, ∃ k > 1, ∀ᶠ N in l, T N k ≤ ε := by
      constructor
      · intro H ε hε
        obtain ⟨L₀, hL₀⟩ := H (ε / 4) (by positivity)
        let L := max 1 L₀
        have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
        let k := 1 + L / (ε / 4)
        have hk : 1 < k := lt_add_of_pos_right _ (by positivity)
        have hlk : L / k ≤ ε / 4 := by
          apply (div_le_iff₀ (zero_lt_one.trans hk)).2
          calc
            L = ε / 4 * (L / (ε / 4)) := by field_simp
            _ ≤ ε / 4 * k := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
              (by positivity)
        refine ⟨k, hk, ?_⟩
        filter_upwards [hL₀] with N hN
        have h := (hba N L hL k hk).trans (add_le_add
          (Real.sqrt_le_sqrt ((hd N (le_max_right _ _)).trans hN)) (Real.sqrt_le_sqrt hlk))
        have hh : √(ε / 4) + √(ε / 4) = √ε := by
          rw [Real.sqrt_div hε.le, show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]]
          ring
        rw [hh] at h
        exact (Real.sqrt_le_sqrt_iff hε.le).1 h
      · intro H ε hε
        obtain ⟨k, hk, hT⟩ := H (ε / 2) (by positivity)
        have hk0 : 0 < k := zero_lt_one.trans hk
        let L := k / (ε / 2)
        have hL : 0 < L := by positivity
        refine ⟨L, ?_⟩
        filter_upwards [hT] with N hN
        have h := hab N L hL k hk
        have he : k / L = ε / 2 := by dsimp [L]; field_simp
        rw [he] at h
        linarith
    _ ↔ _ := by
      constructor
      · intro H ε hε
        obtain ⟨k, hk, hT⟩ := H (ε / 2) (by positivity)
        have hlog := Real.log_pos hk
        let t₀ := min 1 (ε / (2 * Real.log k))
        refine ⟨t₀, lt_min zero_lt_one (by positivity), min_le_left _ _, ?_⟩
        intro t ht htt₀
        have ht1 := htt₀.trans_le (min_le_left _ _)
        have htlog : t * (2 * Real.log k) ≤ ε :=
          (le_div_iff₀ (by positivity)).1 (htt₀.le.trans (min_le_right _ _))
        have hexp := Real.add_one_le_exp (Real.log k * (-t))
        filter_upwards [hT] with N hN
        have h := (hq N k hk t ht ht1).2
        rw [Real.rpow_def_of_pos (zero_lt_one.trans hk)] at h
        linarith
      · intro H ε hε
        obtain ⟨t₀, ht₀, ht₀₁, htq⟩ := H (ε / 4) (by positivity)
        let t := min (t₀ / 2) (ε / 4)
        have ht : 0 < t := lt_min (by positivity) (by positivity)
        have htt₀ : t < t₀ := (min_le_left _ _).trans_lt (by linarith)
        have hte : t ≤ ε / 4 := min_le_right _ _
        let k := (2 : ℝ) ^ t⁻¹
        have hk : 1 < k := Real.one_lt_rpow (by norm_num) (inv_pos.mpr ht)
        have hk' : k ^ (-t) = 1 / 2 := by
          dsimp [k]
          rw [← Real.rpow_mul (by norm_num), mul_neg, inv_mul_cancel₀ ht.ne', Real.rpow_neg_one]
          norm_num
        refine ⟨k, hk, ?_⟩
        filter_upwards [htq t ht htt₀] with N hN
        have h := (hq N k hk t ht (htt₀.trans_le ht₀₁)).1
        rw [hk'] at h
        linarith

end CftAnyons
