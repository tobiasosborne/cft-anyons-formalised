/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.HarmonicBounds
public import CftAnyons.Results.Limits.StaggeredLowerBound.FirstMoment
public import CftAnyons.Results.Limits.StaggeredLowerBound.MomentBounds
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # Lower bounds on staggered moments from vacuum targets -/

@[expose] public section

open scoped InnerProductSpace LaurentPolynomial Topology
open Filter LaurentPolynomial

namespace CftAnyons.FineChain

local notation "evR" => LaurentPolynomial.eval₂ (RingHom.id ℝ)
local notation "κ(" n ")" => ((n : ℝ) / (2 * Real.pi))
local notation "F(" c "," W "," n "," k ")" =>
  ⟪FineChain.Ω (c n), ⁅FineChain.filteredMode (c n) κ(n) W (-k),
    ⁅Complex.ofReal κ(n) • FineChain.G (c n), FineChain.filteredMode (c n) κ(n) W k⁆⁆
      (FineChain.Ω (c n))⟫_ℂ

variable {H : ℕ+ → Type*} [∀ N, NormedAddCommGroup (H N)]
  [∀ N, InnerProductSpace ℂ (H N)] [∀ N, CompleteSpace (H N)]
  (c : ∀ N : ℕ+, FineChain N (H N))
  (W : ℝ[T;T⁻¹]) (hW1 : evR 1 W = 2) (hW0 : evR (-1) W = 0)
  (a u : ℝ) (ha : a ≠ 0)
  (hca : ∀ᶠ N in atTop, (c N).a = a) (hu : ∀ᶠ N in atTop, ∀ r, ‖(c N).U r‖ ≤ u)
  (cc : ℝ) (hcc : 0 < cc)
  (h1 : Tendsto (fun N : ℕ+ ↦ F(c,W,N,(1 : ℤ))) atTop (𝓝 0))
  (h2 : Tendsto (fun N : ℕ+ ↦ F(c,W,N,(2 : ℤ))) atTop (𝓝 ((2 * cc : ℝ) : ℂ)))

include hW1 hW0 ha hca hu hcc h1 h2 in
/-- The third moment stays uniformly positive at the staggered index and its right neighbor.
`module: staggered-lower-bound.third` -/
theorem exists_le_moment_three_staggered
    (hT : ∀ᶠ N in atTop, WordInvariant (c N).U (c N).Ω 5) :
    ∃ μ > 0, ∀ᶠ N : ℕ+ in atTop,
      μ ≤ (c N).moment 3 (N : ℕ) ∧ μ ≤ (c N).moment 3 (↑(N : ℕ) + 1) := by
  obtain ⟨b, hb, hfirst⟩ := eventually_le_moment_one_near_staggered
    c W hW1 hW0 a u ha hca hu cc hcc h1 h2 (hT.mono fun _ h ↦ h.mono (by decide))
  obtain ⟨C, hC, hvariation⟩ := eventually_abs_moment_odd_sub_staggered_le c a u hca hu 1 hT
  let β := Real.sqrt (b ^ 3 / (2 * C))
  have hβ : 0 < β := Real.sqrt_pos.2 (by positivity)
  have hβsq : β ^ 2 = b ^ 3 / (2 * C) := Real.sq_sqrt (by positivity)
  let L := 4 * u ^ 2 / β + 1
  let ε := Real.exp (-L) / 4
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε₁ : ε ≤ 1 / 4 := by
    have hL : 0 ≤ L := by dsimp [L]; positivity
    have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL)
    dsimp [ε]
    linarith only [he]
  have hsize : ∀ᶠ N : ℕ+ in atTop, 2 / ε ≤ (N : ℝ) :=
    PNat.tendsto_coe_real_atTop.eventually (eventually_ge_atTop _)
  have hcenter : ∀ᶠ N : ℕ+ in atTop, C * ε ^ 2 ≤ (c N).moment 3 (N : ℕ) := by
    filter_upwards [hsize, hu, hfirst, hvariation] with N hsize hu hfirst hvariation
    have hN : (0 : ℝ) < N := by exact_mod_cast N.pos
    have hNε : 2 ≤ (N : ℝ) * ε := (div_le_iff₀ hε).mp hsize
    by_contra! hsmall
    let l := ⌊(N : ℝ) * ε⌋₊ + 1
    let r := ⌊(N : ℝ) / 2⌋₊ + 1
    have hl : 0 < l := by dsimp [l]; omega
    have hl' : (0 : ℝ) < l := by exact_mod_cast hl
    have hlower : (N : ℝ) * ε < l := by simpa [l] using Nat.lt_floor_add_one ((N : ℝ) * ε)
    have hupper : (l : ℝ) ≤ 2 * (N : ℝ) * ε := by
      have h := Nat.floor_le (show 0 ≤ (N : ℝ) * ε by positivity)
      dsimp [l]
      push_cast
      linarith only [h, hNε]
    have hr : (N : ℝ) / 2 < r := by simpa [r] using Nat.lt_floor_add_one ((N : ℝ) / 2)
    have hlr : l ≤ r := by
      have h := mul_le_mul_of_nonneg_left hε₁ hN.le
      exact_mod_cast (show (l : ℝ) ≤ r by linarith only [hupper, hr, h])
    have hjbounds (j : ℕ) (hj : j ∈ Finset.Ico l r) :
        0 < j ∧ 2 * j ≤ (N : ℕ) ∧ ε ≤ (j : ℝ) / N := by
      obtain ⟨hjl, hjr⟩ := Finset.mem_Ico.mp hj
      have hjr' : (j : ℝ) ≤ ⌊(N : ℝ) / 2⌋₊ := by
        dsimp [r] at hjr
        exact_mod_cast Nat.lt_succ_iff.mp hjr
      have hjl' : (l : ℝ) ≤ j := by exact_mod_cast hjl
      refine ⟨hl.trans_le hjl, ?_, (le_div_iff₀ hN).2 (by linarith only [hlower, hjl'])⟩
      have h := hjr'.trans (Nat.floor_le (show (0 : ℝ) ≤ (N : ℝ) / 2 by positivity))
      exact_mod_cast (show 2 * (j : ℝ) ≤ N by linarith only [h])
    let q (j : ℕ) : ZMod (2 * (N : ℕ)) := (N : ℕ) + j
    have hval (j : ℕ) (hj : j ∈ Finset.Ico l r) : (q j).val = (N : ℕ) + j := by
      have h := (hjbounds j hj).2.1
      unfold q
      rw [← Nat.cast_add, ZMod.val_natCast_of_lt (by have := N.pos; omega)]
    have hlb (j : ℕ) (hj : j ∈ Finset.Ico l r) : β * (N : ℝ) / j ≤ (c N).moment 0 (q j) := by
      obtain ⟨hj0, hjN, hjε⟩ := hjbounds j hj
      have hjpos : (0 : ℝ) < j := by exact_mod_cast hj0
      have h3 := (abs_le.mp (hvariation j (by have := N.pos; omega))).2
      have hsq := pow_le_pow_left₀ hε.le hjε 2
      have h3' : (c N).moment 3 (q j) ≤ 2 * C * ((j : ℝ) / N) ^ 2 := by
        dsimp only [q]
        nlinarith only [h3, hsmall, mul_le_mul_of_nonneg_left hsq hC.le]
      have h := pow_le_mul_pow_of_sq_le_mul ((c N).moment · (q j))
        (fun i ↦ (c N).moment_nonneg i (q j)) ((c N).moment_succ_sq_le (q j))
        (show 0 ≤ 1 by decide) (show 1 ≤ 3 by decide)
      change (c N).moment 1 (q j) ^ 3 ≤ (c N).moment 0 (q j) ^ 2 * (c N).moment 3 (q j) ^ 1 at h
      rw [pow_one] at h
      have h' := (pow_le_pow_left₀ hb.le (hfirst j hjN) 3).trans
        (h.trans (mul_le_mul_of_nonneg_left h3' (sq_nonneg _)))
      have hsq' : β ^ 2 ≤ ((c N).moment 0 (q j) * ((j : ℝ) / N)) ^ 2 := by
        rw [hβsq, div_le_iff₀ (by positivity), mul_pow]
        nlinarith only [h']
      have hroot := (sq_le_sq₀ hβ.le (by positivity [(c N).moment_nonneg 0 (q j)])).mp hsq'
      rw [← mul_div_assoc, le_div_iff₀ hN] at hroot
      exact (div_le_iff₀ hjpos).2 hroot
    have hsum : β * (N : ℝ) * (∑ j ∈ Finset.Ico l r, (j : ℝ)⁻¹) ≤
        ∑ q', (c N).moment 0 q' := by
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ j ∈ Finset.Ico l r, (c N).moment 0 (q j) :=
          Finset.sum_le_sum fun j hj ↦ by simpa only [div_eq_mul_inv] using hlb j hj
        _ = ∑ q' ∈ (Finset.Ico l r).image q, (c N).moment 0 q' := by
          symm
          apply Finset.sum_image
          intro i hi j hj hij
          have h := congrArg ZMod.val hij
          rw [hval i hi, hval j hj] at h
          omega
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q' _ _ ↦
          (c N).moment_nonneg 0 q'
    have hratio : Real.exp L ≤ (r : ℝ) / l := by
      apply (le_div_iff₀ hl').2
      have he : Real.exp L * (2 * (N : ℝ) * ε) = (N : ℝ) / 2 := by
        dsimp [ε]
        rw [Real.exp_neg]
        field_simp [Real.exp_ne_zero]
        ring
      exact (mul_le_mul_of_nonneg_left hupper (Real.exp_pos L).le).trans (he.trans_le hr.le)
    have hlog := Real.log_le_log (Real.exp_pos L) hratio
    rw [Real.log_exp] at hlog
    have hp := (c N).sum_moment_zero u hu |>.2
    rw [← div_eq_inv_mul, div_le_iff₀ (by positivity)] at hp
    have hle := hlog.trans (Real.log_natCast_div_le_sum_Ico_inv hl hlr)
    have hcontra := (mul_le_mul_of_nonneg_left hle (show 0 ≤ β * (N : ℝ) by positivity)).trans
      (hsum.trans hp)
    have hdone : β * L ≤ 4 * u ^ 2 := by
      apply le_of_mul_le_mul_right _ hN
      linarith only [hcontra]
    have he : β * L = 4 * u ^ 2 + β := by dsimp [L]; field_simp [hβ.ne']
    linarith only [hdone, he, hβ]
  have hvar : Tendsto (fun N : ℕ+ ↦ C * (1 / (N : ℝ)) ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using
      ((PNat.tendsto_coe_real_atTop.const_div_atTop 1).pow 2).const_mul C
  have hμ : 0 < C * ε ^ 2 / 2 := by positivity
  refine ⟨C * ε ^ 2 / 2, hμ, ?_⟩
  filter_upwards [hcenter, hvariation, hvar.eventually (gt_mem_nhds hμ),
    tendsto_PNat_val_atTop_atTop.eventually (eventually_ge_atTop 2)] with N hm hv he hN
  have hv := (abs_le.mp (hv 1 (by omega))).1
  push_cast at hv
  exact ⟨by linarith only [hm, hμ], by linarith only [hm, hv, he]⟩

private theorem sqrt_div_le_of_le_mul_sq {b B z : ℝ} (hB : 0 < B) (hz : 0 ≤ z)
    (h : b ≤ B * z ^ 2) : Real.sqrt (b / B) ≤ z := by
  rw [Real.sqrt_le_iff]
  exact ⟨hz, (div_le_iff₀ hB).2 (by simpa only [mul_comm] using h)⟩

include hW1 hW0 ha hca hu hcc h1 h2 in
/-- Every positive even order has a uniform lower bound at the neighboring staggered index.
`module: staggered-lower-bound.even` -/
theorem exists_le_moment_even_staggered (R : ℕ) (hR : 1 ≤ R)
    (hT : ∀ᶠ N in atTop, WordInvariant (c N).U (c N).Ω (2 * R + 5)) :
    ∃ μ > 0, ∀ᶠ N : ℕ+ in atTop, μ ≤ (c N).moment (2 * R) (↑(N : ℕ) + 1) := by
  obtain ⟨μ, hμ, hm⟩ := exists_le_moment_three_staggered c W hW1 hW0 a u ha hca hu cc hcc h1 h2
    (hT.mono fun _ h ↦ h.mono (by omega))
  by_cases hr : R = 1
  · subst R
    obtain ⟨B, hB, hbound⟩ := eventually_moment_odd_le c a u hca hu 2
      (hT.mono fun _ h ↦ h.mono (by decide))
    refine ⟨Real.sqrt (μ ^ 3 / B), Real.sqrt_pos.2 (by positivity), ?_⟩
    filter_upwards [hm, hbound] with N hm hbound
    let q : ZMod (2 * (N : ℕ)) := ↑(N : ℕ) + 1
    have h := pow_le_mul_pow_of_sq_le_mul ((c N).moment · q)
      (fun i ↦ (c N).moment_nonneg i q) ((c N).moment_succ_sq_le q)
      (show 2 ≤ 3 by decide) (show 3 ≤ 5 by decide)
    change (c N).moment 3 q ^ 3 ≤ (c N).moment 2 q ^ 2 * (c N).moment 5 q ^ 1 at h
    rw [pow_one] at h
    exact sqrt_div_le_of_le_mul_sq hB ((c N).moment_nonneg 2 q)
      ((pow_le_pow_left₀ hμ.le hm.2 3).trans (h.trans (by
        rw [mul_comm B]; exact mul_le_mul_of_nonneg_left (hbound q) (sq_nonneg _))))
  · obtain ⟨B, hB, hbound⟩ := eventually_moment_odd_le c a u hca hu 0
      (hT.mono fun _ h ↦ h.mono (by omega))
    refine ⟨Real.sqrt (μ ^ (2 * R - 1) / B ^ (2 * R - 3)), Real.sqrt_pos.2 (by positivity), ?_⟩
    filter_upwards [hm, hbound] with N hm hbound
    let q : ZMod (2 * (N : ℕ)) := ↑(N : ℕ) + 1
    have h := pow_le_mul_pow_of_sq_le_mul ((c N).moment · q)
      (fun i ↦ (c N).moment_nonneg i q) ((c N).moment_succ_sq_le q)
      (show 1 ≤ 3 by decide) (show 3 ≤ 2 * R by omega)
    exact sqrt_div_le_of_le_mul_sq (pow_pos hB _) ((c N).moment_nonneg _ q)
      ((pow_le_pow_left₀ hμ.le hm.2 _).trans (h.trans
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ ((c N).moment_nonneg 1 q) (hbound q) _) (sq_nonneg _))))

end CftAnyons.FineChain
