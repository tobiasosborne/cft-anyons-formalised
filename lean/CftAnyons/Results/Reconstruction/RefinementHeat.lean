/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Reconstruction.RefinementHeatStep

/-!
# The heat trace along a refinement chain

Module `refinement-heat`. A chain of refinement inequalities at the first power,
`U† (1 + D k ⊗ 1 + c k 1 ⊗ N k) U ≤ (1 + ε k) (1 + D (k + 1))`, bounds the heat trace of every
`D k` by the product of the heat traces of the details `c j N j`. When the detail costs grow
geometrically with the size and the multiplicities grow at most linearly, the bound does not depend
on the length of the chain.

## Main results

* `CftAnyons.refinement_heat_chain`: the bound by the heat traces of the details.
* `CftAnyons.sum_mul_exp_neg_le_of_geometric`: the sum over geometrically growing sizes.
* `CftAnyons.refinement_heat_bound`: the bound uniform in the depth.
-/

@[expose] public section

open scoped InnerProduct InnerProductSpace TensorProduct

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

/-- The heat trace of a self-adjoint operator is nonnegative. -/
private theorem re_trace_exp_neg_smul_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (s : ℝ) : 0 ≤ (LinearMap.trace ℂ H (NormedSpace.exp (-s • T) : H →L[ℂ] H)).re := by
  rw [re_trace_exp_neg_smul_eq_sum_bottomEnergy T hT]
  exact Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le

/-- The partial products of the losses are controlled by `r`. -/
private theorem mul_prod_range_le_one {L : ℕ} {ε : ℕ → ℝ} {r : ℝ} (hε : ∀ k < L, 0 ≤ ε k)
    (hr0 : 0 < r) (hr : r * ∏ k ∈ Finset.range L, (1 + ε k) ≤ 1) {k : ℕ} (hk : k ≤ L) :
    r * ∏ i ∈ Finset.range k, (1 + ε i) ≤ 1 := by
  have h1 : ∀ i < L, 1 ≤ 1 + ε i := fun i hi ↦ le_add_of_nonneg_right (hε i hi)
  refine (mul_le_mul_of_nonneg_left ?_ hr0.le).trans hr
  exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.range_subset_range.2 hk)
    (fun i hi ↦ zero_le_one.trans (h1 i ((Finset.mem_range.1 hi).trans_le hk)))
    fun i hi _ ↦ h1 i (Finset.mem_range.1 hi)

/-- Along a chain of refinement steps the heat trace is at most `exp s` times the dimension of the
first space times the product of the heat traces of the details at the times `r s c j`, where `r`
controls the product of the losses. `module: refinement-heat.chain` -/
theorem refinement_heat_chain (L : ℕ) (K F : ℕ → Type*)
    [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    [∀ k, FiniteDimensional ℂ (K k)]
    [∀ k, NormedAddCommGroup (F k)] [∀ k, InnerProductSpace ℂ (F k)]
    [∀ k, FiniteDimensional ℂ (F k)]
    (D : ∀ k, K k →L[ℂ] K k) (N : ∀ k, F k →L[ℂ] F k)
    (U : ∀ k, K (k + 1) →L[ℂ] K k ⊗[ℂ] F k) (c ε : ℕ → ℝ) (r : ℝ)
    (hD : ∀ k ≤ L, IsSelfAdjoint (D k)) (hD0 : 0 ≤ D 0) (hN : ∀ k < L, 0 ≤ N k)
    (hc : ∀ k < L, 0 ≤ c k) (hU : ∀ k < L, (U k)† ∘L U k = 1) (hε : ∀ k < L, 0 ≤ ε k)
    (hstep : ∀ k < L, (U k)† ∘L (1 + ((D k).rTensor (F k) + c k • (N k).lTensor (K k))) ∘L U k ≤
      (1 + ε k) • (1 + D (k + 1)))
    (hr0 : 0 < r) (hr : r * ∏ k ∈ Finset.range L, (1 + ε k) ≤ 1) (s : ℝ) (hs : 0 ≤ s) :
    ∀ k ≤ L,
      (LinearMap.trace ℂ (K k) (NormedSpace.exp (-s • D k) : K k →L[ℂ] K k)).re ≤
        Real.exp s * (Module.finrank ℂ (K 0) : ℝ) *
          ∏ j ∈ Finset.range k, (LinearMap.trace ℂ (F j)
            (NormedSpace.exp (-(r * s * c j) • N j) : F j →L[ℂ] F j)).re := by
  -- the induction is over all times and over all controls of the partial product
  suffices key : ∀ k ≤ L, ∀ t : ℝ, 0 ≤ t → ∀ q : ℝ, 0 < q →
      q * ∏ i ∈ Finset.range k, (1 + ε i) ≤ 1 →
      (LinearMap.trace ℂ (K k) (NormedSpace.exp (-t • D k) : K k →L[ℂ] K k)).re ≤
        Real.exp t * (Module.finrank ℂ (K 0) : ℝ) *
          ∏ j ∈ Finset.range k,
            (LinearMap.trace ℂ (F j) (NormedSpace.exp (-(q * t * c j) • N j) : F j →L[ℂ] F j)).re
    from fun k hk ↦ key k hk s hs r hr0 (mul_prod_range_le_one hε hr0 hr hk)
  intro k
  induction k with
  | zero =>
    intro _ t ht q _ _
    rw [Finset.prod_range_zero, mul_one]
    exact ((re_trace_exp_neg_smul_anti (D 0) hD0).2 t ht).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (Real.one_le_exp ht))
  | succ k ih =>
    intro hk t ht q hq0 hq
    have hkL : k < L := hk
    have hε1 : 0 < 1 + ε k := by linarith [hε k hkL]
    have hta : 0 ≤ t * (1 + ε k)⁻¹ := mul_nonneg ht (inv_nonneg.2 hε1.le)
    rw [Finset.prod_range_succ, mul_comm (∏ i ∈ Finset.range k, (1 + ε i)), ← mul_assoc] at hq
    have hP : 1 ≤ ∏ i ∈ Finset.range k, (1 + ε i) := Finset.one_le_prod₀ fun i hi ↦
      le_add_of_nonneg_right (hε i ((Finset.mem_range.1 hi).trans hkL))
    have hqa : q ≤ (1 + ε k)⁻¹ := by
      rw [← one_div, le_div_iff₀ hε1]
      exact (le_mul_of_one_le_right (mul_pos hq0 hε1).le hP).trans hq
    have h1 := ih hkL.le (t * (1 + ε k)⁻¹) hta (q * (1 + ε k)) (mul_pos hq0 hε1) hq
    have htime : q * (1 + ε k) * (t * (1 + ε k)⁻¹) = q * t := by
      field_simp
    rw [htime] at h1
    have h2 := (re_trace_exp_neg_smul_anti (N k) (hN k hkL)).1 (q * t * c k)
      (t * (1 + ε k)⁻¹ * c k) (mul_le_mul_of_nonneg_right
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hqa ht) (hc k hkL))
    have h3 := refinement_heat_step (D k) (hD k hkL.le) (N k) (hN k hkL).isSelfAdjoint (c k)
      (D (k + 1)) (hD _ hk) (U k) (hU k hkL) (ε k) (hε k hkL) (hstep k hkL) t ht
    have hprod : 0 ≤ ∏ j ∈ Finset.range k, (LinearMap.trace ℂ (F j)
        (NormedSpace.exp (-(q * t * c j) • N j) : F j →L[ℂ] F j)).re :=
      Finset.prod_nonneg fun j hj ↦ re_trace_exp_neg_smul_nonneg _
        (hN j ((Finset.mem_range.1 hj).trans hkL)).isSelfAdjoint _
    refine h3.trans ((mul_le_mul (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) h2
      (re_trace_exp_neg_smul_nonneg _ (hN k hkL).isSelfAdjoint _) (by positivity)).trans_eq ?_)
    have hexp : Real.exp t =
        Real.exp (t * (1 - (1 + ε k)⁻¹)) * Real.exp (t * (1 + ε k)⁻¹) := by
      rw [← Real.exp_add]
      ring_nf
    rw [Finset.prod_range_succ, hexp]
    ring

/-- For sizes that grow at least geometrically, the sum of `n k * exp (-(x * n k))` is at most
`1 / ((1 - β) * x)`, for any number of terms. `module: refinement-heat.schedule` -/
theorem sum_mul_exp_neg_le_of_geometric (β x : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (hx : 0 < x)
    (n : ℕ → ℝ) (m : ℕ) (hn0 : 0 ≤ n 0) (hn : ∀ k, k + 1 < m → n k ≤ β * n (k + 1)) :
    ∑ k ∈ Finset.range m, n k * Real.exp (-(x * n k)) ≤ 1 / ((1 - β) * x) := by
  have hpos : 0 < (1 - β) * x := mul_pos (sub_pos.2 hβ1) hx
  have hterm (y : ℝ) : (1 - β) * x * (y * Real.exp (-(x * y))) ≤
      Real.exp (-(x * (β * y))) - Real.exp (-(x * y)) := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x * (1 - β) * y))
      (Real.exp_pos (-(x * y))).le
    rw [← Real.exp_add, show x * (1 - β) * y + -(x * y) = -(x * (β * y)) by ring] at h
    linarith
  have key : ∀ p, p < m → (1 - β) * x * ∑ k ∈ Finset.range (p + 1), n k * Real.exp (-(x * n k)) ≤
      1 - Real.exp (-(x * n p)) := by
    intro p
    induction p with
    | zero =>
      intro _
      rw [Finset.sum_range_one]
      refine (hterm (n 0)).trans (sub_le_sub_right (Real.exp_le_one_iff.2 ?_) _)
      exact neg_nonpos.2 (by positivity)
    | succ p ih =>
      intro hp
      rw [Finset.sum_range_succ, mul_add]
      have h : Real.exp (-(x * (β * n (p + 1)))) ≤ Real.exp (-(x * n p)) :=
        Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (hn p hp) hx.le))
      linarith [ih (Nat.lt_of_succ_lt hp), hterm (n (p + 1))]
  rw [le_div_iff₀' hpos]
  cases m with
  | zero => simp
  | succ p => exact (key p p.lt_succ_self).trans (sub_le_self _ (Real.exp_pos _).le)

/-- The heat trace along a refinement chain whose detail costs are `γ * n k` for geometrically
growing sizes `n k`, with detail multiplicities at most linear in the size, is bounded uniformly in
the length of the chain. `module: refinement-heat.bound` -/
theorem refinement_heat_bound (L : ℕ) (K F : ℕ → Type*)
    [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    [∀ k, FiniteDimensional ℂ (K k)]
    [∀ k, NormedAddCommGroup (F k)] [∀ k, InnerProductSpace ℂ (F k)]
    [∀ k, FiniteDimensional ℂ (F k)]
    (D : ∀ k, K k →L[ℂ] K k) (N : ∀ k, F k →L[ℂ] F k)
    (U : ∀ k, K (k + 1) →L[ℂ] K k ⊗[ℂ] F k) (c ε : ℕ → ℝ) (r : ℝ)
    (hD : ∀ k ≤ L, IsSelfAdjoint (D k)) (hD0 : 0 ≤ D 0) (hN : ∀ k < L, 0 ≤ N k)
    (hU : ∀ k < L, (U k)† ∘L U k = 1) (hε : ∀ k < L, 0 ≤ ε k)
    (hstep : ∀ k < L, (U k)† ∘L (1 + ((D k).rTensor (F k) + c k • (N k).lTensor (K k))) ∘L U k ≤
      (1 + ε k) • (1 + D (k + 1)))
    (hr0 : 0 < r) (hr : r * ∏ k ∈ Finset.range L, (1 + ε k) ≤ 1)
    (n : ℕ → ℝ) (M : ℕ → ℕ) (A C γ β : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hγ : 0 < γ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hn0 : 1 ≤ n 0) (hn : ∀ k, k + 1 < L → n k ≤ β * n (k + 1))
    (hcn : ∀ k < L, c k = γ * n k) (hM : ∀ k < L, (M k : ℝ) ≤ A * n k + 1)
    (hζ : ∀ k < L, ∀ τ : ℝ, 0 ≤ τ →
      (LinearMap.trace ℂ (F k) (NormedSpace.exp (-τ • N k) : F k →L[ℂ] F k)).re ≤
        (1 + C * Real.exp (-τ)) ^ M k) :
    ∀ k ≤ L, ∀ s : ℝ, 0 < s →
      (LinearMap.trace ℂ (K k) (NormedSpace.exp (-s • D k) : K k →L[ℂ] K k)).re ≤
          Real.exp s * (Module.finrank ℂ (K 0) : ℝ) *
            Real.exp (C * (A + 1) / ((1 - β) * r * γ * s)) ∧
        (s ≤ 1 →
          (LinearMap.trace ℂ (K k) (NormedSpace.exp (-s • D k) : K k →L[ℂ] K k)).re ≤
            Real.exp ((1 + Real.log (Module.finrank ℂ (K 0)) +
              C * (A + 1) / ((1 - β) * r * γ)) / s)) := by
  have hβ : 0 < 1 - β := sub_pos.2 hβ1
  have hn1 : ∀ k, k < L → 1 ≤ n k := by
    intro k
    induction k with
    | zero => exact fun _ ↦ hn0
    | succ k ih =>
      intro hk
      have h := (ih (Nat.lt_of_succ_lt hk)).trans (hn k hk)
      have h0 : 0 < n (k + 1) := pos_of_mul_pos_right (one_pos.trans_le h) hβ0.le
      exact h.trans (mul_le_of_le_one_left h0.le hβ1.le)
  have hc : ∀ k < L, 0 ≤ c k := fun k hk ↦ by
    rw [hcn k hk]
    exact mul_nonneg hγ.le (zero_le_one.trans (hn1 k hk))
  intro k hk s hs
  -- one detail
  have hdetail : ∀ j ∈ Finset.range k,
      (LinearMap.trace ℂ (F j) (NormedSpace.exp (-(r * s * c j) • N j) : F j →L[ℂ] F j)).re ≤
        Real.exp (C * (A + 1) * (n j * Real.exp (-(r * s * γ * n j)))) := by
    intro j hj
    have hjL : j < L := (Finset.mem_range.1 hj).trans_le hk
    have hMj : (M j : ℝ) ≤ (A + 1) * n j := by linarith [hM j hjL, hn1 j hjL]
    have hu : 0 ≤ C * Real.exp (-(r * s * c j)) := by positivity
    refine (hζ j hjL _ (mul_nonneg (by positivity) (hc j hjL))).trans ?_
    refine (pow_le_pow_left₀ (by positivity)
      ((add_comm _ _).trans_le (Real.add_one_le_exp _)) (M j)).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    refine (mul_le_mul_of_nonneg_right hMj hu).trans_eq ?_
    rw [hcn j hjL, ← mul_assoc (r * s)]
    ring
  have hprod : ∏ j ∈ Finset.range k,
      (LinearMap.trace ℂ (F j) (NormedSpace.exp (-(r * s * c j) • N j) : F j →L[ℂ] F j)).re ≤
        Real.exp (C * (A + 1) / ((1 - β) * r * γ * s)) := by
    refine (Finset.prod_le_prod₀ (fun j hj ↦ re_trace_exp_neg_smul_nonneg _
      (hN j ((Finset.mem_range.1 hj).trans_le hk)).isSelfAdjoint _) hdetail).trans ?_
    rw [← Real.exp_sum, Real.exp_le_exp, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_mul_exp_neg_le_of_geometric β (r * s * γ) hβ0 hβ1
      (by positivity) n k (zero_le_one.trans hn0) fun j hj ↦ hn j (hj.trans_le hk))
      (by positivity)).trans_eq ?_
    rw [mul_one_div]
    ring_nf
  have hfirst := (refinement_heat_chain L K F D N U c ε r hD hD0 hN hc hU hε hstep hr0 hr s hs.le
    k hk).trans (mul_le_mul_of_nonneg_left hprod (by positivity))
  refine ⟨hfirst, fun hs1 ↦ hfirst.trans ?_⟩
  have h1s : 1 ≤ 1 / s := one_le_one_div hs hs1
  have hdim : (Module.finrank ℂ (K 0) : ℝ) ≤
      Real.exp (Real.log (Module.finrank ℂ (K 0)) / s) :=
    (Real.le_exp_log _).trans
      (Real.exp_le_exp.2 (le_div_self (Real.log_natCast_nonneg _) hs hs1))
  rw [add_div, add_div, Real.exp_add, Real.exp_add, div_div]
  gcongr
  exact hs1.trans h1s

end CftAnyons
