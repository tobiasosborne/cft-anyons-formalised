/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FilteredMode
public import CftAnyons.Defs.FineChainMoment
public import CftAnyons.Defs.WordInvariant
public import CftAnyons.Results.Limits.FilterFolding.Splitting

/-! # The norm and energy folding identities -/

@[expose] public section

open scoped InnerProductSpace LaurentPolynomial
open ContinuousLinearMap ZMod

namespace CftAnyons.FineChain

attribute [local instance] LieRing.ofAssociativeRing

variable {N : ℕ} [NeZero N] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (c : FineChain N H)

local notation "χ" => stdAddChar (N := 2 * N)
local notation "ev" => LaurentPolynomial.eval₂ (algebraMap ℝ ℂ)
local notation "unitChar" => ((Circle.toUnits.compAddChar (toCircle (N := 2 * N))))

private theorem inner_pow_word_shift {m : ℕ} (hT : WordInvariant c.U c.Ω m)
    (l : ℕ) (rs : List (ZMod (2 * N))) (s : ZMod (2 * N)) (hlen : rs.length + l + 1 ≤ m) :
    ⟪c.Ω, ((rs.map (fun r ↦ c.U (r + 1))).prod * c.G ^ l * c.U (s + 1)) c.Ω⟫_ℂ =
      ⟪c.Ω, ((rs.map c.U).prod * c.G ^ l * c.U s) c.Ω⟫_ℂ := by
  induction l generalizing rs with
  | zero =>
    simpa only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, pow_zero] using hT (rs ++ [s]) (by simpa using hlen)
  | succ l ih =>
    rw [pow_succ', ← mul_assoc, ← mul_assoc, c.G_eq]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, Finset.mul_sum,
      Finset.sum_mul, sub_apply, smul_apply, sum_apply, inner_sub_right, inner_smul_right,
      inner_sum]
    simp only [← c.G_eq]
    congr 1
    · let f (i : ZMod (2 * N)) := (c.a : ℂ) *
          ⟪c.Ω, ((rs.map (fun r ↦ c.U (r + 1))).prod * c.U i * c.G ^ l * c.U (s + 1)) c.Ω⟫_ℂ
      change ∑ i, f i = _
      rw [← Equiv.sum_comp (Equiv.addRight 1) f]
      apply Finset.sum_congr rfl
      intro r _
      apply congrArg ((c.a : ℂ) * ·)
      simpa only [Equiv.coe_addRight, List.map_append, List.map_cons, List.map_nil,
        List.prod_append, List.prod_cons,
        List.prod_nil, mul_one] using ih (rs ++ [r]) (by simp; omega)
    · rw [ih rs (by omega)]

private theorem inner_fourier_pow_eq_zero {l : ℕ} (hT : WordInvariant c.U c.Ω (l + 2))
    {q p : ZMod (2 * N)} (hqp : q ≠ p) :
    ⟪c.fourier q c.Ω, (c.G ^ l) (c.fourier p c.Ω)⟫_ℂ = 0 := by
  simp only [fourier, sum_apply, smul_apply, map_sum, _root_.map_smul, inner_sum, sum_inner,
    inner_smul_left, inner_smul_right, starRingEnd_apply, star_stdAddChar]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  let f := fun (r s : ZMod (2 * N)) ↦
    χ (p * s) * (χ (-(q * r)) * ⟪c.U r c.Ω, (c.G ^ l) (c.U s c.Ω)⟫_ℂ)
  change ∑ r, ∑ s, f r s = 0
  have hf (r s : ZMod (2 * N)) : f (r + 1) (s + 1) = χ (p - q) * f r s := by
    have hs :
        ⟪c.U (r + 1) c.Ω, (c.G ^ l) (c.U (s + 1) c.Ω)⟫_ℂ =
          ⟪c.U r c.Ω, (c.G ^ l) (c.U s c.Ω)⟫_ℂ := by
      have hmove (i j : ZMod (2 * N)) :
          ⟪c.Ω, (c.U i * c.G ^ l * c.U j) c.Ω⟫_ℂ =
            ⟪c.U i c.Ω, (c.G ^ l) (c.U j c.Ω)⟫_ℂ := by
        simpa only [mul_apply_eq_comp, (c.selfAdjoint_U i).adjoint_eq] using
          ((c.U i).adjoint_inner_left ((c.G ^ l) (c.U j c.Ω)) c.Ω).symm
      simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hmove]
        using c.inner_pow_word_shift hT l [r] s (by simp; omega)
    simp only [f, hs, mul_add, mul_one, neg_add, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  have hsum : (∑ r, ∑ s, f r s) = χ (p - q) * ∑ r, ∑ s, f r s := by
    calc
      _ = ∑ r, ∑ s, f (r + 1) (s + 1) := by
        rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod (2 * N))) (fun r ↦ ∑ s, f r s)]
        exact Finset.sum_congr rfl fun r _ ↦
          (Equiv.sum_comp (Equiv.addRight (1 : ZMod (2 * N))) (f (r + 1))).symm
      _ = _ := by simp_rw [hf, Finset.mul_sum]
  have hχ : χ (p - q) ≠ 1 := by
    rw [← (χ).map_zero_eq_one, injective_stdAddChar.ne_iff, sub_ne_zero]
    exact hqp.symm
  have h := mul_eq_zero.mp (show (χ (p - q) - 1) * (∑ r, ∑ s, f r s) = 0 by
    rw [sub_mul, one_mul, ← hsum, sub_self])
  exact h.resolve_left (sub_ne_zero.mpr hχ)

private theorem norm_sq_pow (κ : ℝ) (n : ℕ) (x : H) :
    (‖(((κ : ℂ) • c.G) ^ n) x‖ ^ 2 : ℝ) =
      κ ^ (2 * n) * (⟪x, (c.G ^ (2 * n)) x⟫_ℂ).re := by
  rw [smul_pow, smul_apply, norm_smul, mul_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    ← pow_mul, mul_comm n 2, pow_mul, sq_abs, ← pow_mul]
  rw [(c.G ^ n).apply_norm_sq_eq_inner_adjoint_right x,
    (c.G_isSelfAdjoint.pow n).adjoint_eq, two_mul]
  change _ * (⟪x, (c.G ^ n * c.G ^ n) x⟫_ℂ).re = _
  rw [← pow_add]

private theorem inner_fold (W : LaurentPolynomial ℝ) (κ : ℝ) (l : ℕ)
    (hT : WordInvariant c.U c.Ω (l + 2)) (k : ℤ) :
    let t := unitChar (-(k : ZMod (2 * N)))
    let E := c.filteredMode κ W k
    ⟪E c.Ω, (c.G ^ l) (E c.Ω)⟫_ℂ + ⟪star E c.Ω, (c.G ^ l) (star E c.Ω)⟫_ℂ =
      (c.a ^ 2 * κ ^ 2 * (2 * N) / 4 *
        (‖ev t W‖ ^ 2 * c.moment l k + ‖ev (-t) W‖ ^ 2 * c.moment l (k + N)) : ℝ) := by
  dsimp only
  let t := unitChar (-(k : ZMod (2 * N)))
  let q : ZMod (2 * N) := k
  let p : ZMod (2 * N) := k + N
  let α := ev t W
  let β := ev (-t) W
  let b : ℝ := κ * c.a / 2
  have hE : c.filteredMode κ W k = (b : ℂ) • (α • c.fourier q + β • c.fourier p) := by
    simpa only [filteredMode_eq_latticeMode, b, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat, fourier_eq] using filteredMode_eq_fold c.U c.a W κ k
  have hpq : q ≠ p := by
    have h : (N : ZMod (2 * N)) ≠ 0 := by
      intro hz
      have hh := congrArg ZMod.val hz
      rw [ZMod.val_cast_of_lt (by have := NeZero.pos N; omega), ZMod.val_zero] at hh
      exact NeZero.ne N hh
    exact fun e ↦ h (add_left_cancel (show q + N = q + 0 by simpa [p, q] using e.symm))
  have hB (x y : H) (γ δ : ℂ) (hxy : ⟪x, (c.G ^ l) y⟫_ℂ = 0)
      (hyx : ⟪y, (c.G ^ l) x⟫_ℂ = 0) :
      ⟪γ • x + δ • y, (c.G ^ l) (γ • x + δ • y)⟫_ℂ =
        (‖γ‖ ^ 2 : ℝ) * ⟪x, (c.G ^ l) x⟫_ℂ + (‖δ‖ ^ 2 : ℝ) * ⟪y, (c.G ^ l) y⟫_ℂ := by
    simp only [map_add, _root_.map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, hxy, hyx, mul_zero, zero_add, add_zero, ← mul_assoc,
      Complex.mul_conj', Complex.ofReal_pow]
  have hM (r : ZMod (2 * N)) :
      ⟪c.fourier r c.Ω, (c.G ^ l) (c.fourier r c.Ω)⟫_ℂ +
        ⟪c.fourier (-r) c.Ω, (c.G ^ l) (c.fourier (-r) c.Ω)⟫_ℂ =
        (2 * N : ℂ) * c.moment l r := by
    have hN : (2 * N : ℂ) ≠ 0 :=
      mul_ne_zero (by norm_num) (by exact_mod_cast NeZero.ne N)
    have hm := c.ofReal_moment_eq_inner l r
    rw [star_fourier] at hm
    exact ((eq_div_iff hN).mp hm).symm.trans (mul_comm _ _)
  rw [hE]
  simp only [star_smul, star_add, star_fourier, Complex.star_def, add_apply,
    smul_apply, _root_.map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  rw [hB _ _ _ _ (c.inner_fourier_pow_eq_zero hT hpq)
      (c.inner_fourier_pow_eq_zero hT hpq.symm),
    hB _ _ _ _ (c.inner_fourier_pow_eq_zero hT (neg_injective.ne hpq))
      (c.inner_fourier_pow_eq_zero hT (neg_injective.ne hpq.symm))]
  simp only [Complex.norm_conj]
  change _ = ((c.a ^ 2 * κ ^ 2 * (2 * N) / 4 *
    (‖α‖ ^ 2 * c.moment l q + ‖β‖ ^ 2 * c.moment l p) : ℝ) : ℂ)
  push_cast
  dsimp only [b]
  push_cast
  linear_combination
    (κ * (c.a : ℂ) / 2)^2 * (‖α‖ : ℂ)^2 * hM q +
    (κ * (c.a : ℂ) / 2)^2 * (‖β‖ : ℂ)^2 * hM p

/-- The squared norms of the two opposite filtered modes split into fine moments.
`module: filter-folding.folding` -/
theorem norm_pow_filteredMode_eq (W : LaurentPolynomial ℝ) (κ : ℝ) (n : ℕ)
    (hT : WordInvariant c.U c.Ω (2 * n + 2)) (k : ℤ) :
    let t := unitChar (-(k : ZMod (2 * N)))
    ‖(((κ : ℂ) • c.G) ^ n * c.filteredMode κ W k) c.Ω‖ ^ 2 +
      ‖(((κ : ℂ) • c.G) ^ n * c.filteredMode κ W (-k)) c.Ω‖ ^ 2 =
        c.a ^ 2 * κ ^ (2 * n + 2) * (2 * N) / 4 *
          (‖ev t W‖ ^ 2 * c.moment (2 * n) k + ‖ev (-t) W‖ ^ 2 * c.moment (2 * n) (k + N)) := by
  dsimp only
  simp only [mul_apply_eq_comp, norm_sq_pow, ← c.star_filteredMode, ← mul_add, ← Complex.add_re,
    c.inner_fold W κ (2 * n) hT k, Complex.ofReal_re, pow_add]
  ring

/-- All fine moments are nonnegative, and the double commutator splits into the first moments.
`module: filter-folding.energy` -/
theorem energy_filteredMode_eq :
    (∀ l q, 0 ≤ c.moment l q) ∧
    ∀ (W : LaurentPolynomial ℝ) (κ : ℝ), WordInvariant c.U c.Ω 3 → ∀ k : ℤ,
      let t := unitChar (-(k : ZMod (2 * N)))
      ⟪c.Ω, ⁅c.filteredMode κ W (-k), ⁅(κ : ℂ) • c.G, c.filteredMode κ W k⁆⁆ c.Ω⟫_ℂ =
        (c.a ^ 2 * κ ^ 3 * (2 * N) / 4 *
          (‖ev t W‖ ^ 2 * c.moment 1 k + ‖ev (-t) W‖ ^ 2 * c.moment 1 (k + N)) : ℝ) := by
  refine ⟨c.moment_nonneg, ?_⟩
  intro W κ hT k
  dsimp only
  rw [← c.star_filteredMode, smul_lie (κ : ℂ) c.G (c.filteredMode κ W k),
    lie_smul (κ : ℂ) (star (c.filteredMode κ W k)), smul_apply, inner_smul_right, c.inner_energy]
  have h := c.inner_fold W κ 1 hT k
  rw [pow_one] at h
  rw [h]
  push_cast
  ring

end CftAnyons.FineChain
