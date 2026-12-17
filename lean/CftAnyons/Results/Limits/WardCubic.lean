/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.Virasoro
public import CftAnyons.ForMathlib.FwdDiffInt

import Mathlib.Tactic.Module

/-!
# Möbius Ward identities and cubic commutators

Cubic dependence along each fixed sum of indices and the three Möbius Ward identities
determine the Virasoro bracket. The corresponding mixed brackets vanish by the two
zero-mode identities.
-/

@[expose] public section

open Function fwdDiff

namespace CftAnyons

variable {K A : Type*} [Field K] [CharZero K] [LieRing A] [LieAlgebra K A]

private theorem zsmul_injective {K M : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] {d : ℤ} (hd : d ≠ 0) :
    Injective (fun a : M ↦ d • a) := by
  intro x y he
  have hdK : (d : K) ≠ 0 := Int.cast_ne_zero.mpr hd
  have heK : (d : K) • x = (d : K) • y := by simpa only [Int.cast_smul_eq_zsmul K]
  simpa only [inv_smul_smul₀ hdK] using congrArg (fun v ↦ (d : K)⁻¹ • v) heK

private theorem fwdDiff_iter_succ_apply_int {M : Type*} [AddCommGroup M] (f : ℤ → M)
    (n : ℕ) (m : ℤ) :
    ((Δ_[1])^[n + 1] f) m = ((Δ_[1])^[n] f) (m + 1) - ((Δ_[1])^[n] f) m := by
  rw [iterate_succ_apply', fwdDiff]

private theorem lie_bracket_fixed_sum (L : ℤ → A) (hW : IsMobiusWard K L)
    (hΔ : ∀ k m : ℤ, ((Δ_[1])^[4] (fun i ↦ ⁅L i, L (k - i)⁆)) m = 0) (k m : ℤ) :
    let B : A := (6 : K)⁻¹ • (⁅L 2, L (-2)⁆ - (4 : K) • L 0)
    ⁅L m, L (k - m)⁆ = ((2 * m - k : ℤ) : K) • L k +
      if k = 0 then ((m ^ 3 - m : ℤ) : K) • B else 0 := by
  intro B
  let g (i : ℤ) := ⁅L i, L (k - i)⁆
  let ℓ (i : ℤ) := (2 * i - k) • L k
  let D := g - ℓ
  have hℓ : Δ_[1] ℓ = fun _ ↦ (2 : ℤ) • L k := by
    funext i
    dsimp [fwdDiff, ℓ]
    rw [← sub_smul]
    congr 1
    ring
  have hℓ₄ : (Δ_[1])^[4] ℓ = 0 := by
    norm_num [iterate_succ_apply, hℓ]
    rfl
  have hD (i : ℤ) : ((Δ_[1])^[4] D) i = 0 := by
    dsimp only [D]
    rw [← fwdDiff_aux.coe_fwdDiffₗ_pow, map_sub, fwdDiff_aux.coe_fwdDiffₗ_pow,
      hℓ₄, sub_zero]
    exact hΔ k i
  have hroot (i : ℤ) (hi : i ∈ ({-1, 0, 1} : Set ℤ)) : D i = 0 := by
    change ⁅L i, L (k - i)⁆ - (2 * i - k) • L k = 0
    rw [hW i hi, show i + (k - i) = k by omega, sub_eq_zero, ← Int.cast_smul_eq_zsmul K]
    push_cast
    congr 1
    ring
  have hroot' (i : ℤ) (hi : k - i ∈ ({-1, 0, 1} : Set ℤ)) : D i = 0 := by
    change ⁅L i, L (k - i)⁆ - (2 * i - k) • L k = 0
    rw [← lie_skew, hW (k - i) hi, show k - i + i = k by omega,
      sub_eq_zero, ← Int.cast_smul_eq_zsmul K, ← neg_smul]
    push_cast
    congr 1
    ring
  let : NoZeroSMulDivisors ℤ A :=
    ⟨fun {d v} hv ↦ or_iff_not_imp_left.mpr fun hd ↦ zsmul_injective (K := K) hd
      (hv.trans (smul_zero d).symm)⟩
  have hc := fwdDiff_iter_four_eq_zero_cubic D hD
    (hroot (-1) (by simp)) (hroot 0 (by simp)) (hroot 1 (by simp))
  rw [Int.cast_smul_eq_zsmul K, ← sub_eq_iff_eq_add', ← show D m = g m - ℓ m from rfl]
  by_cases hk : k = 0
  · have hT : ((Δ_[1])^[3] D) (-1) = D 2 := by
      have h := hc.1 2
      rw [show (2 : ℤ) ^ 3 - 2 = 6 by decide] at h
      exact zsmul_injective (K := K) (by decide : (6 : ℤ) ≠ 0) h.symm
    rw [ite_eq_left hk]
    have hD₂ : D 2 = ⁅L 2, L (-2)⁆ - (4 : K) • L 0 := by
      change ⁅L 2, L (k - 2)⁆ - (2 * 2 - k : ℤ) • L k = _
      rw [hk, ← Int.cast_smul_eq_zsmul K]
      norm_num
    have hB : (6 : ℤ) • B = D 2 := by
      rw [← Int.cast_smul_eq_zsmul K, hD₂]
      norm_num [B, smul_smul]
    apply zsmul_injective (K := K) (by decide : (6 : ℤ) ≠ 0)
    dsimp only
    rw [hc.1, hT, Int.cast_smul_eq_zsmul K, smul_comm (6 : ℤ), hB]
  · rw [ite_eq_right hk]
    have hzero : D = 0 := by
      rcases lt_or_gt_of_ne hk with hneg | hpos
      · refine hc.2 (k - 1) (by simp; omega) (hroot' _ ?_)
        rw [show k - (k - 1) = 1 by omega]
        simp
      · refine hc.2 (k + 1) (by simp; omega) (hroot' _ ?_)
        rw [show k - (k + 1) = -1 by omega]
        simp
    rw [hzero, Pi.zero_apply]

/-- Fourth differences and the Möbius Ward identities determine the same-family bracket.
`module: ward-cubic.same` -/
theorem lie_bracket_eq_of_mobiusWard_of_fwdDiff (L : ℤ → A) (hW : IsMobiusWard K L)
    (hΔ : ∀ k m : ℤ, ((Δ_[1])^[4] (fun i ↦ ⁅L i, L (k - i)⁆)) m = 0) :
    let B : A := (6 : K)⁻¹ • (⁅L 2, L (-2)⁆ - (4 : K) • L 0)
    (∀ m n : ℤ, ⁅L m, L n⁆ = ((m - n : ℤ) : K) • L (m + n) +
      if m + n = 0 then ((m ^ 3 - m : ℤ) : K) • B else 0) ∧ IsVirasoro K L ((12 : K) • B) := by
  intro B
  have hbr (m n : ℤ) : ⁅L m, L n⁆ = ((m - n : ℤ) : K) • L (m + n) +
      if m + n = 0 then ((m ^ 3 - m : ℤ) : K) • B else 0 := by
    have h := lie_bracket_fixed_sum L hW hΔ (m + n) m
    dsimp only at h
    rwa [show m + n - m = n by omega, show 2 * m - (m + n) = m - n by omega] at h
  refine ⟨hbr, fun m n ↦ ?_⟩
  rw [hbr]
  push_cast
  congr 1
  split_ifs
  · rw [mul_one, smul_smul (((m : K) ^ 3 - m) / 12) (12 : K),
      div_mul_cancel₀ _ (by norm_num : (12 : K) ≠ 0)]
  · rw [mul_zero, zero_smul]

/-- The third difference of the bracket along a fixed sum of indices extracts the central
coefficient. `module: ward-cubic.third_diff` -/
theorem fwdDiff_three_lie_bracket_of_mobiusWard (L : ℤ → A) (hW : IsMobiusWard K L)
    (hΔ : ∀ k m : ℤ, ((Δ_[1])^[4] (fun i ↦ ⁅L i, L (k - i)⁆)) m = 0) (k : ℤ) :
    let B : A := (6 : K)⁻¹ • (⁅L 2, L (-2)⁆ - (4 : K) • L 0)
    ((Δ_[1])^[3] (fun m ↦ ⁅L m, L (k - m)⁆)) 0 = if k = 0 then (6 : K) • B else 0 := by
  dsimp only
  simp only [fwdDiff_iter_succ_apply_int, iterate_zero, id_eq]
  norm_num only [zero_add, Int.reduceAdd]
  simp only [lie_bracket_fixed_sum L hW hΔ k]
  split_ifs <;> push_cast <;> module

private theorem fwdDiff_iter_index_zsmul {M : Type*} [AddCommGroup M] (f : ℤ → M)
    (n : ℕ) (m : ℤ) :
    ((Δ_[1])^[n + 1] (fun i ↦ i • f i)) m =
      m • ((Δ_[1])^[n + 1] f) m + (n + 1 : ℤ) • ((Δ_[1])^[n] f) (m + 1) := by
  induction n generalizing m with
  | zero =>
    simp only [fwdDiff_iter_succ_apply_int, iterate_zero, id_eq, Nat.cast_zero, zero_add]
    module
  | succ n ih =>
    rw [fwdDiff_iter_succ_apply_int, ih, ih, fwdDiff_iter_succ_apply_int f (n + 1),
      fwdDiff_iter_succ_apply_int f n (m + 1), fwdDiff_iter_succ_apply_int f n m]
    push_cast
    module

/-- The zero-mode Ward identities and vanishing fourth differences force mixed brackets to
vanish. `module: ward-cubic.mixed` -/
theorem lie_bracket_eq_zero_of_fwdDiff (L L' : ℤ → A)
    (h0 : ∀ m : ℤ, ⁅L 0, L m⁆ = ((-m : ℤ) : K) • L m)
    (h0' : ∀ n : ℤ, ⁅L 0, L' n⁆ = 0)
    (hΔ : ∀ k m : ℤ, ((Δ_[1])^[4] (fun i ↦ ⁅L i, L' (i - k)⁆)) m = 0) :
    ∀ m n : ℤ, ⁅L m, L' n⁆ = 0 := by
  intro m n
  let g (i : ℤ) := ⁅L i, L' (i - (m - n))⁆
  have heig (i : ℤ) : -⁅L 0, g i⁆ = i • g i := by
    dsimp only [g]
    rw [leibniz_lie, h0, h0', lie_zero, add_zero, smul_lie, Int.cast_neg, neg_smul, neg_neg,
      Int.cast_smul_eq_zsmul K]
  have hcomm (i : ℕ) (j : ℤ) : ((Δ_[1])^[i] (fun r ↦ r • g r)) j =
      -⁅L 0, ((Δ_[1])^[i] g) j⁆ := by
    induction i generalizing j with
    | zero => exact (heig j).symm
    | succ i ih =>
      rw [fwdDiff_iter_succ_apply_int, fwdDiff_iter_succ_apply_int, ih, ih, lie_sub]
      abel
  have hstep (i : ℕ) (hi : ∀ j, ((Δ_[1])^[i + 1] g) j = 0) (j : ℤ) :
      ((Δ_[1])^[i] g) j = 0 := by
    have h := fwdDiff_iter_index_zsmul g i (j - 1)
    rw [hcomm, hi, lie_zero, neg_zero, smul_zero, zero_add, sub_add_cancel] at h
    exact zsmul_injective (K := K) (by omega : (i + 1 : ℤ) ≠ 0)
      (h.symm.trans (smul_zero _).symm)
  have hg (i : ℤ) : g i = 0 := hstep 0 (hstep 1 (hstep 2 (hstep 3 (hΔ (m - n))))) i
  simpa only [g, show m - (m - n) = n by omega] using hg m

end CftAnyons
