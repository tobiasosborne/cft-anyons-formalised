/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.UnitAddCircleDiffeoLift
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import CftAnyons.ForMathlib.DiffeoLiftGluing

/-! # The scaling relation of the dilation and the translations near one point

Let `φ` be the dilation by `1/2` near `0`, and let `ψ` and `ψ'` be the translations by `t` and by
`t / 2 ^ k` near `0`. All three are the identity near `[a₀, d₀]`. Then `φ ^ k ψ` and `ψ' φ ^ k`
agree near `0` and near `[a₀, d₀]`. So they differ by the product of a map that moves only points of
a compact part of `(d₀, 0)` and one that moves only points of a compact part of `(0, a₀ + 1)`. -/

@[expose] public section

open Set Filter Topology UnitAddCircle

namespace CftAnyons

/-- Powers of the dilation near `0`. -/
private theorem pow_apply_arctan {φ : DiffeoLift} {ε : ℝ}
    (hφ : ∀ x : ℝ, -ε ≤ Real.arctan x / Real.pi →
      φ.val (Real.arctan x / Real.pi) = Real.arctan (x / 2) / Real.pi) (hε : 0 < ε) (k : ℕ) {x : ℝ}
    (hx : -ε ≤ Real.arctan x / Real.pi) :
    (φ ^ k).val (Real.arctan x / Real.pi) = Real.arctan (x / 2 ^ k) / Real.pi := by
  induction k with
  | zero => simp only [pow_zero, div_one]; rfl
  | succ k ih =>
    rw [pow_succ', DiffeoLift.mul_apply, ih, hφ, div_div, ← pow_succ]
    rcases le_total 0 x with h | h
    · exact (neg_nonpos.2 hε.le).trans (div_nonneg (Real.arctan_nonneg.2 (by positivity))
        Real.pi_pos.le)
    · refine hx.trans (div_le_div_of_nonneg_right (Real.arctan_mono ?_) Real.pi_pos.le)
      rw [le_div_iff₀ (by positivity)]
      nlinarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := k)]

private theorem pow_apply_of_fixed {φ : DiffeoLift} {τ : ℝ} (h : φ.val τ = τ) (k : ℕ) :
    (φ ^ k).val τ = τ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', DiffeoLift.mul_apply, ih, h]

/-- **The scaling relation.** The lifts `φ ^ k ψ` and `ψ' φ ^ k` differ by a product of two lifts.
The first is the identity on `[-ζ, d₀ + ζ + 1]` and the second on `[a₀ + 1 - ζ, ζ + 1]`.
`module: point-dilation` -/
theorem exists_scaling_lifts {φ ψ ψ' : DiffeoLift} {a₀ d₀ ε w t : ℝ} (k : ℕ)
    (ha : -(1 / 2) < a₀) (had : a₀ < d₀) (hε : 0 < ε)
    (hw : 0 < w) (hwd : w < -d₀) (ht : 0 < t)
    (hφ : ∀ x : ℝ, -ε ≤ Real.arctan x / Real.pi →
      φ.val (Real.arctan x / Real.pi) = Real.arctan (x / 2) / Real.pi)
    (hφ' : ∀ τ ∈ Icc (a₀ - ε) (d₀ + ε), φ.val τ = τ)
    (hψ : ∀ x : ℝ, |Real.arctan x / Real.pi| ≤ w / 2 →
      ψ.val (Real.arctan x / Real.pi) = Real.arctan (x + t) / Real.pi)
    (hψ₀ : ∀ τ ∈ Icc (w - 1) (-w), ψ.val τ = τ)
    (hψ' : ∀ x : ℝ, |Real.arctan x / Real.pi| ≤ w / 2 →
      ψ'.val (Real.arctan x / Real.pi) = Real.arctan (x + t / 2 ^ k) / Real.pi)
    (hψ₀' : ∀ τ ∈ Icc (w - 1) (-w), ψ'.val τ = τ) :
    ∃ (ζ : ℝ) (χ χ' : DiffeoLift), 0 < ζ ∧ d₀ + ζ < -ζ ∧ ζ < a₀ + 1 - ζ ∧
      φ ^ k * ψ = ψ' * φ ^ k * (χ * χ') ∧
      (∀ τ ∈ Icc (-ζ) (d₀ + ζ + 1), χ.val τ = τ) ∧
      ∀ τ ∈ Icc (a₀ + 1 - ζ) (ζ + 1), χ'.val τ = τ := by
  have hπ := Real.pi_pos
  have ht₀ : 0 < Real.arctan t / Real.pi := div_pos (Real.arctan_pos.2 ht) hπ
  obtain ⟨ζ, hζ, hζ'⟩ : ∃ ζ, 0 < ζ ∧ ζ < min (min (min ε (w / 2)) (Real.arctan t / Real.pi))
      (min (min (-d₀ - w) (a₀ + 1 - w)) (1 / 4)) := exists_between (by
    simp only [lt_min_iff]
    refine ⟨⟨⟨hε, ?_⟩, ht₀⟩, ⟨?_, ?_⟩, ?_⟩ <;> linarith)
  simp only [lt_min_iff] at hζ'
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, ⟨h₄, h₅⟩, h₆⟩ := hζ'
  -- the relation near `0`
  have h0 (τ : ℝ) (hτ : τ ∈ Icc (-ζ) ζ) : (φ ^ k * ψ).val τ = (ψ' * φ ^ k).val τ := by
    obtain ⟨x, rfl⟩ : ∃ x, Real.arctan x / Real.pi = τ := ⟨Real.tan (Real.pi * τ), by
      rw [Real.arctan_tan (by nlinarith [hτ.1]) (by nlinarith [hτ.2]),
        mul_div_cancel_left₀ _ hπ.ne']⟩
    have hxt : 0 < x + t := by
      have : Real.arctan (-t) < Real.arctan x := by
        rw [← div_lt_div_iff_of_pos_right hπ, Real.arctan_neg, neg_div]
        linarith [hτ.1]
      linarith [Real.arctan_strictMono.lt_iff_lt.1 this]
    have hk : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
    have hxk : |Real.arctan (x / 2 ^ k) / Real.pi| ≤ w / 2 := by
      have h₇ : -ζ ≤ Real.arctan (x / 2 ^ k) / Real.pi := by
        rcases le_total 0 x with h | h
        · exact (neg_nonpos.2 hζ.le).trans (div_nonneg (Real.arctan_nonneg.2 (by positivity)) hπ.le)
        · refine hτ.1.trans (div_le_div_of_nonneg_right (Real.arctan_mono ?_) hπ.le)
          rw [le_div_iff₀ (by positivity)]
          nlinarith
      have h₈ : Real.arctan (x / 2 ^ k) / Real.pi ≤ ζ := by
        rcases le_total 0 x with h | h
        · exact (div_le_div_of_nonneg_right (Real.arctan_mono (div_le_self h hk)) hπ.le).trans hτ.2
        · exact (div_nonpos_of_nonpos_of_nonneg (Real.arctan_le_zero.2
            (div_nonpos_of_nonpos_of_nonneg h (by positivity))) hπ.le).trans hζ.le
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hxt' : -ε ≤ Real.arctan (x + t) / Real.pi :=
      (neg_nonpos.2 hε.le).trans (div_nonneg (Real.arctan_nonneg.2 hxt.le) hπ.le)
    rw [DiffeoLift.mul_apply, DiffeoLift.mul_apply, hψ x (abs_le.2 ⟨by linarith [hτ.1],
      by linarith [hτ.2]⟩), pow_apply_arctan hφ hε k hxt',
      pow_apply_arctan hφ hε k (x := x) (by linarith [hτ.1]), hψ' _ hxk, add_div]
  -- the relation near `[a₀, d₀]`
  have hI (τ : ℝ) (hτ : τ ∈ Icc (a₀ - ζ) (d₀ + ζ)) :
      (φ ^ k * ψ).val τ = (ψ' * φ ^ k).val τ := by
    have h : τ ∈ Icc (w - 1) (-w) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    rw [DiffeoLift.mul_apply, DiffeoLift.mul_apply, hψ₀ τ h,
      pow_apply_of_fixed (hφ' τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩), hψ₀' τ h]
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (ψ' * φ ^ k)⁻¹ * (φ ^ k * ψ) := ⟨_, rfl⟩
  have hκ' {τ : ℝ} (h : (φ ^ k * ψ).val τ = (ψ' * φ ^ k).val τ) : κ.val τ = τ := by
    rw [hκ, DiffeoLift.mul_apply, h]
    exact (ψ' * φ ^ k).val.symm_apply_apply τ
  have hκ0 (τ : ℝ) (hτ : τ ∈ Icc (-ζ) ζ) : κ.val τ = τ := hκ' (h0 τ hτ)
  have hκI (τ : ℝ) (hτ : τ ∈ Icc (a₀ - ζ) (d₀ + ζ)) : κ.val τ = τ := hκ' (hI τ hτ)
  have hd₀ : κ.val d₀ = d₀ := hκI _ ⟨by linarith, by linarith⟩
  have hev₁ : ∀ᶠ τ in 𝓝 d₀, κ.val τ = (1 : DiffeoLift).val τ := by
    filter_upwards [Icc_mem_nhds (by linarith : a₀ - ζ < d₀) (by linarith : d₀ < d₀ + ζ)]
      with τ hτ using hκI τ hτ
  have hev₂ : ∀ᶠ τ in 𝓝 0, κ.val τ = (1 : DiffeoLift).val τ := by
    filter_upwards [Icc_mem_nhds (neg_lt_zero.2 hζ) hζ] with τ hτ using hκ0 τ hτ
  obtain ⟨χ, hχ₁, hχ₂⟩ := κ.exists_glue 1 (p := d₀) (q := 0) (by linarith) (by linarith) hev₁ hev₂
  obtain ⟨χ', hχ₁', hχ₂'⟩ := DiffeoLift.exists_glue 1 κ (p := d₀) (q := 0) (by linarith)
    (by linarith) (hev₁.mono fun _ h ↦ h.symm) (hev₂.mono fun _ h ↦ h.symm)
  have hone (τ : ℝ) : (1 : DiffeoLift).val τ = τ := rfl
  have hχκ : κ = χ * χ' := by
    refine Subtype.ext (Homeomorph.ext fun τ ↦ ?_)
    have hper : Function.Periodic (fun τ ↦ κ.val τ - (χ * χ').val τ) 1 := fun σ ↦ by
      simp only [DiffeoLift.add_one, add_sub_add_right_eq_sub]
    obtain ⟨σ, hσ, hτσ⟩ := hper.exists_mem_Ico one_pos τ d₀
    refine sub_eq_zero.1 (hτσ.trans (sub_eq_zero.2 ?_))
    rw [DiffeoLift.mul_apply]
    rcases le_total σ 0 with h | h
    · rw [hχ₁' σ ⟨hσ.1, h⟩, hone, hχ₁ σ ⟨hσ.1, h⟩]
    · rw [hχ₂' σ ⟨h, hσ.2.le⟩, hχ₂ _ ⟨?_, ?_⟩, hone]
      · simpa only [hκ0 0 ⟨neg_nonpos.2 hζ.le, hζ.le⟩] using κ.strictMono.monotone h
      · simpa only [κ.add_one, hd₀] using κ.strictMono.monotone hσ.2.le
  have hsub {χ : DiffeoLift} {τ : ℝ} (h : χ.val (τ - 1) = τ - 1) : χ.val τ = τ := by
    rw [← sub_add_cancel τ 1, χ.add_one, h]
  refine ⟨ζ, χ, χ', hζ, by linarith, by linarith, ?_, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · rw [← hχκ, hκ, mul_inv_cancel_left]
  · rcases le_total τ 0 with h | h
    · rw [hχ₁ τ ⟨by linarith [hτ.1], h⟩, hκ0 τ ⟨hτ.1, by linarith⟩]
    · rcases le_total τ (d₀ + 1) with h' | h'
      · rw [hχ₂ τ ⟨h, h'⟩, hone]
      · refine hsub ?_
        rw [hχ₁ _ ⟨by linarith, by linarith [hτ.2]⟩, hκI _ ⟨by linarith, by linarith [hτ.2]⟩]
  · rcases le_total τ (d₀ + 1) with h | h
    · rw [hχ₂' τ ⟨by linarith [hτ.1], h⟩]
      exact hsub (hκI _ ⟨by linarith [hτ.1], by linarith⟩)
    · refine hsub ?_
      rcases le_total (τ - 1) 0 with h' | h'
      · rw [hχ₁' _ ⟨by linarith, h'⟩, hone]
      · rw [hχ₂' _ ⟨h', by linarith [hτ.2]⟩, hκ0 _ ⟨by linarith, by linarith [hτ.2]⟩]

end CftAnyons
