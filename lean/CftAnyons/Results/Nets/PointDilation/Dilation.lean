/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.UnitAddCircleDiffeoLift
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import CftAnyons.ForMathlib.DiffeoLiftGluing

/-! # A lift that is a dilation on a half-line and the identity on an interval

The real point `x` has the turn `arctan x / π`, and `1/2` is the turn of the point at infinity. From
the lift `f` of the dilation `x ↦ x / 2` we make a lift that is `f` on `[-ε, 1/2]` and the identity
on `[a₀ - ε, d₀ + ε]`. The lift `f` moves the points near `0` towards `0`, and its inverse moves the
points near `1/2` towards `1/2`, so both can be cut off. The two results are glued at `1/4` and
between `a₀ + 1` and `d₀ + 1`. -/

@[expose] public section

open Set Filter Topology UnitAddCircle

namespace CftAnyons

/-- **A dilation with a cut-off.** Let `f` be the lift of the dilation by `1/2` that fixes `0`, and
let `-1/2 < a₀ < d₀ < 0`. Some lift agrees with `f` on `[-ε, 1/2]` and is the identity on
`[a₀ - ε, d₀ + ε]`, where `ε > 0`. `module: point-dilation` -/
theorem exists_dilation_lift {f : DiffeoLift} (hf : f.val (1 / 2) = 1 / 2)
    (hfx : ∀ x : ℝ, f.val (Real.arctan x / Real.pi) = Real.arctan (x / 2) / Real.pi) {a₀ d₀ : ℝ}
    (ha : -(1 / 2) < a₀) (had : a₀ < d₀) (hd : d₀ < 0) :
    ∃ (φ : DiffeoLift) (ε : ℝ), 0 < ε ∧ (∀ τ ∈ Icc (-ε) (1 / 2), φ.val τ = f.val τ) ∧
      ∀ τ ∈ Icc (a₀ - ε) (d₀ + ε), φ.val τ = τ := by
  have hπ := Real.pi_pos
  have hf0 : f.val 0 = 0 := by simpa using hfx 0
  have hfh : f.val (-(1 / 2)) = -(1 / 2) := by
    have := f.add_one (-(1 / 2))
    rw [show -(1 / 2) + 1 = (1 / 2 : ℝ) by norm_num, hf] at this
    linarith
  -- `f` moves the points of `(-1/2, 1/2)` towards `0`
  have hlt {τ : ℝ} (h₁ : -(1 / 2) < τ) (h₂ : τ < 1 / 2) : ∃ x, Real.arctan x / Real.pi = τ :=
    ⟨Real.tan (Real.pi * τ), by
      rw [Real.arctan_tan (by nlinarith) (by nlinarith), mul_div_cancel_left₀ _ hπ.ne']⟩
  have hl (τ : ℝ) (hτ : τ ∈ Icc (-(1 / 2)) 0) : τ ≤ f.val τ := by
    rcases hτ.1.eq_or_lt with rfl | h
    · exact hfh.ge
    obtain ⟨x, rfl⟩ := hlt h (by linarith [hτ.2])
    have hx : x ≤ 0 := Real.arctan_le_zero.1 (by
      have := (div_le_iff₀ hπ).1 hτ.2
      rwa [zero_mul] at this)
    rw [hfx]
    exact div_le_div_of_nonneg_right (Real.arctan_mono (by linarith)) hπ.le
  have hr (τ : ℝ) (hτ : τ ∈ Icc 0 (1 / 2)) : f.val τ ≤ τ := by
    rcases hτ.2.eq_or_lt with rfl | h
    · exact hf.le
    obtain ⟨x, rfl⟩ := hlt (by linarith [hτ.1]) h
    have hx : 0 ≤ x := Real.arctan_nonneg.1 (by
      have := (le_div_iff₀ hπ).1 hτ.1
      rwa [zero_mul] at this)
    rw [hfx]
    exact div_le_div_of_nonneg_right (Real.arctan_mono (by linarith)) hπ.le
  -- the inverse moves the points of `(0, 1)` towards `1/2`
  have hinv (τ : ℝ) : f.val (f⁻¹.val τ) = τ := f.val.apply_symm_apply τ
  have hinv' (τ : ℝ) : f⁻¹.val (f.val τ) = τ := f.val.symm_apply_apply τ
  have hi0 : f⁻¹.val 0 = 0 := by simpa only [hf0] using hinv' 0
  have hih : f⁻¹.val (1 / 2) = 1 / 2 := by simpa only [hf] using hinv' (1 / 2)
  have hih' : f⁻¹.val (-(1 / 2)) = -(1 / 2) := by simpa only [hfh] using hinv' (-(1 / 2))
  have hl' (τ : ℝ) (hτ : τ ∈ Icc 0 (1 / 2)) : τ ≤ f⁻¹.val τ := by
    have h₁ := f⁻¹.strictMono.monotone hτ.1
    have h₂ := f⁻¹.strictMono.monotone hτ.2
    rw [hi0] at h₁
    rw [hih] at h₂
    simpa only [hinv] using hr _ ⟨h₁, h₂⟩
  have hr' (τ : ℝ) (hτ : τ ∈ Icc (1 / 2) 1) : f⁻¹.val τ ≤ τ := by
    have h₁ := f⁻¹.strictMono.monotone (show -(1 / 2) ≤ τ - 1 by linarith [hτ.1])
    have h₂ := f⁻¹.strictMono.monotone (show τ - 1 ≤ 0 by linarith [hτ.2])
    rw [hih'] at h₁
    rw [hi0] at h₂
    have h₃ := hl _ ⟨h₁, h₂⟩
    rw [hinv] at h₃
    have := f⁻¹.add_one (τ - 1)
    rw [sub_add_cancel] at this
    linarith
  -- the cut-off near `0`
  obtain ⟨g₁, h₁f, h₁⟩ := f.exists_cutoff (u' := d₀ / 2) (u := d₀ / 4) (c := 0) (v := 3 / 8)
    (v' := 7 / 16) (by linarith) (by linarith) (by norm_num) (by norm_num) (by linarith)
    (fun τ hτ ↦ hl τ ⟨by linarith [hτ.1], hτ.2⟩) fun τ hτ ↦ hr τ ⟨hτ.1, by linarith [hτ.2]⟩
  -- the cut-off near `1/2`, an inverse
  obtain ⟨u, hu⟩ : ∃ u, u = f.val (1 / 8) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu, ← hf0]; exact f.strictMono (by norm_num)
  have hu1 : u ≤ 1 / 8 := hu ▸ hr _ ⟨by norm_num, by norm_num⟩
  obtain ⟨g, hgf, hg⟩ := f⁻¹.exists_cutoff (u' := u / 2) (u := u) (c := 1 / 2)
    (v := 1 / 2 + (a₀ + 1 / 2) / 4) (v' := 1 / 2 + (a₀ + 1 / 2) / 2) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
    (fun τ hτ ↦ hl' τ ⟨by linarith [hτ.1], hτ.2⟩) fun τ hτ ↦ hr' τ ⟨hτ.1, by linarith [hτ.2]⟩
  obtain ⟨w, hw⟩ : ∃ w, w = f⁻¹.val (1 / 2 + (a₀ + 1 / 2) / 4) := ⟨_, rfl⟩
  have hw' : 1 / 2 < w := by
    rw [hw]
    exact hih.symm.trans_lt (f⁻¹.strictMono (by linarith))
  have h₂f (τ : ℝ) (hτ : τ ∈ Icc (1 / 8) w) : g⁻¹.val τ = f.val τ := by
    have := hgf (f.val τ) ⟨hu ▸ f.strictMono.monotone hτ.1, by
      have := f.strictMono.monotone hτ.2
      rwa [hw, hinv] at this⟩
    rw [hinv'] at this
    exact g.val.symm_apply_eq.2 this.symm
  have h₂ (τ : ℝ) (hτ : τ ∈ Icc (1 / 2 + (a₀ + 1 / 2) / 2) 1) : g⁻¹.val τ = τ :=
    g.val.symm_apply_eq.2 (hg τ ⟨hτ.1, by linarith [hτ.2]⟩).symm
  -- gluing
  obtain ⟨q, hq⟩ : ∃ q, q = 1 + (a₀ + d₀) / 2 := ⟨_, rfl⟩
  obtain ⟨φ, hφ₂, hφ₁⟩ := DiffeoLift.exists_glue g⁻¹ g₁ (p := 1 / 4) (q := q) (by linarith)
    (by linarith)
    (by
      filter_upwards [Icc_mem_nhds (by linarith : d₀ / 4 < 1 / 4)
          (by norm_num : (1 / 4 : ℝ) < 3 / 8),
        Icc_mem_nhds (by norm_num : (1 / 8 : ℝ) < 1 / 4) (by linarith : 1 / 4 < w)] with τ h h'
      rw [h₂f τ h', h₁f τ h])
    (by
      filter_upwards [Icc_mem_nhds (by linarith : 7 / 16 < q) (by linarith : q < d₀ / 2 + 1),
        Icc_mem_nhds (by linarith : 1 / 2 + (a₀ + 1 / 2) / 2 < q) (by linarith : q < 1)]
        with τ h h'
      rw [h₂ τ h', h₁ τ h])
  obtain ⟨ε, hε, hε'⟩ := exists_between (lt_min (by linarith : 0 < -d₀ / 4)
    (by linarith : 0 < (a₀ + 1 / 2) / 2))
  have hε₁ := (lt_min_iff.1 hε').1
  have hε₂ := (lt_min_iff.1 hε').2
  refine ⟨φ, ε, hε, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · rcases le_total (1 / 4) τ with h | h
    · rw [hφ₂ τ ⟨h, by linarith [hτ.2]⟩, h₂f τ ⟨by linarith, by linarith [hτ.2]⟩]
    · have := hφ₁ (τ + 1) ⟨by linarith [hτ.1], by linarith⟩
      rw [φ.add_one, g₁.add_one, add_left_inj] at this
      rw [this, h₁f τ ⟨by linarith [hτ.1], by linarith⟩]
  · refine add_right_cancel (b := (1 : ℝ)) ?_
    rw [← φ.add_one]
    rcases le_total (τ + 1) q with h | h
    · rw [hφ₂ _ ⟨by linarith [hτ.1], h⟩, h₂ _ ⟨by linarith [hτ.1], by linarith⟩]
    · rw [hφ₁ _ ⟨h, by linarith [hτ.2]⟩, h₁ _ ⟨by linarith, by linarith [hτ.2]⟩]

end CftAnyons
