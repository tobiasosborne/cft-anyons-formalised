/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Reconstruction.PurityGap
public import CftAnyons.Results.Reconstruction.TraceMargins

/-!
# Stability of the gap under a comparison of traces

Module `trace-gap-stability`. The finite families `Ep`, `Em` and `ER x` are the energies of an
interacting chain in the sector of the ground state, in its partner sector and in further sectors.
Their traces at `s` and `2 * s` agree with free values up to a common bulk factor and an error
factor between `exp (-c)` and `exp c`. If the free purity exceeds one half by enough, then the
ground level is simple, all other levels lie above it by an explicit gap, and the lowest levels of
the other sectors are bounded above.

## Main results

* `CftAnyons.exists_gap_of_trace_margins`: the ground level, the gap and the sector bottoms.
-/

@[expose] public section

namespace CftAnyons

/-- The bounds of `trace_ratio_margins` with the free ratios replaced by margins and the
denominators cleared. -/
private theorem trace_margin_bounds {Zp Zm ZR Zp' Zm' ZR' Yp Ym YR Yp' Ym' YR' β c r₀ tm : ℝ}
    (hYm : 0 ≤ Ym) (hYmp : Ym ≤ Yp) (hYp : 0 < Yp) (hYR : 0 ≤ YR)
    (hYm' : 0 ≤ Ym') (hYp' : 0 < Yp') (hYR' : 0 ≤ YR')
    (hA : (Yp + Ym) * Real.exp (β - c) ≤ Zp + Zm ∧ Zp + Zm ≤ (Yp + Ym) * Real.exp (β + c))
    (hP : (Yp - Ym) * Real.exp (β - c) ≤ Zp - Zm ∧ Zp - Zm ≤ (Yp - Ym) * Real.exp (β + c))
    (hR : YR * Real.exp (β - c) ≤ ZR ∧ ZR ≤ YR * Real.exp (β + c))
    (hA' : (Yp' + Ym') * Real.exp (2 * β - c) ≤ Zp' + Zm' ∧
      Zp' + Zm' ≤ (Yp' + Ym') * Real.exp (2 * β + c))
    (hP' : (Yp' - Ym') * Real.exp (2 * β - c) ≤ Zp' - Zm' ∧
      Zp' - Zm' ≤ (Yp' - Ym') * Real.exp (2 * β + c))
    (hR' : YR' * Real.exp (2 * β - c) ≤ ZR' ∧ ZR' ≤ YR' * Real.exp (2 * β + c))
    (hr₀ : r₀ * Yp ^ 2 ≤ Yp') (htm : Ym ≤ tm * Yp) :
    (Real.exp (-(3 * c)) * r₀ * Zp ^ 2 ≤ Zp' ∧
      Zm ≤ Real.exp c * (tm + (Real.exp c - 1)) * Zp ∧
      ∀ τ, Real.exp c - 1 < τ → τ * Yp' ≤ Ym' →
        Real.exp (-c) * (τ - (Real.exp c - 1)) * Zp' ≤ Zm') ∧
      (∀ t, YR ≤ t * Yp → ZR ≤ Real.exp (2 * c) * t * Zp) ∧
      ∀ τ, τ * Yp' ≤ YR' → Real.exp (-(2 * c)) * τ * Zp' ≤ ZR' := by
  obtain ⟨hZ, hZ', h₁, h₂, h₃, h₄, h₅⟩ := trace_ratio_margins Zp Zm ZR Zp' Zm' ZR' Yp Ym YR Yp' Ym'
    YR' β c hYm hYmp hYp hYR hYm' hYp' hYR' hA hP hR hA' hP' hR'
  refine ⟨⟨?_, ?_, fun τ hτ h ↦ ?_⟩, fun t ht ↦ ?_, fun τ h ↦ ?_⟩
  · rw [← le_div_iff₀ (by positivity)]
    refine le_trans ?_ h₁
    gcongr
    rwa [le_div_iff₀ (by positivity)]
  · rw [← div_le_iff₀ hZ]
    refine h₂.trans ?_
    gcongr
    rwa [div_le_iff₀ hYp]
  · rw [← le_div_iff₀ hZ']
    refine le_trans ?_ (h₅ ((mul_le_mul_of_nonneg_right hτ.le hYp'.le).trans h))
    gcongr
    rwa [le_div_iff₀ hYp']
  · rw [← div_le_iff₀ hZ]
    refine h₃.trans ?_
    gcongr
    rwa [div_le_iff₀ hYp]
  · rw [← le_div_iff₀ hZ']
    refine le_trans ?_ h₄
    gcongr
    rwa [le_div_iff₀ hYp']

/-- Two strict minimisers of a real function are equal. -/
private theorem eq_of_strict_min {ι : Type*} {E : ι → ℝ} {i₀ i₁ : ι}
    (h₀ : ∀ i, i ≠ i₀ → E i₀ < E i) (h₁ : ∀ i, i ≠ i₁ → E i₁ < E i) : i₁ = i₀ := by
  by_contra h
  exact lt_asymm (h₀ i₁ h) (h₁ i₀ (Ne.symm h))

/-- If the traces of finitely many sectors at `s` and `2 * s` agree with free values up to a common
bulk factor and an error factor between `exp (-c)` and `exp c`, and the free purity exceeds one half
with a margin, then the first sector has a simple lowest level, every other level lies above it by
at least `-s⁻¹ * log m`, and the lowest levels of the other sectors are bounded above.
`module: trace-gap-stability.stability` -/
theorem exists_gap_of_trace_margins {ιp ιm : Type*} [Fintype ιp] [Nonempty ιp] [Fintype ιm]
    (Ep : ιp → ℝ) (Em : ιm → ℝ) {α : Type*} {κ : α → Type*} [∀ x, Fintype (κ x)]
    (ER : ∀ x, κ x → ℝ) (s : ℝ) (hs : 0 < s) (Yp Ym Yp' Ym' : ℝ) (YR YR' : α → ℝ) (β c : ℝ)
    (hYm : 0 ≤ Ym) (hYmp : Ym ≤ Yp) (hYp : 0 < Yp) (hYR : ∀ x, 0 ≤ YR x) (hYm' : 0 ≤ Ym')
    (hYp' : 0 < Yp') (hYR' : ∀ x, 0 ≤ YR' x)
    (hA : (Yp + Ym) * Real.exp (β - c) ≤
        (∑ i, Real.exp (-(s * Ep i))) + ∑ j, Real.exp (-(s * Em j)) ∧
      (∑ i, Real.exp (-(s * Ep i))) + ∑ j, Real.exp (-(s * Em j)) ≤
        (Yp + Ym) * Real.exp (β + c))
    (hP : (Yp - Ym) * Real.exp (β - c) ≤
        (∑ i, Real.exp (-(s * Ep i))) - ∑ j, Real.exp (-(s * Em j)) ∧
      (∑ i, Real.exp (-(s * Ep i))) - ∑ j, Real.exp (-(s * Em j)) ≤
        (Yp - Ym) * Real.exp (β + c))
    (hR : ∀ x, YR x * Real.exp (β - c) ≤ ∑ j, Real.exp (-(s * ER x j)) ∧
      ∑ j, Real.exp (-(s * ER x j)) ≤ YR x * Real.exp (β + c))
    (hA' : (Yp' + Ym') * Real.exp (2 * β - c) ≤
        (∑ i, Real.exp (-(2 * s * Ep i))) + ∑ j, Real.exp (-(2 * s * Em j)) ∧
      (∑ i, Real.exp (-(2 * s * Ep i))) + ∑ j, Real.exp (-(2 * s * Em j)) ≤
        (Yp' + Ym') * Real.exp (2 * β + c))
    (hP' : (Yp' - Ym') * Real.exp (2 * β - c) ≤
        (∑ i, Real.exp (-(2 * s * Ep i))) - ∑ j, Real.exp (-(2 * s * Em j)) ∧
      (∑ i, Real.exp (-(2 * s * Ep i))) - ∑ j, Real.exp (-(2 * s * Em j)) ≤
        (Yp' - Ym') * Real.exp (2 * β + c))
    (hR' : ∀ x, YR' x * Real.exp (2 * β - c) ≤ ∑ j, Real.exp (-(2 * s * ER x j)) ∧
      ∑ j, Real.exp (-(2 * s * ER x j)) ≤ YR' x * Real.exp (2 * β + c))
    (r₀ tm tR : ℝ) (hr₀ : r₀ * Yp ^ 2 ≤ Yp') (htm : Ym ≤ tm * Yp) (htR : ∀ x, YR x ≤ tR * Yp)
    (hr : 1 / 2 < Real.exp (-(3 * c)) * r₀) (a : ℝ)
    (ha : a = (1 + Real.sqrt (2 * (Real.exp (-(3 * c)) * r₀) - 1)) / 2) (m : ℝ)
    (hm₁ : (1 - a) / a ≤ m) (hm₂ : Real.exp c * (tm + (Real.exp c - 1)) / a ≤ m)
    (hm₃ : Real.exp (2 * c) * tR / a ≤ m) :
    ∃ i₀ : ιp, (∀ i, i ≠ i₀ → Ep i₀ < Ep i) ∧
      (∀ i, i ≠ i₀ → Ep i₀ - s⁻¹ * Real.log m ≤ Ep i) ∧
      (∀ j, Ep i₀ - s⁻¹ * Real.log m ≤ Em j) ∧
      (∀ x j, Ep i₀ - s⁻¹ * Real.log m ≤ ER x j) ∧
      (∀ x, Nonempty (κ x) → ∀ τ : ℝ, 0 < τ → τ * Yp' ≤ YR' x →
        ∃ j, (∀ j', ER x j ≤ ER x j') ∧
          ER x j ≤ Ep i₀ + s⁻¹ * Real.log (Real.exp (4 * c) * tR / (a * τ))) ∧
      (Nonempty ιm → ∀ τ : ℝ, Real.exp c - 1 < τ → τ * Yp' ≤ Ym' →
        ∃ j, (∀ j', Em j ≤ Em j') ∧
          Em j ≤ Ep i₀ + s⁻¹ * Real.log
            (Real.exp (2 * c) * (tm + (Real.exp c - 1)) / (a * (τ - (Real.exp c - 1))))) := by
  have ha₀ : 0 < a := by rw [ha]; positivity
  -- the bounds that do not involve the further sectors, with third traces equal to zero
  obtain ⟨⟨hpur, hm, hm'⟩, -⟩ := trace_margin_bounds (ZR := 0) (ZR' := 0) (YR := 0) (YR' := 0)
    hYm hYmp hYp le_rfl hYm' hYp' le_rfl hA hP (by simp) hA' hP' (by simp) hr₀ htm
  have hx (x : α) := (trace_margin_bounds hYm hYmp hYp (hYR x) hYm' hYp' (hYR' x) hA hP (hR x)
    hA' hP' (hR' x) hr₀ htm).2
  obtain ⟨i₀, hmin, hgap, hgapR⟩ := exists_gap_of_purity Ep s hs _ hr hpur a ha ER _
    (fun x ↦ (hx x).1 tR (htR x)) m hm₁ hm₃
  obtain ⟨i₁, hmin₁, -, hgapm⟩ := exists_gap_of_purity Ep s hs _ hr hpur a ha
    (fun _ : Unit ↦ Em) _ (fun _ ↦ hm) m hm₁ hm₂
  obtain rfl := eq_of_strict_min hmin hmin₁
  obtain ⟨i₂, hmin₂, hw, -⟩ := exists_gibbs_ground_of_purity Ep s hs _ hr hpur
  obtain rfl := eq_of_strict_min hmin hmin₂
  rw [← ha] at hw
  refine ⟨i₂, hmin, hgap, hgapm (), hgapR, fun x hne τ hτ h ↦ ?_, fun hne τ hτ h ↦ ?_⟩
  · obtain ⟨j, hj, -, hlog⟩ := exists_sector_bottom_le Ep s hs.le i₂ a ha₀ hw (ER x) _ _
      ((hx x).1 tR (htR x)) ((hx x).2 τ h)
    refine ⟨j, hj, (hlog hs (by positivity)).trans_eq ?_⟩
    rw [Real.exp_neg, show 4 * c = 2 * c + 2 * c by ring, Real.exp_add]
    congr 3
    field_simp
  · have hd : 0 < τ - (Real.exp c - 1) := sub_pos.2 hτ
    obtain ⟨j, hj, -, hlog⟩ := exists_sector_bottom_le Ep s hs.le i₂ a ha₀ hw Em _ _
      hm (hm' τ hτ h)
    refine ⟨j, hj, (hlog hs (by positivity)).trans_eq ?_⟩
    rw [Real.exp_neg, two_mul, Real.exp_add]
    congr 3
    field_simp

end CftAnyons
