/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.RotationWeightSpace
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # The conjugates of a squeezing map by the dilations, at imaginary time

The maps `h c l = mobiusTranslate c * (mobiusRot π * mobiusTranslate (-l⁻¹) * mobiusRot (-π))` send
the positive half-line onto `(c, c + l)`. For a product `k` of two of them the unitaries of
`mobiusDilate t * k * mobiusDilate (-t)` extend to a strip in `t`, and on its upper line they are a
product of two Hilbert–Schmidt operators, up to unitaries. -/

@[expose] public section

namespace CftAnyons

local notation "PSL" => Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : PSL →* unitary (H →L[ℂ] H)}

/-- In a strongly continuous representation of the Möbius group with positive rotation energy and
trace-class heat the conjugates by dilations of a product of two squeezing maps extend to a strip.
The extension is contractive, and on the upper line it is a product of two fixed Hilbert–Schmidt
operators between dilations. `module: squeezed-heat.main` -/
theorem exists_extension_dilate_squeeze
    (hc : ∀ ξ : H, Continuous fun g ↦ (U g : H →L[ℂ] H) ξ) (hU : HasPositiveRotationEnergy U)
    (hh : HasTraceClassRotationHeat U) {c₁ l₁ c₂ l₂ : ℝ} (hc₁ : 0 < c₁) (hl₁ : 0 < l₁)
    (hc₂ : 0 < c₂) (hl₂ : 0 < l₂) {k : PSL}
    (hk : k = mobiusTranslate c₁ *
        (mobiusRot Real.pi * mobiusTranslate (-l₁⁻¹) * mobiusRot (-Real.pi)) *
      (mobiusTranslate c₂ *
        (mobiusRot Real.pi * mobiusTranslate (-l₂⁻¹) * mobiusRot (-Real.pi)))) :
    ∃ (S : ℂ → H →L[ℂ] H) (X₁ X₂ : H →L[ℂ] H),
      (∀ t : ℝ, S t = (U (mobiusDilate t * k * mobiusDilate (-t)) : H →L[ℂ] H)) ∧
      (∀ z : ℂ, 0 ≤ z.im → z.im ≤ Real.pi / 2 → ‖S z‖ ≤ 1) ∧
      (∀ ξ : H, DiffContOnCl ℂ (fun z ↦ S z ξ) {z | 0 < z.im ∧ z.im < Real.pi / 2}) ∧
      (∀ t : ℝ, S (t + (Real.pi / 2 : ℝ) * Complex.I) =
        (U (mobiusDilate t) : H →L[ℂ] H) * (X₁ * X₂) * (U (mobiusDilate (-t)) : H →L[ℂ] H)) ∧
      ∀ {ι : Type*} (b : HilbertBasis ι ℂ H),
        (Summable fun i ↦ ‖X₁ (b i)‖ ^ 2) ∧ Summable fun i ↦ ‖(star X₂) (b i)‖ ^ 2 := by
  sorry

end CftAnyons
