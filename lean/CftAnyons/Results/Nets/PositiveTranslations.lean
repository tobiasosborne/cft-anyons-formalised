/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalMobiusNet
public import CftAnyons.Defs.UpperExtension

/-! # Positive rotation energy gives positive translations -/

@[expose] public section

namespace CftAnyons

local notation "PSL" => Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : PSL →* unitary (H →L[ℂ] H)}

/-- In a strongly continuous representation of the Möbius group with positive rotation energy the
translations have a contractive extension to the upper half-plane.
`module: positive-translations.main` -/
theorem hasUpperExtension_mobiusTranslate
    (hc : ∀ ξ : H, Continuous fun g ↦ (U g : H →L[ℂ] H) ξ) (hU : HasPositiveRotationEnergy U) :
    HasUpperExtension fun a ↦ (U (mobiusTranslate a) : H →L[ℂ] H) := by
  sorry

end CftAnyons
