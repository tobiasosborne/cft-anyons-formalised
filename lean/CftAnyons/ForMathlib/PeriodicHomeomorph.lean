/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber

/-! # Smooth homeomorphisms of the line commuting with the unit translation -/

@[expose] public section

open ContDiff

/-- The inverse of a homeomorphism of the line that commutes with the unit translation commutes
with it too. -/
theorem Homeomorph.symm_add_one {e : ℝ ≃ₜ ℝ} (he : ∀ t, e (t + 1) = e t + 1) (t : ℝ) :
    e.symm (t + 1) = e.symm t + 1 := by
  rw [e.symm_apply_eq, he, e.apply_symm_apply]

/-- A smooth map of the line with positive derivative that commutes with the unit translation is
an increasing homeomorphism, and its inverse is smooth and commutes with the unit translation. -/
theorem exists_homeomorph_of_deriv_pos_of_add_one {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hadd : ∀ t, f (t + 1) = f t + 1) (hpos : ∀ t, 0 < deriv f t) :
    ∃ e : ℝ ≃ₜ ℝ, ⇑e = f ∧ StrictMono e ∧ ContDiff ℝ ∞ e.symm ∧
      ∀ t, e.symm (t + 1) = e.symm t + 1 := by
  have hm : StrictMono f := strictMono_of_deriv_pos hpos
  let φ : CircleDeg1Lift := ⟨⟨f, hm.monotone⟩, hadd⟩
  have hs : Function.Surjective f := hf.continuous.surjective φ.tendsto_atTop φ.tendsto_atBot
  let e : ℝ ≃ₜ ℝ := (hm.orderIsoOfSurjective f hs).toHomeomorph
  have he : ⇑e = f := rfl
  exact ⟨e, he, hm, e.contDiff_symm_deriv (fun t ↦ (hpos t).ne')
    (fun t ↦ (hf.differentiable (by simp) t).hasDerivAt) hf, e.symm_add_one hadd⟩
