/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CellArc
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Orientation-preserving smooth diffeomorphisms of the circle

The circle is `OnePoint ℝ`, and smoothness is smoothness in turns, along `circleTurnPoint`. -/

@[expose] public section

open scoped ContDiff

namespace CftAnyons

/-- The orientation-preserving smooth diffeomorphisms of the circle: the homeomorphisms that have an
increasing lift in turns which is smooth with smooth inverse and commutes with the shift by one.
The lift is not part of the element. `db: circle-diffeo-group` -/
def circleDiffeoGroup : Subgroup (OnePoint ℝ ≃ₜ OnePoint ℝ) where
  carrier := {g | ∃ f : ℝ ≃ₜ ℝ,
    StrictMono f ∧ ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ f.symm ∧
    (∀ t, f (t + 1) = f t + 1) ∧ (∀ t, g (circleTurnPoint t) = circleTurnPoint (f t))}
  one_mem' := ⟨Homeomorph.refl ℝ, strictMono_id, contDiff_id, contDiff_id,
    fun _ ↦ rfl, fun _ ↦ rfl⟩
  mul_mem' := by
    rintro g h ⟨f, hf, hs, hsi, hp, hl⟩ ⟨k, hk, ht, hti, hq, hm⟩
    refine ⟨k.trans f, hf.comp hk, hs.comp ht, hti.comp hsi, fun t ↦ ?_, fun t ↦ ?_⟩
    · change f (k (t + 1)) = f (k t) + 1
      rw [hq, hp]
    · change g (h (circleTurnPoint t)) = circleTurnPoint (f (k t))
      rw [hm, hl]
  inv_mem' := by
    rintro g ⟨f, hf, hs, hsi, hp, hl⟩
    refine ⟨f.symm, fun a b hab ↦ ?_, hsi, hs, fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [← hf.lt_iff_lt, f.apply_symm_apply, f.apply_symm_apply]
      exact hab
    · apply f.injective
      rw [f.apply_symm_apply, hp, f.apply_symm_apply]
    · apply g.injective
      change g (g.symm (circleTurnPoint t)) = g (circleTurnPoint (f.symm t))
      rw [g.apply_symm_apply, hl, f.apply_symm_apply]

/-- Membership in the diffeomorphism group is the existence of a smooth lift in turns.
`db: circle-diffeo-group` -/
theorem mem_circleDiffeoGroup_iff {g : OnePoint ℝ ≃ₜ OnePoint ℝ} :
    g ∈ circleDiffeoGroup ↔ ∃ f : ℝ ≃ₜ ℝ,
      StrictMono f ∧ ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ f.symm ∧
      (∀ t, f (t + 1) = f t + 1) ∧ (∀ t, g (circleTurnPoint t) = circleTurnPoint (f t)) :=
  Iff.rfl

/-- A homeomorphism of the circle with a smooth lift in turns is a diffeomorphism.
`db: circle-diffeo-group` -/
theorem mem_circleDiffeoGroup_of_lift {g : OnePoint ℝ ≃ₜ OnePoint ℝ} (f : ℝ ≃ₜ ℝ)
    (hmono : StrictMono f) (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f.symm)
    (hper : ∀ t, f (t + 1) = f t + 1)
    (hg : ∀ t, g (circleTurnPoint t) = circleTurnPoint (f t)) : g ∈ circleDiffeoGroup :=
  ⟨f, hmono, hf, hf', hper, hg⟩

/-- The neutral diffeomorphism fixes every point. `db: circle-diffeo-group` -/
@[simp]
theorem circleDiffeoGroup_one_apply (p : OnePoint ℝ) : (1 : circleDiffeoGroup).val p = p :=
  rfl

end CftAnyons
