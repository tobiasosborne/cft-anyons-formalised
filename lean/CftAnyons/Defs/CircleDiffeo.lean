/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CellArc
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import CftAnyons.ForMathlib.CircleLiftHomeomorph
import CftAnyons.ForMathlib.PeriodicHomeomorph

/-! # Orientation-preserving smooth diffeomorphisms of the circle

The circle is `OnePoint ℝ`, and smoothness is smoothness in turns, along `circleTurnPoint`. -/

@[expose] public section

open Set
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

/-- A smooth map of the line with positive derivative that commutes with the shift by one is the
lift of a circle diffeomorphism. `db: circle-diffeo-group` -/
theorem exists_circleDiffeo_of_deriv_pos {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hadd : ∀ t, f (t + 1) = f t + 1) (hpos : ∀ t, 0 < deriv f t) :
    ∃ h : circleDiffeoGroup, ∀ t, h.val (circleTurnPoint t) = circleTurnPoint (f t) := by
  obtain ⟨e, rfl, hm, hsymm, -⟩ := exists_homeomorph_of_deriv_pos_of_add_one hf hadd hpos
  obtain ⟨g, hg⟩ := Circle.exists_homeomorph_of_add_one e hadd
  have hG (t : ℝ) : ((netCayley.trans g).trans netCayley.symm) (circleTurnPoint t) =
      circleTurnPoint (e t) := by
    change netCayley.symm (g (netCayley (netCayley.symm _))) = netCayley.symm _
    rw [netCayley.apply_symm_apply, hg]
  exact ⟨⟨_, mem_circleDiffeoGroup_of_lift e hm hf hsymm hadd hG⟩, hG⟩

/-- The neutral diffeomorphism fixes every point. `db: circle-diffeo-group` -/
@[simp]
theorem circleDiffeoGroup_one_apply (p : OnePoint ℝ) : (1 : circleDiffeoGroup).val p = p :=
  rfl

/-! ### Examples -/

/-- A rotation by `s` turns is a diffeomorphism. -/
example (s : ℝ) :
    netCayley.trans ((Homeomorph.mulLeft (Circle.exp (2 * Real.pi * s))).trans netCayley.symm)
      ∈ circleDiffeoGroup := by
  refine mem_circleDiffeoGroup_of_lift (Homeomorph.addRight s) (fun a b h ↦ by simpa using h)
    (contDiff_id.add contDiff_const) (contDiff_id.add contDiff_const) (fun t ↦ ?_) (fun t ↦ ?_)
  · change t + 1 + s = t + s + 1
    ring
  · apply netCayley.injective
    simp only [Homeomorph.trans_apply, circleTurnPoint, Homeomorph.apply_symm_apply,
      Homeomorph.coe_mulLeft]
    change _ = Circle.exp (2 * Real.pi * (t + s))
    rw [mul_add, Circle.exp_add, mul_comm]

/-- The inversion of the circle reverses the orientation, so it is not in the group. -/
example : netCayley.trans ((Homeomorph.inv Circle).trans netCayley.symm) ∉ circleDiffeoGroup := by
  rintro ⟨f, _, hs, _, hp, hl⟩
  have he (t : ℝ) : Circle.exp (2 * Real.pi * (f t + t)) = 1 := by
    have h : (Circle.exp (2 * Real.pi * t))⁻¹ = Circle.exp (2 * Real.pi * f t) := by
      simpa [circleTurnPoint] using congrArg netCayley (hl t)
    rw [mul_add, Circle.exp_add, ← h, inv_mul_cancel]
  -- `f t + t` gains `2` along a turn, so it passes a point where the exponential is `-1`
  have hf : f 1 = f 0 + 1 := by simpa using hp 0
  obtain ⟨t, _, ht⟩ : f 0 + 1 / 2 ∈ (fun t : ℝ ↦ f t + t) '' Icc 0 1 := by
    apply intermediate_value_Icc (by norm_num) (hs.continuous.add continuous_id).continuousOn
    change f 0 + 1 / 2 ∈ Icc (f 0 + 0) (f 1 + 1)
    rw [hf]
    constructor <;> linarith
  have h₀ : Circle.exp (2 * Real.pi * f 0) = 1 := by simpa using he 0
  have hbad := he t
  change f t + t = f 0 + 1 / 2 at ht
  rw [ht, mul_add, Circle.exp_add, h₀, one_mul,
    show 2 * Real.pi * (1 / 2) = Real.pi by ring] at hbad
  exact Circle.exp_pi_ne_one hbad

end CftAnyons
