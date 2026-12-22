/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # Circle homeomorphisms from homeomorphisms of the line

A homeomorphism of the line that commutes with the unit translation descends along
`t ↦ exp (2 π i t)` to a homeomorphism of the circle. -/

@[expose] public section

open Set Real

namespace Circle

private theorem isQuotientMap_exp_two_pi_mul :
    Topology.IsQuotientMap fun t : ℝ ↦ exp (2 * π * t) :=
  (isCoveringMap_exp.isQuotientMap exp_surjective).comp
    (Homeomorph.mulLeft₀ (2 * π) (by positivity)).isQuotientMap

/-- A continuous map of the line commuting with the unit translation descends to the circle. -/
private theorem exists_continuousMap_of_add_one {f : ℝ → ℝ} (hf : Continuous f)
    (hadd : ∀ t, f (t + 1) = f t + 1) :
    ∃ g : C(Circle, Circle), ∀ t, g (exp (2 * π * t)) = exp (2 * π * f t) := by
  let F : C(ℝ, Circle) := ⟨fun t ↦ exp (2 * π * f t), by fun_prop⟩
  let q : C(ℝ, Circle) := ⟨fun t ↦ exp (2 * π * t), by fun_prop⟩
  have hq : Topology.IsQuotientMap q := isQuotientMap_exp_two_pi_mul
  have hF : Function.Periodic F 1 := fun t ↦ by
    change exp (2 * π * f (t + 1)) = exp (2 * π * f t)
    rw [hadd, mul_add, mul_one, exp_add_two_pi]
  have hfac : Function.FactorsThrough F q := fun x y hxy ↦ by
    obtain ⟨n, hn⟩ := exp_eq_exp.1 (show exp (2 * π * x) = exp (2 * π * y) from hxy)
    have hx : x = y + n * 1 := by
      have : (2 * π) ≠ 0 := by positivity
      apply mul_left_cancel₀ this
      rw [hn]; ring
    rw [hx]
    exact hF.int_mul n y
  exact ⟨hq.lift F hfac, fun t ↦ DFunLike.congr_fun (hq.lift_comp F hfac) t⟩

/-- A homeomorphism of the line commuting with the unit translation descends to a homeomorphism of
the circle. -/
theorem exists_homeomorph_of_add_one (e : ℝ ≃ₜ ℝ) (he : ∀ t, e (t + 1) = e t + 1) :
    ∃ g : Circle ≃ₜ Circle, ∀ t, g (exp (2 * π * t)) = exp (2 * π * e t) := by
  obtain ⟨g, hg⟩ := exists_continuousMap_of_add_one e.continuous he
  obtain ⟨h, hh⟩ := exists_continuousMap_of_add_one e.symm.continuous fun t ↦ by
    rw [e.symm_apply_eq, he, e.apply_symm_apply]
  have hs := isQuotientMap_exp_two_pi_mul.surjective
  refine ⟨⟨⟨g, h, fun z ↦ ?_, fun z ↦ ?_⟩, g.continuous, h.continuous⟩, hg⟩
  · obtain ⟨t, rfl⟩ := hs z
    simp only [hg, hh, e.symm_apply_apply]
  · obtain ⟨t, rfl⟩ := hs z
    simp only [hg, hh, e.apply_symm_apply]

/-- If a lift of a circle map is the identity on `[b', a' + 1]`, then the support of the circle map
lies in the arc of `[a', b']`. -/
theorem closure_ne_subset_image_Icc {g : Circle → Circle} {f : ℝ → ℝ}
    (hg : ∀ t, g (exp (2 * π * t)) = exp (2 * π * f t)) {a' b' : ℝ}
    (hf : ∀ t ∈ Icc b' (a' + 1), f t = t) :
    closure {z | g z ≠ z} ⊆ (fun t ↦ exp (2 * π * t)) '' Icc a' b' := by
  refine closure_minimal (fun z hz ↦ ?_) (isCompact_Icc.image (by fun_prop)).isClosed
  have hper : Function.Periodic (fun t : ℝ ↦ exp (2 * π * t)) 1 := fun t ↦ by
    simp only [mul_add, mul_one, exp_add_two_pi]
  obtain ⟨s, rfl⟩ := isQuotientMap_exp_two_pi_mul.surjective z
  obtain ⟨t, ht, hst⟩ := hper.exists_mem_Ico one_pos s a'
  refine ⟨t, ⟨ht.1, ?_⟩, hst.symm⟩
  by_contra! h
  apply hz
  simp only at hst ⊢
  rw [hst, hg, hf t ⟨h.le, ht.2.le⟩]

end Circle
