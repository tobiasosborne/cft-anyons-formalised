/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

/-! # Lifting circle maps through the exponential -/

@[expose] public section

open Function Set

namespace Circle

/-- A continuous real-parameterized circle map has an exponential lift through any specified
starting value. -/
theorem exists_exp_lift (f : C(ℝ, Circle)) (a b : ℝ) (h : exp b = f a) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ φ a = b ∧ ∀ x, exp (φ x) = f x := by
  obtain ⟨φ, ⟨ha, he⟩, _⟩ := isCoveringMap_exp.existsUnique_continuousMap_lifts f a b h
  exact ⟨φ, φ.continuous, ha, congr_fun he⟩

/-- Every continuous exponential lift of a circle homeomorphism is bijective. -/
theorem bijective_exp_lift (F : Circle ≃ₜ Circle) {φ : ℝ → ℝ} (hc : Continuous φ)
    (hφ : ∀ x, exp (φ x) = F (exp x)) : Bijective φ := by
  obtain ⟨ψ, hψc, hψ₀, hψ⟩ := exists_exp_lift
    ((⟨F.symm, F.symm.continuous⟩ : C(Circle, Circle)).comp exp) (φ 0) 0 (by
      change exp 0 = F.symm (exp (φ 0))
      rw [hφ, F.symm_apply_apply])
  have heψ x : exp (ψ x) = F.symm (exp x) := hψ x
  have hl : ψ ∘ φ = id := by
    refine isCoveringMap_exp.eq_of_comp_eq (hψc.comp hc) continuous_id ?_ 0 hψ₀
    funext x
    change exp (ψ (φ x)) = exp x
    rw [heψ, hφ, F.symm_apply_apply]
  have hr : φ ∘ ψ = id := by
    refine isCoveringMap_exp.eq_of_comp_eq (hc.comp hψc) continuous_id ?_ (φ 0) ?_
    · funext x
      change exp (φ (ψ x)) = exp x
      rw [hφ, heψ, F.apply_symm_apply]
    · change φ (ψ (φ 0)) = φ 0
      rw [hψ₀]
  exact ⟨(show LeftInverse ψ φ from congr_fun hl).injective,
    (show RightInverse ψ φ from congr_fun hr).surjective⟩

/-- An increasing continuous lift of an injective circle map advances by one full turn. -/
theorem exp_lift_add_two_pi {F : Circle → Circle} (hF : Injective F) {φ : ℝ → ℝ}
    (hc : Continuous φ) (hm : StrictMono φ) (hφ : ∀ x, exp (φ x) = F (exp x)) (x : ℝ) :
    φ (x + 2 * Real.pi) = φ x + 2 * Real.pi := by
  have hT : 0 < 2 * Real.pi := by positivity
  have hx : x < x + 2 * Real.pi := lt_add_of_pos_right x hT
  obtain ⟨n, hn⟩ := exp_eq_exp.mp (show exp (φ (x + 2 * Real.pi)) = exp (φ x) by
    rw [hφ, hφ, exp_add_two_pi])
  have hnpos : 0 < n := by
    have hpos : 0 < (n : ℝ) * (2 * Real.pi) := by linarith [hm hx]
    exact_mod_cast pos_of_mul_pos_left hpos hT.le
  have hle : n ≤ 1 := by
    by_contra! hlarge
    have hn' : (1 : ℝ) < n := by exact_mod_cast hlarge
    have hlt : φ x + 2 * Real.pi < φ (x + 2 * Real.pi) := by nlinarith
    obtain ⟨y, hy, hey⟩ :=
      intermediate_value_Ioo hx.le hc.continuousOn ⟨lt_add_of_pos_right _ hT, hlt⟩
    have he : exp y = exp x := hF (by rw [← hφ, ← hφ, hey, exp_add_two_pi])
    exact hy.1.ne' (exp_injOn_Ico (by linarith)
      (show y ∈ Ico x (x + 2 * Real.pi) from ⟨hy.1.le, hy.2⟩) ⟨le_rfl, hx⟩ he)
  have he : n = 1 := by omega
  simpa [he] using hn

end Circle
