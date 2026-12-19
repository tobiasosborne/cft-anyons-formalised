/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Trace

/-! # The finite-dimensional domination defect -/

@[expose] public section

open scoped InnerProductSpace

namespace CftAnyons

open ContinuousLinearMap

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- The domination defect, with junk value zero when `D` contains no effect.
`db: domination-defect` -/
noncomputable def dominationDefect (D : Set (K →L[ℂ] K)) (Ω : K) (G : K →L[ℂ] K)
    (L : ℝ) : ℝ :=
  sSup ((fun F : K →L[ℂ] K ↦ (LinearMap.trace ℂ K (G ∘L F)).re - L * (⟪Ω, F Ω⟫_ℂ).re) ''
    {F | F ∈ D ∧ 0 ≤ F ∧ F ≤ 1})

/-- The set defining the domination defect is bounded above. `db: domination-defect` -/
theorem bddAbove_dominationDefect_values (D : Set (K →L[ℂ] K)) (Ω : K) (G : K →L[ℂ] K)
    (L : ℝ) :
    BddAbove ((fun F : K →L[ℂ] K ↦ (LinearMap.trace ℂ K (G ∘L F)).re -
      L * (⟪Ω, F Ω⟫_ℂ).re) '' {F | F ∈ D ∧ 0 ≤ F ∧ F ≤ 1}) := by
  let b := stdOrthonormalBasis ℂ K
  refine ⟨(∑ _j : Fin (Module.finrank ℂ K), ‖G‖) + |L| * ‖Ω‖ ^ 2, ?_⟩
  rintro _ ⟨F, ⟨_, hF, hF'⟩, rfl⟩
  have hn : ‖F‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg F hF).2 hF'
  have hcontract (x : K) : ‖F x‖ ≤ ‖x‖ := (F.le_opNorm x).trans <| by
    simpa using mul_le_mul_of_nonneg_right hn (norm_nonneg x)
  have ht : (LinearMap.trace ℂ K (G ∘L F)).re ≤ ∑ _j : Fin (Module.finrank ℂ K), ‖G‖ := by
    rw [LinearMap.trace_eq_sum_inner _ b, Complex.re_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hb : ‖b j‖ = 1 := b.orthonormal.norm_eq_one j
    calc
      _ ≤ ‖b j‖ * ‖G (F (b j))‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ ‖G‖ := by
        rw [hb, one_mul]
        exact (G.le_opNorm _).trans <| by
          simpa [hb] using
          mul_le_mul_of_nonneg_left (hcontract (b j)) (norm_nonneg G)
  have hi : |(⟪Ω, F Ω⟫_ℂ).re| ≤ ‖Ω‖ ^ 2 := calc
    _ ≤ ‖Ω‖ * ‖F Ω‖ := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_left (hcontract Ω) (norm_nonneg Ω)
  have hl : -(L * (⟪Ω, F Ω⟫_ℂ).re) ≤ |L| * ‖Ω‖ ^ 2 :=
    (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hi (abs_nonneg L))
  simpa only [sub_eq_add_neg] using add_le_add ht hl

/-- Each effect in `D` gives a lower bound for the defect. `db: domination-defect` -/
theorem le_dominationDefect_of_effect {D : Set (K →L[ℂ] K)} (Ω : K) (G : K →L[ℂ] K)
    (L : ℝ) {F : K →L[ℂ] K} (hFD : F ∈ D) (hF : 0 ≤ F) (hF' : F ≤ 1) :
    (LinearMap.trace ℂ K (G ∘L F)).re - L * (⟪Ω, F Ω⟫_ℂ).re ≤ dominationDefect D Ω G L :=
  le_csSup (bddAbove_dominationDefect_values D Ω G L) ⟨F, ⟨hFD, hF, hF'⟩, rfl⟩

omit [FiniteDimensional ℂ K] in
/-- A uniform upper bound for a nonempty family of defect values bounds the defect.
`db: domination-defect` -/
theorem dominationDefect_le_of_forall_effect {D : Set (K →L[ℂ] K)} (Ω : K) (G : K →L[ℂ] K)
    (L : ℝ) (hne : ∃ F ∈ D, (0 : K →L[ℂ] K) ≤ F ∧ F ≤ 1) {c : ℝ}
    (hc : ∀ F ∈ D, 0 ≤ F → F ≤ 1 →
      (LinearMap.trace ℂ K (G ∘L F)).re - L * (⟪Ω, F Ω⟫_ℂ).re ≤ c) :
    dominationDefect D Ω G L ≤ c := by
  apply csSup_le
  · obtain ⟨F, hF⟩ := hne
    exact ⟨_, F, hF, rfl⟩
  · rintro _ ⟨F, ⟨hFD, hF, hF'⟩, rfl⟩
    exact hc F hFD hF hF'

/-- The defect is nonnegative if zero belongs to `D`. `db: domination-defect` -/
theorem dominationDefect_nonneg {D : Set (K →L[ℂ] K)} (hD : 0 ∈ D) (Ω : K)
    (G : K →L[ℂ] K) (L : ℝ) : 0 ≤ dominationDefect D Ω G L := by
  simpa using le_dominationDefect_of_effect Ω G L hD le_rfl zero_le_one

end CftAnyons
