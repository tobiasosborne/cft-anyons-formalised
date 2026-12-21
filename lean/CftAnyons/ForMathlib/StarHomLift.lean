/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique

/-! # Norm-preserving lifts of elements in the range of a C⋆-algebra homomorphism -/

@[expose] public section

open scoped CStarAlgebra

namespace CftAnyons

/-- Each element in the range of a unital C⋆-algebra homomorphism has a lift of at most
its own norm. `module: star-hom-lift.main` -/
theorem StarAlgHom.exists_apply_eq_norm_le {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (φ : A →⋆ₐ[ℂ] B) (a : A) : ∃ x : A, φ x = φ a ∧ ‖x‖ ≤ ‖φ a‖ := by
  by_cases hb : φ a = 0
  · exact ⟨0, by simp [hb], by simp⟩
  let : Nontrivial B := ⟨⟨φ a, 0, hb⟩⟩
  let r := ‖φ a‖
  have hr : 0 < r := norm_pos_iff.mpr hb
  let h (t : ℝ) := r / Real.sqrt (max (r ^ 2) t)
  have hpos (t : ℝ) : 0 < max (r ^ 2) t := lt_of_lt_of_le (sq_pos_of_pos hr) (le_max_left ..)
  have hc : Continuous h := continuous_const.div
    (Real.continuous_sqrt.comp (continuous_const.max continuous_id))
    (fun t ↦ (Real.sqrt_pos.2 (hpos t)).ne')
  have hclip (t : ℝ) (ht : t ≤ r ^ 2) : h t = 1 := by
    simp [h, max_eq_left ht, Real.sqrt_sq hr.le, hr.ne']
  have hbound (t : ℝ) (ht : 0 ≤ t) : ‖h t * t * h t‖ ≤ r ^ 2 := by
    have hh : 0 ≤ h t := div_nonneg hr.le (Real.sqrt_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      h t * t * h t ≤ h t * max (r ^ 2) t * h t := by gcongr; exact le_max_right ..
      _ = r ^ 2 := by
        have hs := Real.sq_sqrt (hpos t).le
        change r / Real.sqrt (max (r ^ 2) t) * max (r ^ 2) t *
          (r / Real.sqrt (max (r ^ 2) t)) = r ^ 2
        field_simp [(Real.sqrt_pos.2 (hpos t)).ne']
        nth_rw 1 [← hs]
  let p := star a * a
  have hp : IsSelfAdjoint p := IsSelfAdjoint.star_mul_self a
  have hφp : φ p = star (φ a) * φ a := by simp [p, map_star]
  refine ⟨a * cfc h p, ?_, ?_⟩
  · rw [map_mul, φ.map_cfc h p hc.continuousOn (map_continuous φ) hp (hp.map φ), hφp]
    have heq : cfc h (star (φ a) * φ a) = (1 : B) := by
      rw [← cfc_one ℝ (star (φ a) * φ a)]
      apply cfc_congr
      intro t ht
      apply hclip
      calc
        t ≤ ‖t‖ := by rw [Real.norm_eq_abs]; exact le_abs_self t
        _ ≤ ‖star (φ a) * φ a‖ := spectrum.norm_le_norm_of_mem ht
        _ = r ^ 2 := by rw [CStarRing.norm_star_mul_self, pow_two]
    rw [heq, mul_one]
  · have hs : IsSelfAdjoint (cfc h p) := cfc_predicate h p
    have hid : cfc (id : ℝ → ℝ) p = p := cfc_id ℝ p hp
    have heq : star (a * cfc h p) * (a * cfc h p) =
        cfc (fun t ↦ h t * t * h t) p := by
      rw [star_mul, hs.star_eq,
        cfc_mul (fun t ↦ h t * t) h p (hc.mul continuous_id).continuousOn hc.continuousOn,
        (show cfc (fun t ↦ h t * t) p = cfc h p * cfc id p from
          cfc_mul h id p hc.continuousOn continuous_id.continuousOn), hid]
      simp only [mul_assoc, p]
    have hn := norm_cfc_le (a := p) (sq_nonneg r)
      (fun t ht ↦ hbound t (spectrum_star_mul_self_nonneg t ht))
    rw [← heq, CStarRing.norm_star_mul_self] at hn
    rw [pow_two] at hn
    exact nonneg_le_nonneg_of_sq_le_sq hr.le hn

end CftAnyons
