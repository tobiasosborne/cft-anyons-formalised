/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # The four-term comparison of the finite circuit with the next finite code

Module `finite-code-comparison`.
-/

@[expose] public section

namespace CftAnyons

open scoped InnerProduct

/-- `module: finite-code-comparison.bound` -/
theorem norm_comp_sub_comp_le_four {H 𝒦 𝒦' 𝒟 𝒟' : Type*} [NormedAddCommGroup H] [InnerProductSpace
    ℂ H] [CompleteSpace H] [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦] [CompleteSpace 𝒦]
    [NormedAddCommGroup 𝒦'] [InnerProductSpace ℂ 𝒦'] [CompleteSpace 𝒦'] [NormedAddCommGroup 𝒟]
    [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟] [NormedAddCommGroup 𝒟'] [InnerProductSpace ℂ 𝒟']
    [CompleteSpace 𝒟'] (e : 𝒦 →L[ℂ] 𝒟) (e' : 𝒦' →L[ℂ] 𝒟') (he' : e'† ∘L e' = 1) (T : H →L[ℂ] 𝒦) (T'
    : H →L[ℂ] 𝒦') (𝒯 : H →L[ℂ] 𝒟) (𝒯' : H →L[ℂ] 𝒟') (P P' : H →L[ℂ] H) (hP : IsStarProjection P)
    (hT : T† ∘L T = P) (hPP' : P' ∘L P = P) (L : 𝒦 →L[ℂ] 𝒦') (V : 𝒟 →L[ℂ] 𝒟') (hV : ‖V‖ ≤ 1) : ‖L
    ∘L T - T' ∘L P‖ ≤ ‖e' ∘L L - V ∘L e‖ + ‖e ∘L T - 𝒯 ∘L P‖ + ‖V ∘L 𝒯 - 𝒯'‖ + ‖𝒯' ∘L P' - e' ∘L
    T'‖ := by
  have hPnorm : ‖P‖ ≤ 1 := hP.norm_le P
  have hTnorm : ‖T‖ ≤ 1 := by
    have hs := T.norm_adjoint_comp_self
    rw [hT] at hs
    nlinarith [norm_nonneg T]
  have h₁ : ‖(e' ∘L L - V ∘L e) ∘L T‖ ≤ ‖e' ∘L L - V ∘L e‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hTnorm)
  have h₂ : ‖V ∘L (e ∘L T - 𝒯 ∘L P)‖ ≤ ‖e ∘L T - 𝒯 ∘L P‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hV)
  have h₃ : ‖(V ∘L 𝒯 - 𝒯') ∘L P‖ ≤ ‖V ∘L 𝒯 - 𝒯'‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hPnorm)
  have h₄ : ‖(𝒯' ∘L P' - e' ∘L T') ∘L P‖ ≤ ‖𝒯' ∘L P' - e' ∘L T'‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hPnorm)
  have hsplit : e' ∘L (L ∘L T - T' ∘L P) =
      (e' ∘L L - V ∘L e) ∘L T + V ∘L (e ∘L T - 𝒯 ∘L P) +
        (V ∘L 𝒯 - 𝒯') ∘L P + (𝒯' ∘L P' - e' ∘L T') ∘L P := by
    simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.comp_assoc, hPP']
    abel
  have hnorm : ‖L ∘L T - T' ∘L P‖ ≤ ‖e' ∘L (L ∘L T - T' ∘L P)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have h := (e'.norm_map_iff_adjoint_comp_self.mpr he') ((L ∘L T - T' ∘L P) x)
    exact h ▸ (e' ∘L (L ∘L T - T' ∘L P)).le_opNorm x
  refine hnorm.trans ?_
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ h₄)
  refine (norm_add_le _ _).trans (add_le_add ?_ h₃)
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

end CftAnyons
