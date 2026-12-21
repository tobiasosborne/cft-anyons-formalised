/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.FiniteRankStrongConvergence
public import CftAnyons.ForMathlib.NearIdentitySquareRoot

/-! # Approximation of finite-dimensional isometries by projection and polar correction -/

@[expose] public section

open scoped InnerProduct InnerProductSpace Topology
open ContinuousLinearMap Filter

/-- Finite-dimensional isometries admit isometric approximations into strongly exhausting
orthogonal projections. -/
theorem exists_projected_isometries {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : H →L[ℂ] K) (hA : A† ∘L A = 1) (Q : ℕ → K →L[ℂ] K)
    (hQ : ∀ j, IsStarProjection (Q j)) (hQt : ∀ x, Tendsto (fun j ↦ Q j x) atTop (𝓝 x)) :
    ∃ B : ℕ → H →L[ℂ] K, (∀ j, Q j ∘L B j = B j) ∧
      (∀ᶠ j in atTop, (B j)† ∘L B j = 1) ∧ ∀ x, Tendsto (fun j ↦ B j x) atTop (𝓝 (A x)) := by
  let W (j : ℕ) := (1 - Q j) ∘L A
  let M (j : ℕ) := Q j ∘L A
  let δ (j : ℕ) := ‖W j‖
  have ht := ContinuousLinearMap.tendsto_norm_sub_comp_of_finiteDimensional_range Q 1
    (fun x ↦ by simpa only [one_apply_eq_self] using hQt x) A
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, W, sub_comp, norm_sub_rev] using ht
  have hex (j : ℕ) : ∃ B : H →L[ℂ] K, Q j ∘L B = B ∧
      (δ j < 1 → B† ∘L B = 1 ∧ ‖B - A‖ ≤ δ j ^ 2 + δ j) := by
    by_cases hj : δ j < 1
    · have hGram : (M j)† ∘L M j = 1 - (W j)† ∘L W j := by
        rw [eq_sub_iff_add_eq]
        exact (adjoint_comp_projection_gram_add A (Q j) (hQ j)).trans hA
      obtain ⟨C, hC, -, hclose⟩ := exists_polar_correction (M j) (W j) 1
        ⟨by simp [IsIdempotentElem], star_one _⟩ (comp_id _) hGram (δ j)
        (norm_nonneg _) hj le_rfl
      refine ⟨M j ∘L C, ?_, fun _ ↦ ⟨hC, ?_⟩⟩
      · change Q j ∘L (Q j ∘L A ∘L C) = _
        rw [← comp_assoc (Q j), show Q j ∘L Q j = Q j from (hQ j).isIdempotentElem.eq]
        rfl
      · have hm : M j - A = -W j := by
          simp only [M, W, sub_comp, one_def, id_comp, neg_sub]
        rw [← sub_add_sub_cancel (M j ∘L C) (M j) A, hm]
        exact (norm_add_le _ _).trans (add_le_add hclose (norm_neg _).le)
    · exact ⟨0, comp_zero _, fun h ↦ (hj h).elim⟩
  choose B hB hdist using hex
  have htail := hδ.eventually_lt_const zero_lt_one
  refine ⟨B, hB, htail.mono fun j hj ↦ (hdist j hj).1, fun x ↦ ?_⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hb : Tendsto (fun j ↦ (δ j ^ 2 + δ j) * ‖x‖) atTop (𝓝 0) := by
    simpa using ((hδ.pow 2).add hδ).mul_const ‖x‖
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) _ hb
  filter_upwards [htail] with j hj
  exact (B j - A).le_of_opNorm_le (hdist j hj).2 x
