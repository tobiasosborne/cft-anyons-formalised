/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Commutation of an amplified operator is a commutant condition

If `Φ c` acts as `c` on the ranges of operators `l i : H → K` that span a dense subspace, as `c ⊗ 1`
does for `l η ξ = ξ ⊗ η`, then `Φ c` commutes with an operator `Y` if and only if `c` commutes with
the compressions `(l i)* Y (l j)`.
-/

@[expose] public section

open scoped InnerProductSpace

/-- The operators `c` for which the amplification `Φ c` commutes with `Y` form the commutant of a
set. -/
theorem ContinuousLinearMap.exists_mem_centralizer_iff_commute {ι H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {l : ι → H →L[ℂ] K}
    (hl : Dense (Submodule.span ℂ {z | ∃ i x, l i x = z} : Set K))
    {Φ : (H →L[ℂ] H) → (K →L[ℂ] K)} (hΦ : ∀ c i, Φ c ∘L l i = l i ∘L c)
    (hstar : ∀ c, star (Φ c) = Φ (star c)) (Y : K →L[ℂ] K) :
    ∃ T : Set (H →L[ℂ] H), ∀ c, c ∈ T.centralizer ↔ Commute (Φ c) Y := by
  have hΦ' (c : H →L[ℂ] H) (i : ι) : (l i).adjoint ∘L Φ c = c ∘L (l i).adjoint := by
    have h := congrArg ContinuousLinearMap.adjoint (hΦ (star c) i)
    rwa [adjoint_comp, adjoint_comp, ← star_eq_adjoint (Φ _), ← star_eq_adjoint (star c), hstar,
      star_star] at h
  refine ⟨Set.range fun p : ι × ι ↦ (l p.1).adjoint ∘L Y ∘L l p.2, fun c ↦ ?_⟩
  rw [Set.mem_centralizer_iff, Set.forall_mem_range]
  have hcomp (i j : ι) : (l i).adjoint ∘L (Φ c * Y) ∘L l j = c * ((l i).adjoint ∘L Y ∘L l j) ∧
      (l i).adjoint ∘L (Y * Φ c) ∘L l j = (l i).adjoint ∘L Y ∘L l j * c := by
    constructor
    · rw [mul_def, mul_def, comp_assoc, ← comp_assoc, hΦ', comp_assoc]
    · rw [mul_def, mul_def, comp_assoc, hΦ, comp_assoc, comp_assoc]
  refine ⟨fun h ↦ ContinuousLinearMap.ext_on hl ?_, fun h p ↦ ?_⟩
  · rintro _ ⟨j, y, rfl⟩
    rw [← sub_eq_zero]
    refine hl.eq_zero_of_inner_right (𝕜 := ℂ) fun v hv ↦ ?_
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i, x, rfl⟩ := hv
      have h₁ : (l i).adjoint ((Φ c * Y) (l j y)) = (l i).adjoint ((Y * Φ c) (l j y)) :=
        congr($((hcomp i j).1.trans ((h (i, j)).symm.trans (hcomp i j).2.symm)) y)
      rw [← adjoint_inner_right, map_sub, h₁, sub_self, inner_zero_right]
    | zero => exact inner_zero_left _
    | add v w _ _ hv hw => rw [inner_add_left, hv, hw, add_zero]
    | smul z v _ hv => rw [inner_smul_left, hv, mul_zero]
  · rw [← (hcomp p.1 p.2).1, ← (hcomp p.1 p.2).2, h.eq]
