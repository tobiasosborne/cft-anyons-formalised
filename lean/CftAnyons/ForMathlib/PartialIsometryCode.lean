/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Projection

/-!
# Codes of a Hilbert space with a projection as initial operator

Let `T† T = P` for a projection `P`. Then `T P = T` and `‖T ξ‖ = ‖P ξ‖`. An isometry `c` after `T`
changes neither.
-/

@[expose] public section

namespace ContinuousLinearMap

variable {H W K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {P : H →L[ℂ] H} {T : H →L[ℂ] W} {c : W →L[ℂ] K}

/-- An operator with `T† T = P` for a projection `P` has the norms of `P`. -/
theorem norm_apply_eq_of_adjoint_comp_self (hP : IsStarProjection P) (hT : T.adjoint ∘L T = P)
    (ξ : H) : ‖T ξ‖ = ‖P ξ‖ := by
  have hPP : P (P ξ) = P ξ := DFunLike.congr_fun hP.isIdempotentElem ξ
  have hs : P.adjoint = P := hP.isSelfAdjoint
  have h1 : T.adjoint (T ξ) = P ξ := DFunLike.congr_fun hT ξ
  have h : inner ℂ (T ξ) (T ξ) = inner ℂ (P ξ) (P ξ) := by
    rw [← adjoint_inner_right, h1, ← adjoint_inner_right, hs, hPP]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast h)

/-- An operator with `T† T = P` for a projection `P` is a partial isometry. -/
theorem comp_eq_self_of_adjoint_comp_self (hP : IsStarProjection P) (hT : T.adjoint ∘L T = P) :
    T ∘L P = T := by
  ext1 ξ
  have hPP : P (P ξ) = P ξ := DFunLike.congr_fun hP.isIdempotentElem ξ
  refine (sub_eq_zero.1 (norm_eq_zero.1 ?_)).symm
  rw [comp_apply, ← map_sub, norm_apply_eq_of_adjoint_comp_self hP hT, map_sub, hPP, sub_self,
    norm_zero]

/-- An operator with `T† T = P` for a projection `P` is a contraction. -/
theorem norm_le_one_of_adjoint_comp_self_eq (hP : IsStarProjection P) (hT : T.adjoint ∘L T = P) :
    ‖T‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun ξ ↦ ?_
  rw [norm_apply_eq_of_adjoint_comp_self hP hT, one_mul]
  exact (P.le_opNorm ξ).trans (mul_le_of_le_one_left (norm_nonneg _) hP.norm_le)

/-- An operator with `T† T = P` for a projection `P` has the projection `T T†` onto its range. -/
theorem isStarProjection_comp_adjoint (hP : IsStarProjection P) (hT : T.adjoint ∘L T = P) :
    IsStarProjection (T ∘L T.adjoint) := by
  refine ⟨?_, by rw [isSelfAdjoint_iff, star_eq_adjoint, adjoint_comp, adjoint_adjoint]⟩
  calc (T ∘L T.adjoint) ∘L (T ∘L T.adjoint) = (T ∘L (T.adjoint ∘L T)) ∘L T.adjoint := rfl
    _ = T ∘L T.adjoint := by rw [hT, comp_eq_self_of_adjoint_comp_self hP hT]

/-- An isometry after `T` does not change `T† T`. -/
theorem adjoint_comp_self_isometry_comp (hc : c.adjoint ∘L c = 1) :
    (c ∘L T).adjoint ∘L (c ∘L T) = T.adjoint ∘L T := by
  calc _ = T.adjoint ∘L (c.adjoint ∘L c) ∘L T := by rw [adjoint_comp]; rfl
    _ = _ := by rw [hc]; rfl

/-- An isometry after an operator with `T† T = P` has the norms of the projection `P`. -/
theorem norm_isometry_comp_apply (hP : IsStarProjection P) (hT : T.adjoint ∘L T = P)
    (hc : c.adjoint ∘L c = 1) (ξ : H) : ‖(c ∘L T) ξ‖ = ‖P ξ‖ :=
  norm_apply_eq_of_adjoint_comp_self hP ((adjoint_comp_self_isometry_comp hc).trans hT) ξ

/-- An isometry after an operator with `T† T = P` is a contraction. -/
theorem norm_isometry_comp_le_one (hP : IsStarProjection P) (hT : T.adjoint ∘L T = P)
    (hc : c.adjoint ∘L c = 1) : ‖c ∘L T‖ ≤ 1 :=
  norm_le_one_of_adjoint_comp_self_eq hP ((adjoint_comp_self_isometry_comp hc).trans hT)

omit [CompleteSpace H] in
/-- An isometry `c` that intertwines `y` with `O` carries an approximation on the code space to one
of the same quality on the range of `c`. -/
theorem norm_sub_eq_of_intertwine (hc : c.adjoint ∘L c = 1) {y : K →L[ℂ] K} {O : W →L[ℂ] W}
    (h : y ∘L c = c ∘L O) (a : H →L[ℂ] H) (ξ : H) :
    ‖y ((c ∘L T) ξ) - (c ∘L T) (a ξ)‖ = ‖O (T ξ) - T (a ξ)‖ := by
  rw [← (norm_map_iff_adjoint_comp_self c).2 hc (O (T ξ) - T (a ξ)), map_sub]
  exact congrArg (fun v ↦ ‖v - c (T (a ξ))‖) (DFunLike.congr_fun h (T ξ))

omit [CompleteSpace H] [CompleteSpace W] [CompleteSpace K] in
/-- The defect of an intertwining relation `V c = c' L` on the codes `T` and `T'` is at most the
defect on the code spaces. -/
theorem norm_comp_sub_comp_le_of_intertwine {W' K' : Type*} [NormedAddCommGroup W']
    [InnerProductSpace ℂ W'] [CompleteSpace W'] [NormedAddCommGroup K']
    [InnerProductSpace ℂ K'] [CompleteSpace K'] {T' : H →L[ℂ] W'} {c' : W' →L[ℂ] K'}
    (hc' : c'.adjoint ∘L c' = 1) {V : K →L[ℂ] K'} {L : W →L[ℂ] W'}
    (hV : V ∘L c = c' ∘L L) :
    ‖V ∘L (c ∘L T) - (c' ∘L T') ∘L P‖ ≤ ‖L ∘L T - T' ∘L P‖ := by
  have h : V ∘L (c ∘L T) - (c' ∘L T') ∘L P = c' ∘L (L ∘L T - T' ∘L P) := by
    rw [← comp_assoc, hV, comp_sub]
    rfl
  rw [h]
  refine opNorm_le_bound _ (norm_nonneg _) fun ξ ↦ ?_
  exact ((norm_map_iff_adjoint_comp_self c').2 hc' _).trans_le (le_opNorm _ ξ)

/-- Projections with `P (k + 1) P k = P k` increase. -/
theorem comp_of_le_of_succ_comp {P : ℕ → H →L[ℂ] H} (hP : ∀ k, IsStarProjection (P k))
    (h : ∀ k, P (k + 1) ∘L P k = P k) {k l : ℕ} (hkl : k ≤ l) : P l ∘L P k = P k := by
  induction l, hkl using Nat.le_induction with
  | base => exact (hP k).isIdempotentElem
  | succ l hl ih =>
    calc P (l + 1) ∘L P k = P (l + 1) ∘L (P l ∘L P k) := by rw [ih]
      _ = (P (l + 1) ∘L P l) ∘L P k := rfl
      _ = P k := by rw [h, ih]

end ContinuousLinearMap
