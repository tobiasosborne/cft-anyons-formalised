/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MovingSector
import CftAnyons.ForMathlib.IsometryCompression
import CftAnyons.ForMathlib.StrongConvergenceSpan
import Mathlib.Tactic.Linarith

/-! # The unitaries from the vacuum to a sector at a position of the cut `0`

Let the reference isometry of a sector be that of the vacuum with a unitary in slot `0`, up to a
unitary `V` that intertwines the observables of the arcs off the first reference cell. Rotated to
the position `w` of the cut `0`, the adjoint of `V` gives a unitary `Y w` from the vacuum space. It
is strongly continuous in `w` and intertwines the observables of every arc that misses the first
cell at `w`. -/

@[expose] public section

namespace CftAnyons.MovingSectorData

open HilbertTensorPow

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)} {D : MovingVacuumData A R}
  {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} (E : MovingSectorData D π)

/-- The unitaries `Y w = U' w ∘ V† ∘ R (-w)`: they are strongly continuous, they relate the
reference isometries, and they intertwine the observables of every arc that misses the first
reference cell moved by `s` turns. Auxiliary to `module: sector-exterior-comparison.codes`. -/
theorem exists_transfer {u : unitary (H →L[ℂ] H)} {V : K ≃ₗᵢ[ℂ] H}
    (hJ : ∀ ξ, E.J ξ = place 0 (u : H →L[ℂ] H) (D.J (V ξ)))
    (hV : ∀ I : ProperArc, (∀ t, 0 < t → t < nextCut D.ξ 0 → circleTurnPoint t ∉ I) →
      ∀ a ∈ A.algebras I, ∀ ξ, V (π I a ξ) = a (V ξ)) :
    ∃ Y : UnitAddCircle → H ≃ₗᵢ[ℂ] K, (∀ ζ, Continuous fun w ↦ Y w ζ) ∧
      (∀ w ζ, E.J ((E.rot (-w) : K →L[ℂ] K) (Y w ζ)) =
        place 0 (u : H →L[ℂ] H) (D.J ((D.rotation.onCircle (-w) : H →L[ℂ] H) ζ))) ∧
      ∀ (I : ProperArc) (s : ℝ),
        (∀ t, 0 < t → t < nextCut D.ξ 0 → circleTurnPoint (t + s) ∉ I) →
          ∀ a ∈ A.algebras I, ∀ ζ, π I a (Y s ζ) = Y s (a ζ) := by
  have hrot₀ : E.rot 0 = 1 := by simpa using E.rot_add 0 0
  have hrot (w) : E.rot (-w) * E.rot w = 1 := by rw [← E.rot_add, neg_add_cancel, hrot₀]
  let Y (w : UnitAddCircle) : H ≃ₗᵢ[ℂ] K :=
    ((Unitary.linearIsometryEquiv (D.rotation.onCircle (-w))).trans V.symm).trans
      (Unitary.linearIsometryEquiv (E.rot w))
  have hY (w ζ) : Y w ζ =
      (E.rot w : K →L[ℂ] K) (V.symm ((D.rotation.onCircle (-w) : H →L[ℂ] H) ζ)) := rfl
  refine ⟨Y, fun ζ ↦ ?_, fun w ζ ↦ ?_, fun I s hI a ha ζ ↦ ?_⟩
  · exact ContinuousLinearMap.continuous_apply_of_norm_le_one
      (T := fun w ↦ (E.rot w : K →L[ℂ] K))
      (fun w ↦ ContinuousLinearMap.norm_le_one_of_mem_unitary (E.rot w).2) E.continuous_rot
      (V.symm.continuous.comp ((D.rotation.continuous_onCircle ζ).comp continuous_neg))
  · have h (ξ : K) : (E.rot (-w) : K →L[ℂ] K) ((E.rot w : K →L[ℂ] K) ξ) = ξ :=
      congrArg (fun T : unitary (K →L[ℂ] K) ↦ (T : K →L[ℂ] K) ξ) (hrot w)
    rw [hY, h, hJ, V.apply_symm_apply]
  · -- Rotate the arc and the observable back by `s` turns.
    set I' : ProperArc := mobiusRot (2 * Real.pi * (-s)) • I with hI'
    set a' : H →L[ℂ] H := (R (-s) : H →L[ℂ] H) * a * star (R (-s) : H →L[ℂ] H) with ha'
    have hmem : a' ∈ A.algebras I' := by
      change a' ∈ (A.algebras I' : Set (H →L[ℂ] H))
      rw [hI', ← D.rotation.covariant (-s) I]
      exact ⟨a, ha, rfl⟩
    have hoff (t : ℝ) (h₀ : 0 < t) (h₁ : t < nextCut D.ξ 0) : circleTurnPoint t ∉ I' := by
      intro h
      change _ ∈ (I' : Set (OnePoint ℝ)) at h
      rw [hI', coe_mobius_smul_arc] at h
      obtain ⟨p, hp, hpt⟩ := h
      obtain ⟨t', rfl⟩ := circleTurnPoint_surjective p
      change mobiusRot (2 * Real.pi * (-s)) • circleTurnPoint t' = _ at hpt
      rw [mobiusRot_smul_circleTurnPoint] at hpt
      obtain ⟨c, hc⟩ := exists_int_of_circleTurnPoint_eq hpt
      refine hI t h₀ h₁ ?_
      rw [show t + s = t' + (-c : ℤ) by push_cast; linarith, circleTurnPoint_add_int]
      exact hp
    have hVsymm (ζ : H) : π I' a' (V.symm ζ) = V.symm (a' ζ) := by
      rw [V.eq_symm_apply, hV I' hoff a' hmem, V.apply_symm_apply]
    have hR : (R (-s) : H →L[ℂ] H) * a = a' * (R (-s) : H →L[ℂ] H) := by
      rw [ha', mul_assoc, Unitary.star_mul_self_of_mem (R (-s)).2, mul_one]
    have hrot' : E.rot (s : UnitAddCircle) = star (E.rot (((-s : ℝ)) : UnitAddCircle)) := by
      rw [AddCircle.coe_neg]
      exact (Unitary.star_eq_inv (E.rot (-(s : UnitAddCircle))) ▸
        (inv_eq_of_mul_eq_one_right (hrot s)).symm)
    have hπ : π I a * (E.rot (s : UnitAddCircle) : K →L[ℂ] K) =
        (E.rot (s : UnitAddCircle) : K →L[ℂ] K) * π I' a' := by
      rw [hI', ha', ← E.covariant_rot (-s) I a ha, hrot', Unitary.coe_star, ← mul_assoc,
        ← mul_assoc, Unitary.star_mul_self_of_mem (E.rot _).2, one_mul]
    rw [hY, hY]
    refine (DFunLike.congr_fun hπ _).trans ?_
    change (E.rot (s : UnitAddCircle) : K →L[ℂ] K) (π I' a' (V.symm _)) = _
    rw [hVsymm]
    congr 2
    exact (DFunLike.congr_fun hR ζ).symm

end CftAnyons.MovingSectorData
