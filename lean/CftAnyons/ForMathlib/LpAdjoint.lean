/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Adjoints of operators acting on square-integrable functions -/

@[expose] public section

open MeasureTheory
open scoped InnerProduct InnerProductSpace

namespace ContinuousLinearMap

local notation "adj" => ContinuousLinearMap.adjoint

/-- Pointwise application to square-integrable functions preserves adjoints. -/
theorem adjoint_compLp {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (A : E →L[ℂ] F) :
    (A.compLpL 2 μ)† = A†.compLpL 2 μ := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro f g
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [A.coeFn_compLp g, A†.coeFn_compLp f] with x hg hf
  change ⟪A†.compLp f x, g x⟫_ℂ = ⟪f x, A.compLp g x⟫_ℂ
  rw [hf, hg, ContinuousLinearMap.adjoint_inner_left]

/-- Intertwining through linear isometric equivalences also intertwines the adjoints. -/
theorem adjoint_intertwine {E F E' F' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E']
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [CompleteSpace F']
    (U : E ≃ₗᵢ[ℂ] E') (V : F ≃ₗᵢ[ℂ] F')
    (J : E →L[ℂ] F) (L : E' →L[ℂ] F')
    (h : (V : F →L[ℂ] F') ∘L J = L ∘L (U : E →L[ℂ] E')) (v : F) :
    U (adj J v) = adj L (V v) := by
  have ha := congrArg (fun M : E →L[ℂ] F' ↦ M†) h
  simp only [ContinuousLinearMap.adjoint_comp, LinearIsometryEquiv.adjoint_eq_symm] at ha
  have hw := DFunLike.congr_fun ha (V v)
  change adj J (V.symm (V v)) = U.symm (adj L (V v)) at hw
  rw [V.symm_apply_apply] at hw
  rw [hw, U.apply_symm_apply]

end ContinuousLinearMap
