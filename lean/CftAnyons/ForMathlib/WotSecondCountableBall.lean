/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.WotCompactBall
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Bases

/-! # Second countable balls and closed commutants in the weak operator topology -/

@[expose] public section

open TopologicalSpace
open scoped InnerProductSpace

namespace CftAnyons

/-- On a separable Hilbert space the operator-norm closed balls are second countable in the weak
operator topology. -/
theorem ContinuousLinearMapWOT.secondCountableTopology_equiv_symm_closedBall
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] (r : ℝ) :
    SecondCountableTopology
      (ContinuousLinearMapWOT.equiv.symm '' Metric.closedBall (0 : H →L[ℂ] H) r :
        Set (H →WOT[ℂ] H)) := by
  have := isCompact_iff_compactSpace.mp (isCompact_equiv_symm_closedBall (H := H) r)
  have hx := denseRange_denseSeq H
  -- The matrix elements between the vectors of a dense sequence embed the compact ball.
  let f (T : (ContinuousLinearMapWOT.equiv.symm '' Metric.closedBall (0 : H →L[ℂ] H) r :
      Set (H →WOT[ℂ] H))) (p : ℕ × ℕ) : ℂ := ⟪denseSeq H p.1, T.1 (denseSeq H p.2)⟫_ℂ
  have hf : Continuous f := continuous_pi fun p ↦
    ContinuousLinearMapWOT.continuous_iff.mp continuous_subtype_val _ _
  refine (hf.isClosedEmbedding fun S T h ↦ Subtype.ext ?_).isEmbedding.secondCountableTopology
  refine ContinuousLinearMapWOT.ext fun x ↦ congrFun ?_ x
  exact hx.equalizer S.1.toCLM.continuous T.1.toCLM.continuous <| funext fun q ↦
    hx.eq_of_inner_right ℂ fun p ↦ congrFun h (p, q)

/-- The commutant of a set of bounded operators is closed in the weak operator topology. -/
theorem ContinuousLinearMapWOT.isClosed_preimage_toCLM_centralizer
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : Set (H →L[ℂ] H)) :
    IsClosed (ContinuousLinearMapWOT.toCLM ⁻¹' Set.centralizer R : Set (H →WOT[ℂ] H)) := by
  convert Set.isClosed_centralizer (ContinuousLinearMapWOT.toCLM ⁻¹' R : Set (H →WOT[ℂ] H)) using 1
  ext T
  exact ⟨fun hT S hS ↦ congrArg ContinuousLinearMapWOT.ofCLM (hT _ hS),
    fun hT S hS ↦ congrArg ContinuousLinearMapWOT.toCLM (hT (.ofCLM S) hS)⟩

end CftAnyons
