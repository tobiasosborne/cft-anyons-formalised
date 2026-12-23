/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.LocalMobiusNet
public import CftAnyons.Defs.MajoranaSpace
public import CftAnyons.Defs.RotationWeightSpace
public import CftAnyons.Defs.SplitProperty
public import CftAnyons.Defs.TwoCopyTransition
import CftAnyons.Results.Fermion.FockRepresentationExists
import CftAnyons.Results.Fermion.FockRepresentationRules
import CftAnyons.Results.Nets.ConformalNetExample
import CftAnyons.Results.Nets.MajoranaEvenNet
import CftAnyons.Results.Nets.SplitFromTraceClass

/-! # An instance of the split property from trace-class heat

The even part of the real free fermion satisfies the hypotheses of
`LocalMobiusNet.hasSplitProperty_of_heat`, and its arc algebras are not commutative. -/

@[expose] public section

universe u

namespace CftAnyons

/-- The net of the even part of the real free fermion has a unique vacuum, trace-class heat and arc
algebras that are not commutative, so it has the split property and is spatially split.
`module: split-from-heat-example.majorana` -/
theorem exists_split_majorana {F H : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) :
    ∃ A : LocalMobiusNet H,
      (∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ)))) ∧
      A.HasUniqueVacuum ∧ HasTraceClassRotationHeat A.U ∧
      (∀ I : ProperArc, ∃ a ∈ A.algebras I, ∃ b ∈ A.algebras I, ¬ Commute a b) ∧
      A.toCircleNet.HasSplitProperty ∧ A.toCircleNet.HasSpatialSplit := by
  obtain ⟨A, hA, -, hvac, -, -, hh, -⟩ := exists_conformalNet_majorana hc hj
  exact ⟨A, hA, hvac, hh, fun I ↦ hA I ▸ exists_not_commute_evenAlgebra_majoranaSpace hc hj I,
    A.hasSplitProperty_of_heat hvac hh, A.hasSpatialSplit_of_heat hvac hh⟩

/-- There is a local Möbius-covariant net with a unique vacuum, trace-class heat and arc algebras
that are not commutative. It has the split property and is spatially split.
`module: split-from-heat-example.existence` -/
theorem exists_split_not_commute : ∃ (H : Type) (_ : NormedAddCommGroup H)
    (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (A : LocalMobiusNet H), A.HasUniqueVacuum ∧
      HasTraceClassRotationHeat A.U ∧
      (∀ I : ProperArc, ∃ a ∈ A.algebras I, ∃ b ∈ A.algebras I, ¬ Commute a b) ∧
      A.toCircleNet.HasSplitProperty ∧ A.toCircleNet.HasSpatialSplit := by
  obtain ⟨F, _, _, _, c, Ω, hc⟩ := exists_isFockRep (lp (fun _ : ℕ ↦ ℂ) 2)
  obtain ⟨H, _, _, _, j, hj⟩ := hc.exists_isEvenPart
  obtain ⟨A, -, h⟩ := exists_split_majorana hc hj
  exact ⟨H, _, _, _, A, h⟩

end CftAnyons
