/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.HilbertTensor
public import CftAnyons.Defs.MajoranaMultipletSpace
public import CftAnyons.Defs.MobiusCover
public import CftAnyons.Defs.MobiusSector
public import CftAnyons.Defs.RamondAction
public import CftAnyons.Defs.RamondFrame
public import CftAnyons.Defs.RatioBank
public import CftAnyons.Results.Fermion.FockRepresentationExists
public import CftAnyons.Results.Fermion.FockRepresentationRules
public import CftAnyons.Results.Fermion.FockRotationBasis
public import CftAnyons.Results.Fermion.GradedTensorFock
public import CftAnyons.Results.Fermion.ShaleStinespring
public import CftAnyons.Results.Nets.CoverWeightBasis
public import CftAnyons.Results.Nets.MajoranaMultiplet
public import CftAnyons.Results.Nets.RamondFrameRules
public import CftAnyons.Results.Nets.RamondMobiusRepresentation
public import CftAnyons.Results.Nets.RamondTensorPower

/-!
# The covering group acts on several periodic fermions with lowest weight n/16

Skeleton: the statements of `ramond-multiplet-representation` with `sorry`, on a branch only.
-/

@[expose] public section

open ContinuousLinearMap

universe u v w

namespace CftAnyons

open mobiusCover

/-- `ramond-multiplet-representation.exists`. -/
theorem IsRamondFrame.exists_representation {ι : Type} [Fintype ι]
    {h F : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [CompleteSpace h] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {B : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →L[ℝ] h} (hB : IsRamondFrame B)
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω) :
    ∃ V : mobiusCover →* unitary (F →L[ℂ] F),
      (∀ ξ : F, Continuous fun g ↦ (V g : F →L[ℂ] F) ξ) ∧
      (∀ (g : mobiusCover) (r : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℂ) 2), IsRamondAction g r →
        ∀ y y' : PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2, (∀ i, (y i 0).im = 0) → (∀ i, y' i = r (y i)) →
          (V g : F →L[ℂ] F) * c (B y) = c (B y') * (V g : F →L[ℂ] F)) ∧
      (∀ P : F →L[ℂ] F, P Ω = Ω → (∀ f, P * c f = -(c f * P)) → ∀ g, Commute P (V g : F →L[ℂ] F)) ∧
      HasTraceClassHeat V ∧ HasConformalWeight V (Fintype.card ι / 16) ∧
      ∀ x : ℝ, (V (rot x) : F →L[ℂ] F) Ω =
        Complex.exp (2 * Real.pi * (Fintype.card ι / 16) * x * Complex.I) • Ω := by
  sorry

end CftAnyons
