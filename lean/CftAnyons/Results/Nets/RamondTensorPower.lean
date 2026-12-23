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
public import CftAnyons.Defs.RamondAction
public import CftAnyons.Defs.RatioBank
public import CftAnyons.Results.Fermion.FockRepresentationExists
public import CftAnyons.Results.Fermion.FockRepresentationRules
public import CftAnyons.Results.Fermion.FockRotationBasis
public import CftAnyons.Results.Fermion.GradedTensorFock
public import CftAnyons.Results.Nets.RamondMobiusRepresentation

/-!
# The covering group acts on the Fock space of several copies of the periodic one-particle space

Skeleton: the statements of `ramond-tensor-power` with `sorry`, on a branch only.
-/

@[expose] public section

open ContinuousLinearMap

universe u v w

namespace CftAnyons

open mobiusCover

/-- `ramond-tensor-power.exists`. -/
theorem IsFockRep.exists_ramond_representation_multiplet {ι : Type} [Fintype ι]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {c : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω) :
    ∃ V : mobiusCover →* unitary (F →L[ℂ] F),
      (∀ ξ : F, Continuous fun g ↦ (V g : F →L[ℂ] F) ξ) ∧
      (∀ (g : mobiusCover) (r : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℂ) 2), IsRamondAction g r →
        ∀ y y' : PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2, (∀ i, y' i = r (y i)) → (V g : F →L[ℂ] F) * c y = c y' * (V g : F →L[ℂ] F)) ∧
      (∀ P : F →L[ℂ] F, P Ω = Ω → (∀ y, P * c y = -(c y * P)) → ∀ g, Commute P (V g : F →L[ℂ] F)) ∧
      ∀ x : ℝ, (V (rot x) : F →L[ℂ] F) Ω =
        Complex.exp (2 * Real.pi * (Fintype.card ι / 16) * x * Complex.I) • Ω := by
  sorry

end CftAnyons
