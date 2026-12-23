/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CellArc
public import CftAnyons.Defs.MajoranaMultipletSpace
public import CftAnyons.Defs.MajoranaSpace
public import CftAnyons.Defs.ProperArc
public import CftAnyons.Defs.RamondFrame
public import CftAnyons.Defs.RamondVector
public import CftAnyons.Results.Nets.ArcLifts
public import CftAnyons.Results.Nets.HilbertSchmidtAbsorption
public import CftAnyons.Results.Nets.MajoranaMultiplet
public import CftAnyons.Results.Nets.MajoranaOneParticle
public import CftAnyons.Results.Nets.RamondFrameRules
public import CftAnyons.Results.Nets.RamondLocalEquivalence
public import CftAnyons.Results.Nets.RamondOneParticle
public import CftAnyons.Results.Nets.SplitRotation

/-!
# On an arc several periodic fermions are a rotation of the antiperiodic ones, close to a complex linear one

Skeleton: the statements of `ramond-multiplet-localisation` with `sorry`, on a branch only.
-/

@[expose] public section

open ContinuousLinearMap

universe u v w

namespace CftAnyons

/-- `ramond-multiplet-localisation.one_particle`. -/
theorem IsRamondFrame.exists_extension {ι : Type} [Fintype ι]
    {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [CompleteSpace h] [Nonempty ι] {B : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →L[ℝ] h} (hB : IsRamondFrame B) (I : ProperArc) {a : ℝ}
    (ha : circleTurnPoint a ∉ (I : Set (OnePoint ℝ))) :
    ∃ S : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) ≃ₗᵢ[ℝ] h,
      (∀ x ∈ majoranaMultipletSpace ι I, ∀ y : PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2, (∀ i, IsRamondCut a (x i) (y i)) → S x = B y) ∧
      ∀ (κ : Type) (e : HilbertBasis κ ℂ (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2)),
        Summable fun k ↦ ‖S (e k) + Complex.I • S (Complex.I • e k)‖ ^ 2 := by
  sorry

end CftAnyons
