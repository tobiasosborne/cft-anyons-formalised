/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CellArc
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.MajoranaMultipletSpace
public import CftAnyons.Defs.MajoranaSpace
public import CftAnyons.Defs.ProperArc
public import CftAnyons.Defs.RamondFrame
public import CftAnyons.Defs.RamondVector
public import CftAnyons.Defs.UltralocalNet
public import CftAnyons.Results.Fermion.FockRepresentationRules
public import CftAnyons.Results.Nets.RamondFrameRules
public import CftAnyons.Results.Nets.RamondOneParticle

/-!
# Operators that commute with the parity and with the pairs of periodic fields of all arcs

Skeleton: the statements of `ramond-multiplet-irreducible` with `sorry`, on a branch only.
-/

@[expose] public section

open ContinuousLinearMap

universe u v w

namespace CftAnyons

/-- `ramond-multiplet-irreducible.pairs`. -/
theorem IsRamondFrame.commute_pairs {ι : Type} [Fintype ι]
    {h F : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [Nonempty ι]
    {B : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →L[ℝ] h} (hB : IsRamondFrame B)
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω) {T : F →L[ℂ] F}
    (hT : ∀ (I : ProperArc) (a : ℝ), circleTurnPoint a ∉ (I : Set (OnePoint ℝ)) →
      ∀ x ∈ majoranaMultipletSpace ι I, ∀ x' ∈ majoranaMultipletSpace ι I, ∀ y y' : PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2,
        (∀ i, IsRamondCut a (x i) (y i)) → (∀ i, IsRamondCut a (x' i) (y' i)) → Commute T (c (B y) * c (B y')))
    {y y' : PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2} (hy : ∀ i, (y i 0).im = 0) (hy' : ∀ i, (y' i 0).im = 0) :
    Commute T (c (B y) * c (B y')) := by
  sorry

/-- `ramond-multiplet-irreducible.commutant`. -/
theorem IsRamondFrame.eq_smul_add_smul {ι : Type} [Fintype ι]
    {h F : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [Nonempty ι]
    {B : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →L[ℝ] h} (hB : IsRamondFrame B)
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω) {P : F →L[ℂ] F}
    (hP : P Ω = Ω) (hPc : ∀ f, P * c f = -(c f * P)) {T : F →L[ℂ] F} (hTP : Commute P T)
    (hT : ∀ (I : ProperArc) (a : ℝ), circleTurnPoint a ∉ (I : Set (OnePoint ℝ)) →
      ∀ x ∈ majoranaMultipletSpace ι I, ∀ x' ∈ majoranaMultipletSpace ι I, ∀ y y' : PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2,
        (∀ i, IsRamondCut a (x i) (y i)) → (∀ i, IsRamondCut a (x' i) (y' i)) → Commute T (c (B y) * c (B y'))) :
    ∃ z w : ℂ, T = z • 1 + w • P := by
  sorry

end CftAnyons
