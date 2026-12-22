/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinWords
public import CftAnyons.Defs.PunctureProjection
public import CftAnyons.Defs.RingRotation
public import CftAnyons.Defs.SectorHamiltonian

/-! # One Hamiltonian on the sites of the ring for all punctures

PLACEHOLDER: only statements of `sector-site-form`, copied from its interface. -/

@[expose] public section

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Center MonoidalCategory ExactPairing CftAnyons ContinuousLinearMap

/-- Placeholder. `module: sector-site-form.exists` -/
theorem CategoryTheory.Center.exists_isSectorSiteHamiltonian {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {Q : Type*} [Fintype Q] {T : TrialObjects C Q} {n R : ℕ}
    (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {m d M l : ℕ} [NeZero n]
    [NeZero M] (hR : 0 < R) (h : 2 ≤ n * R) (h3 : 3 ≤ n * R) (hm : 0 < m) (e : n * R * m = M)
    (h2 : 2 * m + l = M) (v : ∀ a : SectorLetter Q n R (Fin d), T.obj a.1 ⟶ tensorPow Y m) (p : Q → ℂ)
    {K : Q → SpinWords n d →L[ℂ] SpinWords n d} (hK : ∀ q, IsSelfAdjoint (K q)) :
    ∃ S, IsSectorSiteHamiltonian Y Y' hR h e v p K S ∧ IsSelfAdjoint S ∧
      ∃ x : Fin (n * R) → StageAlgebra C Y M, S = ∑ j, x j ∧
        ∀ j, IsSelfAdjoint (x j) ∧ x j ∈ stageArc Y Y' h2 ((j.val * m : ℕ) : ZMod M) := by
  sorry

/-- Placeholder. `module: sector-site-form.period` -/
theorem CategoryTheory.Center.IsSectorSiteHamiltonian.period {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {Q : Type*} [Fintype Q] {T : TrialObjects C Q} {n R : ℕ}
    {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y'] {m d M : ℕ} [NeZero n]
    {hR : 0 < R} {h : 2 ≤ n * R} {e : n * R * m = M}
    {v : ∀ a : SectorLetter Q n R (Fin d), T.obj a.1 ⟶ tensorPow Y m} {p : Q → ℂ}
    {K : Q → SpinWords n d →L[ℂ] SpinWords n d} {S : StageAlgebra C Y M}
    (hS : IsSectorSiteHamiltonian Y Y' hR h e v p K S) {Sh : SpinWords n d →L[ℂ] SpinWords n d}
    (hSh : IsBinShift (spinWordBasis n d) Sh) (hK : ∀ q, Sh ∘L K q = K q ∘L Sh) (P : Puncture C) :
    Commute (ringOp P.dual (ringRotation P.obj.obj Y Y' M).toLinearMap ^ (R * m))
      (stagePunctureProjection P Y M S) := by
  sorry
