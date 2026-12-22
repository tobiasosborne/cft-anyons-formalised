/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ObjectWord
public import CftAnyons.Defs.SectorHamiltonian
public import CftAnyons.Defs.TrialTest
public import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! # PLACEHOLDER of the module `sector-lower-bound`: statements copied from its interface, without proofs -/

@[expose] public section

noncomputable section

universe v u

set_option linter.style.longLine false

open CategoryTheory MonoidalCategory ExactPairing CftAnyons CftAnyons.UnitChart
open ContinuousLinearMap Filter Topology
open NormedSpace (exp)
open scoped InnerProductSpace

namespace CategoryTheory.Center

/-- PLACEHOLDER. `module: sector-lower-bound.lower` -/
theorem exists_le_sectorHamiltonian {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {σ c₀ ε : ℝ} (hσ : 0 < σ) (hc₀ : 0 ≤ c₀) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {Q : Type*} [Fintype Q] (T : TrialObjects C Q) (c' : Q → C)
      [∀ q, ExactPairing (T.probe q) (c' q)] [∀ q, IsStandard (T.probe q) (c' q)]
      (X X' : C) [ExactPairing X X'] [IsStandard X X'] {n R d : ℕ} [NeZero n] [NeZero d]
      (_ : 2 ≤ n) (hR : 2 ≤ R) (h : 2 ≤ n * R) (_ : N₀ ≤ n * R)
      (v : ∀ a : SectorLetter Q n R (Fin d), T.obj a.1 ⟶ X) (_ : IsObjectCopies v)
      (p : Q → ℂ) (_ : ∀ q, ‖p q‖ = 1) (K : Q → SpinWords n d →L[ℂ] SpinWords n d)
      (_ : ∀ q, IsSelfAdjoint (K q)) (_ : ∀ q, ‖K q‖ < (n * R : ℕ)) (_ : ∀ q, -c₀ • 1 ≤ K q)
      (z : Center C) (_ : z.2.IsUnitary) (a' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
      (_ : T.HasGap z a' c' σ) (x : RingSpace z a' X (n * R)),
      -(c₀ + ε) * ‖x‖ ^ 2 ≤
        (⟪x, sectorHamiltonian z a' X X' v h p (fun q ↦ programOnData (by omega) (K q)) x⟫_ℂ).re := by
  sorry

end CategoryTheory.Center

namespace CategoryTheory.Center

/-- PLACEHOLDER. `module: sector-lower-bound.stage` -/
theorem exists_norm_exp_sectorSiteHamiltonian_le {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {σ c₀ ε : ℝ} (hσ : 0 < σ) (hc₀ : 0 ≤ c₀) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {Q : Type*} [Fintype Q] (T : TrialObjects C Q) (c' : Q → C)
      [∀ q, ExactPairing (T.probe q) (c' q)] [∀ q, IsStandard (T.probe q) (c' q)]
      (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {n R m d M : ℕ} [NeZero n] [NeZero d]
      (_ : 2 ≤ n) (hR : 0 < R) (_ : 2 ≤ R) (h : 2 ≤ n * R) (e : n * R * m = M) (_ : N₀ ≤ n * R)
      (v : ∀ a : SectorLetter Q n R (Fin d), T.obj a.1 ⟶ tensorPow Y m) (_ : IsObjectCopies v)
      (p : Q → ℂ) (_ : ∀ q, ‖p q‖ = 1) (K : Q → SpinWords n d →L[ℂ] SpinWords n d)
      (_ : ∀ q, ‖K q‖ < (n * R : ℕ)) (_ : ∀ q, -c₀ • 1 ≤ K q)
      (_ : ∀ P : Puncture C, T.HasGap P.obj.obj P.dual c' σ)
      (S : StageAlgebra C Y M) (_ : IsSelfAdjoint S) (_ : IsSectorSiteHamiltonian Y Y' hR h e v p K S)
      (t : ℝ) (_ : 0 ≤ t), ‖NormedSpace.exp ((-t : ℂ) • S)‖ ≤ Real.exp (t * (c₀ + ε)) := by
  sorry

end CategoryTheory.Center
