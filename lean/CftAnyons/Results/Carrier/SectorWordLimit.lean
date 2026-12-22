/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.InverseTwist
public import CftAnyons.Defs.ObjectWord
public import CftAnyons.Defs.SectorHamiltonian
public import CftAnyons.Defs.TraceNorm
public import CftAnyons.Defs.TrialTest
public import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! # PLACEHOLDER of the module `sector-word-limit`: statements copied from its interface, without proofs -/

@[expose] public section

noncomputable section

universe v u

set_option linter.style.longLine false

open CategoryTheory MonoidalCategory ExactPairing CftAnyons CftAnyons.UnitChart
open ContinuousLinearMap Filter Topology
open NormedSpace (exp)
open scoped InnerProductSpace

namespace CategoryTheory.Center

/-- PLACEHOLDER. `module: sector-word-limit.heat` -/
theorem exists_traceNorm_exp_sectorHamiltonian_sub_le {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {σ t c₀ Mtr ε : ℝ} (hσ : 0 < σ) (ht : 0 < t) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {Q : Type*} [Fintype Q] (T : TrialObjects C Q) (c' : Q → C)
      [∀ q, ExactPairing (T.probe q) (c' q)] [∀ q, IsStandard (T.probe q) (c' q)]
      (X X' : C) [ExactPairing X X'] [IsStandard X X'] {n R d : ℕ} [NeZero n] [NeZero d]
      (_ : 2 ≤ n) (hR : 2 ≤ R) (h : 2 ≤ n * R) (_ : N₀ ≤ n * R) (_ : d ^ n ≤ n * R)
      (v : ∀ a : SectorLetter Q n R (Fin d), T.obj a.1 ⟶ X) (_ : IsObjectCopies v)
      (p : Q → ℂ) (_ : ∀ q, ‖p q‖ = 1) (K : Q → SpinWords n d →L[ℂ] SpinWords n d)
      (_ : ∀ q, IsSelfAdjoint (K q)) (_ : ∀ q, ‖K q‖ < (n * R : ℕ))
      (z : Center C) (_ : z.2.IsUnitary) (a' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
      (_ : T.HasGap z a' c' σ) (q₀ : Q) (f₀ : z.1 ⟶ T.mark q₀) (_ : T.Selects z a' c' q₀ f₀)
      (_ : p q₀ ^ (n * R) • 𝟙 z.1 = inverseTwist z a')
      (_ : Real.log (Module.finrank ℂ (RingSpace z a' X (n * R))) ≤ ((n * R : ℕ) : ℝ) ^ 2)
      (_ : -c₀ • 1 ≤ K q₀)
      (_ : (LinearMap.trace ℂ (SpinWords n d)
        (NormedSpace.exp (-(t / 2) • K q₀) : SpinWords n d →L[ℂ] SpinWords n d)).re ≤ Mtr),
      let H := sectorHamiltonian z a' X X' v h p (fun q ↦ programOnData (by omega) (K q))
      let D := sectorComparison z a' X v (by omega) p q₀ f₀
      traceNorm (NormedSpace.exp (-t • H) - D ∘L NormedSpace.exp (-t • K q₀) ∘L adjoint D) ≤ ε := by
  sorry

end CategoryTheory.Center

namespace CategoryTheory.Center

/-- PLACEHOLDER. `module: sector-word-limit.evolution` -/
theorem exists_norm_exp_sectorHamiltonian_comp_sub_le {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {σ T₀ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {Q : Type*} [Fintype Q] (T : TrialObjects C Q) (c' : Q → C)
      [∀ q, ExactPairing (T.probe q) (c' q)] [∀ q, IsStandard (T.probe q) (c' q)]
      (X X' : C) [ExactPairing X X'] [IsStandard X X'] {n R d : ℕ} [NeZero n] [NeZero d]
      (_ : 2 ≤ n) (hR : 2 ≤ R) (h : 2 ≤ n * R) (_ : N₀ ≤ n * R) (_ : d ^ n ≤ n * R)
      (v : ∀ a : SectorLetter Q n R (Fin d), T.obj a.1 ⟶ X) (_ : IsObjectCopies v)
      (p : Q → ℂ) (_ : ∀ q, ‖p q‖ = 1) (K : Q → SpinWords n d →L[ℂ] SpinWords n d)
      (_ : ∀ q, IsSelfAdjoint (K q)) (_ : ∀ q, ‖K q‖ < (n * R : ℕ))
      (z : Center C) (_ : z.2.IsUnitary) (a' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
      (_ : T.HasGap z a' c' σ) (q₀ : Q) (f₀ : z.1 ⟶ T.mark q₀) (_ : T.Selects z a' c' q₀ f₀)
      (_ : p q₀ ^ (n * R) • 𝟙 z.1 = inverseTwist z a') (t : ℝ) (_ : |t| ≤ T₀),
      let H := sectorHamiltonian z a' X X' v h p (fun q ↦ programOnData (by omega) (K q))
      let D := sectorComparison z a' X v (by omega) p q₀ f₀
      ‖NormedSpace.exp (((t : ℂ) * Complex.I) • H) ∘L D -
        D ∘L NormedSpace.exp (((t : ℂ) * Complex.I) • K q₀)‖ ≤ ε := by
  sorry

end CategoryTheory.Center
