/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockGate
public import CftAnyons.Defs.InverseTwist
public import CftAnyons.Defs.ObjectWord
public import CftAnyons.Defs.SectorHamiltonian
public import CftAnyons.Defs.SparsePrefixSpace
public import CftAnyons.Defs.TrialTest

/-!
# PLACEHOLDER for module `sector-word-limit`

Only the output `band`, without proof. The real file replaces this one.
-/

public section

universe v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons CftAnyons.UnitChart
open ContinuousLinearMap
open scoped DaggerCategory InnerProductSpace

namespace CategoryTheory.Center

/-- PLACEHOLDER, not proved here. `module: sector-word-limit.band` -/
theorem exists_sectorHamiltonian_band
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {Q : Type*} [Fintype Q] (T : TrialObjects C Q) (c' : Q → C)
      [∀ q, ExactPairing (T.probe q) (c' q)] [∀ q, IsStandard (T.probe q) (c' q)]
      (X X' : C) [ExactPairing X X'] [IsStandard X X'] {n R d : ℕ} [NeZero n] [NeZero d]
      (_ : 2 ≤ n) (hR : 2 ≤ R) (h : 2 ≤ n * R) (_ : N₀ ≤ n * R) (_ : d ^ n ≤ n * R)
      (v : ∀ a : SectorLetter Q n R (Fin d), T.obj a.1 ⟶ X) (_ : IsObjectCopies v)
      (p : Q → ℂ) (_ : ∀ q, ‖p q‖ = 1) (K : Q → SpinWords n d →L[ℂ] SpinWords n d)
      (_ : ∀ q, IsSelfAdjoint (K q)) (_ : ∀ q, ‖K q‖ < (n * R : ℕ))
      (z : Center C) (_ : z.2.IsUnitary) (a' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
      (_ : T.HasGap z a' c' σ) (q₀ : Q) (f₀ : z.1 ⟶ T.mark q₀) (_ : T.Selects z a' c' q₀ f₀)
      (_ : p q₀ ^ (n * R) • 𝟙 z.1 = inverseTwist z a'),
      let B := programOnData (show 0 < R by omega) (K q₀)
      let H := sectorHamiltonian z a' X X' v h p (fun q ↦ programOnData (by omega) (K q))
      let E := sparsePrefixSpace n R (Fin d) (n * R)
      haveI : CompleteSpace E := FiniteDimensional.completeSpace ℂ _
      ∃ W : E →ₗᵢ[ℂ] RingSpace z a' X (n * R),
        (∀ x, H (W x) ∈ LinearMap.range W.toLinearMap) ∧
        ‖W.toContinuousLinearMap ∘L E.orthogonalProjectionOnto ∘L sparseInsert n R d ⟨0, by omega⟩ -
          sectorComparison z a' X v (by omega) p q₀ f₀‖ ≤ ε ∧
        (∀ x y : E, ‖⟪W x, H (W y)⟫_ℂ -
          ⟪(x : EuclideanSpace ℂ (Fin (n * R) → Option (Fin d))), B y⟫_ℂ‖ ≤ ε * ‖x‖ * ‖y‖) ∧
        ∀ x ∈ (LinearMap.range W.toLinearMap)ᗮ,
          ((n * R : ℕ) : ℝ) ^ 36 / 4 * ‖x‖ ^ 2 ≤ (⟪x, H x⟫_ℂ).re := by
  sorry

end CategoryTheory.Center
