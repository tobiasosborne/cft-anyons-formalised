/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.SectorModel

/-! # PLACEHOLDER of the module `sector-site-code`: statements copied from its interface, without proofs -/

@[expose] public section

noncomputable section

universe v u

set_option linter.style.longLine false

open CategoryTheory MonoidalCategory ExactPairing CftAnyons CftAnyons.UnitChart
open ContinuousLinearMap Filter Topology
open NormedSpace (exp)
open scoped InnerProductSpace

namespace CategoryTheory.Center

/-- PLACEHOLDER. `module: sector-site-code.comparison` -/
theorem chargedSiteCode_idleLetters {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {ι : Type*} {ζ : ι → Puncture C} (P : SectorProbe ζ) (spin : ι → ℝ) {Y : C} {n R m d : ℕ} [NeZero n]
    (hR : 0 < R) (v : ∀ a : SectorLetter ι n R (Fin d), P.trials.obj a.1 ⟶ tensorPow Y m) (s : ι) :
    chargedSiteCode ζ spin (R := R) (idleLetters P v) s =
      siteRegroup (ζ s).obj.obj (ζ s).dual Y m (n * R) (Nat.mul_assoc _ _ _) ∘L
        sectorComparison (T := P.trials) (ζ s).obj.obj (ζ s).dual (tensorPow Y m) v hR
          (fun r ↦ markPhase (spin r) (n * R)) s (ζ s).unitVector := by
  sorry

end CategoryTheory.Center
