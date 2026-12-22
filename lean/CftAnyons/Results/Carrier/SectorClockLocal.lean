/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.SectorHamiltonian
public import CftAnyons.Results.Carrier.SectorClockLocal.Terms

/-!
# The ring Hamiltonian with charged letters at every puncture

Module `sector-clock-local`. The one-cell and the two-cell term of the ring Hamiltonian with charged
letters are self-adjoint.

## Main results

* `CategoryTheory.Center.sectorTerms_selfAdjoint`: the two terms are self-adjoint.
-/

@[expose] public section

universe v u

open scoped CategoryTheory.DaggerCategory InnerProductSpace
open CftAnyons CftAnyons.UnitChart

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing

/-- The one-cell term at every cell and the two-cell term of the ring Hamiltonian with charged
letters are self-adjoint, for arbitrary letters and phases and self-adjoint energies.
`module: sector-clock-local.terms` -/
theorem sectorTerms_selfAdjoint {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {Q : Type*} [Fintype Q] {T : TrialObjects C Q} {X : C} {n R : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] (v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X) (h : 2 ≤ n * R)
    (p : Q → ℂ) {K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)} (hK : ∀ q, IsSelfAdjoint (K q))
    (t : Fin (n * R)) :
    (sectorCellTerm v h K t)† = sectorCellTerm v h K t ∧
      (sectorBondTerm v p)† = sectorBondTerm v p :=
  ⟨dagger_sectorCellTerm v h hK t, dagger_sectorBondTerm v p⟩

end CategoryTheory.Center
