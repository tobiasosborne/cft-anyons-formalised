/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FiniteSpinTower
public import CftAnyons.Results.Nets.AlphabetChart
public import CftAnyons.Results.Nets.CovariantPolarCode
public import CftAnyons.Results.Nets.CutoffBands
public import CftAnyons.Results.Nets.FiniteCircuitApproximation
public import CftAnyons.Results.Nets.FiniteCodeComparison
public import CftAnyons.Results.Nets.FullOutputLifts
public import CftAnyons.Results.Nets.SpinEnergy
public import CftAnyons.Results.Nets.UniformSubspaceCutoff
public import CftAnyons.Results.Nets.FiniteSpinTowerExists.Alphabets
public import CftAnyons.Results.Nets.FiniteSpinTowerExists.Encodings
public import CftAnyons.Results.Nets.FiniteSpinTowerExists.Tower

/-! # Finite spin towers from cyclic vector codes

The construction is in the parts of this module. There it leaves room for the finite spins of
further representations on the same tower. -/

@[expose] public section

open scoped InnerProduct
open ContinuousLinearMap

namespace CftAnyons

/-- Construct a finite spin tower with the bin counts and circuit bounds of the code.
`module: finite-spin-tower-exists.exists` -/
theorem exists_finiteSpinTower {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : CircleNet H) (R : ℝ → unitary (H →L[ℂ] H)) (X : H →L[ℂ] H)
    (hX : NetDynamics A.vacuum R X) (C : CyclicVectorCode A R) :
    ∃ F : FiniteSpinTower A R X, F.n = C.n ∧ F.depth = C.depth ∧ F.width = C.width ∧
      (∀ k x, (R x : H →L[ℂ] H) ∘L F.P k = F.P k ∘L (R x : H →L[ℂ] H)) ∧
      (∀ k, X ∘L F.P k = F.P k ∘L X) ∧ ∀ k, ((F.n k : ℝ)) ^ 2 ≤ F.c k := by
  obtain ⟨ε, hε, hε1, hεs⟩ := exists_summable_errors
  obtain ⟨F, _, _, ⟨hn, hdepth, hwidth⟩, ⟨_, hc⟩, ⟨hR, hXP⟩, _⟩ :=
    exists_finiteSpinTower_of_eventually hX C hε hε1 hεs (fun _ _ ↦ True)
      (fun _ _ _ _ ↦ .of_forall fun _ ↦ trivial) (a := 0) (fun _ ↦ le_rfl)
  exact ⟨F, hn, hdepth, hwidth, hR, hXP, hc⟩

/-- The type of finite spin towers is inhabited when a cyclic vector code is given.
`module: finite-spin-tower-exists.nonempty` -/
theorem nonempty_finiteSpinTower {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : CircleNet H) (R : ℝ → unitary (H →L[ℂ] H)) (X : H →L[ℂ] H)
    (hX : NetDynamics A.vacuum R X) (C : CyclicVectorCode A R) :
    Nonempty (FiniteSpinTower A R X) := by
  obtain ⟨F, _⟩ := exists_finiteSpinTower A R X hX C
  exact ⟨F⟩

end CftAnyons
