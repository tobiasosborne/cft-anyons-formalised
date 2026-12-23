/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MajoranaSpace
public import CftAnyons.ForMathlib.ClosedSubmodulePiLp

/-!
# The localised one-particle vectors of several real fermions

The one-particle space of the real fermions indexed by a finite set `ι` is the Hilbert direct sum of
copies of `ℓ²(ℕ)`. A vector is localised in a set of points of the circle if all its components are.
-/

@[expose] public section

namespace CftAnyons

/-- The one-particle vectors of the real fermions indexed by `ι` that are localised in the set `S`
of points of the circle. `db: majorana-multiplet-space` -/
noncomputable def majoranaMultipletSpace (ι : Type*) [Fintype ι] (S : Set (OnePoint ℝ)) :
    ClosedSubmodule ℝ (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) :=
  (majoranaSpace S).piLp ι

/-- A vector is localised in `S` if and only if its components are.
`db: majorana-multiplet-space` -/
theorem mem_majoranaMultipletSpace {ι : Type*} [Fintype ι] {S : Set (OnePoint ℝ)}
    {x : PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2} :
    x ∈ majoranaMultipletSpace ι S ↔ ∀ i, x i ∈ majoranaSpace S :=
  Iff.rfl

end CftAnyons
