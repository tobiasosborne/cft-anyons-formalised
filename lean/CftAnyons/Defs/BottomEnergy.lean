/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.SpectralSubspace

/-!
# Bottom energies

The `j`-th bottom energy of a self-adjoint operator `T` on a finite-dimensional space is the least
level `c` whose spectral subspace has dimension larger than `j`, the `j`-th eigenvalue of `T` in
increasing order with multiplicity.

## Main definitions

* `CftAnyons.bottomEnergy`: the bottom energies.
-/

@[expose] public section

open Module

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The bottom energy `bottomEnergy T j`: the infimum of the levels `c` whose spectral subspace
`spectralSubspaceLE T c` has dimension larger than `j`. For a self-adjoint `T` on a
finite-dimensional space and `j < finrank ℂ H` it is the `j`-th eigenvalue of `T` in increasing
order. For `j ≥ finrank ℂ H` it is the junk value `sInf ∅ = 0`. `db: bottom-energy` -/
noncomputable def bottomEnergy (T : H →L[ℂ] H) (j : ℕ) : ℝ :=
  sInf {c | j < finrank ℂ (spectralSubspaceLE T c)}

end CftAnyons
