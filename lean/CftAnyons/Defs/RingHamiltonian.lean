/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ArcOperator
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The Hamiltonian of the punctured ring

A self-adjoint bond operator `B` on `k` neighbouring cells gives a Hamiltonian on the ring with `M`
cells round the puncture `z`, the sum of its `M` rotated copies. The energy is counted from the
least eigenvalue of the ring without a puncture, where `z` is the unit of the centre. The generator
of the heat is the Hamiltonian in units of the velocity `v`.

## Main definitions

* `CategoryTheory.Center.ringHamiltonian`: the sum `H` of the operators `B_[j]` over `0 ≤ j < M`.
* `CategoryTheory.Center.vacuumEnergy`: the least real eigenvalue `E` of `H` for the unit object.
* `CategoryTheory.Center.ringGenerator`: the operator `D = M / (2π v) (H - E)`.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Center

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] [DaggerCategory C] [DaggerMonoidal C] [Linear ℂ C] [MonoidalLinear ℂ C]

/-- The Hamiltonian `∑ B_[j]` over `0 ≤ j < M` of the ring with `M` cells round the puncture `z`.
`db: ring-hamiltonian` -/
noncomputable def ringHamiltonian (z : Center C) (Y Y' : C) [ExactPairing Y Y'] {k n M : ℕ}
    (h : k + n = M) (B : tensorPow Y k ⟶ tensorPow Y k) :
    (z.1 ⟶ tensorPow Y M) →ₗ[ℂ] (z.1 ⟶ tensorPow Y M) :=
  ∑ j ∈ Finset.range M, arcOp z Y Y' h j B

/-- The least real eigenvalue of the Hamiltonian for the unit object of the centre, and `0` if there
is no real eigenvalue. `db: vacuum-energy` -/
noncomputable def vacuumEnergy (Y Y' : C) [ExactPairing Y Y'] {k n M : ℕ} (h : k + n = M)
    (B : tensorPow Y k ⟶ tensorPow Y k) : ℝ :=
  sInf {E : ℝ | Module.End.HasEigenvalue (ringHamiltonian (𝟙_ (Center C)) Y Y' h B) (E : ℂ)}

/-- The generator `M / (2π v) (H - E)` of the heat on the ring round the puncture `z`, with the
vacuum energy `E`. It is `0` for `v = 0`. `db: ring-generator` -/
noncomputable def ringGenerator (z : Center C) (Y Y' : C) [ExactPairing Y Y'] {k n M : ℕ}
    (h : k + n = M) (B : tensorPow Y k ⟶ tensorPow Y k) (v : ℝ) :
    (z.1 ⟶ tensorPow Y M) →ₗ[ℂ] (z.1 ⟶ tensorPow Y M) :=
  (M / (2 * Real.pi * v) : ℂ) •
    (ringHamiltonian z Y Y' h B - (vacuumEnergy Y Y' h B : ℂ) • LinearMap.id)

end CategoryTheory.Center
