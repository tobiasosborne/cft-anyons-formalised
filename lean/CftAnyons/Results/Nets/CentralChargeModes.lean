/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CentralCharge

/-!
# The operators of the infinitesimal action of the diffeomorphisms

Module `central-charge-modes`. Let `U` extend the Möbius representation of a net to the
diffeomorphisms and let the operators `L n` with the Virasoro relations give the derivatives of
`U`. The definition of the central charge says nothing else on the `L n`. It follows that `L n` is
adjoint to `L (-n)`, that `L 0` is the energy of the rotations, that `L n` lowers the energy by `n`, that the
vacuum is annihilated for `n ≥ -1`, and that `L (-1)`, `L 0`, `L 1` depend on the net alone.
-/

public section

namespace CftAnyons.LocalMobiusNet

attribute [local instance] LieRing.ofAssociativeRing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : LocalMobiusNet H} {U U' : circleDiffeoGroup → unitary (H →L[ℂ] H)}
  {L L' : ℤ → Module.End ℂ A.finiteEnergySpace} {z z' : ℂ}

/-- The operators `L n` and `L (-n)` are adjoint. `module: central-charge-modes.adjoint` -/
theorem IsInfinitesimalAction.inner_left (hL : A.IsInfinitesimalAction U L) (n : ℤ)
    (v w : A.finiteEnergySpace) : inner ℂ (L n v) w = inner ℂ v (L (-n) w) := by
  sorry

/-- The Möbius part of the action depends on the net alone.
`module: central-charge-modes.mobius` -/
theorem IsInfinitesimalAction.eq_of_mobius (hU : A.IsDiffeomorphismExtension U)
    (hU' : A.IsDiffeomorphismExtension U') (hV : IsVirasoro ℂ L (z • (1 : Module.End ℂ _)))
    (hV' : IsVirasoro ℂ L' (z' • (1 : Module.End ℂ _))) (hL : A.IsInfinitesimalAction U L)
    (hL' : A.IsInfinitesimalAction U' L') : ∀ i ∈ ({-1, 0, 1} : Set ℤ), L i = L' i := by
  sorry

/-- The operator `L 0` is the energy of the rotations. `module: central-charge-modes.energy` -/
theorem IsInfinitesimalAction.zero_apply (hU : A.IsDiffeomorphismExtension U)
    (hV : IsVirasoro ℂ L (z • (1 : Module.End ℂ _))) (hL : A.IsInfinitesimalAction U L) {n : ℤ}
    {v : A.finiteEnergySpace} (hv : (v : H) ∈ rotationWeightSpace A.U n) :
    L 0 v = (n : ℂ) • v := by
  sorry

/-- The operator `L m` lowers the energy by `m`. `module: central-charge-modes.energy` -/
theorem IsInfinitesimalAction.apply_mem (hU : A.IsDiffeomorphismExtension U)
    (hV : IsVirasoro ℂ L (z • (1 : Module.End ℂ _))) (hL : A.IsInfinitesimalAction U L) (m : ℤ)
    {n : ℤ} {v : A.finiteEnergySpace} (hv : (v : H) ∈ rotationWeightSpace A.U n) :
    (L m v : H) ∈ rotationWeightSpace A.U (n - m) := by
  sorry

/-- The vacuum has finite energy and is mapped to zero by `L n` for `n ≥ -1`.
`module: central-charge-modes.vacuum` -/
theorem IsInfinitesimalAction.vacuum (hU : A.IsDiffeomorphismExtension U)
    (hV : IsVirasoro ℂ L (z • (1 : Module.End ℂ _))) (hL : A.IsInfinitesimalAction U L) :
    ∃ h : A.vacuum ∈ A.finiteEnergySpace, ∀ n : ℤ, -1 ≤ n → L n ⟨A.vacuum, h⟩ = 0 := by
  sorry

end CftAnyons.LocalMobiusNet
