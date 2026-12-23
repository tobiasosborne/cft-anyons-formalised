/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinWords
public import CftAnyons.Defs.CellArc
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The critical Ising spin chain

A ring of `n` spins `1/2`. The letter `0` of a word is the spin up. The Hamiltonian is that of the
transverse field Ising chain with periodic boundary condition at the critical coupling,
`-1/2 * ∑ j, (X j * X (j + 1) + Z j)`. The product of all `Z j` commutes with it.

The operators `chainMajorana n x`, `x < 2 n`, are the Jordan–Wigner operators of the chain. They are
a tool: they are not local, and no statement on the chain needs them.
-/

@[expose] public section

open ContinuousLinearMap

namespace CftAnyons

variable (n : ℕ) [NeZero n]

/-- The first Pauli operator `X j` at the site `j`: it exchanges up and down there.
`db: pauli-x` -/
noncomputable def pauliX (j : ZMod n) : SpinWords n 2 →L[ℂ] SpinWords n 2 :=
  LinearMap.toContinuousLinearMap ((EuclideanSpace.basisFun (ZMod n → Fin 2) ℂ).toBasis.constr ℂ
    fun w ↦ EuclideanSpace.single (Function.update w j (1 - w j)) 1)

/-- The product of the operators `Z i` of the sites `i = 0, …, m - 1`. It multiplies a word by `-1`
for every spin down at these sites. For `m = n` it is the spin flip symmetry of the chain.
`db: spin-string` -/
noncomputable def spinString (m : ℕ) : SpinWords n 2 →L[ℂ] SpinWords n 2 :=
  LinearMap.toContinuousLinearMap ((EuclideanSpace.basisFun (ZMod n → Fin 2) ℂ).toBasis.constr ℂ
    fun w ↦ ((-1 : ℂ) ^ ∑ i : ZMod n, if i.val < m then (w i : ℕ) else 0) •
      EuclideanSpace.single w 1)

/-- The operator `Z j` with the eigenvalue `1` if the spin at the site `j` is up and `-1` if it is
down. `db: pauli-z` -/
noncomputable def pauliZ (j : ZMod n) : SpinWords n 2 →L[ℂ] SpinWords n 2 :=
  LinearMap.toContinuousLinearMap ((EuclideanSpace.basisFun (ZMod n → Fin 2) ℂ).toBasis.constr ℂ
    fun w ↦ ((-1 : ℂ) ^ (w j : ℕ)) • EuclideanSpace.single w 1)

/-- The Hamiltonian `-1/2 * ∑ j, (X j * X (j + 1) + Z j)` of the critical Ising chain with `n` spins
and periodic boundary condition. `db: ising-chain-hamiltonian` -/
noncomputable def isingChainHamiltonian : SpinWords n 2 →L[ℂ] SpinWords n 2 :=
  -(2⁻¹ : ℂ) • ∑ j : ZMod n, (pauliX n j * pauliX n (j + 1) + pauliZ n j)

/-- The rescaled Hamiltonian `n / (2 π) * (H + 1 / sin (π / (2 n)))` of the critical Ising chain.
The one scalar that is subtracted from `H` is its lowest energy. `db: ising-chain-generator` -/
noncomputable def isingChainGenerator : SpinWords n 2 →L[ℂ] SpinWords n 2 :=
  (n / (2 * Real.pi) : ℂ) •
    (isingChainHamiltonian n + ((1 / Real.sin (Real.pi / (2 * n)) : ℝ) : ℂ) • 1)

/-- The Jordan–Wigner operators of the chain: `Z 0 ⋯ Z (j - 1) X j` for `x = 2 j`, and
`-i Z 0 ⋯ Z (j - 1) X j Z j` for `x = 2 j + 1`. Meant for `x < 2 n`. `db: chain-majorana` -/
noncomputable def chainMajorana (x : ℕ) : SpinWords n 2 →L[ℂ] SpinWords n 2 :=
  if Even x then spinString n (x / 2) * pauliX n (x / 2 : ℕ)
  else -Complex.I • (spinString n (x / 2) * pauliX n (x / 2 : ℕ) * pauliZ n (x / 2 : ℕ))

/-- The operators of the chain that are localised at the sites `j` whose point `j / n` of the
circle, in turns, lies in `S`, and that commute with the spin flip symmetry: the algebra generated
by the `Z j` and the `X i * X j` of these sites. `db: ising-even-algebra` -/
noncomputable def isingEvenAlgebra (S : Set (OnePoint ℝ)) :
    StarSubalgebra ℂ (SpinWords n 2 →L[ℂ] SpinWords n 2) :=
  StarAlgebra.adjoin ℂ {A | ∃ i j : ZMod n, circleTurnPoint (i.val / n) ∈ S ∧
    circleTurnPoint (j.val / n) ∈ S ∧ (A = pauliZ n j ∨ A = pauliX n i * pauliX n j)}

end CftAnyons
