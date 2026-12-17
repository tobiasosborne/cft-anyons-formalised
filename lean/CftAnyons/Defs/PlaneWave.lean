/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Logic.Equiv.Fin.Rotate

/-! # Plane waves and the one-site shift of a twisted ring -/

@[expose] public section

open scoped Matrix

namespace CftAnyons

/-- The normalized plane wave of real label `j` at integer site `y`.
`db: plane-wave` -/
noncomputable def planeWave (n : ℕ) (j : ℝ) (y : ℤ) : ℂ :=
  (↑((√(n : ℝ))⁻¹) : ℂ) * Complex.exp (↑(2 * Real.pi * j * y / n) * Complex.I)

/-- The plane wave of real label `j` restricted to the sites `0, …, n - 1` of one period.
`db: plane-wave-vector` -/
noncomputable def planeWaveVec (n : ℕ) (j : ℝ) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun y ↦ planeWave n j y

/-- The coordinates of the plane wave vector. `db: plane-wave-vector` -/
@[simp] theorem planeWaveVec_apply (n : ℕ) (j : ℝ) (y : Fin n) :
    planeWaveVec n j y = planeWave n j y := rfl

/-- The shift sends each site to its cyclic successor and multiplies the last column by `γ`.
Here `-1 : Fin n` is the last site `n - 1`.
`db: twisted-shift` -/
noncomputable def twistedShift (n : ℕ) [NeZero n] (γ : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ((finRotate n)⁻¹).permMatrix ℂ * Matrix.diagonal (fun y ↦ if y = -1 then γ else 1)

/-- The output at the successor of a site is that site's coordinate with its seam weight.
`db: twisted-shift` -/
@[simp] theorem twistedShift_mulVec_rotate {n : ℕ} [NeZero n] (γ : ℂ)
    (v : Fin n → ℂ) (y : Fin n) :
    (twistedShift n γ *ᵥ v) (finRotate n y) = (if y = -1 then γ else 1) * v y := by
  rw [twistedShift, ← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec]
  simp [Matrix.mulVec_diagonal]

end CftAnyons
