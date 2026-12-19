/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FilteredDensity
public import CftAnyons.Defs.FineChain
public import CftAnyons.ForMathlib.ZModAddChar

/-! # Filtered modes of a fine chain -/

@[expose] public section

namespace CftAnyons.FineChain

variable {N : ℕ} [NeZero N] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (c : FineChain N H)

/-- The coarse Fourier mode of the real scaled filtered density, with chirality one and zero
additive constant. `db: filtered-mode` -/
noncomputable def filteredMode (κ : ℝ) (W : LaurentPolynomial ℝ) (k : ℤ) : H →L[ℂ] H :=
  latticeMode (fun j ↦ (κ : ℂ) • filteredDensity N c.a W c.U j) 1 0 k

/-- The filtered mode is the lattice mode of the scaled filtered density.
`db: filtered-mode` -/
theorem filteredMode_eq_latticeMode (κ : ℝ) (W : LaurentPolynomial ℝ) (k : ℤ) :
    c.filteredMode κ W k =
      latticeMode (fun j ↦ (κ : ℂ) • filteredDensity N c.a W c.U j) 1 0 k := rfl

/-- The coarse-site sum for a filtered mode. `db: filtered-mode` -/
theorem filteredMode_eq_sum (κ : ℝ) (W : LaurentPolynomial ℝ) (k : ℤ) :
    c.filteredMode κ W k = (κ : ℂ) • ∑ j : ZMod N,
      ZMod.stdAddChar ((k : ZMod N) * j) • filteredDensity N c.a W c.U j := by
  simp only [filteredMode, latticeMode, one_mul, Complex.ofReal_zero, zero_smul, ite_self,
    add_zero, Finset.smul_sum, smul_comm (κ : ℂ)]

/-- Taking the adjoint reverses the coarse momentum. `db: filtered-mode` -/
@[simp] theorem star_filteredMode (κ : ℝ) (W : LaurentPolynomial ℝ) (k : ℤ) :
    star (c.filteredMode κ W k) = c.filteredMode κ W (-k) := by
  simp [filteredMode_eq_sum, filteredDensity_eq, star_smul, star_sum,
    (c.selfAdjoint_U _).star_eq]

end CftAnyons.FineChain
