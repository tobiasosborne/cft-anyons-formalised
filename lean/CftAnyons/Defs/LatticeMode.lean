/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# Lattice modes and commutator range

A density on a ring of `N` sites is a function `ℓ : ZMod N → 𝔄` into a unital complex algebra.

## Main definitions

* `CftAnyons.latticeMode`: the Fourier modes of a density, with a constant added to the zero mode.
* `CftAnyons.CommRange`: two families over the ring commute beyond a given cyclic distance.

## Main results

* `CftAnyons.lie_latticeMode_latticeMode`: the zero-mode constants drop out of commutators.
* `CftAnyons.CommRange.symm`: the commutator range does not depend on the order of the families.
-/

@[expose] public section

namespace CftAnyons

variable {N : ℕ} {𝔄 : Type*} [Ring 𝔄]

section LatticeMode

variable [NeZero N] [Algebra ℂ 𝔄]

/-- The lattice mode `∑ j, ω ^ (s * m * j) • ℓ j` of a density `ℓ` on a ring of `N` sites, with
`ω = exp (2πi / N)`, chirality `s` and the constant `a` added to the mode `m = 0`.
`db: lattice-mode` -/
noncomputable def latticeMode (ℓ : ZMod N → 𝔄) (s : ℤ) (a : ℝ) (m : ℤ) : 𝔄 :=
  ∑ j, ZMod.stdAddChar (((s * m : ℤ) : ZMod N) * j) • ℓ j + if m = 0 then (a : ℂ) • 1 else 0

variable (ℓ ℓ' : ZMod N → 𝔄) (s s' : ℤ) (a a' : ℝ)

/-- The zero mode is the sum of the density plus the constant. `db: lattice-mode` -/
theorem latticeMode_zero : latticeMode ℓ s a 0 = ∑ j, ℓ j + (a : ℂ) • 1 := by
  simp [latticeMode]

/-- The constant only enters the zero mode. `db: lattice-mode` -/
theorem latticeMode_of_ne_zero {m : ℤ} (hm : m ≠ 0) :
    latticeMode ℓ s a m = ∑ j, ZMod.stdAddChar (((s * m : ℤ) : ZMod N) * j) • ℓ j := by
  simp [latticeMode, hm]

/-- The zero-mode constants drop out of the commutator of two lattice modes. `db: lattice-mode` -/
theorem lie_latticeMode_latticeMode (m n : ℤ) :
    ⁅latticeMode ℓ s a m, latticeMode ℓ' s' a' n⁆ =
      ⁅latticeMode ℓ s 0 m, latticeMode ℓ' s' 0 n⁆ := by
  have key (x y : 𝔄) (c d : ℂ) : ⁅x + c • (1 : 𝔄), y + d • (1 : 𝔄)⁆ = ⁅x, y⁆ := by
    simp only [Ring.lie_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_add, smul_comm d c]
    abel
  have h0 (k : ℤ) (c : ℂ) : (if k = 0 then c • (1 : 𝔄) else 0) = (if k = 0 then c else 0) • 1 := by
    split_ifs <;> simp
  simp only [latticeMode, h0, key]

end LatticeMode

/-- The families `a` and `b` over a ring of `N` sites have commutator range at most `R`: the
elements `a j` and `b l` commute whenever the cyclic distance of `j` and `l` exceeds `R`.
`db: commutator-range` -/
def CommRange (R : ℕ) (a b : ZMod N → 𝔄) : Prop :=
  ∀ j l, R < (j - l).valMinAbs.natAbs → ⁅a j, b l⁆ = 0

namespace CommRange

variable {R R' : ℕ} {a b : ZMod N → 𝔄}

/-- The bound on the commutator range can be increased. `db: commutator-range` -/
theorem mono (h : CommRange R a b) (hR : R ≤ R') : CommRange R' a b :=
  fun j l hjl ↦ h j l (hR.trans_lt hjl)

/-- The commutator range does not depend on the order of the two families.
`db: commutator-range` -/
theorem symm (h : CommRange R a b) : CommRange R b a := fun j l hjl ↦ by
  have h1 := h l j (by rwa [← ZMod.natAbs_valMinAbs_neg, neg_sub])
  rw [Ring.lie_def, sub_eq_zero] at h1 ⊢
  exact h1.symm

/-- The commutator range is symmetric in the two families. `db: commutator-range` -/
theorem comm : CommRange R a b ↔ CommRange R b a :=
  ⟨symm, symm⟩

end CommRange

end CftAnyons
