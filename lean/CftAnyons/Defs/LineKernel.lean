/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BankLayout
public import CftAnyons.Defs.RatioBank
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The kernel on the line from the twisted ratio bank -/

@[expose] public section

open scoped InnerProductSpace Real

namespace CftAnyons

private def siteResidue (n : ℕ) [NeZero n] (y : ℤ) : Fin n :=
  ⟨(y % n).toNat, by
    have hn : (0 : ℤ) < n := by exact_mod_cast NeZero.pos n
    have := Int.emod_lt_of_pos y hn
    omega⟩

/-- The Bloch integral of the matrix element at fine site `y` and input site `z`. The inverse of
the layout gives the input slot associated with the residue of `z`. The layout is bijective, so
this total definition agrees with the database specification. `db: line-kernel` -/
@[no_expose] noncomputable def lineKernel (d : RatioBank) (y z : ℤ) : ℂ :=
  let M := 4 * d.b
  haveI : NeZero M := ⟨by have := d.a_lt_b; dsimp [M]; omega⟩
  let σ := Function.invFun (bankLayout d.a d.b d.one_le_a d.a_lt_b)
  ∫ α in 0..1,
    Complex.exp ((↑(2 * π * α * ((y / M : ℤ) - z / M : ℤ)) : ℂ) * Complex.I) *
      ⟪EuclideanSpace.single (siteResidue M y) (1 : ℂ),
        d.map α (EuclideanSpace.single (σ (siteResidue M z)) (1 : ℂ))⟫_ℂ

private theorem siteResidue_add_period {n : ℕ} [NeZero n] (v : Fin n) (m : ℤ) :
    siteResidue n ((v : ℕ) + n * m) = v := by
  apply Fin.ext
  have hv : ((v : ℕ) : ℤ) < n := by exact_mod_cast v.isLt
  simp [siteResidue, Int.emod_eq_of_lt (by positivity) hv]

private theorem periodIndex_add_period {n : ℕ} [NeZero n] (v : Fin n) (m : ℤ) :
    ((v : ℕ) + (n : ℤ) * m) / n = m := by
  have hn : (0 : ℤ) < n := by exact_mod_cast NeZero.pos n
  have hv : ((v : ℕ) : ℤ) < n := by exact_mod_cast v.isLt
  rw [Int.add_mul_ediv_left _ _ hn.ne', Int.ediv_eq_zero_of_lt (by positivity) hv, zero_add]

/-- At prescribed residues and period indices the kernel uses the corresponding input coordinate.
`db: line-kernel` -/
theorem lineKernel_at_periods (d : RatioBank)
    (hi : Function.Injective (bankLayout d.a d.b d.one_le_a d.a_lt_b))
    (v : Fin (4 * d.b)) (s : Fin (4 * d.a) ⊕ Fin (2 * d.shift) ⊕ Fin (2 * d.shift))
    (m' m : ℤ) :
    lineKernel d ((v : ℕ) + (4 * d.b : ℕ) * m')
        ((bankLayout d.a d.b d.one_le_a d.a_lt_b s : ℕ) + (4 * d.b : ℕ) * m) =
      ∫ α in 0..1, Complex.exp ((↑(2 * π * α * (m' - m)) : ℂ) * Complex.I) *
        (d.map α (EuclideanSpace.single s (1 : ℂ))) v := by
  unfold lineKernel
  simp only [siteResidue_add_period, periodIndex_add_period, Function.leftInverse_invFun hi s,
    Int.cast_sub,
    EuclideanSpace.inner_single_left, map_one, one_mul]

end CftAnyons
