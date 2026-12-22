/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockGate
public import CftAnyons.Defs.TensorPower
public import CftAnyons.Defs.UnitSite

/-!
# The numbers of the lattice tower

A lattice schedule holds the numbers of blocks and sites of every stage of the tower of L41 §3, with
the bounds that the clock and the refinement step need, and the unit copies in a block.
-/

@[expose] public section

noncomputable section

universe v u

open CategoryTheory MonoidalCategory CftAnyons

namespace CategoryTheory.Center

open CftAnyons.UnitChart

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- The numbers of L41 §3 along a sequence of rings of `n k` groups with `d k` letters and
energies `c k`: `R k` blocks for each group, `m k` sites for each block, and unit copies in a
block. `db: lattice-schedule` -/
structure LatticeSchedule (Y : C) (n d : ℕ → ℕ) (c : ℕ → ℝ) where
  /-- The number of blocks of a group. -/
  R : ℕ → ℕ
  /-- The number of sites of a block. -/
  m : ℕ → ℕ
  two_le_R : ∀ k, 2 ≤ R k
  m_pos : ∀ k, 0 < m k
  card_le : ∀ k, d k ^ n k ≤ n k * R k
  energy_lt : ∀ k, c k < (n k * R k : ℕ)
  R_dvd : ∀ k, R k ∣ R (k + 1)
  size_lt : ∀ k, m k * R k < 2 * m (k + 1) * R (k + 1)
  /-- The constant of the logarithmic bound on the number of sites of a block. -/
  logBound : ℝ
  logBound_pos : 0 < logBound
  m_le : ∀ k, (m k : ℝ) ≤ logBound * (1 + Real.log (n k * R k : ℕ))
  /-- The unit copies in a block, one for each letter of the clock. -/
  copies : ∀ k, Letter (n k) (R k) (Fin (d k)) → (𝟙_ C ⟶ tensorPow Y (m k))
  isUnitCopies : ∀ k, IsUnitCopies (copies k)

/-- The number of blocks of a group is not zero. -/
instance LatticeSchedule.neZero_R {Y : C} {n d : ℕ → ℕ} {c : ℕ → ℝ} (W : LatticeSchedule Y n d c)
    (k : ℕ) : NeZero (W.R k) := ⟨(two_pos.trans_le (W.two_le_R k)).ne'⟩

/-- The number of sites of a block is not zero. -/
instance LatticeSchedule.neZero_m {Y : C} {n d : ℕ → ℕ} {c : ℕ → ℝ} (W : LatticeSchedule Y n d c)
    (k : ℕ) : NeZero (W.m k) := ⟨(W.m_pos k).ne'⟩

omit [Linear ℂ C] [IsUnitaryFusionCategory C] in
/-- A stage has at least two blocks. -/
theorem LatticeSchedule.two_le {Y : C} {n d : ℕ → ℕ} {c : ℕ → ℝ} (W : LatticeSchedule Y n d c)
    (k : ℕ) [NeZero (n k)] : 2 ≤ n k * W.R k :=
  (W.two_le_R k).trans (Nat.le_mul_of_pos_left _ (NeZero.pos (n k)))

end CategoryTheory.Center
