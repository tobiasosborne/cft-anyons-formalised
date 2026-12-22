/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockGate
public import CftAnyons.Defs.LatticeSchedule
public import CftAnyons.Defs.UnitSite
import CftAnyons.Results.Carrier.NeutralRingSchedule

/-!
# The numbers of the lattice tower

A unit site has unit copies in blocks of logarithmic length, so every sequence of rings has a
lattice schedule. Along a schedule the sites and blocks of two successive stages satisfy the
conditions of the refinement step.
-/

@[expose] public section

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Center MonoidalCategory ExactPairing CftAnyons
open ContinuousLinearMap Filter Set Topology
open scoped BigOperators DaggerCategory InnerProductSpace

namespace CategoryTheory.Center

open CftAnyons.UnitChart

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- A unit site has a schedule for every sequence of rings. `module: lattice-schedule.exists` -/
theorem UnitSite.nonempty_latticeSchedule (u : UnitSite C) (n d : ℕ → ℕ) (hn : ∀ k, 2 ≤ n k)
    (c : ℕ → ℝ) : Nonempty (LatticeSchedule u.obj.1 n d c) := by
  obtain ⟨R, m, L, hL, h, hb⟩ := u.exists_schedule n d hn c
  choose b hb using hb
  exact ⟨⟨R, m, fun k ↦ (h k).1, fun k ↦ (h k).2.2.2.1, fun k ↦ (h k).2.1, fun k ↦ (h k).2.2.1,
    fun k ↦ (h k).2.2.2.2.2.1, fun k ↦ (h k).2.2.2.2.2.2, L, hL, fun k ↦ (h k).2.2.2.2.1, b, hb⟩⟩

omit [Linear ℂ C] [IsUnitaryFusionCategory C] in
/-- The conditions of `refinement-step.step` hold along a schedule: `t ≤ 2 s` for the sites of a
group and `R ∣ 2 R'`. `module: lattice-schedule.step` -/
theorem LatticeSchedule.step {Y : C} {n d : ℕ → ℕ} {c : ℕ → ℝ} (W : LatticeSchedule Y n d c)
    (k : ℕ) : W.R k * W.m k ≤ 2 * (W.R (k + 1) * W.m (k + 1)) ∧ W.R k ∣ 2 * W.R (k + 1) :=
  ⟨by linarith [W.size_lt k, mul_comm (W.R k) (W.m k), mul_comm (W.R (k + 1)) (W.m (k + 1))],
    (W.R_dvd k).mul_left 2⟩

omit [Linear ℂ C] [IsUnitaryFusionCategory C] in
/-- A stage has at least two blocks. -/
theorem LatticeSchedule.two_le {Y : C} {n d : ℕ → ℕ} {c : ℕ → ℝ} (W : LatticeSchedule Y n d c)
    (k : ℕ) [NeZero (n k)] : 2 ≤ n k * W.R k :=
  (W.two_le_R k).trans (Nat.le_mul_of_pos_left _ (NeZero.pos (n k)))

end CategoryTheory.Center
