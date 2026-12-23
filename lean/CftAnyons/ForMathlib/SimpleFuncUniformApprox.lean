/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.MeasureTheory.Function.SimpleFunc
import Mathlib.MeasureTheory.Function.Floor

/-!
# Uniform approximation of bounded measurable functions by simple functions
-/

@[expose] public section

namespace MeasureTheory

/-- A bounded measurable real function is a uniform limit of simple functions. -/
theorem SimpleFunc.exists_abs_sub_le_of_abs_le {α : Type*} [MeasurableSpace α] {q : α → ℝ}
    (hq : Measurable q) {C : ℝ} (hC : ∀ x, |q x| ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : SimpleFunc α ℝ, ∀ x, |s x - q x| ≤ ε := by
  have hfin : (Set.range fun x ↦ ⌊q x / ε⌋).Finite := by
    refine (Set.finite_Icc ⌊-C / ε⌋ ⌊C / ε⌋).subset (Set.range_subset_iff.mpr fun x ↦ ⟨?_, ?_⟩)
    · exact Int.floor_le_floor (by gcongr; exact (abs_le.mp (hC x)).1)
    · exact Int.floor_le_floor (by gcongr; exact (abs_le.mp (hC x)).2)
  let f : SimpleFunc α ℤ := ⟨fun x ↦ ⌊q x / ε⌋,
    fun _ ↦ Int.measurable_floor.comp (hq.div_const ε) (measurableSet_singleton _), hfin⟩
  refine ⟨f.map fun k : ℤ ↦ (k : ℝ) * ε, fun x ↦ ?_⟩
  change |(⌊q x / ε⌋ : ℝ) * ε - q x| ≤ ε
  have h₁ := (le_div_iff₀ hε).mp (Int.floor_le (q x / ε))
  have h₂ := (div_lt_iff₀ hε).mp (Int.lt_floor_add_one (q x / ε))
  rw [abs_le]
  constructor <;> linarith

end MeasureTheory
