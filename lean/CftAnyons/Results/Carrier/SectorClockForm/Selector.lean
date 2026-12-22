/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockSelector
public import CftAnyons.Results.Carrier.SectorClockForm.Window

/-!
# The selector with charged letters on the word sectors

Module `sector-clock-form`, steps ⟨1⟩9 to ⟨1⟩14. On the sectors of the clock words the sum of the
selector gates over the ring is the clock selector of the rows `rowSource` and `rowTarget`.

The reading of a row gate at a cell is the sum of the rows of the move edges of its kind at this
cell. The source words of two such edges differ outside the two cells, so their rows are orthogonal
and the square of the reading is the sum of the squares of the rows.
-/

@[expose] public section

universe v u

noncomputable section

namespace CategoryTheory

open MonoidalCategory ExactPairing ContinuousLinearMap CftAnyons CftAnyons.UnitChart
open scoped DaggerCategory InnerProductSpace

/-- On the word sectors the sum of the selector gates is the clock selector.
`module: sector-clock-form.form` -/
theorem Center.sum_arcOp_selectorGate_comp_wordSectorMap {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {Q : Type*} [Fintype Q] [DecidableEq Q] {T : TrialObjects C Q} {n R : ℕ} {V : Type*} [Fintype V]
    (z : Center C) (hz : z.2.IsUnitary) (a' X X' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
    [ExactPairing X X'] [IsStandard X X'] {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X}
    (hv : IsObjectCopies v) (h : 2 ≤ n * R) (δ : ℝ) :
    (∑ j : Fin (n * R), ringOp a' (arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) (j : ℕ)
        (selectorGate v δ))) ∘L wordSectorMap z a' X v =
      wordSectorMap z a' X v ∘L
        clockSelector δ (rowSource z a' X X' v h) (rowTarget z a' X X' v h) := by
  sorry

end CategoryTheory
