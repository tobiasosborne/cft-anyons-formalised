/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.SectorWord
public import CftAnyons.Results.Fusion.RingRotation

/-!
# Reading a pair of cells

Part of module `sector-clock-form`, step ⟨1⟩4. Reading a pair of cells is linear in the morphism
that reads, and the arc operator of `g ≫ g†` is the square of the reading with `g`.

## Main results

* `CategoryTheory.Center.readPair_add`, `CategoryTheory.Center.readPair_smul`: linearity.
* `CategoryTheory.Center.ringOp_arcOp_comp_dagger`: the square of a reading.
-/

@[expose] public section

universe v u

noncomputable section

namespace CategoryTheory

open MonoidalCategory ExactPairing ContinuousLinearMap
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

namespace Center

variable {n R : ℕ} (z : Center C) (a' X X' : C) [ExactPairing z.1 a'] [ExactPairing X X']

omit [ExactPairing z.1 a'] in
/-- A power of the rotation is undone by the opposite power. `module: sector-clock-form.form` -/
theorem ringRotation_zpow_neg_apply {M : ℕ} (j : ℤ) (f : z.1 ⟶ tensorPow X M) :
    (ringRotation z X X' M ^ (-j)) ((ringRotation z X X' M ^ j) f) = f := by
  rw [← mul_apply_eq_comp, zpow_neg, inv_mul_cancel, one_apply_eq_self]

/-- Reading is additive in the morphism. `module: sector-clock-form.form` -/
theorem readPair_add (h : 2 ≤ n * R) (j : ℤ) {Z : C} (g g' : tensorPow X 2 ⟶ Z) :
    readPair z a' X X' h j (g + g') = readPair z a' X X' h j g + readPair z a' X X' h j g' := by
  ext ψ
  change _ ≫ _ ≫ (g + g') ▷ _ = _ ≫ _ ≫ g ▷ _ + _ ≫ _ ≫ g' ▷ _
  simp only [MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add]

/-- Reading is homogeneous in the morphism. `module: sector-clock-form.form` -/
theorem readPair_smul (h : 2 ≤ n * R) (j : ℤ) {Z : C} (c : ℂ) (g : tensorPow X 2 ⟶ Z) :
    readPair z a' X X' h j (c • g) = c • readPair z a' X X' h j g := by
  ext ψ
  refine Eq.trans ?_ (Linear.comp_smul ..)
  change _ ≫ _ ≫ (c • g) ▷ _ = _ ≫ (c • (_ ≫ g ▷ _))
  rw [MonoidalLinear.smul_whiskerRight, Linear.comp_smul]

/-- The powers of the rotation preserve the trace form. -/
private theorem traceForm_ringRotation_zpow (hz : z.2.IsUnitary) [IsStandard z.1 a']
    [IsStandard X X'] {M : ℕ} (j : ℤ) (f g : z.1 ⟶ tensorPow X M) :
    traceForm a' ((ringRotation z X X' M ^ j) f) ((ringRotation z X X' M ^ j) g) =
      traceForm a' f g := by
  induction j using Int.induction_on generalizing f g with
  | zero => rfl
  | succ j ih =>
    rw [zpow_add_one, mul_apply_eq_comp, mul_apply_eq_comp, ih, traceForm_ringRotation z hz]
  | pred j ih =>
    rw [zpow_sub_one, mul_apply_eq_comp, mul_apply_eq_comp, ih,
      ← traceForm_ringRotation z hz a' X X']
    congr 1 <;> exact (ringRotation z X X' M).apply_symm_apply _

/-- The arc operator of a square on two cells is the square of the reading.
`module: sector-clock-form.form` -/
theorem ringOp_arcOp_comp_dagger (hz : z.2.IsUnitary) [IsStandard z.1 a'] [IsStandard X X']
    (h : 2 ≤ n * R) (j : ℤ) {Z : C} (g : tensorPow X 2 ⟶ Z) :
    ringOp a' (arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) j (g ≫ g†)) =
      adjoint (readPair z a' X X' h j g) ∘L readPair z a' X X' h j g := by
  refine ContinuousLinearMap.ext fun ψ ↦ ext_inner_left ℂ fun φ ↦ ?_
  refine Eq.trans ?_ (adjoint_inner_right (readPair z a' X X' h j g) φ _).symm
  have hr := tensorPowIso_isUnitary X (show 2 + (n * R - 2) = n * R by omega)
  have key (f f' : z.1 ⟶ tensorPow X (n * R)) :
      traceForm a' f (f' ≫ (tensorPowIso X (show 2 + (n * R - 2) = n * R by omega)).inv ≫
        (g ≫ g†) ▷ _ ≫ (tensorPowIso X (show 2 + (n * R - 2) = n * R by omega)).hom) =
      traceForm a' (f ≫ (tensorPowIso X (show 2 + (n * R - 2) = n * R by omega)).inv ≫ g ▷ _)
        (f' ≫ (tensorPowIso X (show 2 + (n * R - 2) = n * R by omega)).inv ≫ g ▷ _) := by
    simp [traceForm, hr.dagger_inv]
  refine Eq.trans ?_ (key ((ringRotation z X X' (n * R) ^ (-j)) φ)
    ((ringRotation z X X' (n * R) ^ (-j)) ψ))
  refine (traceForm_ringRotation_zpow z a' X X' hz (-j) φ _).symm.trans ?_
  congr 1
  exact ringRotation_zpow_neg_apply z X X' j _

end Center

end CategoryTheory
