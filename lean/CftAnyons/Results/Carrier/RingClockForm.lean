/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.RingClock
public import CftAnyons.Defs.UnitaryFusion.UnitBlock

/-!
# The clock Hamiltonian of the ring as a sum of arc operators

The clock Hamiltonian is defined as a sum of arc operators on one and two blocks. It is `s ^ 54`
times the clock selector of the ring plus the hopping and program part. The gate of the identity
matrix on one block is the sum of the projections onto the letters.
-/

@[expose] public section

universe v u

open CftAnyons CftAnyons.UnitChart
open scoped CategoryTheory.DaggerCategory

namespace CategoryTheory

open MonoidalCategory ExactPairing

/-- The gate of the identity matrix on words of length one is `∑ b_l b_l†`.
`module: ring-clock-form.unit` -/
theorem wordGate_one {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] {B : C} {I : Type*}
    [Fintype I] [DecidableEq (Fin 1 → I)] (b : I → (𝟙_ C ⟶ B)) :
    wordGate b 1 (1 : Matrix _ _ ℂ) = (∑ l, (b l)† ≫ b l) ▷ 𝟙_ C := by
  have h (p : Fin 1 → I) :
      (unitWord b 1 p)† ≫ unitWord b 1 p = ((b (p 0))† ≫ b (p 0)) ▷ 𝟙_ C := by
    rw [unitWord_one]
    change (b (p 0) ≫ (ρ_ B).inv : 𝟙_ C ⟶ B ⊗ 𝟙_ C)† ≫
      (b (p 0) ≫ (ρ_ B).inv : 𝟙_ C ⟶ B ⊗ 𝟙_ C) = _
    rw [DaggerCategory.dagger_comp, DaggerCategory.dagger_rightUnitor_inv]
    simp
  simp only [wordGate, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, h, sum_whiskerRight]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) I) _ _ fun p ↦ rfl

namespace Center

private theorem arcOp_sub {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z : Center C) (B B' : C) [ExactPairing B B'] {m n M : ℕ}
    (h : m + n = M) (j : ℤ) (S T : tensorPow B m ⟶ tensorPow B m) :
    arcOp z B B' h j (S - T) = arcOp z B B' h j S - arcOp z B B' h j T := by
  rw [eq_sub_iff_add_eq, ← arcOp_add, sub_add_cancel]

/-- The clock Hamiltonian of the ring is `s ^ 54 C + X` with `s = N ^ 2`, the clock selector `C` and
the hopping and program part `X`. `module: ring-clock-form.split` -/
theorem clockHamiltonian_eq {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z : Center C) (a' B B' : C) [ExactPairing z.1 a'] [ExactPairing B B']
    {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (b : Letter n R V → (𝟙_ C ⟶ B)) (h : 2 ≤ n * R)
    (K : EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) :
    clockHamiltonian z a' B B' b h K =
      ((((n * R : ℕ) : ℝ) ^ 2) ^ 54) • ringClockSelector z a' B B' b h +
        ringClockRemainder z a' B B' b h K := by
  have hN : ((n * R : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n * R ≠ 0)
  -- the scalar shared out over the blocks sums up to the scalar of the remainder
  have hc (c : ℝ) : ((c / ((n * R : ℕ) : ℝ) : ℝ) : ℂ) •
      ((n * R) • (1 : RingSpace z a' B (n * R) →L[ℂ] RingSpace z a' B (n * R))) =
        (c : ℂ) • 1 := by
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1
    rw [Complex.ofReal_div, Complex.ofReal_natCast, div_mul_cancel₀ _ hN]
  simp only [ringClockRemainder, ringClockSelector, unusedAt, clockHamiltonian, clockSiteTerm,
    clockBondTerm, ringHamiltonian, Finset.sum_range, arcOp_add, arcOp_smul, arcOp_sub, arcOp_id,
    ringOp_add, ringOp_smul, ringOp_sub, ringOp_sum, ringOp_id, Finset.sum_add_distrib,
    ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Complex.coe_smul]
  simp only [hc, smul_add, smul_sub]
  abel

-- In finite-dimensional Hilbert spaces there is a block with one unit copy per decorated letter.
open Classical in
example {n R : ℕ} {V : Type} [Fintype V] (h : 2 ≤ n * R)
    (K : EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) :
    ∃ (B B' : GradedHilb Unit) (_ : ExactPairing B B') (_ : IsStandard B B')
      (_ : ExactPairing (𝟙_ (Center (GradedHilb Unit))).1 (𝟙_ (GradedHilb Unit)))
      (b : Letter n R V → (𝟙_ (GradedHilb Unit) ⟶ B)), IsUnitCopies b ∧
      clockHamiltonian (𝟙_ (Center (GradedHilb Unit))) (𝟙_ _) B B' b h K =
        ((((n * R : ℕ) : ℝ) ^ 2) ^ 54) • ringClockSelector (𝟙_ (Center _)) (𝟙_ _) B B' b h +
          ringClockRemainder (𝟙_ (Center _)) (𝟙_ _) B B' b h K := by
  obtain ⟨B, B', hB, hB', b, hb⟩ := GradedHilb.exists_isUnitCopies (Letter n R V)
  let : ExactPairing (𝟙_ (Center (GradedHilb Unit))).1 (𝟙_ (GradedHilb Unit)) := exactPairingUnit
  exact ⟨B, B', hB, hB', _, b, hb, clockHamiltonian_eq ..⟩

end Center

end CategoryTheory
