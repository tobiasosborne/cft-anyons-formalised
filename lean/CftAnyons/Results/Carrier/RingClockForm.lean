/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.RingClock
public import CftAnyons.Defs.UnitSite
public import CftAnyons.Defs.UnitaryFusion.GradedHilb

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
    [IsStandard B B'] {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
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

/-! ### An example

In the category of finite-dimensional Hilbert spaces the space with one basis vector per decorated
letter is a block with a standard solution and one unit copy for every letter. -/

section Example

open GradedHilb

/-- The Hilbert space with a given orthonormal basis. -/
private abbrev hilb (ι : Type) [Fintype ι] [DecidableEq ι] : GradedHilb Unit := ⟨ι, fun _ ↦ 1⟩

variable (ι : Type) [Fintype ι] [DecidableEq ι]

/-- The vector `∑ i, e_i ⊗ e_i`. -/
private def diag : 𝟙_ (GradedHilb Unit) ⟶ hilb ι ⊗ hilb ι :=
  ofMatrix (.of fun _ p ↦ if p.1 = p.2 then 1 else 0) fun _ _ h ↦ (h rfl).elim

private theorem mat_diag (p) (x) : mat (diag ι) p x = if x.1 = x.2 then 1 else 0 := rfl

private theorem mat_diag_dagger (x) (p) : mat (diag ι)† x p = if x.1 = x.2 then 1 else 0 := by
  rw [mat_dagger, Matrix.conjTranspose_apply, mat_diag]
  split_ifs <;> simp

private theorem mat_assoc_hom (X Y Z : GradedHilb Unit) (x y) :
    mat (α_ X Y Z).hom x y = if (x.1.1, x.1.2, x.2) = y then 1 else 0 := rfl

private theorem mat_assoc_inv (X Y Z : GradedHilb Unit) (x y) :
    mat (α_ X Y Z).inv x y = if ((x.1, x.2.1), x.2.2) = y then 1 else 0 := rfl

private theorem mat_unitors (X : GradedHilb Unit) (x y) :
    mat ((ρ_ X).hom ≫ (λ_ X).inv) x y = if x.1 = y.2 then 1 else 0 := by
  have h (z) : mat (ρ_ X).hom x z = if x.1 = z then 1 else 0 := rfl
  have h' (z) : mat (λ_ X).inv z y = if (⟨⟩, z) = y then 1 else 0 := rfl
  rw [mat_comp, Matrix.mul_apply]
  simp only [h, h']
  obtain ⟨⟨⟩, y⟩ := y
  simp [Prod.ext_iff]

private theorem mat_unitors' (X : GradedHilb Unit) (x y) :
    mat ((λ_ X).hom ≫ (ρ_ X).inv) x y = if x.2 = y.1 then 1 else 0 := by
  have h (z) : mat (λ_ X).hom x z = if x.2 = z then 1 else 0 := rfl
  have h' (z) : mat (ρ_ X).inv z y = if (z, ⟨⟩) = y then 1 else 0 := rfl
  rw [mat_comp, Matrix.mul_apply]
  simp only [h, h']
  obtain ⟨y, ⟨⟩⟩ := y
  simp [Prod.ext_iff]

/-- The Hilbert space `hilb ι` as its own dual. -/
@[implicit_reducible]
private def selfPairing : ExactPairing (hilb ι) (hilb ι) where
  coevaluation' := diag ι
  evaluation' := (diag ι)†
  coevaluation_evaluation' := by
    ext x y
    rw [mat_unitors]
    simp only [mat_comp, Matrix.mul_apply, mat_whiskerLeft, mat_whiskerRight,
      Matrix.kroneckerMap_apply, mat_diag, mat_diag_dagger, mat_assoc_inv, Matrix.one_apply]
    simp [Fintype.sum_prod_type, ite_and, -Finset.sum_boole]
  evaluation_coevaluation' := by
    ext x y
    rw [mat_unitors']
    simp only [mat_comp, Matrix.mul_apply, mat_whiskerLeft, mat_whiskerRight,
      Matrix.kroneckerMap_apply, mat_diag, mat_diag_dagger, mat_assoc_hom, Matrix.one_apply]
    simp [Fintype.sum_prod_type, ite_and, -Finset.sum_boole, eq_comm (a := x.2)]

private theorem isStandard_selfPairing :
    @IsStandard (GradedHilb Unit) _ _ _ (hilb ι) (hilb ι) (selfPairing ι) := by
  let := selfPairing ι
  refine ⟨fun f ↦ ?_⟩
  change ((diag ι)†)† ≫ hilb ι ◁ f ≫ (diag ι)† = diag ι ≫ f ▷ hilb ι ≫ (diag ι)†
  ext x y
  simp only [DaggerCategory.dagger_dagger, mat_comp, Matrix.mul_apply, mat_whiskerLeft,
    mat_whiskerRight, Matrix.kroneckerMap_apply, mat_diag, mat_diag_dagger, Matrix.one_apply]
  simp [Fintype.sum_prod_type]

/-- The basis vector `e_i` as a map from the unit. -/
private def copies (i : ι) : 𝟙_ (GradedHilb Unit) ⟶ hilb ι :=
  ofMatrix (.of fun _ j ↦ if i = j then 1 else 0) fun _ _ h ↦ (h rfl).elim

private theorem isUnitCopies_copies : IsUnitCopies (copies ι) := by
  have key (i j : ι) : copies ι i ≫ (copies ι j)† = if i = j then 𝟙 _ else 0 := by
    ext x y
    obtain rfl : x = y := rfl
    have h (k : ι) (z) (l) : mat (copies ι k) z l = if k = l then 1 else 0 := rfl
    have h' (k : ι) (z) (l) : mat (copies ι k)† l z = if k = l then 1 else 0 := by
      rw [mat_dagger, Matrix.conjTranspose_apply, h]
      split_ifs <;> simp
    rw [mat_comp, Matrix.mul_apply]
    split_ifs with hij
    · simp only [h, h', hij, mat_id, Matrix.one_apply_eq]
      simp
    · simp [h, h', hij]
  exact ⟨fun i ↦ by simp [key], fun i j h ↦ by simp [key, h]⟩

open Classical in
example {n R : ℕ} {V : Type} [Fintype V] (h : 2 ≤ n * R)
    (K : EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) :
    ∃ (B B' : GradedHilb Unit) (_ : ExactPairing B B') (_ : IsStandard B B')
      (_ : ExactPairing (𝟙_ (Center (GradedHilb Unit))).1 (𝟙_ (GradedHilb Unit)))
      (b : Letter n R V → (𝟙_ (GradedHilb Unit) ⟶ B)), IsUnitCopies b ∧
      clockHamiltonian (𝟙_ (Center (GradedHilb Unit))) (𝟙_ _) B B' b h K =
        ((((n * R : ℕ) : ℝ) ^ 2) ^ 54) • ringClockSelector (𝟙_ (Center _)) (𝟙_ _) B B' b h +
          ringClockRemainder (𝟙_ (Center _)) (𝟙_ _) B B' b h K :=
  let := selfPairing (Letter n R V)
  let := isStandard_selfPairing (Letter n R V)
  let : ExactPairing (𝟙_ (Center (GradedHilb Unit))).1 (𝟙_ (GradedHilb Unit)) :=
    exactPairingUnit
  ⟨_, _, _, ‹_›, _, copies _, isUnitCopies_copies _, clockHamiltonian_eq ..⟩

end Example

end Center

end CategoryTheory
