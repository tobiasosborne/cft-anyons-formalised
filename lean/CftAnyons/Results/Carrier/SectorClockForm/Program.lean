/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ProgramSite
public import CftAnyons.Results.Carrier.SectorClockForm.Arc
public import CftAnyons.Results.Carrier.SectorClockForm.Window
public import CftAnyons.Results.Carrier.SectorClockLocal
public import CftAnyons.Results.Limits.AllPunctureBound
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order

/-!
# The program on the sectors of the clock words

Module `sector-clock-form`, steps ⟨1⟩17 and ⟨1⟩21 to ⟨1⟩23.
-/

@[expose] public section

universe v u

noncomputable section

namespace CategoryTheory

open MonoidalCategory ExactPairing ContinuousLinearMap CftAnyons CftAnyons.UnitChart
open scoped DaggerCategory InnerProductSpace ComplexOrder

section matrices

open Matrix

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- For a matrix `t` of operator norm at most `c` the matrix `c² - t t†` is positive. -/
private theorem posSemidef_sq_sub {m : Type*} [Fintype m] [DecidableEq m]
    {t : Matrix m m ℂ} {c : ℝ} (ht : ‖LinearMap.toContinuousLinearMap (toEuclideanLin t)‖ ≤ c) :
    ((c ^ 2 : ℂ) • 1 - t * tᴴ).PosSemidef := by
  have h := CStarAlgebra.mul_star_le_algebraMap_norm_sq t
  have hc : algebraMap ℝ (Matrix m m ℂ) (‖t‖ ^ 2) ≤ algebraMap ℝ (Matrix m m ℂ) (c ^ 2) :=
    algebraMap_mono _ (pow_le_pow_left₀ (norm_nonneg _) ht 2)
  have h' := Matrix.nonneg_iff_posSemidef.1 (sub_nonneg.2 (h.trans hc))
  rwa [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, Complex.ofReal_pow] at h'

/-- The positivity passes to a submatrix that contains all nonzero columns. -/
private theorem posSemidef_submatrix {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k]
    [DecidableEq k] {t : Matrix m m ℂ} {c : ℂ} (ht : (c • 1 - t * tᴴ).PosSemidef) {e : k → m}
    (he : Function.Injective e) (h0 : ∀ i j, j ∉ Set.range e → t i j = 0) :
    (c • 1 - t.submatrix e e * (t.submatrix e e)ᴴ).PosSemidef := by
  have h : (c • 1 - t * tᴴ).submatrix e e =
      c • 1 - t.submatrix e e * (t.submatrix e e)ᴴ := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, submatrix_apply, he.eq_iff,
      Matrix.mul_apply, conjTranspose_apply]
    congr 1
    refine (Fintype.sum_of_injective e he _ (fun l ↦ t (e i) l * star (t (e j) l))
      (fun l hl ↦ ?_) fun _ ↦ rfl).symm
    rw [h0 _ l hl, zero_mul]
  exact h ▸ ht.submatrix e

end matrices

section matrixGate

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  {ι : Type*} [Fintype ι] {A Y : C} (b : ι → (A ⟶ Y))

/-- The endomorphism `∑ t i j • b_j b_i†` of a matrix `t` on copies `b` of one object. -/
private def matrixGate (t : Matrix ι ι ℂ) : Y ⟶ Y := ∑ i, ∑ j, t i j • ((b i)† ≫ b j)

private theorem matrixGate_sub (s t : Matrix ι ι ℂ) :
    matrixGate b (s - t) = matrixGate b s - matrixGate b t := by
  simp only [matrixGate, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]

private theorem matrixGate_smul (c : ℂ) (t : Matrix ι ι ℂ) :
    matrixGate b (c • t) = c • matrixGate b t := by
  simp only [matrixGate, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

private theorem comp_matrixGate {b : ι → (A ⟶ Y)} (hb : IsObjectCopies (A := fun _ ↦ A) b)
    (t : Matrix ι ι ℂ) (j : ι) : b j ≫ matrixGate b t = ∑ l, t j l • b l := by
  rw [matrixGate, Preadditive.comp_sum, Finset.sum_eq_single j]
  · refine (Preadditive.comp_sum ..).trans (Finset.sum_congr rfl fun l _ ↦ ?_)
    rw [Linear.comp_smul, ← Category.assoc, hb.1, Category.id_comp]
  · intro i _ hij
    refine (Preadditive.comp_sum ..).trans (Finset.sum_eq_zero fun l _ ↦ ?_)
    rw [Linear.comp_smul, ← Category.assoc, hb.2 _ _ hij.symm, Limits.zero_comp, smul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ j) h

private theorem matrixGate_comp {b : ι → (A ⟶ Y)} (hb : IsObjectCopies (A := fun _ ↦ A) b)
    (s t : Matrix ι ι ℂ) : matrixGate b s ≫ matrixGate b t = matrixGate b (s * t) := by
  conv_lhs => enter [1]; rw [matrixGate]
  simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc, comp_matrixGate hb,
    Preadditive.comp_sum, Linear.comp_smul, Finset.smul_sum, smul_smul]
  simp only [matrixGate, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

variable [DaggerPreadditive C] [DaggerLinear ℂ C]

private theorem dagger_matrixGate (t : Matrix ι ι ℂ) :
    (matrixGate b t)† = matrixGate b t.conjTranspose := by
  simp only [matrixGate, DaggerCategory.dagger_sum, DaggerLinear.dagger_smul,
    DaggerCategory.dagger_comp, DaggerCategory.dagger_dagger, Matrix.conjTranspose_apply]
  exact Finset.sum_comm

variable {b}

/-- If `c² - t t†` is positive for a matrix `t` on orthonormal copies, then `c² - B B†` is a square
for its gate `B`. -/
private theorem exists_comp_dagger_eq [DecidableEq ι] (hb : IsObjectCopies (A := fun _ ↦ A) b)
    {t a : Matrix ι ι ℂ} {c : ℝ} (ha : (c ^ 2 : ℂ) • 1 - t * t.conjTranspose = a.conjTranspose * a) :
    ∃ g : Y ⟶ Y, (c ^ 2 : ℂ) • 𝟙 Y - matrixGate b t ≫ (matrixGate b t)† = g ≫ g† := by
  set e := matrixGate b 1 with he
  have h1 (s : Matrix ι ι ℂ) : matrixGate b s ≫ e = matrixGate b s := by
    rw [he, matrixGate_comp hb, mul_one]
  have h2 (s : Matrix ι ι ℂ) : e ≫ matrixGate b s = matrixGate b s := by
    rw [he, matrixGate_comp hb, one_mul]
  refine ⟨matrixGate b a.conjTranspose + (c : ℂ) • (𝟙 Y - e), ?_⟩
  have hd : e† = e := by rw [he, dagger_matrixGate, Matrix.conjTranspose_one]
  have hcomp := (matrixGate_comp hb a.conjTranspose a).trans (congrArg (matrixGate b) ha.symm)
  rw [matrixGate_sub, matrixGate_smul, ← he, ← matrixGate_comp hb] at hcomp
  simp only [DaggerPreadditive.dagger_add, DaggerLinear.dagger_smul, DaggerCategory.dagger_sub,
    DaggerCategory.dagger_id, hd, dagger_matrixGate, Matrix.conjTranspose_conjTranspose,
    Complex.star_def, Complex.conj_ofReal, Preadditive.add_comp, Preadditive.comp_add,
    Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul, h1, h2,
    hcomp, Category.id_comp, Category.comp_id, sub_self, smul_zero, add_zero,
    show e ≫ e = e from h1 1]
  module

end matrixGate

section programGate

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {Q : Type*} [Fintype Q] {T : TrialObjects C Q} {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

open Matrix in
/-- The matrix of the program between the payloads of the final collecting heads. -/
private def finalMatrix (h : 2 ≤ n * R) (K : EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) (t : Fin (n * R)) :
    Matrix (Payload n R V (.G () (n * R - 1) (by omega) (by omega)))
      (Payload n R V (.G () (n * R - 1) (by omega) (by omega))) ℂ :=
  (programSite K t).submatrix (fun x ↦ ![⟨_, x⟩]) fun x ↦ ![⟨_, x⟩]

open scoped MatrixOrder Matrix.Norms.L2Operator in
open Classical in
private theorem exists_finalMatrix_factor (h : 2 ≤ n * R)
    (K : EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) (t : Fin (n * R)) {c : ℝ}
    (hc : clockNorm (n * R) / ((((n * R : ℕ) : ℝ) ^ 2)⁻¹) ^ 2 * ‖K‖ ≤ c) :
    ∃ a, (c ^ 2 : ℂ) • 1 - finalMatrix h K t * (finalMatrix h K t).conjTranspose =
      a.conjTranspose * a := by
  refine CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (Matrix.nonneg_iff_posSemidef.2 ?_)
  refine posSemidef_submatrix (posSemidef_sq_sub ((norm_programSite_le K t).trans hc))
    (fun x y e ↦ ?_) fun p q hq ↦ ?_
  · have e' := congrFun e 0
    simpa using e'
  · obtain ⟨l, rfl⟩ : ∃ l, q = ![l] := ⟨q 0, funext fun i ↦ Subsingleton.elim 0 i ▸ rfl⟩
    obtain ⟨a, y⟩ := l
    obtain ⟨p, rfl⟩ : ∃ l, p = ![l] := ⟨p 0, funext fun i ↦ Subsingleton.elim 0 i ▸ rfl⟩
    obtain ⟨b, x⟩ := p
    cases a with
    | G _ l hl hn =>
      have hl : l + 1 ≠ n * R := by
        intro e
        obtain rfl : l = n * R - 1 := by omega
        exact hq ⟨y, rfl⟩
      cases b <;> simp [programSite, hl]
    | _ => cases b <;> simp [programSite]

variable {X : C} {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X}

/-- Whiskering keeps a dagger factorisation. -/
private theorem whiskerRight_factor {f g : X ⟶ X} {c : ℂ}
    (hg : c • 𝟙 X - f ≫ f† = g ≫ g†) (Z : C) :
    c • 𝟙 (X ⊗ Z) - f ▷ Z ≫ (f ▷ Z)† = g ▷ Z ≫ (g ▷ Z)† := by
  rw [DaggerMonoidal.dagger_whiskerRight, DaggerMonoidal.dagger_whiskerRight, ← comp_whiskerRight,
    ← comp_whiskerRight, ← hg, sub_eq_iff_eq_add, ← MonoidalPreadditive.add_whiskerRight,
    sub_add_cancel, MonoidalLinear.smul_whiskerRight, id_whiskerRight]

/-- The program gate of operators of norm at most `N = n R` has a dagger factorisation with the
constant `2 N⁵`. -/
private theorem exists_programGate_factor (hv : IsObjectCopies v) (h : 2 ≤ n * R)
    {K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)} (hK : ∀ q, ‖K q‖ ≤ (n * R : ℕ))
    (t : Fin (n * R)) :
    ∃ g : tensorPow X 1 ⟶ tensorPow X 1,
      (((2 * ((n * R : ℕ) : ℝ) ^ 5 : ℝ) : ℂ) ^ 2) • 𝟙 _ -
        sectorProgramGate v h K t ≫ (sectorProgramGate v h K t)† = g ≫ g† := by
  classical
  set N : ℝ := ((n * R : ℕ) : ℝ) with hN
  have hN2 : 2 ≤ N := Nat.ofNat_le_cast.2 h
  have hc (q : Q) : clockNorm (n * R) / ((N ^ 2)⁻¹) ^ 2 * ‖K q‖ ≤ 2 * N ^ 5 := by
    have hZ := (clockNorm_bounds h).2
    calc _ ≤ 2 / ((N ^ 2)⁻¹) ^ 2 * N := by gcongr; exacts [by linarith, hK q]
      _ = 2 * N ^ 5 := by field_simp
  choose a ha using fun q ↦ exists_finalMatrix_factor h (K q) t (hc q)
  let b (p : Payload n R V (.G () (n * R - 1) (by omega) (by omega)) × Q) : 𝟙_ C ⟶ X :=
    v ⟨.G p.2 (n * R - 1) (by omega) (by omega), p.1⟩
  have hb : IsObjectCopies (A := fun _ ↦ 𝟙_ C) b :=
    ⟨fun p ↦ hv.1 _, fun p p' hp ↦ hv.2 _ _ fun e ↦ hp (by
      obtain ⟨x, q⟩ := p
      obtain ⟨y, q'⟩ := p'
      cases e
      rfl)⟩
  let Γ := Matrix.blockDiagonal fun q ↦ finalMatrix h (K q) t
  obtain ⟨g, hg⟩ := exists_comp_dagger_eq (t := Γ) (a := Matrix.blockDiagonal a) hb
    (c := 2 * N ^ 5) (by
      rw [Matrix.blockDiagonal_conjTranspose, Matrix.blockDiagonal_conjTranspose,
        ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_one,
        ← Matrix.blockDiagonal_smul, ← Matrix.blockDiagonal_sub]
      exact congrArg _ (funext ha))
  have hB : sectorProgramGate v h K t = matrixGate b Γ ▷ 𝟙_ C := by
    refine congrArg (· ▷ 𝟙_ C) ?_
    simp only [matrixGate, Γ, Matrix.blockDiagonal_apply, Fintype.sum_prod_type, ite_smul,
      zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact Finset.sum_comm
  rw [hB]
  exact ⟨g ▷ 𝟙_ C, whiskerRight_factor hg _⟩

end programGate

end CategoryTheory
