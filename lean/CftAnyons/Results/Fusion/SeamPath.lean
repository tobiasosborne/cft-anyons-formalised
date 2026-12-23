/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.SeamSpace
public import CftAnyons.Results.Fusion.CentreMultiplicity
public import CftAnyons.Results.Fusion.SeamPath.Average

/-!
# The ring with a seam splits into punctures

Module `seam-path-unitary`. The insertion of the simple objects of the unitary centre is a unitary
from the orthogonal sum of the spaces `Hom(z, X) ⊗ Hom(d, z)` onto the states of the ring with the
word `X` and the seam `d`. It commutes with the morphisms of words.

## Main results

* `CategoryTheory.Center.seamInsert_apply`: the formula of the insertion.
* `CategoryTheory.Center.inner_seamMap`: the insertion of simple objects is isometric.
* `CategoryTheory.Center.exists_seamMap_unitary`: it is unitary for a complete list.
* `CategoryTheory.Center.seamPost_seamInsert`: it commutes with morphisms of words.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory ExactPairing Center
open scoped DaggerCategory TensorProduct

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {n : ℕ} (S S' : Fin n → C) [∀ i, ExactPairing (S i) (S' i)] [∀ i, IsStandard (S i) (S' i)]
  (hS : ∀ i, Simple (S i)) (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
  (hall : ∀ s : C, Simple s → ∃ i, Nonempty (s ≅ S i))
  (d d' : C) [ExactPairing d d']

namespace Center

omit [∀ i, IsStandard (S i) (S' i)] in
/-- The insertion on an elementary tensor. `module: seam-path-unitary.formula` -/
theorem seamInsert_apply (z : Center C) (z' : C) [ExactPairing z.1 z'] {X : C} (k : z.1 ⟶ X)
    (ψ : d ⟶ z.1) (i : Fin n) :
    (seamInsert S S' d d' z z' X
        ((k : HomSpace z.1 z' X) ⊗ₜ[ℂ] (ψ : HomSpace d d' z.1)) i : d ⊗ S i ⟶ S i ⊗ X) =
      ((√(objDim (S i) (S' i) * objDim z.1 z') / √(∑ j, objDim (S j) (S' j) ^ 2) : ℝ) : ℂ) •
        (ψ ▷ S i ≫ (z.2.β (S i)).hom ≫ S i ◁ k) := by
  rfl

omit [∀ i, IsStandard (S i) (S' i)] in
/-- The insertion commutes with morphisms of words. `module: seam-path-unitary.natural` -/
theorem seamPost_seamInsert (z : Center C) (z' : C) [ExactPairing z.1 z'] {X X₁ : C} (t : X ⟶ X₁)
    (k : z.1 ⟶ X) (ψ : d ⟶ z.1) :
    seamPost S S' d d' t (seamInsert S S' d d' z z' X
        ((k : HomSpace z.1 z' X) ⊗ₜ[ℂ] (ψ : HomSpace d d' z.1))) =
      seamInsert S S' d d' z z' X₁
        ((k ≫ t : HomSpace z.1 z' X₁) ⊗ₜ[ℂ] (ψ : HomSpace d d' z.1)) := by
  ext i
  refine (congrArg (· ≫ S i ◁ t) (seamInsert_apply S S' d d' z z' k ψ i)).trans
    (Eq.trans ?_ (seamInsert_apply S S' d d' z z' (k ≫ t) ψ i).symm)
  simp only [Linear.smul_comp, Category.assoc, whiskerLeft_comp]

omit [∀ i, IsStandard (S i) (S' i)] in
/-- The insertion of a family on the summand of one puncture.
`module: seam-path-unitary.single` -/
theorem seamMap_single {m : ℕ} (Z : Fin m → Center C) (Z' : Fin m → C)
    [∀ i, ExactPairing (Z i).1 (Z' i)] (X : C) (j : Fin m)
    (x : HomSpace (Z j).1 (Z' j) X ⊗[ℂ] HomSpace d d' (Z j).1) :
    seamMap S S' d d' Z Z' X (PiLp.single 2 j x) = seamInsert S S' d d' (Z j) (Z' j) X x := by
  let β (i : Fin m) := HomSpace (Z i).1 (Z' i) X ⊗[ℂ] HomSpace d d' (Z i).1
  rw [seamMap, LinearMap.sum_apply, Finset.sum_eq_single j]
  · exact congrArg _ (PiLp.single_eq_same (β := β) 2 j x)
  · intro i _ hij
    exact (congrArg _ (PiLp.single_eq_of_ne (β := β) 2 hij x)).trans (map_zero _)
  · simp

section Inner

variable {S S' d d'}

omit [Preadditive C] [Linear ℂ C] [IsUnitaryFusionCategory C] [∀ i, ExactPairing (S i) (S' i)]
  [∀ i, IsStandard (S i) (S' i)] in
/-- The partial trace over `A` of a carried morphism between two morphisms to the seam. -/
private theorem partialTrace_carry {z q : Center C} {A A' : C} [ExactPairing A A'] (ψ : d ⟶ z.1)
    (g : z.1 ⟶ q.1) (φ : q.1 ⟶ d) :
    𝟙 d ⊗≫ d ◁ η_ A A' ⊗≫ (ψ ▷ A ≫ carry A g ≫ φ ▷ A) ▷ A' ⊗≫ d ◁ (η_ A A')† ⊗≫ 𝟙 d =
      ψ ≫ ((ρ_ _).inv ≫ slab g (η_ A A') (η_ A A')† ≫ (ρ_ _).hom) ≫ φ := by
  calc
    _ = 𝟙 d ⊗≫ (d ◁ η_ A A' ≫ ψ ▷ (A ⊗ A')) ⊗≫ carry A g ▷ A' ⊗≫
          (φ ▷ (A ⊗ A') ≫ d ◁ (η_ A A')†) ⊗≫ 𝟙 d := by monoidal
    _ = _ := by
      rw [whisker_exchange ψ (η_ A A'), ← whisker_exchange φ (η_ A A')†, slab]; monoidal

/-- The inner product of two insertions at one cut label. -/
private theorem traceForm_insert {z q : Center C} (hz : z.2.IsUnitary) (i : Fin n) {X : C}
    (a b : ℝ) (k : z.1 ⟶ X) (ψ : d ⟶ z.1) (k₁ : q.1 ⟶ X) (ψ₁ : d ⟶ q.1) :
    traceForm (S' i ⊗ d') ((a : ℂ) • (ψ ▷ S i ≫ (z.2.β (S i)).hom ≫ S i ◁ k))
        ((b : ℂ) • (ψ₁ ▷ S i ≫ (q.2.β (S i)).hom ≫ S i ◁ k₁)) =
      unitScalar (trace d d' (ψ₁ ≫ (((a * b : ℝ) : ℂ) • (ρ_ _).inv ≫
        slab (k₁ ≫ k†) (η_ (S i) (S' i)) (η_ (S i) (S' i))† ≫ (ρ_ _).hom) ≫ ψ†)) := by
  have h : ((b : ℂ) • (ψ₁ ▷ S i ≫ (q.2.β (S i)).hom ≫ S i ◁ k₁)) ≫
      ((a : ℂ) • (ψ ▷ S i ≫ (z.2.β (S i)).hom ≫ S i ◁ k))† =
        ((a * b : ℝ) : ℂ) • (ψ₁ ▷ S i ≫ carry (S i) (k₁ ≫ k†) ≫ ψ† ▷ S i) := by
    simp [carry, (hz (S i)).dagger_hom, smul_smul, -Complex.coe_smul]
  have hs (r : ℂ) (f : d ⟶ d) :
      unitScalar (trace d d' (r • f)) = r * unitScalar (trace d d' f) := by
    simp [trace]
  have ht (r : ℂ) (f : d ⊗ S i ⟶ d ⊗ S i) : unitScalar (trace (d ⊗ S i) (S' i ⊗ d') (r • f)) =
      r * unitScalar (trace (d ⊗ S i) (S' i ⊗ d') f) := by
    simp [trace]
  rw [traceForm, h, ht, trace_tensor', partialTrace_carry, Linear.smul_comp, Linear.comp_smul, hs]

omit [∀ i, IsStandard (S i) (S' i)] in
/-- The product of the weights of two insertions. -/
private theorem weight_mul {a s t D : ℝ} (ha : 0 ≤ a) (hD : 0 ≤ D) :
    √(a * s) / √D * (√(a * t) / √D) = √s * √t * (a / D) := by
  rw [Real.sqrt_mul ha, Real.sqrt_mul ha, div_mul_div_comm, Real.mul_self_sqrt hD]
  rw [show √a * √s * (√a * √t) = √s * √t * (√a * √a) by ring, Real.mul_self_sqrt ha, mul_div_assoc]

include hS in
/-- The inner product of two insertions is the trace over the seam of the average of `k† ∘ k₁`. -/
private theorem inner_seamInsert_tmul {z q : Center C} (hz : z.2.IsUnitary) (z' q' : C)
    [ExactPairing z.1 z'] [ExactPairing q.1 q'] {X : C} (k : z.1 ⟶ X) (ψ : d ⟶ z.1)
    (k₁ : q.1 ⟶ X) (ψ₁ : d ⟶ q.1) :
    inner ℂ (seamInsert S S' d d' z z' X
        ((k : HomSpace z.1 z' X) ⊗ₜ[ℂ] (ψ : HomSpace d d' z.1)))
      (seamInsert S S' d d' q q' X
        ((k₁ : HomSpace q.1 q' X) ⊗ₜ[ℂ] (ψ₁ : HomSpace d d' q.1))) =
      ((√(objDim z.1 z') * √(objDim q.1 q') : ℝ) : ℂ) * unitScalar (trace d d' (ψ₁ ≫
        (∑ i, ((objDim (S i) (S' i) / ∑ j, objDim (S j) (S' j) ^ 2 : ℝ) : ℂ) • (ρ_ _).inv ≫
          slab (k₁ ≫ k†) (η_ (S i) (S' i)) (η_ (S i) (S' i))† ≫ (ρ_ _).hom) ≫ ψ†)) := by
  rw [PiLp.inner_apply]
  have hD : 0 ≤ ∑ j, objDim (S j) (S' j) ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hi (i : Fin n) : 0 ≤ objDim (S i) (S' i) :=
    (objDim_pos (S' i) (have := hS i; id_ne_zero _)).le
  refine (Finset.sum_congr rfl fun i _ ↦
    traceForm_insert (S := S) (S' := S') (d' := d') hz i _ _ k ψ k₁ ψ₁).trans ?_
  simp only [weight_mul (hi _) hD, trace, Preadditive.sum_comp, Preadditive.comp_sum,
    Linear.smul_comp, Linear.comp_smul, whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul, map_sum,
    map_smul, smul_eq_mul, Finset.mul_sum, Complex.ofReal_mul, mul_assoc]

omit [∀ i, ExactPairing (S i) (S' i)] [∀ i, IsStandard (S i) (S' i)] in
/-- The trace through the zero morphism is zero. -/
private theorem unitScalar_trace_zero {a b : C} (f : d ⟶ a) (g : b ⟶ d) :
    unitScalar (trace d d' (f ≫ (0 : a ⟶ b) ≫ g)) = 0 := by
  simp [trace]

omit [∀ i, ExactPairing (S i) (S' i)] [∀ i, IsStandard (S i) (S' i)] in
/-- The trace through a multiple of the identity of `a`, with the constants of two insertions of one
puncture. -/
private theorem unitScalar_trace_smul {a X : C} (a' : C) [ExactPairing a a'] {s : ℝ} (hs : 0 < s)
    (k k₁ : a ⟶ X) (ψ ψ₁ : d ⟶ a) :
    ((√s * √s : ℝ) : ℂ) * unitScalar (trace d d'
        (ψ₁ ≫ (((s : ℂ)⁻¹ * traceForm a' (𝟙 a) (k₁ ≫ k†)) • 𝟙 a) ≫ ψ†)) =
      traceForm a' k k₁ * traceForm d' ψ ψ₁ := by
  have h : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [Real.mul_self_sqrt hs.le]
  simp only [traceForm, trace, DaggerCategory.dagger_id, Category.comp_id, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, MonoidalLinear.whiskerLeft_smul, map_smul, smul_eq_mul]
  field_simp

end Inner

variable [IsStandard d d'] {m : ℕ} (Z : Fin m → (Center.isUnitary C).FullSubcategory)
  (Z' : Fin m → C) [∀ i, ExactPairing (Z i).obj.1 (Z' i)] [∀ i, IsStandard (Z i).obj.1 (Z' i)]
  (hZ : ∀ i, Simple (Z i)) (hZinj : ∀ i j, Nonempty (Z i ≅ Z j) → i = j)
  (hZall : ∀ z : (Center.isUnitary C).FullSubcategory, Simple z → ∃ i, Nonempty (z ≅ Z i))

-- The interface asks for a standard pairing of `d`; the proof does not use it.
set_option linter.unusedSectionVars false in
include hS hinj hall hZ hZinj in
/-- The insertion of pairwise non-isomorphic simple objects of the unitary centre is isometric.
`module: seam-path-unitary.isometric` -/
theorem inner_seamMap (X : C)
    (x y : PiLp 2 fun i ↦ HomSpace (Z i).obj.1 (Z' i) X ⊗[ℂ] HomSpace d d' (Z i).obj.1) :
    inner ℂ (seamMap S S' d d' (fun i ↦ (Z i).obj) Z' X x)
      (seamMap S S' d d' (fun i ↦ (Z i).obj) Z' X y) = inner ℂ x y := by
  have key (l r : Fin m) (x : HomSpace (Z l).obj.1 (Z' l) X ⊗[ℂ] HomSpace d d' (Z l).obj.1)
      (y : HomSpace (Z r).obj.1 (Z' r) X ⊗[ℂ] HomSpace d d' (Z r).obj.1) (h : l ≠ r) :
      inner ℂ (seamInsert S S' d d' (Z l).obj (Z' l) X x)
        (seamInsert S S' d d' (Z r).obj (Z' r) X y) = 0 := by
    induction x using TensorProduct.inductionOn with
    | add x x' hx hx' => rw [map_add, inner_add_left, hx, hx', add_zero]
    | tmul k ψ =>
      induction y using TensorProduct.inductionOn with
      | add y y' hy hy' => rw [map_add, inner_add_right, hy, hy', add_zero]
      | tmul k₁ ψ₁ =>
        refine (inner_seamInsert_tmul hS (Z l).property (Z' l) (Z' r) k ψ k₁ ψ₁).trans ?_
        rw [sum_slab_eq_zero S S' hS hinj hall (hZ r) (hZ l) fun e ↦ h (hZinj r l e).symm]
        exact (congrArg _ (unitScalar_trace_zero (d := d) (d' := d') ψ₁ _)).trans (mul_zero _)
  have key' (l : Fin m) (x y : HomSpace (Z l).obj.1 (Z' l) X ⊗[ℂ] HomSpace d d' (Z l).obj.1) :
      inner ℂ (seamInsert S S' d d' (Z l).obj (Z' l) X x)
        (seamInsert S S' d d' (Z l).obj (Z' l) X y) = inner ℂ x y := by
    induction x using TensorProduct.inductionOn with
    | add x x' hx hx' => rw [map_add, inner_add_left, hx, hx', inner_add_left]
    | tmul k ψ =>
      induction y using TensorProduct.inductionOn with
      | add y y' hy hy' => rw [map_add, inner_add_right, hy, hy', inner_add_right]
      | tmul k₁ ψ₁ =>
        refine (inner_seamInsert_tmul hS (Z l).property (Z' l) (Z' l) k ψ k₁ ψ₁).trans ?_
        rw [sum_slab_self S S' hS hinj hall (hZ l) (Z' l), TensorProduct.inner_tmul]
        exact unitScalar_trace_smul (Z' l) (objDim_pos (Z' l) (id_ne_zero_of_simple (hZ l)))
          k k₁ ψ ψ₁
  have hsum (x) : seamMap S S' d d' (fun i ↦ (Z i).obj) Z' X x =
      ∑ i, seamInsert S S' d d' (Z i).obj (Z' i) X (x i) := by
    rw [seamMap, LinearMap.sum_apply]; rfl
  rw [hsum, hsum, sum_inner]
  refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans (PiLp.inner_apply x y).symm
  rw [inner_sum, Finset.sum_eq_single l (fun r _ hr ↦ key l r _ _ hr.symm) (by simp), key']

include hS hinj hall hZ hZinj hZall in
/-- The insertion of all simple objects of the unitary centre is unitary.
`module: seam-path-unitary.unitary` -/
theorem exists_seamMap_unitary (X : C) :
    ∃ Ψ : (PiLp 2 fun i ↦ HomSpace (Z i).obj.1 (Z' i) X ⊗[ℂ] HomSpace d d' (Z i).obj.1) ≃ₗᵢ[ℂ]
        SeamSpace S S' d d' X,
      ∀ x, Ψ x = seamMap S S' d d' (fun i ↦ (Z i).obj) Z' X x := by
  let Ψ := (seamMap S S' d d' (fun i ↦ (Z i).obj) Z' X).isometryOfInner
    (inner_seamMap S S' hS hinj hall d d' Z Z' hZ hZinj X)
  refine ⟨Ψ.toLinearIsometryEquiv ?_, fun x ↦ rfl⟩
  rw [(WithLp.linearEquiv 2 ℂ _).finrank_eq, (WithLp.linearEquiv 2 ℂ _).finrank_eq,
    Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  simp only [Module.finrank_tensorProduct]
  exact (sum_finrank_seam S hS hinj hall Z hZ hZinj hZall d X).symm

end Center

end CategoryTheory
