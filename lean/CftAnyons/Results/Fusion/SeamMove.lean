/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Fusion.RingRotation
public import CftAnyons.Defs.RingHamiltonian
public import CftAnyons.Results.Fusion.SeamPath
public import CftAnyons.Results.Fusion.SeamMove.FusionTrace
public import CftAnyons.ForMathlib.OrthonormalBasisSesquilinear

/-!
# The seam move is the bend round the puncture

Module `seam-move`. The move of a strand of the word across the seam acts on the block of a puncture
`z` as the bend map of `z`. So the turn of the ring with a seam is the inverse rotation of the
punctured ring, its full turn is the inverse twist, and its Hamiltonian is the Hamiltonian of the
punctured ring.

## Main results

* `CategoryTheory.seamMove_apply_eq_sum`: the seam move with any isometric fusion basis.
* `CategoryTheory.Center.seamMove_seamInsert`: the seam move on the block of a puncture.
* `CategoryTheory.seamSpace_hom_ext`: the insertions of punctures span the states of the ring.
* `CategoryTheory.seamMove_unitary`, `CategoryTheory.seamMove_seamMove`: it is unitary, and the
  moves of two strands compose to the move of their tensor product.
* `CategoryTheory.Center.seamTurn_seamInsert`, `CategoryTheory.Center.seamTurn_pow_seamInsert`,
  `CategoryTheory.Center.seamHamiltonian_seamInsert`: the turn, the full turn and the Hamiltonian.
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

section Expand

variable {d} {a b Y V : C} (g : d ⊗ a ⟶ a ⊗ Y ⊗ V)

private theorem move_dagger_add (x x' y : b ⟶ a ⊗ Y) :
    d ◁ y ⊗≫ g ▷ Y ⊗≫ (x + x')† ▷ (V ⊗ Y) =
      d ◁ y ⊗≫ g ▷ Y ⊗≫ x† ▷ (V ⊗ Y) + d ◁ y ⊗≫ g ▷ Y ⊗≫ x'† ▷ (V ⊗ Y) := by
  simp [monoidalComp]

private theorem move_dagger_smul (r : ℂ) (x y : b ⟶ a ⊗ Y) :
    d ◁ y ⊗≫ g ▷ Y ⊗≫ (r • x)† ▷ (V ⊗ Y) =
      (starRingEnd ℂ) r • (d ◁ y ⊗≫ g ▷ Y ⊗≫ x† ▷ (V ⊗ Y)) := by
  simp [monoidalComp]

private theorem move_basis_add (x y y' : b ⟶ a ⊗ Y) :
    d ◁ (y + y') ⊗≫ g ▷ Y ⊗≫ x† ▷ (V ⊗ Y) =
      d ◁ y ⊗≫ g ▷ Y ⊗≫ x† ▷ (V ⊗ Y) + d ◁ y' ⊗≫ g ▷ Y ⊗≫ x† ▷ (V ⊗ Y) := by
  simp [monoidalComp]

private theorem move_basis_smul (r : ℂ) (x y : b ⟶ a ⊗ Y) :
    d ◁ (r • y) ⊗≫ g ▷ Y ⊗≫ x† ▷ (V ⊗ Y) = r • (d ◁ y ⊗≫ g ▷ Y ⊗≫ x† ▷ (V ⊗ Y)) := by
  simp [monoidalComp]

private theorem move_smul_middle (r : ℂ) (x y : b ⟶ a ⊗ Y) :
    d ◁ y ⊗≫ (r • g) ▷ Y ⊗≫ x† ▷ (V ⊗ Y) = r • (d ◁ y ⊗≫ g ▷ Y ⊗≫ x† ▷ (V ⊗ Y)) := by
  simp [monoidalComp]

omit [Preadditive C] [Linear ℂ C] [IsUnitaryFusionCategory C] in
/-- A fusion vertex passes the puncture, so the strand that crosses the seam winds round it. -/
private theorem move_insert (z : Center C) (ψ : d ⟶ z.1) (k : z.1 ⟶ Y ⊗ V) (x : b ⟶ a ⊗ Y) :
    d ◁ x ⊗≫ (ψ ▷ a ≫ (z.2.β a).hom ≫ a ◁ k) ▷ Y ⊗≫ x† ▷ (V ⊗ Y) =
      (ψ ▷ b ≫ (z.2.β b).hom) ≫ (x ▷ z.1 ⊗≫
        a ◁ ((z.2.β Y).inv ≫ k ▷ Y ≫ (α_ Y V Y).hom) ⊗≫ x† ▷ (V ⊗ Y)) := by
  have h : z.1 ◁ x ⊗≫ (z.2.β a).hom ▷ Y ⊗≫ a ◁ (z.2.β Y).hom ⊗≫ 𝟙 ((a ⊗ Y) ⊗ z.1) =
      (z.2.β b).hom ≫ x ▷ z.1 := by
    rw [← z.2.naturality, HalfBraiding.monoidal]; monoidal
  calc
    _ = (d ◁ x ≫ ψ ▷ (a ⊗ Y)) ⊗≫ (z.2.β a).hom ▷ Y ⊗≫ a ◁ (𝟙 (z.1 ⊗ Y)) ⊗≫ a ◁ k ▷ Y ⊗≫
          x† ▷ (V ⊗ Y) := by monoidal
    _ = ψ ▷ b ≫ (z.1 ◁ x ⊗≫ (z.2.β a).hom ▷ Y ⊗≫ a ◁ (z.2.β Y).hom ⊗≫ 𝟙 ((a ⊗ Y) ⊗ z.1)) ⊗≫
          a ◁ (z.2.β Y).inv ⊗≫ a ◁ k ▷ Y ⊗≫ x† ▷ (V ⊗ Y) := by
      rw [whisker_exchange, ← Iso.hom_inv_id (z.2.β Y)]; monoidal
    _ = _ := by rw [h]; monoidal

/-- The weights of the seam move and of the insertion combine to the weight of the fusion trace. -/
private theorem weight_eq {a b : ℝ} (e D : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    √(a / b) * (√(a * e) / D) = √(b * e) / D * (a / b) := by
  have h : a / b = √a * √a / (√b * √b) := by rw [Real.mul_self_sqrt ha, Real.mul_self_sqrt hb.le]
  have hb' := (Real.sqrt_pos.2 hb).ne'
  rw [Real.sqrt_div ha, Real.sqrt_mul ha, Real.sqrt_mul hb.le, h, mul_div_assoc, mul_div_assoc]
  generalize √e / D = t
  field_simp

variable {S S'} in
include hS hinj hall in
/-- The seam move of an insertion, for one component, by the fusion trace. -/
private theorem sum_move_insert (z : Center C) (Y Y' V : C) [ExactPairing Y Y'] [IsStandard Y Y']
    (k : z.1 ⟶ Y ⊗ V) (ψ : d ⟶ z.1) (j : Fin n) {K : Fin n → Type} [∀ i, Fintype (K i)]
    (γ : ∀ i, K i → (S j ⟶ S i ⊗ Y))
    (hγ : ∀ i (x : S j ⟶ S i ⊗ Y), ∑ k, (x ≫ (γ i k)†) ≫ γ i k = x) (r : Fin n → ℝ) (t : ℝ)
    (hr : ∀ i, √(objDim (S i) (S' i) / objDim (S j) (S' j)) * r i =
      t * (objDim (S i) (S' i) / objDim (S j) (S' j))) :
    ∑ i, ∑ l, ((√(objDim (S i) (S' i) / objDim (S j) (S' j)) : ℝ) : ℂ) •
        (d ◁ γ i l ⊗≫ ((r i : ℂ) • (ψ ▷ S i ≫ (z.2.β (S i)).hom ≫ S i ◁ k)) ▷ Y ⊗≫
          (γ i l)† ▷ (V ⊗ Y)) =
      (t : ℂ) • (ψ ▷ S j ≫ (z.2.β (S j)).hom ≫ S j ◁ bend ℂ z Y Y' V k) := by
  have h := (sum_fusion_trace (S' := S') hS hinj hall Y' j γ hγ
    ((z.2.β Y).inv ≫ k ▷ Y ≫ (α_ Y V Y).hom)).trans
      (congrArg (S j ◁ ·) (Eq.trans (by monoidal) (partialTrace_braid z Y Y' V k)))
  rw [← h, ← Category.assoc]
  simp only [Preadditive.comp_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [move_smul_middle, move_insert, Linear.comp_smul, smul_smul, smul_smul, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, hr]

end Expand

omit [∀ i, IsStandard (S i) (S' i)] in
include hS in
/-- The seam move written with any family of isometric fusion bases.
`module: seam-move.formula` -/
theorem seamMove_apply_eq_sum (Y V : C) (j : Fin n) {K : Fin n → Type} [∀ i, Fintype (K i)]
    [∀ i, DecidableEq (K i)] (γ : ∀ i, K i → (S j ⟶ S i ⊗ Y))
    (hγ : ∀ i k l, γ i k ≫ (γ i l)† = if k = l then 𝟙 (S j) else 0)
    (hγ' : ∀ i (x : S j ⟶ S i ⊗ Y), ∑ k, (x ≫ (γ i k)†) ≫ γ i k = x)
    (f : SeamSpace S S' d d' (Y ⊗ V)) :
    (seamMove S S' d d' Y V f j : d ⊗ S j ⟶ S j ⊗ V ⊗ Y) =
      ∑ i, ∑ k, ((√(objDim (S i) (S' i) / objDim (S j) (S' j)) : ℝ) : ℂ) •
        (d ◁ γ i k ⊗≫ (f i : d ⊗ S i ⟶ S i ⊗ Y ⊗ V) ▷ Y ⊗≫ (γ i k)† ▷ (V ⊗ Y)) := by
  change (∑ i, ∑ k, ((√(objDim (S i) (S' i) * objDim (S j) (S' j)) : ℝ) : ℂ) •
    (d ◁ (stdOrthonormalBasis ℂ (HomSpace (S j) (S' j) (S i ⊗ Y)) k : S j ⟶ S i ⊗ Y) ⊗≫
      (f i : d ⊗ S i ⟶ S i ⊗ Y ⊗ V) ▷ Y ⊗≫
      (stdOrthonormalBasis ℂ (HomSpace (S j) (S' j) (S i ⊗ Y)) k : S j ⟶ S i ⊗ Y)† ▷ (V ⊗ Y)) :
    d ⊗ S j ⟶ S j ⊗ V ⊗ Y) = _
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have := hS j
  let b := stdOrthonormalBasis ℂ (HomSpace (S j) (S' j) (S i ⊗ Y))
  let r : ℝ := (√(objDim (S j) (S' j)))⁻¹
  have hj := objDim_pos_of_simple (X := S j) (S' j)
  have hj' : (objDim (S j) (S' j) : ℂ) ≠ 0 := by exact_mod_cast hj.ne'
  have hr : (r : ℂ) * r * objDim (S j) (S' j) = 1 := by
    have : r * r * objDim (S j) (S' j) = 1 := by
      simp only [r]
      rw [← mul_inv, Real.mul_self_sqrt hj.le, inv_mul_cancel₀ hj.ne']
    exact_mod_cast this
  let g (k : K i) : HomSpace (S j) (S' j) (S i ⊗ Y) := γ i k
  let e (k : K i) : HomSpace (S j) (S' j) (S i ⊗ Y) := (r : ℂ) • g k
  have he : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro k l
    have h := comp_dagger_eq_smul_id (S' j) (γ i k) (γ i l)
    rw [hγ] at h
    have h₁ : traceForm (S' j) (γ i k) (γ i l) =
        if k = l then (objDim (S j) (S' j) : ℂ) else 0 := by
      by_cases hkl : k = l
      · rw [ite_eq_left hkl.symm, eq_comm, ← sub_eq_zero] at h
        nth_rw 2 [← one_smul ℂ (𝟙 (S j))] at h
        rw [← sub_smul, smul_eq_zero_iff_left (id_ne_zero _), sub_eq_zero, div_eq_one_iff_eq hj']
          at h
        rw [h, ite_eq_left hkl]
      · rw [ite_eq_right (Ne.symm hkl), eq_comm, smul_eq_zero_iff_left (id_ne_zero _),
          div_eq_zero_iff, or_iff_left hj'] at h
        rw [h, ite_eq_right hkl]
    calc
      _ = (r : ℂ) * ((r : ℂ) * traceForm (S' j) (γ i k) (γ i l)) := by
        change inner ℂ ((r : ℂ) • g k) ((r : ℂ) • g l) = _
        rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
        rfl
      _ = _ := by
        rw [h₁]
        split_ifs
        · rw [← mul_assoc, hr]
        · simp
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range e) := by
    rintro x -
    have hx : ∑ k, (traceForm (S' j) (γ i k) x / objDim (S j) (S' j) * (r : ℂ)⁻¹) • e k = x := by
      refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) (hγ' i x)
      have hr₀ : (r : ℂ) ≠ 0 := by rintro h; simp [h] at hr
      have h₁ (t : ℂ) : (t * (r : ℂ)⁻¹) • e k = t • g k := by
        simp only [e]
        rw [smul_smul, inv_mul_cancel_right₀ hr₀]
      refine (h₁ _).trans ?_
      rw [comp_dagger_eq_smul_id (S' j) (γ i k) x, Linear.smul_comp, Category.id_comp]
      rfl
    rw [← hx]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  let Φ : HomSpace (S j) (S' j) (S i ⊗ Y) →ₗ⋆[ℂ] HomSpace (S j) (S' j) (S i ⊗ Y) →ₗ[ℂ]
      (d ⊗ S j ⟶ S j ⊗ V ⊗ Y) :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
      (fun x y : S j ⟶ S i ⊗ Y ↦
        d ◁ y ⊗≫ (f i : d ⊗ S i ⟶ S i ⊗ Y ⊗ V) ▷ Y ⊗≫ x† ▷ (V ⊗ Y))
      (move_dagger_add _) (move_dagger_smul _) (move_basis_add _) (move_basis_smul _)
  have h := b.sum_sesquilinear_eq (OrthonormalBasis.mk he hspan) Φ
  simp only [OrthonormalBasis.coe_mk] at h
  have h₂ (k : K i) : Φ (e k) (e k) = ((r : ℂ) * r) •
      (d ◁ γ i k ⊗≫ (f i : d ⊗ S i ⟶ S i ⊗ Y ⊗ V) ▷ Y ⊗≫ (γ i k)† ▷ (V ⊗ Y)) := by
    have h₃ : Φ (e k) (e k) = ((r : ℂ) * r) • Φ (g k) (g k) := by
      simp only [e, map_smulₛₗ, LinearMap.smul_apply, smul_smul, Complex.conj_ofReal,
        RingHom.id_apply]
    exact h₃
  rw [← Finset.smul_sum, ← Finset.smul_sum]
  refine (congrArg _ h).trans ?_
  simp only [h₂]
  rw [← Finset.smul_sum, smul_smul]
  congr 1
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  simp only [r]
  have hi : 0 ≤ objDim (S i) (S' i) := (Complex.nonneg_iff.1 (traceForm_self_nonneg _ _)).1
  rw [Real.sqrt_mul hi, Real.sqrt_div hi]
  have := (Real.sqrt_pos.2 hj).ne'
  field_simp

include hS hinj hall in
/-- The seam move acts on the block of a puncture as the bend map. `module: seam-move.bend` -/
theorem Center.seamMove_seamInsert (z : Center C) (z' Y Y' V : C)
    [ExactPairing z.1 z'] [ExactPairing Y Y'] [IsStandard Y Y'] (k : z.1 ⟶ Y ⊗ V) (ψ : d ⟶ z.1) :
    seamMove S S' d d' Y V (seamInsert S S' d d' z z' (Y ⊗ V)
        ((k : HomSpace z.1 z' (Y ⊗ V)) ⊗ₜ[ℂ] (ψ : HomSpace d d' z.1))) =
      seamInsert S S' d d' z z' (V ⊗ Y)
        ((bend ℂ z Y Y' V k : HomSpace z.1 z' (V ⊗ Y)) ⊗ₜ[ℂ] (ψ : HomSpace d d' z.1)) := by
  ext j
  have hj := hS j
  choose m γ hγ hγ' using fun i ↦ exists_isometric_basis (X := S j) (S' j) (S i ⊗ Y)
  refine (seamMove_apply_eq_sum S S' hS d d' Y V j γ hγ hγ' _).trans ?_
  refine Eq.trans ?_ ((sum_move_insert hS hinj hall z Y Y' V k ψ j γ hγ' _ _ fun i ↦
    weight_eq (objDim z.1 z') √(∑ l, objDim (S l) (S' l) ^ 2)
      (haveI := hS i; (objDim_pos_of_simple (X := S i) (S' i)).le)
      (objDim_pos_of_simple (X := S j) (S' j))).trans
    (seamInsert_apply S S' d d' z z' (bend ℂ z Y Y' V k) ψ j).symm)
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦
    congrArg (fun g : d ⊗ S i ⟶ S i ⊗ Y ⊗ V ↦
      ((√(objDim (S i) (S' i) / objDim (S j) (S' j)) : ℝ) : ℂ) •
        (d ◁ γ i l ⊗≫ g ▷ Y ⊗≫ (γ i l)† ▷ (V ⊗ Y)))
      (seamInsert_apply S S' d d' z z' k ψ i)

section Span

variable [IsStandard d d']

/-- A complete family of simple objects of the unitary centre, with standard duals in `C`. -/
private theorem exists_centre_family (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] :
    ∃ (m : ℕ) (Z : Fin m → (Center.isUnitary C).FullSubcategory) (Z' : Fin m → C)
      (p : ∀ i, ExactPairing (Z i).obj.1 (Z' i)),
      (∀ i, @IsStandard _ _ _ _ (Z i).obj.1 (Z' i) (p i)) ∧ (∀ i, Simple (Z i)) ∧
      (∀ i j, Nonempty (Z i ≅ Z j) → i = j) ∧
      ∀ z : (Center.isUnitary C).FullSubcategory, Simple z → ∃ i, Nonempty (z ≅ Z i) := by
  obtain ⟨m, Z, -, -, hZ, -, hZinj, hZall⟩ := (Center.exists_simple_objects C).1
  choose Z' p hp using fun i ↦ hasStandardDuals C (Z i).obj.1
  exact ⟨m, Z, Z', p, hp, hZ, hZinj, hZall⟩

include hS hinj hall in
/-- The insertions of a complete family of simple objects of the unitary centre span. -/
private theorem seamSpace_hom_ext_family {m : ℕ} (Z : Fin m → (Center.isUnitary C).FullSubcategory)
    (Z' : Fin m → C) [∀ i, ExactPairing (Z i).obj.1 (Z' i)] [∀ i, IsStandard (Z i).obj.1 (Z' i)]
    (hZ : ∀ i, Simple (Z i)) (hZinj : ∀ i j, Nonempty (Z i ≅ Z j) → i = j)
    (hZall : ∀ z : (Center.isUnitary C).FullSubcategory, Simple z → ∃ i, Nonempty (z ≅ Z i))
    {X : C} {E : Type*} [AddCommGroup E] [Module ℂ E] {A B : SeamSpace S S' d d' X →ₗ[ℂ] E}
    (h : ∀ i (k : HomSpace (Z i).obj.1 (Z' i) X) (ψ : HomSpace d d' (Z i).obj.1),
      A (seamInsert S S' d d' (Z i).obj (Z' i) X (k ⊗ₜ[ℂ] ψ)) =
        B (seamInsert S S' d d' (Z i).obj (Z' i) X (k ⊗ₜ[ℂ] ψ))) : A = B := by
  obtain ⟨Ψ, hΨ⟩ := exists_seamMap_unitary S S' hS hinj hall d d' Z Z' hZ hZinj hZall X
  have hi (i : Fin m) : A ∘ₗ seamInsert S S' d d' (Z i).obj (Z' i) X =
      B ∘ₗ seamInsert S S' d d' (Z i).obj (Z' i) X := TensorProduct.ext' (h i)
  refine LinearMap.ext fun f ↦ ?_
  obtain ⟨x, rfl⟩ := Ψ.surjective f
  rw [hΨ, seamMap, LinearMap.sum_apply, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ LinearMap.congr_fun (hi i) _

include hS hinj hall in
/-- Two linear maps on the states of the ring with a seam agree if they agree on the insertions of
the punctures with unitary half-braiding. -/
theorem seamSpace_hom_ext {X : C} {E : Type*} [AddCommGroup E] [Module ℂ E]
    {A B : SeamSpace S S' d d' X →ₗ[ℂ] E}
    (h : ∀ (z : Center C) (_ : z.2.IsUnitary) (z' : C) [ExactPairing z.1 z'] [IsStandard z.1 z']
      (k : z.1 ⟶ X) (ψ : d ⟶ z.1),
      A (seamInsert S S' d d' z z' X ((k : HomSpace z.1 z' X) ⊗ₜ[ℂ] (ψ : HomSpace d d' z.1))) =
        B (seamInsert S S' d d' z z' X
          ((k : HomSpace z.1 z' X) ⊗ₜ[ℂ] (ψ : HomSpace d d' z.1)))) : A = B := by
  obtain ⟨m, Z, Z', _, _, hZ, hZinj, hZall⟩ := exists_centre_family C
  exact seamSpace_hom_ext_family S S' hS hinj hall d d' Z Z' hZ hZinj hZall
    fun i k ψ ↦ h (Z i).obj (Z i).property (Z' i) k ψ

end Span

private theorem inner_piLp_single {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] (i : ι) (x y : E i) :
    inner ℂ (PiLp.single 2 i x : PiLp 2 E) (PiLp.single 2 i y) = inner ℂ x y := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
  simp

private theorem inner_piLp_single_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] {i j : ι} (hij : i ≠ j)
    (x : E i) (y : E j) :
    inner ℂ (PiLp.single 2 i x : PiLp 2 E) (PiLp.single 2 j y) = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hl : l = i
  · subst hl; simp [hij]
  · simp [hl]

include hS hinj hall in
/-- The seam move is unitary. `module: seam-move.unitary` -/
theorem seamMove_unitary [IsStandard d d'] (Y V : C) :
    Function.Bijective (seamMove S S' d d' Y V) ∧
      ∀ f g, inner ℂ (seamMove S S' d d' Y V f) (seamMove S S' d d' Y V g) = inner ℂ f g := by
  obtain ⟨Y', _, _⟩ := hasStandardDuals C Y
  obtain ⟨m, Z, Z', _, _, hZ, hZinj, hZall⟩ := exists_centre_family C
  have hb (i : Fin m) := bend_unitary (Z i).obj (Z i).property (Z' i) Y Y' V
  have hT (i : Fin m) (k : (Z i).obj.1 ⟶ Y ⊗ V) (ψ : d ⟶ (Z i).obj.1) :=
    seamMove_seamInsert S S' hS hinj hall d d' (Z i).obj (Z' i) Y Y' V k ψ
  have hin (W : C) (i j : Fin m)
      (x : HomSpace (Z i).obj.1 (Z' i) W ⊗[ℂ] HomSpace d d' (Z i).obj.1)
      (y : HomSpace (Z j).obj.1 (Z' j) W ⊗[ℂ] HomSpace d d' (Z j).obj.1) :
      inner ℂ (seamInsert S S' d d' (Z i).obj (Z' i) W x)
        (seamInsert S S' d d' (Z j).obj (Z' j) W y) =
      inner ℂ (PiLp.single 2 i x : PiLp 2 fun i ↦
        HomSpace (Z i).obj.1 (Z' i) W ⊗[ℂ] HomSpace d d' (Z i).obj.1) (PiLp.single 2 j y) := by
    rw [← inner_seamMap S S' hS hinj hall d d' Z Z' hZ hZinj W]
    exact (congrArg₂ (inner ℂ) (seamMap_single S S' d d' (fun i ↦ (Z i).obj) Z' W i x)
      (seamMap_single S S' d d' (fun i ↦ (Z i).obj) Z' W j y)).symm
  have hiso : ∀ f g, inner ℂ (seamMove S S' d d' Y V f) (seamMove S S' d d' Y V g) =
      inner ℂ f g := by
    have h₁ (i j : Fin m) (k : HomSpace (Z i).obj.1 (Z' i) (Y ⊗ V)) (ψ : HomSpace d d' (Z i).obj.1)
        (l : HomSpace (Z j).obj.1 (Z' j) (Y ⊗ V)) (φ : HomSpace d d' (Z j).obj.1) :
        inner ℂ (seamMove S S' d d' Y V (seamInsert S S' d d' (Z i).obj (Z' i) _ (k ⊗ₜ[ℂ] ψ)))
          (seamMove S S' d d' Y V (seamInsert S S' d d' (Z j).obj (Z' j) _ (l ⊗ₜ[ℂ] φ))) =
        inner ℂ (seamInsert S S' d d' (Z i).obj (Z' i) _ (k ⊗ₜ[ℂ] ψ))
          (seamInsert S S' d d' (Z j).obj (Z' j) _ (l ⊗ₜ[ℂ] φ)) := by
      refine (congrArg₂ (inner ℂ) (hT i k ψ) (hT j l φ)).trans ?_
      rw [hin, hin]
      by_cases hij : i = j
      · subst hij
        rw [inner_piLp_single, inner_piLp_single]
        have ht (W : C) (a b : HomSpace (Z i).obj.1 (Z' i) W) :
            inner ℂ (a ⊗ₜ[ℂ] ψ) (b ⊗ₜ[ℂ] φ) = inner ℂ a b * inner ℂ ψ φ :=
          TensorProduct.inner_tmul ..
        have hkl : inner ℂ (E := HomSpace (Z i).obj.1 (Z' i) (V ⊗ Y)) (bend ℂ (Z i).obj Y Y' V k)
            (bend ℂ (Z i).obj Y Y' V l) = inner ℂ k l := (hb i).2 k l
        exact (ht _ _ _).trans ((congrArg (· * inner ℂ ψ φ) hkl).trans (ht _ k l).symm)
      · rw [inner_piLp_single_of_ne hij, inner_piLp_single_of_ne hij]
    have h₂ (f) (j : Fin m) (l : HomSpace (Z j).obj.1 (Z' j) (Y ⊗ V))
        (φ : HomSpace d d' (Z j).obj.1) :
        inner ℂ (seamMove S S' d d' Y V (seamInsert S S' d d' (Z j).obj (Z' j) _ (l ⊗ₜ[ℂ] φ)))
          (seamMove S S' d d' Y V f) =
        inner ℂ (seamInsert S S' d d' (Z j).obj (Z' j) _ (l ⊗ₜ[ℂ] φ)) f :=
      LinearMap.congr_fun (seamSpace_hom_ext_family S S' hS hinj hall d d' Z Z' hZ hZinj hZall
        (A := (innerₛₗ ℂ (seamMove S S' d d' Y V
          (seamInsert S S' d d' (Z j).obj (Z' j) _ (l ⊗ₜ[ℂ] φ)))) ∘ₗ seamMove S S' d d' Y V)
        (B := innerₛₗ ℂ (seamInsert S S' d d' (Z j).obj (Z' j) _ (l ⊗ₜ[ℂ] φ)))
        fun i k ψ ↦ h₁ j i l φ k ψ) f
    intro f g
    refine LinearMap.congr_fun (seamSpace_hom_ext_family S S' hS hinj hall d d' Z Z' hZ hZinj hZall
      (A := (innerₛₗ ℂ (seamMove S S' d d' Y V f)) ∘ₗ seamMove S S' d d' Y V)
      (B := innerₛₗ ℂ f) fun j l φ ↦ ?_) g
    exact (inner_conj_symm _ _).symm.trans
      ((congrArg (starRingEnd ℂ) (h₂ f j l φ)).trans (inner_conj_symm _ _))
  refine ⟨⟨fun f g hfg ↦ ?_, ?_⟩, hiso⟩
  · rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ), ← hiso, map_sub, sub_eq_zero.2 hfg,
      inner_zero_left]
  · rw [← LinearMap.range_eq_top, ← Submodule.ker_mkQ (LinearMap.range _), LinearMap.ker_eq_top]
    refine seamSpace_hom_ext_family S S' hS hinj hall d d' Z Z' hZ hZinj hZall fun i k ψ ↦ ?_
    obtain ⟨l, hl⟩ := (hb i).1.2 k
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨_, (hT i l ψ).trans ?_⟩
    rw [hl]

include hS hinj hall in
/-- The moves of two strands compose to the move of their tensor product.
`module: seam-move.compose` -/
theorem seamMove_seamMove [IsStandard d d'] (X Y V : C) (f : SeamSpace S S' d d' (X ⊗ Y ⊗ V)) :
    seamPost S S' d d' (α_ V X Y).hom (seamMove S S' d d' Y (V ⊗ X)
        (seamPost S S' d d' (α_ Y V X).hom (seamMove S S' d d' X (Y ⊗ V) f))) =
      seamMove S S' d d' (X ⊗ Y) V (seamPost S S' d d' (α_ X Y V).inv f) := by
  obtain ⟨X', _, _⟩ := hasStandardDuals C X
  obtain ⟨Y', _, _⟩ := hasStandardDuals C Y
  have : IsStandard (X ⊗ Y) (Y' ⊗ X') := isStandard_tensor
  refine LinearMap.congr_fun (seamSpace_hom_ext S S' hS hinj hall d d'
    (A := seamPost S S' d d' (α_ V X Y).hom ∘ₗ seamMove S S' d d' Y (V ⊗ X) ∘ₗ
      seamPost S S' d d' (α_ Y V X).hom ∘ₗ seamMove S S' d d' X (Y ⊗ V))
    (B := seamMove S S' d d' (X ⊗ Y) V ∘ₗ seamPost S S' d d' (α_ X Y V).inv)
    fun z hz z' _ _ k ψ ↦ ?_) f
  simp only [LinearMap.comp_apply]
  rw [seamMove_seamInsert S S' hS hinj hall d d' z z' X X', seamPost_seamInsert,
    seamMove_seamInsert S S' hS hinj hall d d' z z' Y Y', seamPost_seamInsert, seamPost_seamInsert,
    seamMove_seamInsert S S' hS hinj hall d d' z z' (X ⊗ Y) (Y' ⊗ X'),
    bend_bend z hz X X' Y Y' V k]

omit [∀ i, IsStandard (S i) (S' i)] in
/-- A unitary isomorphism of words acts isometrically. -/
private theorem inner_seamPost {X X₁ : C} {u : X ≅ X₁} (hu : u.IsUnitary)
    (f g : SeamSpace S S' d d' X) :
    inner ℂ (seamPost S S' d d' u.hom f) (seamPost S S' d d' u.hom g) = inner ℂ f g := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦
    traceForm_comp_hom (S' i ⊗ d') (hu.whiskerLeft (S i)) (f i : d ⊗ S i ⟶ S i ⊗ X) (g i)

include hS hinj hall in
/-- The turn of the ring with a seam is unitary. `module: seam-move.turn_unitary` -/
theorem seamTurn_unitary [IsStandard d d'] (Y : C) (M : ℕ) :
    LinearMap.adjoint (seamTurn S S' d d' Y M) ∘ₗ seamTurn S S' d d' Y M = LinearMap.id ∧
      seamTurn S S' d d' Y M ∘ₗ LinearMap.adjoint (seamTurn S S' d d' Y M) = LinearMap.id := by
  have hT : ∀ f g, inner ℂ (seamTurn S S' d d' Y M f) (seamTurn S S' d d' Y M g) =
      inner ℂ f g := by
    cases M with
    | zero => exact fun f g ↦ rfl
    | succ m =>
      intro f g
      have hu : (whiskerLeftIso (tensorPow Y m) (ρ_ Y).symm ≪≫
          tensorPowIso Y (n := 1) rfl).IsUnitary :=
        ((DaggerMonoidal.rightUnitor_isUnitary Y).symm.whiskerLeft _).trans
          (tensorPowIso_isUnitary Y (n := 1) rfl)
      exact (inner_seamPost S S' d d' hu _ _).trans
        ((seamMove_unitary S S' hS hinj hall d d' Y (tensorPow Y m)).2 f g)
  have h : LinearMap.adjoint (seamTurn S S' d d' Y M) * seamTurn S S' d d' Y M = 1 := by
    refine LinearMap.ext fun g ↦ ext_inner_left ℂ fun f ↦ ?_
    exact (LinearMap.adjoint_inner_right _ _ _).trans (hT f g)
  exact ⟨h, mul_eq_one_comm.1 h⟩

include hS hinj hall in
/-- The turn of the ring with a seam acts on the block of a puncture as the inverse rotation.
`module: seam-move.turn` -/
theorem Center.seamTurn_seamInsert (z : Center C) (z' Y Y' : C)
    [ExactPairing z.1 z'] [ExactPairing Y Y'] [IsStandard Y Y'] (M : ℕ) (k : z.1 ⟶ tensorPow Y M)
    (ψ : d ⟶ z.1) :
    seamTurn S S' d d' Y M (seamInsert S S' d d' z z' (tensorPow Y M)
        ((k : HomSpace z.1 z' (tensorPow Y M)) ⊗ₜ[ℂ] (ψ : HomSpace d d' z.1))) =
      seamInsert S S' d d' z z' (tensorPow Y M)
        (((ringRotation z Y Y' M).symm k : HomSpace z.1 z' (tensorPow Y M)) ⊗ₜ[ℂ]
          (ψ : HomSpace d d' z.1)) := by
  cases M with
  | zero => rfl
  | succ m =>
    rw [ringRotation_succ_symm_apply]
    refine (congrArg (seamPost S S' d d' (whiskerLeftIso (tensorPow Y m) (ρ_ Y).symm ≪≫
      tensorPowIso Y (n := 1) rfl).hom) (Center.seamMove_seamInsert S S' hS hinj hall d d' z z' Y Y'
      (tensorPow Y m) k ψ)).trans ?_
    exact seamPost_seamInsert S S' d d' z z' _ _ ψ

include hS hinj hall in
/-- The powers of the turn on the block of a puncture. -/
private theorem seamTurn_pow_seamInsert_aux (z : Center C) (z' Y Y' : C)
    [ExactPairing z.1 z'] [ExactPairing Y Y'] [IsStandard Y Y'] (M j : ℕ) (k : z.1 ⟶ tensorPow Y M)
    (ψ : d ⟶ z.1) :
    (seamTurn S S' d d' Y M ^ j) (seamInsert S S' d d' z z' (tensorPow Y M)
        ((k : HomSpace z.1 z' (tensorPow Y M)) ⊗ₜ[ℂ] (ψ : HomSpace d d' z.1))) =
      seamInsert S S' d d' z z' (tensorPow Y M)
        ((((ringRotation z Y Y' M ^ j).symm k : z.1 ⟶ tensorPow Y M) :
          HomSpace z.1 z' (tensorPow Y M)) ⊗ₜ[ℂ] (ψ : HomSpace d d' z.1)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, seamTurn_seamInsert S S' hS hinj hall d d' z z' Y Y']
    rw [pow_succ]
    rfl

include hS hinj hall in
/-- The full turn of the ring with a seam acts on the block of a puncture as the inverse twist.
`module: seam-move.full_turn` -/
theorem Center.seamTurn_pow_seamInsert (z : Center C) (hz : z.2.IsUnitary) (z' Y : C)
    [ExactPairing z.1 z'] [IsStandard z.1 z'] (M : ℕ) (hM : 0 < M) (k : z.1 ⟶ tensorPow Y M)
    (ψ : d ⟶ z.1) :
    (seamTurn S S' d d' Y M ^ M) (seamInsert S S' d d' z z' (tensorPow Y M)
        ((k : HomSpace z.1 z' (tensorPow Y M)) ⊗ₜ[ℂ] (ψ : HomSpace d d' z.1))) =
      seamInsert S S' d d' z z' (tensorPow Y M)
        ((inverseTwist z z' ≫ k : HomSpace z.1 z' (tensorPow Y M)) ⊗ₜ[ℂ]
          (ψ : HomSpace d d' z.1)) := by
  obtain ⟨Y', _, _⟩ := hasStandardDuals C Y
  have h := inverseTwist_comp_ringRotation_pow z hz z' Y Y' M hM
    ((ringRotation z Y Y' M ^ M).symm k)
  rw [LinearEquiv.apply_symm_apply] at h
  rw [seamTurn_pow_seamInsert_aux S S' hS hinj hall d d' z z' Y Y', h]

include hS hinj hall in
/-- The powers of the adjoint of the turn on the block of a puncture. -/
private theorem adjoint_seamTurn_pow_seamInsert [IsStandard d d'] (z : Center C) (z' Y Y' : C)
    [ExactPairing z.1 z'] [ExactPairing Y Y'] [IsStandard Y Y'] (M j : ℕ) (k : z.1 ⟶ tensorPow Y M)
    (ψ : d ⟶ z.1) :
    (LinearMap.adjoint (seamTurn S S' d d' Y M) ^ j) (seamInsert S S' d d' z z' (tensorPow Y M)
        ((k : HomSpace z.1 z' (tensorPow Y M)) ⊗ₜ[ℂ] (ψ : HomSpace d d' z.1))) =
      seamInsert S S' d d' z z' (tensorPow Y M)
        ((((ringRotation z Y Y' M ^ j) k : z.1 ⟶ tensorPow Y M) :
          HomSpace z.1 z' (tensorPow Y M)) ⊗ₜ[ℂ] (ψ : HomSpace d d' z.1)) := by
  have hT : LinearMap.adjoint (seamTurn S S' d d' Y M) * seamTurn S S' d d' Y M = 1 :=
    (seamTurn_unitary S S' hS hinj hall d d' Y M).1
  have hj : LinearMap.adjoint (seamTurn S S' d d' Y M) ^ j * seamTurn S S' d d' Y M ^ j = 1 :=
    pow_mul_pow_eq_one j hT
  have h := seamTurn_pow_seamInsert_aux S S' hS hinj hall d d' z z' Y Y' M j
    ((ringRotation z Y Y' M ^ j) k) ψ
  rw [LinearEquiv.symm_apply_apply] at h
  rw [← h]
  exact LinearMap.congr_fun hj _

include hS hinj hall in
/-- The Hamiltonian of the ring with a seam acts on the block of a puncture as the Hamiltonian of
the punctured ring. `module: seam-move.hamiltonian` -/
theorem Center.seamHamiltonian_seamInsert [IsStandard d d'] (z : Center C)
    (z' Y Y' : C) [ExactPairing z.1 z'] [ExactPairing Y Y'] [IsStandard Y Y'] {k m M : ℕ}
    (h : k + m = M) (B : tensorPow Y k ⟶ tensorPow Y k) (x : z.1 ⟶ tensorPow Y M) (ψ : d ⟶ z.1) :
    seamHamiltonian S S' d d' Y h B (seamInsert S S' d d' z z' (tensorPow Y M)
        ((x : HomSpace z.1 z' (tensorPow Y M)) ⊗ₜ[ℂ] (ψ : HomSpace d d' z.1))) =
      seamInsert S S' d d' z z' (tensorPow Y M)
        ((ringHamiltonian z Y Y' h B x : HomSpace z.1 z' (tensorPow Y M)) ⊗ₜ[ℂ]
          (ψ : HomSpace d d' z.1)) := by
  rw [seamHamiltonian, ringHamiltonian, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    (map_sum ((seamInsert S S' d d' z z' (tensorPow Y M)) ∘ₗ
      (TensorProduct.mk ℂ (HomSpace z.1 z' (tensorPow Y M)) (HomSpace d d' z.1)).flip ψ)
      (fun j : ℕ ↦ (arcOp z Y Y' h j B x : HomSpace z.1 z' (tensorPow Y M)))
      (Finset.range M)).symm
  simp only [LinearMap.comp_apply]
  rw [seamTurn_pow_seamInsert_aux S S' hS hinj hall d d' z z' Y Y', seamPost_seamInsert,
    adjoint_seamTurn_pow_seamInsert S S' hS hinj hall d d' z z' Y Y']
  have e : arcOp z Y Y' h j B x = (ringRotation z Y Y' M ^ j)
      ((ringRotation z Y Y' M ^ j).symm x ≫ (tensorPowIso Y h).inv ≫ B ▷ tensorPow Y m ≫
        (tensorPowIso Y h).hom) := by
    rw [arcOp_apply, zpow_neg, zpow_natCast]
    rfl
  rw [← e]
  rfl

end CategoryTheory
