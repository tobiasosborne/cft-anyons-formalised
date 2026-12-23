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
  have hj := objDim_pos (S j) (S' j)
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
      (haveI := hS i; (objDim_pos (S i) (S' i)).le) (objDim_pos (S j) (S' j))).trans
    (seamInsert_apply S S' d d' z z' (bend ℂ z Y Y' V k) ψ j).symm)
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦
    congrArg (fun g : d ⊗ S i ⟶ S i ⊗ Y ⊗ V ↦
      ((√(objDim (S i) (S' i) / objDim (S j) (S' j)) : ℝ) : ℂ) •
        (d ◁ γ i l ⊗≫ g ▷ Y ⊗≫ (γ i l)† ▷ (V ⊗ Y)))
      (seamInsert_apply S S' d d' z z' k ψ i)

include hS hinj hall in
/-- The seam move is unitary. `module: seam-move.unitary` -/
theorem seamMove_unitary [IsStandard d d'] (Y V : C) :
    Function.Bijective (seamMove S S' d d' Y V) ∧
      ∀ f g, inner ℂ (seamMove S S' d d' Y V f) (seamMove S S' d d' Y V g) = inner ℂ f g := by
  sorry

include hS hinj hall in
/-- The moves of two strands compose to the move of their tensor product.
`module: seam-move.compose` -/
theorem seamMove_seamMove [IsStandard d d'] (X Y V : C) (f : SeamSpace S S' d d' (X ⊗ Y ⊗ V)) :
    seamPost S S' d d' (α_ V X Y).hom (seamMove S S' d d' Y (V ⊗ X)
        (seamPost S S' d d' (α_ Y V X).hom (seamMove S S' d d' X (Y ⊗ V) f))) =
      seamMove S S' d d' (X ⊗ Y) V (seamPost S S' d d' (α_ X Y V).inv f) := by
  sorry

include hS hinj hall in
/-- The turn of the ring with a seam is unitary. `module: seam-move.turn_unitary` -/
theorem seamTurn_unitary [IsStandard d d'] (Y : C) (M : ℕ) :
    LinearMap.adjoint (seamTurn S S' d d' Y M) ∘ₗ seamTurn S S' d d' Y M = LinearMap.id ∧
      seamTurn S S' d d' Y M ∘ₗ LinearMap.adjoint (seamTurn S S' d d' Y M) = LinearMap.id := by
  sorry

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
  sorry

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
  sorry

end CategoryTheory
