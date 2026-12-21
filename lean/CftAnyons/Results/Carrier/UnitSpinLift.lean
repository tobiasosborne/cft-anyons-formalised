/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Carrier.UnitCodeRing
public import CftAnyons.Results.Fusion.LatticeAnnulus
public import CftAnyons.Results.Fusion.RingLocality
public import CftAnyons.Results.Fusion.SphericalTrace

/-!
# Lifts of spin matrices

A matrix on the unit words lifts to a gate on the ring with the same operator-norm bound.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory ExactPairing
open scoped DaggerCategory

/-- Dagger of a word lift is the lift of the conjugate transpose.
`module: unit-spin-lift.adjoint` -/
theorem dagger_wordLift {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] {X : C}
    {ι : Type*} [Fintype ι] (v : ι → (𝟙_ C ⟶ X)) (k : ℕ) (t : Matrix (Fin k → ι) (Fin k → ι) ℂ) :
    (∑ p, ∑ q, t p q • ((unitWord v k p)† ≫ unitWord v k q))† =
      ∑ p, ∑ q, t.conjTranspose p q • ((unitWord v k p)† ≫ unitWord v k q) := by
  simp only [DaggerCategory.dagger_sum, DaggerLinear.dagger_smul,
    DaggerCategory.dagger_comp, DaggerCategory.dagger_dagger, Matrix.conjTranspose_apply]
  exact Finset.sum_comm

namespace Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

@[reassoc]
private theorem unitWord_comp_dagger {X : C} {ι : Type*} [DecidableEq ι]
    {v : ι → (𝟙_ C ⟶ X)} (hv : IsUnitCopies v) (M : ℕ) (w w' : Fin M → ι) :
    unitWord v M w ≫ (unitWord v M w')† = if w = w' then 𝟙 _ else 0 := by
  induction M with
  | zero =>
    rw [unitWord_zero, unitWord_zero, ite_eq_left (Subsingleton.elim w w')]
    change (𝟙 (𝟙_ C)) ≫ (𝟙 (𝟙_ C))† = _
    simp
  | succ M ih =>
    rw [unitWord_succ, unitWord_succ]
    change ((λ_ (𝟙_ C)).inv ≫ (v (w 0) ⊗ₘ unitWord v M (Fin.tail w))) ≫
      ((λ_ (𝟙_ C)).inv ≫ (v (w' 0) ⊗ₘ unitWord v M (Fin.tail w')))† = _
    simp only [DaggerCategory.dagger_comp, DaggerCategory.dagger_leftUnitor_inv,
      DaggerCategory.dagger_tensorHom, Category.assoc, tensorHom_comp_tensorHom_assoc, ih]
    by_cases h : w 0 = w' 0
    · rw [h, hv.1]
      by_cases ht : Fin.tail w = Fin.tail w'
      · have hw : w = w' := by
          rw [← Fin.cons_self_tail w, ← Fin.cons_self_tail w', h, ht]
        simp [hw]
      · have hw : w ≠ w' := fun e ↦ ht (congrArg Fin.tail e)
        simp [ht, hw]
    · have hw : w ≠ w' := fun e ↦ h (congrFun e 0)
      simp [hv.2 _ _ h, hw]

set_option backward.isDefEq.respectTransparency false in
/-- The norm of the arc lift is bounded by the Euclidean operator norm of the matrix.
`module: unit-spin-lift.norm` -/
theorem norm_ringOp_arcOp_wordLift_le {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z : Center C) (hz : z.2.IsUnitary)
    (a' X X' : C) [ExactPairing z.1 a'] [IsStandard z.1 a'] [ExactPairing X X'] [IsStandard X X']
    {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → (𝟙_ C ⟶ X)} (hv : IsUnitCopies v)
    {k n M : ℕ} (h : k + n = M) (t : Matrix (Fin k → ι) (Fin k → ι) ℂ) (j : ℤ) :
    ‖(ringOp a' (arcOp z X X' h j
        (∑ p, ∑ q, t p q • ((unitWord v k p)† ≫ unitWord v k q))) :
        RingSpace z a' X M →L[ℂ] RingSpace z a' X M)‖ ≤
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin t)‖ := by
  classical
  let W := Fin k → ι
  let H := RingSpace z a' X M
  let D := RingSpace z a' X n
  let Y := tensorPow X n
  let S := tensorPowIso X h
  let T : tensorPow X k ⟶ tensorPow X k :=
    ∑ p, ∑ q, t p q • ((unitWord v k p)† ≫ unitWord v k q)
  let V (p : W) : Y ⟶ tensorPow X M :=
    (λ_ Y).inv ≫ (unitWord v k p ▷ Y) ≫ S.hom
  have hS : S.IsUnitary := tensorPowIso_isUnitary X h
  have hV (p q : W) : V p ≫ (V q)† = if p = q then 𝟙 Y else 0 := by
    simp only [V, DaggerCategory.dagger_comp, hS.dagger_hom,
      DaggerCategory.dagger_leftUnitor_inv, DaggerMonoidal.dagger_whiskerRight, Category.assoc,
      Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, unitWord_comp_dagger hv]
    split <;> simp
  let d := stdOrthonormalBasis ℂ D
  let E (i : W × Fin (Module.finrank ℂ D)) : H := d i.2 ≫ V i.1
  have hE : Orthonormal ℂ E := by
    rw [orthonormal_iff_ite]
    rintro ⟨p, i⟩ ⟨q, l⟩
    change traceForm a' (d i ≫ V p) (d l ≫ V q) = _
    simp only [traceForm, DaggerCategory.dagger_comp, Category.assoc, ← Category.assoc (V q),
      hV]
    by_cases hp : p = q
    · subst q
      simp only [Prod.mk.injEq, true_and, ite_true, Category.id_comp]
      exact orthonormal_iff_ite.mp d.orthonormal i l
    · simp [hp, Ne.symm hp, trace]
  have hstart (x : H) :
      ‖(ringOp a' (arcOp z X X' h 0 T) : H →L[ℂ] H) x‖ ≤
        ‖t.toEuclideanLin.toContinuousLinearMap‖ * ‖x‖ := by
    let A := t.toEuclideanLin.toContinuousLinearMap
    -- Conjugate the coefficients to use the adjoint matrix for the row action.
    let g (i : Fin (Module.finrank ℂ D)) : EuclideanSpace ℂ W :=
      WithLp.toLp 2 (fun p ↦ star (inner ℂ (E (p, i)) x))
    have hg (i : Fin (Module.finrank ℂ D)) (q : W) :
        star ((A.adjoint (g i)) q) = ∑ p, t p q * inner ℂ (E (p, i)) x := by
      rw [← LinearMap.adjoint_toContinuousLinearMap,
        ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      change star (∑ p, star (t p q) * star (inner ℂ (E (p, i)) x)) = _
      simp [star_mul']
    have hx (p : W) (i : Fin (Module.finrank ℂ D)) :
        d.repr (x ≫ (V p)†) i = inner ℂ (E (p, i)) x := by
      rw [OrthonormalBasis.repr_apply_apply]
      change traceForm a' (d i) (x ≫ (V p)†) = traceForm a' (d i ≫ V p) x
      simp only [traceForm, DaggerCategory.dagger_comp, Category.assoc]
    have hV' (p q : W) :
        (V p)† ≫ V q = S.inv ≫ ((unitWord v k p)† ≫ unitWord v k q) ▷ Y ≫ S.hom := by
      simp only [V, DaggerCategory.dagger_comp, DaggerMonoidal.dagger_whiskerRight, hS.dagger_hom,
        DaggerCategory.dagger_leftUnitor_inv, Category.assoc, Iso.hom_inv_id_assoc,
        comp_whiskerRight]
    have haction : (ringOp a' (arcOp z X X' h 0 T) : H →L[ℂ] H) x =
        ∑ i : W × Fin (Module.finrank ℂ D), star ((A.adjoint (g i.2)) i.1) • E i := by
      rw [ringOp_apply, arcOp_zero_start]
      change x ≫ S.inv ≫ T ▷ Y ≫ S.hom = _
      simp only [T, sum_whiskerRight, MonoidalLinear.smul_whiskerRight, Preadditive.comp_sum,
        Preadditive.sum_comp, Linear.smul_comp, Linear.comp_smul]
      have hexpand (p q : W) :
          x ≫ S.inv ≫ ((unitWord v k p)† ≫ unitWord v k q) ▷ Y ≫ S.hom =
            ∑ i, inner ℂ (E (p, i)) x • E (q, i) := by
        rw [← hV', ← Category.assoc]
        conv_lhs => arg 1; rw [← d.sum_repr (x ≫ (V p)†)]
        change (Linear.rightComp ℂ z.1 (V q)) (∑ i, d.repr (x ≫ (V p)†) i • d i) = _
        simp only [map_sum, map_smul, hx, Linear.rightComp_apply, E]
      simp only [hexpand, Finset.smul_sum, smul_smul, Fintype.sum_prod_type, hg,
        Finset.sum_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    have hcoeff : ∑ i, ‖g i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      simp only [PiLp.norm_sq_eq_of_L2, g, norm_star]
      rw [Finset.sum_comm]
      simpa only [Fintype.sum_prod_type] using hE.sum_inner_products_le (s := Finset.univ) x
    have hnorm :
        ‖(ringOp a' (arcOp z X X' h 0 T) : H →L[ℂ] H) x‖ ^ 2 =
          ∑ i, ‖A.adjoint (g i)‖ ^ 2 := by
      rw [haction, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), hE.inner_sum]
      have hre (c : ℂ) : RCLike.re (c * star c) = ‖c‖ ^ 2 := by
        exact (congrArg RCLike.re (RCLike.mul_conj c)).trans (RCLike.re_ofReal_pow _ _)
      simp only [starRingEnd_apply, star_star, hre, map_sum, Fintype.sum_prod_type,
        PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_comm
    have hbound : ‖(ringOp a' (arcOp z X X' h 0 T) : H →L[ℂ] H) x‖ ^ 2 ≤
        (‖A‖ * ‖x‖) ^ 2 := by
      rw [hnorm, mul_pow]
      calc
        _ ≤ ∑ i, ‖A‖ ^ 2 * ‖g i‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← mul_pow, ← ContinuousLinearMap.adjoint.norm_map A]
          exact pow_le_pow_left₀ (norm_nonneg _) (A.adjoint.le_opNorm (g i)) 2
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hcoeff (sq_nonneg _)
    exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hbound
  let U : unitary (H →L[ℂ] H) :=
    ⟨ringOp a' (ringRotation z X X' M).toLinearMap,
      ringOp_ringRotation_mem_unitary z hz a' X X' M⟩
  let rotation (l : ℤ) : H →L[ℂ] H := ringOp a' (ringRotation z X X' M ^ l).toLinearMap
  have hU (l : ℤ) (x : H) : ‖rotation l x‖ = ‖x‖ := by
    have e : (↑(U ^ l) : H →L[ℂ] H) = rotation l :=
      coe_zpow_eq_ringOp (z := z) (a' := a') (Y := X) (M := M) (u := U)
        (e := ringRotation z X X' M) rfl l
    rw [← e]
    exact Unitary.norm_map (U ^ l) x
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖(ringOp a' (arcOp z X X' h j T) : H →L[ℂ] H) x‖ ≤ _
  have e : (ringOp a' (arcOp z X X' h j T) : H →L[ℂ] H) x =
      rotation j (ringOp a' (arcOp z X X' h 0 T) (rotation (-j) x)) := by
    have hj := LinearMap.congr_fun (arcOp_add_start z X X' h 0 T j) x
    rw [zero_add] at hj
    exact hj
  rw [e, hU]
  exact (hstart (rotation (-j) x)).trans_eq (congrArg (_ * ·) (hU (-j) x))

end Center

end CategoryTheory
