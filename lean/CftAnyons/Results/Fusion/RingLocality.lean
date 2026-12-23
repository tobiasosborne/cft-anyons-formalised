/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ArcOperator
public import CftAnyons.Defs.CyclicArc
public import CftAnyons.Defs.RingSpace
public import CftAnyons.Results.Fusion.InverseTwistScalar
public import CftAnyons.Results.Fusion.RingRotation

/-!
# Locality of operators on arcs of the punctured ring

Module `ring-locality`. Let `z = (a, e)` be an object of the centre and `Y` a site. For an
endomorphism `T` of `Y^m` the operator `T_[j]` acts on the `m` cells from `j` on, in the ring with
`M` cells. On the arcs that avoid the seam it is postcomposition with `1 ⊗ T ⊗ 1`, as the bend map
is natural in the cells that are not bent. The full turn `U^M` is precomposition with an
endomorphism of `a`, so it commutes with every postcomposition and `T_[j]` depends only on `j`
modulo `M`. Hence two disjoint arcs can be rotated off the seam, and there the two operators act on
different tensor factors.

The full turn is given by `Center.inverseTwist`. That this endomorphism is the inverse of the ribbon
twist of the centre is not proved here and not used.

## Main results

* `CategoryTheory.Center.arcOp_add_one_comp`: `T_[j+1] U = U T_[j]`.
* `CategoryTheory.Center.arcOp_natCast`: the operators on arcs that avoid the seam.
* `CategoryTheory.Center.arcOp_add_length`: `T_[j+M] = T_[j]`.
* `CategoryTheory.Center.commute_arcOp`: operators on disjoint arcs commute.
* `CategoryTheory.Center.traceForm_arcOp`: the adjoint of `T_[j]` is `(T†)_[j]`.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing CftAnyons
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]

section Regroup

omit [Preadditive C] [Linear ℂ C]

/-- The regrouping `Y^n ⊗ Y ≅ Y^(n+1)` in the rotation. -/
private def snocIso (Y : C) (n : ℕ) : tensorPow Y n ⊗ Y ≅ tensorPow Y (n + 1) :=
  whiskerLeftIso (tensorPow Y n) (ρ_ Y).symm ≪≫ tensorPowIso Y (n := 1) rfl

/-- Append a cell to the second of two blocks. -/
private theorem tensorPowIso_comp_snocIso (Y : C) {m n N : ℕ} (h : m + n = N)
    (h' : m + (n + 1) = N + 1) :
    (tensorPowIso Y h).hom ▷ Y ≫ (snocIso Y N).hom =
      (α_ _ _ _).hom ≫ tensorPow Y m ◁ (snocIso Y n).hom ≫ (tensorPowIso Y h').hom := by
  have key {A B T P Q M : C} (u : Y ⟶ T) {r₁ : A ⊗ B ⟶ P} {r₂ : P ⊗ T ⟶ M} {r₃ : B ⊗ T ⟶ Q}
      {r₄ : A ⊗ Q ⟶ M} (e : r₁ ▷ T ≫ r₂ = (α_ _ _ _).hom ≫ A ◁ r₃ ≫ r₄) :
      r₁ ▷ Y ≫ P ◁ u ≫ r₂ = (α_ _ _ _).hom ≫ A ◁ (B ◁ u ≫ r₃) ≫ r₄ := by
    rw [← whisker_exchange_assoc, e]; simp
  exact key (T := tensorPow Y 1) (ρ_ Y).inv
    (tensorPowIso_assoc Y h (rfl : N + 1 = N + 1) (rfl : n + 1 = n + 1) h')

/-- The endomorphism `T` of the first block of `Y^M`. -/
private def headEnd (Y : C) {m n M : ℕ} (h : m + n = M) (T : tensorPow Y m ⟶ tensorPow Y m) :
    tensorPow Y M ⟶ tensorPow Y M :=
  (tensorPowIso Y h).inv ≫ T ▷ tensorPow Y n ≫ (tensorPowIso Y h).hom

/-- The endomorphism `W` of the second block of `Y^M`. -/
private def tailEnd (Y : C) {m n M : ℕ} (h : m + n = M) (W : tensorPow Y n ⟶ tensorPow Y n) :
    tensorPow Y M ⟶ tensorPow Y M :=
  (tensorPowIso Y h).inv ≫ tensorPow Y m ◁ W ≫ (tensorPowIso Y h).hom

/-- The endomorphism `W` of all cells but the last. -/
private def initEnd (Y : C) {n : ℕ} (W : tensorPow Y n ⟶ tensorPow Y n) :
    tensorPow Y (n + 1) ⟶ tensorPow Y (n + 1) :=
  (snocIso Y n).inv ≫ W ▷ Y ≫ (snocIso Y n).hom

/-- The endomorphism `W` of all cells but the first. -/
private def consEnd (Y : C) {n : ℕ} (W : tensorPow Y n ⟶ tensorPow Y n) :
    tensorPow Y (n + 1) ⟶ tensorPow Y (n + 1) :=
  Y ◁ W

@[reassoc]
private theorem hom_comp_headEnd (Y : C) {m n M : ℕ} (h : m + n = M)
    (T : tensorPow Y m ⟶ tensorPow Y m) :
    (tensorPowIso Y h).hom ≫ headEnd Y h T = T ▷ tensorPow Y n ≫ (tensorPowIso Y h).hom := by
  simp [headEnd]

@[reassoc]
private theorem hom_comp_tailEnd (Y : C) {m n M : ℕ} (h : m + n = M)
    (W : tensorPow Y n ⟶ tensorPow Y n) :
    (tensorPowIso Y h).hom ≫ tailEnd Y h W = tensorPow Y m ◁ W ≫ (tensorPowIso Y h).hom := by
  simp [tailEnd]

@[reassoc]
private theorem hom_comp_initEnd (Y : C) {n : ℕ} (W : tensorPow Y n ⟶ tensorPow Y n) :
    (snocIso Y n).hom ≫ initEnd Y W = W ▷ Y ≫ (snocIso Y n).hom := by
  simp [initEnd]

private theorem headEnd_succ (Y : C) {m n N : ℕ} (h : m + n = N) (h' : m + (n + 1) = N + 1)
    (T : tensorPow Y m ⟶ tensorPow Y m) : headEnd Y h' T = initEnd Y (headEnd Y h T) := by
  have e := tensorPowIso_comp_snocIso Y h h'
  rw [← cancel_epi ((tensorPowIso Y h).hom ▷ Y ≫ (snocIso Y N).hom)]
  conv_lhs => rw [e]
  simp only [Category.assoc, hom_comp_headEnd, hom_comp_initEnd]
  rw [← comp_whiskerRight_assoc, hom_comp_headEnd, comp_whiskerRight_assoc, e,
    whisker_exchange_assoc, associator_naturality_left_assoc]

private theorem tailEnd_initEnd (Y : C) {m n N : ℕ} (h : m + n = N) (h' : m + (n + 1) = N + 1)
    (W : tensorPow Y n ⟶ tensorPow Y n) :
    tailEnd Y h' (initEnd Y W) = initEnd Y (tailEnd Y h W) := by
  have e := tensorPowIso_comp_snocIso Y h h'
  rw [← cancel_epi ((tensorPowIso Y h).hom ▷ Y ≫ (snocIso Y N).hom)]
  conv_lhs => rw [e]
  simp only [Category.assoc, hom_comp_tailEnd, hom_comp_initEnd]
  rw [← comp_whiskerRight_assoc, hom_comp_tailEnd, comp_whiskerRight_assoc, e,
    ← whiskerLeft_comp_assoc, hom_comp_initEnd, whiskerLeft_comp_assoc,
    associator_naturality_middle_assoc]

private theorem tailEnd_succ (Y : C) {m n N : ℕ} (h : m + n = N) (h' : m + 1 + n = N + 1)
    (W : tensorPow Y n ⟶ tensorPow Y n) : tailEnd Y h' W = consEnd Y (tailEnd Y h W) := by
  rw [← cancel_epi (tensorPowIso Y h').hom, hom_comp_tailEnd, tensorPowIso_succ_hom Y h' h]
  refine (associator_naturality_right_assoc Y (tensorPow Y m) W _).trans ?_
  refine Eq.trans (congrArg _ ?_) (Category.assoc _ _ _).symm
  exact (whiskerLeft_comp _ _ _).symm.trans
    ((congrArg (Y ◁ ·) (hom_comp_tailEnd Y h W).symm).trans (whiskerLeft_comp _ _ _))

private theorem tailEnd_tailEnd (Y : C) {i j l q M p : ℕ} (hp : i + j = p) (hpl : p + l = M)
    (hq : j + l = q) (hiq : i + q = M) (W : tensorPow Y l ⟶ tensorPow Y l) :
    tailEnd Y hpl W = tailEnd Y hiq (tailEnd Y hq W) := by
  have e := tensorPowIso_assoc Y hp hpl hq hiq
  rw [← cancel_epi ((tensorPowIso Y hp).hom ▷ tensorPow Y l ≫ (tensorPowIso Y hpl).hom)]
  conv_rhs => rw [e]
  simp only [Category.assoc, hom_comp_tailEnd]
  rw [← whisker_exchange_assoc, e, ← whiskerLeft_comp_assoc, hom_comp_tailEnd,
    whiskerLeft_comp_assoc, associator_naturality_right_assoc]

/-- Endomorphisms of two complementary blocks commute. -/
private theorem headEnd_comp_tailEnd (Y : C) {m n M : ℕ} (h : m + n = M)
    (T : tensorPow Y m ⟶ tensorPow Y m) (W : tensorPow Y n ⟶ tensorPow Y n) :
    headEnd Y h T ≫ tailEnd Y h W = tailEnd Y h W ≫ headEnd Y h T := by
  simp [headEnd, tailEnd, whisker_exchange_assoc]

end Regroup

variable [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- The rotation moves the start of an arc by one cell.
`module: ring-locality.shift` -/
theorem arcOp_add_one_comp (z : Center C) (Y Y' : C) [ExactPairing Y Y'] {m n M : ℕ}
    (h : m + n = M) (j : ℤ) (T : tensorPow Y m ⟶ tensorPow Y m) :
    arcOp z Y Y' h (j + 1) T ∘ₗ (ringRotation z Y Y' M).toLinearMap =
      (ringRotation z Y Y' M).toLinearMap ∘ₗ arcOp z Y Y' h j T := by
  rw [arcOp_add_start]
  ext f
  simp [LinearEquiv.coe_inv]

/-- Conjugation by the rotation moves an endomorphism of all cells but the last to all cells but the
first. -/
private theorem ringRotation_initEnd (z : Center C) (Y Y' : C) [ExactPairing Y Y'] {N : ℕ}
    (W : tensorPow Y N ⟶ tensorPow Y N) (f : z.1 ⟶ tensorPow Y (N + 1)) :
    ringRotation z Y Y' (N + 1) ((ringRotation z Y Y' (N + 1)).symm f ≫ initEnd Y W) =
      f ≫ consEnd Y W := by
  refine ((ringRotation z Y Y' (N + 1)).eq_symm_apply).1 ?_
  refine (congrArg (· ≫ initEnd Y W) (ringRotation_succ_symm_apply z Y Y' N f)).trans
    (Eq.trans ?_ (ringRotation_succ_symm_apply z Y Y' N (f ≫ consEnd Y W)).symm)
  change (_ ≫ (snocIso Y N).hom) ≫ _ = bend ℂ z Y Y' _ (f ≫ Y ◁ W) ≫ (snocIso Y N).hom
  refine Eq.trans ?_ (congrArg (· ≫ _) (bend_comp_whiskerLeft ℂ z Y Y' f W)).symm
  simp only [Category.assoc, hom_comp_initEnd]

private theorem arcOp_natCast_eq (z : Center C) (Y Y' : C) [ExactPairing Y Y'] {l m n p M : ℕ}
    (h : m + n = M) (h' : l + (m + p) = M) (T : tensorPow Y m ⟶ tensorPow Y m) :
    arcOp z Y Y' h l T = Linear.rightComp ℂ z.1 (tailEnd Y h' (headEnd Y rfl T)) := by
  induction l generalizing p with
  | zero =>
    obtain rfl : n = p := by lia
    obtain rfl : M = m + n := by lia
    refine (arcOp_zero_start z Y Y' h T).trans (congrArg _ ?_)
    rw [tailEnd, tensorPowIso_zero]
    change headEnd Y h T = (λ_ _).inv ≫ 𝟙_ C ◁ _ ≫ (λ_ _).hom
    simp
  | succ l ih =>
    obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨l + (m + p), by lia⟩
    have hN : l + (m + p) = N := by lia
    ext f
    rw [Nat.cast_add_one, arcOp_add_start, ih (p := p + 1) (by lia), tailEnd_succ Y hN,
      headEnd_succ Y rfl rfl, tailEnd_initEnd Y hN]
    exact ringRotation_initEnd z Y Y' _ f

/-- On an arc that avoids the seam the operator `T_[l]` is postcomposition with `1 ⊗ T ⊗ 1`. The
module assumes that the half-braiding is unitary and the pairing of `Y` standard, which is not
needed.
`module: ring-locality.plain` -/
theorem arcOp_natCast (z : Center C) (Y Y' : C) [ExactPairing Y Y'] {l m n p M : ℕ}
    (h : m + n = M) (h' : l + (m + p) = M) (T : tensorPow Y m ⟶ tensorPow Y m) :
    arcOp z Y Y' h l T = Linear.rightComp ℂ z.1
      ((tensorPowIso Y h').inv ≫ tensorPow Y l ◁ ((tensorPowIso Y rfl).inv ≫ T ▷ tensorPow Y p ≫
        (tensorPowIso Y rfl).hom) ≫ (tensorPowIso Y h').hom) :=
  arcOp_natCast_eq z Y Y' h h' T

/-- The operators of two blocks off the seam commute. -/
private theorem commute_arcOp_zero (z : Center C) (Y Y' : C) [ExactPairing Y Y'] {m n m' n' M : ℕ}
    (h : m + n = M) (h' : m' + n' = M) {d : ℕ} (hd : m ≤ d)
    (hd' : d + m' ≤ M) (S : tensorPow Y m ⟶ tensorPow Y m) (T : tensorPow Y m' ⟶ tensorPow Y m') :
    Commute (arcOp z Y Y' h 0 S) (arcOp z Y Y' h' d T) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hd'
  rw [arcOp_natCast_eq z Y Y' h' (p := p) (by lia), arcOp_zero_start,
    tailEnd_tailEnd Y rfl (by lia) (rfl : e + (m' + p) = _) (by lia)]
  obtain rfl : n = e + (m' + p) := by lia
  refine LinearMap.ext fun f ↦ ?_
  change (f ≫ tailEnd Y h _) ≫ headEnd Y h S = (f ≫ headEnd Y h S) ≫ tailEnd Y h _
  rw [Category.assoc, Category.assoc, headEnd_comp_tailEnd]

/-- For fixed `j` the map `T ↦ T_[j]` respects differences.
Auxiliary to `module: ring-locality.adjoint`. -/
theorem arcOp_sub (z : Center C) (Y Y' : C) [ExactPairing Y Y'] {m n M : ℕ} (h : m + n = M) (j : ℤ)
    (S T : tensorPow Y m ⟶ tensorPow Y m) :
    arcOp z Y Y' h j (S - T) = arcOp z Y Y' h j S - arcOp z Y Y' h j T := by
  rw [eq_sub_iff_add_eq, ← arcOp_add, sub_add_cancel]

section Periodic

variable (z : Center C) (hz : z.2.IsUnitary) (a' Y Y' : C) [ExactPairing z.1 a']
  [IsStandard z.1 a'] [ExactPairing Y Y'] [IsStandard Y Y'] {m n m' n' M : ℕ}

include hz a'

/-- The full turn is precomposition with an endomorphism. -/
private theorem ringRotation_pow_length : ∃ t : z.1 ⟶ z.1,
    ∀ f : z.1 ⟶ tensorPow Y M, (ringRotation z Y Y' M ^ M) f = t ≫ f := by
  obtain rfl | hM := M.eq_zero_or_pos
  · exact ⟨𝟙 _, fun f ↦ (Category.id_comp f).symm⟩
  · refine ⟨(inverseTwist z a')†, fun f ↦ ?_⟩
    conv_rhs => rw [← inverseTwist_comp_ringRotation_pow z hz a' Y Y' M hM f]
    rw [← Category.assoc, (inverseTwist_unitary z hz a').2, Category.id_comp]

/-- Rotating an arc by the length of the ring does not change the operator.
`module: ring-locality.periodic` -/
theorem arcOp_add_length (h : m + n = M) (j : ℤ) (T : tensorPow Y m ⟶ tensorPow Y m) :
    arcOp z Y Y' h (j + M) T = arcOp z Y Y' h j T := by
  obtain ⟨t, ht⟩ := ringRotation_pow_length z hz a' Y Y' (M := M)
  have hcomm (i : ℤ) (f : z.1 ⟶ tensorPow Y M) : (ringRotation z Y Y' M ^ i) (t ≫ f) =
      t ≫ (ringRotation z Y Y' M ^ i) f := by
    rw [← ht, ← ht, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← zpow_natCast, zpow_mul_comm]
  rw [arcOp_add_start]
  ext f
  obtain ⟨g, rfl⟩ := (ringRotation z Y Y' M ^ M).surjective f
  have e : (ringRotation z Y Y' M ^ (-M : ℤ)) ((ringRotation z Y Y' M ^ M) g) = g := by
    rw [← mul_apply_eq_comp, zpow_neg, zpow_natCast, inv_mul_cancel, one_apply_eq_self]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e, zpow_natCast]
  rw [ht, ht, arcOp_apply, arcOp_apply, hcomm, Category.assoc, hcomm]

/-- The operator `T_[j]` depends only on the class of `j` modulo `M`.
`module: ring-locality.periodic` -/
theorem arcOp_eq_of_intCast_eq (h : m + n = M) {i j : ℤ} (hij : (i : ZMod M) = j)
    (T : tensorPow Y m ⟶ tensorPow Y m) : arcOp z Y Y' h i T = arcOp z Y Y' h j T := by
  have hn (i : ℤ) (c : ℕ) : arcOp z Y Y' h (i + M * c) T = arcOp z Y Y' h i T := by
    induction c with
    | zero => simp
    | succ c ih => rw [Nat.cast_add_one, mul_add_one, ← add_assoc,
        arcOp_add_length z hz a' Y Y' h, ih]
  obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub i j M).1 hij
  obtain ⟨c, rfl | rfl⟩ := c.eq_nat_or_neg
  · rw [← hn i c, ← hc, add_sub_cancel]
  · rw [← hn j c, show i = j + M * c by linarith]

/-- Operators on disjoint arcs of the ring commute.
`module: ring-locality.commute` -/
theorem commute_arcOp [NeZero M] (h : m + n = M) (h' : m' + n' = M) (i j : ℤ)
    (S : tensorPow Y m ⟶ tensorPow Y m) (T : tensorPow Y m' ⟶ tensorPow Y m')
    (hij : Disjoint (cyclicArc M m i) (cyclicArc M m' j)) :
    Commute (arcOp z Y Y' h i S) (arcOp z Y Y' h' j T) := by
  have hzero {n : ℕ} (h : 0 + n = M) (i : ℤ) (S : tensorPow Y 0 ⟶ tensorPow Y 0)
      (A : Module.End ℂ (z.1 ⟶ tensorPow Y M)) : Commute (arcOp z Y Y' h i S) A := by
    have hS : S = unitScalar S • 𝟙 (tensorPow Y 0) := (unitScalar_smul_id S).symm
    rw [hS, arcOp_smul, arcOp_id]
    exact (Commute.one_left A).smul_left _
  obtain rfl | hm := m.eq_zero_or_pos
  · exact hzero h i S _
  obtain rfl | hm' := m'.eq_zero_or_pos
  · exact (hzero h' j T _).symm
  set d := ((j - i : ℤ) : ZMod M).val with hd
  have hdM : d < M := ZMod.val_lt _
  have hdc : (d : ZMod M) = j - i := by rw [hd, ZMod.natCast_zmod_val, Int.cast_sub]
  rw [Finset.disjoint_left] at hij
  have hmd : m ≤ d := by
    by_contra! hlt
    exact hij (a := (j : ZMod M)) (mem_cyclicArc.2 ⟨d, hlt, by rw [hdc]; ring⟩)
      (mem_cyclicArc.2 ⟨0, hm', by simp⟩)
  have hdm : d + m' ≤ M := by
    by_contra! hlt
    refine hij (a := (i : ZMod M)) (mem_cyclicArc.2 ⟨0, hm, by simp⟩)
      (mem_cyclicArc.2 ⟨M - d, by lia, ?_⟩)
    rw [Nat.cast_sub hdM.le, hdc, ZMod.natCast_self]
    ring
  have key := commute_arcOp_zero z Y Y' h h' hmd hdm S T
  have hj : arcOp z Y Y' h' j T = arcOp z Y Y' h' (d + i) T :=
    arcOp_eq_of_intCast_eq z hz a' Y Y' h' (by push_cast; rw [hdc]; ring) T
  have hU (f : z.1 ⟶ tensorPow Y M) :
      (ringRotation z Y Y' M ^ (-i)) ((ringRotation z Y Y' M ^ i) f) = f := by
    rw [← mul_apply_eq_comp, zpow_neg, inv_mul_cancel, one_apply_eq_self]
  rw [hj, ← zero_add i, arcOp_add_start, zero_add, arcOp_add_start]
  refine LinearMap.ext fun f ↦ ?_
  change (ringRotation z Y Y' M ^ i) (arcOp z Y Y' h 0 S ((ringRotation z Y Y' M ^ (-i)) _)) =
    (ringRotation z Y Y' M ^ i) (arcOp z Y Y' h' d T ((ringRotation z Y Y' M ^ (-i)) _))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hU]
  exact congrArg _ (LinearMap.congr_fun key.eq _)

omit a' in
/-- The powers of the rotation preserve the trace form. -/
private theorem traceForm_ringRotation_zpow (a' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
    (j : ℤ) (f g : z.1 ⟶ tensorPow Y M) : traceForm a' ((ringRotation z Y Y' M ^ j) f) g =
      traceForm a' f ((ringRotation z Y Y' M ^ (-j)) g) := by
  have hn (n : ℕ) (f g : z.1 ⟶ tensorPow Y M) : traceForm a' ((ringRotation z Y Y' M ^ n) f)
      ((ringRotation z Y Y' M ^ n) g) = traceForm a' f g := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
        traceForm_ringRotation z hz, ih]
  obtain ⟨n, rfl | rfl⟩ := j.eq_nat_or_neg
  · rw [← hn n f, zpow_natCast, zpow_neg, zpow_natCast, ← mul_apply_eq_comp, mul_inv_cancel,
      one_apply_eq_self]
  · rw [← hn n _ g, neg_neg, zpow_natCast, zpow_neg, zpow_natCast, ← mul_apply_eq_comp,
      mul_inv_cancel, one_apply_eq_self]

/-- The adjoint of `T_[j]` for the trace form is `(T†)_[j]`.
`module: ring-locality.adjoint` -/
theorem traceForm_arcOp (h : m + n = M) (j : ℤ) (T : tensorPow Y m ⟶ tensorPow Y m)
    (f g : z.1 ⟶ tensorPow Y M) :
    traceForm a' (arcOp z Y Y' h j T f) g = traceForm a' f (arcOp z Y Y' h j (T†) g) := by
  have key (f g : z.1 ⟶ tensorPow Y M) (W : tensorPow Y M ⟶ tensorPow Y M) :
      traceForm a' (f ≫ W) g = traceForm a' f (g ≫ W†) := by
    simp [traceForm]
  have hr := tensorPowIso_isUnitary Y h
  rw [arcOp_apply, arcOp_apply, traceForm_ringRotation_zpow z hz, key,
    ← neg_neg j, traceForm_ringRotation_zpow z hz, neg_neg, neg_neg]
  simp [hr.dagger_hom, hr.dagger_inv]

/-- The adjoint of the bounded operator of `T_[j]` is the operator of `(T†)_[j]`.
Auxiliary to `module: ring-locality.adjoint`. -/
theorem adjoint_ringOp_arcOp (h : m + n = M) (j : ℤ) (T : tensorPow Y m ⟶ tensorPow Y m) :
    ContinuousLinearMap.adjoint (ringOp a' (arcOp z Y Y' h j T)) =
      ringOp a' (arcOp z Y Y' h j T†) := by
  refine ContinuousLinearMap.ext fun g ↦ ext_inner_left ℂ fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact traceForm_arcOp z hz a' Y Y' h j T f g

end Periodic

end CategoryTheory.Center
