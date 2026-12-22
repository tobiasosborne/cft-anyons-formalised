/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.UltralocalNet
import CftAnyons.ForMathlib.LpIndicatorRules
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# Projections of arcs and translations of the turn

The projections of the proper arcs on `L²(ℝ/ℤ)` follow the inclusions, the complements and the cuts
of the arcs, because a point has measure zero. The translations of the turn form a strongly
continuous unitary group of period one, which moves the projections as the rotations move the arcs.
-/

@[expose] public section

open MeasureTheory Set

namespace CftAnyons

/-- The point of the circle at a turn. -/
private noncomputable abbrev turnPoint : AddCircle (1 : ℝ) → OnePoint ℝ :=
  circleTurnPoint_periodic.lift

private theorem turnPoint_injective : Function.Injective turnPoint := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  intro s t h
  obtain ⟨a, ha, rfl⟩ := AddCircle.coe_image_Ico_eq (1 : ℝ) 0 ▸ mem_univ s
  obtain ⟨b, hb, rfl⟩ := AddCircle.coe_image_Ico_eq (1 : ℝ) 0 ▸ mem_univ t
  exact congrArg _ (circleTurnPoint_injOn_Ico 0 ha hb h)

private theorem volume_preimage_eq_zero {S : Set (OnePoint ℝ)} (hS : S.Finite) :
    volume (turnPoint ⁻¹' S) = 0 :=
  (hS.preimage turnPoint_injective.injOn).measure_zero _

/-- The projection of an arc is a projection. `module: arc-projection-rules.projection` -/
theorem isStarProjection_arcProjection (I : ProperArc) : IsStarProjection (arcProjection I) :=
  Lp.isStarProjection_indicatorCLM ℂ I.measurableSet_turns

/-- The projection of an arc is not zero. `module: arc-projection-rules.ne_zero` -/
theorem arcProjection_ne_zero (I : ProperArc) : arcProjection I ≠ 0 := by
  have hc : Continuous turnPoint := continuous_circleTurnPoint.quotient_lift _
  refine Lp.indicatorCLM_ne_zero ℂ I.measurableSet_turns
    ((I.isOpen.preimage hc).measure_pos volume ?_).ne'
  obtain ⟨q, hq⟩ := I.property.2.1.nonempty
  obtain ⟨t, rfl⟩ := circleTurnPoint_surjective q
  exact ⟨t, hq⟩

/-- The projections of arcs respect inclusion. `module: arc-projection-rules.mono` -/
theorem arcProjection_mul_of_le {I J : ProperArc} (h : I ≤ J) :
    arcProjection J * arcProjection I = arcProjection I := by
  rw [arcProjection, arcProjection, Lp.indicatorCLM_mul_indicatorCLM]
  refine Lp.indicatorCLM_congr ℂ _ _ (Filter.EventuallyEqSet.of_eq (inter_eq_right.mpr ?_))
  exact fun t ht ↦ h ht

/-- The projections of disjoint arcs are orthogonal. `module: arc-projection-rules.disjoint` -/
theorem arcProjection_mul_of_disjoint {I J : ProperArc}
    (h : Disjoint (I : Set (OnePoint ℝ)) (J : Set (OnePoint ℝ))) :
    arcProjection I * arcProjection J = 0 := by
  rw [arcProjection, arcProjection, Lp.indicatorCLM_mul_indicatorCLM,
    ← Lp.indicatorCLM_empty (E := ℂ) (p := 2) (μ := volume) ℂ]
  refine Lp.indicatorCLM_congr ℂ _ _ (Filter.EventuallyEqSet.of_eq ?_)
  exact (h.preimage turnPoint).inter_eq

/-- An arc and its complementary arc leave out at most two points of the circle. -/
private theorem finite_compl_diff_compl (I : ProperArc) :
    ((I : Set (OnePoint ℝ))ᶜ \ (I.compl : Set (OnePoint ℝ))).Finite := by
  obtain ⟨q, hq⟩ := I.property.2.2
  obtain ⟨c, rfl⟩ := circleTurnPoint_surjective q
  rw [interior_compl] at hq
  obtain ⟨a, b, _, hab, _, hI⟩ := I.turnArc_of_cut hq
  refine (toFinite {circleTurnPoint a, circleTurnPoint b}).subset ?_
  rintro q ⟨h₁, h₂⟩
  rw [ProperArc.coe_compl, interior_compl, notMem_compl_iff, hI,
    closure_turnPoint_image_Ioo hab, ← Ioo_union_both hab.le, image_union, image_pair] at h₂
  exact h₂.resolve_left (hI ▸ h₁)

/-- The projection of the complementary arc is the complementary projection.
`module: arc-projection-rules.compl` -/
theorem arcProjection_compl (I : ProperArc) : arcProjection I.compl = 1 - arcProjection I := by
  have h₁ : turnPoint ⁻¹' I.compl ⊆ (turnPoint ⁻¹' I)ᶜ := by
    rw [ProperArc.coe_compl]
    exact preimage_mono interior_subset
  have h₂ : volume ((turnPoint ⁻¹' I)ᶜ \ turnPoint ⁻¹' I.compl) = 0 := by
    rw [← preimage_compl, ← preimage_sdiff]
    exact volume_preimage_eq_zero (finite_compl_diff_compl I)
  rw [arcProjection, arcProjection, ← Lp.indicatorCLM_compl]
  exact Lp.indicatorCLM_congr ℂ _ _ (Filter.EventuallySubset.antisymm
    (Filter.Eventually.of_forall h₁) (ae_subset.mpr h₂))

/-- The projection of an arc that is cut at a point, by inclusion and exclusion.
`module: arc-projection-rules.diff_singleton` -/
theorem arcProjection_of_diff_singleton {I I₁ I₂ : ProperArc} {p : OnePoint ℝ}
    (h : (I : Set (OnePoint ℝ)) \ {p} = (I₁ : Set (OnePoint ℝ)) ∪ I₂) :
    arcProjection I =
      arcProjection I₁ + arcProjection I₂ - arcProjection I₁ * arcProjection I₂ := by
  rw [arcProjection, arcProjection, arcProjection, ← Lp.indicatorCLM_union]
  refine Lp.indicatorCLM_congr ℂ _ _ ?_
  have h' : turnPoint ⁻¹' I \ turnPoint ⁻¹' {p} = turnPoint ⁻¹' I₁ ∪ turnPoint ⁻¹' I₂ := by
    rw [← preimage_sdiff, h, preimage_union]
  exact (sdiff_null_ae_eq_self (volume_preimage_eq_zero (finite_singleton p))).symm.trans
    (Filter.EventuallyEqSet.of_eq h')

private theorem measurePreserving_turn (x : ℝ) : MeasurePreserving
    (fun t : AddCircle (1 : ℝ) ↦ t - (x : AddCircle (1 : ℝ))) volume volume :=
  measurePreserving_sub_right volume _

private theorem continuous_translate (f : TurnL2) :
    Continuous fun x : ℝ ↦ Lp.compMeasurePreserving _ (measurePreserving_turn x) f := by
  let g : ℝ → C(AddCircle (1 : ℝ), AddCircle (1 : ℝ)) :=
    fun x ↦ ⟨fun t ↦ t - (x : AddCircle (1 : ℝ)), by fun_prop⟩
  have hg : Continuous g := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    change Continuous fun p : ℝ × AddCircle (1 : ℝ) ↦ p.2 - (p.1 : AddCircle (1 : ℝ))
    exact continuous_snd.sub ((AddCircle.continuous_mk' 1).comp continuous_fst)
  exact (continuous_const (y := f)).compMeasurePreservingLp hg measurePreserving_turn (by norm_num)

/-- The translation by `x`, with inverse the translation by `-x`. -/
private noncomputable def translate (x : ℝ) : TurnL2 ≃ₗᵢ[ℂ] TurnL2 :=
  have h (y z : ℝ) (hyz : y + z = 0) (f : TurnL2) :
      Lp.compMeasurePreserving _ (measurePreserving_turn y)
        (Lp.compMeasurePreserving _ (measurePreserving_turn z) f) = f := by
    rw [← Lp.compMeasurePreserving_comp_apply]
    convert Lp.compMeasurePreserving_id_apply f
    ext t
    simp [sub_sub, ← AddCircle.coe_add, hyz]
  { Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_turn x) with
    invFun := Lp.compMeasurePreserving _ (measurePreserving_turn (-x))
    left_inv := h _ _ (neg_add_cancel x)
    right_inv := h _ _ (add_neg_cancel x) }

private theorem isTurnTranslation_translate :
    IsTurnTranslation fun x ↦ Unitary.linearIsometryEquiv.symm (translate x) :=
  fun x f ↦ Lp.coeFn_compMeasurePreserving f (measurePreserving_turn x)

/-- A turn lies in the rotated arc if and only if the turn moved back lies in the arc. -/
private theorem turnPoint_sub_mem_iff (x : ℝ) (I : ProperArc) (t : AddCircle (1 : ℝ)) :
    turnPoint (t - (x : AddCircle (1 : ℝ))) ∈ (I : Set (OnePoint ℝ)) ↔
      turnPoint t ∈ ((mobiusRot (2 * Real.pi * x) • I : ProperArc) : Set (OnePoint ℝ)) := by
  induction t using QuotientAddGroup.induction_on with | _ t
  have h : mobiusRot (2 * Real.pi * x) • circleTurnPoint (t - x) = circleTurnPoint t := by
    rw [mobiusRot_smul_circleTurnPoint, sub_add_cancel]
  change circleTurnPoint (t - x) ∈ (I : Set (OnePoint ℝ)) ↔ circleTurnPoint t ∈ _
  rw [coe_mobius_smul_arc, ← h, (MulAction.injective _).mem_set_image]

/-- The translations of the turn form a strongly continuous unitary group of period one and move the
projections of the arcs. `module: arc-projection-rules.translations` -/
theorem exists_isTurnTranslation : ∃ u : ℝ → unitary (TurnL2 →L[ℂ] TurnL2), IsTurnTranslation u ∧
    u 0 = 1 ∧ (∀ x y, u (x + y) = u x * u y) ∧ u 1 = 1 ∧
    (∀ f, Continuous fun x ↦ (u x : TurnL2 →L[ℂ] TurnL2) f) ∧
    ∀ (x : ℝ) (I : ProperArc),
      (u x : TurnL2 →L[ℂ] TurnL2) * arcProjection I * star (u x : TurnL2 →L[ℂ] TurnL2) =
        arcProjection (mobiusRot (2 * Real.pi * x) • I) := by
  have hu := isTurnTranslation_translate
  have hone (x : ℝ) (hx : (x : AddCircle (1 : ℝ)) = 0) :
      Unitary.linearIsometryEquiv.symm (translate x) = 1 := by
    apply Subtype.ext
    ext1 f
    apply Lp.ext
    filter_upwards [hu x f] with t ht
    rw [ht, hx, sub_zero]
    rfl
  refine ⟨_, hu, hone 0 rfl, fun x y ↦ ?_, hone 1 (AddCircle.coe_period 1), continuous_translate,
    fun x I ↦ ?_⟩
  · apply Subtype.ext
    ext1 f
    apply Lp.ext
    filter_upwards [hu (x + y) f, hu x (translate y f),
      (measurePreserving_turn x).quasiMeasurePreserving.ae (hu y f)] with t h₁ h₂ h₃
    refine h₁.trans (Eq.trans ?_ (h₂.trans h₃).symm)
    rw [AddCircle.coe_add, sub_sub]
  · have h : (Unitary.linearIsometryEquiv.symm (translate x) : TurnL2 →L[ℂ] TurnL2) *
        arcProjection I = arcProjection (mobiusRot (2 * Real.pi * x) • I) *
          (Unitary.linearIsometryEquiv.symm (translate x) : TurnL2 →L[ℂ] TurnL2) := by
      ext1 f
      refine (Lp.compMeasurePreserving_indicatorCLM ℂ (measurePreserving_turn x)
        I.measurableSet_turns f).trans ?_
      exact congrArg (· (translate x f)) (Lp.indicatorCLM_congr ℂ
        ((measurePreserving_turn x).measurable I.measurableSet_turns)
        (ProperArc.measurableSet_turns _)
        (Filter.EventuallyEqSet.of_eq (Set.ext (turnPoint_sub_mem_iff x I))))
    rw [h, mul_assoc, Unitary.mul_star_self_of_mem (SetLike.coe_mem _), mul_one]

end CftAnyons
