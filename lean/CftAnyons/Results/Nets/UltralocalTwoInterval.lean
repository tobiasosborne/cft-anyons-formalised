/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CompletelyRationalNet
public import CftAnyons.Defs.TwoIntervalIndex
public import CftAnyons.Defs.UltralocalNet
import CftAnyons.Results.Nets.ArcProjectionRules
import CftAnyons.Results.Nets.CircleNetConsequences
import CftAnyons.Results.Nets.ExponentialAlgebraRules
import CftAnyons.Results.Nets.ExponentialVectors
import CftAnyons.Results.Nets.LineIntervalDuality
import CftAnyons.Results.Nets.RotationHeat
import CftAnyons.Results.Nets.SplitArcAlgebras
import CftAnyons.Results.Nets.UltralocalExample
import CftAnyons.Results.Nets.UltralocalImplementers
import CftAnyons.Results.Nets.UltralocalNetExists
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Two-interval duality of the ultralocal net

For the ultralocal net the dual algebra of two bounded arcs with disjoint closures is the algebra of
the two arcs. So the net has finite two-interval index, with the identity as expectation. The net is
not a conformal field theory.
-/

@[expose] public section

open Set
open scoped Pointwise

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace IsUltralocalNet

variable {e : TurnL2 → H} {A : CircleNet H}

/-- Neighbouring intervals: the projection of the union is the sum. -/
private theorem arcProjection_ofIoo_add {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    arcProjection (.ofIoo a c (hab.trans hbc)) =
      arcProjection (.ofIoo a b hab) + arcProjection (.ofIoo b c hbc) := by
  have hd : Disjoint (ProperArc.ofIoo a b hab : Set (OnePoint ℝ)) (ProperArc.ofIoo b c hbc) := by
    rw [ProperArc.coe_ofIoo, ProperArc.coe_ofIoo, disjoint_image_iff OnePoint.coe_injective]
    exact disjoint_left.2 fun x h h' ↦ h.2.not_gt h'.1
  have h : (ProperArc.ofIoo a c (hab.trans hbc) : Set (OnePoint ℝ)) \ {(b : OnePoint ℝ)} =
      (ProperArc.ofIoo a b hab : Set (OnePoint ℝ)) ∪ ProperArc.ofIoo b c hbc := by
    simp only [ProperArc.coe_ofIoo]
    rw [← image_singleton, ← image_sdiff OnePoint.coe_injective, ← image_union]
    congr 1
    ext x
    simp only [mem_sdiff, mem_Ioo, mem_singleton_iff, mem_union]
    grind
  rw [arcProjection_of_diff_singleton h, arcProjection_mul_of_disjoint hd, sub_zero]

/-- The case of two intervals in their order on the line. -/
private theorem twoArcDual_le_of_lt (h : IsUltralocalNet e A) (hi : A.IsInnerContinuous)
    {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    A.twoArcDual (.ofIoo a b hab) (.ofIoo c d hcd) ≤
      A.twoArcAlgebra (.ofIoo a b hab) (.ofIoo c d hcd) := by
  intro x hx
  rw [CircleNet.mem_twoArcDual_iff] at hx
  have he := h.isExponential
  have hp := isStarProjection_arcProjection
  have had : a < d := hab.trans (hbc.trans hcd)
  have hdisj {s t u v : ℝ} (hst : s < t) (huv : u < v) (k : Disjoint (Ioo s t) (Ioo u v)) :
      Disjoint (ProperArc.ofIoo s t hst : Set (OnePoint ℝ)) (ProperArc.ofIoo u v huv) := by
    rw [ProperArc.coe_ofIoo, ProperArc.coe_ofIoo, disjoint_image_iff OnePoint.coe_injective]
    exact k
  -- `x` lies in the algebra of the interval spanned by the two arcs
  have h₁ : x ∈ A.algebras (.ofIoo a d had) := by
    rw [← VonNeumannAlgebra.commutant_commutant (A.algebras (.ofIoo a d had)),
      VonNeumannAlgebra.mem_commutant_iff]
    intro y hy
    have hy' : y ∈ centralizer (A.algebras (.ofIoo a d had) : Set (H →L[ℂ] H)) := by
      rwa [← VonNeumannAlgebra.coe_commutant]
    rw [A.commutant_ofIoo_eq_line h.isHaagDual h.isStronglyAdditive hi a d had] at hy'
    refine (mem_centralizer_iff.1 hy' x (mem_centralizer_iff.2 fun z hz ↦ ?_)).symm
    simp only [mem_iUnion] at hz
    obtain ⟨s, t, hst, k, hz⟩ := hz
    exact hx _ (ProperArc.isBounded_ofIoo s t hst)
      (hdisj hst hab (k.mono_right (Ioo_subset_Ioo_right (hbc.trans hcd).le)))
      (hdisj hst hcd (k.mono_right (Ioo_subset_Ioo_left (hab.trans hbc).le))) z hz
  -- `x` commutes with the algebra of the gap
  have h₂ : ∀ z ∈ A.algebras (.ofIoo b c hbc), z * x = x * z := fun z hz ↦
    hx _ (ProperArc.isBounded_ofIoo b c hbc)
      (hdisj hbc hab (disjoint_left.2 fun y k k' ↦ k'.2.not_gt k.1))
      (hdisj hbc hcd (disjoint_left.2 fun y k k' ↦ k.2.not_gt k'.1)) z hz
  have hP : arcProjection (.ofIoo a d had) = arcProjection (.ofIoo a b hab) +
      arcProjection (.ofIoo b c hbc) + arcProjection (.ofIoo c d hcd) := by
    rw [← arcProjection_ofIoo_add hab hbc, ← arcProjection_ofIoo_add (hab.trans hbc) hcd]
  have hQ : arcProjection (.ofIoo a d had) * arcProjection (.ofIoo b c hbc) =
      arcProjection (.ofIoo b c hbc) := arcProjection_mul_of_le <| by
    change (ProperArc.ofIoo b c hbc : Set (OnePoint ℝ)) ⊆ ProperArc.ofIoo a d had
    rw [ProperArc.coe_ofIoo, ProperArc.coe_ofIoo]
    exact image_mono (Ioo_subset_Ioo hab.le hcd.le)
  have hac : arcProjection (.ofIoo a b hab) * arcProjection (.ofIoo c d hcd) = 0 :=
    arcProjection_mul_of_disjoint
      (hdisj hab hcd (disjoint_left.2 fun y k k' ↦ (k.2.trans hbc).not_gt k'.1))
  have hR : IsStarProjection (arcProjection (.ofIoo a b hab) + arcProjection (.ofIoo c d hcd)) :=
    (hp _).add (hp _) hac
  -- so `x` commutes with the exponential algebra of the complement of the two arcs
  have h₃ : x ∈ (expAlgebra e
      (1 - (arcProjection (.ofIoo a b hab) + arcProjection (.ofIoo c d hcd)))).commutant := by
    have hs : 1 - (arcProjection (.ofIoo a b hab) + arcProjection (.ofIoo c d hcd)) =
        (1 - arcProjection (.ofIoo a d had)) + arcProjection (.ofIoo b c hbc) := by
      rw [hP]; abel
    rw [VonNeumannAlgebra.mem_commutant_iff, hs]
    intro y hy
    have hy' : y ∈ (expAlgebra e ((1 - arcProjection (.ofIoo a d had)) +
      arcProjection (.ofIoo b c hbc)) : Set (H →L[ℂ] H)) := hy
    rw [he.expAlgebra_add (hp _).one_sub (hp _) (by rw [sub_mul, one_mul, hQ, sub_self])] at hy'
    refine (mem_centralizer_iff.1 hy' x (mem_centralizer_iff.2 ?_)).symm
    rintro z (hz | hz)
    · have hz' : z ∈ expAlgebra e (1 - arcProjection (.ofIoo a d had)) := hz
      rw [← he.commutant_expAlgebra (hp _), ← h.algebras_eq,
        VonNeumannAlgebra.mem_commutant_iff] at hz'
      exact (hz' x h₁).symm
    · exact h₂ z (by rw [h.algebras_eq]; exact hz)
  rw [← he.commutant_expAlgebra hR, VonNeumannAlgebra.commutant_commutant] at h₃
  have h₄ : x ∈ (expAlgebra e (arcProjection (.ofIoo a b hab) +
    arcProjection (.ofIoo c d hcd)) : Set (H →L[ℂ] H)) := h₃
  rw [he.expAlgebra_add (hp _) (hp _) hac] at h₄
  rw [← SetLike.mem_coe, CircleNet.coe_twoArcAlgebra, h.algebras_eq, h.algebras_eq]
  exact h₄

private theorem coe_mem_closure_ofIoo {a b x : ℝ} (hab : a < b) (ha : a ≤ x) (hb : x ≤ b) :
    (x : OnePoint ℝ) ∈ closure (ProperArc.ofIoo a b hab : Set (OnePoint ℝ)) := by
  rw [ProperArc.coe_ofIoo]
  exact image_closure_subset_closure_image OnePoint.continuous_coe
    (mem_image_of_mem _ (closure_Ioo hab.ne ▸ ⟨ha, hb⟩))

/-- Two-interval duality of the ultralocal net: for two bounded arcs with disjoint closures every
operator that commutes with the bounded arcs outside lies in the algebra of the two arcs.
`module: ultralocal-two-interval.duality` -/
theorem twoArcDual_eq (h : IsUltralocalNet e A) {I J : ProperArc} (hI : I.IsBounded)
    (hJ : J.IsBounded)
    (hIJ : Disjoint (closure (I : Set (OnePoint ℝ))) (closure (J : Set (OnePoint ℝ)))) :
    A.twoArcDual I J = A.twoArcAlgebra I J := by
  obtain ⟨u, hu, -⟩ := exists_isTurnTranslation
  obtain ⟨R, hR, -⟩ := h.exists_isRotationCovariant hu
  have hi := h.isStronglyAdditive.isInnerContinuous hR
  refine le_antisymm ?_ (A.twoArcAlgebra_le_twoArcDual I J)
  obtain ⟨a, b, hab, rfl⟩ := hI.eq_ofIoo
  obtain ⟨c, d, hcd, rfl⟩ := hJ.eq_ofIoo
  obtain hbc | hcb := lt_or_ge b c
  · exact h.twoArcDual_le_of_lt hi hab hbc hcd
  obtain hda | had := lt_or_ge d a
  · intro x hx
    have hx' : x ∈ A.twoArcDual (.ofIoo c d hcd) (.ofIoo a b hab) :=
      CircleNet.mem_twoArcDual_iff.2 fun K hK k k' ↦ CircleNet.mem_twoArcDual_iff.1 hx K hK k' k
    have := h.twoArcDual_le_of_lt hi hcd hda hab hx'
    rwa [← SetLike.mem_coe, CircleNet.coe_twoArcAlgebra, union_comm,
      ← CircleNet.coe_twoArcAlgebra] at this
  · exact (Set.disjoint_left.1 hIJ
      (coe_mem_closure_ofIoo hab (le_max_left _ _) (max_le hab.le hcb))
      (coe_mem_closure_ofIoo hcd (le_max_right _ _) (max_le had hcd.le))).elim

/-- The ultralocal net has finite two-interval index: the inclusion is an equality, so the identity
is an expectation with constant one. This is a consistency check of the condition. The net is not a
conformal field theory. `module: ultralocal-two-interval.index` -/
theorem hasFiniteTwoIntervalIndex (h : IsUltralocalNet e A) : A.HasFiniteTwoIntervalIndex :=
  fun _ _ hI hJ hIJ ↦ h.twoArcDual_eq hI hJ hIJ ▸ .refl _

end IsUltralocalNet

/-- There is a completely rational vacuum net on a space that is not finite-dimensional, and none of
its arc algebras is commutative. So the conditions, with finite two-interval index, hold together
outside dimension one. The example is an ultralocal net. It is not a conformal field theory, it is
no evidence for the uniform inverse theorem, and its heat has nothing to do with a Hamiltonian.
`module: ultralocal-two-interval.main` -/
theorem exists_isCompletelyRationalVacuumNet_not_commute :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (A : CircleNet H) (R : ℝ → unitary (H →L[ℂ] H)) (X : H →L[ℂ] H),
      ¬ FiniteDimensional ℂ H ∧ IsCompletelyRationalVacuumNet A R X ∧
        ∀ I, ∃ a ∈ A.algebras I, ∃ b ∈ A.algebras I, ¬ Commute a b := by
  obtain ⟨H, _, _, _, e, he⟩ := exists_isExponential TurnL2
  obtain ⟨A, hA⟩ := he.exists_isUltralocalNet
  obtain ⟨u, hu, -⟩ := exists_isTurnTranslation
  obtain ⟨R, hR, -⟩ := hA.exists_isRotationCovariant hu
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : TopologicalSpace.SeparableSpace H := he.separableSpace
  obtain ⟨X, hX⟩ := exists_netDynamics hR
  refine ⟨H, _, _, _, A, R, X, fun _ ↦ ?_, ⟨hX, hR, hA.isHaagDual, hA.isStronglyAdditive,
    hA.exists_localImplementers, hA.hasSplitProperty, hA.hasFiniteTwoIntervalIndex⟩,
    hA.exists_not_commute⟩
  -- infinitely many isometries with orthogonal ranges do not fit into a finite dimension
  obtain ⟨s, -, hs, -⟩ := hA.hasSplitProperty.exists_isometries A (fun I ↦ by
    obtain ⟨a, ha, b, -, hab⟩ := hA.exists_not_commute I
    exact ⟨a, ha, fun z hz ↦ hab (hz ▸ (Commute.one_left b).smul_left z)⟩) (.ofIoo 0 1 one_pos)
  have ho : Orthonormal ℂ fun n ↦ s n A.vacuum := orthonormal_iff_ite.2 fun m n ↦ by
    have h := congr(inner ℂ A.vacuum ($(hs m n) A.vacuum))
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
    refine h.trans ?_
    split_ifs <;> simp [inner_self_eq_norm_sq_to_K, A.vacuum_norm]
  exact Infinite.not_finite ho.linearIndependent.finite

end CftAnyons
