/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FiniteSpinTower
public import CftAnyons.Defs.RationalVacuumNet
public import CftAnyons.Defs.SplitProperty
public import CftAnyons.Defs.UltralocalNet
import CftAnyons.Results.Nets.ArcProjectionRules
import CftAnyons.Results.Nets.CircleNetConsequences
import CftAnyons.Results.Nets.ExponentialAlgebraRules
import CftAnyons.Results.Nets.ExponentialVectors
import CftAnyons.Results.Nets.RigidityFromChargeCancellation
import CftAnyons.Results.Nets.RotationHeat
import CftAnyons.Results.Nets.SpatialSplit
import CftAnyons.Results.Nets.TypeOneRigidity
import CftAnyons.Results.Nets.UltralocalCode
import CftAnyons.Results.Nets.UltralocalImplementers
import CftAnyons.Results.Nets.UltralocalNetExists
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# A rational vacuum net on an infinite-dimensional space

The ultralocal net satisfies all conditions of a rational vacuum net together, on a space that is
not finite-dimensional and with arc algebras that are not commutative, and it has a cyclic vector
code. This shows only that these conditions hold together outside dimension one. The net is not a
conformal field theory, it is no evidence for the uniform inverse theorem, and its heat, which is
made from the rotations, has nothing to do with a Hamiltonian.
-/

@[expose] public section

open MeasureTheory Module Set

namespace CftAnyons

open scoped HilbertTensor

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The algebra of an arc of the ultralocal net consists of all operators on a tensor factor. -/
private theorem IsUltralocalNet.exists_leftFactor {e : TurnL2 → H} {A : CircleNet H}
    (h : IsUltralocalNet e A) (I : ProperArc) :
    ∃ (E F : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
      (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F) (_ : CompleteSpace F)
      (U : E ⊗̂ F ≃ₗᵢ[ℂ] H), (A.algebras I : Set (H →L[ℂ] H)) =
        range fun a ↦ U.conjStarAlgEquiv (HilbertTensor.map a 1) := by
  obtain ⟨U, -, hU, -⟩ := h.isExponential.exists_factor (isStarProjection_arcProjection I)
  exact ⟨_, _, _, _, (Submodule.isClosed_topologicalClosure _).completeSpace_coe, _, _,
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe, U,
    (congrArg SetLike.coe (h.algebras_eq I)).trans hU⟩

/-- The ultralocal net has the split property, because its arc algebras are type I factors.
`module: ultralocal-example.split` -/
theorem IsUltralocalNet.hasSplitProperty {e : TurnL2 → H} {A : CircleNet H}
    (h : IsUltralocalNet e A) : A.HasSplitProperty := by
  intro J I hJI
  obtain ⟨E, F, _, _, _, _, _, _, U, hU⟩ := h.exists_leftFactor J
  refine ⟨A.algebras J, ⟨E, F, _, _, inferInstance, _, _, inferInstance, U.symm, fun T ↦ ?_⟩,
    le_rfl, A.algebras.monotone (subset_closure.trans hJI)⟩
  rw [← SetLike.mem_coe, hU]
  refine exists_congr fun a ↦ ?_
  rw [← LinearIsometryEquiv.symm_conjStarAlgEquiv, StarAlgEquiv.symm_apply_eq, eq_comm]

/-- The ultralocal net has local rigidity, because the algebra of a bounded arc is a type I
factor. -/
private theorem IsUltralocalNet.hasLocalRigidity {e : TurnL2 → H} {A : CircleNet H}
    (h : IsUltralocalNet e A) (hi : A.IsInnerContinuous) : A.HasLocalRigidity := by
  obtain ⟨E, F, _, _, _, _, _, _, U, hU⟩ := h.exists_leftFactor (.ofIoo 0 1 zero_lt_one)
  exact h.isHaagDual.hasLocalRigidity_of_leftFactor h.isStronglyAdditive hi _
    (ProperArc.isBounded_ofIoo 0 1 _) U hU

/-- A spatially split net on a finite-dimensional space has commuting operators only. -/
private theorem CircleNet.HasSpatialSplit.commute_of_finiteDimensional {A : CircleNet H}
    (hs : A.HasSpatialSplit) [FiniteDimensional ℂ H] (a b : H →L[ℂ] H) : Commute a b := by
  have hc {a b : ℝ} (hab : a < b) : closure (ProperArc.ofIoo a b hab : Set (OnePoint ℝ)) ⊆
      ((↑) : ℝ → OnePoint ℝ) '' Icc a b := by
    rw [ProperArc.coe_ofIoo]
    exact (isCompact_Icc.image OnePoint.continuous_coe).isClosed.closure_subset_iff.mpr
      (image_mono Ioo_subset_Icc_self)
  have hd : Disjoint (closure (ProperArc.ofIoo 0 1 (by norm_num) : Set (OnePoint ℝ)))
      (closure (ProperArc.ofIoo 2 3 (by norm_num) : Set (OnePoint ℝ))) := by
    refine .mono (hc _) (hc _) ((disjoint_image_iff OnePoint.coe_injective).mpr ?_)
    exact Set.disjoint_left.mpr fun x hx hy ↦ by linarith [hx.2, hy.1]
  obtain ⟨W, -⟩ := hs _ _ hd
  let c := (stdOrthonormalBasis ℂ H).toHilbertBasis
  have hf : finrank ℂ H = finrank ℂ H * finrank ℂ H := by
    simpa using W.toLinearEquiv.finrank_eq.trans
      (finrank_eq_card_basis (c.tensor c).toOrthonormalBasis.toBasis)
  have hv : A.vacuum ≠ 0 := by rw [← norm_ne_zero_iff, A.vacuum_norm]; exact one_ne_zero
  have : Nontrivial H := ⟨_, _, hv⟩
  have h₁ : finrank ℂ H = 1 := (Nat.mul_eq_left finrank_pos.ne').mp hf.symm
  have hsc (T : H →L[ℂ] H) : ∃ z : ℂ, T = z • 1 := by
    obtain ⟨z, hz⟩ := (finrank_eq_one_iff_of_ne_zero' _ hv).mp h₁ (T A.vacuum)
    refine ⟨z, ContinuousLinearMap.ext fun x ↦ ?_⟩
    obtain ⟨t, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' _ hv).mp h₁ x
    simp [← hz, smul_comm t z]
  obtain ⟨z, rfl⟩ := hsc a
  exact (Commute.one_left b).smul_left z

/-- There is a rational vacuum net with a cyclic vector code on a space that is not
finite-dimensional, and none of its arc algebras is commutative. The conditions of a rational vacuum
net therefore hold together outside dimension one. The example is an ultralocal net. It is not a
conformal field theory, it is no evidence for the uniform inverse theorem, and its heat has nothing
to do with a Hamiltonian. `module: ultralocal-example.main` -/
theorem exists_isRationalVacuumNet_code :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (A : CircleNet H) (R : ℝ → unitary (H →L[ℂ] H)) (X : H →L[ℂ] H),
      ¬ FiniteDimensional ℂ H ∧ IsRationalVacuumNet A R X ∧ Nonempty (CyclicVectorCode A R) ∧
        ∀ I, ∃ a ∈ A.algebras I, ∃ b ∈ A.algebras I, ¬ Commute a b := by
  obtain ⟨H, _, _, _, e, he⟩ := exists_isExponential TurnL2
  obtain ⟨A, hA⟩ := he.exists_isUltralocalNet
  obtain ⟨u, hu, -⟩ := exists_isTurnTranslation
  obtain ⟨R, hR, hRe⟩ := hA.exists_isRotationCovariant hu
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : TopologicalSpace.SeparableSpace H := he.separableSpace
  obtain ⟨X, hX⟩ := exists_netDynamics hR
  have hi := hA.isStronglyAdditive.isInnerContinuous hR
  have hs : A.HasSpatialSplit :=
    CircleNet.HasSplitProperty.hasSpatialSplit A hR hA.isStronglyAdditive hA.isHaagDual
      hA.hasSplitProperty
  refine ⟨H, _, _, _, A, R, X, fun _ ↦ ?_, ⟨hX, hR, hA.isHaagDual, hA.isStronglyAdditive,
    hA.exists_localImplementers, hA.hasSplitProperty, ?_⟩, hA.nonempty_cyclicVectorCode hu hRe,
    hA.exists_not_commute⟩
  · obtain ⟨a, -, b, -, hab⟩ := hA.exists_not_commute (.ofIoo 0 1 zero_lt_one)
    exact hab (hs.commute_of_finiteDimensional a b)
  · exact (CircleNet.hasLocalRigidity_iff_hasChargeCancellation hA.isHaagDual
      hA.isStronglyAdditive hi).mp (hA.hasLocalRigidity hi)

end CftAnyons
