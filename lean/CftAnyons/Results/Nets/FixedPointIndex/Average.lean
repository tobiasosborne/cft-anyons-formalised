/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FixedPointNet
public import CftAnyons.Defs.SplitProperty
public import CftAnyons.Defs.TwoIntervalIndex
import CftAnyons.ForMathlib.CommutingProductsDensity
import CftAnyons.Results.Nets.FixedPointIndex.Restriction
import CftAnyons.Results.Nets.SpatialSplit

/-!
# The average over two copies of the symmetry group

Let `L₁`, `L₂` be arcs with disjoint closures. By the spatial splitting a symmetry group `G` has
unitaries `Z v` that commute with the algebra of `L₁` and act on the algebra of `L₂` like `v`. The
average over the products of `Z v` with `G`, followed by the restriction to the fixed vectors, takes
the algebra of the two arcs into the algebra of the two arcs for the net of fixed points. On
products of members of the two arc algebras this is a computation. The rest is strong density.
-/

@[expose] public section

open ContinuousLinearMap Set TopologicalSpace

namespace CftAnyons

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))} {j : K →ₗᵢ[ℂ] H}
  {B : LocalMobiusNet K}

/-- For arcs `L₁`, `L₂` with disjoint closures a symmetry group acts by unitaries `Z v` that commute
with the algebra of `L₁` and act on the algebra of `L₂` like `v`.
A step in the proof of `module: fixed-point-index.main`. -/
theorem LocalMobiusNet.IsSymmetryGroup.exists_second_arc_unitaries [SeparableSpace H]
    (hG : A.IsSymmetryGroup G) (hhaag : A.toCircleNet.IsHaagDual)
    (hadd : A.toCircleNet.IsStronglyAdditive) (hs : A.toCircleNet.HasSplitProperty)
    {L₁ L₂ : ProperArc}
    (hd : Disjoint (closure (L₁ : Set (OnePoint ℝ))) (closure (L₂ : Set (OnePoint ℝ)))) :
    ∃ Z : G → H →L[ℂ] H, (∀ v, star (Z v) * Z v = 1) ∧ (∀ v, Z v * star (Z v) = 1) ∧ Z 1 = 1 ∧
      (∀ v, ∀ a ∈ A.algebras L₁, Z v * a * star (Z v) = a) ∧
      ∀ v, ∀ a ∈ A.algebras L₂,
        Z v * a * star (Z v) = (v.1 : H →L[ℂ] H) * a * star (v.1 : H →L[ℂ] H) := by
  obtain ⟨W, hW⟩ := CircleNet.HasSplitProperty.hasSpatialSplit A.toCircleNet
    A.toCircleNet_isRotationCovariant hadd hhaag hs L₁ L₂ hd
  let θ := W.conjStarAlgEquiv
  have hW₁ (a) (ha : a ∈ A.algebras L₁) : θ a = HilbertTensor.map a 1 := by
    simpa using hW a ha 1 (one_mem _)
  have hW₂ (a) (ha : a ∈ A.algebras L₂) : θ a = HilbertTensor.map 1 a := by
    simpa using hW 1 (one_mem _) a ha
  have h₁ (v : G) : star (v.1 : H →L[ℂ] H) * v.1 = 1 := Unitary.coe_star_mul_self v.1
  have h₂ (v : G) : (v.1 : H →L[ℂ] H) * star (v.1 : H →L[ℂ] H) = 1 :=
    Unitary.coe_mul_star_self v.1
  have hθ (x) : θ (θ.symm x) = x := θ.apply_symm_apply x
  have hinj : Function.Injective θ := EquivLike.injective θ
  refine ⟨fun v ↦ θ.symm (HilbertTensor.map 1 (v.1 : H →L[ℂ] H)), fun v ↦ hinj ?_,
    fun v ↦ hinj ?_, hinj ?_, fun v a ha ↦ hinj ?_, fun v a ha ↦ hinj ?_⟩
  · rw [map_mul, map_star, hθ, HilbertTensor.star_map, HilbertTensor.map_mul_map, h₁, star_one,
      one_mul, HilbertTensor.map_one, map_one]
  · rw [map_mul, map_star, hθ, HilbertTensor.star_map, HilbertTensor.map_mul_map, h₂, star_one,
      one_mul, HilbertTensor.map_one, map_one]
  · rw [hθ, map_one]
    exact HilbertTensor.map_one
  · rw [map_mul, map_mul, map_star, hθ, hW₁ a ha, HilbertTensor.star_map,
      HilbertTensor.map_mul_map, HilbertTensor.map_mul_map, star_one, one_mul, mul_one, mul_one, h₂]
  · rw [map_mul, map_mul, map_star, hθ, hW₂ a ha, hW₂ _ (hG.conj_mem v.1 v.2 L₂ a ha),
      HilbertTensor.star_map, HilbertTensor.map_mul_map, HilbertTensor.map_mul_map, star_one,
      one_mul, one_mul]

/-- Let `Z v` commute with the algebra of `L₁` and act on the algebra of `L₂` like `v`. For a member
`T` of the algebra of the two arcs that commutes with `G`, the average of the operators
`Z v T (Z v)†` restricts to a member of the algebra of the two arcs for the net of fixed points.
A step in the proof of `module: fixed-point-index.main`. -/
theorem IsFixedPointNet.average_mem [Fintype G] (hG : A.IsSymmetryGroup G)
    (h : IsFixedPointNet A G j B) {L₁ L₂ : ProperArc}
    (hd : Disjoint (L₁ : Set (OnePoint ℝ)) L₂) {Z : G → H →L[ℂ] H}
    (h₀ : ∀ v, star (Z v) * Z v = 1) (h₁ : ∀ v, ∀ a ∈ A.algebras L₁, Z v * a * star (Z v) = a)
    (h₂ : ∀ v, ∀ a ∈ A.algebras L₂,
      Z v * a * star (Z v) = (v.1 : H →L[ℂ] H) * a * star (v.1 : H →L[ℂ] H))
    {T : H →L[ℂ] H} (hT : T ∈ A.toCircleNet.twoArcAlgebra L₁ L₂)
    (hTG : ∀ u ∈ G, Commute T (u : H →L[ℂ] H)) :
    ((Fintype.card G : ℝ)⁻¹ : ℂ) • ∑ v, adjoint j.toContinuousLinearMap ∘L
      (Z v * T * star (Z v)) ∘L j.toContinuousLinearMap ∈ B.toCircleNet.twoArcAlgebra L₁ L₂ := by
  set J := j.toContinuousLinearMap
  have hv₁ (v : G) : star (v.1 : H →L[ℂ] H) * v.1 = 1 := Unitary.coe_star_mul_self v.1
  have hv₂ (v : G) : (v.1 : H →L[ℂ] H) * star (v.1 : H →L[ℂ] H) = 1 :=
    Unitary.coe_mul_star_self v.1
  let c (u : G) (a : H →L[ℂ] H) : H →L[ℂ] H := (u.1 : H →L[ℂ] H) * a * star (u.1 : H →L[ℂ] H)
  -- the average over the two copies of the group, without the normalisation
  let Φ : (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K) :=
    { toFun := fun T ↦ ∑ u : G, ∑ v : G, adjoint J ∘L (Z v * c u T * star (Z v)) ∘L J
      map_add' := fun S T ↦ by
        simp only [c, mul_add, add_mul, add_comp, comp_add, Finset.sum_add_distrib]
      map_smul' := fun z T ↦ by
        simp only [c, mul_smul_comm, smul_mul_assoc, smul_comp, comp_smul, Finset.smul_sum,
          RingHom.id_apply] }
  have hΦ : Continuous fun T : H →Lₚₜ[ℂ] H ↦
      (show K →Lₚₜ[ℂ] K from Φ (show H →L[ℂ] H from T)) := by
    refine PointwiseConvergenceCLM.continuous_of_continuous_eval fun ξ ↦ ?_
    have hev (η : H) : Continuous fun X : H →Lₚₜ[ℂ] H ↦ X η := continuous_eval_const η
    have : Continuous fun X : H →Lₚₜ[ℂ] H ↦ ∑ u : G, ∑ v : G, adjoint J (Z v
        ((u.1 : H →L[ℂ] H) (X (star (u.1 : H →L[ℂ] H) (star (Z v) (J ξ)))))) := by
      refine continuous_finsetSum _ fun u _ ↦ continuous_finsetSum _ fun v _ ↦ ?_
      exact (adjoint J).continuous.comp ((Z v).continuous.comp
        ((u.1 : H →L[ℂ] H).continuous.comp (hev _)))
    convert this using 2 with X
    change (∑ u : G, ∑ v : G, adjoint J ∘L (Z v * c u (show H →L[ℂ] H from X) * star (Z v)) ∘L J) ξ
      = _
    simp only [sum_apply]
    rfl
  -- on a product it is the product of the restrictions of two averages
  have hprod : ∀ a ∈ A.algebras L₁, ∀ b ∈ A.algebras L₂,
      Φ (a * b) ∈ B.toCircleNet.twoArcAlgebra L₁ L₂ := by
    intro a ha b hb
    have hcv (u v : G) : c v (c u b) = c (v * u) b := by
      change (v.1 : H →L[ℂ] H) * (u.1 * b * star (u.1 : H →L[ℂ] H)) * star (v.1 : H →L[ℂ] H) =
        (v.1 : H →L[ℂ] H) * u.1 * b * star ((v.1 : H →L[ℂ] H) * u.1)
      rw [star_mul]; simp only [mul_assoc]
    have hZ (u v : G) : Z v * c u (a * b) * star (Z v) = c u a * c (v * u) b := by
      have hm : c u (a * b) = c u a * c u b := by
        calc c u (a * b) = u.1 * a * 1 * b * star (u.1 : H →L[ℂ] H) := by
              simp only [c, mul_one, mul_assoc]
          _ = _ := by rw [← hv₁ u]; simp only [c, mul_assoc]
      calc Z v * c u (a * b) * star (Z v) = Z v * c u a * 1 * c u b * star (Z v) := by
            rw [hm]; simp only [mul_one, mul_assoc]
        _ = (Z v * c u a * star (Z v)) * (Z v * c u b * star (Z v)) := by
            rw [← h₀ v]; simp only [mul_assoc]
        _ = _ := by
            rw [h₁ v _ (hG.conj_mem u.1 u.2 L₁ a ha), h₂ v _ (hG.conj_mem u.1 u.2 L₂ b hb)]
            exact congrArg (c u a * ·) (hcv u v)
    have hsum : Φ (a * b) = adjoint J ∘L ((∑ u, c u a) * ∑ u, c u b) ∘L J := by
      change ∑ u : G, ∑ v : G, adjoint J ∘L (Z v * c u (a * b) * star (Z v)) ∘L J = _
      simp only [hZ, ← comp_finsetSum, ← finsetSum_comp, ← Finset.mul_sum]
      congr 2
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ ↦ congrArg (c u a * ·)
        (Fintype.sum_equiv (Equiv.mulRight u) _ _ fun v ↦ rfl)
    have hres {L : ProperArc} {x : H →L[ℂ] H} (hx : x ∈ A.algebras L) :
        adjoint J ∘L (∑ u, c u x) ∘L J ∈ B.algebras L :=
      (h.mem_algebras L _).2 ⟨_, sum_mem fun u _ ↦ hG.conj_mem u.1 u.2 L x hx,
        commute_sum_conj x, intertwines_compress h.range (commute_sum_conj x)⟩
    have hmul : Φ (a * b) =
        (adjoint J ∘L (∑ u, c u a) ∘L J) * (adjoint J ∘L (∑ u, c u b) ∘L J) := by
      rw [hsum]
      calc adjoint J ∘L ((∑ u, c u a) * ∑ u, c u b) ∘L J
          = (adjoint J ∘L ∑ u, c u a) ∘L (∑ u, c u b) ∘L J := rfl
        _ = _ := by
          rw [adjoint_comp_eq h.range (commute_sum_conj a)
            (intertwines_compress h.range (commute_sum_conj a))]
          rfl
    rw [hmul]
    exact mul_mem (B.toCircleNet.left_le_twoArcAlgebra L₁ L₂ (hres ha))
      (B.toCircleNet.right_le_twoArcAlgebra L₁ L₂ (hres hb))
  have hmem : Φ T ∈ B.toCircleNet.twoArcAlgebra L₁ L₂ :=
    VonNeumannAlgebra.map_mem_of_forall_mul_mem (A.locality hd) hΦ hprod
      (by rwa [← SetLike.mem_coe, CircleNet.coe_twoArcAlgebra] at hT)
  -- for a fixed point the sum over the first copy of the group is trivial
  have hcT (u : G) : c u T = T := by
    change (u.1 : H →L[ℂ] H) * T * star (u.1 : H →L[ℂ] H) = T
    rw [← (hTG u.1 u.2).eq, mul_assoc, hv₂, mul_one]
  have hcard : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hΦT : ∑ v, adjoint J ∘L (Z v * T * star (Z v)) ∘L J = (Fintype.card G : ℂ)⁻¹ • Φ T := by
    change _ = (Fintype.card G : ℂ)⁻¹ •
      ∑ u : G, ∑ v : G, adjoint J ∘L (Z v * c u T * star (Z v)) ∘L J
    simp only [hcT, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  rw [hΦT]
  exact (B.toCircleNet.twoArcAlgebra L₁ L₂).smul_mem
    ((B.toCircleNet.twoArcAlgebra L₁ L₂).smul_mem hmem _) _

end CftAnyons
