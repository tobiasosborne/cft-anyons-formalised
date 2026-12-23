/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FixedPointNet
public import CftAnyons.Defs.RotationWeightSpace
import CftAnyons.ForMathlib.InvariantVectors
import CftAnyons.ForMathlib.IsometryRestrictHom
import CftAnyons.Results.Nets.FixedPointCommutant
import CftAnyons.Results.Nets.ReehSchlieder

/-!
# The net of fixed points of a finite symmetry group

Let `G` be a finite symmetry group of a local Möbius-covariant net `A` and `j` an isometry onto the
invariant vectors. The restrictions of the operators of `A` that commute with `G` form a local
Möbius-covariant net, and it is Haag dual if `A` is. Uniqueness of the vacuum and trace-class heat
pass to every net of fixed points, also for infinite groups.

The vacuum is cyclic for the algebra of every arc by the Reeh-Schlieder theorem, and so for its
commutant, which contains the algebra of the complementary arc. So `commute_fixedPoints_iff` applies
to the commutant. It shows that the algebra of fixed points of an arc is a commutant and hence a von
Neumann algebra. Haag duality of `A` is not needed for this.
-/

@[expose] public section

open Set ContinuousLinearMap

namespace CftAnyons

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))} {j : K →ₗᵢ[ℂ] H}

open scoped Pointwise in
/-- The centralizer of a set that contains the adjoints of its elements is a von Neumann algebra. -/
private theorem exists_coe_eq_centralizer {s : Set (K →L[ℂ] K)} (hs : ∀ S ∈ s, star S ∈ s) :
    ∃ N : VonNeumannAlgebra K, (N : Set (K →L[ℂ] K)) = centralizer s := by
  have h : (StarSubalgebra.centralizer ℂ s : Set (K →L[ℂ] K)) = centralizer s := by
    rw [StarSubalgebra.coe_centralizer, union_eq_self_of_subset_right fun S hS ↦ ?_]
    simpa using hs _ hS
  exact ⟨⟨StarSubalgebra.centralizer ℂ s, by
    change centralizer (centralizer (StarSubalgebra.centralizer ℂ s : Set (K →L[ℂ] K))) =
      (StarSubalgebra.centralizer ℂ s : Set (K →L[ℂ] K))
    rw [h, centralizer_centralizer_centralizer]⟩, h⟩

/-- A symmetry group normalises the commutants of the arc algebras. -/
private theorem conj_mem_commutant (hG : A.IsSymmetryGroup G) (I : ProperArc) :
    ∀ u ∈ G, ∀ b ∈ (A.algebras I).commutant,
      (u : H →L[ℂ] H) * b * star (u : H →L[ℂ] H) ∈ (A.algebras I).commutant := by
  intro u hu b hb
  rw [VonNeumannAlgebra.mem_commutant_iff] at hb ⊢
  intro a ha
  have h1 : star (u : H →L[ℂ] H) * u = 1 := Unitary.coe_star_mul_self u
  have h2 : (u : H →L[ℂ] H) * star (u : H →L[ℂ] H) = 1 := Unitary.coe_mul_star_self u
  have h := hb _ (hG.conj_mem u⁻¹ (inv_mem hu) I a ha)
  rw [show ((u⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) = star (u : H →L[ℂ] H) from
    Unitary.coe_star, star_star] at h
  calc a * (u * b * star (u : H →L[ℂ] H))
      = u * (star (u : H →L[ℂ] H) * a * u * b) * star (u : H →L[ℂ] H) := by
        simp only [← mul_assoc, h2, one_mul]
    _ = u * b * star (u : H →L[ℂ] H) * a := by
        rw [h]
        simp only [mul_assoc, h2, mul_one]

/-- The vacuum is cyclic for the commutant of the algebra of an arc. -/
private theorem dense_commutant_vacuum (A : LocalMobiusNet H) (I : ProperArc) :
    Dense ((fun T : H →L[ℂ] H ↦ T A.vacuum) ''
      ((A.algebras I).commutant : Set (H →L[ℂ] H))) := by
  refine (A.hasCyclicSeparatingVacuum I.compl).1.mono (image_mono fun a ha ↦ ?_)
  have h := A.le_commutant_compl I.compl ha
  rwa [ProperArc.compl_compl] at h

/-- The restrictions of the operators of an arc algebra that commute with a finite symmetry group
form a von Neumann algebra. -/
private theorem exists_fixedAlgebra [Finite G] (hG : A.IsSymmetryGroup G)
    (hj : range j = {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ}) (I : ProperArc) :
    ∃ N : VonNeumannAlgebra K, ∀ T : K →L[ℂ] K, T ∈ N ↔
      ∃ a ∈ A.algebras I, (∀ u ∈ G, Commute a (u : H →L[ℂ] H)) ∧ ∀ ξ, j (T ξ) = a (j ξ) := by
  obtain ⟨N, hN⟩ := exists_coe_eq_centralizer (s := {S : K →L[ℂ] K |
    ∃ a ∈ (A.algebras I).commutant, (∀ u ∈ G, Commute a (u : H →L[ℂ] H)) ∧
      ∀ ξ, j (S ξ) = a (j ξ)}) (by
    rintro S ⟨a, ha, haG, hS⟩
    exact ⟨star a, star_mem ha, Commute.star_left_of_forall_mem haG,
      LinearIsometry.apply_star_eq_of_commute hj haG hS⟩)
  refine ⟨N, fun T ↦ ?_⟩
  have h := commute_fixedPoints_iff (dense_commutant_vacuum A I) G (conj_mem_commutant hG I)
    hG.vacuum j hj T
  rw [VonNeumannAlgebra.commutant_commutant] at h
  rw [← h, ← SetLike.mem_coe, hN]
  exact ⟨fun hT S a ha haG hS ↦ hT S ⟨a, ha, haG, hS⟩, fun hT S ⟨a, ha, haG, hS⟩ ↦
    hT S a ha haG hS⟩

/-- A unitary representation that commutes with the group restricts to the invariant vectors. -/
private theorem exists_restrict_representation {P : Type*} [Group P]
    (hj : range j = {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ}) (U : P →* unitary (H →L[ℂ] H))
    (hU : ∀ u ∈ G, ∀ m, Commute (u : H →L[ℂ] H) (U m : H →L[ℂ] H)) :
    ∃ V : P →* unitary (K →L[ℂ] K),
      ∀ m ξ, j ((V m : K →L[ℂ] K) ξ) = (U m : H →L[ℂ] H) (j ξ) := by
  obtain ⟨R, hR⟩ := j.exists_monoidHom_apply_eq
    (Unitary.linearIsometryEquiv.toMonoidHom.comp U) fun m ξ ↦
      ⟨_, LinearIsometry.apply_adjoint_apply_of_commute hj (fun u hu ↦ (hU u hu m).symm) ξ⟩
  exact ⟨Unitary.linearIsometryEquiv.symm.toMonoidHom.comp R, hR⟩

omit [CompleteSpace H] [CompleteSpace K] in
/-- The conjugate of the restriction of an operator is the restriction of the conjugate. -/
private theorem apply_conj_eq {V V' T : K →L[ℂ] K} {U U' a : H →L[ℂ] H}
    (hV : ∀ ξ, j (V ξ) = U (j ξ)) (hV' : ∀ ξ, j (V' ξ) = U' (j ξ))
    (hT : ∀ ξ, j (T ξ) = a (j ξ)) (ξ : K) : j ((V * T * V') ξ) = (U * a * U') (j ξ) := by
  simp only [mul_apply_eq_comp, hV, hT, hV']

/-- Let `G` be a finite symmetry group of a local Möbius-covariant net `A` and `j` an isometry onto
the invariant vectors. The restrictions to the invariant vectors of the operators of `A` that
commute with `G` form a local Möbius-covariant net. `module: fixed-point-net-exists.exists` -/
theorem LocalMobiusNet.IsSymmetryGroup.exists_isFixedPointNet {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))} {j : K →ₗᵢ[ℂ] H}
    [Finite G] (hG : A.IsSymmetryGroup G)
    (hj : range j = {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ}) :
    ∃ B : LocalMobiusNet K, IsFixedPointNet A G j B := by
  choose N hN using exists_fixedAlgebra hG hj
  obtain ⟨V, hV⟩ := exists_restrict_representation hj A.U hG.commute
  obtain ⟨ω, hω⟩ : A.vacuum ∈ range j := by rw [hj]; exact hG.vacuum
  -- conjugation maps the algebra of an arc into that of the image arc
  have hconj (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) (I : ProperArc) :
      ∀ T ∈ N I, (V g : K →L[ℂ] K) * T * (V g⁻¹ : K →L[ℂ] K) ∈ N (g • I) := by
    intro T hT
    obtain ⟨a, ha, haG, hTa⟩ := (hN I T).1 hT
    refine (hN _ _).2 ⟨_, ?_, fun u hu ↦ ((hG.commute u hu g).symm.mul_left (haG u hu)).mul_left
      (hG.commute u hu g⁻¹).symm, apply_conj_eq (hV g) (hV g⁻¹) hTa⟩
    have := mem_image_of_mem (fun T : H →L[ℂ] H ↦ (A.U g : H →L[ℂ] H) * T *
      (A.U g⁻¹ : H →L[ℂ] H)) (SetLike.mem_coe.2 ha)
    rwa [A.covariance g I] at this
  have hdense (I : ProperArc) : Dense ((fun T : K →L[ℂ] K ↦ T ω) '' (N I : Set (K →L[ℂ] K))) := by
    have hsurj : Function.Surjective (adjoint j.toContinuousLinearMap) := fun ξ ↦
      ⟨j ξ, LinearIsometry.adjoint_apply_apply j ξ⟩
    refine (hsurj.denseRange.dense_image (adjoint j.toContinuousLinearMap).continuous
      (A.hasCyclicSeparatingVacuum I).1).mono ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨adjoint j.toContinuousLinearMap ∘L x ∘L j.toContinuousLinearMap, (hN I _).2
      (LinearIsometry.exists_mem_commute_apply_adjoint_apply (fun u hu ↦ hG.conj_mem u hu I) hj
        hx), ?_⟩
    change adjoint j.toContinuousLinearMap (x (j ω)) = _
    rw [hω]
    rfl
  exact ⟨{
    algebras := ⟨N, fun I J hIJ T hT ↦ by
      obtain ⟨a, ha, h⟩ := (hN I T).1 hT
      exact (hN J T).2 ⟨a, A.algebras.monotone hIJ ha, h⟩⟩
    locality := fun {I J} hIJ S hS T hT ↦ by
      obtain ⟨a, ha, -, hSa⟩ := (hN I S).1 hS
      obtain ⟨b, hb, -, hTb⟩ := (hN J T).1 hT
      ext ξ
      refine j.injective ?_
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hSa, hTb, hTb, hSa, ← mul_apply_eq_comp,
        ← mul_apply_eq_comp, (A.locality hIJ a ha b hb).eq]
    U := V
    stronglyContinuous := fun ξ ↦ by
      rw [← j.isometry.comp_continuous_iff]
      exact (A.stronglyContinuous (j ξ)).congr fun g ↦ (hV g ξ).symm
    covariance := fun g I ↦ by
      refine Subset.antisymm (image_subset_iff.2 (hconj g I)) fun T hT ↦
        ⟨(V g⁻¹ : K →L[ℂ] K) * T * (V g : K →L[ℂ] K), ?_, ?_⟩
      · have := hconj g⁻¹ (g • I) T hT
        rwa [inv_smul_smul, inv_inv] at this
      · have h1 : (V g : K →L[ℂ] K) * (V g⁻¹ : K →L[ℂ] K) = 1 := by
          rw [← Submonoid.coe_mul, ← map_mul, mul_inv_cancel, map_one, Submonoid.coe_one]
        change (V g : K →L[ℂ] K) * ((V g⁻¹ : K →L[ℂ] K) * T * V g) * (V g⁻¹ : K →L[ℂ] K) = T
        rw [mul_assoc (V g⁻¹ : K →L[ℂ] K), ← mul_assoc, h1, one_mul, mul_assoc, h1, mul_one]
    positiveEnergy := fun n hn ξ hξ ↦ j.injective <| by
      rw [map_zero]
      refine A.positiveEnergy n hn (j ξ) fun θ ↦ ?_
      rw [← hV, hξ, map_smul]
    vacuum := ω
    vacuum_norm := by rw [← j.norm_map, hω, A.vacuum_norm]
    vacuum_invariant := fun g ↦ j.injective <| by rw [hV, hω, A.vacuum_invariant]
    vacuum_cyclic := (hdense (Classical.arbitrary ProperArc)).mono <| image_mono <|
      (subset_iUnion (fun I ↦ (N I : Set (K →L[ℂ] K))) _).trans
        subset_centralizer_centralizer }, hj, hN, hV, hω⟩

/-- There is at most one net of fixed points of a group `G` in `A` along a given isometry.
`module: fixed-point-net-exists.unique` -/
theorem IsFixedPointNet.unique {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))} {j : K →ₗᵢ[ℂ] H}
    {B : LocalMobiusNet K}
    {B' : LocalMobiusNet K} (h : IsFixedPointNet A G j B)
    (h' : IsFixedPointNet A G j B') : B = B' := by
  have h1 : B.algebras = B'.algebras := by
    ext I T
    rw [h.mem_algebras, h'.mem_algebras]
  have h2 : B.U = B'.U := by
    ext m ξ
    exact j.injective ((h.map_U m ξ).trans (h'.map_U m ξ).symm)
  have h3 : B.vacuum = B'.vacuum := j.injective (h.map_vacuum.trans h'.map_vacuum.symm)
  cases B; cases B'
  simp only at h1 h2 h3
  subst h1 h2 h3
  rfl

/-- The net of fixed points of a finite symmetry group in a Haag dual net is Haag dual.
`module: fixed-point-net-exists.haag` -/
theorem IsFixedPointNet.isHaagDual {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))} {j : K →ₗᵢ[ℂ] H}
    {B : LocalMobiusNet K}
    [Finite G] (hG : A.IsSymmetryGroup G)
    (h : IsFixedPointNet A G j B) (hA : A.toCircleNet.IsHaagDual) : B.toCircleNet.IsHaagDual := by
  intro I
  change B.algebras I.compl = (B.algebras I).commutant
  have hA' : A.algebras I.compl = (A.algebras I).commutant := hA I
  have hΩ : Dense ((fun T : H →L[ℂ] H ↦ T A.vacuum) '' (A.algebras I : Set (H →L[ℂ] H))) :=
    (A.hasCyclicSeparatingVacuum I).1
  ext T
  rw [h.mem_algebras, hA', VonNeumannAlgebra.mem_commutant_iff,
    ← commute_fixedPoints_iff hΩ G (fun u hu ↦ hG.conj_mem u hu I) hG.vacuum j h.range T]
  exact ⟨fun hT S hS ↦ by
    obtain ⟨a, ha, haG, hSa⟩ := (h.mem_algebras I S).1 hS
    exact hT S a ha haG hSa, fun hT S a ha haG hSa ↦
      hT S ((h.mem_algebras I S).2 ⟨a, ha, haG, hSa⟩)⟩

/-- If the vacuum of `A` is the only invariant vector up to scalars, the same holds for a net of
fixed points in `A`. `module: fixed-point-net-exists.vacuum` -/
theorem IsFixedPointNet.hasUniqueVacuum {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))} {j : K →ₗᵢ[ℂ] H}
    {B : LocalMobiusNet K}
    (h : IsFixedPointNet A G j B) (hA : A.HasUniqueVacuum) :
    B.HasUniqueVacuum := by
  intro ξ hξ
  obtain ⟨z, hz⟩ := hA (j ξ) fun g ↦ by rw [← h.map_U, hξ]
  exact ⟨z, j.injective (by rw [hz, map_smul, h.map_vacuum])⟩

/-- If the rotations of `A` have trace-class heat, so have those of a net of fixed points in `A`.
`module: fixed-point-net-exists.heat` -/
theorem IsFixedPointNet.hasTraceClassRotationHeat {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))} {j : K →ₗᵢ[ℂ] H}
    {B : LocalMobiusNet K}
    (h : IsFixedPointNet A G j B)
    (hA : HasTraceClassRotationHeat A.U) : HasTraceClassRotationHeat B.U := by
  let f (n : ℕ) : rotationWeightSpace B.U n →ₗ[ℂ] rotationWeightSpace A.U n :=
    j.toLinearMap.restrict fun ξ hξ θ ↦ by
      change (A.U (mobiusRot θ) : H →L[ℂ] H) (j ξ) = _ • j ξ
      rw [← h.map_U, hξ θ, map_smul]
  have hf (n : ℕ) : Function.Injective (f n) := fun ξ η hξη ↦
    Subtype.ext (j.injective (congrArg Subtype.val hξη))
  have := hA.finiteDimensional
  refine ⟨fun n ↦ .of_injective (f n) (hf n), fun t ht ↦ (hA.summable t ht).of_nonneg_of_le
    (fun n ↦ by positivity) fun n ↦ ?_⟩
  gcongr
  exact LinearMap.finrank_le_finrank_of_injective (hf n)

end CftAnyons
