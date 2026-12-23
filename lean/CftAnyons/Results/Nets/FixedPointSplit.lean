/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FixedPointNet
public import CftAnyons.Defs.SplitProperty
import CftAnyons.ForMathlib.OperatorIntertwining
import CftAnyons.Results.Nets.ChargedIsometries
import CftAnyons.Results.Nets.FixedPointNetExists
import CftAnyons.Results.Nets.IntertwinerBernstein
import CftAnyons.Results.Nets.SpatialSplit

/-!
# The split property of the net of fixed points

Let the closure of the arc `J` lie in the arc `I`, and let `B` be the net of fixed points of a
finite symmetry group of `A` on `K`. The spatial splitting `H ≃ H ⊗̂ H` of `A` for `J` and the
complement of `I`, together with the isometries `H → K` that absorb the operators of an arc, gives
isometries `K → K ⊗̂ K` and `K ⊗̂ K → K`. Both intertwine `T₁` with `T₁ ⊗ 1` and `T₂` with `1 ⊗ T₂`,
for `T₁` in the algebra of `J` and `T₂` in that of the complement of `I`. By the Cantor–Bernstein
theorem for intertwining isometries there is a unitary with this property. It carries the operators
`c ⊗ 1` to a type I factor that contains the algebra of `J` and commutes with that of the complement
of `I`. By Haag duality of `B` it lies in the algebra of `I`.
-/

@[expose] public section

open ContinuousLinearMap Set

universe w

namespace CftAnyons

open scoped HilbertTensor Pointwise

/-! ### Arcs -/

/-- If `J` is compactly inside `I`, an arc in `I` misses `J`. -/
private theorem ProperArc.CompactlyInside.exists_disjoint {J I : ProperArc}
    (h : J.CompactlyInside I) :
    ∃ L : ProperArc, L ≤ I ∧ Disjoint (L : Set (OnePoint ℝ)) J := by
  obtain ⟨a, a', b', b, h₁, h₂, h₃, hb, hJ, hI⟩ := h.exists_turns
  refine ⟨.ofTurnIoo a a' h₁ (by linarith), ?_, ?_⟩
  · change (ProperArc.ofTurnIoo a a' _ _ : Set (OnePoint ℝ)) ⊆ I
    rw [ProperArc.coe_ofTurnIoo, hI]
    exact image_mono (Ioo_subset_Ioo_right (h₂.trans h₃).le)
  · rw [ProperArc.coe_ofTurnIoo, hJ]
    refine disjoint_image_image fun s hs t ht hst ↦ ?_
    have := circleTurnPoint_injOn_Ico a ⟨hs.1.le, by linarith [hs.2]⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ hst
    linarith [hs.2, ht.1]

/-- If `J` is compactly inside `I`, the closures of `J` and of the complement of `I` are
disjoint. -/
private theorem ProperArc.CompactlyInside.disjoint_closure_compl {J I : ProperArc}
    (h : J.CompactlyInside I) :
    Disjoint (closure (J : Set (OnePoint ℝ))) (closure (I.compl : Set (OnePoint ℝ))) :=
  disjoint_compl_right.mono h
    (closure_minimal I.disjoint_compl.subset_compl_left I.isOpen.isClosed_compl)

/-! ### Operators on tensor products -/

section tensor

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The tensor product of two isometries is an isometry. -/
private theorem exists_isometry_tmul (S₁ S₂ : H →ₗᵢ[ℂ] K) : ∃ V : H ⊗̂ H →ₗᵢ[ℂ] K ⊗̂ K,
    V.toContinuousLinearMap =
      HilbertTensor.map S₁.toContinuousLinearMap S₂.toContinuousLinearMap := by
  have h (S : H →ₗᵢ[ℂ] K) :
      S.toContinuousLinearMap.adjoint ∘L S.toContinuousLinearMap = .id ℂ H :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp S.norm_map
  refine ContinuousLinearMap.exists_linearIsometry _ ?_
  rw [HilbertTensor.adjoint_map, ← HilbertTensor.map_comp, h, h, HilbertTensor.map_id]
  rfl

omit [CompleteSpace H] in
/-- An operator that commutes with every `1 ⊗ d` is `c ⊗ 1`. -/
private theorem exists_eq_map_one_right {T : K ⊗̂ K →L[ℂ] K ⊗̂ K}
    (hT : ∀ d : K →L[ℂ] K, Commute (HilbertTensor.map 1 d) T) :
    ∃ c : K →L[ℂ] K, T = HilbertTensor.map c 1 := by
  let σ := (HilbertTensor.comm (E := K) (F := K)).conjStarAlgEquiv
  have hσ (a b : K →L[ℂ] K) : σ (HilbertTensor.map a b) = HilbertTensor.map b a := by
    ext ζ
    have h := DFunLike.congr_fun (HilbertTensor.comm_natural a b) (HilbertTensor.comm.symm ζ)
    simpa [σ, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply] using h
  obtain ⟨c, hc⟩ := HilbertTensor.exists_eq_map_one_left (T := σ T) fun d ↦ by
    simpa only [hσ] using (hT d).map σ
  exact ⟨c, EquivLike.injective σ (by rw [hc, hσ])⟩

/-- The operators that a unitary `R : K ≃ K ⊗̂ K` carries to operators `c ⊗ 1` form a type I factor.
It is the commutant of the operators that `R` carries to `1 ⊗ d`. -/
private theorem exists_typeIFactor {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (R : K ≃ₗᵢ[ℂ] K ⊗̂ K) : ∃ F : VonNeumannAlgebra K, IsTypeIFactor F ∧
      ∀ T, T ∈ F ↔ ∃ c, R.conjStarAlgEquiv T = HilbertTensor.map c 1 := by
  let φ := R.conjStarAlgEquiv
  let D : Set (K →L[ℂ] K) := {T | ∃ d, φ T = HilbertTensor.map 1 d}
  have hD : star D = D := by
    refine Subset.antisymm ?_ ?_ <;> rintro T ⟨d, hd⟩
    · exact ⟨star d, by rw [← star_star T, map_star, hd, HilbertTensor.star_map, star_one]⟩
    · exact ⟨star d, by rw [map_star, hd, HilbertTensor.star_map, star_one]⟩
  let F : VonNeumannAlgebra K :=
    { StarSubalgebra.centralizer ℂ D with
      centralizer_centralizer' := by
        change centralizer (centralizer (StarSubalgebra.centralizer ℂ D : Set (K →L[ℂ] K))) =
          (StarSubalgebra.centralizer ℂ D : Set (K →L[ℂ] K))
        rw [StarSubalgebra.coe_centralizer, hD, union_self, centralizer_centralizer_centralizer] }
  have hF (T : K →L[ℂ] K) : T ∈ F ↔ ∃ c, φ T = HilbertTensor.map c 1 := by
    have hmem : T ∈ F ↔ T ∈ centralizer D := by
      change T ∈ (StarSubalgebra.centralizer ℂ D : Set (K →L[ℂ] K)) ↔ _
      rw [StarSubalgebra.coe_centralizer, hD, union_self]
    rw [hmem]
    constructor
    · intro hT
      refine exists_eq_map_one_right fun d ↦ ?_
      have h : φ (φ.symm (HilbertTensor.map 1 d)) = HilbertTensor.map 1 d := φ.apply_symm_apply _
      rw [← h]
      exact Commute.map (hT _ ⟨d, h⟩) φ
    · rintro ⟨c, hc⟩ S ⟨d, hd⟩
      refine EquivLike.injective φ ?_
      rw [map_mul, map_mul, hc, hd, HilbertTensor.map_mul_map, HilbertTensor.map_mul_map, one_mul,
        mul_one, one_mul, mul_one]
  exact ⟨F, ⟨K, K, _, _, inferInstance, _, _, inferInstance, R, hF⟩, hF⟩

end tensor

/-! ### The split property -/

/-- For two arcs with disjoint closures that miss a third arc, a unitary `K ≃ K ⊗̂ K` carries the
fixed points of the first arc to operators `T ⊗ 1` and those of the second to operators `1 ⊗ T`. -/
private theorem IsFixedPointNet.exists_splitting {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))} {j : K →ₗᵢ[ℂ] H}
    {B : LocalMobiusNet K} [TopologicalSpace.SeparableSpace H] [Finite G]
    (hG : A.IsSymmetryGroup G) (h : IsFixedPointNet A G j B) (hhaag : A.toCircleNet.IsHaagDual)
    (hadd : A.toCircleNet.IsStronglyAdditive) (hs : A.toCircleNet.HasSplitProperty)
    {I₁ I₂ I₃ : ProperArc}
    (h₁₂ : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ))))
    (h₁ : Disjoint (I₃ : Set (OnePoint ℝ)) I₁) (h₂ : Disjoint (I₃ : Set (OnePoint ℝ)) I₂) :
    ∃ R : K ≃ₗᵢ[ℂ] K ⊗̂ K,
      (∀ T ∈ B.algebras I₁, ∀ ξ, R (T ξ) = HilbertTensor.map T 1 (R ξ)) ∧
      ∀ T ∈ B.algebras I₂, ∀ ξ, R (T ξ) = HilbertTensor.map 1 T (R ξ) := by
  obtain ⟨W₀, hW₀⟩ := CircleNet.HasSplitProperty.hasSpatialSplit A.toCircleNet
    A.toCircleNet_isRotationCovariant hadd hhaag hs I₁ I₂ h₁₂
  have hconj {a : H →L[ℂ] H} {c : H ⊗̂ H →L[ℂ] H ⊗̂ H} (hc : W₀.conjStarAlgEquiv a = c) (ξ : H) :
      W₀ (a ξ) = c (W₀ ξ) := by
    rw [← hc, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, W₀.symm_apply_apply]
  -- An isometry that absorbs the operators of an arc `L` intertwines them with the restrictions.
  have habs (M : ProperArc) : ∃ S : H →ₗᵢ[ℂ] K, ∀ L : ProperArc,
      Disjoint (M : Set (OnePoint ℝ)) L → ∀ a ∈ A.algebras L,
        (∀ u ∈ G, Commute a (u : H →L[ℂ] H)) → ∀ T : K →L[ℂ] K, (∀ ξ, j (T ξ) = a (j ξ)) →
          ∀ ξ, S (a ξ) = T (S ξ) := by
    obtain ⟨S, hS⟩ := hG.exists_isometry_to_fixed hs h.range M
    refine ⟨S, fun L hL a ha haG T hT ξ ↦ j.injective ?_⟩
    rw [hS a (VonNeumannAlgebra.mem_commutant_iff.mpr fun b hb ↦
      (A.locality hL b hb a ha).eq) haG, hT]
  obtain ⟨S₁, hS₁⟩ := habs I₁.compl
  obtain ⟨S₂, hS₂⟩ := habs I₂.compl
  obtain ⟨S₃, hS₃⟩ := habs I₃
  obtain ⟨P, hP⟩ := exists_isometry_tmul S₁ S₂
  obtain ⟨Q, hQ⟩ := exists_isometry_tmul j j
  -- A pair of operators intertwined by both tensor products gives a pair on `K` and `K ⊗̂ K`.
  have hPmap {a₁ a₂ : H →L[ℂ] H} {T₁ T₂ : K →L[ℂ] K} (e₁ : ∀ ξ, S₁ (a₁ ξ) = T₁ (S₁ ξ))
      (e₂ : ∀ ξ, S₂ (a₂ ξ) = T₂ (S₂ ξ)) (ζ : H ⊗̂ H) :
      P (HilbertTensor.map a₁ a₂ ζ) = HilbertTensor.map T₁ T₂ (P ζ) := by
    refine DFunLike.congr_fun (f := P.toContinuousLinearMap ∘L HilbertTensor.map a₁ a₂)
      (g := HilbertTensor.map T₁ T₂ ∘L P.toContinuousLinearMap)
      (HilbertTensor.ext_tmul fun x y ↦ ?_) ζ
    simp only [hP, comp_apply, HilbertTensor.map_tmul, LinearIsometry.coe_toContinuousLinearMap,
      e₁, e₂]
  have hQmap {a₁ a₂ : H →L[ℂ] H} {T₁ T₂ : K →L[ℂ] K} (e₁ : ∀ ξ, j (T₁ ξ) = a₁ (j ξ))
      (e₂ : ∀ ξ, j (T₂ ξ) = a₂ (j ξ)) (ζ : K ⊗̂ K) :
      Q (HilbertTensor.map T₁ T₂ ζ) = HilbertTensor.map a₁ a₂ (Q ζ) := by
    refine DFunLike.congr_fun (f := Q.toContinuousLinearMap ∘L HilbertTensor.map T₁ T₂)
      (g := HilbertTensor.map a₁ a₂ ∘L Q.toContinuousLinearMap)
      (HilbertTensor.ext_tmul fun x y ↦ ?_) ζ
    simp only [hQ, comp_apply, HilbertTensor.map_tmul, LinearIsometry.coe_toContinuousLinearMap,
      e₁, e₂]
  let V : K →ₗᵢ[ℂ] K ⊗̂ K := P.comp (W₀.toLinearIsometry.comp j)
  let W : K ⊗̂ K →ₗᵢ[ℂ] K := S₃.comp (W₀.symm.toLinearIsometry.comp Q)
  have key {a a₁ a₂ : H →L[ℂ] H} {T T₁ T₂ : K →L[ℂ] K}
      (hW : ∀ ξ, W₀ (a ξ) = HilbertTensor.map a₁ a₂ (W₀ ξ)) (e : ∀ ξ, j (T ξ) = a (j ξ))
      (e₁ : ∀ ξ, j (T₁ ξ) = a₁ (j ξ)) (e₂ : ∀ ξ, j (T₂ ξ) = a₂ (j ξ))
      (f₁ : ∀ ξ, S₁ (a₁ ξ) = T₁ (S₁ ξ)) (f₂ : ∀ ξ, S₂ (a₂ ξ) = T₂ (S₂ ξ))
      (f₃ : ∀ ξ, S₃ (a ξ) = T (S₃ ξ)) :
      (∀ ξ, V (T ξ) = HilbertTensor.map T₁ T₂ (V ξ)) ∧
        ∀ ζ, W (HilbertTensor.map T₁ T₂ ζ) = T (W ζ) := by
    refine ⟨fun ξ ↦ ?_, fun ζ ↦ ?_⟩
    · change P (W₀ (j (T ξ))) = _
      rw [e, hW, hPmap f₁ f₂]
      rfl
    · change S₃ (W₀.symm (Q (HilbertTensor.map T₁ T₂ ζ))) = _
      rw [hQmap e₁ e₂, ← W₀.apply_symm_apply (Q ζ), ← hW, W₀.symm_apply_apply, f₃]
      rfl
  have hone₁ (ξ : K) : j ((1 : K →L[ℂ] K) ξ) = (1 : H →L[ℂ] H) (j ξ) := rfl
  have hone₂ (S : H →ₗᵢ[ℂ] K) (ξ : H) : S ((1 : H →L[ℂ] H) ξ) = (1 : K →L[ℂ] K) (S ξ) := rfl
  have hleft {T : K →L[ℂ] K} (hT : T ∈ B.algebras I₁) :
      (∀ ξ, V (T ξ) = HilbertTensor.map T 1 (V ξ)) ∧
        ∀ ζ, W (HilbertTensor.map T 1 ζ) = T (W ζ) := by
    obtain ⟨a, ha, haG, e⟩ := (h.mem_algebras I₁ T).mp hT
    exact key (hconj (by rw [← hW₀ a ha 1 (one_mem _), mul_one])) e e hone₁
      (hS₁ I₁ I₁.disjoint_compl.symm a ha haG T e) (hone₂ S₂) (hS₃ I₁ h₁ a ha haG T e)
  have hright {T : K →L[ℂ] K} (hT : T ∈ B.algebras I₂) :
      (∀ ξ, V (T ξ) = HilbertTensor.map 1 T (V ξ)) ∧
        ∀ ζ, W (HilbertTensor.map 1 T ζ) = T (W ζ) := by
    obtain ⟨a, ha, haG, e⟩ := (h.mem_algebras I₂ T).mp hT
    exact key (hconj (by rw [← hW₀ 1 (one_mem _) a ha, one_mul])) e hone₁ e (hone₂ S₁)
      (hS₂ I₂ I₂.disjoint_compl.symm a ha haG T e) (hS₃ I₂ h₂ a ha haG T e)
  obtain ⟨R, hR⟩ := exists_linearIsometryEquiv_of_isometries V W
  refine ⟨R, fun T hT ↦ hR T _ (hleft hT).1 ?_ (hleft hT).2 ?_,
    fun T hT ↦ hR T _ (hright hT).1 ?_ (hright hT).2 ?_⟩ <;>
    rw [HilbertTensor.star_map, star_one]
  exacts [(hleft (star_mem hT)).1, (hleft (star_mem hT)).2, (hright (star_mem hT)).1,
    (hright (star_mem hT)).2]

/-- **The net of fixed points has the split property.** `module: fixed-point-split.main` -/
theorem IsFixedPointNet.hasSplitProperty {H K : Type w} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))} {j : K →ₗᵢ[ℂ] H}
    {B : LocalMobiusNet K}
    [TopologicalSpace.SeparableSpace H] [Finite G]
    (hG : A.IsSymmetryGroup G) (h : IsFixedPointNet A G j B) (hhaag : A.toCircleNet.IsHaagDual)
    (hadd : A.toCircleNet.IsStronglyAdditive) (hs : A.toCircleNet.HasSplitProperty) :
    B.toCircleNet.HasSplitProperty := by
  intro J I hJI
  obtain ⟨L, hLI, hLJ⟩ := hJI.exists_disjoint
  obtain ⟨R, hR₁, hR₂⟩ := h.exists_splitting hG hhaag hadd hs hJI.disjoint_closure_compl hLJ
    (I.disjoint_compl.mono_left hLI)
  obtain ⟨F, hF, hFR⟩ := exists_typeIFactor R
  have hconj {T : K →L[ℂ] K} {c : K ⊗̂ K →L[ℂ] K ⊗̂ K} (hc : ∀ ξ, R (T ξ) = c (R ξ)) :
      R.conjStarAlgEquiv T = c := by
    ext ζ
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, hc, R.apply_symm_apply]
  refine ⟨F, hF, fun T hT ↦ (hFR T).mpr ⟨T, hconj (hR₁ T hT)⟩, fun T hT ↦ ?_⟩
  -- `T` commutes with the algebra of the complement of `I`.
  have hdual := h.isHaagDual hG hhaag I.compl
  rw [ProperArc.compl_compl] at hdual
  rw [hdual, VonNeumannAlgebra.mem_commutant_iff]
  intro S hS
  obtain ⟨c, hc⟩ := (hFR T).mp hT
  refine EquivLike.injective R.conjStarAlgEquiv ?_
  rw [map_mul, map_mul, hc, hconj (hR₂ S hS), HilbertTensor.map_mul_map,
    HilbertTensor.map_mul_map, one_mul, mul_one, one_mul, mul_one]

end CftAnyons
