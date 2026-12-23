/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.SplitProperty
public import CftAnyons.Defs.TensorNet
import CftAnyons.Results.Nets.TensorCommutation

/-! # The split property of a tensor product of nets

The tensor product of two type I factors is a type I factor. So the tensor product of two nets with
the split property has the split property.
-/

@[expose] public section

universe u

open scoped CftAnyons

namespace CftAnyons

open HilbertTensor (tmul)

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-! ### Unitaries on tensor products -/

section tensor

variable {E F E' F' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
  [NormedAddCommGroup F'] [InnerProductSpace ℂ F']

/-- An operator that commutes with every `1 ⊗ d` is `c ⊗ 1`. -/
private theorem exists_eq_map_one_right [CompleteSpace E] {T : E ⊗̂ F →L[ℂ] E ⊗̂ F}
    (hT : ∀ d : F →L[ℂ] F, Commute (HilbertTensor.map 1 d) T) :
    ∃ c : E →L[ℂ] E, T = HilbertTensor.map c 1 := by
  let φ := (HilbertTensor.comm (E := E) (F := F)).toContinuousLinearEquiv.conjContinuousAlgEquiv
  have hφ (c : E →L[ℂ] E) (d : F →L[ℂ] F) :
      φ (HilbertTensor.map c d) = HilbertTensor.map d c := by
    refine HilbertTensor.ext_tmul fun y x ↦ ?_
    have h : (HilbertTensor.comm (E := E) (F := F)).symm (tmul y x) = tmul x y :=
      (LinearIsometryEquiv.symm_apply_eq _).mpr (HilbertTensor.comm_tmul x y).symm
    change HilbertTensor.comm (HilbertTensor.map c d (HilbertTensor.comm.symm (tmul y x))) = _
    rw [h, HilbertTensor.map_tmul, HilbertTensor.comm_tmul, HilbertTensor.map_tmul]
  obtain ⟨c, hc⟩ := HilbertTensor.exists_eq_map_one_left (T := φ T) fun d ↦
    hφ 1 d ▸ (hT d).map φ
  exact ⟨c, φ.injective (hc.trans (hφ c 1).symm)⟩

/-- The tensor product of two unitaries. -/
private theorem exists_equiv_tensor (R : E ≃ₗᵢ[ℂ] E') (S : F ≃ₗᵢ[ℂ] F') :
    ∃ V : E ⊗̂ F ≃ₗᵢ[ℂ] E' ⊗̂ F', ∀ x y, V (tmul x y) = tmul (R x) (S y) :=
  ⟨TensorProduct.completionMapIsometry R.toLinearIsometry S.toLinearIsometry
      R.surjective.denseRange S.surjective.denseRange,
    TensorProduct.completionMapIsometry_apply_tmul R.toLinearIsometry S.toLinearIsometry
      R.surjective.denseRange S.surjective.denseRange⟩

/-- The unitary that exchanges the two middle factors. -/
private theorem exists_exchange : ∃ X : (E ⊗̂ F) ⊗̂ (E' ⊗̂ F') ≃ₗᵢ[ℂ] (E ⊗̂ E') ⊗̂ (F ⊗̂ F'),
    ∀ x y x' y', X (tmul (tmul x y) (tmul x' y')) = tmul (tmul x x') (tmul y y') := by
  obtain ⟨C, hC⟩ := exists_equiv_tensor (HilbertTensor.comm (E := F) (F := E'))
    (LinearIsometryEquiv.refl ℂ F')
  obtain ⟨V, hV⟩ := exists_equiv_tensor (LinearIsometryEquiv.refl ℂ E)
    ((HilbertTensor.assoc.symm.trans C).trans HilbertTensor.assoc)
  refine ⟨(HilbertTensor.assoc.trans V).trans HilbertTensor.assoc.symm, fun x y x' y' ↦ ?_⟩
  have h : HilbertTensor.assoc.symm (tmul y (tmul x' y')) = tmul (tmul y x') y' :=
    (LinearIsometryEquiv.symm_apply_eq _).mpr (HilbertTensor.assoc_tmul y x' y').symm
  simp only [LinearIsometryEquiv.trans_apply, HilbertTensor.assoc_tmul, hV, h, hC,
    HilbertTensor.comm_tmul, LinearIsometryEquiv.coe_refl, id_eq]
  exact (LinearIsometryEquiv.symm_apply_eq _).mpr (HilbertTensor.assoc_tmul x x' _).symm

/-- Unitaries `H ≃ E ⊗̂ F` and `K ≃ E' ⊗̂ F'` give a unitary of `H ⊗̂ K` onto
`(E ⊗̂ E') ⊗̂ (F ⊗̂ F')` that rearranges the factors of the operators. -/
private theorem exists_equiv_conj [CompleteSpace E] [CompleteSpace F] [CompleteSpace E']
    [CompleteSpace F'] (W : H ≃ₗᵢ[ℂ] E ⊗̂ F) (V : K ≃ₗᵢ[ℂ] E' ⊗̂ F') :
    ∃ U : H ⊗̂ K ≃ₗᵢ[ℂ] (E ⊗̂ E') ⊗̂ (F ⊗̂ F'), ∀ (a : H →L[ℂ] H) (b : K →L[ℂ] K)
      (c : E →L[ℂ] E) (d : F →L[ℂ] F) (c' : E' →L[ℂ] E') (d' : F' →L[ℂ] F'),
        W.conjStarAlgEquiv a = HilbertTensor.map c d →
        V.conjStarAlgEquiv b = HilbertTensor.map c' d' →
          U.conjStarAlgEquiv (HilbertTensor.map a b) =
            HilbertTensor.map (HilbertTensor.map c c') (HilbertTensor.map d d') := by
  obtain ⟨X, hX⟩ := exists_exchange (E := E) (F := F) (E' := E') (F' := F')
  obtain ⟨Y, hY⟩ := exists_equiv_tensor W V
  refine ⟨Y.trans X, fun a b c d c' d' ha hb ↦ ?_⟩
  have hYab : Y.conjStarAlgEquiv (HilbertTensor.map a b) =
      HilbertTensor.map (HilbertTensor.map c d) (HilbertTensor.map c' d') := by
    refine HilbertTensor.ext_tmul fun ξ η ↦ ?_
    have h : Y.symm (tmul ξ η) = tmul (W.symm ξ) (V.symm η) :=
      (LinearIsometryEquiv.symm_apply_eq _).mpr (by simp [hY])
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, h, HilbertTensor.map_tmul, hY, ← ha,
      ← hb, HilbertTensor.map_tmul]
    rfl
  -- the two sides agree on the elementary tensors of four vectors
  have hXmap : X.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      HilbertTensor.map (HilbertTensor.map c d) (HilbertTensor.map c' d') =
      HilbertTensor.map (HilbertTensor.map c c') (HilbertTensor.map d d') ∘L
        X.toContinuousLinearEquiv.toContinuousLinearMap := by
    refine HilbertTensor.ext_tmul_left fun x y ζ ↦ ?_
    refine DFunLike.congr_fun (f := (X.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      HilbertTensor.map (HilbertTensor.map c d) (HilbertTensor.map c' d')) ∘L tmul (tmul x y))
      (g := (HilbertTensor.map (HilbertTensor.map c c') (HilbertTensor.map d d') ∘L
        X.toContinuousLinearEquiv.toContinuousLinearMap) ∘L tmul (tmul x y))
      (HilbertTensor.ext_tmul fun x' y' ↦ ?_) ζ
    change X (HilbertTensor.map _ _ (tmul (tmul x y) (tmul x' y'))) =
      HilbertTensor.map _ _ (X (tmul (tmul x y) (tmul x' y')))
    simp only [HilbertTensor.map_tmul, hX]
  change X.conjStarAlgEquiv (Y.conjStarAlgEquiv (HilbertTensor.map a b)) = _
  rw [hYab]
  refine ContinuousLinearMap.ext fun ζ ↦ ?_
  obtain ⟨ξ, rfl⟩ := X.surjective ζ
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, X.symm_apply_apply]
  exact DFunLike.congr_fun hXmap ξ

end tensor

/-! ### The tensor product of type I factors -/

/-- A unitary that carries `F` onto the operators `c ⊗ 1` carries the commutant into the operators
`1 ⊗ d`. -/
private theorem exists_conj_eq_of_mem_commutant {E L : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] {F : VonNeumannAlgebra H} {W : H ≃ₗᵢ[ℂ] E ⊗̂ L}
    (hW : ∀ T : H →L[ℂ] H, T ∈ F ↔
      ∃ c : E →L[ℂ] E, W.conjStarAlgEquiv T = HilbertTensor.map c 1)
    {f : H →L[ℂ] H} (hf : f ∈ F.commutant) :
    ∃ d : L →L[ℂ] L, W.conjStarAlgEquiv f = HilbertTensor.map 1 d :=
  HilbertTensor.exists_eq_map_one_left fun c ↦ by
    have h : Commute (W.conjStarAlgEquiv.symm (HilbertTensor.map c 1)) f :=
      VonNeumannAlgebra.mem_commutant_iff.mp hf _
        ((hW _).mpr ⟨c, W.conjStarAlgEquiv.apply_symm_apply _⟩)
    simpa only [W.conjStarAlgEquiv.apply_symm_apply] using h.map W.conjStarAlgEquiv

/-- The tensor product of two type I factors is a type I factor.
`module: tensor-split.factor` -/
theorem IsTypeIFactor.tensor {F : VonNeumannAlgebra H} {G : VonNeumannAlgebra K}
    (hF : IsTypeIFactor F) (hG : IsTypeIFactor G) : IsTypeIFactor (vonNeumannTensor F G) := by
  obtain ⟨K₁, K₂, _, _, _, _, _, _, W, hW⟩ := hF
  obtain ⟨L₁, L₂, _, _, _, _, _, _, V, hV⟩ := hG
  obtain ⟨U, hU⟩ := exists_equiv_conj W V
  have hcomm (c : K₁ ⊗̂ L₁ →L[ℂ] K₁ ⊗̂ L₁) (d : K₂ ⊗̂ L₂ →L[ℂ] K₂ ⊗̂ L₂) :
      Commute (HilbertTensor.map c 1) (HilbertTensor.map 1 d) := by
    rw [commute_iff_eq, HilbertTensor.map_mul_map, HilbertTensor.map_mul_map, one_mul, mul_one,
      one_mul, mul_one]
  refine ⟨K₁ ⊗̂ L₁, K₂ ⊗̂ L₂, _, _, inferInstance, _, _, inferInstance, U, fun T ↦
    ⟨fun hT ↦ exists_eq_map_one_right fun D ↦ ?_, ?_⟩⟩
  · -- the pullback of `1 ⊗ D` commutes with the generators
    have h : Commute (U.conjStarAlgEquiv.symm (HilbertTensor.map 1 D)) T := by
      refine mem_vonNeumannTensor_iff.mp hT _ (fun f hf ↦ ?_) fun g hg ↦ ?_
      · obtain ⟨c, hc⟩ := (hW f).mp hf
        refine Commute.of_map (f := U.conjStarAlgEquiv) (EquivLike.injective _) ?_
        rw [hU f 1 c 1 1 1 hc (by simp), HilbertTensor.map_one, StarAlgEquiv.apply_symm_apply]
        exact hcomm _ D
      · obtain ⟨c, hc⟩ := (hV g).mp hg
        refine Commute.of_map (f := U.conjStarAlgEquiv) (EquivLike.injective _) ?_
        rw [hU 1 g 1 1 c 1 (by simp) hc, HilbertTensor.map_one, StarAlgEquiv.apply_symm_apply]
        exact hcomm _ D
    simpa only [StarAlgEquiv.apply_symm_apply] using h.map U.conjStarAlgEquiv
  · rintro ⟨e, he⟩
    rw [← F.commutant_commutant, ← G.commutant_commutant, ← commutant_vonNeumannTensor,
      VonNeumannAlgebra.mem_commutant_iff]
    refine fun S hS ↦ (mem_vonNeumannTensor_iff.mp hS T (fun f hf ↦ ?_) fun g hg ↦ ?_).symm.eq
    · obtain ⟨d, hd⟩ := exists_conj_eq_of_mem_commutant hW hf
      refine Commute.of_map (f := U.conjStarAlgEquiv) (EquivLike.injective _) ?_
      rw [hU f 1 1 d 1 1 hd (by simp), HilbertTensor.map_one, he]
      exact (hcomm e _).symm
    · obtain ⟨d, hd⟩ := exists_conj_eq_of_mem_commutant hV hg
      refine Commute.of_map (f := U.conjStarAlgEquiv) (EquivLike.injective _) ?_
      rw [hU 1 g 1 1 1 d (by simp) hd, HilbertTensor.map_one, he]
      exact (hcomm e _).symm

/-- The tensor product of two nets with the split property has the split property.
`module: tensor-split.main` -/
theorem CircleNet.HasSplitProperty.tensor {A : CircleNet H} {B : CircleNet K}
    (hA : A.HasSplitProperty) (hB : B.HasSplitProperty) : (A.tensor B).HasSplitProperty := by
  intro J I h
  obtain ⟨F, hF, hJF, hFI⟩ := hA J I h
  obtain ⟨G, hG, hJG, hGI⟩ := hB J I h
  exact ⟨vonNeumannTensor F G, hF.tensor hG, vonNeumannTensor_mono hJF hJG,
    vonNeumannTensor_mono hFI hGI⟩

end CftAnyons
