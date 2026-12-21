/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.Completion
public import CftAnyons.ForMathlib.CompletionOperator

/-!
# Density for inner product tensor products

A continuous bilinear map into a closed submodule can be tested on sets of dense span.
In particular, tensoring maps of dense range gives a map of dense range.
-/

@[expose] public section

open scoped TensorProduct
open UniformSpace

variable {𝕜 E F G H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G] [NormedAddCommGroup H]

/-- A continuous linear map takes values in a closed submodule if it does so on a set of dense
span. -/
theorem ContinuousLinearMap.mapsTo_of_dense_span [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
    (f : E →L[𝕜] F) {s : Set E} (hs : Dense (Submodule.span 𝕜 s : Set E)) {P : Submodule 𝕜 F}
    (hP : IsClosed (P : Set F)) (h : ∀ x ∈ s, f x ∈ P) (x : E) : f x ∈ P :=
  closure_minimal
    (show (Submodule.span 𝕜 s : Set E) ⊆ f ⁻¹' (P : Set F) from
      show Submodule.span 𝕜 s ≤ P.comap f.toLinearMap from
        Submodule.span_le.mpr fun x hx ↦ h x hx)
    (hP.preimage f.continuous) (hs x)

/-- A continuous bilinear map takes values in a closed submodule if it does so on a product of
sets of dense span. -/
theorem ContinuousLinearMap.bilinear_mem_of_dense_span
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G]
    (B : E →L[𝕜] F →L[𝕜] G) {s : Set E} {t : Set F}
    (hs : Dense (Submodule.span 𝕜 s : Set E)) (ht : Dense (Submodule.span 𝕜 t : Set F))
    {P : Submodule 𝕜 G} (hP : IsClosed (P : Set G)) (h : ∀ x ∈ s, ∀ y ∈ t, B x y ∈ P)
    (x : E) (y : F) : B x y ∈ P :=
  (B x).mapsTo_of_dense_span ht hP
    (fun z hz ↦ (B.flip z).mapsTo_of_dense_span hs hP (fun w hw ↦ h w hw z hz) x) y

/-- Tensoring two continuous linear maps of dense range gives a map of dense range on the
algebraic inner product tensor products. -/
theorem TensorProduct.denseRange_mapL
    [InnerProductSpace 𝕜 E] [InnerProductSpace 𝕜 F]
    [InnerProductSpace 𝕜 G] [InnerProductSpace 𝕜 H]
    {f : E →L[𝕜] F} {g : G →L[𝕜] H} (hf : DenseRange f) (hg : DenseRange g) :
    DenseRange (mapL f g) := by
  let P := (LinearMap.range (mapL f g).toLinearMap).topologicalClosure
  suffices h : (⊤ : Submodule 𝕜 (F ⊗[𝕜] H)) ≤ P from fun z ↦ h Submodule.mem_top
  rw [← span_tmul_eq_top]
  apply Submodule.span_le.mpr
  rintro _ ⟨x, y, rfl⟩
  apply (mkL 𝕜 F H).bilinear_mem_of_dense_span (hs := hf.mono Submodule.subset_span)
    (ht := hg.mono Submodule.subset_span) (P := P) (Submodule.isClosed_topologicalClosure _)
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  exact Submodule.le_topologicalClosure (LinearMap.range (mapL f g).toLinearMap)
    ⟨a ⊗ₜ b, rfl⟩

/-- The algebraic tensor product of two linear isometries with dense range has dense range. -/
theorem TensorProduct.denseRange_mapIsometry
    [InnerProductSpace 𝕜 E] [InnerProductSpace 𝕜 F]
    [InnerProductSpace 𝕜 G] [InnerProductSpace 𝕜 H]
    {f : E →ₗᵢ[𝕜] F} {g : G →ₗᵢ[𝕜] H} (hf : DenseRange f) (hg : DenseRange g) :
    DenseRange (mapIsometry f g) := by
  have h : (⇑(mapIsometry f g)) = ⇑(mapL f.toContinuousLinearMap g.toContinuousLinearMap) :=
    funext fun x ↦ by
      simp only [mapIsometry_apply, mapL_apply, LinearIsometry.toLinearMap_toContinuousLinearMap]
  rw [h]
  exact denseRange_mapL hf hg

/-- The tensor product of dense isometries extends to an equivalence of the completions. -/
noncomputable def TensorProduct.completionMapIsometry
    [InnerProductSpace 𝕜 E] [InnerProductSpace 𝕜 F]
    [InnerProductSpace 𝕜 G] [InnerProductSpace 𝕜 H]
    (f : E →ₗᵢ[𝕜] F) (g : G →ₗᵢ[𝕜] H) (hf : DenseRange f) (hg : DenseRange g) :
    Completion (E ⊗[𝕜] G) ≃ₗᵢ[𝕜] Completion (F ⊗[𝕜] H) :=
  (Completion.toComplₗᵢ.comp (mapIsometry f g)).fromCompletionEquiv
    (Completion.denseRange_coe.comp (denseRange_mapIsometry hf hg)
      (Completion.continuous_coe _))

/-- The completed tensor equivalence on an embedded elementary tensor. -/
@[simp] theorem TensorProduct.completionMapIsometry_apply_tmul
    [InnerProductSpace 𝕜 E] [InnerProductSpace 𝕜 F]
    [InnerProductSpace 𝕜 G] [InnerProductSpace 𝕜 H]
    (f : E →ₗᵢ[𝕜] F) (g : G →ₗᵢ[𝕜] H) (hf : DenseRange f) (hg : DenseRange g)
    (x : E) (y : G) :
    completionMapIsometry f g hf hg
      ((x ⊗ₜ[𝕜] y : E ⊗[𝕜] G) : Completion (E ⊗[𝕜] G)) =
      ((f x ⊗ₜ[𝕜] g y : F ⊗[𝕜] H) : Completion (F ⊗[𝕜] H)) :=
  LinearIsometry.fromCompletionEquiv_apply_coe ..

section Assoc

variable [InnerProductSpace 𝕜 E] [InnerProductSpace 𝕜 F] [InnerProductSpace 𝕜 G]

/-- Completing each stage of the algebraic associator gives an isometric equivalence between
iterated completions of tensor products. -/
noncomputable def TensorProduct.assocCompletion :
    Completion (Completion (E ⊗[𝕜] F) ⊗[𝕜] G) ≃ₗᵢ[𝕜]
      Completion (E ⊗[𝕜] Completion (F ⊗[𝕜] G)) :=
  let left := TensorProduct.completionMapIsometry
    (Completion.toComplₗᵢ : E ⊗[𝕜] F →ₗᵢ[𝕜] _) (.id : G →ₗᵢ[𝕜] G)
    Completion.denseRange_toComplₗᵢ LinearIsometry.denseRange_id
  let right := TensorProduct.completionMapIsometry (.id : E →ₗᵢ[𝕜] E)
    (Completion.toComplₗᵢ : F ⊗[𝕜] G →ₗᵢ[𝕜] _)
    LinearIsometry.denseRange_id Completion.denseRange_toComplₗᵢ
  left.symm.trans ((TensorProduct.assocIsometry 𝕜 E F G).completion.trans right)

/-- The associator for the iterated completions reassociates embedded elementary tensors. -/
theorem TensorProduct.assocCompletion_apply_tmul (x : E) (y : F) (z : G) :
    assocCompletion (𝕜 := 𝕜) (E := E) (F := F) (G := G)
      (((↑(x ⊗ₜ[𝕜] y) : Completion (E ⊗[𝕜] F)) ⊗ₜ[𝕜] z :
        Completion (E ⊗[𝕜] F) ⊗[𝕜] G) : Completion (Completion (E ⊗[𝕜] F) ⊗[𝕜] G)) =
      ((x ⊗ₜ[𝕜] (↑(y ⊗ₜ[𝕜] z) : Completion (F ⊗[𝕜] G)) :
        E ⊗[𝕜] Completion (F ⊗[𝕜] G)) : Completion (E ⊗[𝕜] Completion (F ⊗[𝕜] G))) := by
  have h := TensorProduct.completionMapIsometry_apply_tmul
    (Completion.toComplₗᵢ : E ⊗[𝕜] F →ₗᵢ[𝕜] _) (.id : G →ₗᵢ[𝕜] G)
    Completion.denseRange_toComplₗᵢ LinearIsometry.denseRange_id (x ⊗ₜ[𝕜] y) z
  simp only [Completion.coe_toComplₗᵢ, LinearIsometry.id_apply] at h
  rw [← h, assocCompletion]
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.completion_apply_coe,
    TensorProduct.assocIsometry_apply, TensorProduct.assoc_tmul,
    TensorProduct.completionMapIsometry_apply_tmul]
  rfl

end Assoc
