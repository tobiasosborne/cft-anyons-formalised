/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import CftAnyons.ForMathlib.CompletionOperator
public import CftAnyons.ForMathlib.TensorProductDensity

/-!
# Hilbert tensor products

The completion of the algebraic inner product tensor product, with tensor products of bounded
operators, structural isometries, and tensor products of Hilbert bases.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open UniformSpace

namespace CftAnyons

/-- The Hilbert tensor product of two complex inner product spaces (db: hilbert-tensor). -/
def HilbertTensor (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] : Type _ :=
  Completion (E ⊗[ℂ] F)

/-- Notation for the Hilbert tensor product (db: hilbert-tensor). -/
scoped infixr:70 " ⊗̂ " => HilbertTensor

namespace HilbertTensor

variable {E F G K H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The normed additive group structure inherited from completion (db: hilbert-tensor). -/
instance : NormedAddCommGroup (E ⊗̂ F) :=
  inferInstanceAs (NormedAddCommGroup (Completion (E ⊗[ℂ] F)))

/-- The inner product inherited from completion (db: hilbert-tensor). -/
instance : InnerProductSpace ℂ (E ⊗̂ F) :=
  inferInstanceAs (InnerProductSpace ℂ (Completion (E ⊗[ℂ] F)))

/-- The Hilbert tensor product is complete (db: hilbert-tensor). -/
instance : CompleteSpace (E ⊗̂ F) :=
  inferInstanceAs (CompleteSpace (Completion (E ⊗[ℂ] F)))

example : (inferInstance : NormedSpace ℂ (E ⊗̂ F)) =
    inferInstanceAs (NormedSpace ℂ (Completion (E ⊗[ℂ] F))) := rfl
example : (inferInstance : UniformSpace (E ⊗̂ F)) =
    inferInstanceAs (UniformSpace (Completion (E ⊗[ℂ] F))) := rfl
example : (inferInstance : Module ℂ (E ⊗̂ F)) =
    inferInstanceAs (Module ℂ (Completion (E ⊗[ℂ] F))) := rfl

private def incl : (E ⊗[ℂ] F) →ₗᵢ[ℂ] E ⊗̂ F := Completion.toComplₗᵢ

private theorem denseRange_incl : DenseRange (incl (E := E) (F := F)) := Completion.denseRange_coe

/-- The continuous bilinear map forming an elementary Hilbert tensor (db: hilbert-tensor). -/
def tmul : E →L[ℂ] F →L[ℂ] E ⊗̂ F :=
  (ContinuousLinearMap.compL ℂ F (E ⊗[ℂ] F) (E ⊗̂ F)
    (Completion.toComplL : E ⊗[ℂ] F →L[ℂ] E ⊗̂ F)).comp
    (TensorProduct.mkL ℂ E F)

private theorem tmul_eq_incl (x : E) (y : F) : tmul x y = incl (x ⊗ₜ[ℂ] y) := rfl

/-- The inner product factors on elementary tensors (db: hilbert-tensor). -/
@[simp] theorem inner_tmul (x x' : E) (y y' : F) :
    inner ℂ (tmul x y) (tmul x' y') = inner ℂ x x' * inner ℂ y y' := by
  rw [tmul_eq_incl, tmul_eq_incl, LinearIsometry.inner_map_map, TensorProduct.inner_tmul]

/-- The norm factors on elementary tensors (db: hilbert-tensor). -/
@[simp] theorem norm_tmul (x : E) (y : F) : ‖tmul x y‖ = ‖x‖ * ‖y‖ := by
  rw [tmul_eq_incl, LinearIsometry.norm_map, TensorProduct.norm_tmul]

/-- Elementary tensors have dense span (db: hilbert-tensor). -/
theorem dense_span_tmul :
    Dense (Submodule.span ℂ {z : E ⊗̂ F | ∃ x y, tmul x y = z} : Set (E ⊗̂ F)) := by
  have h : Submodule.span ℂ {z : E ⊗̂ F | ∃ x y, tmul x y = z} =
      LinearMap.range (incl (E := E) (F := F)).toLinearMap := by
    rw [← Submodule.map_top, ← TensorProduct.span_tmul_eq_top ℂ E F, Submodule.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨x, y, rfl⟩
      exact ⟨x ⊗ₜ y, ⟨x, y, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, y, rfl⟩, rfl⟩
      exact ⟨x, y, rfl⟩
  rw [h]
  exact denseRange_incl

/-- Linear maps on the Hilbert tensor product agree if they agree on elementary tensors
(db: hilbert-tensor). -/
theorem ext_tmul {L : Type*} [NormedAddCommGroup L] [NormedSpace ℂ L]
    {f g : E ⊗̂ F →L[ℂ] L} (h : ∀ x y, f (tmul x y) = g (tmul x y)) : f = g := by
  have h' : (f.comp incl.toContinuousLinearMap).toLinearMap =
      (g.comp incl.toContinuousLinearMap).toLinearMap :=
    TensorProduct.ext' h
  apply ContinuousLinearMap.ext
  exact isClosed_property denseRange_incl (isClosed_eq f.continuous g.continuous)
    fun z ↦ DFunLike.congr_fun h' z

/-- Inner products against elementary tensors determine a vector (db: hilbert-tensor). -/
theorem ext_inner_left {v w : E ⊗̂ F}
    (h : ∀ x y, inner ℂ (tmul x y) v = inner ℂ (tmul x y) w) : v = w := by
  apply _root_.ext_inner_right ℂ
  exact DFunLike.congr_fun (ext_tmul (f := innerSL ℂ v) (g := innerSL ℂ w)
    fun x y ↦ by
      simpa only [innerSL_apply_apply, inner_conj_symm] using congrArg (starRingEnd ℂ) (h x y))

/-- The tensor product of two bounded operators (db: operator-tensor). -/
def map (a : E →L[ℂ] F) (b : G →L[ℂ] K) : E ⊗̂ G →L[ℂ] F ⊗̂ K :=
  (TensorProduct.mapL a b).completion

/-- The tensor product of operators acts factorwise on elementary tensors (db: operator-tensor). -/
@[simp] theorem map_tmul (a : E →L[ℂ] F) (b : G →L[ℂ] K) (x : E) (y : G) :
    map a b (tmul x y) = tmul (a x) (b y) := by
  change (TensorProduct.mapL a b).completion ((x ⊗ₜ[ℂ] y : E ⊗[ℂ] G) :
    Completion (E ⊗[ℂ] G)) = _
  rw [ContinuousLinearMap.completion_apply_coe]
  rfl

/-- Operator tensor products preserve composition (db: operator-tensor). -/
theorem map_comp {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    (a : E →L[ℂ] F) (b : G →L[ℂ] K) (c : F →L[ℂ] H) (d : K →L[ℂ] M) :
    map (c.comp a) (d.comp b) = (map c d).comp (map a b) := by
  apply ext_tmul
  simp

/-- Operator tensor products preserve identity maps (db: operator-tensor). -/
@[simp] theorem map_id :
    map (ContinuousLinearMap.id ℂ E) (ContinuousLinearMap.id ℂ F) =
      ContinuousLinearMap.id ℂ (E ⊗̂ F) := by
  apply ext_tmul
  simp

/-- Operator tensor products preserve the identity operator (db: operator-tensor). -/
@[simp] theorem map_one : map (1 : E →L[ℂ] E) (1 : F →L[ℂ] F) = 1 := map_id

/-- The operator norm of the tensor is bounded by the product of the norms (db: operator-tensor). -/
theorem norm_map_le (a : E →L[ℂ] F) (b : G →L[ℂ] K) : ‖map a b‖ ≤ ‖a‖ * ‖b‖ := by
  exact (TensorProduct.mapL a b).norm_completion_le.trans (TensorProduct.norm_mapL_le a b)

private theorem map_mul (a a' : E →L[ℂ] E) (b b' : F →L[ℂ] F) :
    map (a * a') (b * b') = map a b * map a' b' :=
  map_comp a' b' a b

section Adjoint

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace G] [CompleteSpace K]

/-- Taking adjoints commutes with the tensor product of operators (db: operator-tensor). -/
@[simp] theorem adjoint_map (a : E →L[ℂ] F) (b : G →L[ℂ] K) :
    (map a b).adjoint = map a.adjoint b.adjoint := by
  apply ext_tmul
  intro x y
  apply ext_inner_left
  intro u v
  simp only [ContinuousLinearMap.adjoint_inner_right, map_tmul, inner_tmul]

/-- The tensor product of endomorphisms preserves the star operation (db: operator-tensor). -/
@[simp] theorem star_map (a : E →L[ℂ] E) (b : F →L[ℂ] F) :
    star (map a b) = map (star a) (star b) :=
  adjoint_map a b

/-- A tensor product of isometries is an isometry (db: operator-tensor). -/
theorem star_map_mul_map (a : E →L[ℂ] E) (b : F →L[ℂ] F)
    (ha : star a * a = 1) (hb : star b * b = 1) : star (map a b) * map a b = 1 := by
  rw [star_map, ← map_mul, ha, hb, map_one]

/-- A tensor product of unitary operators is unitary (db: operator-tensor). -/
theorem map_mem_unitary {a : E →L[ℂ] E} {b : F →L[ℂ] F} (ha : a ∈ unitary (E →L[ℂ] E))
    (hb : b ∈ unitary (F →L[ℂ] F)) : map a b ∈ unitary (E ⊗̂ F →L[ℂ] E ⊗̂ F) := by
  refine Unitary.mem_iff.mpr ⟨star_map_mul_map a b (Unitary.star_mul_self_of_mem ha)
    (Unitary.star_mul_self_of_mem hb), ?_⟩
  rw [star_map, ← map_mul, Unitary.mul_star_self_of_mem ha, Unitary.mul_star_self_of_mem hb,
    map_one]

end Adjoint

/-- Interchange the two factors unitarily (db: hilbert-tensor). -/
def comm : E ⊗̂ F ≃ₗᵢ[ℂ] F ⊗̂ E :=
  (TensorProduct.commIsometry ℂ E F).completion

/-- The commutor swaps the factors of an elementary tensor (db: hilbert-tensor). -/
@[simp] theorem comm_tmul (x : E) (y : F) : comm (tmul x y) = tmul y x := by
  change (TensorProduct.commIsometry ℂ E F).completion
    ((x ⊗ₜ[ℂ] y : E ⊗[ℂ] F) : Completion (E ⊗[ℂ] F)) = _
  rw [LinearIsometryEquiv.completion_apply_coe]
  rfl

/-- The commutor is natural in both factors (db: operator-tensor). -/
theorem comm_natural (a : E →L[ℂ] F) (b : G →L[ℂ] K) :
    comm.toContinuousLinearEquiv.toContinuousLinearMap.comp (map a b) =
      (map b a).comp comm.toContinuousLinearEquiv.toContinuousLinearMap := by
  apply ext_tmul
  intro x y
  change comm (map a b (tmul x y)) = map b a (comm (tmul x y))
  simp

/-- The left tensor unit isomorphism (db: hilbert-tensor). -/
def lid [CompleteSpace E] : ℂ ⊗̂ E ≃ₗᵢ[ℂ] E :=
  (TensorProduct.lidIsometry ℂ E).toLinearIsometry.fromCompletionEquiv
    ((TensorProduct.lidIsometry ℂ E).surjective.denseRange)

/-- The left tensor unitor acts by scalar multiplication (db: hilbert-tensor). -/
@[simp] theorem lid_tmul [CompleteSpace E] (z : ℂ) (x : E) : lid (tmul z x) = z • x := by
  exact LinearIsometry.fromCompletionEquiv_apply_coe
    (TensorProduct.lidIsometry ℂ E).toLinearIsometry _ (z ⊗ₜ[ℂ] x)

/-- The right tensor unit isomorphism (db: hilbert-tensor). -/
def rid [CompleteSpace E] : E ⊗̂ ℂ ≃ₗᵢ[ℂ] E :=
  (TensorProduct.ridIsometry ℂ E).toLinearIsometry.fromCompletionEquiv
    ((TensorProduct.ridIsometry ℂ E).surjective.denseRange)

/-- The right tensor unitor acts by scalar multiplication (db: hilbert-tensor). -/
@[simp] theorem rid_tmul [CompleteSpace E] (x : E) (z : ℂ) : rid (tmul x z) = z • x := by
  exact LinearIsometry.fromCompletionEquiv_apply_coe
    (TensorProduct.ridIsometry ℂ E).toLinearIsometry _ (x ⊗ₜ[ℂ] z)

/-- Reassociate the factors of a Hilbert tensor product unitarily (db: hilbert-tensor). -/
def assoc : (E ⊗̂ F) ⊗̂ G ≃ₗᵢ[ℂ] E ⊗̂ (F ⊗̂ G) :=
  TensorProduct.assocCompletion

/-- The associator reassociates an elementary triple tensor (db: hilbert-tensor). -/
@[simp] theorem assoc_tmul (x : E) (y : F) (z : G) :
    assoc (tmul (tmul x y) z) = tmul x (tmul y z) :=
  TensorProduct.assocCompletion_apply_tmul (𝕜 := ℂ) x y z

/-- Continuous linear maps out of a triple tensor are determined on elementary triple tensors
(db: hilbert-tensor). -/
theorem ext_tmul_left {L : Type*} [NormedAddCommGroup L] [NormedSpace ℂ L]
    {f g : (E ⊗̂ F) ⊗̂ G →L[ℂ] L}
    (h : ∀ x y z, f (tmul (tmul x y) z) = g (tmul (tmul x y) z)) : f = g := by
  apply ext_tmul
  intro u z
  exact DFunLike.congr_fun
    (ext_tmul (f := f.comp (tmul.flip z)) (g := g.comp (tmul.flip z)) fun x y ↦ h x y z) u

/-- The associator is natural in all three factors (db: operator-tensor). -/
theorem assoc_natural {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    (a : E →L[ℂ] F) (b : G →L[ℂ] K) (c : H →L[ℂ] M) :
    assoc.toContinuousLinearEquiv.toContinuousLinearMap.comp (map (map a b) c) =
      (map a (map b c)).comp assoc.toContinuousLinearEquiv.toContinuousLinearMap := by
  apply ext_tmul_left
  intro x y z
  change assoc (map (map a b) c (tmul (tmul x y) z)) =
    map a (map b c) (assoc (tmul (tmul x y) z))
  simp

end HilbertTensor
end CftAnyons

open scoped CftAnyons
open CftAnyons.HilbertTensor

namespace HilbertBasis

variable {ι κ E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

private theorem tensor_orthonormal (b : HilbertBasis ι ℂ E) (c : HilbertBasis κ ℂ F) :
    Orthonormal ℂ (fun p : ι × κ ↦ tmul (b p.1) (c p.2)) := by
  classical
  exact (b.orthonormal.tmul c.orthonormal).comp_linearIsometry incl

private theorem tensor_total (b : HilbertBasis ι ℂ E) (c : HilbertBasis κ ℂ F) :
    ⊤ ≤ (Submodule.span ℂ (Set.range fun p : ι × κ ↦ tmul (b p.1) (c p.2))).topologicalClosure := by
  let P := Submodule.span ℂ (Set.range fun p : ι × κ ↦ tmul (b p.1) (c p.2))
  have hP : IsClosed (P.topologicalClosure : Set (E ⊗̂ F)) := P.isClosed_topologicalClosure
  have h : Submodule.span ℂ {z : E ⊗̂ F | ∃ x y, tmul x y = z} ≤ P.topologicalClosure := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, y, rfl⟩
    refine tmul.bilinear_mem_of_dense_span
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span)
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr c.dense_span) hP ?_ x y
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact P.le_topologicalClosure (Submodule.subset_span ⟨(i, j), rfl⟩)
  intro x _
  exact closure_minimal h hP (dense_span_tmul x)

/-- The tensor product basis, indexed by pairs of basis vectors (db: hilbert-tensor). -/
def tensor (b : HilbertBasis ι ℂ E) (c : HilbertBasis κ ℂ F) :
    HilbertBasis (ι × κ) ℂ (E ⊗̂ F) :=
  HilbertBasis.mk (v := fun p : ι × κ ↦ tmul (b p.1) (c p.2))
    (by exact tensor_orthonormal b c) (by exact tensor_total b c)

/-- A tensor basis vector is the elementary tensor of the corresponding vectors
(db: hilbert-tensor). -/
@[simp] theorem tensor_apply (b : HilbertBasis ι ℂ E) (c : HilbertBasis κ ℂ F) (i : ι) (j : κ) :
    b.tensor c (i, j) = tmul (b i) (c j) := by
  unfold tensor
  exact congrFun (HilbertBasis.coe_mk (tensor_orthonormal b c) (tensor_total b c)) (i, j)

open scoped Classical in
example (i : ℕ) (j : ℕ) :
    let b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := .ofRepr (.refl ℂ _)
    b.tensor b (i, j) = tmul (lp.single 2 i (1 : ℂ)) (lp.single 2 j (1 : ℂ)) := by
  dsimp only
  rw [tensor_apply]
  simp only [show ∀ k : ℕ, (HilbertBasis.ofRepr (.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2))) k =
    lp.single 2 k (1 : ℂ) from fun k ↦ (HilbertBasis.repr_symm_single _ k).symm]

end HilbertBasis
