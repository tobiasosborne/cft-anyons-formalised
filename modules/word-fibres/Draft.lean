/- STATUS: work in progress, not yet compiled. OPEN: window operator, action on fibres, creation gate.
Draft for `word-fibres` (stage 2 of step 4). Not library code. Explained in `proposal.md`.
The section LOCAL COPY repeats part (a) of `modules/cyclic-vector-code-exists/Definitions.lean`. -/
import CftAnyons.Defs.BinWords
import CftAnyons.Defs.CyclicArc
import CftAnyons.Defs.HilbertTensorPow
import CftAnyons.ForMathlib.InnerProductFamily
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

namespace CftAnyons
open Set Function ContinuousLinearMap
open scoped HilbertTensor InnerProductSpace InnerProduct
open HilbertTensorPow

/-! ## 0. General facts -/

section general
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- A Hilbert basis and an orthonormal family with the same index give an isometry. -/
theorem _root_.HilbertBasis.exists_isometry {ι : Type*} (b : HilbertBasis ι ℂ E) {v : ι → F}
    (hv : Orthonormal ℂ v) : ∃ f : E →ₗᵢ[ℂ] F, ∀ i, f (b i) = v i := by
  classical
  exact exists_linearIsometry_of_inner_eq b v
    (Submodule.dense_iff_topologicalClosure_eq_top.2 b.dense_span) fun i j ↦ by
      rw [orthonormal_iff_ite.1 hv, orthonormal_iff_ite.1 b.orthonormal]

/-- Square-summable functions of an index set, with their basis. -/
abbrev ell2 (ι : Type*) := lp (fun _ : ι ↦ ℂ) 2

noncomputable def ell2Basis (ι : Type*) : HilbertBasis ι ℂ (ell2 ι) :=
  .ofRepr (LinearIsometryEquiv.refl ℂ _)

variable [CompleteSpace E]

theorem isometry_adjoint_apply (f : E →ₗᵢ[ℂ] F) (x : E) :
    (f.toContinuousLinearMap)† (f x) = x := by
  refine ext_inner_left ℂ fun y ↦ ?_
  rw [adjoint_inner_right]
  exact f.inner_map_map y x

/-- Two orthonormal families that are orthogonal to each other are exchanged by a unitary that fixes
everything orthogonal to the differences. -/
theorem exists_exchange {J : Type*} {v w : J → E} (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w)
    (hvw : ∀ i j, ⟪v i, w j⟫_ℂ = 0) : ∃ G ∈ unitary (E →L[ℂ] E), star G = G ∧
      (∀ j, G (v j) = w j) ∧ (∀ j, G (w j) = v j) ∧
      ∀ z, (∀ j, ⟪v j - w j, z⟫_ℂ = 0) → G z = z := by
  classical
  let K := (Submodule.span ℂ (range fun j ↦ v j - w j)).topologicalClosure
  let T : E ≃ₗᵢ[ℂ] E := Kᗮ.reflection
  have hfix (z : E) (hz : ∀ j, ⟪v j - w j, z⟫_ℂ = 0) : T z = z := by
    refine Submodule.reflection_mem_subspace_eq_self ?_
    rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hz j
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
  have hneg (j : J) : T (v j - w j) = -(v j - w j) := by
    refine Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg ?_
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j, rfl⟩)
  have hpos (j : J) : T (v j + w j) = v j + w j := hfix _ fun i ↦ by
    have := inner_eq_zero_symm.1 (hvw j i)
    rw [inner_sub_left, inner_add_right, inner_add_right, hvw, this,
      orthonormal_iff_ite.1 hv, orthonormal_iff_ite.1 hw]
    simp
  have hT (z : E) : T (T z) = z := Submodule.reflection_reflection _ z
  have hvj (j : J) : T (v j) = w j := by
    have h₁ : (2 : ℂ) • v j = (v j - w j) + (v j + w j) := by rw [two_smul]; abel
    have h₂ : (2 : ℂ) • w j = -(v j - w j) + (v j + w j) := by rw [two_smul]; abel
    have : (2 : ℂ) • T (v j) = (2 : ℂ) • w j := by
      rw [← map_smul, h₁, map_add, hneg, hpos, h₂]
    exact smul_right_injective E two_ne_zero this
  let G : unitary (E →L[ℂ] E) := Unitary.linearIsometryEquiv.symm T
  have hs : star G = G := by
    rw [Unitary.star_eq_inv, inv_eq_iff_mul_eq_one]
    apply Subtype.ext
    ext z
    exact hT z
  exact ⟨G, G.2, congrArg Subtype.val hs, hvj, fun j ↦ by
    have := hT (v j); rw [hvj] at this; exact this, hfix⟩

end general

/-! ## 1. Operators on the words of a run -/

section run
variable {ν β 𝒟 : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟]
  (B : HilbertBasis (ν → β) ℂ 𝒟) (A : Set ν)

/-- The space of the words of a run. -/
abbrev RunSpace (A : Set ν) (β : Type*) := ell2 (A → β)

open Classical in
/-- The word that is `u` on the run and `w` off it. -/
def glueWord {A : Set ν} (u : A → β) (w : ν → β) : ν → β :=
  fun j ↦ if h : j ∈ A then u ⟨j, h⟩ else w j

theorem glueWord_self (w : ν → β) : glueWord (fun j : A ↦ w j) w = w := by
  funext j; simp [glueWord]

variable {A} in
theorem glueWord_injective (w : ν → β) : Injective fun u : A → β ↦ glueWord u w := fun u v h ↦ by
  funext j
  simpa [glueWord] using congrFun h j

theorem exists_glue (w : ν → β) :
    ∃ f : RunSpace A β →ₗᵢ[ℂ] 𝒟, ∀ u, f (ell2Basis _ u) = B (glueWord u w) :=
  (ell2Basis _).exists_isometry (B.orthonormal.comp _ (glueWord_injective w))

/-- The isometry from words of the run to words, with the letters of `w` off the run. -/
noncomputable def glue (w : ν → β) : RunSpace A β →ₗᵢ[ℂ] 𝒟 := (exists_glue B A w).choose

@[simp] theorem glue_basis (w : ν → β) (u : A → β) :
    glue B A w (ell2Basis _ u) = B (glueWord u w) := (exists_glue B A w).choose_spec u

theorem exists_split : ∃ U : 𝒟 ≃ₗᵢ[ℂ] RunSpace A β ⊗̂ ell2 ({j // j ∉ A} → β),
    ∀ w, U (B w) = HilbertTensor.tmul (ell2Basis _ fun j : A ↦ w j)
      (ell2Basis _ fun j : {j // j ∉ A} ↦ w j) := by
  classical
  let b := (ell2Basis (A → β)).tensor (ell2Basis ({j // j ∉ A} → β))
  let e : (ν → β) ≃ (A → β) × ({j // j ∉ A} → β) := Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ ↦ β
  have hr : range (b ∘ e) = range b := e.surjective.range_comp b
  let b' := HilbertBasis.mk (v := b ∘ e) (b.orthonormal.comp e e.injective)
    (by rw [hr]; exact b.dense_span.ge)
  refine ⟨B.repr.trans b'.repr.symm, fun w ↦ ?_⟩
  rw [LinearIsometryEquiv.trans_apply, B.repr_self, b'.repr_symm_single, HilbertBasis.coe_mk]
  exact HilbertBasis.tensor_apply _ _ _ _

/-- The operator `o ⊗ 1`: `o` on the words of the run `A`, the identity off the run. -/
noncomputable def onRun (o : RunSpace A β →L[ℂ] RunSpace A β) : 𝒟 →L[ℂ] 𝒟 :=
  let U := (exists_split B A).choose
  (U.symm : _ →L[ℂ] 𝒟) ∘L HilbertTensor.map o 1 ∘L (U : 𝒟 →L[ℂ] _)

/-- The rule that determines `onRun`: it acts in every fibre of words with fixed letters off the
run. -/
theorem onRun_glue (o : RunSpace A β →L[ℂ] RunSpace A β) (w : ν → β) (ξ : RunSpace A β) :
    onRun B A o (glue B A w ξ) = glue B A w (o ξ) := by
  let U := (exists_split B A).choose
  have hU := (exists_split B A).choose_spec
  have key (ξ : RunSpace A β) : U (glue B A w ξ) =
      HilbertTensor.tmul ξ (ell2Basis _ fun j : {j // j ∉ A} ↦ w j) := by
    refine congrArg (fun T : RunSpace A β →L[ℂ] _ ↦ T ξ) (wordBasis_ext (b := ell2Basis (A → β))
      (U := (U : 𝒟 →L[ℂ] _) ∘L (glue B A w).toContinuousLinearMap)
      (V := HilbertTensor.tmul.flip (ell2Basis _ fun j : {j // j ∉ A} ↦ w j)) fun u ↦ ?_)
    change U (glue B A w (ell2Basis _ u)) = HilbertTensor.tmul (ell2Basis _ u) _
    rw [glue_basis, hU]
    congr 2
    · congr 1
      funext j; simp [glueWord]
    · congr 1
      funext j; simp [glueWord, j.2]
  change U.symm (HilbertTensor.map o 1 (U (glue B A w ξ))) = _
  rw [key, HilbertTensor.map_tmul, one_apply_eq_self, ← key, U.symm_apply_apply]

theorem onRun_basis (o : RunSpace A β →L[ℂ] RunSpace A β) (w : ν → β) :
    onRun B A o (B w) = glue B A w (o (ell2Basis _ fun j : A ↦ w j)) := by
  rw [← onRun_glue, glue_basis, glueWord_self]

variable {B A} in
theorem ext_onRun {S T : 𝒟 →L[ℂ] 𝒟} (h : ∀ w ξ, S (glue B A w ξ) = T (glue B A w ξ)) : S = T :=
  wordBasis_ext (b := B) fun w ↦ by
    simpa [glueWord_self] using h w (ell2Basis _ fun j : A ↦ w j)

theorem onRun_one : onRun B A 1 = 1 := ext_onRun fun w ξ ↦ by simp [onRun_glue B A]

theorem onRun_mul (o p : RunSpace A β →L[ℂ] RunSpace A β) :
    onRun B A (o * p) = onRun B A o * onRun B A p := ext_onRun fun w ξ ↦ by
  simp [onRun_glue B A, mul_apply_eq_comp]

theorem onRun_star (o : RunSpace A β →L[ℂ] RunSpace A β) :
    onRun B A (star o) = star (onRun B A o) := by
  let U := (exists_split B A).choose
  have h : HilbertTensor.map (star o) (1 : ell2 ({j // j ∉ A} → β) →L[ℂ] _) =
      star (HilbertTensor.map o 1) := by rw [HilbertTensor.star_map, star_one]
  refine ContinuousLinearMap.ext fun z ↦ ext_inner_left ℂ fun y ↦ ?_
  rw [star_eq_adjoint, adjoint_inner_right]
  change ⟪y, U.symm (HilbertTensor.map (star o) 1 (U z))⟫_ℂ =
    ⟪U.symm (HilbertTensor.map o 1 (U y)), z⟫_ℂ
  rw [h, star_eq_adjoint, ← U.inner_map_map, U.apply_symm_apply, adjoint_inner_right,
    ← U.inner_map_map (U.symm _) z, U.apply_symm_apply]

theorem norm_onRun_le (o : RunSpace A β →L[ℂ] RunSpace A β) : ‖onRun B A o‖ ≤ ‖o‖ := by
  let U := (exists_split B A).choose
  refine opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
  change ‖U.symm (HilbertTensor.map o 1 (U z))‖ ≤ _
  rw [U.symm.norm_map, ← U.norm_map z]
  refine (HilbertTensor.map o 1).le_of_opNorm_le ((HilbertTensor.norm_map_le _ _).trans ?_) _
  exact mul_le_of_le_one_right (norm_nonneg _) norm_id_le

theorem onRun_mem_unitary {o : RunSpace A β →L[ℂ] RunSpace A β} (ho : o ∈ unitary _) :
    onRun B A o ∈ unitary (𝒟 →L[ℂ] 𝒟) := by
  rw [Unitary.mem_iff, ← onRun_star, ← onRun_mul, ← onRun_mul,
    Unitary.star_mul_self_of_mem ho, Unitary.mul_star_self_of_mem ho, onRun_one]
  exact ⟨rfl, rfl⟩

theorem isBinSupportedOn_onRun (o : RunSpace A β →L[ℂ] RunSpace A β) :
    IsBinSupportedOn B A (onRun B A o) := by
  classical
  refine ⟨fun u v ↦ ⟪ell2Basis _ u, o (ell2Basis _ v)⟫_ℂ, fun w w' ↦ ?_⟩
  rw [onRun_basis]
  split_ifs with h
  · have : B w = glue B A w' (ell2Basis _ fun j : A ↦ w j) := by
      rw [glue_basis]
      congr 1
      funext j
      by_cases hj : j ∈ A
      · simp [glueWord, hj]
      · simp [glueWord, hj, h j hj]
    rw [this, LinearIsometry.inner_map_map]
  · refine congrArg (fun T : RunSpace A β →L[ℂ] ℂ ↦ T (o _)) (wordBasis_ext (b := ell2Basis (A → β))
      (U := innerSL ℂ (B w) ∘L (glue B A w').toContinuousLinearMap) (V := 0) fun u ↦ ?_)
    change ⟪B w, glue B A w' (ell2Basis _ u)⟫_ℂ = 0
    rw [glue_basis, orthonormal_iff_ite.1 B.orthonormal, ite_eq_right]
    rintro rfl
    exact h fun j hj ↦ by simp [glueWord, hj]

end run

end CftAnyons
