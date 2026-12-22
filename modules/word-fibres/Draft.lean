/- STATUS: everything stated here is proved, no `sorry`, standard axioms only. Not reviewed. Nothing open.
Draft for `word-fibres` (stage 2 of step 4). Not library code. Explained in `proposal.md`.
The section LOCAL COPY repeats part (a) of `modules/cyclic-vector-code-exists/Definitions.lean`. -/
import CftAnyons.Defs.BinWords
import CftAnyons.Defs.CyclicArc
import CftAnyons.Defs.HilbertTensorPow
import CftAnyons.ForMathlib.InnerProductFamily
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

namespace CftAnyons
noncomputable section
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

def ell2Basis (ι : Type*) : HilbertBasis ι ℂ (ell2 ι) :=
  .ofRepr (LinearIsometryEquiv.refl ℂ _)

variable [CompleteSpace E]

theorem isometry_adjoint_apply (f : E →ₗᵢ[ℂ] F) (x : E) :
    adjoint f.toContinuousLinearMap (f x) = x := by
  refine ext_inner_left ℂ fun y ↦ ?_
  rw [adjoint_inner_right]
  exact f.inner_map_map y x

omit [CompleteSpace E] [CompleteSpace F] in
theorem _root_.HilbertBasis.ext_clm {ι : Type*} (b : HilbertBasis ι ℂ E) {S T : E →L[ℂ] F}
    (h : ∀ i, S (b i) = T (b i)) : S = T := by
  refine ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 b.dense_span) ?_
  rintro _ ⟨i, rfl⟩
  exact h i

theorem inner_eq_zero_of_basis {G ι κ : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] (b : HilbertBasis ι ℂ E) (c : HilbertBasis κ ℂ F) (f : E →L[ℂ] G)
    (g : F →L[ℂ] G) (h : ∀ i j, ⟪f (b i), g (c j)⟫_ℂ = 0) (x : E) (y : F) : ⟪f x, g y⟫_ℂ = 0 := by
  have h₁ (i : ι) (y : F) : ⟪f (b i), g y⟫_ℂ = 0 :=
    congrArg (fun T : F →L[ℂ] ℂ ↦ T y) (c.ext_clm (S := innerSL ℂ (f (b i)) ∘L g) (T := 0) (h i))
  have h₂ : adjoint g ∘L f = 0 := b.ext_clm fun i ↦ ext_inner_right ℂ fun y ↦ by
    simp [adjoint_inner_left, h₁]
  have := congrArg (fun T : E →L[ℂ] F ↦ ⟪T x, y⟫_ℂ) h₂
  simpa [adjoint_inner_left] using this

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
    refine Submodule.reflection_mem_subspace_orthogonal_precomplement_eq_neg ?_
    exact Submodule.le_topologicalClosure (Submodule.span ℂ (range fun j ↦ v j - w j))
      (Submodule.subset_span (mem_range_self j))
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
    exact Subtype.ext (ContinuousLinearMap.ext hT)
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
def glue (w : ν → β) : RunSpace A β →ₗᵢ[ℂ] 𝒟 := (exists_glue B A w).choose

@[simp] theorem glue_basis (w : ν → β) (u : A → β) :
    glue B A w (ell2Basis _ u) = B (glueWord u w) := (exists_glue B A w).choose_spec u

omit [CompleteSpace 𝒟] in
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
def onRun (o : RunSpace A β →L[ℂ] RunSpace A β) : 𝒟 →L[ℂ] 𝒟 :=
  let U := (exists_split B A).choose
  U.symm.toLinearIsometry.toContinuousLinearMap ∘L HilbertTensor.map o 1 ∘L
    U.toLinearIsometry.toContinuousLinearMap

/-- The rule that determines `onRun`: it acts in every fibre of words with fixed letters off the
run. -/
theorem onRun_glue (o : RunSpace A β →L[ℂ] RunSpace A β) (w : ν → β) (ξ : RunSpace A β) :
    onRun B A o (glue B A w ξ) = glue B A w (o ξ) := by
  let U := (exists_split B A).choose
  have hU := (exists_split B A).choose_spec
  have key (ξ : RunSpace A β) : U (glue B A w ξ) =
      HilbertTensor.tmul ξ (ell2Basis _ fun j : {j // j ∉ A} ↦ w j) := by
    refine congrArg (fun T : RunSpace A β →L[ℂ] _ ↦ T ξ) (wordBasis_ext (b := ell2Basis (A → β))
      (U := U.toLinearIsometry.toContinuousLinearMap ∘L (glue B A w).toContinuousLinearMap)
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

theorem onRun_one : onRun B A 1 = 1 := ext_onRun (B := B) (A := A) fun w ξ ↦ by
  simp [onRun_glue]

theorem onRun_mul (o p : RunSpace A β →L[ℂ] RunSpace A β) :
    onRun B A (o * p) = onRun B A o * onRun B A p := ext_onRun (B := B) (A := A) fun w ξ ↦ by
  simp [onRun_glue, mul_apply_eq_comp]

theorem onRun_star (o : RunSpace A β →L[ℂ] RunSpace A β) :
    onRun B A (star o) = star (onRun B A o) := by
  let U := (exists_split B A).choose
  have h : HilbertTensor.map (star o)
      (1 : ell2 ({j // j ∉ A} → β) →L[ℂ] ell2 ({j // j ∉ A} → β)) =
      star (HilbertTensor.map o 1) := by rw [HilbertTensor.star_map, star_one]
  refine ContinuousLinearMap.ext fun z ↦ ext_inner_left ℂ fun y ↦ ?_
  rw [star_eq_adjoint (onRun B A o), adjoint_inner_right]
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

/-! ## 2. Block operators -/

section block
variable {κ : Type*} [Fintype κ] {L : κ → Type*} [∀ c, NormedAddCommGroup (L c)]
  [∀ c, InnerProductSpace ℂ (L c)] [∀ c, CompleteSpace (L c)]
  {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
  {V : ∀ c, L c →ₗᵢ[ℂ] R}

/-- `t c` on the range of `V c` for every `c`, and the scalar `z` on the rest. -/
def blockOp (V : ∀ c, L c →ₗᵢ[ℂ] R) (t : ∀ c, L c →L[ℂ] L c) (z : ℂ) : R →L[ℂ] R :=
  z • 1 + ∑ c, (V c).toContinuousLinearMap ∘L (t c - z • 1) ∘L adjoint (V c).toContinuousLinearMap

theorem blockOp_apply (t : ∀ c, L c →L[ℂ] L c) (z : ℂ) (x : R) : blockOp V t z x =
    z • x + ∑ c, V c (t c (adjoint (V c).toContinuousLinearMap x) -
      z • adjoint (V c).toContinuousLinearMap x) := by
  simp [blockOp]

theorem adjoint_apply_other (hV : OrthogonalFamily ℂ L V) {c d : κ} (h : c ≠ d) (ξ : L d) :
    adjoint (V c).toContinuousLinearMap (V d ξ) = 0 := by
  refine ext_inner_left ℂ fun y ↦ ?_
  rw [adjoint_inner_right, inner_zero_right]
  exact hV h y ξ

theorem adjoint_sum (hV : OrthogonalFamily ℂ L V) (ξ : ∀ c, L c) (d : κ) :
    adjoint (V d).toContinuousLinearMap (∑ c, V c (ξ c)) = ξ d := by
  classical
  rw [map_sum, Finset.sum_eq_single d, isometry_adjoint_apply]
  · exact fun c _ h ↦ adjoint_apply_other hV h.symm _
  · simp

theorem adjoint_blockOp (hV : OrthogonalFamily ℂ L V) (t : ∀ c, L c →L[ℂ] L c) (z : ℂ) (x : R)
    (d : κ) : adjoint (V d).toContinuousLinearMap (blockOp V t z x) =
      t d (adjoint (V d).toContinuousLinearMap x) := by
  rw [blockOp_apply, map_add, map_smul, adjoint_sum hV]
  abel

theorem blockOp_isometry (hV : OrthogonalFamily ℂ L V) (t : ∀ c, L c →L[ℂ] L c) (z : ℂ) (d : κ)
    (ξ : L d) : blockOp V t z (V d ξ) = V d (t d ξ) := by
  classical
  rw [blockOp_apply, Finset.sum_eq_single d, isometry_adjoint_apply, map_sub, map_smul]
  · abel
  · intro c _ h; simp [adjoint_apply_other hV h]
  · simp

theorem blockOp_one : blockOp V (fun _ ↦ 1) 1 = 1 := by simp [blockOp]

theorem blockOp_mul (hV : OrthogonalFamily ℂ L V) (t s : ∀ c, L c →L[ℂ] L c) (z w : ℂ) :
    blockOp V t z * blockOp V s w = blockOp V (fun c ↦ t c * s c) (z * w) := by
  ext x
  rw [mul_apply_eq_comp, blockOp_apply t]
  simp only [adjoint_blockOp hV]
  rw [blockOp_apply, blockOp_apply, smul_add, Finset.smul_sum, add_assoc, ← Finset.sum_add_distrib,
    smul_smul]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← map_smul, ← map_add, mul_apply_eq_comp, smul_sub, smul_smul]
  congr 1
  abel

theorem blockOp_star (t : ∀ c, L c →L[ℂ] L c) (z : ℂ) :
    star (blockOp V t z) = blockOp V (fun c ↦ star (t c)) (star z) := by
  simp only [blockOp, star_eq_adjoint, map_add, map_sum, adjoint_comp, adjoint_adjoint]
  simp only [← star_eq_adjoint, star_sub, star_smul, star_one]
  rfl

theorem norm_blockOp_le (hV : OrthogonalFamily ℂ L V) {t : ∀ c, L c →L[ℂ] L c} {z : ℂ} {M : ℝ}
    (hM : 0 ≤ M) (ht : ∀ c, ‖t c‖ ≤ M) (hz : ‖z‖ ≤ M) : ‖blockOp V t z‖ ≤ M := by
  have pyth (a : R) (ha : ∀ c, adjoint (V c).toContinuousLinearMap a = 0) (η : ∀ c, L c) :
      ‖a + ∑ c, V c (η c)‖ ^ 2 = ‖a‖ ^ 2 + ∑ c, ‖η c‖ ^ 2 := by
    rw [← hV.norm_sum, @norm_add_sq ℂ, inner_sum, Finset.sum_eq_zero fun c _ ↦ ?_]
    · simp
    · have := adjoint_inner_left (V c).toContinuousLinearMap (η c) a
      rw [ha, inner_zero_left] at this
      exact this.symm
  refine opNorm_le_bound _ hM fun x ↦ ?_
  let η (c) := adjoint (V c).toContinuousLinearMap x
  let a := x - ∑ c, V c (η c)
  have ha (c) : adjoint (V c).toContinuousLinearMap a = 0 := by
    rw [map_sub, adjoint_sum hV]; exact sub_self _
  have hx : x = a + ∑ c, V c (η c) := (sub_add_cancel _ _).symm
  have hb : blockOp V t z x = z • a + ∑ c, V c (t c (η c)) := by
    rw [blockOp_apply]
    simp only [a, smul_sub, Finset.smul_sum, map_sub, map_smul, Finset.sum_sub_distrib]
    abel
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [hb, pyth _ (fun c ↦ by rw [map_smul, ha, smul_zero]), mul_pow]
  conv_rhs => rw [hx, pyth a ha, mul_add, Finset.mul_sum]
  refine add_le_add ?_ (Finset.sum_le_sum fun c _ ↦ ?_)
  · rw [norm_smul, mul_pow]; gcongr
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((t c).le_of_opNorm_le (ht c) _) 2

end block

/-! ## 3. Fibres. LOCAL COPY of part (a) of the shared definitions -/

abbrev CutLetter (ι : Type*) (g : ℕ) (I : Type*) := ι → Option (Fin g × I)

def placedWord {ι I : Type*} {n g : ℕ} (x : ι → ZMod n × Fin g) (e : ι → I) :
    ZMod n → CutLetter ι g I :=
  fun j l ↦ if (x l).1 = j then some ((x l).2, e l) else none

theorem placedWord_eq {ι I : Type*} {n g : ℕ} {x y : ι → ZMod n × Fin g} {e f : ι → I}
    (h : placedWord x e = placedWord y f) : x = y ∧ e = f := by
  have key (l : ι) : x l = y l ∧ e l = f l := by
    have := congrFun (congrFun h (x l).1) l
    simp only [placedWord, ite_true] at this
    split_ifs at this with h₁
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    exact ⟨Prod.ext h₁.symm this.1, this.2⟩
  exact ⟨funext fun l ↦ (key l).1, funext fun l ↦ (key l).2⟩

section fibre
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {𝒟 : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟]
  {I : Type*} {N n g : ℕ} (b : HilbertBasis I ℂ H)
  (B : HilbertBasis (ZMod n → CutLetter (Fin N) g I) ℂ 𝒟)

omit [CompleteSpace H] in
theorem exists_wordFibre (x : Fin N → ZMod n × Fin g) : ∃ f : HilbertTensorPow H N →ₗᵢ[ℂ] 𝒟,
    ∀ e : Fin N → I, f (ptmul (b ∘ e)) = B (placedWord x e) := by
  obtain ⟨f, hf⟩ := (b.tensorPow N).exists_isometry
    (B.orthonormal.comp (placedWord x) fun e e' h ↦ (placedWord_eq h).2)
  exact ⟨f, fun e ↦ by rw [← HilbertBasis.tensorPow_apply, hf]; rfl⟩

/-- The isometry `ι_x`. -/
def wordFibre (x : Fin N → ZMod n × Fin g) : HilbertTensorPow H N →ₗᵢ[ℂ] 𝒟 :=
  (exists_wordFibre b B x).choose

omit [CompleteSpace H] in
@[simp] theorem wordFibre_ptmul (x : Fin N → ZMod n × Fin g) (e : Fin N → I) :
    wordFibre b B x (ptmul (b ∘ e)) = B (placedWord x e) := (exists_wordFibre b B x).choose_spec e

/-- Fibres of different placements are orthogonal. -/
theorem inner_wordFibre {x y : Fin N → ZMod n × Fin g} (h : x ≠ y) (ξ η : HilbertTensorPow H N) :
    ⟪wordFibre b B x ξ, wordFibre b B y η⟫_ℂ = 0 := by
  refine inner_eq_zero_of_basis (b.tensorPow N) (b.tensorPow N)
    (wordFibre b B x).toContinuousLinearMap (wordFibre b B y).toContinuousLinearMap
    (fun e f ↦ ?_) ξ η
  simp only [HilbertBasis.tensorPow_apply, LinearIsometry.coe_toContinuousLinearMap, wordFibre_ptmul]
  exact B.orthonormal.inner_eq_zero fun he ↦ h (placedWord_eq he).1

omit [CompleteSpace H] in
/-- The shift of the bins moves all places by one bin. -/
theorem shift_wordFibre {S : 𝒟 →L[ℂ] 𝒟} (hS : IsBinShift B S) (x : Fin N → ZMod n × Fin g)
    (ξ : HilbertTensorPow H N) :
    S (wordFibre b B x ξ) = wordFibre b B (fun l ↦ ((x l).1 + 1, (x l).2)) ξ := by
  refine congrArg (fun T : HilbertTensorPow H N →L[ℂ] 𝒟 ↦ T ξ) ((b.tensorPow N).ext_clm
    (S := S ∘L (wordFibre b B x).toContinuousLinearMap)
    (T := (wordFibre b B fun l ↦ ((x l).1 + 1, (x l).2)).toContinuousLinearMap) fun e ↦ ?_)
  simp only [HilbertBasis.tensorPow_apply, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    wordFibre_ptmul, hS _]
  congr 1
  funext j l
  simp only [placedWord, eq_sub_iff_add_eq]

/-! ## 4. Products of one-slot operators -/

/-- The operator `a 0 ⊗ … ⊗ a (N - 1)`. -/
def tens (a : Fin N → H →L[ℂ] H) : HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N :=
  ((List.finRange N).map fun i ↦ place i (a i)).prod

theorem tens_ptmul (a : Fin N → H →L[ℂ] H) (v : Fin N → H) :
    tens a (ptmul v) = ptmul fun i ↦ a i (v i) := by
  have key (l : List (Fin N)) (hl : l.Nodup) : (l.map fun i ↦ place i (a i)).prod (ptmul v) =
      ptmul fun i ↦ if i ∈ l then a i (v i) else v i := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.nodup_cons] at hl
      rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih hl.2, place_ptmul]
      congr 1
      ext j
      by_cases hj : j = i
      · subst hj; simp [hl.1]
      · simp [hj]
  exact (key _ (List.nodup_finRange N)).trans (congrArg ptmul (funext fun i ↦ by simp))

theorem commute_tens {S : HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N} {a : Fin N → H →L[ℂ] H}
    (h : ∀ i, Commute S (place i (a i))) : Commute S (tens a) := by
  refine Commute.list_prod_right _ _ fun c hc ↦ ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
  exact h i

/-! ## 5. The window operator -/

variable (A : Set (ZMod n))

/-- What a word shows on the run besides the basis letters: for every bin and label nothing, or an
offset. Missing and doubled labels are allowed. -/
abbrev Mask (N g : ℕ) := A → Fin N → Option (Fin g)

variable {A}

/-- The label occurs in the run. -/
def Present (c : Mask A N g) (l : Fin N) : Prop := ∃ j, (c j l).isSome

/-- The word on the run with the places of `c` and the letters `e`. -/
def maskWord (c : Mask A N g) (e : Fin N → I) : A → CutLetter (Fin N) g I :=
  fun j l ↦ (c j l).map fun o ↦ (o, e l)

/-- The letters of the labels in the run; the others get `i₀`. -/
abbrev RunLetters (i₀ : I) (c : Mask A N g) := {e : Fin N → I // ∀ l, ¬ Present c l → e l = i₀}

theorem maskWord_eq {c d : Mask A N g} {e f : Fin N → I} (h : maskWord c e = maskWord d f) :
    c = d ∧ ∀ l, Present c l → e l = f l := by
  have hc : c = d := by
    funext j l
    have := congrArg (Option.map Prod.fst) (congrFun (congrFun h j) l)
    simpa [maskWord, Option.map_map, comp_def] using this
  subst hc
  refine ⟨rfl, fun l ⟨j, hj⟩ ↦ ?_⟩
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 hj
  have := congrFun (congrFun h j) l
  simpa [maskWord, ho] using this

variable (i₀ : I)

theorem exists_runFibre (c : Mask A N g) :
    ∃ f : ell2 (RunLetters i₀ c) →ₗᵢ[ℂ] RunSpace A (CutLetter (Fin N) g I),
      ∀ e, f (ell2Basis _ e) = ell2Basis _ (maskWord c e.1) := by
  refine (ell2Basis _).exists_isometry ((ell2Basis _).orthonormal.comp
    (fun e : RunLetters i₀ c ↦ maskWord c e.1) fun e f h ↦ Subtype.ext (funext fun l ↦ ?_))
  by_cases hl : Present c l
  · exact (maskWord_eq h).2 l hl
  · rw [e.2 l hl, f.2 l hl]

/-- The words on the run with the places of `c`. -/
def runFibre (c : Mask A N g) :
    ell2 (RunLetters i₀ c) →ₗᵢ[ℂ] RunSpace A (CutLetter (Fin N) g I) :=
  (exists_runFibre i₀ c).choose

theorem runFibre_basis (c : Mask A N g) (e : RunLetters i₀ c) :
    runFibre i₀ c (ell2Basis _ e) = ell2Basis _ (maskWord c e.1) :=
  (exists_runFibre i₀ c).choose_spec e

theorem orthogonalFamily_runFibre : OrthogonalFamily ℂ (fun c : Mask A N g ↦ ell2 (RunLetters i₀ c))
    (runFibre i₀) := fun c d h ↦
  inner_eq_zero_of_basis (ell2Basis _) (ell2Basis _) (runFibre i₀ c).toContinuousLinearMap
    (runFibre i₀ d).toContinuousLinearMap fun e f ↦ by
      simp only [LinearIsometry.coe_toContinuousLinearMap, runFibre_basis]
      exact (ell2Basis _).orthonormal.inner_eq_zero fun he ↦ h (maskWord_eq he).1

omit [CompleteSpace H] in
theorem exists_slotFibre (c : Mask A N g) : ∃ f : ell2 (RunLetters i₀ c) →ₗᵢ[ℂ] HilbertTensorPow H N,
    ∀ e, f (ell2Basis _ e) = ptmul (b ∘ e.1) := by
  obtain ⟨f, hf⟩ := (ell2Basis (RunLetters i₀ c)).exists_isometry
    ((b.tensorPow N).orthonormal.comp Subtype.val Subtype.val_injective)
  exact ⟨f, fun e ↦ by rw [hf]; exact HilbertBasis.tensorPow_apply _ _ _⟩

/-- The vectors with the letter `i₀` in the slots of the labels that are not in the run. -/
def slotFibre (c : Mask A N g) : ell2 (RunLetters i₀ c) →ₗᵢ[ℂ] HilbertTensorPow H N :=
  (exists_slotFibre b i₀ c).choose

omit [CompleteSpace H] in
theorem slotFibre_basis (c : Mask A N g) (e : RunLetters i₀ c) :
    slotFibre b i₀ c (ell2Basis _ e) = ptmul (b ∘ e.1) := (exists_slotFibre b i₀ c).choose_spec e

/-- `S` acts only on the slots of the labels in the run. -/
def IsSlotLocal (c : Mask A N g) (S : HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N) : Prop :=
  ∀ l, ¬ Present c l → ∀ a, Commute S (place l a)

open Classical in
/-- Replace `i₀` by the letter `e l` in the slots of the labels that are not in the run. -/
def refill (c : Mask A N g) (e : Fin N → I) : HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N :=
  tens fun l ↦ if Present c l then 1 else InnerProductSpace.rankOne ℂ (b (e l)) (b i₀)

theorem IsSlotLocal.commute_refill {c : Mask A N g}
    {S : HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N} (h : IsSlotLocal c S) (e : Fin N → I) :
    Commute S (refill b i₀ c e) := by
  refine commute_tens fun l ↦ ?_
  split_ifs with hl
  · rw [map_one]; exact Commute.one_right _
  · exact h l hl _

open Classical in
theorem refill_ptmul (c : Mask A N g) (e f : Fin N → I) (hf : ∀ l, ¬ Present c l → f l = i₀) :
    refill b i₀ c e (ptmul (b ∘ f)) = ptmul (b ∘ fun l ↦ if Present c l then f l else e l) := by
  rw [refill, tens_ptmul]
  congr 1
  funext l
  by_cases hl : Present c l
  · simp [hl]
  · simp [hl, hf l hl, InnerProductSpace.rankOne_apply, b.orthonormal.norm_eq_one]

theorem refill_eq (c : Mask A N g) : refill b i₀ c (fun _ ↦ i₀) =
    (slotFibre b i₀ c).toContinuousLinearMap ∘L adjoint (slotFibre b i₀ c).toContinuousLinearMap := by
  refine (b.tensorPow N).ext_clm fun e ↦ ?_
  rw [HilbertBasis.tensorPow_apply, ContinuousLinearMap.comp_apply]
  by_cases he : ∀ l, ¬ Present c l → e l = i₀
  · rw [refill_ptmul b i₀ c _ e he, ← slotFibre_basis b i₀ c ⟨e, he⟩, isometry_adjoint_apply]
    change _ = slotFibre b i₀ c _
    rw [slotFibre_basis]
    congr 2
    funext l
    by_cases hl : Present c l
    · simp [hl]
    · simp [hl, he l hl]
  · push Not at he
    obtain ⟨l, hl, hel⟩ := he
    have h₁ : adjoint (slotFibre b i₀ c).toContinuousLinearMap (ptmul (b ∘ e)) = 0 := by
      refine ext_inner_left ℂ fun y ↦ ?_
      rw [adjoint_inner_right, inner_zero_right]
      refine congrArg (fun T : ell2 (RunLetters i₀ c) →L[ℂ] ℂ ↦ star (T y)) ((ell2Basis _).ext_clm
        (S := innerSL ℂ (ptmul (b ∘ e)) ∘L (slotFibre b i₀ c).toContinuousLinearMap) (T := 0)
        fun f ↦ ?_) |> fun h ↦ ?_
      · exact (inner_conj_symm _ _).symm.trans (h.trans (by simp))
      · change ⟪ptmul (b ∘ e), slotFibre b i₀ c (ell2Basis _ f)⟫_ℂ = 0
        rw [slotFibre_basis, ← HilbertBasis.tensorPow_apply, ← HilbertBasis.tensorPow_apply]
        exact (b.tensorPow N).orthonormal.inner_eq_zero fun h ↦ hel (h ▸ f.2 l hl)
    rw [h₁, map_zero, refill, tens_ptmul, ← norm_eq_zero, norm_ptmul]
    refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
    simp [hl, InnerProductSpace.rankOne_apply, b.orthonormal.inner_eq_zero hel.symm]

/-- A slot-local operator preserves the vectors with `i₀` in the slots that are not in the run. -/
theorem IsSlotLocal.slotFibre_adjoint {c : Mask A N g}
    {S : HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N} (h : IsSlotLocal c S)
    (ξ : ell2 (RunLetters i₀ c)) :
    slotFibre b i₀ c (adjoint (slotFibre b i₀ c).toContinuousLinearMap (S (slotFibre b i₀ c ξ))) =
      S (slotFibre b i₀ c ξ) := by
  have h₁ (z) : slotFibre b i₀ c (adjoint (slotFibre b i₀ c).toContinuousLinearMap z) =
      refill b i₀ c (fun _ ↦ i₀) z := by rw [refill_eq]; rfl
  have h₂ := congrArg (fun T : HilbertTensorPow H N →L[ℂ] _ ↦ T (slotFibre b i₀ c ξ))
    (h.commute_refill b i₀ fun _ ↦ i₀).eq
  simp only [mul_apply_eq_comp] at h₂
  rw [h₁, ← h₂, ← h₁, isometry_adjoint_apply]

/-- **The window operator.** `T c` acts on the slots of the labels in the run when the word shows the
places `c` there. Words in which a doubled label has two different letters get the scalar `z`. For
missing or doubled labels the caller chooses `T c`. -/
def windowOp [NeZero n] (T : Mask A N g → (HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N)) (z : ℂ) :
    𝒟 →L[ℂ] 𝒟 :=
  letI : Fintype (Mask A N g) := Fintype.ofFinite _
  onRun B A (blockOp (runFibre i₀) (fun c ↦ adjoint (slotFibre b i₀ c).toContinuousLinearMap ∘L T c ∘L
    (slotFibre b i₀ c).toContinuousLinearMap) z)

section window
variable [NeZero n] {T T' : Mask A N g → (HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N)} {z z' : ℂ}

theorem isBinSupportedOn_windowOp : IsBinSupportedOn B A (windowOp b B i₀ T z) :=
  isBinSupportedOn_onRun _ _ _

theorem windowOp_one : windowOp b B i₀ (A := A) (fun _ ↦ 1) 1 = 1 := by
  let _ : Fintype (Mask A N g) := Fintype.ofFinite _
  have h (c : Mask A N g) : adjoint (slotFibre b i₀ c).toContinuousLinearMap ∘L 1 ∘L
      (slotFibre b i₀ c).toContinuousLinearMap = 1 :=
    ContinuousLinearMap.ext fun ξ ↦ isometry_adjoint_apply (slotFibre b i₀ c) ξ
  have h' := blockOp_one (V := runFibre (I := I) (A := A) (N := N) (g := g) i₀)
  rw [windowOp, ← onRun_one B A, ← h']
  congr 2
  exact funext h

theorem windowOp_mul (hT' : ∀ c, IsSlotLocal c (T' c)) : windowOp b B i₀ T z * windowOp b B i₀ T' z' =
    windowOp b B i₀ (fun c ↦ T c * T' c) (z * z') := by
  let _ : Fintype (Mask A N g) := Fintype.ofFinite _
  rw [windowOp, windowOp, ← onRun_mul, blockOp_mul (orthogonalFamily_runFibre i₀), windowOp]
  congr 2
  funext c
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  change adjoint _ (T c (slotFibre b i₀ c (adjoint _ (T' c (slotFibre b i₀ c ξ))))) = _
  rw [(hT' c).slotFibre_adjoint]
  rfl

theorem windowOp_star : star (windowOp b B i₀ T z) = windowOp b B i₀ (fun c ↦ star (T c)) (star z) := by
  let _ : Fintype (Mask A N g) := Fintype.ofFinite _
  rw [windowOp, ← onRun_star, blockOp_star, windowOp]
  congr 2
  funext c
  simp only [star_eq_adjoint, adjoint_comp, adjoint_adjoint]
  rfl

theorem windowOp_mem_unitary (hT : ∀ c, T c ∈ unitary _) (hl : ∀ c, IsSlotLocal c (T c))
    (hz : ‖z‖ = 1) : windowOp b B i₀ T z ∈ unitary (𝒟 →L[ℂ] 𝒟) := by
  have hl' (c) : IsSlotLocal c (star (T c)) := fun l h a ↦ by
    simpa [map_star] using (hl c l h (star a)).star_star
  have h₁ : star z * z = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hz]; norm_num
  rw [Unitary.mem_iff, windowOp_star, windowOp_mul b B i₀ hl, windowOp_mul b B i₀ hl']
  simp only [Unitary.star_mul_self_of_mem (hT _), Unitary.mul_star_self_of_mem (hT _), h₁,
    mul_comm z, windowOp_one, and_self]

theorem norm_windowOp_le {M : ℝ} (hM : 0 ≤ M) (hT : ∀ c, ‖T c‖ ≤ M) (hz : ‖z‖ ≤ M) :
    ‖windowOp b B i₀ T z‖ ≤ M := by
  let _ : Fintype (Mask A N g) := Fintype.ofFinite _
  refine (norm_onRun_le _ _ _).trans
    (norm_blockOp_le (orthogonalFamily_runFibre i₀) hM (fun c ↦ ?_) hz)
  refine (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans
    ((opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hT c))))
  · refine (LinearIsometryEquiv.norm_map adjoint _).trans_le ?_
    exact LinearIsometry.norm_toContinuousLinearMap_le _
  · exact LinearIsometry.norm_toContinuousLinearMap_le _

/-- What the run shows of a word with the placement `x`. -/
def placeMask (A : Set (ZMod n)) (x : Fin N → ZMod n × Fin g) : Mask A N g :=
  fun j l ↦ if (x l).1 = j then some (x l).2 else none

theorem present_placeMask {x : Fin N → ZMod n × Fin g} {l : Fin N} :
    Present (placeMask A x) l ↔ (x l).1 ∈ A := by
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun h ↦ ⟨⟨_, h⟩, by simp [placeMask]⟩⟩
  by_cases h : (x l).1 = j
  · exact h ▸ j.2
  · simp [placeMask, h] at hj

/-- **Action on a fibre**: the window operator acts on `ι_x` as the operator for what the run shows. -/
theorem windowOp_wordFibre (x : Fin N → ZMod n × Fin g) (hT : IsSlotLocal (placeMask A x)
    (T (placeMask A x))) (ξ : HilbertTensorPow H N) :
    windowOp b B i₀ T z (wordFibre b B x ξ) = wordFibre b B x (T (placeMask A x) ξ) := by
  classical
  let _ : Fintype (Mask A N g) := Fintype.ofFinite _
  refine congrArg (fun S : HilbertTensorPow H N →L[ℂ] 𝒟 ↦ S ξ) ((b.tensorPow N).ext_clm
    (S := windowOp b B i₀ T z ∘L (wordFibre b B x).toContinuousLinearMap)
    (T := (wordFibre b B x).toContinuousLinearMap ∘L T (placeMask A x)) fun e ↦ ?_)
  set c := placeMask A x with hc
  let e' : RunLetters i₀ c := ⟨fun l ↦ if Present c l then e l else i₀, fun l hl ↦ ite_eq_right hl⟩
  -- the two descriptions of the words with the letters of `e` off the run
  have key (ζ : ell2 (RunLetters i₀ c)) : wordFibre b B x (refill b i₀ c e (slotFibre b i₀ c ζ)) =
      glue B A (placedWord x e) (runFibre i₀ c ζ) := by
    refine congrArg (fun S : ell2 (RunLetters i₀ c) →L[ℂ] 𝒟 ↦ S ζ) ((ell2Basis _).ext_clm
      (S := (wordFibre b B x).toContinuousLinearMap ∘L refill b i₀ c e ∘L
        (slotFibre b i₀ c).toContinuousLinearMap)
      (T := (glue B A (placedWord x e)).toContinuousLinearMap ∘L
        (runFibre i₀ c).toContinuousLinearMap) fun f ↦ ?_)
    change wordFibre b B x (refill b i₀ c e (slotFibre b i₀ c (ell2Basis _ f))) =
      glue B A (placedWord x e) (runFibre i₀ c (ell2Basis _ f))
    rw [slotFibre_basis, refill_ptmul b i₀ c e f.1 f.2, wordFibre_ptmul, runFibre_basis, glue_basis]
    congr 1
    funext j l
    by_cases hj : j ∈ A
    · by_cases hx : (x l).1 = j
      · have : Present c l := present_placeMask.2 (hx ▸ hj)
        have hv : c ⟨j, hj⟩ l = some (x l).2 := by simp [hc, placeMask, hx]
        simp [glueWord, hj, placedWord, maskWord, hx, this, hv]
      · simp [glueWord, hj, placedWord, maskWord, hx, hc, placeMask]
    · by_cases hx : (x l).1 = j
      · have : ¬ Present c l := fun h ↦ hj (hx ▸ present_placeMask.1 h)
        simp [glueWord, hj, placedWord, hx, this]
      · simp [glueWord, hj, placedWord, hx]
  have hrun : (fun j : A ↦ placedWord x e j) = maskWord c e'.1 := by
    funext j l
    by_cases hx : (x l).1 = j
    · have : Present c l := present_placeMask.2 (hx ▸ j.2)
      have hv : c j l = some (x l).2 := by simp [hc, placeMask, hx]
      simp [placedWord, maskWord, hx, e', this, hv]
    · simp [placedWord, maskWord, hx, hc, placeMask]
  have hfill : refill b i₀ c e (slotFibre b i₀ c (ell2Basis _ e')) = ptmul (b ∘ e) := by
    rw [slotFibre_basis, refill_ptmul b i₀ c e e'.1 e'.2]
    congr 2
    funext l
    by_cases hl : Present c l <;> simp [e', hl]
  have hcomm := congrArg (fun S : HilbertTensorPow H N →L[ℂ] _ ↦ S (slotFibre b i₀ c (ell2Basis _ e')))
    (hT.commute_refill b i₀ e).eq
  simp only [mul_apply_eq_comp] at hcomm
  rw [HilbertBasis.tensorPow_apply]
  change windowOp b B i₀ T z (wordFibre b B x (ptmul (b ∘ e))) = wordFibre b B x (T c (ptmul (b ∘ e)))
  rw [wordFibre_ptmul, windowOp, onRun_basis, hrun, ← runFibre_basis,
    blockOp_isometry (orthogonalFamily_runFibre i₀), ← key]
  change wordFibre b B x (refill b i₀ c e (slotFibre b i₀ c (adjoint _ (T c (slotFibre b i₀ c
    (ell2Basis _ e')))))) = _
  rw [hT.slotFibre_adjoint, ← hcomm, hfill]

end window

end fibre

/-! ## 6. Creation of a label -/

section create
open Classical
variable {𝒟 : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟]
  {ι I : Type*} {n g : ℕ} (B : HilbertBasis (ZMod n → CutLetter ι g I) ℂ 𝒟)
  {A : Set (ZMod n)} [Fintype A] (t : ι) (i₀ : I)

/-- Write the label `t` with the letter `i₀` at the place `y`, and nowhere else. -/
def putLabel {J : Type*} (y : J × Fin g) (u : J → CutLetter ι g I) : J → CutLetter ι g I :=
  fun j l ↦ if l = t then (if j = y.1 then some (y.2, i₀) else none) else u j l

omit [Fintype A] in
theorem putLabel_eq {J : Type*} {y y' : J × Fin g} {u u' : J → CutLetter ι g I}
    (hu : ∀ j, u j t = none) (hu' : ∀ j, u' j t = none)
    (h : putLabel t i₀ y u = putLabel t i₀ y' u') : u = u' ∧ y = y' := by
  constructor
  · funext j l
    by_cases hl : l = t
    · rw [hl, hu, hu']
    · simpa [putLabel, hl] using congrFun (congrFun h j) l
  · have := congrFun (congrFun h y.1) t
    simp only [putLabel, ite_true] at this
    split_ifs at this with h₁
    simp only [Option.some.injEq, Prod.mk.injEq, and_true] at this
    exact Prod.ext h₁ this

/-- The words on the run in which `t` is absent and the amplitudes have total square one. -/
abbrev CreationDomain (a : (A → CutLetter ι g I) → A × Fin g → ℂ) :=
  {u : A → CutLetter ι g I // (∀ j, u j t = none) ∧ ∑ y, ‖a u y‖ ^ 2 = 1}

/-- The superposition of the words with `t` written at the places `y`. -/
def createdVector (a : (A → CutLetter ι g I) → A × Fin g → ℂ) (u : A → CutLetter ι g I) :
    RunSpace A (CutLetter ι g I) := ∑ y, a u y • ell2Basis _ (putLabel t i₀ y u)

theorem exists_creation (a : (A → CutLetter ι g I) → A × Fin g → ℂ) :
    ∃ G ∈ unitary (RunSpace A (CutLetter ι g I) →L[ℂ] RunSpace A (CutLetter ι g I)), star G = G ∧
      (∀ u : CreationDomain t a, G (ell2Basis _ u.1) = createdVector t i₀ a u.1) ∧
      ∀ u, (∀ v : CreationDomain t a, v.1 ≠ u ∧ ∀ y, putLabel t i₀ y v.1 ≠ u) →
        G (ell2Basis _ u) = ell2Basis _ u := by
  let e := ell2Basis (A → CutLetter ι g I)
  have he : ∀ u v, ⟪e u, e v⟫_ℂ = if u = v then 1 else 0 := orthonormal_iff_ite.1 e.orthonormal
  have habs {u v : A → CutLetter ι g I} (hv : ∀ j, v j t = none) (y : A × Fin g) :
      putLabel t i₀ y u ≠ v := fun h ↦ by
    have := congrFun (congrFun h y.1) t
    simp [putLabel, hv] at this
  have hvw (u v : A → CutLetter ι g I) (hv : ∀ j, v j t = none) :
      ⟪createdVector t i₀ a u, e v⟫_ℂ = 0 := by
    rw [createdVector, sum_inner]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [inner_smul_left]
    exact mul_eq_zero_of_right _ ((he _ _).trans (ite_eq_right (habs hv y)))
  have hw : Orthonormal ℂ fun u : CreationDomain t a ↦ createdVector t i₀ a u.1 := by
    rw [orthonormal_iff_ite]
    intro u v
    simp only [createdVector, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    have hE (y y') : ⟪e (putLabel t i₀ y u.1), e (putLabel t i₀ y' v.1)⟫_ℂ =
        if u = v ∧ y = y' then 1 else 0 := by
      rw [he]
      congr 1
      refine propext ⟨fun h ↦ ?_, fun h ↦ by rw [h.1, h.2]⟩
      have := putLabel_eq t i₀ u.2.1 v.2.1 h
      exact ⟨Subtype.ext this.1, this.2⟩
    change ∑ y' : A × Fin g, a v.1 y' * ∑ y : A × Fin g, starRingEnd ℂ (a u.1 y) *
      ⟪e (putLabel t i₀ y u.1), e (putLabel t i₀ y' v.1)⟫_ℂ = _
    simp only [hE]
    by_cases huv : u = v
    · subst huv
      have := congrArg (fun r : ℝ ↦ (r : ℂ)) u.2.2
      simp only [true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      push_cast at this
      rw [← this]
      exact Finset.sum_congr rfl fun y _ ↦ Complex.mul_conj' _
    · simp [huv]
  obtain ⟨G, hG, hs, h₁, -, h₃⟩ := exists_exchange (v := fun u : CreationDomain t a ↦ e u.1)
    (e.orthonormal.comp _ Subtype.val_injective) hw
    fun u v ↦ inner_eq_zero_symm.1 (hvw v.1 u.1 u.2.1)
  refine ⟨G, hG, hs, h₁, fun u hu ↦ h₃ _ fun v ↦ ?_⟩
  rw [inner_sub_left, he, ite_eq_right (hu v).1, zero_sub, neg_eq_zero, createdVector, sum_inner]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  rw [inner_smul_left]
  exact mul_eq_zero_of_right _ ((he _ _).trans (ite_eq_right ((hu v).2 y)))

/-- **Creation of the label `t`.** On words in which `t` is absent from the run and the amplitudes
`a u` have total square one, `u` is exchanged with the superposition of the words with `t` written at
`y` with the letter `i₀`. It is the identity on all other words without `t` in the run. -/
def createOp (a : (A → CutLetter ι g I) → A × Fin g → ℂ) : 𝒟 →L[ℂ] 𝒟 :=
  onRun B A (exists_creation t i₀ a).choose

theorem createOp_mem_unitary (a : (A → CutLetter ι g I) → A × Fin g → ℂ) :
    createOp B t i₀ a ∈ unitary (𝒟 →L[ℂ] 𝒟) :=
  onRun_mem_unitary _ _ (exists_creation t i₀ a).choose_spec.1

theorem isBinSupportedOn_createOp (a : (A → CutLetter ι g I) → A × Fin g → ℂ) :
    IsBinSupportedOn B A (createOp B t i₀ a) := isBinSupportedOn_onRun _ _ _

theorem createOp_basis (a : (A → CutLetter ι g I) → A × Fin g → ℂ) (w : ZMod n → CutLetter ι g I)
    (hw : ∀ j, w j t = none) (ha : ∑ y, ‖a (fun j : A ↦ w j) y‖ ^ 2 = 1) :
    createOp B t i₀ a (B w) =
      ∑ y : A × Fin g, a (fun j : A ↦ w j) y • B (putLabel t i₀ (y.1.1, y.2) w) := by
  rw [createOp, onRun_basis,
    (exists_creation t i₀ a).choose_spec.2.2.1 ⟨fun j : A ↦ w j, fun j ↦ hw j, ha⟩,
    createdVector, map_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [map_smul, glue_basis]
  congr 2
  funext j l
  by_cases hj : j ∈ A
  · simp [glueWord, hj, putLabel, Subtype.ext_iff]
  · have : j ≠ y.1.1 := fun h ↦ hj (h ▸ y.1.2)
    by_cases hl : l = t
    · simp [glueWord, hj, putLabel, hl, this, hw]
    · simp [glueWord, hj, putLabel, hl]

theorem createOp_basis_of_ne (a : (A → CutLetter ι g I) → A × Fin g → ℂ)
    (w : ZMod n → CutLetter ι g I) (hw : ∀ v : CreationDomain t a,
      (v.1 ≠ fun j : A ↦ w j) ∧ ∀ y, putLabel t i₀ y v.1 ≠ fun j : A ↦ w j) :
    createOp B t i₀ a (B w) = B w := by
  rw [createOp, onRun_basis, (exists_creation t i₀ a).choose_spec.2.2.2 _ hw,
    glue_basis, glueWord_self]

/-! ### The gate between two labels, with the conditions R1 and R2 -/

/-- The label `l` occurs in the run exactly once, at the place `p`. -/
def OccursOnlyAt {J : Type*} (u : J → CutLetter ι g I) (l : ι) (p : J × Fin g) : Prop :=
  ∀ j, (u j l).map Prod.fst = if j = p.1 then some p.2 else none

omit [Fintype A] in
theorem OccursOnlyAt.eq {J : Type*} {u : J → CutLetter ι g I} {l : ι} {p q : J × Fin g}
    (hp : OccursOnlyAt u l p) (hq : OccursOnlyAt u l q) : p = q := by
  have h := (hp p.1).symm.trans (hq p.1)
  rw [ite_eq_left rfl] at h
  split_ifs at h with h₁
  exact Prod.ext h₁ (Option.some.inj h)

/-- The amplitudes `a p p'` if the labels `s, s'` occur exactly once in the run, at places `p, p'` with
`cond p p'`, and zero otherwise. -/
def pairAmplitude (s s' : ι) (cond : A × Fin g → A × Fin g → Prop)
    (a : A × Fin g → A × Fin g → A × Fin g → ℂ) (u : A → CutLetter ι g I) (y : A × Fin g) : ℂ :=
  if h : ∃ q : (A × Fin g) × (A × Fin g), OccursOnlyAt u s q.1 ∧ OccursOnlyAt u s' q.2 ∧ cond q.1 q.2
  then a h.choose.1 h.choose.2 y else 0

theorem pairAmplitude_eq {s s' : ι} {cond : A × Fin g → A × Fin g → Prop}
    {a : A × Fin g → A × Fin g → A × Fin g → ℂ} {u : A → CutLetter ι g I} {p p' : A × Fin g}
    (h : OccursOnlyAt u s p) (h' : OccursOnlyAt u s' p') :
    pairAmplitude s s' cond a u = if cond p p' then a p p' else 0 := by
  funext y
  by_cases hc : cond p p'
  · have hx : ∃ q : (A × Fin g) × (A × Fin g),
        OccursOnlyAt u s q.1 ∧ OccursOnlyAt u s' q.2 ∧ cond q.1 q.2 := ⟨(p, p'), h, h', hc⟩
    rw [pairAmplitude, dite_eq_left hx, ite_eq_left hc, hx.choose_spec.1.eq h,
      hx.choose_spec.2.1.eq h']
  · rw [pairAmplitude, dite_eq_right, ite_eq_right hc]
    · rfl
    · rintro ⟨q, h₁, h₂, h₃⟩
      exact hc (h₁.eq h ▸ h₂.eq h' ▸ h₃)

/-- R1 and R2 for a run that starts at the bin `j₀`: the left label lies in the first two bins (the
first parent), and the distance from the left to the right label, in steps of the grid inside the
run, is between `lo` and `hi`. -/
def CreationCond (j₀ : ZMod n) (lo hi : ℤ) (p p' : A × Fin g) : Prop :=
  (p.1.1 - j₀).val < 2 ∧
    lo ≤ (((p'.1.1 - j₀).val * g + p'.2.val : ℕ) : ℤ) - ((p.1.1 - j₀).val * g + p.2.val : ℕ) ∧
    (((p'.1.1 - j₀).val * g + p'.2.val : ℕ) : ℤ) - ((p.1.1 - j₀).val * g + p.2.val : ℕ) ≤ hi

/-- The word of a placement in which labels may be absent. -/
def partialWord (x : ι → Option (ZMod n × Fin g)) (e : ι → I) : ZMod n → CutLetter ι g I :=
  fun j l ↦ (x l).bind fun p ↦ if p.1 = j then some (p.2, e l) else none

omit [Fintype A] in
theorem partialWord_some (x : ι → ZMod n × Fin g) (e : ι → I) :
    partialWord (fun l ↦ some (x l)) e = placedWord x e := rfl

omit [Fintype A] in
theorem occursOnlyAt_partialWord {x : ι → Option (ZMod n × Fin g)} {e : ι → I} {l : ι}
    {p : ZMod n × Fin g} (h : x l = some p) (hp : p.1 ∈ A) :
    OccursOnlyAt (fun j : A ↦ partialWord x e j) l (⟨p.1, hp⟩, p.2) := fun j ↦ by
  by_cases hj : p.1 = j
  · have : j = (⟨p.1, hp⟩ : A) := Subtype.ext hj.symm
    simp [partialWord, h, this]
  · have : j ≠ (⟨p.1, hp⟩ : A) := fun h ↦ hj (congrArg Subtype.val h).symm
    simp [partialWord, h, hj, this]

/-- **Action of the creation gate** on the word of a placement without `t`: `t` is created between the
labels `s` and `s'` with the amplitudes `a`. -/
theorem createOp_partialWord {s s' : ι} {cond : A × Fin g → A × Fin g → Prop}
    {a : A × Fin g → A × Fin g → A × Fin g → ℂ} {x : ι → Option (ZMod n × Fin g)} (e : ι → I)
    {p p' : ZMod n × Fin g} (ht : x t = none) (h : x s = some p) (h' : x s' = some p')
    (hp : p.1 ∈ A) (hp' : p'.1 ∈ A) (hc : cond (⟨p.1, hp⟩, p.2) (⟨p'.1, hp'⟩, p'.2))
    (ha : ∑ y, ‖a (⟨p.1, hp⟩, p.2) (⟨p'.1, hp'⟩, p'.2) y‖ ^ 2 = 1) :
    createOp B t i₀ (pairAmplitude s s' cond a) (B (partialWord x e)) =
      ∑ y : A × Fin g, a (⟨p.1, hp⟩, p.2) (⟨p'.1, hp'⟩, p'.2) y •
        B (partialWord (update x t (some (y.1.1, y.2))) (update e t i₀)) := by
  have hpa := pairAmplitude_eq (cond := cond) (a := a) (occursOnlyAt_partialWord (e := e) h hp)
    (occursOnlyAt_partialWord (e := e) h' hp')
  rw [ite_eq_left hc] at hpa
  rw [createOp_basis B t i₀ _ _ (fun j ↦ by simp [partialWord, ht]) (by rw [hpa]; exact ha), hpa]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  congr 2
  funext j l
  by_cases hl : l = t
  · subst hl; simp [partialWord, putLabel, eq_comm]
  · simp [partialWord, putLabel, hl]

/-- The window that must not run the gate leaves the word alone, whether or not `t` is present. -/
theorem createOp_partialWord_of_not {s s' : ι} {cond : A × Fin g → A × Fin g → Prop}
    {a : A × Fin g → A × Fin g → A × Fin g → ℂ} {x : ι → Option (ZMod n × Fin g)} (e : ι → I)
    (hs : s ≠ t) (hs' : s' ≠ t)
    (hc : ∀ q q' : A × Fin g, x s = some (q.1.1, q.2) → x s' = some (q'.1.1, q'.2) → ¬ cond q q') :
    createOp B t i₀ (pairAmplitude s s' cond a) (B (partialWord x e)) = B (partialWord x e) := by
  have hocc {l : ι} {q : A × Fin g} (h : OccursOnlyAt (fun j : A ↦ partialWord x e j) l q) :
      x l = some (q.1.1, q.2) := by
    have := h q.1
    rw [ite_eq_left rfl] at this
    cases hx : x l with
    | none => simp [partialWord, hx] at this
    | some r =>
      by_cases hr : r.1 = q.1.1
      · simp only [partialWord, hx, Option.bind_some, hr, ite_true, Option.map_some,
          Option.some.injEq] at this
        rw [Option.some.injEq]
        exact Prod.ext hr this
      · simp [partialWord, hx, hr] at this
  have hv (v : CreationDomain (I := I) t (pairAmplitude s s' cond a)) : ∃ q : (A × Fin g) × (A × Fin g),
      OccursOnlyAt v.1 s q.1 ∧ OccursOnlyAt v.1 s' q.2 ∧ cond q.1 q.2 := by
    by_contra h
    have h0 : pairAmplitude s s' cond a v.1 = 0 := by
      funext y
      rw [pairAmplitude, dite_eq_right h]
      rfl
    have := v.2.2
    simp [h0] at this
  refine createOp_basis_of_ne B t i₀ _ _ fun v ↦ ?_
  obtain ⟨q, h₁, h₂, h₃⟩ := hv v
  refine ⟨fun h ↦ ?_, fun y h ↦ ?_⟩
  · exact hc _ _ (hocc (h ▸ h₁)) (hocc (h ▸ h₂)) h₃
  · refine hc _ _ (hocc (h ▸ fun j ↦ ?_)) (hocc (h ▸ fun j ↦ ?_)) h₃
    · simpa [putLabel, hs] using h₁ j
    · simpa [putLabel, hs'] using h₂ j

end create

#print axioms windowOp_wordFibre
#print axioms windowOp_mem_unitary
#print axioms createOp_partialWord
#print axioms createOp_partialWord_of_not

end
end CftAnyons
