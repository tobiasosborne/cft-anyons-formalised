/- Draft for the design of `cut-code-lifts` (`proposal.md`). A test of the statements in Lean, not a
result: the module is `open`.

Proved here from the library: `window_lifts`, `run_collar`, `CircleNet.IsPasted.eqOn_of_near`
(`pasted-locality.agree`).
Proved from two consumed statements: `MovingVacuumData.exists_cutCode_lifts`, and the example that
fills the last four fields of `CyclicVectorCode` for `cutCode`.
`sorry`: only the two consumed statements `MovingVacuumData.exists_lift` (`moving-vacuum.lifts`) and
`MovingVacuumData.isVacuumIntertwiner` (`moving-vacuum.intertwines`). -/
import CftAnyons.Defs.BinWords
import CftAnyons.Defs.CellArcCompact
import CftAnyons.Defs.CutLaw
import CftAnyons.Defs.CutMoves
import CftAnyons.Defs.CyclicArc
import CftAnyons.Defs.FiniteSpinTower
import CftAnyons.Defs.HilbertTensorPow
import CftAnyons.Defs.TensorPlaceAll
import CftAnyons.Defs.TensorSlots
import CftAnyons.Defs.TransitionGate
import CftAnyons.Defs.VacuumIntertwiner
import CftAnyons.ForMathlib.InnerProductFamily
import CftAnyons.Results.Nets.ArcGeneration
import CftAnyons.Results.Nets.PastedRepresentation

set_option linter.unusedSectionVars false

namespace CftAnyons
open Set Function ContinuousLinearMap Filter HilbertTensorPow
open scoped HilbertTensor InnerProductSpace InnerProduct Topology

noncomputable section words

/-! ## 1. LOCAL COPY: words of a run and the window operator

From `git show t3/lean-word-fibres:modules/word-fibres/Draft.lean`, all proved there. `placeAll` is the
one of the library, and `IsSlotLocal` has the form of `db/definitions/cut-codes.toml`. -/

/-! ### Words 0. General facts -/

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

end general

/-! ### Words 1. Operators on the words of a run -/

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
    · funext j; simp [glueWord, j.2]
  change U.symm (HilbertTensor.map o 1 (U (glue B A w ξ))) = _
  rw [key, HilbertTensor.map_tmul, one_apply_eq_self, ← key, U.symm_apply_apply]

theorem onRun_basis (o : RunSpace A β →L[ℂ] RunSpace A β) (w : ν → β) :
    onRun B A o (B w) = glue B A w (o (ell2Basis _ fun j : A ↦ w j)) := by
  rw [← onRun_glue, glue_basis, glueWord_self]

variable {B A} in
theorem ext_onRun {S T : 𝒟 →L[ℂ] 𝒟} (h : ∀ w ξ, S (glue B A w ξ) = T (glue B A w ξ)) : S = T :=
  wordBasis_ext (b := B) fun w ↦ by
    simpa [glueWord_self] using h w (ell2Basis _ fun j : A ↦ w j)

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

/-! ### Words 2. Block operators -/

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

/-! ### Words 3. Fibres. LOCAL COPY of part (a) of the shared definitions -/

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

/-! ### Words 5. The window operator -/

variable (A : Set (ZMod n))

/-- What a word shows on the run besides the basis letters: for every bin and label nothing, or an
offset. Missing and doubled labels are allowed. -/
abbrev Mask (N g : ℕ) := A → Fin N → Option (Fin g)

variable {A}

/-- The label occurs in the run. -/
def Present (c : Mask A N g) (l : Fin N) : Prop := ∃ j, (c j l).isSome

theorem not_present_iff {c : Mask A N g} {l : Fin N} : ¬ Present c l ↔ ∀ j, c j l = none := by
  simp [Present]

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
  ∀ l, (∀ j, c j l = none) → ∀ a : H →L[ℂ] H, Commute S (place l a)

open Classical in
/-- Replace `i₀` by the letter `e l` in the slots of the labels that are not in the run. -/
def refill (c : Mask A N g) (e : Fin N → I) : HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N :=
  placeAll fun l ↦ if Present c l then 1 else InnerProductSpace.rankOne ℂ (b (e l)) (b i₀)

theorem IsSlotLocal.commute_refill {c : Mask A N g}
    {S : HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N} (h : IsSlotLocal c S) (e : Fin N → I) :
    Commute S (refill b i₀ c e) := by
  refine commute_placeAll fun l ↦ ?_
  split_ifs with hl
  · rw [map_one]; exact Commute.one_right _
  · exact h l (not_present_iff.1 hl) _

open Classical in
theorem refill_ptmul (c : Mask A N g) (e f : Fin N → I) (hf : ∀ l, ¬ Present c l → f l = i₀) :
    refill b i₀ c e (ptmul (b ∘ f)) = ptmul (b ∘ fun l ↦ if Present c l then f l else e l) := by
  rw [refill, placeAll_ptmul]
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
    rw [h₁, map_zero, refill, placeAll_ptmul, ← norm_eq_zero, norm_ptmul]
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

theorem windowOp_star : star (windowOp b B i₀ T z) = windowOp b B i₀ (fun c ↦ star (T c)) (star z) := by
  let _ : Fintype (Mask A N g) := Fintype.ofFinite _
  rw [windowOp, ← onRun_star, blockOp_star, windowOp]
  congr 2
  funext c
  simp only [star_eq_adjoint, adjoint_comp, adjoint_adjoint]
  rfl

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

/-! ## 2. `window-lifts` -/

section windowLifts
variable {H 𝒟 J X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟] {N n g : ℕ} [NeZero n]

/-- **`window-lifts`.** Operators `P x a` for the good placements `x`, which act only on the slots of
the labels that `x` has in `A` and depend only on what `x` shows in `A`, come from one operator
supported on `A`. The design does not say `0 ≤ ν a`; without it the statement is false when there is
no good placement. `J` is nonempty because the window operator needs an auxiliary letter. -/
theorem window_lifts [Nonempty J] [Star X] (A : Set (ZMod n)) (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin N) g J) ℂ 𝒟) {ν : X → ℝ} (hν : ∀ a, 0 ≤ ν a)
    (good : Set (Fin N → ZMod n × Fin g))
    {P : (Fin N → ZMod n × Fin g) → X → (HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N)}
    (hnorm : ∀ x ∈ good, ∀ a, ‖P x a‖ ≤ ν a) (hstar : ∀ x ∈ good, ∀ a, star (P x a) = P x (star a))
    (hcomm : ∀ x ∈ good, ∀ a l, (x l).1 ∉ A → ∀ v : H →L[ℂ] H, Commute (P x a) (place l v))
    (hcongr : ∀ x ∈ good, ∀ x' ∈ good, placeMask A x = placeMask A x' → ∀ a, P x a = P x' a) :
    ∃ Λ : X → 𝒟 →L[ℂ] 𝒟, ∀ a, IsBinSupportedOn B A (Λ a) ∧ ‖Λ a‖ ≤ ν a ∧
      adjoint (Λ a) = Λ (star a) ∧ ∀ x ∈ good, Λ a ∘L (wordFibre b B x).toContinuousLinearMap =
        (wordFibre b B x).toContinuousLinearMap ∘L P x a := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty J›
  -- The placement `x̂` for a mask is chosen before the operator `a`.
  let T (a : X) (c : Mask A N g) : HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N :=
    if h : ∃ x ∈ good, placeMask A x = c then P h.choose a else 0
  have hT {x} (hx : x ∈ good) (a : X) : T a (placeMask A x) = P x a := by
    have h : ∃ x' ∈ good, placeMask A x' = placeMask A x := ⟨x, hx, rfl⟩
    simp only [T, dite_eq_left h]
    exact hcongr _ h.choose_spec.1 _ hx h.choose_spec.2 a
  refine ⟨fun a ↦ windowOp b B j₀ (T a) 0, fun a ↦ ⟨isBinSupportedOn_windowOp b B j₀, ?_, ?_, ?_⟩⟩
  · refine norm_windowOp_le b B j₀ (hν a) (fun c ↦ ?_) (by simpa using hν a)
    simp only [T]
    split_ifs with h
    · exact hnorm _ h.choose_spec.1 a
    · simpa using hν a
  · rw [← star_eq_adjoint, windowOp_star, star_zero]
    congr 1
    funext c
    simp only [T]
    split_ifs with h
    · exact hstar _ h.choose_spec.1 a
    · exact star_zero _
  · intro x hx
    refine ContinuousLinearMap.ext fun ξ ↦ ?_
    have h := windowOp_wordFibre (T := T a) (z := 0) b B j₀ x (fun l hl v ↦ by
      rw [hT hx]
      refine hcomm x hx a l (fun hlA ↦ ?_) v
      simpa [placeMask] using hl ⟨_, hlA⟩) ξ
    rw [hT hx] at h
    exact h

end windowLifts

end words

/-! ## 3. `run-collar`: geometry only -/

section collar

theorem circleTurnPoint_add_int (t : ℝ) (q : ℤ) :
    circleTurnPoint (t + q) = circleTurnPoint t := by
  simpa using circleTurnPoint_periodic.int_mul q t

/-- The arc of a run whose start is given by any integer lift (private in `CollarArithmetic`). -/
theorem coe_cellArc_intCast (M L : ℕ) [NeZero M] (i : ℤ) (hpos : 0 < L) (hL : L < M) :
    (cellArc M L (i : ZMod M) hpos hL : Set (OnePoint ℝ)) =
      circleTurnPoint '' Ioo ((i : ℝ) / M) (((i : ℝ) + L) / M) := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hv : (((i : ZMod M).val : ℕ) : ℝ) = (i : ℝ) - M * ((i / M : ℤ) : ℝ) := by
    have h : (((i : ZMod M).val : ℕ) : ℤ) = i - M * (i / M) := by
      rw [ZMod.val_intCast, Int.emod_def]
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) h
  have h₁ : (i : ℝ) / M = ((i : ZMod M).val : ℝ) / M + ((i / M : ℤ) : ℝ) := by
    rw [hv]; field_simp; ring
  have h₂ : ((i : ℝ) + L) / M =
      (((i : ZMod M).val + L : ℕ) : ℝ) / M + ((i / M : ℤ) : ℝ) := by
    rw [Nat.cast_add, hv]; field_simp; ring
  rw [h₁, h₂, ← image_add_const_Ioo, image_image]
  simp only [circleTurnPoint_add_int]
  rfl

/-- **`run-collar`**, uniform in the number `n` of bins. For all large `n` there is a run of bins
compactly inside `J` such that every turn off the arc of the run is at least `2 / n` turns away
from `I`. Labels on the first end of the run count as off the arc, which is harmless. -/
theorem run_collar {I J : ProperArc} (h : I.CompactlyInside J) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∃ (j : ZMod n) (r : ℕ) (hr : 0 < r) (hrn : r < n),
      (cellArc n r j hr hrn).CompactlyInside J ∧
        ∀ t : ℝ, circleTurnPoint t ∉ cellArc n r j hr hrn →
          Disjoint (I : Set (OnePoint ℝ)) (circleTurnPoint '' Ioo (t - 2 / n) (t + 2 / n)) := by
  -- Cut the circle off `J`.
  obtain ⟨p, hp⟩ := J.property.2.2
  obtain ⟨c, rfl⟩ := circleTurnPoint_surjective p
  have hcJ : circleTurnPoint c ∉ closure (J : Set (OnePoint ℝ)) := by
    rwa [interior_compl] at hp
  have hcI : circleTurnPoint c ∉ closure (I : Set (OnePoint ℝ)) := fun hc ↦
    hcJ (subset_closure (h hc))
  obtain ⟨a', b', hca', hab', hbc', hJ⟩ := J.turnArc_of_cut hcJ
  obtain ⟨a, b, hca, hab, hbc, hI⟩ := I.turnArc_of_cut hcI
  have hsub : circleTurnPoint '' Icc a b ⊆ circleTurnPoint '' Ioo a' b' := by
    rw [← closure_turnPoint_image_Ioo hab, ← hI, ← hJ]
    exact h
  have hin {t : ℝ} (ht : t ∈ Icc a b) : t ∈ Ioo a' b' := by
    obtain ⟨s, hs, he⟩ := hsub (mem_image_of_mem _ ht)
    rwa [← circleTurnPoint_injOn_Ico c ⟨by linarith [hs.1], by linarith [hs.2]⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ he]
  have ha : a' < a := (hin ⟨le_rfl, hab.le⟩).1
  have hb : b < b' := (hin ⟨hab.le, le_rfl⟩).2
  obtain ⟨N, hN⟩ := exists_nat_gt (3 / min (a - a') (b' - b))
  have hδ : 0 < min (a - a') (b' - b) := lt_min (by linarith) (by linarith)
  filter_upwards [eventually_ge_atTop (max 1 N)] with n hn _
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (le_max_left 1 N).trans hn
  have h3 : 3 / (n : ℝ) < min (a - a') (b' - b) := by
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast (le_max_right 1 N).trans hn
    rw [div_lt_iff₀ hδ] at hN
    rw [div_lt_iff₀ hn₀]
    nlinarith
  have h3a : 3 / (n : ℝ) < a - a' := h3.trans_le (min_le_left _ _)
  have h3b : 3 / (n : ℝ) < b' - b := h3.trans_le (min_le_right _ _)
  -- The run from two cells before `I` to two cells after it.
  set l : ℤ := ⌊(n : ℝ) * a⌋ - 2 with hl
  set u : ℤ := ⌈(n : ℝ) * b⌉ + 2 with hu
  have e3 : (3 : ℝ) / n = 3 * (1 / n) := by ring
  have e2 : (2 : ℝ) / n = 2 * (1 / n) := by ring
  have hl₁ : (l : ℝ) / n + 2 / n ≤ a := by
    rw [← add_div, div_le_iff₀ hn₀, hl]
    push_cast
    linarith [Int.floor_le ((n : ℝ) * a)]
  have hl₂ : a' < (l : ℝ) / n := by
    have : a - 3 / n < (l : ℝ) / n := by
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hn₀, hl]
      push_cast
      linarith [Int.lt_floor_add_one ((n : ℝ) * a)]
    linarith
  have hu₁ : b + 2 / n ≤ (u : ℝ) / n := by
    rw [← le_sub_iff_add_le, ← sub_div, le_div_iff₀ hn₀, hu]
    push_cast
    linarith [Int.le_ceil ((n : ℝ) * b)]
  have hu₂ : (u : ℝ) / n < b' := by
    have : (u : ℝ) / n < b + 3 / n := by
      rw [← sub_lt_iff_lt_add, ← sub_div, div_lt_iff₀ hn₀, hu]
      push_cast
      linarith [Int.ceil_lt_add_one ((n : ℝ) * b)]
    linarith
  have h2 : 0 < 2 / (n : ℝ) := by positivity
  have hlu : l < u := by
    have : (l : ℝ) / n < (u : ℝ) / n := by linarith
    exact_mod_cast (div_lt_div_iff_of_pos_right hn₀).1 this
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = u - l := ⟨(u - l).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hr' : (l : ℝ) + r = u := by
    have : (r : ℝ) = u - l := by exact_mod_cast congrArg (Int.cast : ℤ → ℝ) hr
    linarith
  have hrn : r < n := by
    have h₁ : ((u : ℝ) - l) / n < 1 := by rw [sub_div]; linarith
    rw [div_lt_one hn₀] at h₁
    have : (r : ℝ) < n := by linarith
    exact_mod_cast this
  have hrun := coe_cellArc_intCast n r l (by omega) hrn
  rw [hr'] at hrun
  have hlu' : (l : ℝ) / n < (u : ℝ) / n := by linarith
  refine ⟨(l : ZMod n), r, by omega, hrn, ?_, fun t ht ↦ ?_⟩
  · rw [ProperArc.CompactlyInside, hrun, closure_turnPoint_image_Ioo hlu', hJ]
    exact image_mono fun s hs ↦ ⟨hl₂.trans_le hs.1, hs.2.trans_lt hu₂⟩
  · -- Move `t` to the turn that ends with the run.
    obtain ⟨t', ht', he⟩ := circleTurnPoint_periodic.exists_mem_Ico one_pos t ((u : ℝ) / n - 1)
    obtain ⟨m, rfl⟩ := exists_int_of_circleTurnPoint_eq he
    have htl : t' ≤ (l : ℝ) / n := by
      by_contra! hlt
      refine ht ?_
      change circleTurnPoint (t' + m) ∈ (cellArc n r (l : ZMod n) _ hrn : Set (OnePoint ℝ))
      rw [hrun, he]
      exact ⟨t', ⟨hlt, by linarith [ht'.2]⟩, rfl⟩
    rw [hI, disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', hss⟩
    obtain ⟨m', rfl⟩ := exists_int_of_circleTurnPoint_eq hss
    have h₁ : ((m' : ℝ)) < m + 0 + 1 := by linarith [hs'.1, hs'.2, hs.1, hs.2, ht'.1, ht'.2]
    have h₂ : (m : ℝ) - 1 < m' := by linarith [hs'.1, hs'.2, hs.1, hs.2, ht'.1, ht'.2]
    have h₁' : m' < m + 1 := by exact_mod_cast (by linarith : (m' : ℝ) < m + 1)
    have h₂' : m - 1 < m' := by exact_mod_cast h₂
    obtain rfl : m' = m := by omega
    linarith [hs'.1, hs'.2, hs.1, hs.2, ht'.1, ht'.2]

/-- The form of the design, along a sequence of rings. -/
theorem run_collar_seq {I J : ProperArc} (h : I.CompactlyInside J) {n : ℕ → ℕ}
    [∀ k, NeZero (n k)] (hn : Tendsto n atTop atTop) :
    ∀ᶠ k in atTop, ∃ (j : ZMod (n k)) (r : ℕ) (hr : 0 < r) (hrn : r < n k),
      (cellArc (n k) r j hr hrn).CompactlyInside J ∧
        ∀ t : ℝ, circleTurnPoint t ∉ cellArc (n k) r j hr hrn →
          Disjoint (I : Set (OnePoint ℝ))
            (circleTurnPoint '' Ioo (t - 2 / n k) (t + 2 / n k)) :=
  (hn.eventually (run_collar h)).mono fun _ hk ↦ hk

/-- A point lies in one half-open bin only. -/
theorem cellBin_eq {n : ℕ} [NeZero n] {i i' : ZMod n} {p : OnePoint ℝ} (h : p ∈ cellBin n i)
    (h' : p ∈ cellBin n i') : i = i' := by
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hsub {i : ZMod n} {s : ℝ} (hs : s ∈ Ico ((i.val : ℝ) / n) (((i.val + 1 : ℕ) : ℝ) / n)) :
      s ∈ Ico (0 : ℝ) (0 + 1) := by
    refine ⟨le_trans (by positivity) hs.1, hs.2.trans_le ?_⟩
    rw [zero_add, div_le_one hn₀]
    exact_mod_cast i.val_lt
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨s', hs', he⟩ := h'
  obtain rfl := circleTurnPoint_injOn_Ico 0 (hsub hs') (hsub hs) he
  have h₁ := (div_le_iff₀ hn₀).1 hs.1
  have h₂ := (lt_div_iff₀ hn₀).1 hs.2
  have h₃ := (div_le_iff₀ hn₀).1 hs'.1
  have h₄ := (lt_div_iff₀ hn₀).1 hs'.2
  have a₁ : i.val < i'.val + 1 := by exact_mod_cast h₁.trans_lt h₄
  have a₂ : i'.val < i.val + 1 := by exact_mod_cast h₃.trans_lt h₂
  exact ZMod.val_injective n (by omega)

/-- A turn over a point of a bin that is not in the run is off the arc of the run. -/
theorem circleTurnPoint_notMem_cellArc {n r : ℕ} [NeZero n] {j i : ZMod n} (hr : 0 < r)
    (hrn : r < n) {t : ℝ} (ht : circleTurnPoint t ∈ cellBin n i) (hi : i ∉ cyclicArc n r j) :
    circleTurnPoint t ∉ cellArc n r j hr hrn := by
  intro h
  change _ ∈ (cellArc n r j hr hrn : Set (OnePoint ℝ)) at h
  rw [coe_cellArc_eq_interior] at h
  obtain ⟨i', hi', h'⟩ := mem_iUnion₂.1 (interior_subset h)
  exact hi (cellBin_eq ht h' ▸ hi')

/-- Two reals with the same class differ by an integer. -/
theorem exists_int_of_coe_eq {s t : ℝ} (h : (s : UnitAddCircle) = t) : ∃ z : ℤ, s = t + z := by
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1
    (show ((s - t : ℝ) : UnitAddCircle) = 0 by rw [AddCircle.coe_sub, h, sub_self])
  exact ⟨z, by rw [zsmul_eq_mul, mul_one] at hz; linarith⟩

end collar

/-! ## 4. `pasted-locality.agree`, proved -/

section near
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {n : ℕ} [NeZero n] {x r x' r' : Fin n → ℝ} {W W' : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H} {A : CircleNet H}

theorem image_circleTurnPoint_Ioo_add_int (a b : ℝ) (z : ℤ) :
    circleTurnPoint '' Ioo (a + z) (b + z) = circleTurnPoint '' Ioo a b := by
  rw [← image_add_const_Ioo, image_image]
  simp only [circleTurnPoint_add_int]

/-- **`pasted-locality.agree`.** Consumed from the tranche vacuum, proved here to be sure of it. It needs
`2 ≤ n` and that both families of cuts are circle cuts. The unitaries are compared at `i` only. -/
theorem CircleNet.IsPasted.eqOn_of_near' (hA : A.IsStronglyAdditive) (hn : 2 ≤ n)
    (hx : IsCircleCuts x r) (hx' : IsCircleCuts x' r')
    {π π' : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (h : A.IsPasted x r W π) (h' : A.IsPasted x' r' W' π') (I : ProperArc)
    (hloc : ∀ i, ¬ Disjoint (I : Set (OnePoint ℝ))
        (circleTurnPoint '' Ioo (x i - r i) (nextCut x i + r (i + 1))) →
      ((x' i : UnitAddCircle) = x i ∧ r' i = r i ∧ W' i = W i) ∧
        (x' (i + 1) : UnitAddCircle) = x (i + 1) ∧ r' (i + 1) = r (i + 1)) :
    EqOn (π I) (π' I) (A.algebras I) := by
  have hne (i : Fin n) : i - 1 ≠ i := fun he ↦ by
    have h₁ : (1 : Fin n) = 0 := by simpa using sub_eq_self.1 he
    have := congrArg Fin.val h₁
    rw [Fin.val_zero, Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega)] at this
    omega
  have hF : (range (fun i ↦ circleTurnPoint (x i - r i)) ∪
      range (fun i ↦ circleTurnPoint (x i + r i))).Finite := (finite_range _).union (finite_range _)
  refine hA.eqOn_of_finite I hF (h.family.rep I (mem_univ _)) (h'.family.rep I (mem_univ _))
    fun I' hI' hd a ha ↦ ?_
  rw [← h.family.compatible I' (mem_univ _) I (mem_univ _) hI' a ha,
    ← h'.family.compatible I' (mem_univ _) I (mem_univ _) hI' a ha]
  obtain ⟨p, hp⟩ := I'.isConnected.nonempty
  obtain ⟨i, hi | hi⟩ := hx.exists_core_or_middle (I := I')
    (fun i hi ↦ disjoint_left.1 hd hi (Or.inl ⟨i, rfl⟩))
    (fun i hi ↦ disjoint_left.1 hd hi (Or.inr ⟨i, rfl⟩))
  · obtain ⟨⟨e₁, e₂, -⟩, e₄, e₅⟩ := hloc i fun hdis ↦ disjoint_left.1 hdis (hI' hp)
      (image_mono (Ioo_subset_Ioo (by linarith [hx.pos i]) (by linarith [hx.pos (i + 1)])) (hi hp))
    obtain ⟨z, hz⟩ := exists_int_of_coe_eq e₁
    have hnext (y : Fin n → ℝ) : (nextCut y i : UnitAddCircle) = y (i + 1) := by
      rcases nextCut_eq_or y i with e | e <;> rw [e]
      rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
    obtain ⟨z', hz'⟩ := exists_int_of_coe_eq
      (((hnext x').trans e₄).trans (hnext x).symm)
    -- Both cells are shorter than a turn, so the two integers agree.
    have hzz : z' = z := by
      have g₁ := hx.gap i
      have g₂ := hx'.gap i
      have g₃ := hx.core_le_turn i
      have g₄ := hx'.core_le_turn i
      have g₅ := hx.zero_le i
      have g₆ := hx'.zero_le i
      have g₇ := hx.pos i
      rw [e₂, e₅] at g₂
      rw [e₅] at g₄
      rw [e₂] at g₆
      have a₁ : (z' : ℝ) < z + 1 := by linarith
      have a₂ : (z : ℝ) < z' + 1 := by linarith
      have b₁ : z' < z + 1 := by exact_mod_cast a₁
      have b₂ : z < z' + 1 := by exact_mod_cast a₂
      omega
    subst hzz
    rw [h.core i I' hi a ha, h'.core i I' ?_ a ha]
    rw [hz, hz', e₂, e₅, add_right_comm, add_sub_right_comm, image_circleTurnPoint_Ioo_add_int]
    exact hi
  · obtain ⟨⟨e₁, e₂, e₃⟩, -⟩ := hloc i fun hdis ↦ disjoint_left.1 hdis (hI' hp)
      (image_mono (Ioo_subset_Ioo le_rfl (by linarith [hx.gap i, hx.pos (i + 1)])) (hi hp))
    obtain ⟨z, hz⟩ := exists_int_of_coe_eq e₁
    rw [h.middle i (hne i) I' hi a ha, h'.middle i (hne i) I' ?_ a ha, e₃]
    rw [hz, e₂, add_right_comm, add_sub_right_comm, image_circleTurnPoint_Ioo_add_int]
    exact hi

/-- `pasted-locality.agree` in the form of its interface. -/
theorem CircleNet.IsPasted.eqOn_of_near (hA : A.IsStronglyAdditive) (hn : 2 ≤ n)
    (hx : IsCircleCuts x r) (hx' : IsCircleCuts x' r')
    {π π' : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (h : A.IsPasted x r W π) (h' : A.IsPasted x' r' W' π') (I : ProperArc)
    (hI : ∀ i, ((I : Set (OnePoint ℝ)) ∩
        circleTurnPoint '' Ioo (x i - r i) (nextCut x i + r (i + 1))).Nonempty →
      ((x' i : UnitAddCircle) = x i ∧ r' i = r i ∧ W' i = W i) ∧
        (x' (i + 1) : UnitAddCircle) = x (i + 1) ∧ r' (i + 1) = r (i + 1) ∧ W' (i + 1) = W (i + 1)) :
    EqOn (π' I) (π I) (A.algebras I) :=
  (h.eqOn_of_near' hA hn hx hx' h' I fun i hi ↦
    let ⟨h₁, h₂, h₃, _⟩ := hI i (not_disjoint_iff_nonempty_inter.1 hi)
    ⟨h₁, h₂, h₃⟩).symm

end near

/-! ## 5. LOCAL COPY: the moving vacuum and the code

Verbatim from `modules/cyclic-vector-code-exists/Contract.lean`. -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

noncomputable def gridPoint {n g : ℕ} [NeZero n] (p : ZMod n × Fin g) : UnitAddCircle :=
  ZMod.toAddCircle p.1 + ((p.2.val / (n * g) : ℝ) : UnitAddCircle)

noncomputable def CircleNet.IsRotationCovariant.onCircle {A : CircleNet H}
    {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R) :
    UnitAddCircle → unitary (H →L[ℂ] H) :=
  Periodic.lift (f := R) (c := 1) fun x ↦ by rw [hR.map_add, hR.map_one, mul_one]

noncomputable abbrev unitaryIsometry (U : unitary (K →L[ℂ] K)) : K →ₗᵢ[ℂ] K :=
  (Unitary.linearIsometryEquiv U).toLinearIsometry

structure MovingVacuumData (A : CircleNet H) (R : ℝ → unitary (H →L[ℂ] H)) where
  rotation : A.IsRotationCovariant R
  m : ℕ
  [neZero : NeZero m]
  even : Even m
  ξ : Fin m → ℝ
  r : Fin m → ℝ
  ξ_zero : ξ 0 = 0
  isCircleCuts : IsCircleCuts ξ r
  q : ℕ
  q_pos : 0 < q
  le_gap : ∀ i, 1 / q ≤ nextCut ξ i - ξ i
  gap_lt : ∀ i, nextCut ξ i - ξ i < 1 / 16
  r_le : ∀ i, r i ≤ 1 / 32
  jitter_add_radius_le : ∀ i, cutJitter q 0 + cutRadius q 0 ≤ r i
  V : Fin m → H ≃ₗᵢ[ℂ] H ⊗̂ H
  isTransition_V : ∀ i, A.IsTwoCopyTransition (ξ i) (r i) (isCircleCuts.pos i)
    (isCircleCuts.small i) (V i)
  J : H →ₗᵢ[ℂ] HilbertTensorPow H m
  isVacuumIntertwiner_J : ∃ π, A.IsPasted ξ r V π ∧
    A.IsVacuumIntertwiner π J.toContinuousLinearMap
  W : ℕ → UnitAddCircle → (H ≃ₗᵢ[ℂ] H ⊗̂ H)
  isTransition_W : ∀ k (x : ℝ) (h₀ : 0 < cutRadius q k) (h₁ : cutRadius q k < 1 / 8),
    A.IsTwoCopyTransition x (cutRadius q k) h₀ h₁ (W k x)
  covariant_W : ∀ k x (u : ℝ) η, W k (x + u) ((R u : H →L[ℂ] H) η) =
    HilbertTensor.map (R u : H →L[ℂ] H) (R u : H →L[ℂ] H) (W k x η)
  S : UnitAddCircle → (H ≃ₗᵢ[ℂ] H ⊗̂ H)
  absorb : ∀ x : ℝ, ∀ a ∈ A.algebras (.ofTurnIoo (x - 1 / 8) (x + 1 / 8) (by linarith)
    (by linarith)), (S x).conjStarAlgEquiv a = HilbertTensor.map a 1
  covariant_S : ∀ x (u : ℝ) η, S (x + u) ((R u : H →L[ℂ] H) η) =
    HilbertTensor.map (R u : H →L[ℂ] H) (R u : H →L[ℂ] H) (S x η)

attribute [instance] MovingVacuumData.neZero

noncomputable def MovingVacuumData.movingVacuum {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}
    (D : MovingVacuumData A R) : ∀ k, (Fin (cutCount D.m k) → UnitAddCircle) →
    (H →ₗᵢ[ℂ] HilbertTensorPow H (cutCount D.m k))
  | 0, x => (unitaryIsometry ⟨HilbertTensorPow.map D.m (D.rotation.onCircle (x (0 : Fin D.m)) : H →L[ℂ] H),
      map_mem_unitary (D.rotation.onCircle (x (0 : Fin D.m))).2⟩).comp
      ((unitaryIsometry (moveGates D.V fun i ↦ D.W 0 (x i - x (0 : Fin D.m)))).comp
        (D.J.comp (unitaryIsometry (D.rotation.onCircle (-x (0 : Fin D.m))))))
  | k + 1, z => (unitaryIsometry (insertGates (fun i ↦ D.S (z (oddLabel i)))
      fun i ↦ D.W (k + 1) (z (oddLabel i)))).comp
      ((fillSlots evenLabel A.vacuum A.vacuum_norm).comp
        ((unitaryIsometry (moveGates (fun i ↦ D.W k (z (evenLabel i)))
          fun i ↦ D.W (k + 1) (z (evenLabel i)))).comp (D.movingVacuum k (z ∘ evenLabel))))

section code
variable {𝒟 : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟]
  {J : Type*} {N n g : ℕ} [NeZero n]

noncomputable def movingFibre (r : UnitAddCircle → unitary (H →L[ℂ] H)) (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin N) g J) ℂ 𝒟) (x : Fin N → ZMod n × Fin g) :
    HilbertTensorPow H N →L[ℂ] 𝒟 :=
  (wordFibre b B x).toContinuousLinearMap ∘L placeAll fun l ↦ (r (-gridPoint (x l))).val

noncomputable def MovingVacuumData.cutCode {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}
    (D : MovingVacuumData A R) (k : ℕ) (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟) : H →L[ℂ] 𝒟 :=
  ∑ x : Fin (cutCount D.m k) → ZMod n × Fin g,
    (((√(n * g) ^ cutCount D.m k)⁻¹ *
        cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i)) : ℝ) : ℂ) •
      (movingFibre D.rotation.onCircle b B x ∘L
        (D.movingVacuum k fun i ↦ gridPoint (x i)).toContinuousLinearMap)

end code

/-! ## 6. Products of unitaries in all slots -/

section placeAll
variable {N : ℕ}

theorem placeAll_one : placeAll (fun _ : Fin N ↦ (1 : H →L[ℂ] H)) = 1 :=
  ext_ptmul fun w ↦ by simp

theorem placeAll_val_mem (u : Fin N → unitary (H →L[ℂ] H)) :
    (placeAll fun l ↦ (u l).val) ∈ unitary (HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N) :=
  placeAll_mem_unitary fun l ↦ (u l).2

/-- Conjugation by a product of unitaries keeps the commutation with all operators in one slot. -/
theorem commute_conj_placeAll {T : HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N}
    (u : Fin N → unitary (H →L[ℂ] H)) {l : Fin N} (h : ∀ v : H →L[ℂ] H, Commute T (place l v))
    (v : H →L[ℂ] H) :
    Commute ((placeAll fun l ↦ (u l).val) * T * star (placeAll fun l ↦ (u l).val)) (place l v) := by
  have hv : place l v = (placeAll fun l ↦ (u l).val) * place l (star (u l).val * v * (u l).val) *
      star (placeAll fun l ↦ (u l).val) := by
    have e : (u l).val * star (u l).val = 1 := Unitary.mul_star_self_of_mem (u l).2
    rw [placeAll_mul_place_mul_star (fun l ↦ (u l).2)]
    congr 1
    rw [← mul_assoc, ← mul_assoc, e, one_mul, mul_assoc, e, mul_one]
  rw [hv]
  exact (h _).map (Unitary.conjStarAlgAut ℂ _ ⟨_, placeAll_val_mem u⟩)

/-- Products of unitaries that differ only in slots that commute with `T` conjugate `T` to the same
operator. -/
theorem conj_placeAll_congr {T : HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N}
    (u u' : Fin N → unitary (H →L[ℂ] H))
    (h : ∀ l, u l ≠ u' l → ∀ v : H →L[ℂ] H, Commute T (place l v)) :
    (placeAll fun l ↦ (u l).val) * T * star (placeAll fun l ↦ (u l).val) =
      (placeAll fun l ↦ (u' l).val) * T * star (placeAll fun l ↦ (u' l).val) := by
  set U := placeAll fun l ↦ (u l).val
  set U' := placeAll fun l ↦ (u' l).val
  let Z := placeAll fun l ↦ (star (u' l) * u l).val
  have hZ : Commute T Z := commute_placeAll fun l ↦ by
    by_cases hl : u l = u' l
    · simp only [hl, Unitary.star_mul_self, OneMemClass.coe_one, _root_.map_one]
      exact Commute.one_right T
    · exact h l hl _
  have hU : U = U' * Z := by
    simp only [U, U', Z, ← placeAll_mul]
    congr 1
    funext l
    exact congrArg Subtype.val (show u l = u' l * (star (u' l) * u l) by
      rw [← mul_assoc, Unitary.mul_star_self, one_mul])
  have hZZ : Z * star Z = 1 :=
    Unitary.mul_star_self_of_mem (placeAll_val_mem fun l ↦ star (u' l) * u l)
  rw [hU, star_mul, mul_assoc U', ← hZ.eq]
  calc U' * (T * Z) * (star Z * star U') = U' * T * (Z * star Z) * star U' := by
        simp only [mul_assoc]
    _ = U' * T * star U' := by rw [hZZ, mul_one]

end placeAll

/-! ## 7. CONSUMED from the tranche vacuum -/

namespace MovingVacuumData
variable {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)} (D : MovingVacuumData A R)

/-- CONSUMED, `moving-vacuum.lifts`, in the form of the interface. Not proved. It is used for
`x' = x` only, and only the existence of the lifts and the bounds on the gaps are used. -/
theorem exists_lift (k : ℕ) {x x' : Fin (cutCount D.m k) → UnitAddCircle}
    (hx : cutLaw D.ξ (cutJitter D.q) k x ≠ 0) (hxx' : ∀ i, ‖x' i - x i‖ ≤ cutRadius D.q (k + 1))
    (s : ℝ) (hs : (s : UnitAddCircle) = x 0) :
    ∃ y y' : Fin (cutCount D.m k) → ℝ, (∀ i, (y i : UnitAddCircle) = x i) ∧
      (∀ i, (y' i : UnitAddCircle) = x' i) ∧ y 0 = s ∧
      (∀ i, |y' i - y i| ≤ cutRadius D.q (k + 1)) ∧
      IsCircleCuts y (fun _ ↦ cutRadius D.q k) ∧ IsCircleCuts y' (fun _ ↦ cutRadius D.q (k + 1)) ∧
      ∀ i, 3 / (4 * D.q) < 2 ^ k * (nextCut y i - y i) ∧ 2 ^ k * (nextCut y i - y i) < 5 / 64 :=
  sorry

/-- CONSUMED, `moving-vacuum.intertwines`, in the form of the interface. Not proved. It is used for
one lift `y` of each `x` and one `π`. -/
theorem isVacuumIntertwiner (hA : A.IsStronglyAdditive) (k : ℕ)
    {x : Fin (cutCount D.m k) → UnitAddCircle}
    (hx : cutLaw D.ξ (cutJitter D.q) k x ≠ 0) {y : Fin (cutCount D.m k) → ℝ}
    (hy : ∀ i, (y i : UnitAddCircle) = x i) (hc : IsCircleCuts y fun _ ↦ cutRadius D.q k) :
    (∃ π, A.IsPasted y (fun _ ↦ cutRadius D.q k) (fun i ↦ D.W k (x i)) π) ∧
      ∀ π, A.IsPasted y (fun _ ↦ cutRadius D.q k) (fun i ↦ D.W k (x i)) π →
        A.IsVacuumIntertwiner π (D.movingVacuum k x).toContinuousLinearMap := sorry

end MovingVacuumData

/-! ## 8. `cut-code-lifts` -/

/-- A turn over the grid point of a place lies in the bin of the place. This covers the lifts around
label `0` and around the point `∞` at half a turn, since any real lift is allowed. -/
theorem circleTurnPoint_mem_cellBin {n g : ℕ} [NeZero n] {p : ZMod n × Fin g} {t : ℝ}
    (ht : (t : UnitAddCircle) = gridPoint p) : circleTurnPoint t ∈ cellBin n p.1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hg : (0 : ℝ) < g := by exact_mod_cast p.2.pos
  rw [gridPoint, ZMod.toAddCircle_apply, ← AddCircle.coe_add] at ht
  obtain ⟨z, rfl⟩ := exists_int_of_coe_eq ht
  rw [circleTurnPoint_add_int]
  have h₁ : (p.2.val : ℝ) / (n * g) < 1 / n := by
    rw [div_lt_div_iff₀ (by positivity) hn, one_mul, mul_comm (n : ℝ)]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast p.2.isLt) hn
  refine mem_image_of_mem _ ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  push_cast
  rw [add_div]
  linarith

namespace MovingVacuumData
variable {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)} (D : MovingVacuumData A R)

/-- For a configuration that the law allows: real lifts, a pasted representation with the moving
vacuum, and the size of the enlarged cells. Both cuts of a cell are within `2 / n` turns of every
point of the enlarged cell. -/
theorem exists_representation (hA : A.IsStronglyAdditive) (k : ℕ)
    {x : Fin (cutCount D.m k) → UnitAddCircle} (hx : cutLaw D.ξ (cutJitter D.q) k x ≠ 0) :
    ∃ (y : Fin (cutCount D.m k) → ℝ) (π : ProperArc → (H →L[ℂ] H) →
        (HilbertTensorPow H (cutCount D.m k) →L[ℂ] HilbertTensorPow H (cutCount D.m k))),
      (∀ i, (y i : UnitAddCircle) = x i) ∧ IsCircleCuts y (fun _ ↦ cutRadius D.q k) ∧
      A.IsPasted y (fun _ ↦ cutRadius D.q k) (fun i ↦ D.W k (x i)) π ∧
      A.IsVacuumIntertwiner π (D.movingVacuum k x).toContinuousLinearMap ∧
      ∀ i, ∀ t ∈ ({y i, nextCut y i} : Set ℝ),
        Ioo (y i - cutRadius D.q k) (nextCut y i + cutRadius D.q k) ⊆
          Ioo (t - 2 / (8 * 2 ^ k : ℕ)) (t + 2 / (8 * 2 ^ k : ℕ)) := by
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (x 0)
  obtain ⟨y, -, hy, -, -, -, hcuts, -, hgap⟩ := D.exists_lift k hx (x' := x) (fun i ↦ by
    rw [sub_self, norm_zero, cutRadius]; positivity) s hs
  have hq : (1 : ℝ) ≤ D.q := by exact_mod_cast D.q_pos
  have hp : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  -- In units of `2⁻ᵏ`, the radius is `w / 16` with `w = 1 / q ≤ 1`.
  set u : ℝ := (2 ^ k)⁻¹ with hu
  set w : ℝ := (D.q : ℝ)⁻¹ * u with hw
  have hu₀ : 0 < u := by positivity
  have hu₁ : u ≤ 1 := inv_le_one_of_one_le₀ hp
  have hw₀ : 0 < w := by positivity
  have hwu : w ≤ u := mul_le_of_le_one_left hu₀.le (inv_le_one_of_one_le₀ hq)
  have hρ : cutRadius D.q k = w / 16 := by
    rw [cutRadius, hw, hu]; field_simp
  have hn : 2 / ((8 * 2 ^ k : ℕ) : ℝ) = u / 4 := by
    push_cast; rw [hu]; field_simp; norm_num
  have hgap' (i) : 3 / 4 * w < nextCut y i - y i ∧ nextCut y i - y i < 5 / 64 * u := by
    obtain ⟨h₁, h₂⟩ := hgap i
    have hpu : u * 2 ^ k = 1 := inv_mul_cancel₀ (by positivity)
    have e : nextCut y i - y i = u * (2 ^ k * (nextCut y i - y i)) := by
      rw [← mul_assoc, hpu, one_mul]
    have e' : 3 / 4 * w = u * (3 / (4 * D.q)) := by rw [hw]; field_simp
    refine ⟨?_, ?_⟩
    · rw [e, e']; exact mul_lt_mul_of_pos_left h₁ hu₀
    · rw [e, mul_comm (5 / 64 : ℝ)]; exact mul_lt_mul_of_pos_left h₂ hu₀
  obtain ⟨⟨π, hπ⟩, hJ⟩ := D.isVacuumIntertwiner hA k hx hy hcuts
  refine ⟨y, π, hy, hcuts, hπ, hJ π hπ, fun i t ht ↦ ?_⟩
  rw [hρ, hn]
  rcases ht with rfl | rfl <;>
    exact Ioo_subset_Ioo (by linarith [(hgap' i).1, (hgap' i).2])
      (by linarith [(hgap' i).1, (hgap' i).2])

/-- **`cut-code-lifts`.** The threshold `k₀` and the run depend on the arcs only. No condition on the
number `g` of places in a bin. -/
theorem exists_cutCode_lifts (hA : A.IsStronglyAdditive) {I K : ProperArc}
    (h : I.CompactlyInside K) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ {n : ℕ} [NeZero n], n = 8 * 2 ^ k →
      ∃ (j : ZMod n) (r : ℕ) (hr : 0 < r) (hrn : r < n),
        (cellArc n r j hr hrn).CompactlyInside K ∧
        ∀ {g : ℕ} {J 𝒟 : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟]
          (b : HilbertBasis J ℂ H)
          (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟),
        ∃ Λ : A.algebras I → 𝒟 →L[ℂ] 𝒟, ∀ a,
          IsBinSupportedOn B (cyclicArc n r j : Set (ZMod n)) (Λ a) ∧
          ‖Λ a‖ ≤ ‖(a : H →L[ℂ] H)‖ ∧ (Λ a)† = Λ (star a) ∧
          ∀ x : Fin (cutCount D.m k) → ZMod n × Fin g,
            cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i)) ≠ 0 →
              Λ a ∘L (movingFibre D.rotation.onCircle b B x ∘L
                (D.movingVacuum k fun i ↦ gridPoint (x i)).toContinuousLinearMap) =
              (movingFibre D.rotation.onCircle b B x ∘L
                (D.movingVacuum k fun i ↦ gridPoint (x i)).toContinuousLinearMap) ∘L
                  (a : H →L[ℂ] H) := by
  have hlim : Tendsto (fun k : ℕ ↦ 8 * 2 ^ k) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop' (by norm_num)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hlim.eventually (run_collar h))
  refine ⟨k₀, fun k hk n _ hnk ↦ ?_⟩
  subst hnk
  obtain ⟨j, r, hr, hrn, hrun, hfar⟩ := hk₀ k hk
  refine ⟨j, r, hr, hrn, hrun, fun {g J 𝒟} _ _ _ b B ↦ ?_⟩
  -- The space is not zero, so there is a basis letter.
  have hJ : Nonempty J := by
    by_contra hJ
    rw [not_nonempty_iff] at hJ
    have hΩ : A.vacuum = 0 := (b.hasSum_repr A.vacuum).unique hasSum_empty
    simpa [hΩ] using A.vacuum_norm
  have hN : 2 ≤ cutCount D.m k := by
    have hm : 2 ≤ D.m := Nat.le_of_dvd (NeZero.pos _) D.even.two_dvd
    rw [cutCount_eq]
    exact hm.trans (Nat.le_mul_of_pos_left _ (by positivity))
  choose! y π hy hcuts hπ hvac hcell using fun (x : Fin (cutCount D.m k) → UnitAddCircle)
    (hx : cutLaw D.ξ (cutJitter D.q) k x ≠ 0) ↦ D.exists_representation hA k hx
  let G (x : Fin (cutCount D.m k) → ZMod (8 * 2 ^ k) × Fin g) :
    Fin (cutCount D.m k) → UnitAddCircle := fun i ↦ gridPoint (x i)
  let good : Set (Fin (cutCount D.m k) → ZMod (8 * 2 ^ k) × Fin g) :=
    {x | cutLaw D.ξ (cutJitter D.q) k (G x) ≠ 0}
  let S : Set (ZMod (8 * 2 ^ k)) := cyclicArc (8 * 2 ^ k) r j
  let u (x : Fin (cutCount D.m k) → ZMod (8 * 2 ^ k) × Fin g) (l : Fin (cutCount D.m k)) :
    unitary (H →L[ℂ] H) := D.rotation.onCircle (-gridPoint (x l))
  let U (x : Fin (cutCount D.m k) → ZMod (8 * 2 ^ k) × Fin g) := placeAll fun l ↦ (u x l).val
  have hU (x) : star (U x) * U x = 1 := Unitary.star_mul_self_of_mem (placeAll_val_mem (u x))
  -- If `I` meets the enlarged cell of `i`, then the places of `i` and `i + 1` are in the run.
  have hmeet {x : Fin (cutCount D.m k) → ZMod (8 * 2 ^ k) × Fin g} (hx : x ∈ good) {i : Fin (cutCount D.m k)} (hi : ¬ Disjoint (I : Set (OnePoint ℝ)) (circleTurnPoint ''
      Ioo (y (G x) i - cutRadius D.q k) (nextCut (y (G x)) i + cutRadius D.q k))) :
      (x i).1 ∈ S ∧ (x (i + 1)).1 ∈ S := by
    have key {l : Fin (cutCount D.m k)} {t : ℝ} (ht : t ∈ ({y (G x) i, nextCut (y (G x)) i} : Set ℝ))
        (hl : (t : UnitAddCircle) = gridPoint (x l)) : (x l).1 ∈ S := by
      by_contra hS
      exact hi ((hfar t (circleTurnPoint_notMem_cellArc hr hrn (circleTurnPoint_mem_cellBin hl)
        fun hc ↦ hS (Finset.mem_coe.2 hc))).mono_right (image_mono (hcell (G x) hx i t ht)))
    refine ⟨key (Or.inl rfl) (hy (G x) hx i), key (Or.inr rfl) ?_⟩
    rcases nextCut_eq_or (y (G x)) i with e | e <;> rw [e]
    · exact hy (G x) hx (i + 1)
    · rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
      exact hy (G x) hx (i + 1)
  -- Slots of labels outside the run commute with the representation.
  have hout {x : Fin (cutCount D.m k) → ZMod (8 * 2 ^ k) × Fin g} (hx : x ∈ good) {l : Fin (cutCount D.m k)} (hl : (x l).1 ∉ S) {a : H →L[ℂ] H} (ha : a ∈ A.algebras I)
      (v : H →L[ℂ] H) : Commute (π (G x) I a) (place l v) := by
    refine (hπ (G x) hx).commute_place hA (hcuts (G x) hx) l I ?_ a ha v
    by_contra hd
    exact hl (hmeet hx hd).1
  -- Two configurations with the same places in the run have the same representation on `I`.
  have hmask {x x' : Fin (cutCount D.m k) → ZMod (8 * 2 ^ k) × Fin g} (hm : placeMask S x = placeMask S x') {l : Fin (cutCount D.m k)} (hl : (x l).1 ∈ S) : x' l = x l := by
    have := congrFun (congrFun hm ⟨_, hl⟩) l
    simp only [placeMask, ite_true] at this
    split_ifs at this with h₁
    exact Prod.ext h₁ (Option.some_injective _ this).symm
  have hsame {x x' : Fin (cutCount D.m k) → ZMod (8 * 2 ^ k) × Fin g} (hx : x ∈ good) (hx' : x' ∈ good) (hm : placeMask S x = placeMask S x')
      {a : H →L[ℂ] H} (ha : a ∈ A.algebras I) : π (G x) I a = π (G x') I a := by
    refine ((hπ (G x) hx).eqOn_of_near hA hN (hcuts (G x) hx) (hcuts (G x') hx') (hπ (G x') hx') I
      (fun i hi ↦ ?_) ha).symm
    obtain ⟨h₁, h₂⟩ := hmeet hx (not_disjoint_iff_nonempty_inter.2 hi)
    have e₁ : G x' i = G x i := congrArg gridPoint (hmask hm h₁)
    have e₂ : G x' (i + 1) = G x (i + 1) := congrArg gridPoint (hmask hm h₂)
    refine ⟨⟨?_, rfl, congrArg (D.W k) e₁⟩, ?_, rfl, congrArg (D.W k) e₂⟩
    · rw [hy (G x') hx', hy (G x) hx, e₁]
    · rw [hy (G x') hx', hy (G x) hx, e₂]
  -- The four hypotheses of `window_lifts` for the conjugated representations.
  let P (x : Fin (cutCount D.m k) → ZMod (8 * 2 ^ k) × Fin g) (a : A.algebras I) :=
    U x * π (G x) I a * star (U x)
  have hnorm (x) (hx : x ∈ good) (a : A.algebras I) : ‖P x a‖ ≤ ‖(a : H →L[ℂ] H)‖ :=
    (((hπ (G x) hx).family.rep I (mem_univ _)).conj ⟨_, placeAll_val_mem (u x)⟩).norm_apply_le
      rfl a.2
  have hstar (x) (hx : x ∈ good) (a : A.algebras I) : star (P x a) = P x (star a) := by
    change star (U x * π (G x) I a * star (U x)) =
      U x * π (G x) I (star (a : H →L[ℂ] H)) * star (U x)
    rw [((hπ (G x) hx).family.rep I (mem_univ _)).map_star I rfl a a.2, star_mul, star_mul,
      star_star, mul_assoc]
  have hcomm (x) (hx : x ∈ good) (a : A.algebras I) (l) (hl : (x l).1 ∉ S) (v : H →L[ℂ] H) :
      Commute (P x a) (place l v) := commute_conj_placeAll (u x) (hout hx hl a.2) v
  have hcongr (x) (hx : x ∈ good) (x') (hx' : x' ∈ good) (hm : placeMask S x = placeMask S x')
      (a : A.algebras I) : P x a = P x' a := by
    change U x * π (G x) I a * star (U x) = U x' * π (G x') I a * star (U x')
    rw [← hsame hx hx' hm a.2]
    refine conj_placeAll_congr (u x) (u x') fun l hl v ↦ hout hx (fun hS ↦ hl ?_) a.2 v
    exact congrArg (fun p ↦ D.rotation.onCircle (-gridPoint p)) (hmask hm hS).symm
  obtain ⟨Λ, hΛ⟩ := window_lifts (X := A.algebras I) S b B (ν := fun a ↦ ‖(a : H →L[ℂ] H)‖)
    (fun a ↦ norm_nonneg _) good hnorm hstar hcomm hcongr
  refine ⟨Λ, fun a ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hΛ a
  refine ⟨h₁, h₂, h₃, fun x hx ↦ ?_⟩
  have hv := hvac (G x) hx I a a.2
  change Λ a ∘L ((wordFibre b B x).toContinuousLinearMap ∘L U x) ∘L
    (D.movingVacuum k (G x)).toContinuousLinearMap = (((wordFibre b B x).toContinuousLinearMap ∘L
      U x) ∘L (D.movingVacuum k (G x)).toContinuousLinearMap) ∘L (a : H →L[ℂ] H)
  have h₅ : (U x * π (G x) I a * star (U x)) ∘L U x = U x ∘L π (G x) I a := by
    change U x * π (G x) I a * star (U x) * U x = U x * π (G x) I a
    rw [mul_assoc, hU, mul_one]
  calc _ = (Λ a ∘L (wordFibre b B x).toContinuousLinearMap) ∘L U x ∘L
        (D.movingVacuum k (G x)).toContinuousLinearMap := rfl
    _ = (wordFibre b B x).toContinuousLinearMap ∘L ((U x * π (G x) I a * star (U x)) ∘L U x) ∘L
        (D.movingVacuum k (G x)).toContinuousLinearMap := by rw [h₄ x hx]; rfl
    _ = (wordFibre b B x).toContinuousLinearMap ∘L U x ∘L (π (G x) I a ∘L
        (D.movingVacuum k (G x)).toContinuousLinearMap) := by rw [h₅]; rfl
    _ = _ := by rw [hv]; rfl

end MovingVacuumData

/-! ## 9. The last four fields of `CyclicVectorCode` -/

namespace MovingVacuumData
variable {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)} (D : MovingVacuumData A R)

/-- What the last four fields ask of the lifts at one stage of `cutCode`. -/
theorem exists_cutCode_lift_fields (hA : A.IsStronglyAdditive) {I K : ProperArc}
    (h : I.CompactlyInside K) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ {n : ℕ} [NeZero n], n = 8 * 2 ^ k →
      ∀ {g : ℕ} {J 𝒟 : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟]
        (b : HilbertBasis J ℂ H)
        (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟),
      ∃ Λ : A.algebras I → 𝒟 →L[ℂ] 𝒟, ∀ a,
        (∃ (j : ZMod n) (r : ℕ) (hr : 0 < r) (hrn : r < n),
          (cellArc n r j hr hrn).CompactlyInside K ∧
            IsBinSupportedOn B (cyclicArc n r j : Set (ZMod n)) (Λ a)) ∧
        ‖Λ a‖ ≤ ‖(a : H →L[ℂ] H)‖ ∧ (Λ a)† = Λ (star a) ∧
        Λ a ∘L D.cutCode k b B = D.cutCode k b B ∘L (a : H →L[ℂ] H) := by
  obtain ⟨k₀, hk₀⟩ := D.exists_cutCode_lifts hA h
  refine ⟨k₀, fun k hk n _ hn g J 𝒟 _ _ _ b B ↦ ?_⟩
  obtain ⟨j, r, hr, hrn, hK, hΛ⟩ := hk₀ k hk hn
  obtain ⟨Λ, hΛ⟩ := hΛ b B
  refine ⟨Λ, fun a ↦ ⟨⟨j, r, hr, hrn, hK, (hΛ a).1⟩, (hΛ a).2.1, (hΛ a).2.2.1, ?_⟩⟩
  rw [cutCode, comp_finsetSum, finsetSum_comp]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [comp_smul, smul_comp]
  by_cases hx : cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i)) = 0
  · simp [hx]
  · rw [(hΛ a).2.2.2 x hx]

/-- The earlier fields are arguments; the last four come from `exists_cutCode_lifts`. The lifts are
`0` below the threshold. -/
noncomputable example (hA : A.IsStronglyAdditive) (g : ℕ → ℕ) {J : Type} [Countable J]
    (b : HilbertBasis J ℂ H) (𝒟 : ℕ → Type) [∀ k, NormedAddCommGroup (𝒟 k)]
    [∀ k, InnerProductSpace ℂ (𝒟 k)] [∀ k, CompleteSpace (𝒟 k)]
    (B : ∀ k, HilbertBasis (ZMod (8 * 2 ^ k) → CutLetter (Fin (cutCount D.m k)) (g k) J) ℂ (𝒟 k))
    (S : ∀ k, 𝒟 k →L[ℂ] 𝒟 k) (hS : ∀ k, IsBinShift (B k) (S k))
    (hiso : ∀ k, (D.cutCode k b (B k))† ∘L D.cutCode k b (B k) = 1)
    (hshift : ∀ k, S k ∘L D.cutCode k b (B k) =
      D.cutCode k b (B k) ∘L (R (1 / (8 * 2 ^ k : ℕ)) : H →L[ℂ] H))
    (depth width : ℕ)
    (C : ∀ k, BinCircuit (8 * 2 ^ k) (8 * 2 ^ (k + 1)) (by ring) (B k) (B (k + 1)) depth width)
    (hsum : Summable fun k ↦
      ‖(C k).op ∘L D.cutCode k b (B k) - D.cutCode (k + 1) b (B (k + 1))‖) :
    CyclicVectorCode A R :=
  open Classical in
  have key (I K : ProperArc) (h : I.CompactlyInside K) := D.exists_cutCode_lift_fields hA h
  let k₀ (I K : ProperArc) (h : I.CompactlyInside K) : ℕ := (key I K h).choose
  have hk₀ (I K h) (k : ℕ) (hk : k₀ I K h ≤ k) := (key I K h).choose_spec k hk rfl b (B k)
  { n := fun k ↦ 8 * 2 ^ k
    n_succ := fun k ↦ by ring
    β := fun k ↦ CutLetter (Fin (cutCount D.m k)) (g k) J
    countable := fun k ↦ inferInstance
    𝒟 := 𝒟
    basis := B
    shift := S
    isBinShift := hS
    code := fun k ↦ D.cutCode k b (B k)
    adjoint_comp_code := hiso
    shift_comp_code := hshift
    depth := depth
    width := width
    circuit := C
    summable := hsum
    lift := fun I K h a k ↦ if hk : k₀ I K h ≤ k then (hk₀ I K h k hk).choose a else 0
    eventually_isBinSupportedOn := fun I K h a ↦ by
      filter_upwards [eventually_ge_atTop (k₀ I K h)] with k hk
      rw [dite_eq_left hk]
      exact ((hk₀ I K h k hk).choose_spec a).1
    norm_lift_le := fun I K h a k ↦ by
      split_ifs with hk
      · exact ((hk₀ I K h k hk).choose_spec a).2.1
      · rw [norm_zero]; exact norm_nonneg _
    adjoint_lift := fun I K h a k ↦ by
      split_ifs with hk
      · exact ((hk₀ I K h k hk).choose_spec a).2.2.1
      · exact map_zero _
    tendsto_lift := fun I K h a ↦ by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (k₀ I K h)] with k hk
      rw [dite_eq_left hk, ((hk₀ I K h k hk).choose_spec a).2.2.2, sub_self, norm_zero] }

end MovingVacuumData

end CftAnyons
