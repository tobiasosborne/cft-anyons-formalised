/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.HilbertTensor
public import CftAnyons.Defs.NormalMap
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import CftAnyons.ForMathlib.StrongConvergenceSpan
import CftAnyons.ForMathlib.InnerProductFamily
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# Finite Hilbert tensor powers

Product vectors, placement of operators, permutation of slots, and insertion of unit vectors.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Topology
open Filter Set

namespace CftAnyons

universe u

private structure PowerData where
  carrier : Type u
  normed : NormedAddCommGroup carrier
  innerProduct : @InnerProductSpace ℂ carrier _ normed.toSeminormedAddCommGroup
  complete : @CompleteSpace carrier normed.toUniformSpace

@[instance_reducible] private def scalarInner : InnerProductSpace ℂ (ULift.{u} ℂ) where
  inner x y := ⟪x.down, y.down⟫_ℂ
  norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x.down
  conj_inner_symm x y := inner_conj_symm x.down y.down
  add_left x y z := inner_add_left x.down y.down z.down
  smul_left x y c := inner_smul_left x.down y.down c

-- The scalar factor is lifted to the universe of the input space.
private def powerData (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    ℕ → PowerData.{u}
  | 0 => ⟨ULift ℂ, inferInstance, scalarInner, inferInstance⟩
  | n + 1 => by
    let H := powerData E n
    letI := H.normed
    letI := H.innerProduct
    exact ⟨H.carrier ⊗̂ E, inferInstance, inferInstance, inferInstance⟩

/-- The finite Hilbert tensor power (db: hilbert-tensor-power). -/
@[no_expose] def HilbertTensorPow (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (n : ℕ) : Type u := (powerData E n).carrier

namespace HilbertTensorPow

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {n : ℕ}

/-- The normed additive group structure of the power (db: hilbert-tensor-power). -/
@[no_expose] instance : NormedAddCommGroup (HilbertTensorPow E n) := (powerData E n).normed

/-- The inner product of the power (db: hilbert-tensor-power). -/
@[no_expose] instance : InnerProductSpace ℂ (HilbertTensorPow E n) := (powerData E n).innerProduct

/-- Each power is complete (db: hilbert-tensor-power). -/
instance : CompleteSpace (HilbertTensorPow E n) := (powerData E n).complete

example : (inferInstance : NormedSpace ℂ (HilbertTensorPow E (n + 1))) =
    inferInstanceAs (NormedSpace ℂ (HilbertTensorPow E n ⊗̂ E)) := rfl
example : (inferInstance : UniformSpace (HilbertTensorPow E (n + 1))) =
    inferInstanceAs (UniformSpace (HilbertTensorPow E n ⊗̂ E)) := rfl
example : (inferInstance : Module ℂ (HilbertTensorPow E (n + 1))) =
    inferInstanceAs (Module ℂ (HilbertTensorPow E n ⊗̂ E)) := rfl

example : (inferInstance : NormedSpace ℂ (HilbertTensorPow E 0)) =
    inferInstanceAs (NormedSpace ℂ (ULift.{u} ℂ)) := rfl
example : (inferInstance : UniformSpace (HilbertTensorPow E 0)) =
    inferInstanceAs (UniformSpace (ULift.{u} ℂ)) := rfl
example : (inferInstance : Module ℂ (HilbertTensorPow E 0)) =
    inferInstanceAs (Module ℂ (ULift.{u} ℂ)) := rfl

private def scalarEquiv : HilbertTensorPow E 0 ≃ₗᵢ[ℂ] ℂ :=
  LinearIsometryEquiv.ulift ℂ ℂ

open HilbertTensor

private def productMap : (n : ℕ) → ContinuousMultilinearMap ℂ (fun _ : Fin n ↦ E)
    (HilbertTensorPow E n)
  | 0 => ContinuousMultilinearMap.constOfIsEmpty ℂ _ (scalarEquiv.symm 1)
  | n + 1 => (tmul.compContinuousMultilinearMap (productMap n)).uncurryRight

/-- The elementary product of the given slot vectors (db: hilbert-tensor-product-vector). -/
@[no_expose] def ptmul (x : Fin n → E) : HilbertTensorPow E n := productMap n x

private theorem ptmul_zero (x : Fin 0 → E) : ptmul x = scalarEquiv.symm 1 := by
  simp [ptmul, productMap]

private theorem ptmul_succ (x : Fin (n + 1) → E) :
    ptmul x = tmul (ptmul (Fin.init x)) (x (Fin.last n)) := by
  unfold ptmul
  rw [productMap]
  rfl

private theorem ptmul_snoc (x : Fin n → E) (y : E) :
    ptmul (Fin.snoc x y) = tmul (ptmul x) y := by
  rw [ptmul_succ, Fin.init_snoc, Fin.snoc_last]

/-- Product vectors depend continuously on their entries (db: hilbert-tensor-product-vector). -/
theorem continuous_ptmul : Continuous (ptmul : (Fin n → E) → HilbertTensorPow E n) :=
  (productMap (E := E) n).cont

/-- Product vectors are additive in each slot (db: hilbert-tensor-product-vector). -/
theorem ptmul_update_add (x : Fin n → E) (i : Fin n) (y z : E) :
    ptmul (Function.update x i (y + z)) =
      ptmul (Function.update x i y) + ptmul (Function.update x i z) :=
  (productMap n).map_update_add x i y z

/-- Product vectors are homogeneous in each slot (db: hilbert-tensor-product-vector). -/
theorem ptmul_update_smul (x : Fin n → E) (i : Fin n) (c : ℂ) (y : E) :
    ptmul (Function.update x i (c • y)) = c • ptmul (Function.update x i y) :=
  (productMap n).map_update_smul x i c y

/-- The inner product of product vectors factors slotwise (db: hilbert-tensor-power). -/
@[simp] theorem inner_ptmul (x y : Fin n → E) :
    ⟪ptmul x, ptmul y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ := by
  induction n with
  | zero => simp [ptmul_zero]
  | succ n ih =>
    rw [ptmul_succ, ptmul_succ]
    erw [inner_tmul, ih, Fin.prod_univ_castSucc]
    rfl

/-- The norm of a product vector is the product of the slot norms (db: hilbert-tensor-power). -/
@[simp] theorem norm_ptmul (x : Fin n → E) : ‖ptmul x‖ = ∏ i, ‖x i‖ := by
  induction n with
  | zero => simp [ptmul_zero]
  | succ n ih =>
    rw [ptmul_succ]
    erw [norm_tmul, ih, Fin.prod_univ_castSucc]
    rfl

/-- The span of product vectors is dense (db: hilbert-tensor-power). -/
theorem dense_span_ptmul :
    Dense (Submodule.span ℂ (range (ptmul : (Fin n → E) → HilbertTensorPow E n)) :
      Set (HilbertTensorPow E n)) := by
  induction n with
  | zero =>
    apply dense_univ.mono
    intro z _
    rw [← scalarEquiv.symm_apply_apply z, show scalarEquiv z = scalarEquiv z * 1 by simp]
    change scalarEquiv.symm (scalarEquiv z • (1 : ℂ)) ∈ _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.elim0, ptmul_zero _⟩)
  | succ n ih =>
    let P := Submodule.span ℂ (range (ptmul : (Fin (n + 1) → E) → HilbertTensorPow E (n + 1)))
    have h : Submodule.span ℂ {z | ∃ (x : HilbertTensorPow E n) (y : E), tmul x y = z} ≤
        P.topologicalClosure := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, y, rfl⟩
      exact (tmul.flip y).mapsTo_of_dense_span ih P.isClosed_topologicalClosure
        (by rintro _ ⟨w, rfl⟩
            exact P.le_topologicalClosure (Submodule.subset_span ⟨Fin.snoc w y, ptmul_snoc w y⟩)) x
    exact fun z ↦ closure_minimal h P.isClosed_topologicalClosure
      (dense_span_tmul (E := HilbertTensorPow E n) (F := E) z)

/-- Continuous linear maps are determined by their values on product vectors
(db: hilbert-tensor-product-vector). -/
theorem ext_ptmul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : HilbertTensorPow E n →L[ℂ] F} (h : ∀ x, f (ptmul x) = g (ptmul x)) : f = g := by
  apply ContinuousLinearMap.ext
  intro z
  refine dense_span_ptmul.induction ?_ (isClosed_eq f.continuous g.continuous) z
  intro v hz
  refine Submodule.span_induction (p := fun z _ ↦ f z = g z) ?_ (by simp) ?_ ?_ hz
  · rintro _ ⟨x, rfl⟩
    exact h x
  · intro x y _ _ hx hy
    simp [hx, hy]
  · intro c x _ hx
    simp [hx]

/-- With one factor the power is isometrically equivalent to that factor
(db: hilbert-tensor-power). -/
theorem exists_equivOne [CompleteSpace E] :
    ∃ e : HilbertTensorPow E 1 ≃ₗᵢ[ℂ] E, ∀ x, e (ptmul x) = x 0 := by
  obtain ⟨f, hf⟩ := exists_linearIsometry_of_inner_eq
    (ptmul : (Fin 1 → E) → HilbertTensorPow E 1) (fun x ↦ x 0) dense_span_ptmul
    (by intro x y; simp)
  exact ⟨LinearIsometryEquiv.ofSurjective f (fun y ↦ ⟨ptmul (fun _ ↦ y), hf _⟩), hf⟩

/-- A unitary onto the tensor square identifies every power with a factor with the space itself.
(db: hilbert-tensor-power). -/
theorem exists_equiv_of_square [CompleteSpace E]
    (W : E ≃ₗᵢ[ℂ] E ⊗̂ E) :
    ∀ n : ℕ, Nonempty (HilbertTensorPow E (n + 1) ≃ₗᵢ[ℂ] E)
  | 0 => ⟨(exists_equivOne (E := E)).choose⟩
  | n + 1 => by
    obtain ⟨e⟩ := exists_equiv_of_square W n
    let f : (Fin (n + 2) → E) → E ⊗̂ E :=
      fun x ↦ tmul (e (ptmul (x ∘ Fin.castSucc))) (x (Fin.last _))
    obtain ⟨V, hV⟩ := exists_linearIsometry_of_inner_eq ptmul f dense_span_ptmul
      (by intro x y; simp [f, inner_ptmul, Fin.prod_univ_castSucc])
    have hsurj : Function.Surjective V := by
      let R : Submodule ℂ (E ⊗̂ E) := LinearMap.range V.toLinearMap
      have hR : IsClosed (R : Set (E ⊗̂ E)) := V.isometry.isClosedEmbedding.isClosed_range
      have hall (v : HilbertTensorPow E (n + 1)) (y : E) : tmul (e v) y ∈ R := by
        let B : HilbertTensorPow E (n + 1) →L[ℂ] E ⊗̂ E :=
          (tmul.flip y).comp (e : HilbertTensorPow E (n + 1) →L[ℂ] E)
        have hB : IsClosed ((R.comap B.toLinearMap : Submodule ℂ _) :
            Set (HilbertTensorPow E (n + 1))) := hR.preimage B.continuous
        refine closure_minimal (Submodule.span_le.mpr ?_) hB (dense_span_ptmul v)
        rintro _ ⟨w, rfl⟩
        refine ⟨ptmul (Fin.snoc w y : Fin (n + 2) → E), (hV _).trans ?_⟩
        have h₁ : (Fin.snoc w y : Fin (n + 2) → E) ∘ Fin.castSucc = w := by
          funext k; simp
        simp only [f, h₁, Fin.snoc_last]
        rfl
      intro v
      refine closure_minimal (Submodule.span_le.mpr ?_) hR (dense_span_tmul v)
      rintro _ ⟨v, w, rfl⟩
      simpa using hall (e.symm v) w
    exact ⟨(LinearIsometryEquiv.ofSurjective V hsurj).trans W.symm⟩

private def placeOp (a : E →L[ℂ] E) : (n : ℕ) → Fin n →
    HilbertTensorPow E n →L[ℂ] HilbertTensorPow E n
  | 0, i => i.elim0
  | n + 1, i => by
    change (HilbertTensorPow E n ⊗̂ E) →L[ℂ] (HilbertTensorPow E n ⊗̂ E)
    exact Fin.lastCases (HilbertTensor.map (1 : HilbertTensorPow E n →L[ℂ] HilbertTensorPow E n) a)
      (fun j ↦ HilbertTensor.map (placeOp a n j) (1 : E →L[ℂ] E)) i

private theorem placeOp_ptmul (a : E →L[ℂ] E) (i : Fin n) (x : Fin n → E) :
    placeOp a n i (ptmul x) = ptmul (Function.update x i (a (x i))) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [placeOp, Fin.lastCases_last, ptmul_succ]
      erw [map_tmul (E := HilbertTensorPow E n) (G := E)]
      simp only [Fin.init_update_last, Function.update_self, one_apply_eq_self]
      rfl
    · simp only [placeOp, Fin.lastCases_castSucc, ptmul_succ]
      erw [map_tmul (E := HilbertTensorPow E n) (G := E)]
      rw [ih, Fin.init_update_castSucc]
      rw [Function.update_of_ne (Fin.castSucc_ne_last j).symm]
      rfl

private theorem placeOp_star [CompleteSpace E] (a : E →L[ℂ] E) (i : Fin n) :
    placeOp (star a) n i = star (placeOp a n i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [placeOp, Fin.lastCases_last]
      erw [star_map (E := HilbertTensorPow E n) (F := E), star_one]
      rfl
    · simp only [placeOp, Fin.lastCases_castSucc]
      erw [star_map (E := HilbertTensorPow E n) (F := E), star_one, ih]
      rfl

/-- The unital star algebra homomorphism placing an operator in one slot (db: tensor-place). -/
@[no_expose] def place [CompleteSpace E] (i : Fin n) :
    (E →L[ℂ] E) →⋆ₐ[ℂ] (HilbertTensorPow E n →L[ℂ] HilbertTensorPow E n) where
  toFun a := placeOp a n i
  map_zero' := by
    apply ext_ptmul
    intro x
    rw [placeOp_ptmul]
    simpa using ptmul_update_smul x i 0 (x i)
  map_one' := by
    apply ext_ptmul
    intro x
    simp [placeOp_ptmul]
  map_add' a b := by
    apply ext_ptmul
    intro x
    simp only [placeOp_ptmul, add_apply]
    exact ptmul_update_add x i _ _
  map_mul' a b := by
    apply ext_ptmul
    intro x
    simp [placeOp_ptmul, Function.update_idem]
  commutes' c := by
    apply ext_ptmul
    intro x
    simp [Algebra.algebraMap_eq_smul_one, placeOp_ptmul, ptmul_update_smul]
  map_star' a := placeOp_star a i

/-- A placed operator acts on its slot in a product vector (db: tensor-place). -/
@[simp] theorem place_ptmul [CompleteSpace E] (i : Fin n) (a : E →L[ℂ] E) (x : Fin n → E) :
    place i a (ptmul x) = ptmul (Function.update x i (a (x i))) := placeOp_ptmul a i x

/-- Operators placed in distinct slots commute (db: tensor-place). -/
theorem place_commute [CompleteSpace E] {i j : Fin n} (h : i ≠ j) (a b : E →L[ℂ] E) :
    Commute (place i a) (place j b) := by
  apply ext_ptmul
  intro x
  simp only [mul_apply_eq_comp, place_ptmul, Function.update_of_ne h,
    Function.update_of_ne h.symm]
  rw [Function.update_comm h.symm]

/-- Placement in a slot is injective, including for the zero Hilbert space (db: tensor-place). -/
theorem place_injective [CompleteSpace E] (i : Fin n) :
    Function.Injective (place (E := E) i) := by
  rcases subsingleton_or_nontrivial E with h | h
  · intro a b _
    ext x
    exact Subsingleton.elim _ _
  · intro a b hab
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    ext x
    have hzero : place i (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have hz := congrArg norm (DFunLike.congr_fun hzero (ptmul (Function.update (fun _ ↦ v) i x)))
    simp only [place_ptmul, Function.update_self, Function.update_idem,
      sub_apply, zero_apply, norm_zero, norm_ptmul] at hz
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self] at hz
    have hp : (∏ j ∈ Finset.univ.erase i, ‖Function.update (fun _ : Fin n ↦ v) i
        (a x - b x) j‖) ≠ 0 := by
      exact Finset.prod_ne_zero_iff.mpr fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), norm_ne_zero_iff]
        exact hv
    exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hp))

/-- Placement is strongly continuous on every operator norm ball (db: tensor-place). -/
theorem isNormalOn_place [CompleteSpace E] (i : Fin n) :
    IsNormalOn Set.univ (place (E := E) i) := by
  intro r X hX
  let B : Set (E →Lₚₜ[ℂ] E) := {Y | (show E →L[ℂ] E from Y) ∈ Set.univ ∧
    ‖(show E →L[ℂ] E from Y)‖ ≤ r}
  let l := 𝓝[B] X
  let toOp : (E →Lₚₜ[ℂ] E) → (E →L[ℂ] E) := fun Y ↦ Y
  let A := toOp X
  apply PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr
  intro z
  change Tendsto (fun Y ↦ place i (toOp Y) z) l (𝓝 (place i A z))
  refine ContinuousLinearMap.tendsto_apply_of_bounded_of_dense_span dense_span_ptmul
    (C := 2 * r) (by linarith [hX.2, norm_nonneg A]) ?_ ?_ z
  · filter_upwards [show ∀ᶠ Y in l, Y ∈ B from self_mem_nhdsWithin] with Y hY
    rw [← map_sub]
    exact (NonUnitalStarAlgHom.norm_apply_le (place i) (toOp Y - A)).trans
      ((norm_sub_le (toOp Y) A).trans (by linarith [hY.2, hX.2]))
  · rintro _ ⟨v, rfl⟩
    simp only [place_ptmul]
    have hv : Continuous (fun t : E ↦ ptmul (Function.update v i t)) :=
      continuous_ptmul.comp (by fun_prop)
    have hY : Tendsto (fun Y : E →Lₚₜ[ℂ] E ↦ toOp Y (v i)) l (𝓝 (A (v i))) :=
      (continuous_eval_const (v i)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact hv.continuousAt.tendsto.comp hY

private theorem exists_permutationIsometry (σ : Equiv.Perm (Fin n)) :
    ∃ f : HilbertTensorPow E n →ₗᵢ[ℂ] HilbertTensorPow E n,
      ∀ x, f (ptmul x) = ptmul (x ∘ σ.symm) := by
  refine exists_linearIsometry_of_inner_eq ptmul (fun x ↦ ptmul (x ∘ σ.symm))
    dense_span_ptmul ?_
  intro x y
  simpa only [inner_ptmul, Function.comp_apply] using σ.symm.prod_comp (fun i ↦ ⟪x i, y i⟫_ℂ)

private theorem exists_permUnitary (σ : Equiv.Perm (Fin n)) :
    ∃ f : HilbertTensorPow E n ≃ₗᵢ[ℂ] HilbertTensorPow E n,
      ∀ x, f (ptmul x) = ptmul (x ∘ σ.symm) := by
  obtain ⟨f, hf⟩ := exists_permutationIsometry (E := E) σ
  obtain ⟨g, hg⟩ := exists_permutationIsometry (E := E) σ.symm
  have hfg : f.toContinuousLinearMap.comp g.toContinuousLinearMap = 1 := by
    apply ext_ptmul
    intro x
    change f (g (ptmul x)) = ptmul x
    simp [hg, hf, Function.comp_def]
  exact ⟨LinearIsometryEquiv.ofSurjective f (fun z ↦ ⟨g z, DFunLike.congr_fun hfg z⟩), hf⟩

/-- Move a vector from each slot to its image under the permutation (db: tensor-permutation). -/
@[no_expose] def permUnitary (σ : Equiv.Perm (Fin n)) :
    HilbertTensorPow E n ≃ₗᵢ[ℂ] HilbertTensorPow E n :=
  (exists_permUnitary σ).choose

/-- A permutation acts on a product vector by precomposition with its inverse
(db: tensor-permutation). -/
@[simp] theorem permUnitary_ptmul (σ : Equiv.Perm (Fin n)) (x : Fin n → E) :
    permUnitary σ (ptmul x) = ptmul (x ∘ σ.symm) :=
  (exists_permUnitary σ).choose_spec x

/-- The identity permutation acts as the identity (db: tensor-permutation). -/
@[simp] theorem permUnitary_one :
    permUnitary (E := E) (1 : Equiv.Perm (Fin n)) = 1 := by
  let U := permUnitary (E := E) (1 : Equiv.Perm (Fin n))
  have h : U.toContinuousLinearEquiv.toContinuousLinearMap = 1 := by
    apply ext_ptmul
    intro x
    change permUnitary (1 : Equiv.Perm (Fin n)) (ptmul x) = ptmul x
    rw [permUnitary_ptmul]
    rfl
  ext x
  exact DFunLike.congr_fun h x

/-- Permutations act by a group homomorphism (db: tensor-permutation). -/
theorem permUnitary_mul (σ τ : Equiv.Perm (Fin n)) :
    permUnitary (E := E) (σ * τ) = permUnitary σ * permUnitary τ := by
  have h : (permUnitary (E := E) (σ * τ)).toContinuousLinearEquiv.toContinuousLinearMap =
      (permUnitary σ * permUnitary τ).toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ext_ptmul
    intro x
    change permUnitary (σ * τ) (ptmul x) = permUnitary σ (permUnitary τ (ptmul x))
    simp only [permUnitary_ptmul]
    rfl
  ext x
  exact DFunLike.congr_fun h x

/-- Permutation transports a placed operator to the destination slot (db: tensor-permutation). -/
theorem permUnitary_place [CompleteSpace E] (σ : Equiv.Perm (Fin n)) (i : Fin n)
    (a : E →L[ℂ] E) :
    let U := (permUnitary (E := E) σ).toContinuousLinearEquiv.toContinuousLinearMap
    U.comp (place i a) = (place (σ i) a).comp U := by
  apply ext_ptmul
  intro x
  change permUnitary σ (place i a (ptmul x)) = place (σ i) a (permUnitary σ (ptmul x))
  simp only [place_ptmul, permUnitary_ptmul]
  congr 1
  simpa using Function.update_comp_eq_of_injective x σ.symm.injective (σ i) (a (x i))

/-- Conjugation by a permutation moves a placement to the destination slot.
`db: tensor-permutation` -/
theorem permUnitary_conj_place [CompleteSpace E] (σ : Equiv.Perm (Fin n)) (k : Fin n)
    (a : E →L[ℂ] E) : (permUnitary (E := E) σ).conjStarAlgEquiv (place k a) = place (σ k) a := by
  ext z
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  have := congrArg (fun S : HilbertTensorPow E n →L[ℂ] HilbertTensorPow E n ↦
    S ((permUnitary (E := E) σ).symm z)) (permUnitary_place σ k a)
  simpa using this

private theorem exists_pad (ω : E) (hω : ‖ω‖ = 1) (i : Fin (n + 1)) :
    ∃ f : HilbertTensorPow E n →ₗᵢ[ℂ] HilbertTensorPow E (n + 1),
      ∀ x, f (ptmul x) = ptmul (Fin.insertNth i ω x) := by
  refine exists_linearIsometry_of_inner_eq ptmul (fun x ↦ ptmul (Fin.insertNth i ω x))
    dense_span_ptmul ?_
  intro x y
  rw [inner_ptmul, inner_ptmul, Fin.prod_univ_succAbove _ i]
  simp [inner_self_eq_norm_sq_to_K, hω]

/-- Insert the unit vector in the specified slot (db: tensor-pad). -/
@[no_expose] def pad (ω : E) (hω : ‖ω‖ = 1) (i : Fin (n + 1)) :
    HilbertTensorPow E n →ₗᵢ[ℂ] HilbertTensorPow E (n + 1) :=
  (exists_pad ω hω i).choose

/-- Padding inserts a slot in a product vector (db: tensor-pad). -/
@[simp] theorem pad_ptmul (ω : E) (hω : ‖ω‖ = 1) (i : Fin (n + 1)) (x : Fin n → E) :
    pad ω hω i (ptmul x) = ptmul (Fin.insertNth i ω x) :=
  (exists_pad ω hω i).choose_spec x

/-- Padding intertwines placement at a slot with placement at its new position (db: tensor-pad). -/
theorem place_pad [CompleteSpace E] (ω : E) (hω : ‖ω‖ = 1) (i : Fin (n + 1)) (j : Fin n)
    (a : E →L[ℂ] E) :
    (place (i.succAbove j) a).comp (pad ω hω i).toContinuousLinearMap =
      (pad ω hω i).toContinuousLinearMap.comp (place j a) := by
  apply ext_ptmul
  intro x
  simp [← Fin.insertNth_update]

end HilbertTensorPow
end CftAnyons

namespace HilbertBasis

open scoped CftAnyons
open CftAnyons CftAnyons.HilbertTensorPow CftAnyons.HilbertTensor

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem words_orthonormal (b : HilbertBasis ι ℂ E) (n : ℕ) :
    Orthonormal ℂ (fun w : Fin n → ι ↦ ptmul (b ∘ w)) := by
  classical
  rw [orthonormal_iff_ite]
  intro v w
  rw [inner_ptmul]
  by_cases h : v = w
  · subst w
    simp [inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one]
  · obtain ⟨i, hi⟩ : ∃ i, v i ≠ w i := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (b.orthonormal.inner_eq_zero hi)

private theorem words_dense_span (b : HilbertBasis ι ℂ E) (n : ℕ) :
    Dense (Submodule.span ℂ (Set.range fun w : Fin n → ι ↦ ptmul (b ∘ w)) :
      Set (HilbertTensorPow E n)) := by
  induction n with
  | zero =>
    apply dense_span_ptmul.mono
    apply Submodule.span_mono
    rintro _ ⟨x, rfl⟩
    exact ⟨Fin.elim0, congrArg ptmul (Subsingleton.elim _ _)⟩
  | succ n ih =>
    let P := Submodule.span ℂ (Set.range fun w : Fin (n + 1) → ι ↦ ptmul (b ∘ w))
    have h : Submodule.span ℂ {z | ∃ (x : HilbertTensorPow E n) (y : E), tmul x y = z} ≤
        P.topologicalClosure := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, y, rfl⟩
      refine tmul.bilinear_mem_of_dense_span ih (Submodule.dense_iff_topologicalClosure_eq_top.mpr
        b.dense_span) P.isClosed_topologicalClosure ?_ x y
      rintro _ ⟨w, rfl⟩ _ ⟨j, rfl⟩
      apply P.le_topologicalClosure
      refine Submodule.subset_span ⟨Fin.snoc w j, ?_⟩
      change ptmul (b ∘ Fin.snoc w j) = tmul (ptmul (b ∘ w)) (b j)
      have hword : (⇑b ∘ Fin.snoc w j) = Fin.snoc (⇑b ∘ w) (b j) := by
        funext k
        refine Fin.lastCases ?_ (fun k ↦ ?_) k <;> simp
      rw [hword, ptmul_snoc]
    exact fun z ↦ closure_minimal h P.isClosed_topologicalClosure
      (dense_span_tmul (E := HilbertTensorPow E n) (F := E) z)

private theorem words_total (b : HilbertBasis ι ℂ E) (n : ℕ) :
    ⊤ ≤ (Submodule.span ℂ (Set.range fun w : Fin n → ι ↦ ptmul (b ∘ w))).topologicalClosure :=
  (Submodule.dense_iff_topologicalClosure_eq_top.mp (words_dense_span b n)).ge

/-- The basis of a finite tensor power indexed by words in the factor basis
(db: hilbert-tensor-power-basis). -/
@[no_expose] def tensorPow (b : HilbertBasis ι ℂ E) (n : ℕ) :
    HilbertBasis (Fin n → ι) ℂ (HilbertTensorPow E n) :=
  HilbertBasis.mk (words_orthonormal b n) (words_total b n)

/-- Each word indexes the product of the corresponding basis vectors
(db: hilbert-tensor-power-basis). -/
@[simp] theorem tensorPow_apply (b : HilbertBasis ι ℂ E) (n : ℕ) (w : Fin n → ι) :
    b.tensorPow n w = ptmul (b ∘ w) :=
  congrFun (HilbertBasis.coe_mk (words_orthonormal b n) (words_total b n)) w

/-- The cyclic rotation sending slot i to i+1 sends a word basis vector to the word
precomposed with the inverse rotation (db: tensor-permutation). -/
theorem permUnitary_finRotate_tensorPow (b : HilbertBasis ι ℂ E) (n : ℕ) (w : Fin n → ι) :
    permUnitary (finRotate n) (b.tensorPow n w) = b.tensorPow n (w ∘ (finRotate n).symm) := by
  simp only [tensorPow_apply, permUnitary_ptmul, Function.comp_assoc]

end HilbertBasis
