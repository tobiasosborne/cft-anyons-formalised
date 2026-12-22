/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.HilbertTensorPow
import CftAnyons.ForMathlib.InnerProductFamily
import CftAnyons.ForMathlib.StrongConvergenceSpan
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-! # Operators and vectors carried along the slots of a Hilbert tensor power

An operator `a` has a tensor power, which acts by `a` in every slot. Along an injection `f` of slots
an operator on `m` copies acts on `n` copies, trivially in the slots that `f` omits, and a vector is
filled up with a unit vector in those slots. Both come from a unitary that collects the slots of the
image of `f` in a first factor. -/

@[expose] public section

noncomputable section

open Set

namespace CftAnyons

open scoped HilbertTensor

namespace HilbertTensorPow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}

/-! ### The tensor power of an operator -/

/-- A product of operators in distinct slots acts slot by slot. `db: operator-tensor-power` -/
theorem prod_place_ptmul (a : Fin n → H →L[ℂ] H) (l : List (Fin n)) (hl : l.Nodup)
    (v : Fin n → H) : (l.map fun i ↦ place i (a i)).prod (ptmul v) =
      ptmul fun i ↦ if i ∈ l then a i (v i) else v i := by
  induction l with
  | nil => simp
  | cons k l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih hl.2, place_ptmul]
    congr 1
    funext i
    by_cases hi : i = k
    · subst hi; simp [hl.1]
    · simp [hi]

/-- The tensor power `a ⊗ … ⊗ a` of an operator. `db: operator-tensor-power` -/
def map (n : ℕ) (a : H →L[ℂ] H) : HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n :=
  ((List.finRange n).map fun i ↦ place i a).prod

/-- The tensor power acts slot by slot. `db: operator-tensor-power` -/
@[simp] theorem map_ptmul (a : H →L[ℂ] H) (v : Fin n → H) :
    map n a (ptmul v) = ptmul fun i ↦ a (v i) := by
  rw [map, prod_place_ptmul _ _ (List.nodup_finRange n)]
  simp

/-- The tensor power of the identity. `db: operator-tensor-power` -/
protected theorem map_one : map n (1 : H →L[ℂ] H) = 1 := ext_ptmul fun v ↦ by simp

/-- Tensor powers are multiplicative. `db: operator-tensor-power` -/
protected theorem map_mul (a b : H →L[ℂ] H) : map n (a * b) = map n a * map n b :=
  ext_ptmul fun v ↦ by simp [mul_apply_eq_comp]

omit [CompleteSpace H] in
/-- Two vectors with the same inner products with all product vectors are equal.
`db: hilbert-tensor-product-vector` -/
theorem ext_inner_ptmul {z w : HilbertTensorPow H n}
    (h : ∀ v, inner ℂ (ptmul v) z = inner ℂ (ptmul v) w) : z = w := by
  have : (innerSL ℂ z) = innerSL ℂ w := ext_ptmul fun v ↦ by
    simp only [innerSL_apply_apply]
    rw [← inner_conj_symm, h, inner_conj_symm]
  exact ext_inner_right ℂ fun u ↦ DFunLike.congr_fun this u

/-- Tensor powers are compatible with adjoints. `db: operator-tensor-power` -/
@[simp] theorem star_map (a : H →L[ℂ] H) : star (map n a) = map n (star a) :=
  ext_ptmul fun v ↦ ext_inner_ptmul fun w ↦ by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, map_ptmul,
      map_ptmul, inner_ptmul, inner_ptmul]
    exact Finset.prod_congr rfl fun i _ ↦ (ContinuousLinearMap.adjoint_inner_right _ _ _).symm

/-- The tensor power of an isometry is an isometry. `db: operator-tensor-power` -/
theorem norm_map_apply {a : H →L[ℂ] H} (ha : ∀ ξ, ‖a ξ‖ = ‖ξ‖) (z : HilbertTensorPow H n) :
    ‖map n a z‖ = ‖z‖ := by
  have h₁ : star a * a = 1 := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self a).1 ha
  refine (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).2 ?_ z
  change star (map n a) * map n a = 1
  rw [star_map, ← HilbertTensorPow.map_mul, h₁, HilbertTensorPow.map_one]

/-- The tensor power of a unitary is unitary. `db: operator-tensor-power` -/
theorem map_mem_unitary {a : H →L[ℂ] H} (ha : a ∈ unitary (H →L[ℂ] H)) :
    map n a ∈ unitary (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n) := by
  constructor
  · rw [star_map, ← HilbertTensorPow.map_mul, Unitary.star_mul_self_of_mem ha,
      HilbertTensorPow.map_one]
  · rw [star_map, ← HilbertTensorPow.map_mul, Unitary.mul_star_self_of_mem ha,
      HilbertTensorPow.map_one]

private theorem norm_le_one {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {a : K →L[ℂ] K} (ha : a ∈ unitary (K →L[ℂ] K)) : ‖a‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by
    rw [one_mul]; exact ((Unitary.linearIsometryEquiv ⟨a, ha⟩).norm_map ξ).le

/-- The tensor powers of a strongly continuous family of unitaries are strongly continuous.
`db: operator-tensor-power` -/
theorem continuous_map {X : Type*} [TopologicalSpace X] {u : X → unitary (H →L[ℂ] H)}
    (hu : ∀ ξ, Continuous fun s ↦ (u s : H →L[ℂ] H) ξ) (z : HilbertTensorPow H n) :
    Continuous fun s ↦ map n (u s : H →L[ℂ] H) z := by
  refine continuous_iff_continuousAt.2 fun s₀ ↦
    ContinuousLinearMap.tendsto_apply_of_bounded_of_dense_span dense_span_ptmul
      zero_le_two (Filter.Eventually.of_forall fun s ↦ ?_) ?_ z
  · linarith [norm_sub_le (map n (u s : H →L[ℂ] H)) (map n (u s₀ : H →L[ℂ] H)),
      norm_le_one (map_mem_unitary (n := n) (u s).2),
      norm_le_one (map_mem_unitary (n := n) (u s₀).2)]
  · rintro _ ⟨v, rfl⟩
    simp only [map_ptmul]
    exact (continuous_ptmul.comp (continuous_pi fun i ↦ hu (v i))).tendsto s₀

/-! ### The unitary that collects the slots of the image -/

section amplification

open Filter Topology HilbertTensor
open scoped InnerProductSpace

variable {G F : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The amplification `T ↦ T ⊗ 1`. -/
private def ampL : (G →L[ℂ] G) →⋆ₐ[ℂ] (G ⊗̂ F →L[ℂ] G ⊗̂ F) where
  toFun T := HilbertTensor.map T 1
  map_zero' := HilbertTensor.ext_tmul fun x y ↦ by simp
  map_one' := HilbertTensor.map_one
  map_add' S T := HilbertTensor.ext_tmul fun x y ↦ by simp
  map_mul' S T := HilbertTensor.ext_tmul fun x y ↦ by simp
  commutes' c := HilbertTensor.ext_tmul fun x y ↦ by simp [Algebra.algebraMap_eq_smul_one]
  map_star' T := by simp

private theorem ampL_tmul (T : G →L[ℂ] G) (x : G) (y : F) : ampL T (tmul x y) = tmul (T x) y := by
  change HilbertTensor.map T 1 (tmul x y) = _
  simp

private theorem isNormalOn_ampL : IsNormalOn univ (ampL (G := G) (F := F)) := by
  intro r X hX
  let B : Set (G →Lₚₜ[ℂ] G) := {Y | (show G →L[ℂ] G from Y) ∈ univ ∧
    ‖(show G →L[ℂ] G from Y)‖ ≤ r}
  let toOp : (G →Lₚₜ[ℂ] G) → (G →L[ℂ] G) := fun Y ↦ Y
  refine PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr fun z ↦ ?_
  change Tendsto (fun Y ↦ ampL (toOp Y) z) (𝓝[B] X) (𝓝 (ampL (toOp X) z))
  refine ContinuousLinearMap.tendsto_apply_of_bounded_of_dense_span dense_span_tmul
    (C := 2 * r) (by linarith [hX.2, norm_nonneg (toOp X)]) ?_ ?_ z
  · filter_upwards [show ∀ᶠ Y in 𝓝[B] X, Y ∈ B from self_mem_nhdsWithin] with Y hY
    rw [← map_sub]
    exact (NonUnitalStarAlgHom.norm_apply_le ampL (toOp Y - toOp X)).trans
      ((norm_sub_le (toOp Y) (toOp X)).trans (by linarith [hY.2, hX.2]))
  · rintro _ ⟨x, y, rfl⟩
    simp only [ampL_tmul]
    have hY : Tendsto (fun Y : G →Lₚₜ[ℂ] G ↦ toOp Y x) (𝓝[B] X) (𝓝 (toOp X x)) :=
      (continuous_eval_const x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact (((tmul (E := G) (F := F)).flip y).continuous.tendsto _).comp hY

omit [CompleteSpace H] in
/-- Split the slots of the image of `f` from the others. -/
private theorem exists_splitUnitary {m : ℕ} (f : Fin m ↪ Fin n) :
    ∃ (k : ℕ) (g : Fin k → Fin n)
      (V : HilbertTensorPow H n ≃ₗᵢ[ℂ] HilbertTensorPow H m ⊗̂ HilbertTensorPow H k),
      (∀ l j, g l ≠ f j) ∧ (∀ x, V (ptmul x) = tmul (ptmul (x ∘ f)) (ptmul (x ∘ g))) := by
  classical
  let C := {i : Fin n // i ∉ Set.range f}
  let k := Fintype.card C
  let e : Fin k ≃ C := (Fintype.equivFin C).symm
  let g : Fin k → Fin n := fun l ↦ (e l).1
  have hg (l j) : g l ≠ f j := fun h ↦ (e l).2 ⟨j, h.symm⟩
  let s : Fin m ⊕ Fin k ≃ Fin n :=
    (Equiv.sumCongr (Equiv.ofInjective f f.injective) e).trans (Equiv.Set.sumCompl (Set.range f))
  have hsl (j) : s (.inl j) = f j := rfl
  have hsr (l) : s (.inr l) = g l := rfl
  let q (x : Fin n → H) := tmul (ptmul (x ∘ f)) (ptmul (x ∘ g))
  have hq (x y : Fin n → H) : ⟪q x, q y⟫_ℂ = ⟪ptmul x, ptmul y⟫_ℂ := by
    rw [inner_tmul, inner_ptmul, inner_ptmul, inner_ptmul,
      ← Equiv.prod_comp s fun k ↦ ⟪x k, y k⟫_ℂ, Fintype.prod_sum_type]
    rfl
  obtain ⟨V, hV⟩ := exists_linearIsometry_of_inner_eq ptmul q dense_span_ptmul hq
  have hsurj : Function.Surjective V := by
    let R : Submodule ℂ (HilbertTensorPow H m ⊗̂ HilbertTensorPow H k) :=
      LinearMap.range V.toLinearMap
    have hR : IsClosed (R : Set (HilbertTensorPow H m ⊗̂ HilbertTensorPow H k)) :=
      V.isometry.isClosedEmbedding.isClosed_range
    have hall (v : HilbertTensorPow H m) (w : HilbertTensorPow H k) : tmul v w ∈ R := by
      refine tmul.bilinear_mem_of_dense_span dense_span_ptmul dense_span_ptmul hR ?_ v w
      rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
      let x : Fin n → H := Sum.elim v w ∘ s.symm
      refine ⟨ptmul x, (hV x).trans ?_⟩
      have h₁ : x ∘ f = v := by funext j; simp [x, ← hsl]
      have h₂ : x ∘ g = w := by funext l; simp [x, ← hsr]
      simp only [q, h₁, h₂]
    intro v
    refine closure_minimal (Submodule.span_le.mpr ?_) hR (dense_span_tmul v)
    rintro _ ⟨v, w, rfl⟩
    exact hall v w
  exact ⟨k, g, LinearIsometryEquiv.ofSurjective V hsurj, hg, hV⟩

/-- Operators on `m` copies act on `n` copies along an injection `f` of the slots, trivially in the
other slots, and filling the other slots with a unit vector intertwines the two actions. -/
private theorem exists_extendSlots {m : ℕ} (f : Fin m ↪ Fin n) :
    ∃ ι : (HilbertTensorPow H m →L[ℂ] HilbertTensorPow H m) →⋆ₐ[ℂ]
        (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n),
      IsNormalOn univ ι ∧ (∀ j a, ι (place j a) = place (f j) a) ∧
      ∀ (ω : H), ‖ω‖ = 1 → ∃ F : HilbertTensorPow H m →ₗᵢ[ℂ] HilbertTensorPow H n,
        (∀ v, F (ptmul v) = ptmul (Function.extend f v fun _ ↦ ω)) ∧
        ∀ T, ι T ∘L F.toContinuousLinearMap = F.toContinuousLinearMap ∘L T := by
  classical
  obtain ⟨k, g, V, hg, hV⟩ := exists_splitUnitary (H := H) f
  let ι : (HilbertTensorPow H m →L[ℂ] HilbertTensorPow H m) →⋆ₐ[ℂ]
      (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n) :=
    (StarAlgHom.ofClass V.symm.conjStarAlgEquiv).comp ampL
  have hι (T) (z : HilbertTensorPow H n) : ι T z = V.symm (ampL T (V z)) := rfl
  refine ⟨ι, isNormalOn_ampL.comp_clm V.symm.toContinuousLinearEquiv.toContinuousLinearMap
      V.toContinuousLinearEquiv.toContinuousLinearMap, fun j a ↦ ext_ptmul fun x ↦ ?_,
      fun ω hω ↦ ?_⟩
  · rw [hι, V.symm_apply_eq, hV, ampL_tmul, place_ptmul, place_ptmul, hV]
    congr 2
    · congr 1
      exact (Function.update_comp_eq_of_injective x f.injective j _).symm
    · funext l
      simp [Function.update_of_ne (hg l j)]
  · have hpt (v : Fin m → H) : V (ptmul (Function.extend f v fun _ ↦ ω)) =
        tmul (ptmul v) (ptmul fun _ : Fin k ↦ ω) := by
      rw [hV]
      congr 2
      · congr 1; funext j; exact f.injective.extend_apply v _ j
      · funext l
        exact Function.extend_apply' _ _ _ fun ⟨j, hj⟩ ↦ hg l j hj.symm
    obtain ⟨F, hF⟩ := exists_linearIsometry_of_inner_eq
      (ptmul : (Fin m → H) → HilbertTensorPow H m)
      (fun v ↦ (ptmul (Function.extend f v fun _ ↦ ω) : HilbertTensorPow H n))
      dense_span_ptmul (fun v w ↦ by
        rw [← V.inner_map_map, hpt, hpt, inner_tmul, inner_ptmul (fun _ : Fin k ↦ ω)]
        simp [inner_self_eq_norm_sq_to_K, hω])
    have hF' (z : HilbertTensorPow H m) : V (F z) = tmul z (ptmul fun _ : Fin k ↦ ω) := by
      have : (V.toContinuousLinearEquiv.toContinuousLinearMap ∘L F.toContinuousLinearMap) =
          (tmul (E := HilbertTensorPow H m) (F := HilbertTensorPow H k)).flip
            (ptmul fun _ : Fin k ↦ ω) := ext_ptmul fun v ↦ by
        change V (F (ptmul v)) = tmul (ptmul v) _
        rw [hF, hpt]
      exact DFunLike.congr_fun this z
    refine ⟨F, hF, fun T ↦ ContinuousLinearMap.ext fun z ↦ ?_⟩
    change ι T (F z) = F (T z)
    rw [hι, V.symm_apply_eq, hF', hF', ampL_tmul]


end amplification

/-! ### Extension and filling -/

/-- The action along an injection `f` of the slots: what acts in slot `j` acts in slot `f j`.
`db: tensor-slot-extension` -/
@[no_expose] def extendSlots {m : ℕ} (f : Fin m ↪ Fin n) :
    (HilbertTensorPow H m →L[ℂ] HilbertTensorPow H m) →⋆ₐ[ℂ]
      (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n) := (exists_extendSlots f).choose

/-- The extension along an injection is normal. `db: tensor-slot-extension` -/
theorem isNormalOn_extendSlots {m : ℕ} (f : Fin m ↪ Fin n) :
    IsNormalOn univ (extendSlots (H := H) f) := (exists_extendSlots f).choose_spec.1

/-- What acts in slot `j` acts in slot `f j`. `db: tensor-slot-extension` -/
@[simp] theorem extendSlots_place {m : ℕ} (f : Fin m ↪ Fin n) (j : Fin m) (a : H →L[ℂ] H) :
    extendSlots f (place j a) = place (f j) a := (exists_extendSlots f).choose_spec.2.1 j a

/-- Filling: `v j` goes to slot `f j`, and a unit vector goes to the other slots.
`db: tensor-slot-filling` -/
@[no_expose] def fillSlots {m : ℕ} (f : Fin m ↪ Fin n) (ω : H) (hω : ‖ω‖ = 1) :
    HilbertTensorPow H m →ₗᵢ[ℂ] HilbertTensorPow H n :=
  ((exists_extendSlots f).choose_spec.2.2 ω hω).choose

/-- Filling on product vectors. `db: tensor-slot-filling` -/
@[simp] theorem fillSlots_ptmul {m : ℕ} (f : Fin m ↪ Fin n) (ω : H) (hω : ‖ω‖ = 1) (v : Fin m → H) :
    fillSlots f ω hω (ptmul v) = ptmul (Function.extend f v fun _ ↦ ω) :=
  ((exists_extendSlots f).choose_spec.2.2 ω hω).choose_spec.1 v

/-- Example: filling the middle one of three slots. -/
example (ω v w : H) (hω : ‖ω‖ = 1) :
    fillSlots (Fin.succAboveEmb (1 : Fin 3)) ω hω (ptmul ![v, w]) = ptmul ![v, ω, w] := by
  rw [fillSlots_ptmul]
  congr 1
  funext i
  fin_cases i
  · exact (Fin.succAboveEmb (1 : Fin 3)).injective.extend_apply ![v, w] _ 0
  · exact Function.extend_apply' _ _ _ fun ⟨j, hj⟩ ↦ Fin.succAbove_ne _ _ hj
  · exact (Fin.succAboveEmb (1 : Fin 3)).injective.extend_apply ![v, w] _ 1

end HilbertTensorPow
end CftAnyons
