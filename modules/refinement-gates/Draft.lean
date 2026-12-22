import CftAnyons.Defs.PastedRepresentation
import CftAnyons.Defs.TwoCopyTransition
import CftAnyons.Defs.LocalImplementers
import CftAnyons.Defs.ShortArc
import CftAnyons.Results.Nets.ArcGeneration
import CftAnyons.ForMathlib.StrongConvergenceSpan
import CftAnyons.ForMathlib.InnerProductFamily

/-! Draft for `refinement-gates` (L38 §4). Not library code. No `sorry`; the lemmas that only the
source's route needs are in `SourceRoute.lean`. The headings name the module of each part. -/

set_option linter.unusedSectionVars false

open Set

namespace CftAnyons
open scoped HilbertTensor
open HilbertTensorPow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {n : ℕ}

/-! ## 1. Slots: `tensor-slot-extension` -/

namespace HilbertTensorPow

/-! ### Localisation and permutations -/

private noncomputable def allOp (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    VonNeumannAlgebra H where
  toStarSubalgebra := ⊤
  centralizer_centralizer' := univ_subset_iff.1 Set.subset_centralizer_centralizer

private theorem mem_allOp (a : H →L[ℂ] H) : a ∈ allOp H := StarSubalgebra.mem_top

/-- What commutes with all operators in two slots commutes with every pair placement there. -/
theorem commute_placePair_of_place {i j : Fin n} (h : i ≠ j)
    {C : HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n} (hi : ∀ a, Commute C (place i a))
    (hj : ∀ a, Commute C (place j a)) (T : H ⊗̂ H →L[ℂ] H ⊗̂ H) :
    Commute C (placePair i j h T) :=
  commute_placePair i j h (allOp H) (allOp H) (fun a _ ↦ hi a) (fun a _ ↦ hj a) T
    (mem_vonNeumannTensor_of_forall_mem mem_allOp mem_allOp T)

/-- Localisation: a gate on the slots `i, j` commutes with everything in another slot. -/
theorem commute_place_placePair {i j k : Fin n} (h : i ≠ j) (hi : k ≠ i) (hj : k ≠ j)
    (a : H →L[ℂ] H) (T : H ⊗̂ H →L[ℂ] H ⊗̂ H) : Commute (place k a) (placePair i j h T) :=
  commute_placePair_of_place h (fun b ↦ place_commute hi a b) (fun b ↦ place_commute hj a b) T

/-- Localisation: gates on disjoint pairs of slots commute. -/
theorem commute_placePair_placePair {i j k l : Fin n} (h : i ≠ j) (h' : k ≠ l) (hik : i ≠ k)
    (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (S T : H ⊗̂ H →L[ℂ] H ⊗̂ H) :
    Commute (placePair i j h S) (placePair k l h' T) :=
  commute_placePair_of_place h'
    (fun a ↦ (commute_place_placePair h hik.symm hjk.symm a S).symm)
    (fun a ↦ (commute_place_placePair h hil.symm hjl.symm a S).symm) T

/-- A permutation of the slots moves placements. -/
theorem permUnitary_conj_place (σ : Equiv.Perm (Fin n)) (k : Fin n) (a : H →L[ℂ] H) :
    (permUnitary (E := H) σ).conjStarAlgEquiv (place k a) = place (σ k) a := by
  ext z
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  have := congrArg (fun S : HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n ↦
    S ((permUnitary (E := H) σ).symm z)) (permUnitary_place σ k a)
  simpa using this

/-- A permutation of the slots moves pair placements. -/
theorem permUnitary_placePair (σ : Equiv.Perm (Fin n)) {i j : Fin n} (h : i ≠ j)
    (T : H ⊗̂ H →L[ℂ] H ⊗̂ H) :
    (permUnitary (E := H) σ).conjStarAlgEquiv (placePair i j h T) =
      placePair (σ i) (σ j) (σ.injective.ne h) T := by
  have hp := permUnitary_conj_place (H := H) σ
  have := eq_placePair (σ i) (σ j) (σ.injective.ne h)
    (φ := (StarAlgHom.ofClass ((permUnitary (E := H) σ).conjStarAlgEquiv)).comp (placePair i j h))
    fun a b ↦ by
      change (permUnitary (E := H) σ).conjStarAlgEquiv (placePair i j h (HilbertTensor.map a b)) = _
      rw [placePair_map, _root_.map_mul, hp, hp]
  exact DFunLike.congr_fun this T

/-! ### Products of placed operators and the tensor power of an operator -/

/-- A product of operators in distinct slots acts slot by slot. -/
private theorem prod_place_ptmul (a : Fin n → H →L[ℂ] H) (l : List (Fin n)) (hl : l.Nodup)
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

/-- The tensor power `a ⊗ … ⊗ a` of an operator. -/
noncomputable def map (n : ℕ) (a : H →L[ℂ] H) : HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n :=
  ((List.finRange n).map fun i ↦ place i a).prod

@[simp] theorem map_ptmul (a : H →L[ℂ] H) (v : Fin n → H) :
    map n a (ptmul v) = ptmul fun i ↦ a (v i) := by
  rw [map, prod_place_ptmul _ _ (List.nodup_finRange n)]
  simp

protected theorem map_one : map n (1 : H →L[ℂ] H) = 1 := ext_ptmul fun v ↦ by simp

protected theorem map_mul (a b : H →L[ℂ] H) : map n (a * b) = map n a * map n b :=
  ext_ptmul fun v ↦ by simp [mul_apply_eq_comp]

/-- Two vectors with the same inner products with all product vectors are equal. -/
private theorem ext_inner_ptmul {z w : HilbertTensorPow H n}
    (h : ∀ v, inner ℂ (ptmul v) z = inner ℂ (ptmul v) w) : z = w := by
  have : (innerSL ℂ z) = innerSL ℂ w := ext_ptmul fun v ↦ by
    simp only [innerSL_apply_apply]
    rw [← inner_conj_symm, h, inner_conj_symm]
  exact ext_inner_right ℂ fun u ↦ DFunLike.congr_fun this u

@[simp] theorem star_map (a : H →L[ℂ] H) : star (map n a) = map n (star a) :=
  ext_ptmul fun v ↦ ext_inner_ptmul fun w ↦ by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, map_ptmul,
      map_ptmul, inner_ptmul, inner_ptmul]
    exact Finset.prod_congr rfl fun i _ ↦ (ContinuousLinearMap.adjoint_inner_right _ _ _).symm

/-- The tensor power of an isometry is an isometry. -/
theorem norm_map_apply {a : H →L[ℂ] H} (ha : ∀ ξ, ‖a ξ‖ = ‖ξ‖) (z : HilbertTensorPow H n) :
    ‖map n a z‖ = ‖z‖ := by
  have h₁ : star a * a = 1 := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self a).1 ha
  refine (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).2 ?_ z
  change star (map n a) * map n a = 1
  rw [star_map, ← HilbertTensorPow.map_mul, h₁, HilbertTensorPow.map_one]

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

/-- The tensor powers of a strongly continuous family of unitaries are strongly continuous. -/
theorem continuous_map {X : Type*} [TopologicalSpace X] {u : X → unitary (H →L[ℂ] H)}
    (hu : ∀ ξ, Continuous fun s ↦ (u s : H →L[ℂ] H) ξ) (z : HilbertTensorPow H n) :
    Continuous fun s ↦ map n (u s : H →L[ℂ] H) z := by
  refine continuous_iff_continuousAt.2 fun s₀ ↦
    ContinuousLinearMap.tendsto_apply_of_bounded_of_dense_span dense_span_ptmul
      zero_le_two (Filter.Eventually.of_forall fun s ↦ ?_) ?_ z
  · linarith [norm_sub_le (map n (u s : H →L[ℂ] H)) (map n (u s₀ : H →L[ℂ] H)),
      norm_le_one (map_mem_unitary (n := n) (u s).2), norm_le_one (map_mem_unitary (n := n) (u s₀).2)]
  · rintro _ ⟨v, rfl⟩
    simp only [map_ptmul]
    exact (continuous_ptmul.comp (continuous_pi fun i ↦ hu (v i))).tendsto s₀

/-- Intertwining two slots with `a ⊗ a` is intertwining the whole power with its tensor power. -/
theorem placePair_mul_map {i j : Fin n} (h : i ≠ j) {a : H →L[ℂ] H} {T T' : H ⊗̂ H →L[ℂ] H ⊗̂ H}
    (hT : T * HilbertTensor.map a a = HilbertTensor.map a a * T') :
    placePair i j h T * map n a = map n a * placePair i j h T' := by
  classical
  let l := (List.finRange n).filter fun k ↦ k ≠ i ∧ k ≠ j
  let P := (l.map fun k ↦ place k a).prod
  have hP : map n a = placePair i j h (HilbertTensor.map a a) * P := ext_ptmul fun v ↦ by
    rw [map_ptmul, mul_apply_eq_comp, prod_place_ptmul _ _ ((List.nodup_finRange n).filter _),
      placePair_map, mul_apply_eq_comp, place_ptmul, place_ptmul]
    congr 1
    funext k
    by_cases hi : k = i
    · subst hi; simp [Function.update_of_ne h]
    · by_cases hj : k = j
      · subst hj; simp [Function.update_of_ne hi]
      · simp [hi, hj]
  have hc (T : H ⊗̂ H →L[ℂ] H ⊗̂ H) : Commute (placePair i j h T) P :=
    Commute.list_prod_right _ _ fun b hb ↦ by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hb
      have hk : k ≠ i ∧ k ≠ j := by simpa [l] using hk
      exact (commute_place_placePair h hk.1 hk.2 a T).symm
  rw [hP, ← mul_assoc, ← _root_.map_mul, hT, _root_.map_mul, mul_assoc, (hc T').eq, mul_assoc]

/-! ### The extension along an injection of the slots -/

section amp
open Filter Topology HilbertTensor
open scoped InnerProductSpace
variable {G F : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The amplification `T ↦ T ⊗ 1`. -/
private noncomputable def ampL : (G →L[ℂ] G) →⋆ₐ[ℂ] (G ⊗̂ F →L[ℂ] G ⊗̂ F) where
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


/-- Star homomorphisms, the first one normal, that agree on the operators of rank one between the
vectors of a total set are equal. -/
private theorem eq_of_rankOne {G K : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {φ ψ : (G →L[ℂ] G) →⋆ₐ[ℂ] (K →L[ℂ] K)} (hφ : IsNormalOn univ φ) {D : Set G}
    (hD : ∀ z, z ∈ closure (Submodule.span ℂ D : Set G))
    (h : ∀ x ∈ D, ∀ y ∈ D, φ (InnerProductSpace.rankOne ℂ x y) =
      ψ (InnerProductSpace.rankOne ℂ x y)) : φ = ψ := by
  classical
  let L (φ : (G →L[ℂ] G) →⋆ₐ[ℂ] (K →L[ℂ] K)) : (G →L[ℂ] G) →L[ℂ] (K →L[ℂ] K) :=
    LinearMap.mkContinuous φ.toAlgHom.toLinearMap 1
      fun T ↦ by simpa using NonUnitalStarAlgHom.norm_apply_le φ T
  let R (η : G) : G →L[ℂ] (G →L[ℂ] G) := ContinuousLinearMap.smulRightL ℂ G G (innerSL ℂ η)
  have hR (ξ η : G) : R η ξ = InnerProductSpace.rankOne ℂ ξ η := by ext; simp [R]
  have hstar (φ : (G →L[ℂ] G) →⋆ₐ[ℂ] (K →L[ℂ] K)) (ξ η : G) :
      φ (InnerProductSpace.rankOne ℂ ξ η) = star (φ (InnerProductSpace.rankOne ℂ η ξ)) := by
    rw [← map_star, ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]
  -- Equality on a total set of left vectors gives equality for all of them.
  have hext {η : G} (hη : ∀ x ∈ D, φ (InnerProductSpace.rankOne ℂ x η) =
      ψ (InnerProductSpace.rankOne ℂ x η)) (ξ : G) :
      φ (InnerProductSpace.rankOne ℂ ξ η) = ψ (InnerProductSpace.rankOne ℂ ξ η) := by
    let N : Submodule ℂ G := LinearMap.ker ((L φ).comp (R η) - (L ψ).comp (R η)).toLinearMap
    have hN : IsClosed (N : Set G) := ((L φ).comp (R η) - (L ψ).comp (R η)).isClosed_ker
    have hξ : ξ ∈ N := closure_minimal (Submodule.span_le.2 fun x hx ↦ by
      change φ (R η x) - ψ (R η x) = 0
      rw [hR, hη x hx, sub_self]) hN (hD ξ)
    have : φ (R η ξ) - ψ (R η ξ) = 0 := hξ
    rwa [hR, sub_eq_zero] at this
  have hall (ξ η : G) : φ (InnerProductSpace.rankOne ℂ ξ η) =
      ψ (InnerProductSpace.rankOne ℂ ξ η) := by
    refine hext (fun x hx ↦ ?_) ξ
    rw [hstar φ, hstar ψ, hext (fun y hy ↦ h y hy x hx)]
  refine StarAlgHom.ext fun T ↦ ContinuousLinearMap.ext fun z ↦ ?_
  let P (s : Finset G) : G →L[ℂ] G := (Submodule.span ℂ (s : Set G)).starProjection
  have hP (s : Finset G) (S : G →L[ℂ] G) : φ (S * P s) = ψ (S * P s) := by
    let b := stdOrthonormalBasis ℂ (Submodule.span ℂ (s : Set G))
    have hs : S * P s = ∑ k, InnerProductSpace.rankOne ℂ (S (b k)) (b k : G) := by
      change S * Submodule.starProjection _ = _
      rw [b.starProjection_eq_sum_rankOne, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ext; simp
    rw [hs, map_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hall _ _
  have hlim : Tendsto (fun s ↦ φ (P s) z) atTop (𝓝 (φ 1 z)) := by
    refine hφ.tendsto_apply (r := 1) (Eventually.of_forall fun s ↦ ⟨mem_univ _,
      Submodule.starProjection_norm_le _⟩) ⟨mem_univ _, ContinuousLinearMap.norm_id_le⟩
      (fun ξ ↦ tendsto_const_nhds.congr' ?_) z
    filter_upwards [eventually_ge_atTop {ξ}] with s hs
    exact (Submodule.starProjection_eq_self_iff.mpr
      (Submodule.subset_span (hs (Finset.mem_singleton_self ξ)))).symm
  have hzero (s : Finset G) : φ T (φ (P s) z) = ψ T (φ (P s) z) := by
    have h₁ : φ (P s) = ψ (P s) := by simpa using hP s 1
    have h₂ := hP s T
    rw [_root_.map_mul, _root_.map_mul, ← h₁] at h₂
    exact DFunLike.congr_fun h₂ z
  have := tendsto_nhds_unique (((φ T).continuous.tendsto _).comp hlim)
    ((((ψ T).continuous.tendsto _).comp hlim).congr fun s ↦ (hzero s).symm)
  simpa using this

/-- The operator of rank one between two product vectors is a product of placed operators. -/
private theorem rankOne_ptmul (x y : Fin n → H) : InnerProductSpace.rankOne ℂ (ptmul x) (ptmul y) =
    ((List.finRange n).map fun i ↦ place i (InnerProductSpace.rankOne ℂ (x i) (y i))).prod :=
  ext_ptmul fun v ↦ ext_inner_ptmul fun w ↦ by
    rw [prod_place_ptmul _ _ (List.nodup_finRange n)]
    simp [InnerProductSpace.rankOne_apply, inner_smul_right, Finset.prod_mul_distrib]

end amp

/-- The action along an injection `f` of the slots: what acts in slot `j` acts in slot `f j`. -/
noncomputable def extendSlots {m : ℕ} (f : Fin m ↪ Fin n) :
    (HilbertTensorPow H m →L[ℂ] HilbertTensorPow H m) →⋆ₐ[ℂ]
      (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n) := (exists_extendSlots f).choose

theorem isNormalOn_extendSlots {m : ℕ} (f : Fin m ↪ Fin n) :
    IsNormalOn univ (extendSlots (H := H) f) := (exists_extendSlots f).choose_spec.1

@[simp] theorem extendSlots_place {m : ℕ} (f : Fin m ↪ Fin n) (j : Fin m) (a : H →L[ℂ] H) :
    extendSlots f (place j a) = place (f j) a := (exists_extendSlots f).choose_spec.2.1 j a

/-- The extension is the only unital star homomorphism with its values on placed operators;
normality need not be assumed. -/
theorem eq_extendSlots {m : ℕ} (f : Fin m ↪ Fin n)
    {φ : (HilbertTensorPow H m →L[ℂ] HilbertTensorPow H m) →⋆ₐ[ℂ]
      (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (hφ : ∀ j a, φ (place j a) = place (f j) a) : φ = extendSlots f := by
  refine (eq_of_rankOne (isNormalOn_extendSlots f) dense_span_ptmul ?_).symm
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  rw [rankOne_ptmul, map_list_prod, map_list_prod, List.map_map, List.map_map]
  congr 2
  funext i
  change extendSlots f (place i _) = φ (place i _)
  rw [extendSlots_place, hφ]

theorem extendSlots_placePair {m : ℕ} (f : Fin m ↪ Fin n) {i j : Fin m} (h : i ≠ j)
    (T : H ⊗̂ H →L[ℂ] H ⊗̂ H) :
    extendSlots f (placePair i j h T) = placePair (f i) (f j) (f.injective.ne h) T :=
  congrArg (fun φ ↦ φ T) (eq_placePair (f i) (f j) (f.injective.ne h)
    (φ := (extendSlots f).comp (placePair i j h)) fun a b ↦ by
      change extendSlots f (placePair i j h (HilbertTensor.map a b)) = _
      rw [placePair_map, _root_.map_mul, extendSlots_place, extendSlots_place])

/-- Filling: `v j` goes to slot `f j`, and a unit vector goes to the other slots. -/
noncomputable def fillSlots {m : ℕ} (f : Fin m ↪ Fin n) (ω : H) (hω : ‖ω‖ = 1) :
    HilbertTensorPow H m →ₗᵢ[ℂ] HilbertTensorPow H n :=
  ((exists_extendSlots f).choose_spec.2.2 ω hω).choose

@[simp] theorem fillSlots_ptmul {m : ℕ} (f : Fin m ↪ Fin n) (ω : H) (hω : ‖ω‖ = 1) (v : Fin m → H) :
    fillSlots f ω hω (ptmul v) = ptmul (Function.extend f v fun _ ↦ ω) :=
  ((exists_extendSlots f).choose_spec.2.2 ω hω).choose_spec.1 v

/-- Filling intertwines an operator with its extension. -/
theorem extendSlots_fillSlots {m : ℕ} (f : Fin m ↪ Fin n) (ω : H) (hω : ‖ω‖ = 1)
    (T : HilbertTensorPow H m →L[ℂ] HilbertTensorPow H m) :
    extendSlots f T ∘L (fillSlots f ω hω).toContinuousLinearMap =
      (fillSlots f ω hω).toContinuousLinearMap ∘L T :=
  ((exists_extendSlots f).choose_spec.2.2 ω hω).choose_spec.2 T

/-- Padding is filling of one slot. -/
theorem fillSlots_succAbove (k : Fin (n + 1)) (ω : H) (hω : ‖ω‖ = 1) :
    fillSlots k.succAboveEmb ω hω = pad ω hω k := by
  have : (fillSlots k.succAboveEmb ω hω).toContinuousLinearMap =
      (pad ω hω k).toContinuousLinearMap := ext_ptmul fun v ↦ by
    change fillSlots _ ω hω (ptmul v) = pad ω hω k (ptmul v)
    rw [fillSlots_ptmul, pad_ptmul]
    congr 1
    ext m
    rcases Fin.eq_self_or_eq_succAbove k m with rfl | ⟨j, rfl⟩
    · rw [Fin.insertNth_apply_same, Function.extend_apply']
      rintro ⟨j, hj⟩
      exact Fin.succAbove_ne _ _ hj
    · rw [Fin.insertNth_apply_succAbove]
      exact k.succAboveEmb.injective.extend_apply v _ j
  exact LinearIsometry.ext fun z ↦ DFunLike.congr_fun this z

/-- Filling with a fixed vector of `a` intertwines the tensor powers of `a`. -/
theorem map_fillSlots {m : ℕ} (f : Fin m ↪ Fin n) {ω : H} (hω : ‖ω‖ = 1) {a : H →L[ℂ] H}
    (ha : a ω = ω) : map n a ∘L (fillSlots f ω hω).toContinuousLinearMap =
      (fillSlots f ω hω).toContinuousLinearMap ∘L map m a := ext_ptmul fun v ↦ by
  change map n a (fillSlots f ω hω (ptmul v)) = fillSlots f ω hω (map m a (ptmul v))
  rw [fillSlots_ptmul, map_ptmul, map_ptmul, fillSlots_ptmul]
  congr 1
  funext i
  by_cases hi : ∃ j, f j = i
  · obtain ⟨j, rfl⟩ := hi
    rw [f.injective.extend_apply, f.injective.extend_apply]
  · rw [Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hi, ha]

/-- Example: the tensor powers of the identity, and filling two slots of three. -/
example (ω v w : H) (hω : ‖ω‖ = 1) :
    fillSlots (Fin.succAboveEmb (1 : Fin 3)) ω hω (ptmul ![v, w]) = ptmul ![v, ω, w] := by
  rw [fillSlots_succAbove, pad_ptmul]
  congr 1
  funext i
  fin_cases i <;> rfl

end HilbertTensorPow

/-! ## 2. Gates between transitions: `transition-gate-rules` -/

/-- The gate `W' W*` that turns the transition `W` into the transition `W'`. -/
noncomputable def transitionGate (W W' : H ≃ₗᵢ[ℂ] H ⊗̂ H) : unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H) :=
  Unitary.linearIsometryEquiv.symm (W.symm.trans W')

theorem transitionGate_apply (W W' : H ≃ₗᵢ[ℂ] H ⊗̂ H) (z : H ⊗̂ H) :
    (transitionGate W W' : H ⊗̂ H →L[ℂ] H ⊗̂ H) z = W' (W.symm z) := rfl

theorem transitionGate_self (W : H ≃ₗᵢ[ℂ] H ⊗̂ H) : transitionGate W W = 1 := by
  apply Subtype.ext
  ext z
  simp [transitionGate_apply]

/-- Gates compose: the result depends on the last transition only. -/
theorem transitionGate_mul (W W' W'' : H ≃ₗᵢ[ℂ] H ⊗̂ H) :
    transitionGate W' W'' * transitionGate W W' = transitionGate W W'' := by
  apply Subtype.ext
  ext z
  simp [transitionGate_apply]

/-- The gate conjugates one transition into the other, on all operators. -/
theorem transitionGate_mul_conj (W W' : H ≃ₗᵢ[ℂ] H ⊗̂ H) (a : H →L[ℂ] H) :
    (transitionGate W W' : H ⊗̂ H →L[ℂ] H ⊗̂ H) * W.conjStarAlgEquiv a =
      W'.conjStarAlgEquiv a * (transitionGate W W' : H ⊗̂ H →L[ℂ] H ⊗̂ H) := by
  ext z
  simp [transitionGate_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]

/-- The gates of a covariant family of transitions are covariant, with no choice of phases. -/
theorem transitionGate_covariant (u : unitary (H →L[ℂ] H)) {W W' Wu Wu' : H ≃ₗᵢ[ℂ] H ⊗̂ H}
    (h : ∀ ξ, Wu ((u : H →L[ℂ] H) ξ) =
      HilbertTensor.map (u : H →L[ℂ] H) (u : H →L[ℂ] H) (W ξ))
    (h' : ∀ ξ, Wu' ((u : H →L[ℂ] H) ξ) =
      HilbertTensor.map (u : H →L[ℂ] H) (u : H →L[ℂ] H) (W' ξ)) :
    (transitionGate Wu Wu' : H ⊗̂ H →L[ℂ] H ⊗̂ H) * HilbertTensor.map (u : H →L[ℂ] H) u =
      HilbertTensor.map (u : H →L[ℂ] H) u * (transitionGate W W' : H ⊗̂ H →L[ℂ] H ⊗̂ H) := by
  ext z
  obtain ⟨ξ, rfl⟩ := W.surjective z
  change Wu' (Wu.symm (HilbertTensor.map _ _ (W ξ))) = HilbertTensor.map _ _ (W' (W.symm (W ξ)))
  rw [← h, Wu.symm_apply_apply, h', W.symm_apply_apply]

/-- Absorption of a fresh copy: the spatial split gives it, no type III algebra is needed. -/
theorem CircleNet.HasSpatialSplit.exists_absorb {A : CircleNet H} (hS : A.HasSpatialSplit)
    (I₁ I₂ : ProperArc)
    (hd : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ)))) :
    ∃ S : H ≃ₗᵢ[ℂ] H ⊗̂ H, ∀ a ∈ A.algebras I₁, S.conjStarAlgEquiv a = HilbertTensor.map a 1 := by
  obtain ⟨S, h⟩ := hS I₁ I₂ hd
  exact ⟨S, fun a ha ↦ by simpa using h a ha 1 (one_mem _)⟩

/-- The absorption can be chosen covariant under the rotations, with one choice at `0`. -/
theorem CircleNet.HasSpatialSplit.exists_absorb_family {A : CircleNet H} (hS : A.HasSpatialSplit)
    {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R) :
    ∃ S : ℝ → (H ≃ₗᵢ[ℂ] H ⊗̂ H),
      (∀ x, ∀ a ∈ A.algebras (.ofTurnIoo (x - 1 / 8) (x + 1 / 8) (by linarith) (by linarith)),
        (S x).conjStarAlgEquiv a = HilbertTensor.map a 1) ∧
      ∀ u x ξ, S (x + u) ((R u : H →L[ℂ] H) ξ) =
        HilbertTensor.map (R u : H →L[ℂ] H) (R u : H →L[ℂ] H) (S x ξ) := by
  obtain ⟨S₀, h₀⟩ := hS.exists_absorb
    (.ofTurnIoo (0 - 1 / 8) (0 + 1 / 8) (by norm_num) (by norm_num))
    (.ofTurnIoo (1 / 4) (1 / 2) (by norm_num) (by norm_num)) (by
      rw [ProperArc.closure_ofTurnIoo, ProperArc.closure_ofTurnIoo]
      refine disjoint_left.2 ?_
      rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, he⟩
      have := circleTurnPoint_injOn_Ico (0 - 1 / 8) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        ⟨hs.1, by linarith [hs.2]⟩ he
      linarith [hs.2, ht.1])
  let RR (x : ℝ) : unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H) :=
    ⟨HilbertTensor.map (R x : H →L[ℂ] H) (R x : H →L[ℂ] H),
      HilbertTensor.map_mem_unitary (R x).2 (R x).2⟩
  let S (x : ℝ) : H ≃ₗᵢ[ℂ] H ⊗̂ H :=
    ((Unitary.linearIsometryEquiv (R x)).symm.trans S₀).trans (Unitary.linearIsometryEquiv (RR x))
  have hSR (x : ℝ) (ξ : H) : S x ((R x : H →L[ℂ] H) ξ) =
      HilbertTensor.map (R x : H →L[ℂ] H) (R x : H →L[ℂ] H) (S₀ ξ) := by
    change (RR x).val (S₀ ((Unitary.linearIsometryEquiv (R x)).symm
      (Unitary.linearIsometryEquiv (R x) ξ))) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  have hsurj (x : ℝ) (ξ : H) : ∃ η, (R x : H →L[ℂ] H) η = ξ :=
    (Unitary.linearIsometryEquiv (R x)).surjective ξ
  refine ⟨S, fun x a ha ↦ ?_, fun u x ξ ↦ ?_⟩
  · have hc := hR.covariant x (.ofTurnIoo (0 - 1 / 8) (0 + 1 / 8) (by norm_num) (by norm_num))
    have hI : mobiusRot (2 * Real.pi * x) •
        ProperArc.ofTurnIoo (0 - 1 / 8) (0 + 1 / 8) (by norm_num) (by norm_num) =
        .ofTurnIoo (x - 1 / 8) (x + 1 / 8) (by linarith) (by linarith) := by
      rw [ProperArc.mobiusRot_smul_ofTurnIoo]
      apply ProperArc.ext
      simp only [ProperArc.coe_ofTurnIoo]
      congr 2 <;> ring
    rw [hI] at hc
    obtain ⟨b, hb, rfl⟩ := hc.symm.subset ha
    ext z
    obtain ⟨ξ, rfl⟩ := (S x).surjective z
    obtain ⟨η, rfl⟩ := hsurj x ξ
    have h₁ := congrArg (fun T : H ⊗̂ H →L[ℂ] H ⊗̂ H ↦ T (S₀ η)) (h₀ b hb)
    have h₂ : star (R x : H →L[ℂ] H) ((R x : H →L[ℂ] H) η) = η :=
      congrArg (fun T : H →L[ℂ] H ↦ T η) (Unitary.star_mul_self_of_mem (R x).2)
    simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      LinearIsometryEquiv.symm_apply_apply] at h₁ ⊢
    change S x ((R x : H →L[ℂ] H) (b (star (R x : H →L[ℂ] H) ((R x : H →L[ℂ] H) η)))) = _
    rw [h₂, hSR, hSR, h₁]
    have hRs : (R x : H →L[ℂ] H) * b * star (R x : H →L[ℂ] H) * (R x : H →L[ℂ] H) =
        (R x : H →L[ℂ] H) * b := by
      rw [mul_assoc, Unitary.star_mul_self_of_mem (R x).2, mul_one]
    have := congrArg (fun T : H ⊗̂ H →L[ℂ] H ⊗̂ H ↦ T (S₀ η))
      (show HilbertTensor.map ((R x : H →L[ℂ] H) * b * star (R x : H →L[ℂ] H)) 1 *
          HilbertTensor.map (R x : H →L[ℂ] H) (R x : H →L[ℂ] H) =
        HilbertTensor.map (R x : H →L[ℂ] H) (R x : H →L[ℂ] H) * HilbertTensor.map b 1 from
        HilbertTensor.ext_tmul fun y y' ↦ by
          have := congrArg (fun T : H →L[ℂ] H ↦ T y) hRs
          simp only [mul_apply_eq_comp] at this
          simp [mul_apply_eq_comp, this])
    exact this.symm
  · obtain ⟨η, rfl⟩ := hsurj x ξ
    have hadd : (R u : H →L[ℂ] H) ((R x : H →L[ℂ] H) η) = (R (x + u) : H →L[ℂ] H) η := by
      rw [add_comm, hR.map_add]; rfl
    rw [hadd, hSR, hSR]
    refine congrArg (fun T : H ⊗̂ H →L[ℂ] H ⊗̂ H ↦ T (S₀ η)) (HilbertTensor.ext_tmul
      (f := HilbertTensor.map (R (x + u) : H →L[ℂ] H) (R (x + u) : H →L[ℂ] H))
      (g := HilbertTensor.map (R u : H →L[ℂ] H) (R u : H →L[ℂ] H) ∘L
        HilbertTensor.map (R x : H →L[ℂ] H) (R x : H →L[ℂ] H)) fun y y' ↦ ?_)
    rw [add_comm, hR.map_add]
    simp [mul_apply_eq_comp]

/-! ### Strong continuity in the cut -/

private theorem continuous_apply_of_norm_le_one {X E F : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {T : X → E →L[ℂ] F}
    (hT : ∀ x, ‖T x‖ ≤ 1) (hc : ∀ z, Continuous fun x ↦ T x z) {v : X → E} (hv : Continuous v) :
    Continuous fun x ↦ T x (v x) := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h₁ : Filter.Tendsto (fun x ↦ ‖v x - v x₀‖ + ‖T x (v x₀) - T x₀ (v x₀)‖) (nhds x₀)
      (nhds 0) := by
    have a := tendsto_iff_norm_sub_tendsto_zero.1 (hv.tendsto x₀)
    have b := tendsto_iff_norm_sub_tendsto_zero.1 ((hc (v x₀)).tendsto x₀)
    simpa using a.add b
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) h₁
  calc ‖T x (v x) - T x₀ (v x₀)‖ = ‖T x (v x - v x₀) + (T x (v x₀) - T x₀ (v x₀))‖ := by
        rw [map_sub]; abel_nf
    _ ≤ ‖T x (v x - v x₀)‖ + ‖T x (v x₀) - T x₀ (v x₀)‖ := norm_add_le _ _
    _ ≤ _ := by
      gcongr
      exact ((T x).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hT x))

section covariant
variable {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R)
  {S : ℝ → (H ≃ₗᵢ[ℂ] H ⊗̂ H)}
  (hS : ∀ u x ξ, S (x + u) ((R u : H →L[ℂ] H) ξ) =
    HilbertTensor.map (R u : H →L[ℂ] H) (R u : H →L[ℂ] H) (S x ξ))
include hR

private theorem norm_R_le (x : ℝ) : ‖(R x : H →L[ℂ] H)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by
    rw [one_mul]; exact ((Unitary.linearIsometryEquiv (R x)).norm_map ξ).le

private theorem norm_RR_le (x : ℝ) : ‖HilbertTensor.map (R x : H →L[ℂ] H) (R x : H →L[ℂ] H)‖ ≤ 1 :=
  (HilbertTensor.norm_map_le _ _).trans (by
    simpa using mul_le_mul (norm_R_le hR x) (norm_R_le hR x) (norm_nonneg _) zero_le_one)

private theorem R_mul (x : ℝ) (ξ : H) : (R x : H →L[ℂ] H) ((R (-x) : H →L[ℂ] H) ξ) = ξ := by
  have h : R x * R (-x) = 1 := by rw [← hR.map_add, add_neg_cancel, hR.map_zero]
  exact congrArg (fun T : unitary (H →L[ℂ] H) ↦ (T : H →L[ℂ] H) ξ) h

private theorem continuous_RR (z : H ⊗̂ H) :
    Continuous fun x ↦ HilbertTensor.map (R x : H →L[ℂ] H) (R x : H →L[ℂ] H) z := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦
    ContinuousLinearMap.tendsto_apply_of_bounded_of_dense_span HilbertTensor.dense_span_tmul
      zero_le_two (Filter.Eventually.of_forall fun x ↦ ?_) ?_ z
  · linarith [norm_sub_le (HilbertTensor.map (R x : H →L[ℂ] H) (R x : H →L[ℂ] H))
      (HilbertTensor.map (R x₀ : H →L[ℂ] H) (R x₀ : H →L[ℂ] H)), norm_RR_le hR x, norm_RR_le hR x₀]
  · rintro _ ⟨a, b, rfl⟩
    simp only [HilbertTensor.map_tmul]
    exact (((HilbertTensor.tmul (E := H) (F := H)).continuous.comp (hR.continuous a)).clm_apply
      (hR.continuous b)).tendsto x₀

include hS

/-- A covariant family is given by its member at `0`. -/
theorem covariant_apply (x : ℝ) (ξ : H) : S x ξ =
    HilbertTensor.map (R x : H →L[ℂ] H) (R x : H →L[ℂ] H) (S 0 ((R (-x) : H →L[ℂ] H) ξ)) := by
  rw [← hS, zero_add, R_mul hR]

/-- A covariant family has period one. -/
theorem covariant_periodic (x : ℝ) : S (x + 1) = S x := by
  ext ξ
  have := hS 1 x ξ
  rw [hR.map_one] at this
  simpa using this

/-- A covariant family is strongly continuous. No measurable choice is involved. -/
theorem continuous_covariant (ξ : H) : Continuous fun x ↦ S x ξ := by
  simp only [covariant_apply hR hS _ ξ]
  exact continuous_apply_of_norm_le_one (norm_RR_le hR) (continuous_RR hR)
    ((S 0).continuous.comp ((hR.continuous ξ).comp continuous_neg))

/-- The inverses of a covariant family are strongly continuous. -/
theorem continuous_covariant_symm (z : H ⊗̂ H) : Continuous fun x ↦ (S x).symm z := by
  have h (x : ℝ) : (S x).symm z = (R x : H →L[ℂ] H) ((S 0).symm
      (HilbertTensor.map (R (-x) : H →L[ℂ] H) (R (-x) : H →L[ℂ] H) z)) := by
    rw [LinearIsometryEquiv.symm_apply_eq]
    have h₁ := hS x 0 ((S 0).symm
      (HilbertTensor.map (R (-x) : H →L[ℂ] H) (R (-x) : H →L[ℂ] H) z))
    rw [zero_add, LinearIsometryEquiv.apply_symm_apply] at h₁
    rw [h₁]
    have h₂ : HilbertTensor.map (R x : H →L[ℂ] H) (R x : H →L[ℂ] H) ∘L
        HilbertTensor.map (R (-x) : H →L[ℂ] H) (R (-x) : H →L[ℂ] H) = 1 :=
      HilbertTensor.ext_tmul fun a b ↦ by simp [R_mul hR]
    exact (congrArg (fun T : H ⊗̂ H →L[ℂ] H ⊗̂ H ↦ T z) h₂).symm
  simp only [h]
  exact continuous_apply_of_norm_le_one (norm_R_le hR) (fun ξ ↦ hR.continuous ξ)
    ((S 0).symm.continuous.comp ((continuous_RR hR z).comp continuous_neg))

/-- The gate from one covariant family to another is strongly continuous in both cuts. -/
theorem continuous_transitionGate {S' : ℝ → (H ≃ₗᵢ[ℂ] H ⊗̂ H)}
    (hS' : ∀ u x ξ, S' (x + u) ((R u : H →L[ℂ] H) ξ) =
      HilbertTensor.map (R u : H →L[ℂ] H) (R u : H →L[ℂ] H) (S' x ξ)) (z : H ⊗̂ H) :
    Continuous fun p : ℝ × ℝ ↦ (transitionGate (S p.1) (S' p.2)).val z :=
  continuous_apply_of_norm_le_one (T := fun p : ℝ × ℝ ↦
      ((S' p.2).toContinuousLinearEquiv : H →L[ℂ] H ⊗̂ H))
    (fun p ↦ (S' p.2).toLinearIsometry.norm_toContinuousLinearMap_le)
    (fun ξ ↦ (continuous_covariant hR hS' ξ).comp continuous_snd)
    ((continuous_covariant_symm hR hS z).comp continuous_fst)

end covariant

/-! ## 3. Gates in a power -/

section gate
variable {W W' : H ≃ₗᵢ[ℂ] H ⊗̂ H} {i j : Fin n} (h : i ≠ j)

private theorem placeGate_star_mul : star (placePair i j h (transitionGate W W' : H ⊗̂ H →L[ℂ] H ⊗̂ H)) *
    placePair i j h (transitionGate W W' : H ⊗̂ H →L[ℂ] H ⊗̂ H) = 1 := by
  rw [← map_star, ← _root_.map_mul, Unitary.coe_star_mul_self, _root_.map_one]

private theorem placeGate_mul_star : placePair i j h (transitionGate W W' : H ⊗̂ H →L[ℂ] H ⊗̂ H) *
    star (placePair i j h (transitionGate W W' : H ⊗̂ H →L[ℂ] H ⊗̂ H)) = 1 := by
  rw [← map_star, ← _root_.map_mul, Unitary.mul_star_self_of_mem (transitionGate W W').2, _root_.map_one]

/-- The placed gate as a unitary. -/
private noncomputable def placeGate (W W' : H ≃ₗᵢ[ℂ] H ⊗̂ H) :
    unitary (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n) :=
  ⟨placePair i j h (transitionGate W W' : H ⊗̂ H →L[ℂ] H ⊗̂ H),
    placeGate_star_mul h, placeGate_mul_star h⟩

private theorem conj_of_commute {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (G : unitary (K →L[ℂ] K)) {T T' : K →L[ℂ] K}
    (hc : (G : K →L[ℂ] K) * T = T' * G) : (G : K →L[ℂ] K) * T * star (G : K →L[ℂ] K) = T' := by
  rw [hc, mul_assoc, Unitary.mul_star_self_of_mem G.2, mul_one]

/-- The gate takes the first transition to the second, in a power. -/
private theorem placeGate_mul (a : H →L[ℂ] H) :
    (placeGate h W W').val * placePair i j h (W.conjStarAlgEquiv a) =
      placePair i j h (W'.conjStarAlgEquiv a) * (placeGate h W W').val := by
  change placePair i j h _ * _ = _ * placePair i j h _
  rw [← _root_.map_mul, transitionGate_mul_conj, _root_.map_mul]

/-- What both transitions take to the first copy commutes with the gate in the first slot. -/
private theorem commute_placeGate_left {e : H →L[ℂ] H} (h₁ : W.conjStarAlgEquiv e = HilbertTensor.map e 1)
    (h₂ : W'.conjStarAlgEquiv e = HilbertTensor.map e 1) :
    Commute (placeGate h W W').val (place i e) := by
  have := placeGate_mul (W := W) (W' := W') h e
  rw [h₁, h₂, placePair_map, _root_.map_one, mul_one] at this
  exact this

/-- What both transitions take to the second copy commutes with the gate in the second slot. -/
private theorem commute_placeGate_right {e : H →L[ℂ] H} (h₁ : W.conjStarAlgEquiv e = HilbertTensor.map 1 e)
    (h₂ : W'.conjStarAlgEquiv e = HilbertTensor.map 1 e) :
    Commute (placeGate h W W').val (place j e) := by
  have := placeGate_mul (W := W) (W' := W') h e
  rw [h₁, h₂, placePair_map, _root_.map_one, one_mul] at this
  exact this

private theorem commute_placeGate_other {k : Fin n} (hi : k ≠ i) (hj : k ≠ j) (e : H →L[ℂ] H) :
    Commute (placeGate h W W').val (place k e) :=
  (commute_place_placePair h hi hj e _).symm

end gate

/-! ### Products of placed gates -/

section products
variable {ι : Type*} {p q : ι → Fin n} (hpq : ∀ i, p i ≠ q i)

private theorem placeGate_mem {i j : Fin n} (h : i ≠ j) (W W' : H ≃ₗᵢ[ℂ] H ⊗̂ H) :
    placePair i j h (transitionGate W W').val ∈
      unitary (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n) := (placeGate h W W').2

/-- A product of placed gates is unitary. -/
theorem prod_gates_mem_unitary (V V' : ι → H ≃ₗᵢ[ℂ] H ⊗̂ H) (l : List ι) :
    (l.map fun i ↦ placePair (p i) (q i) (hpq i) (transitionGate (V i) (V' i)).val).prod ∈
      unitary (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n) :=
  Submonoid.list_prod_mem _ fun b hb ↦ by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
    exact placeGate_mem _ _ _

/-- If a unitary `u` carries the transitions `V, V'` to `Vu, Vu'`, its tensor power carries every
product of placed gates to the product of the new gates. -/
theorem prod_gates_covariant (u : unitary (H →L[ℂ] H)) {V V' Vu Vu' : ι → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    (h : ∀ i ξ, Vu i ((u : H →L[ℂ] H) ξ) =
      HilbertTensor.map (u : H →L[ℂ] H) (u : H →L[ℂ] H) (V i ξ))
    (h' : ∀ i ξ, Vu' i ((u : H →L[ℂ] H) ξ) =
      HilbertTensor.map (u : H →L[ℂ] H) (u : H →L[ℂ] H) (V' i ξ)) (l : List ι) :
    (l.map fun i ↦ placePair (p i) (q i) (hpq i) (transitionGate (Vu i) (Vu' i)).val).prod *
        HilbertTensorPow.map n (u : H →L[ℂ] H) =
      HilbertTensorPow.map n (u : H →L[ℂ] H) *
        (l.map fun i ↦ placePair (p i) (q i) (hpq i) (transitionGate (V i) (V' i)).val).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_assoc, ih, ← mul_assoc,
      placePair_mul_map _ (transitionGate_covariant u (h i) (h' i)), mul_assoc]

/-- A product of placed gates is strongly continuous in a parameter in which every gate is. -/
theorem continuous_prod_gates {X : Type*} [TopologicalSpace X] {V V' : X → ι → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    (hc : ∀ i z, Continuous fun s ↦ (transitionGate (V s i) (V' s i)).val z) (l : List ι)
    (z : HilbertTensorPow H n) : Continuous fun s ↦
      (l.map fun i ↦ placePair (p i) (q i) (hpq i) (transitionGate (V s i) (V' s i)).val).prod z := by
  induction l with
  | nil => simpa using continuous_const
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    have hm (s : X) := placeGate_mem (n := n) (hpq i) (V s i) (V' s i)
    refine continuous_apply_of_norm_le_one (T := fun s ↦ placePair (p i) (q i) (hpq i)
      (transitionGate (V s i) (V' s i)).val) (fun s ↦ norm_le_one (hm s)) (fun w ↦ ?_) ih
    refine continuous_iff_continuousAt.2 fun s₀ ↦ ?_
    exact (isNormalOn_placePair (E := H) _ _ (hpq i)).tendsto_apply (r := 1)
      (a := fun s ↦ (transitionGate (V s i) (V' s i)).val)
      (b := (transitionGate (V s₀ i) (V' s₀ i)).val)
      (Filter.Eventually.of_forall fun s ↦ ⟨mem_univ _, norm_le_one (transitionGate _ _).2⟩)
      ⟨mem_univ _, norm_le_one (transitionGate _ _).2⟩ (fun ξ ↦ (hc i ξ).tendsto s₀) w

end products

/-! ## 3. Change of cuts: `cut-change` -/

namespace CircleNet
variable {A : CircleNet H}

/-- Arcs one turn apart are equal. -/
private theorem image_shift (a b : ℝ) :
    circleTurnPoint '' Ioo (a + 1) (b + 1) = circleTurnPoint '' Ioo a b := by
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, circleTurnPoint_periodic.sub_eq t⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t + 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, circleTurnPoint_periodic t⟩

private theorem sub_one_ne' [NeZero n] (hn : 2 ≤ n) (i : Fin n) : i - 1 ≠ i := fun he ↦ by
  have h₁ : (1 : Fin n) = 0 := by simpa using sub_eq_self.1 he
  have := congrArg Fin.val h₁
  rw [Fin.val_zero, Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega)] at this
  omega

private theorem IsTwoCopyTransition.left_of_subset {x r : ℝ} {h₀ : 0 < r} {h₁ : r < 1 / 8}
    {W : H ≃ₗᵢ[ℂ] H ⊗̂ H} (hW : A.IsTwoCopyTransition x r h₀ h₁ W) {I : ProperArc}
    (hI : (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo (x - 1 / 8) (x - r)) {a : H →L[ℂ] H}
    (ha : a ∈ A.algebras I) : W.conjStarAlgEquiv a = HilbertTensor.map a 1 :=
  hW.left a (A.algebras.monotone hI ha)

private theorem IsTwoCopyTransition.right_of_subset {x r : ℝ} {h₀ : 0 < r} {h₁ : r < 1 / 8}
    {W : H ≃ₗᵢ[ℂ] H ⊗̂ H} (hW : A.IsTwoCopyTransition x r h₀ h₁ W) {I : ProperArc}
    (hI : (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo (x + r) (x + 1 / 8)) {a : H →L[ℂ] H}
    (ha : a ∈ A.algebras I) : W.conjStarAlgEquiv a = HilbertTensor.map 1 a :=
  hW.right a (A.algebras.monotone hI ha)

private theorem val_add_one' {m : ℕ} [NeZero m] (a : Fin m) :
    (a + 1).val = if a.val + 1 < m then a.val + 1 else 0 := by
  rw [Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.add_mod_mod]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show a.val + 1 = m by omega, Nat.mod_self]

variable [NeZero n] {x r : Fin n → ℝ} {W : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}

private theorem placePair_congr {i i' j j' : Fin n} (hi : i = i') (hj : j = j') (h : i ≠ j) (h' : i' ≠ j')
    (T : H ⊗̂ H →L[ℂ] H ⊗̂ H) : placePair i j h T = placePair i' j' h' T := by
  subst hi hj; rfl

private theorem nextCut_eq_or (x : Fin n → ℝ) (i : Fin n) :
    nextCut x i = x (i + 1) ∨ nextCut x i = x (i + 1) + 1 := by
  simpa using nextCut_sub_one x (i + 1)

/-- An arc in a turn interval that misses an inner point lies on one side of it. -/
private theorem split_at {I : ProperArc} {a b c : ℝ} (hac : a < c) (hcb : c < b) (hb : b < a + 1)
    (hI : (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo a b) (hc : circleTurnPoint c ∉ I) :
    (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo a c ∨
      (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo c b := by
  have hout {d : ℝ} (hd : d = a ∨ d = b) : circleTurnPoint d ∉ I := fun hd' ↦ by
    obtain ⟨s, ⟨hs₁, hs₂⟩, he⟩ := hI hd'
    have := circleTurnPoint_injOn_Ico a ⟨hs₁.le, by linarith⟩
      (x₂ := d) (by rcases hd with rfl | rfl <;> constructor <;> linarith) he
    rcases hd with rfl | rfl <;> linarith
  obtain ⟨p, hpI⟩ := I.isConnected.nonempty
  obtain ⟨t, ⟨ht₁, ht₂⟩, rfl⟩ := hI hpI
  rcases lt_trichotomy t c with h | rfl | h
  · exact Or.inl (ProperArc.le_ofTurnIoo_of_mem hac (by linarith) (hout (Or.inl rfl)) hc
      ⟨ht₁, h⟩ hpI)
  · exact absurd hpI hc
  · exact Or.inr (ProperArc.le_ofTurnIoo_of_mem hcb (by linarith) hc (hout (Or.inr rfl))
      ⟨h, ht₂⟩ hpI)

/-- Moving the cut `i` changes the next cut of `i - 1` only. -/
private theorem nextCut_update (x : Fin n → ℝ) (i j : Fin n) (x' : ℝ) :
    nextCut (Function.update x i x') j =
      if j + 1 = i then nextCut x j + (x' - x i) else nextCut x j := by
  have h0 (h : ¬j.val + 1 < n) : j + 1 = 0 := by
    apply Fin.ext
    rw [val_add_one', ite_eq_right h, Fin.val_zero]
  unfold nextCut
  split_ifs with h₁ h₂ h₂
  · subst h₂; simp
  · rw [Function.update_of_ne h₂]
  · rw [h0 h₁] at h₂; subst h₂; simp; ring
  · rw [h0 h₁] at h₂; rw [Function.update_of_ne h₂]

/-- Change of transition. Let `W'` be any transition whose middle lies in the middle of the
cut `i`. If the two neighbouring middles lie in the shoulders of both transitions, the gate `W' W*` turns
the pasted representation for the old data at `i` into the one for the new data. No
diffeomorphism, implementer, phase, duality or inner continuity enters. The inequalities exclude
`n = 2`: the two enlarged cells would then cover the circle and have total length at most `1 / 4`. -/
private theorem IsPasted.change_aux (hA : A.IsStronglyAdditive) (hx : IsCircleCuts x r)
    (hW : ∀ i, A.IsTwoCopyTransition (x i) (r i) (hx.pos i) (hx.small i) (W i))
    {π : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (h : A.IsPasted x r W π) (i : Fin n) (hi : i - 1 ≠ i) {x' r' : ℝ} (h₀ : 0 < r')
    (h₁ : r' < 1 / 8) (hnl : x i - r i ≤ x' - r') (hnr : x' + r' ≤ x i + r i)
    (hl : nextCut x (i - 1) - 1 / 8 ≤ x (i - 1) - r (i - 1))
    (hl' : nextCut x (i - 1) + (x' - x i) - 1 / 8 ≤ x (i - 1) - r (i - 1))
    (hr : nextCut x i + r (i + 1) ≤ x i + 1 / 8) (hr' : nextCut x i + r (i + 1) ≤ x' + 1 / 8)
    {W' : H ≃ₗᵢ[ℂ] H ⊗̂ H} (hW' : A.IsTwoCopyTransition x' r' h₀ h₁ W') :
    A.IsPasted (Function.update x i x') (Function.update r i r') (Function.update W i W')
      (fun I a ↦ (placeGate hi (W i) W').val * π I a * star (placeGate hi (W i) W').val) := by
  have hn : 3 ≤ n := by
    by_contra hlt
    have hn := NeZero.pos n
    rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl
    · exact hi (Subsingleton.elim _ _)
    · have p₀ := hx.pos 0
      have p₁ := hx.pos 1
      fin_cases i
      · have e : (0 : Fin 2) - 1 = 1 := rfl
        simp [nextCut, e] at hl hr
        linarith
      · have e' : (1 : Fin 2) + 1 = 0 := rfl
        simp [nextCut, e'] at hl hr
        linarith
  have hri := hx.pos i
  have hrp := hx.pos (i - 1)
  have hrn := hx.pos (i + 1)
  have hsi := hx.small i
  have hgi := hx.gap i
  have hgp := hx.gap (i - 1)
  rw [sub_add_cancel] at hgp
  have hi' : i + 1 ≠ i := fun e ↦ hi (by rw [sub_eq_iff_eq_add]; exact e.symm)
  have hii : i + 1 ≠ i - 1 := fun e ↦ by
    have h₂ : (1 : Fin n) + 1 = 0 := by
      have : i + (1 + 1) = i := by rw [← add_assoc, e, sub_add_cancel]
      simpa using this
    have := congrArg Fin.val h₂
    rw [val_add_one', Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]
      at this
    simp at this
  let G := placeGate (n := n) hi (W i) W'
  -- Turn intervals before the cut `i` are written from the cut `i - 1`.
  have shift {a b : ℝ} : ∃ q : ℝ, nextCut x (i - 1) = x i + q ∧
      circleTurnPoint '' Ioo (a + q) (b + q) = circleTurnPoint '' Ioo a b := by
    rcases nextCut_sub_one x i with e | e
    · exact ⟨0, by rw [e, add_zero], by simp⟩
    · exact ⟨1, e, image_shift a b⟩
  -- What lies in the enlarged cell before the cut and off the larger middle.
  have gl {I : ProperArc} (hI : (I : Set (OnePoint ℝ)) ⊆
      circleTurnPoint '' Ioo (x (i - 1) - r (i - 1)) (nextCut x (i - 1) - r i)) {a}
      (ha : a ∈ A.algebras I) : Commute G.val (place (i - 1) a) := by
    obtain ⟨q, hq, hs⟩ := shift (a := x i - 1 / 8) (b := x i - r i)
    have hI' : (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo (x i - 1 / 8) (x i - r i) := by
      rw [← hs]
      exact hI.trans (image_mono (Ioo_subset_Ioo (by linarith) (by linarith)))
    obtain ⟨q', hq', hs'⟩ := shift (a := x' - 1 / 8) (b := x' - r')
    have hI'' : (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo (x' - 1 / 8) (x' - r') := by
      rw [← hs']
      exact hI.trans (image_mono (Ioo_subset_Ioo (by linarith) (by linarith)))
    exact commute_placeGate_left hi ((hW i).left_of_subset hI' ha)
      (hW'.left_of_subset hI'' ha)
  have gr {I : ProperArc} (hI : (I : Set (OnePoint ℝ)) ⊆
      circleTurnPoint '' Ioo (x i + r i) (nextCut x i + r (i + 1))) {a}
      (ha : a ∈ A.algebras I) : Commute G.val (place i a) := by
    have hI' := hI.trans (image_mono (Ioo_subset_Ioo_right
      (show nextCut x i + r (i + 1) ≤ x i + 1 / 8 by linarith)))
    exact commute_placeGate_right hi ((hW i).right_of_subset hI' ha)
      (hW'.right_of_subset (hI.trans (image_mono (Ioo_subset_Ioo (by linarith) hr'))) ha)
  have gc {j : Fin n} (hj : j ≠ i - 1) (hj' : j ≠ i) (a : H →L[ℂ] H) :
      Commute G.val (place j a) := commute_placeGate_other hi hj hj' a
  -- On the old middle the gate changes the transition.
  have gm {I : ProperArc} (hI : (I : Set (OnePoint ℝ)) ⊆
      circleTurnPoint '' Ioo (x i - r i) (x i + r i)) {a} (ha : a ∈ A.algebras I) :
      G.val * π I a = placePair (i - 1) i hi (W'.conjStarAlgEquiv a) * G.val := by
    rw [h.middle i hi I hI a ha]
    exact placeGate_mul hi a
  have hfam := h.family.conj G
  refine ⟨hfam, fun j I hI a ha ↦ ?_, fun j hj I hI a ha ↦ ?_⟩
  · by_cases hji : j = i
    · -- the core after the cut
      subst hji
      rw [nextCut_update, ite_eq_right hi', Function.update_self, Function.update_self,
        Function.update_of_ne hi'] at hI
      refine hA.eqOn_of_finite I (F := {circleTurnPoint (x j + r j)}) (finite_singleton _)
        (hfam.rep I (mem_univ _)) ((isLocallyNormalRep_id A {I}).starAlgHom_comp (place j)
          (isNormalOn_place j)) (fun I' hI' hF b hb ↦ ?_) ha
      have hc : circleTurnPoint (x j + r j) ∉ I' := fun h ↦ disjoint_left.1 hF h rfl
      change G.val * π I b * star G.val = place j b
      rw [← h.family.compatible I' (mem_univ _) I (mem_univ _) hI' b hb]
      apply conj_of_commute G
      have hI'' : (I' : Set (OnePoint ℝ)) ⊆ _ := Subset.trans hI' hI
      have hside : (I' : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo (x' + r') (x j + r j) ∨
          (I' : Set (OnePoint ℝ)) ⊆
            circleTurnPoint '' Ioo (x j + r j) (nextCut x j - r (j + 1)) := by
        rcases hnr.lt_or_eq with hlt | heq
        · exact split_at hlt hgi (by linarith) hI'' hc
        · exact Or.inr (heq ▸ hI'')
      rcases hside with hs | hs
      · rw [gm (hs.trans (image_mono (Ioo_subset_Ioo_left (by linarith)))) hb,
          hW'.right_of_subset (hs.trans (image_mono (Ioo_subset_Ioo_right (by linarith)))) hb,
          placePair_map, _root_.map_one, one_mul]
      · rw [h.core j I' hs b hb]
        exact gr (hs.trans (image_mono (Ioo_subset_Ioo_right (by linarith)))) hb
    · rw [Function.update_of_ne hji, Function.update_of_ne hji, nextCut_update] at hI
      by_cases hjp : j = i - 1
      · -- the core before the cut
        subst hjp
        rw [sub_add_cancel, ite_eq_left rfl, Function.update_self] at hI
        refine hA.eqOn_of_finite I (F := {circleTurnPoint (nextCut x (i - 1) - r i)})
          (finite_singleton _) (hfam.rep I (mem_univ _))
          ((isLocallyNormalRep_id A {I}).starAlgHom_comp (place (i - 1))
            (isNormalOn_place (i - 1))) (fun I' hI' hF b hb ↦ ?_) ha
        have hc : circleTurnPoint (nextCut x (i - 1) - r i) ∉ I' := fun h ↦
          disjoint_left.1 hF h rfl
        change G.val * π I b * star G.val = place (i - 1) b
        rw [← h.family.compatible I' (mem_univ _) I (mem_univ _) hI' b hb]
        apply conj_of_commute G
        have hI'' : (I' : Set (OnePoint ℝ)) ⊆ _ := Subset.trans hI' hI
        have hside : (I' : Set (OnePoint ℝ)) ⊆
              circleTurnPoint '' Ioo (nextCut x (i - 1) - r i)
                (nextCut x (i - 1) + (x' - x i) - r') ∨
            (I' : Set (OnePoint ℝ)) ⊆
              circleTurnPoint '' Ioo (x (i - 1) + r (i - 1)) (nextCut x (i - 1) - r i) := by
          rcases hnl.lt_or_eq with hlt | heq
          · exact (split_at hgp (by linarith) (by linarith) hI'' hc).symm
          · exact Or.inr (hI''.trans (image_mono (Ioo_subset_Ioo_right (by linarith))))
        rcases hside with hs | hs
        · obtain ⟨q, hq, hq'⟩ := shift (a := x i - r i) (b := x' - r')
          rw [hq, show x i + q - r i = x i - r i + q by ring,
            show x i + q + (x' - x i) - r' = x' - r' + q by ring, hq'] at hs
          rw [gm (hs.trans (image_mono (Ioo_subset_Ioo_right (by linarith)))) hb,
            hW'.left_of_subset (hs.trans (image_mono (Ioo_subset_Ioo_left (by linarith)))) hb,
            placePair_map, _root_.map_one, mul_one]
        · rw [h.core (i - 1) I' (by rw [sub_add_cancel]; exact hs) b hb]
          exact gl (hs.trans (image_mono (Ioo_subset_Ioo_left (by linarith)))) hb
      · -- the other cores
        rw [ite_eq_right (fun e ↦ hjp (eq_sub_of_add_eq e)),
          Function.update_of_ne (fun e ↦ hjp (eq_sub_of_add_eq e))] at hI
        change G.val * π I a * star G.val = _
        rw [h.core j I hI a ha]
        exact conj_of_commute G (gc hjp hji a)
  · change G.val * π I a * star G.val = _
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self] at hI ⊢
      exact conj_of_commute G
        (gm (hI.trans (image_mono (Ioo_subset_Ioo (by linarith) (by linarith)))) ha)
    · simp only [Function.update_of_ne hji] at hI ⊢
      let M : ProperArc := .ofTurnIoo (x j - r j) (x j + r j) (by linarith [hx.pos j])
        (by linarith [hx.small j])
      rw [h.middle j hj I hI a ha]
      refine conj_of_commute G (commute_placePair (j - 1) j hj _ _ (fun e he ↦ ?_)
        (fun e he ↦ ?_) _ ((hW j).middle a (A.algebras.monotone (show I ≤ M from hI) ha)))
      · by_cases h₂ : j - 1 = i
        · -- the middle after the next cell
          have hj₂ : j = i + 1 := by rw [← h₂, sub_add_cancel]
          rw [h₂]
          refine gr (I := M) ?_ he
          change circleTurnPoint '' Ioo (x j - r j) (x j + r j) ⊆ _
          rcases nextCut_eq_or x i with e | e <;> rw [e, ← hj₂] at hgi ⊢
          · exact image_mono (Ioo_subset_Ioo_left hgi.le)
          · rw [← image_shift]
            exact image_mono (Ioo_subset_Ioo (by linarith) (by linarith))
        · exact gc (fun e' ↦ hji (sub_left_injective e')) h₂ e
      · by_cases h₂ : j = i - 1
        · subst h₂
          exact gl (I := M) (image_mono (Ioo_subset_Ioo_right (by linarith))) he
        · exact gc h₂ hji e

/-- The distance from `x (j + 1)` to the next cut of `j` is `0` or `1` and does not depend on the cuts. -/
private theorem nextCut_sub_eq (x X : Fin n → ℝ) (j : Fin n) :
    nextCut X j = nextCut x j + (X (j + 1) - x (j + 1)) := by
  unfold nextCut
  split_ifs with h
  · ring
  · have h0 : j + 1 = 0 := Fin.ext (by rw [val_add_one', ite_eq_right h, Fin.val_zero])
    rw [h0]; ring

private theorem update_ite_mem {α : Type*} (l : List (Fin n)) (i : Fin n) (u v : Fin n → α) :
    Function.update (fun j ↦ if j ∈ l then u j else v j) i (u i) =
      fun j ↦ if j ∈ i :: l then u j else v j := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · rw [Function.update_of_ne hj]; simp [hj]

/-- Change of the transitions of a list, one after the other in the order of a list `l` (its last member
first). With all even labels first and then all odd ones the gates of one round act on disjoint
pairs of slots. Nothing is said about the commutation of neighbouring gates. -/
private theorem IsPasted.changeList (hA : A.IsStronglyAdditive) (hx : IsCircleCuts x r)
    (hW : ∀ i, A.IsTwoCopyTransition (x i) (r i) (hx.pos i) (hx.small i) (W i))
    {π : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (h : A.IsPasted x r W π) (hi : ∀ i : Fin n, i - 1 ≠ i) {x' r' : Fin n → ℝ}
    (h₀ : ∀ i, 0 < r' i) (h₁ : ∀ i, r' i < 1 / 8) (hnl : ∀ i, x i - r i ≤ x' i - r' i)
    (hnr : ∀ i, x' i + r' i ≤ x i + r i)
    (hl : ∀ i, nextCut x (i - 1) - 1 / 8 ≤ x (i - 1) - r (i - 1))
    (hl' : ∀ i, nextCut x (i - 1) + (x' i - x i) - 1 / 8 ≤ x (i - 1) - r (i - 1))
    (hr : ∀ i, nextCut x i + r (i + 1) ≤ x i + 1 / 8)
    (hr' : ∀ i, nextCut x i + r (i + 1) ≤ x' i + 1 / 8)
    {W' : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    (hW' : ∀ i, A.IsTwoCopyTransition (x' i) (r' i) (h₀ i) (h₁ i) (W' i)) (l : List (Fin n))
    (hnd : l.Nodup) :
    A.IsPasted (fun i ↦ if i ∈ l then x' i else x i) (fun i ↦ if i ∈ l then r' i else r i)
      (fun i ↦ if i ∈ l then W' i else W i)
      (fun I a ↦ (l.map fun i ↦ placeGate (hi i) (W i) (W' i)).prod.val * π I a *
        star (l.map fun i ↦ placeGate (hi i) (W i) (W' i)).prod.val) := by
  induction l with
  | nil => simpa using h
  | cons i l ih =>
    rw [List.nodup_cons] at hnd
    have ih := ih hnd.2
    set X : Fin n → ℝ := fun i ↦ if i ∈ l then x' i else x i with hX
    set Q : Fin n → ℝ := fun i ↦ if i ∈ l then r' i else r i with hQ
    set Y : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H := fun i ↦ if i ∈ l then W' i else W i with hY
    have hXi : X i = x i := ite_eq_right hnd.1
    have hQi : Q i = r i := ite_eq_right hnd.1
    have hYi : Y i = W i := ite_eq_right hnd.1
    have hlo (j : Fin n) : x j - r j ≤ X j - Q j := by
      by_cases hj : j ∈ l <;> simp [hX, hQ, hj, hnl j]
    have hup (j : Fin n) : X j + Q j ≤ x j + r j := by
      by_cases hj : j ∈ l <;> simp [hX, hQ, hj, hnr j]
    have hXQ : IsCircleCuts X Q := by
      refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
      · by_cases hj : j ∈ l <;> simp [hQ, hj, h₀ j, hx.pos j]
      · by_cases hj : j ∈ l
        · simpa [hQ, hj] using h₁ j
        · simpa [hQ, hj] using hx.small j
      · rw [nextCut_sub_eq x X]
        linarith [hx.gap j, hup j, hlo (j + 1)]
    have hXW (j : Fin n) : A.IsTwoCopyTransition (X j) (Q j) (hXQ.pos j) (hXQ.small j) (Y j) := by
      by_cases hj : j ∈ l
      · have e₁ : X j = x' j := ite_eq_left hj
        have e₂ : Q j = r' j := ite_eq_left hj
        have e₃ : Y j = W' j := ite_eq_left hj
        simpa only [e₁, e₂, e₃] using hW' j
      · have e₁ : X j = x j := ite_eq_right hj
        have e₂ : Q j = r j := ite_eq_right hj
        have e₃ : Y j = W j := ite_eq_right hj
        simpa only [e₁, e₂, e₃] using hW j
    have hN₁ := nextCut_sub_eq x X (i - 1)
    have hN₂ := nextCut_sub_eq x X i
    rw [sub_add_cancel] at hN₁
    have key := ih.change_aux hA hXQ hXW i (hi i) (h₀ i) (h₁ i) (by rw [hXi, hQi]; exact hnl i)
      (by rw [hXi, hQi]; exact hnr i) (by linarith [hl i, hlo (i - 1)])
      (by linarith [hl' i, hlo (i - 1)]) (by linarith [hr i, hup (i + 1)])
      (by linarith [hr' i, hup (i + 1)]) (hW' i)
    rw [hX, hQ, hY, update_ite_mem, update_ite_mem, update_ite_mem] at key
    convert key using 3 with I a
    rw [List.map_cons, List.prod_cons]
    have hg : placeGate (hi i) (if i ∈ l then W' i else W i) (W' i) =
        placeGate (hi i) (W i) (W' i) := by rw [ite_eq_right hnd.1]
    rw [hg]
    simp only [Submonoid.coe_mul, star_mul, mul_assoc]

/-- **Change of one cut.** Let `W'` be any transition whose middle lies in the middle of the cut
`i`. If the two neighbouring middles lie in the shoulders of both transitions, the gate from `W i` to
`W'` turns the pasted representation for the old data at `i` into the one for the new data. -/
theorem IsPasted.change (hA : A.IsStronglyAdditive) (hx : IsCircleCuts x r)
    (hW : ∀ i, A.IsTwoCopyTransition (x i) (r i) (hx.pos i) (hx.small i) (W i))
    {π : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (h : A.IsPasted x r W π) (i : Fin n) (hi : i - 1 ≠ i) {x' r' : ℝ} (h₀ : 0 < r')
    (h₁ : r' < 1 / 8) (hnl : x i - r i ≤ x' - r') (hnr : x' + r' ≤ x i + r i)
    (hl : nextCut x (i - 1) - 1 / 8 ≤ x (i - 1) - r (i - 1))
    (hl' : nextCut x (i - 1) + (x' - x i) - 1 / 8 ≤ x (i - 1) - r (i - 1))
    (hr : nextCut x i + r (i + 1) ≤ x i + 1 / 8) (hr' : nextCut x i + r (i + 1) ≤ x' + 1 / 8)
    {W' : H ≃ₗᵢ[ℂ] H ⊗̂ H} (hW' : A.IsTwoCopyTransition x' r' h₀ h₁ W')
    {G : HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n}
    (hG : G = placePair (i - 1) i hi (transitionGate (W i) W').val) :
    A.IsPasted (Function.update x i x') (Function.update r i r') (Function.update W i W')
      (fun I a ↦ G * π I a * star G) := by
  subst hG
  exact h.change_aux hA hx hW i hi h₀ h₁ hnl hnr hl hl' hr hr' hW'

/-- The gaps between the cuts add up to one turn. -/
private theorem sum_gap (x : Fin n → ℝ) : ∑ i, (nextCut x i - x i) = 1 := by
  have h (i : Fin n) : nextCut x i = x (i + 1) + if i = -1 then 1 else 0 := by
    have h0 : i = -1 ↔ ¬ i.val + 1 < n := by
      rw [eq_neg_iff_add_eq_zero, Fin.ext_iff, val_add_one', Fin.val_zero]
      split_ifs <;> simp_all
    unfold nextCut
    by_cases hi : i.val + 1 < n
    · rw [ite_eq_left hi, ite_eq_right (fun e ↦ h0.1 e hi), add_zero]
    · rw [ite_eq_right hi, ite_eq_left (h0.2 hi), h0.2 hi, neg_add_cancel]
  have h₁ : ∑ i, x (i + 1) = ∑ i, x i := Equiv.sum_comp (Equiv.addRight (1 : Fin n)) x
  simp [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, h₁]

/-- If every gap is less than `1 / k` turns, there are more than `k` cuts. -/
private theorem lt_of_gap_lt (x : Fin n → ℝ) {k : ℕ} (hk : 0 < k)
    (h : ∀ i, nextCut x i - x i < 1 / k) : k < n := by
  have h₁ : ∑ i, (nextCut x i - x i) < ∑ _i : Fin n, (1 / k : ℝ) :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ _⟩ fun i _ ↦ h i
  rw [sum_gap, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one_div, one_lt_div (by exact_mod_cast hk)] at h₁
  exact_mod_cast h₁

/-- **Change of all cuts.** The new data `x', r', W'` replace all old ones. The gates of the even
labels act first, those of the odd labels after them. The hypotheses force at least nine cuts. -/
theorem IsPasted.change_all (hA : A.IsStronglyAdditive) (hx : IsCircleCuts x r)
    (hW : ∀ i, A.IsTwoCopyTransition (x i) (r i) (hx.pos i) (hx.small i) (W i))
    {π : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (h : A.IsPasted x r W π) {x' r' : Fin n → ℝ} (h₀ : ∀ i, 0 < r' i) (h₁ : ∀ i, r' i < 1 / 8)
    (hnl : ∀ i, x i - r i ≤ x' i - r' i) (hnr : ∀ i, x' i + r' i ≤ x i + r i)
    (hl : ∀ i, nextCut x i + r i ≤ x i + 1 / 8) (hl' : ∀ i, nextCut x' i + r i ≤ x i + 1 / 8)
    (hr : ∀ i, nextCut x i + r (i + 1) ≤ x i + 1 / 8)
    (hr' : ∀ i, nextCut x i + r (i + 1) ≤ x' i + 1 / 8) {W' : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    (hW' : ∀ i, A.IsTwoCopyTransition (x' i) (r' i) (h₀ i) (h₁ i) (W' i))
    (hi : ∀ i : Fin n, i - 1 ≠ i) {G : HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n}
    (hG : G = (((List.finRange n).filter fun i ↦ i.val % 2 = 1).map fun i ↦
          placePair (i - 1) i (hi i) (transitionGate (W i) (W' i)).val).prod *
        (((List.finRange n).filter fun i ↦ i.val % 2 = 0).map fun i ↦
          placePair (i - 1) i (hi i) (transitionGate (W i) (W' i)).val).prod) :
    9 ≤ n ∧ G ∈ unitary (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n) ∧
      A.IsPasted x' r' W' (fun I a ↦ G * π I a * star G) := by
  have hmem (i : Fin n) : i ∈ (List.finRange n).filter (fun i ↦ i.val % 2 = 1) ++
      (List.finRange n).filter (fun i ↦ i.val % 2 = 0) := by
    simp only [List.mem_append, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    omega
  have hN (i : Fin n) := nextCut_sub_eq x x' (i - 1)
  simp only [sub_add_cancel] at hN
  have key := h.changeList hA hx hW hi h₀ h₁ hnl hnr (fun i ↦ by linarith [hl (i - 1)])
    (fun i ↦ by linarith [hl' (i - 1), hN i]) hr hr' hW' _
    (List.Nodup.append ((List.nodup_finRange n).filter fun i ↦ i.val % 2 = 1)
      ((List.nodup_finRange n).filter fun i ↦ i.val % 2 = 0) (by
        intro i h₁ h₂
        simp only [List.mem_filter, decide_eq_true_eq] at h₁ h₂
        omega))
  have hG' : G = (((List.finRange n).filter (fun i ↦ i.val % 2 = 1) ++
      (List.finRange n).filter (fun i ↦ i.val % 2 = 0)).map
        fun i ↦ placeGate (hi i) (W i) (W' i)).prod.val := by
    rw [hG, Submonoid.coe_list_prod, List.map_map, List.map_append, List.prod_append]
    rfl
  simp only [hmem, ite_true] at key
  rw [← hG'] at key
  exact ⟨lt_of_gap_lt x (k := 8) (by norm_num) fun i ↦ by
    push_cast; linarith [hl i, hx.pos i], hG' ▸ Subtype.property _, key⟩

/-- With an even number of cuts the gates of one round act on disjoint pairs of slots, so they
commute. -/
theorem commute_round (hn : Even n) {i j : Fin n} (hij : i ≠ j) (hp : i.val % 2 = j.val % 2)
    (hi : i - 1 ≠ i) (hj : j - 1 ≠ j) (S T : H ⊗̂ H →L[ℂ] H ⊗̂ H) :
    Commute (placePair (i - 1) i hi S) (placePair (j - 1) j hj T) := by
  have hpar {k : Fin n} : (k - 1).val % 2 ≠ k.val % 2 := by
    have h := val_add_one' (k - 1)
    rw [sub_add_cancel] at h
    obtain ⟨m, hm⟩ := hn
    split_ifs at h <;> omega
  exact commute_placePair_placePair _ _ (sub_left_injective.ne hij)
    (fun e ↦ hpar (k := i) (by rw [e, hp])) (fun e ↦ hpar (k := j) (by rw [← e, hp])) hij S T

/-- For covariant families of transitions the pass over all cuts is covariant under the tensor
powers of the rotations and strongly continuous in the old and the new cuts. -/
theorem change_all_family {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R)
    {S S' : ℝ → (H ≃ₗᵢ[ℂ] H ⊗̂ H)}
    (hS : ∀ u x ξ, S (x + u) ((R u : H →L[ℂ] H) ξ) =
      HilbertTensor.map (R u : H →L[ℂ] H) (R u : H →L[ℂ] H) (S x ξ))
    (hS' : ∀ u x ξ, S' (x + u) ((R u : H →L[ℂ] H) ξ) =
      HilbertTensor.map (R u : H →L[ℂ] H) (R u : H →L[ℂ] H) (S' x ξ))
    (hi : ∀ i : Fin n, i - 1 ≠ i)
    {G : (Fin n → ℝ) → (Fin n → ℝ) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (hG : ∀ x x', G x x' = (((List.finRange n).filter fun i ↦ i.val % 2 = 1).map fun i ↦
          placePair (i - 1) i (hi i) (transitionGate (S (x i)) (S' (x' i))).val).prod *
        (((List.finRange n).filter fun i ↦ i.val % 2 = 0).map fun i ↦
          placePair (i - 1) i (hi i) (transitionGate (S (x i)) (S' (x' i))).val).prod) :
    (∀ u x x', G (fun i ↦ x i + u) (fun i ↦ x' i + u) * HilbertTensorPow.map n (R u : H →L[ℂ] H) =
        HilbertTensorPow.map n (R u : H →L[ℂ] H) * G x x') ∧
      ∀ z, Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ G p.1 p.2 z := by
  constructor
  · intro u x x'
    have h (l : List (Fin n)) := prod_gates_covariant (p := fun i ↦ i - 1) (q := id) hi (R u)
      (V := fun i ↦ S (x i)) (V' := fun i ↦ S' (x' i)) (fun i ↦ hS u (x i))
      (fun i ↦ hS' u (x' i)) l
    simp only [id] at h
    rw [hG, hG, mul_assoc, h, ← mul_assoc, h, mul_assoc]
  · intro z
    have hc (i : Fin n) (z : H ⊗̂ H) : Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        (transitionGate (S (p.1 i)) (S' (p.2 i))).val z := by
      have hφ : Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (p.1 i, p.2 i) := by fun_prop
      exact (continuous_transitionGate hR hS hS' z).comp hφ
    have h (l : List (Fin n)) := continuous_prod_gates (p := fun i ↦ i - 1) (q := id) hi
      (V := fun (p : (Fin n → ℝ) × (Fin n → ℝ)) i ↦ S (p.1 i)) (V' := fun p i ↦ S' (p.2 i))
      hc l
    have hu (l : List (Fin n)) (p : (Fin n → ℝ) × (Fin n → ℝ)) := norm_le_one
      (prod_gates_mem_unitary (p := fun i ↦ i - 1) (q := id) hi (fun i ↦ S (p.1 i))
        (fun i ↦ S' (p.2 i)) l)
    simp only [hG, mul_apply_eq_comp]
    exact continuous_apply_of_norm_le_one (hu ((List.finRange n).filter fun i ↦ i.val % 2 = 1))
      (h ((List.finRange n).filter fun i ↦ i.val % 2 = 1))
      (h ((List.finRange n).filter fun i ↦ i.val % 2 = 0) z)

/-- Local copy of `vacuum-intertwiner`, planned for `Defs/VacuumIntertwiner.lean`. -/
def IsVacuumIntertwiner {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (A : CircleNet H) (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)) (S : H →L[ℂ] K) : Prop :=
  ∀ I : ProperArc, ∀ a ∈ A.algebras I, π I a ∘L S = S ∘L a

omit [NeZero n] in
/-- A unitary carries intertwiners from the vacuum to intertwiners from the vacuum. -/
theorem intertwiner_conj {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {G : K →L[ℂ] K} (hG : G ∈ unitary (K →L[ℂ] K))
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} {J : H →L[ℂ] K}
    (hJ : A.IsVacuumIntertwiner π J) :
    A.IsVacuumIntertwiner (fun I a ↦ G * π I a * star G) (G ∘L J) := by
  intro I a ha
  have hG : star G * G = 1 := Unitary.star_mul_self_of_mem hG
  ext ξ
  have h₁ := congrArg (fun S : K →L[ℂ] K ↦ S (J ξ)) hG
  have h₂ := congrArg (fun S : H →L[ℂ] K ↦ S ξ) (hJ I a ha)
  simp only [ContinuousLinearMap.comp_apply, mul_apply_eq_comp, one_apply_eq_self] at h₁ h₂ ⊢
  rw [h₁, h₂]


/-! ## 4. Insertion of cuts: `refinement-gates` -/

section all

/-- The new label of the old slot or cut `i`. -/
def evenLabel : Fin n ↪ Fin (2 * n) := ⟨fun i ↦ ⟨2 * i.val, by omega⟩, fun i j h ↦ by
  have := congrArg Fin.val h
  exact Fin.ext (by simpa using this)⟩

/-- The label of the fresh slot and of the new cut in cell `i`. -/
def oddLabel : Fin n ↪ Fin (2 * n) := ⟨fun i ↦ ⟨2 * i.val + 1, by omega⟩, fun i j h ↦ by
  have := congrArg Fin.val h
  exact Fin.ext (by simpa using this)⟩

/-- Old data at the even labels, new data at the odd labels. -/
def interleave {α : Type*} (u v : Fin n → α) (m : Fin (2 * n)) : α :=
  if m.val % 2 = 0 then u ⟨m.val / 2, by omega⟩ else v ⟨m.val / 2, by omega⟩

omit [NeZero n] in
theorem val_evenLabel (i : Fin n) : (evenLabel i).val = 2 * i.val := rfl
omit [NeZero n] in
theorem val_oddLabel (i : Fin n) : (oddLabel i).val = 2 * i.val + 1 := rfl

omit [NeZero n] in
theorem interleave_evenLabel {α : Type*} (u v : Fin n → α) (i : Fin n) : interleave u v (evenLabel i) = u i := by
  unfold interleave
  rw [ite_eq_left (by rw [val_evenLabel]; omega)]
  exact congrArg u (Fin.ext (by change (evenLabel i).val / 2 = i.val; rw [val_evenLabel]; omega))

omit [NeZero n] in
theorem interleave_oddLabel {α : Type*} (u v : Fin n → α) (i : Fin n) : interleave u v (oddLabel i) = v i := by
  unfold interleave
  rw [ite_eq_right (by rw [val_oddLabel]; omega)]
  exact congrArg v (Fin.ext (by change (oddLabel i).val / 2 = i.val; rw [val_oddLabel]; omega))

omit [NeZero n] in
theorem eq_evenLabel_or_oddLabel (m : Fin (2 * n)) : (∃ i, m = evenLabel i) ∨ ∃ i, m = oddLabel i := by
  rcases Nat.mod_two_eq_zero_or_one m.val with h | h
  · exact Or.inl ⟨⟨m.val / 2, by omega⟩, Fin.ext (by rw [val_evenLabel]; dsimp only; omega)⟩
  · exact Or.inr ⟨⟨m.val / 2, by omega⟩, Fin.ext (by rw [val_oddLabel]; dsimp only; omega)⟩

omit [NeZero n] in
theorem evenLabel_ne_oddLabel (i j : Fin n) : evenLabel i ≠ oddLabel j := fun h ↦ by
  have := congrArg Fin.val h
  rw [val_evenLabel, val_oddLabel] at this
  omega

theorem evenLabel_add_one (i : Fin n) : evenLabel i + 1 = oddLabel i := by
  apply Fin.ext
  rw [val_add_one', val_evenLabel, val_oddLabel, ite_eq_left (by omega)]

theorem oddLabel_add_one (i : Fin n) : oddLabel i + 1 = evenLabel (i + 1) := by
  apply Fin.ext
  rw [val_add_one', val_oddLabel, val_evenLabel, val_add_one']
  split_ifs <;> omega

theorem nextCut_evenLabel (x y : Fin n → ℝ) (i : Fin n) : nextCut (interleave x y) (evenLabel i) = y i := by
  unfold nextCut
  rw [ite_eq_left (by rw [val_evenLabel]; omega), evenLabel_add_one, interleave_oddLabel]

theorem nextCut_oddLabel (x y : Fin n → ℝ) (i : Fin n) :
    nextCut (interleave x y) (oddLabel i) = nextCut x i := by
  unfold nextCut
  rw [oddLabel_add_one, interleave_evenLabel, show (0 : Fin (2 * n)) = evenLabel 0 from Fin.ext (by
    rw [val_evenLabel, Fin.val_zero, Fin.val_zero]), interleave_evenLabel, val_oddLabel]
  split_ifs <;> first | rfl | omega

theorem _root_.CftAnyons.IsCircleCuts.interleave {y ρ : Fin n → ℝ} (hx : IsCircleCuts x r)
    (hρ : ∀ i, 0 < ρ i) (hρ' : ∀ i, ρ i < 1 / 8) (hl : ∀ i, x i + r i < y i - ρ i)
    (hr : ∀ i, y i + ρ i < nextCut x i - r (i + 1)) :
    IsCircleCuts (interleave x y) (interleave r ρ) := by
  refine ⟨fun m ↦ ?_, fun m ↦ ?_, fun m ↦ ?_⟩ <;> rcases eq_evenLabel_or_oddLabel m with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [interleave_evenLabel]; exact hx.pos i
  · rw [interleave_oddLabel]; exact hρ i
  · rw [interleave_evenLabel]; exact hx.small i
  · rw [interleave_oddLabel]; exact hρ' i
  · rw [nextCut_evenLabel, evenLabel_add_one, interleave_evenLabel, interleave_evenLabel, interleave_oddLabel]; exact hl i
  · rw [nextCut_oddLabel, oddLabel_add_one, interleave_evenLabel, interleave_oddLabel, interleave_oddLabel]; exact hr i

omit [NeZero n] in
/-- A product of operators acts through its factor `i` where the others commute. -/
private theorem prod_mul_of_factor {ι G : Type*} [Monoid G] {l : List ι} (hl : l.Nodup) (g : ι → G)
    {i : ι} (hi : i ∈ l) {T T' : G} (h : g i * T = T' * g i)
    (hc : ∀ j, j ≠ i → Commute (g j) T ∧ Commute (g j) T') :
    (l.map g).prod * T = T' * (l.map g).prod := by
  have hrest (l : List ι) (hl : i ∉ l) (T : G) (hT : ∀ j, j ≠ i → Commute (g j) T) :
      Commute (l.map g).prod T := by
    refine Commute.list_prod_left _ _ fun b hb ↦ ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hb
    exact hT j fun e ↦ hl (e ▸ hj)
  induction l with
  | nil => simp at hi
  | cons k l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons]
    by_cases hk : k = i
    · subst hk
      rw [mul_assoc, (hrest l hl.1 T fun j hj ↦ (hc j hj).1).eq, ← mul_assoc, h, mul_assoc]
    · rw [mul_assoc, ih hl.2 ((List.mem_cons.1 hi).resolve_left (Ne.symm hk)), ← mul_assoc,
        (hc k hk).2.eq, mul_assoc]

/-- The product of the insertion gates of all cells. They act on disjoint pairs of slots. -/
private noncomputable def insertGates (S V : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H) :
    unitary (HilbertTensorPow H (2 * n) →L[ℂ] HilbertTensorPow H (2 * n)) :=
  ((List.finRange n).map fun i ↦ placeGate (evenLabel_ne_oddLabel i i) (S i) (V i)).prod

omit [NeZero n] in
private theorem insertGates_val (S V : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H) : (insertGates S V).val =
    ((List.finRange n).map fun i ↦ (placeGate (evenLabel_ne_oddLabel i i) (S i) (V i)).val).prod := by
  rw [insertGates, Submonoid.coe_list_prod, List.map_map]
  rfl

/-- Insertion in every cell at once. One new cut `y i` in each cell `i`. The old slot `i` becomes
`2 i`, the fresh slot after it is `2 i + 1`. -/
private theorem IsPasted.insertAll (hn : 2 ≤ n) (hx : IsCircleCuts x r)
    (hW : ∀ i, A.IsTwoCopyTransition (x i) (r i) (hx.pos i) (hx.small i) (W i))
    {π : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (h : A.IsPasted x r W π) {y ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i) (hρ' : ∀ i, ρ i < 1 / 8)
    (hl : ∀ i, x i + r i < y i - ρ i) (hr : ∀ i, y i + ρ i < nextCut x i - r (i + 1))
    (hl' : ∀ i, y i - 1 / 8 ≤ x i - r i) (hr' : ∀ i, nextCut x i + r (i + 1) ≤ y i + 1 / 8)
    {V S : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    (hV : ∀ i, A.IsTwoCopyTransition (y i) (ρ i) (hρ i) (hρ' i) (V i))
    (hS : ∀ i, ∀ I : ProperArc, (I : Set (OnePoint ℝ)) ⊆
      circleTurnPoint '' Ioo (x i - r i) (nextCut x i + r (i + 1)) →
        ∀ a ∈ A.algebras I, (S i).conjStarAlgEquiv a = HilbertTensor.map a 1) :
    A.IsPasted (interleave x y) (interleave r ρ) (interleave W V)
      (fun I a ↦ (insertGates S V).val * extendSlots evenLabel (π I a) * star (insertGates S V).val) := by
  let G := insertGates S V
  -- The product acts on what is placed in the slots of cell `i` through the gate of cell `i`.
  have factor (i : Fin n) {T T' : H ⊗̂ H →L[ℂ] H ⊗̂ H}
      (hT : (transitionGate (S i) (V i)).val * T = T' * (transitionGate (S i) (V i)).val) :
      G.val * placePair _ _ (evenLabel_ne_oddLabel i i) T = placePair _ _ (evenLabel_ne_oddLabel i i) T' * G.val := by
    rw [show G.val = _ from insertGates_val S V]
    have hc (j : Fin n) (hj : j ≠ i) (T : H ⊗̂ H →L[ℂ] H ⊗̂ H) :
        Commute (placeGate (evenLabel_ne_oddLabel j j) (S j) (V j)).val (placePair _ _ (evenLabel_ne_oddLabel i i) T) :=
      commute_placePair_placePair _ _ (evenLabel.injective.ne hj) (evenLabel_ne_oddLabel j i) (evenLabel_ne_oddLabel i j).symm
        (oddLabel.injective.ne hj) _ _
    refine prod_mul_of_factor (List.nodup_finRange n)
      (fun i ↦ (placeGate (evenLabel_ne_oddLabel i i) (S i) (V i)).val) (List.mem_finRange i) ?_
      fun j hj ↦ ⟨hc j hj T, hc j hj T'⟩
    change placePair _ _ _ _ * _ = _ * placePair _ _ _ _
    rw [← _root_.map_mul, hT, _root_.map_mul]
  have hev (i : Fin n) (a : H →L[ℂ] H) :
      placePair _ _ (evenLabel_ne_oddLabel i i) (HilbertTensor.map a 1) = place (evenLabel i) a := by
    rw [placePair_map, _root_.map_one, mul_one]
  have hod (i : Fin n) (a : H →L[ℂ] H) :
      placePair _ _ (evenLabel_ne_oddLabel i i) (HilbertTensor.map 1 a) = place (oddLabel i) a := by
    rw [placePair_map, _root_.map_one, one_mul]
  have g₁ (i : Fin n) {I : ProperArc} (hI : (I : Set (OnePoint ℝ)) ⊆
      circleTurnPoint '' Ioo (x i - r i) (nextCut x i + r (i + 1))) {a} (ha : a ∈ A.algebras I) :
      G.val * place (evenLabel i) a =
        placePair _ _ (evenLabel_ne_oddLabel i i) ((V i).conjStarAlgEquiv a) * G.val := by
    rw [← hev, ← hS i I hI a ha]
    exact factor i (transitionGate_mul_conj _ _ a)
  have gl (i : Fin n) {I : ProperArc} (hI : (I : Set (OnePoint ℝ)) ⊆
      circleTurnPoint '' Ioo (x i - r i) (y i - ρ i)) {a} (ha : a ∈ A.algebras I) :
      G.val * place (evenLabel i) a = place (evenLabel i) a * G.val := by
    rw [g₁ i (hI.trans (image_mono (Ioo_subset_Ioo_right
        (by linarith [hr i, hρ i, hx.pos (i + 1)])))) ha,
      (hV i).left_of_subset (hI.trans (image_mono (Ioo_subset_Ioo_left (hl' i)))) ha, hev]
  have gr (i : Fin n) {I : ProperArc} (hI : (I : Set (OnePoint ℝ)) ⊆
      circleTurnPoint '' Ioo (y i + ρ i) (nextCut x i + r (i + 1))) {a} (ha : a ∈ A.algebras I) :
      G.val * place (evenLabel i) a = place (oddLabel i) a * G.val := by
    rw [g₁ i (hI.trans (image_mono (Ioo_subset_Ioo_left
        (by linarith [hl i, hρ i, hx.pos i])))) ha,
      (hV i).right_of_subset (hI.trans (image_mono (Ioo_subset_Ioo_right (hr' i)))) ha, hod]
  refine ⟨(h.family.starAlgHom_comp (extendSlots evenLabel) (isNormalOn_extendSlots _)).conj G,
    fun m I hI a ha ↦ conj_of_commute G ?_, fun m hm I hI a ha ↦ conj_of_commute G ?_⟩ <;>
    rcases eq_evenLabel_or_oddLabel m with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [nextCut_evenLabel, evenLabel_add_one, interleave_evenLabel, interleave_evenLabel, interleave_oddLabel] at hI
    rw [h.core i I (hI.trans (image_mono (Ioo_subset_Ioo_right
      (by linarith [hr i, hρ i])))) a ha, extendSlots_place]
    exact gl i (hI.trans (image_mono (Ioo_subset_Ioo_left (by linarith [hx.pos i])))) ha
  · rw [nextCut_oddLabel, oddLabel_add_one, interleave_evenLabel, interleave_oddLabel, interleave_oddLabel] at hI
    rw [h.core i I (hI.trans (image_mono (Ioo_subset_Ioo_left
      (by linarith [hl i, hρ i])))) a ha, extendSlots_place]
    exact gr i (hI.trans (image_mono (Ioo_subset_Ioo_right (by linarith [hx.pos (i + 1)])))) ha
  · -- an old middle: its left leg moves to the fresh slot of the cell before it
    simp only [interleave_evenLabel] at hI ⊢
    have hj₁ := sub_one_ne' hn i
    let M : ProperArc := .ofTurnIoo (x i - r i) (x i + r i) (by linarith [hx.pos i])
      (by linarith [hx.small i])
    have hY := (hW i).middle a (A.algebras.monotone (show I ≤ M from hI) ha)
    rw [h.middle i hj₁ I hI a ha, extendSlots_placePair]
    have hM : (M : Set (OnePoint ℝ)) ⊆ circleTurnPoint ''
        Ioo (y (i - 1) + ρ (i - 1)) (nextCut x (i - 1) + r (i - 1 + 1)) := by
      have hr₁ := hr (i - 1)
      change circleTurnPoint '' Ioo (x i - r i) (x i + r i) ⊆ _
      rw [sub_add_cancel] at hr₁ ⊢
      rcases nextCut_sub_one x i with e | e <;> rw [e] at hr₁ ⊢
      · exact image_mono (Ioo_subset_Ioo_left hr₁.le)
      · rw [← image_shift]
        exact image_mono (Ioo_subset_Ioo (by linarith) (by linarith))
    let σ := Equiv.swap (evenLabel (i - 1)) (oddLabel (i - 1))
    let F : unitary (HilbertTensorPow H (2 * n) →L[ℂ] HilbertTensorPow H (2 * n)) :=
      Unitary.linearIsometryEquiv.symm (permUnitary σ)
    have hF {T T'} (hT : (permUnitary (E := H) σ).conjStarAlgEquiv T = T') :
        F.val * T = T' * F.val := by
      subst hT
      ext z
      simp [F, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
    let C := star F.val * G.val
    have hFF : F.val * star F.val = 1 := Unitary.mul_star_self_of_mem F.2
    have hFF' : star F.val * F.val = 1 := Unitary.star_mul_self_of_mem F.2
    have hback {T T' : HilbertTensorPow H (2 * n) →L[ℂ] HilbertTensorPow H (2 * n)}
        (h₁ : F.val * T = T' * F.val) (h₂ : G.val * T = T' * G.val) : Commute C T := by
      change star F.val * G.val * T = T * (star F.val * G.val)
      have h₃ : star F.val * T' = T * star F.val := by
        calc star F.val * T' = star F.val * (T' * F.val) * star F.val := by
              rw [mul_assoc, mul_assoc, hFF, mul_one]
          _ = T * star F.val := by rw [← h₁, ← mul_assoc, hFF', one_mul]
      rw [mul_assoc, h₂, ← mul_assoc, h₃, mul_assoc]
    have hσs : σ (evenLabel i) = evenLabel i :=
      Equiv.swap_apply_of_ne_of_ne (evenLabel.injective.ne hj₁.symm) (evenLabel_ne_oddLabel _ _)
    have hσp : σ (evenLabel (i - 1)) = oddLabel (i - 1) := Equiv.swap_apply_left _ _
    have hC := commute_placePair (evenLabel (i - 1)) (evenLabel i) (evenLabel.injective.ne hj₁) _ _ (C := C)
      (fun e he ↦ hback (hF (permUnitary_conj_place σ _ e)) (by
        rw [hσp]; exact gr (i - 1) (I := M) hM he))
      (fun e he ↦ hback (hF (permUnitary_conj_place σ _ e)) (by
        rw [hσs]
        exact gl i (I := M) (image_mono (Ioo_subset_Ioo_right (hl i).le)) he)) _ hY
    have hFY := hF (permUnitary_placePair σ (evenLabel.injective.ne hj₁) ((W i).conjStarAlgEquiv a))
    rw [placePair_congr (sub_eq_of_eq_add (by rw [oddLabel_add_one, sub_add_cancel])) rfl hm
      (evenLabel_ne_oddLabel _ _).symm]
    rw [placePair_congr hσp hσs _ (evenLabel_ne_oddLabel _ _).symm] at hFY
    have hGC : G.val = F.val * C := by
      change _ = F.val * (star F.val * G.val)
      rw [← mul_assoc, hFF, one_mul]
    change G.val * _ = _ * G.val
    rw [hGC, mul_assoc, hC.eq, ← mul_assoc, hFY, mul_assoc]
  · simp only [interleave_oddLabel] at hI ⊢
    rw [h.core i I (hI.trans (image_mono (Ioo_subset_Ioo (by linarith [hl i])
      (by linarith [hr i])))) a ha, extendSlots_place,
      placePair_congr (sub_eq_of_eq_add (evenLabel_add_one i).symm) rfl hm (evenLabel_ne_oddLabel i i)]
    exact g₁ i (hI.trans (image_mono (Ioo_subset_Ioo (by linarith [hl i, hρ i, hx.pos i])
      (by linarith [hr i, hρ i, hx.pos (i + 1)])))) ha

end all

/-- **Insertion of one cut in every cell.** The new cut `y i` lies in cell `i`, the old slot `i`
becomes `2 i` and the fresh slot after it is `2 i + 1`. The unitary `S i` absorbs a fresh copy next to
the enlarged cell `i`. The hypotheses force at least five cuts. -/
theorem IsPasted.insert_all (hx : IsCircleCuts x r)
    (hW : ∀ i, A.IsTwoCopyTransition (x i) (r i) (hx.pos i) (hx.small i) (W i))
    {π : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (h : A.IsPasted x r W π) {y ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i) (hρ' : ∀ i, ρ i < 1 / 8)
    (hl : ∀ i, x i + r i < y i - ρ i) (hr : ∀ i, y i + ρ i < nextCut x i - r (i + 1))
    (hl' : ∀ i, y i - 1 / 8 ≤ x i - r i) (hr' : ∀ i, nextCut x i + r (i + 1) ≤ y i + 1 / 8)
    {V S : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    (hV : ∀ i, A.IsTwoCopyTransition (y i) (ρ i) (hρ i) (hρ' i) (V i))
    (hS : ∀ i, ∀ I : ProperArc, (I : Set (OnePoint ℝ)) ⊆
      circleTurnPoint '' Ioo (x i - r i) (nextCut x i + r (i + 1)) →
        ∀ a ∈ A.algebras I, (S i).conjStarAlgEquiv a = HilbertTensor.map a 1)
    {G : HilbertTensorPow H (2 * n) →L[ℂ] HilbertTensorPow H (2 * n)}
    (hG : G = ((List.finRange n).map fun i ↦ placePair (evenLabel i) (oddLabel i)
      (evenLabel_ne_oddLabel i i) (transitionGate (S i) (V i)).val).prod) :
    5 ≤ n ∧ G ∈ unitary (HilbertTensorPow H (2 * n) →L[ℂ] HilbertTensorPow H (2 * n)) ∧
      IsCircleCuts (interleave x y) (interleave r ρ) ∧
      A.IsPasted (interleave x y) (interleave r ρ) (interleave W V)
        (fun I a ↦ G * extendSlots evenLabel (π I a) * star G) := by
  have h5 : 5 ≤ n := lt_of_gap_lt x (k := 4) (by norm_num) fun i ↦ by
    push_cast; linarith [hl' i, hr' i, hx.pos i, hx.pos (i + 1)]
  have hG' : G = (insertGates S V).val := by rw [hG, insertGates_val]; rfl
  subst hG'
  exact ⟨h5, (insertGates S V).2, hx.interleave hρ hρ' hl hr,
    h.insertAll (by omega) hx hW hρ hρ' hl hr hl' hr' hV hS⟩

omit [NeZero n] in
/-- For covariant families the insertion gates, applied after filling the new slots with the
vacuum, are covariant under the tensor powers of the rotations, and they are strongly continuous in
the new cuts. -/
theorem insert_all_family {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R)
    {S S' : ℝ → (H ≃ₗᵢ[ℂ] H ⊗̂ H)}
    (hS : ∀ u x ξ, S (x + u) ((R u : H →L[ℂ] H) ξ) =
      HilbertTensor.map (R u : H →L[ℂ] H) (R u : H →L[ℂ] H) (S x ξ))
    (hS' : ∀ u x ξ, S' (x + u) ((R u : H →L[ℂ] H) ξ) =
      HilbertTensor.map (R u : H →L[ℂ] H) (R u : H →L[ℂ] H) (S' x ξ))
    {G : (Fin n → ℝ) → (HilbertTensorPow H (2 * n) →L[ℂ] HilbertTensorPow H (2 * n))}
    (hG : ∀ y, G y = ((List.finRange n).map fun i ↦ placePair (evenLabel i) (oddLabel i)
      (evenLabel_ne_oddLabel i i) (transitionGate (S (y i)) (S' (y i))).val).prod)
    {F : HilbertTensorPow H n →L[ℂ] HilbertTensorPow H (2 * n)}
    (hF : F = (fillSlots evenLabel A.vacuum A.vacuum_norm).toContinuousLinearMap) :
    (∀ u y, (G (fun i ↦ y i + u) ∘L F) ∘L HilbertTensorPow.map n (R u : H →L[ℂ] H) =
        HilbertTensorPow.map (2 * n) (R u : H →L[ℂ] H) ∘L (G y ∘L F)) ∧
      ∀ z, Continuous fun y ↦ G y z := by
  constructor
  · intro u y
    have h := prod_gates_covariant (p := evenLabel) (q := oddLabel)
      (fun i ↦ evenLabel_ne_oddLabel i i) (R u) (V := fun i ↦ S (y i)) (V' := fun i ↦ S' (y i))
      (fun i ↦ hS u (y i)) (fun i ↦ hS' u (y i)) (List.finRange n)
    rw [ContinuousLinearMap.comp_assoc, hF, ← map_fillSlots _ _ (hR.vacuum u),
      ← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc, hG, hG]
    exact congrArg (· ∘L _) h
  · intro z
    have hc (i : Fin n) (z : H ⊗̂ H) : Continuous fun y : Fin n → ℝ ↦
        (transitionGate (S (y i)) (S' (y i))).val z := by
      have hφ : Continuous fun y : Fin n → ℝ ↦ (y i, y i) := by fun_prop
      exact (continuous_transitionGate hR hS hS' z).comp hφ
    simp only [hG]
    have h := continuous_prod_gates (p := evenLabel) (q := oddLabel)
      (fun i ↦ evenLabel_ne_oddLabel i i) (V := fun (y : Fin n → ℝ) i ↦ S (y i))
      (V' := fun y i ↦ S' (y i)) hc (List.finRange n)
    exact h z

omit [NeZero n] in
/-- Filling with a unit vector carries intertwiners from the vacuum to intertwiners from the
vacuum. -/
theorem intertwiner_fillSlots {m : ℕ} (f : Fin n ↪ Fin m) (ω : H) (hω : ‖ω‖ = 1)
    {π : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    {J : H →L[ℂ] HilbertTensorPow H n} (hJ : A.IsVacuumIntertwiner π J) :
    A.IsVacuumIntertwiner (fun I a ↦ extendSlots f (π I a))
      ((fillSlots f ω hω).toContinuousLinearMap ∘L J) := by
  intro I a ha
  rw [← ContinuousLinearMap.comp_assoc, extendSlots_fillSlots, ContinuousLinearMap.comp_assoc,
    hJ I a ha, ContinuousLinearMap.comp_assoc]

omit [NeZero n] in
/-- All hypotheses of `IsPasted.change_all` and `IsPasted.insert_all` hold together: sixteen cuts of
the trivial net are moved with halved radii, and then one cut is inserted in every new cell. -/
example : ∃ (x r x' r' y ρ : Fin 16 → ℝ) (W W' V S : Fin 16 → ℂ ≃ₗᵢ[ℂ] ℂ ⊗̂ ℂ)
    (π : ProperArc → (ℂ →L[ℂ] ℂ) → (HilbertTensorPow ℂ 16 →L[ℂ] HilbertTensorPow ℂ 16))
    (G : HilbertTensorPow ℂ 16 →L[ℂ] HilbertTensorPow ℂ 16)
    (G' : HilbertTensorPow ℂ (2 * 16) →L[ℂ] HilbertTensorPow ℂ (2 * 16)),
    trivialCircleNet.IsPasted x r W π ∧ (∀ i, x i ≠ x' i) ∧
      trivialCircleNet.IsPasted x' r' W' (fun I a ↦ G * π I a * star G) ∧
      G' = ((List.finRange 16).map fun i ↦ placePair (evenLabel i) (oddLabel i)
        (evenLabel_ne_oddLabel i i) (transitionGate (S i) (V i)).val).prod ∧
      trivialCircleNet.IsPasted (interleave x' y) (interleave r' ρ) (interleave W' V)
        (fun I a ↦ G' * extendSlots evenLabel (G * π I a * star G) * star G') := by
  let x : Fin 16 → ℝ := fun i ↦ i.val / 16
  let x' : Fin 16 → ℝ := fun i ↦ i.val / 16 + 1 / 1024
  let e : ℂ ≃ₗᵢ[ℂ] ℂ ⊗̂ ℂ := HilbertTensor.lid.symm
  have hnx (i : Fin 16) : nextCut x i = x i + 1 / 16 := by
    fin_cases i <;> simp [nextCut, x] <;> norm_num
  have hxx (i : Fin 16) : x' i = x i + 1 / 1024 := rfl
  have hnx' (i : Fin 16) : nextCut x' i = x i + 1 / 16 + 1 / 1024 := by
    rw [nextCut_sub_eq x x', hnx, hxx]; ring
  have hx : IsCircleCuts x fun _ ↦ 1 / 512 :=
    ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun i ↦ by rw [hnx]; linarith⟩
  have hx' : IsCircleCuts x' fun _ ↦ 1 / 1024 :=
    ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun i ↦ by rw [hnx', hxx]; linarith⟩
  have hs (a : ℂ →L[ℂ] ℂ) : a = algebraMap ℂ (ℂ →L[ℂ] ℂ) (a 1) := by
    ext; simp [Algebra.algebraMap_eq_smul_one]
  have hπ : trivialCircleNet.IsPasted x (fun _ ↦ 1 / 512) (fun _ ↦ e)
      fun _ ↦ place (0 : Fin 16) := by
    refine ⟨((CircleNet.isLocallyNormalRep_id trivialCircleNet univ).starAlgHom_comp (place 0)
      (isNormalOn_place 0)).isLocallyNormalFamily, fun i _ _ a _ ↦ ?_, fun i h _ _ a _ ↦ ?_⟩
    · rw [hs a, AlgHomClass.commutes, AlgHomClass.commutes]
    · rw [hs a, AlgHomClass.commutes, AlgHomClass.commutes, AlgHomClass.commutes]
  have hW (x r : ℝ) (h₀ : 0 < r) (h₁ : r < 1 / 8) :
      trivialCircleNet.IsTwoCopyTransition x r h₀ h₁ e :=
    trivialCircleNet_isTwoCopyTransition _ _ _ _ _
  have h := (hπ.change_all trivialCircleNet_isStronglyAdditive hx (fun i ↦ hW _ _ _ _)
    (x' := x') (r' := fun _ ↦ 1 / 1024) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (fun i ↦ by rw [hxx]; linarith) (fun i ↦ by rw [hxx]; linarith)
    (fun i ↦ by rw [hnx]; linarith) (fun i ↦ by rw [hnx']; linarith)
    (fun i ↦ by rw [hnx]; linarith) (fun i ↦ by rw [hnx, hxx]; linarith)
    (W' := fun _ ↦ e) (fun i ↦ hW _ _ _ _) (by decide) rfl).2.2
  refine ⟨x, _, x', _, fun i ↦ x' i + 1 / 32, fun _ ↦ 1 / 1024, _, _, fun _ ↦ e, fun _ ↦ e, _, _, _,
    hπ, fun i ↦ by rw [hxx]; linarith, h, rfl,
    (h.insert_all hx' (fun i ↦ hW _ _ _ _) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (fun i ↦ by linarith) (fun i ↦ by rw [hnx', hxx]; linarith) (fun i ↦ by linarith)
      (fun i ↦ by rw [hnx', hxx]; linarith) (fun i ↦ hW _ _ _ _) (fun i I hI a ha ↦ ?_) rfl).2.2.2⟩
  exact (hW 0 (1 / 16) (by norm_num) (by norm_num)).left a (by
    rw [hs a]; exact (trivialCircleNet.algebras _).toStarSubalgebra.algebraMap_mem _)


end CircleNet
end CftAnyons
