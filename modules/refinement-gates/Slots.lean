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
      · simp [hi, hj, l]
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
end CftAnyons
