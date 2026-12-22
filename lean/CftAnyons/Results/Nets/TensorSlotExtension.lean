/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.TensorPairPlace
public import CftAnyons.Defs.TensorSlots
import CftAnyons.ForMathlib.InnerProductFamily
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # Operators and vectors carried along an injection of tensor slots

The extension of operators along an injection of the slots is determined by its values on placed
operators, and it takes pair placements to pair placements. Filling the free slots with a unit
vector intertwines an operator with its extension. Operators placed in different slots commute, and
so do pair placements in disjoint pairs of slots. The density of the operators of finite rank gives
uniqueness and the rule for filling. -/

@[expose] public section

open Set

namespace CftAnyons

open scoped HilbertTensor

namespace HilbertTensorPow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}

/-! ### Operators of finite rank -/

section finiteRank

open Filter Topology

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

omit [CompleteSpace G] in
/-- A closed subspace of operators with all operators of rank one between the vectors of a total
set contains all operators `T P`, where `P` is the projection onto a finitely generated space. -/
private theorem mul_starProjection_mem {D : Set G}
    (hD : ∀ z, z ∈ closure (Submodule.span ℂ D : Set G)) (N : Submodule ℂ (G →L[ℂ] G))
    (hN : IsClosed (N : Set (G →L[ℂ] G)))
    (h : ∀ x ∈ D, ∀ y ∈ D, InnerProductSpace.rankOne ℂ x y ∈ N) (T : G →L[ℂ] G) (s : Finset G) :
    T * (Submodule.span ℂ (s : Set G)).starProjection ∈ N := by
  have hleft {y : G} (hy : ∀ x ∈ D, InnerProductSpace.rankOne ℂ x y ∈ N) (x : G) :
      InnerProductSpace.rankOne ℂ x y ∈ N := by
    let R : G →L[ℂ] (G →L[ℂ] G) := ContinuousLinearMap.smulRightL ℂ G G (innerSL ℂ y)
    have hR (ξ : G) : R ξ = InnerProductSpace.rankOne ℂ ξ y := by ext; simp [R]
    have hx : x ∈ N.comap R.toLinearMap := closure_minimal
      (Submodule.span_le.2 fun ξ hξ ↦ by change R ξ ∈ N; rw [hR]; exact hy ξ hξ)
      (hN.preimage R.continuous) (hD x)
    rw [← hR]
    exact hx
  have hright {x : G} (hx : ∀ y ∈ D, InnerProductSpace.rankOne ℂ x y ∈ N) (y : G) :
      InnerProductSpace.rankOne ℂ x y ∈ N := by
    refine closure_minimal (s := (Submodule.span ℂ D : Set G))
      (t := {y | InnerProductSpace.rankOne ℂ x y ∈ N}) (fun η hη ↦ ?_)
      (hN.preimage ((InnerProductSpace.rankOne ℂ x).continuous)) (hD y)
    induction hη using Submodule.span_induction with
    | mem η h => exact hx η h
    | zero => simp
    | add a b _ _ ha hb => simpa using N.add_mem ha hb
    | smul c a _ ha => simpa using N.smul_mem (starRingEnd ℂ c) ha
  let b := stdOrthonormalBasis ℂ (Submodule.span ℂ (s : Set G))
  have hs : T * (Submodule.span ℂ (s : Set G)).starProjection =
      ∑ k, InnerProductSpace.rankOne ℂ (T (b k)) (b k : G) := by
    rw [b.starProjection_eq_sum_rankOne, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ext; simp
  rw [hs]
  exact N.sum_mem fun k _ ↦ hleft (fun x hx ↦ hright (h x hx) _) _

omit [CompleteSpace G] in
/-- The projections onto finitely generated spaces tend to the identity. -/
private theorem tendsto_starProjection (z : G) : Tendsto
    (fun s : Finset G ↦ (Submodule.span ℂ (s : Set G)).starProjection z) atTop (𝓝 z) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop {z}] with s hs
  exact (Submodule.starProjection_eq_self_iff.mpr
    (Submodule.subset_span (hs (Finset.mem_singleton_self z)))).symm

/-- A star homomorphism as a continuous linear map. -/
private noncomputable def toCLM {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (φ : (G →L[ℂ] G) →⋆ₐ[ℂ] (K →L[ℂ] K)) : (G →L[ℂ] G) →L[ℂ] (K →L[ℂ] K) :=
  LinearMap.mkContinuous φ.toAlgHom.toLinearMap 1
    fun T ↦ by simpa using NonUnitalStarAlgHom.norm_apply_le φ T

/-- The operator of rank one between two product vectors is a product of placed operators. -/
private theorem rankOne_ptmul (x y : Fin n → H) : InnerProductSpace.rankOne ℂ (ptmul x) (ptmul y) =
    ((List.finRange n).map fun i ↦ place i (InnerProductSpace.rankOne ℂ (x i) (y i))).prod :=
  ext_ptmul fun v ↦ ext_inner_ptmul fun w ↦ by
    rw [prod_place_ptmul _ _ (List.nodup_finRange n)]
    simp [InnerProductSpace.rankOne_apply, inner_smul_right, Finset.prod_mul_distrib]

end finiteRank

/-! ### The extension along an injection of the slots -/

/-- The extension is the only unital star homomorphism with its values on placed operators;
normality need not be assumed. `module: tensor-slot-extension.unique` -/
theorem eq_extendSlots {m : ℕ} (f : Fin m ↪ Fin n)
    {φ : (HilbertTensorPow H m →L[ℂ] HilbertTensorPow H m) →⋆ₐ[ℂ]
      (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (hφ : ∀ j a, φ (place j a) = place (f j) a) : φ = extendSlots f := by
  let N := LinearMap.ker (toCLM φ - toCLM (extendSlots f)).toLinearMap
  have hmem (T) : T ∈ N ↔ φ T = extendSlots f T := sub_eq_zero
  have hN (T) (s : Finset (HilbertTensorPow H m)) := (hmem _).1 <|
    mul_starProjection_mem dense_span_ptmul N
      (toCLM φ - toCLM (extendSlots f)).isClosed_ker (by
        rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
        rw [hmem, rankOne_ptmul, map_list_prod, map_list_prod, List.map_map, List.map_map]
        congr 2
        funext i
        change φ (place i _) = extendSlots f (place i _)
        rw [extendSlots_place, hφ]) T s
  refine StarAlgHom.ext fun T ↦ ContinuousLinearMap.ext fun z ↦ ?_
  have hlim : Filter.Tendsto (fun s : Finset (HilbertTensorPow H m) ↦
      extendSlots f (Submodule.span ℂ (s : Set _)).starProjection z) Filter.atTop (nhds z) := by
    simpa using (isNormalOn_extendSlots (H := H) f).tendsto_apply (r := 1)
      (b := (1 : HilbertTensorPow H m →L[ℂ] HilbertTensorPow H m))
      (Filter.Eventually.of_forall fun s ↦ ⟨mem_univ _, Submodule.starProjection_norm_le _⟩)
      ⟨mem_univ _, ContinuousLinearMap.norm_id_le⟩ tendsto_starProjection z
  refine tendsto_nhds_unique (((φ T).continuous.tendsto _).comp hlim)
    ((((extendSlots f T).continuous.tendsto _).comp hlim).congr fun s ↦ ?_)
  have h₁ := hN 1 s
  have h₂ := hN T s
  rw [one_mul] at h₁
  rw [_root_.map_mul, _root_.map_mul, h₁] at h₂
  exact (DFunLike.congr_fun h₂ z).symm

/-- The extension takes pair placements to pair placements.
`module: tensor-slot-extension.pair` -/
theorem extendSlots_placePair {m : ℕ} (f : Fin m ↪ Fin n) {i j : Fin m} (h : i ≠ j)
    (T : H ⊗̂ H →L[ℂ] H ⊗̂ H) :
    extendSlots f (placePair i j h T) = placePair (f i) (f j) (f.injective.ne h) T :=
  congrArg (fun φ ↦ φ T) (eq_placePair (f i) (f j) (f.injective.ne h)
    (φ := (extendSlots f).comp (placePair i j h)) fun a b ↦ by
      change extendSlots f (placePair i j h (HilbertTensor.map a b)) = _
      rw [placePair_map, _root_.map_mul, extendSlots_place, extendSlots_place])

/-- Filling intertwines an operator with its extension. `module: tensor-slot-extension.fill` -/
theorem extendSlots_fillSlots {m : ℕ} (f : Fin m ↪ Fin n) (ω : H) (hω : ‖ω‖ = 1)
    (T : HilbertTensorPow H m →L[ℂ] HilbertTensorPow H m) :
    extendSlots f T ∘L (fillSlots f ω hω).toContinuousLinearMap =
      (fillSlots f ω hω).toContinuousLinearMap ∘L T := by
  set F := (fillSlots f ω hω).toContinuousLinearMap with hF
  have hplace (j : Fin m) (a : H →L[ℂ] H) : extendSlots f (place j a) ∘L F = F ∘L place j a :=
    ext_ptmul fun v ↦ by
      change extendSlots f (place j a) (fillSlots f ω hω (ptmul v)) =
        fillSlots f ω hω (place j a (ptmul v))
      rw [extendSlots_place, fillSlots_ptmul, place_ptmul, place_ptmul, fillSlots_ptmul,
        f.injective.extend_apply]
      congr 1
      funext i
      by_cases hi : ∃ k, f k = i
      · obtain ⟨k, rfl⟩ := hi
        rw [f.injective.extend_apply]
        by_cases hk : k = j
        · subst hk; simp
        · rw [Function.update_of_ne (f.injective.ne hk), Function.update_of_ne hk,
            f.injective.extend_apply]
      · rw [Function.update_of_ne fun e ↦ hi ⟨j, e.symm⟩, Function.extend_apply' _ _ _ hi,
          Function.extend_apply' _ _ _ hi]
  let L : (HilbertTensorPow H m →L[ℂ] HilbertTensorPow H m) →L[ℂ]
      (HilbertTensorPow H m →L[ℂ] HilbertTensorPow H n) :=
    ((ContinuousLinearMap.compL ℂ _ _ _).flip F).comp (toCLM (extendSlots f)) -
      ContinuousLinearMap.compL ℂ _ _ _ F
  have hmem (T) : T ∈ LinearMap.ker L.toLinearMap ↔ extendSlots f T ∘L F = F ∘L T := sub_eq_zero
  have hlist (l : List (Fin m)) (a : Fin m → H →L[ℂ] H) :
      extendSlots f (l.map fun i ↦ place i (a i)).prod ∘L F =
        F ∘L (l.map fun i ↦ place i (a i)).prod := by
    induction l with
    | nil => simp only [List.map_nil, List.prod_nil, _root_.map_one]; rfl
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, _root_.map_mul]
      change extendSlots f (place i (a i)) ∘L (extendSlots f _ ∘L F) = (F ∘L place i (a i)) ∘L _
      rw [ih, ← hplace, ContinuousLinearMap.comp_assoc]
  refine ContinuousLinearMap.ext fun z ↦ ?_
  have hs (s : Finset (HilbertTensorPow H m)) (T) := (hmem _).1 <|
    mul_starProjection_mem dense_span_ptmul _ L.isClosed_ker (by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      rw [hmem, rankOne_ptmul]
      exact hlist _ _) T s
  refine tendsto_nhds_unique (((extendSlots f T ∘L F).continuous.tendsto _).comp
    (tendsto_starProjection z))
    ((((F ∘L T).continuous.tendsto _).comp (tendsto_starProjection z)).congr fun s ↦ ?_)
  have h₁ := hs s 1
  have h₂ := hs s T
  rw [one_mul] at h₁
  rw [_root_.map_mul] at h₂
  have h₃ := DFunLike.congr_fun h₁ z
  have h₄ := DFunLike.congr_fun h₂ z
  simp only [ContinuousLinearMap.comp_apply, mul_apply_eq_comp, Function.comp_apply] at h₃ h₄ ⊢
  rw [← h₃, h₄]

/-- Padding is filling of one slot. `module: tensor-slot-extension.pad` -/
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

/-- Filling with a fixed vector of `a` intertwines the tensor powers of `a`.
`module: tensor-slot-extension.fill_power` -/
theorem map_fillSlots {m : ℕ} (f : Fin m ↪ Fin n) {ω : H} (hω : ‖ω‖ = 1) {a : H →L[ℂ] H}
    (ha : a ω = ω) : map n a ∘L (fillSlots f ω hω).toContinuousLinearMap =
      (fillSlots f ω hω).toContinuousLinearMap ∘L map m a := by
  refine ext_ptmul fun v ↦ ?_
  change map n a (fillSlots f ω hω (ptmul v)) = fillSlots f ω hω (map m a (ptmul v))
  rw [fillSlots_ptmul, map_ptmul, map_ptmul, fillSlots_ptmul]
  congr 1
  funext i
  by_cases hi : ∃ j, f j = i
  · obtain ⟨j, rfl⟩ := hi
    rw [f.injective.extend_apply, f.injective.extend_apply]
  · rw [Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hi, ha]

/-! ### Commutation -/

/-- The algebra of all operators. -/
private noncomputable def allOp (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :
    VonNeumannAlgebra H where
  toStarSubalgebra := ⊤
  centralizer_centralizer' := univ_subset_iff.1 Set.subset_centralizer_centralizer

private theorem mem_allOp (a : H →L[ℂ] H) : a ∈ allOp H := StarSubalgebra.mem_top

/-- What commutes with all operators in two slots commutes with every pair placement there. -/
private theorem commute_placePair_of_place {i j : Fin n} (h : i ≠ j)
    {C : HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n} (hi : ∀ a, Commute C (place i a))
    (hj : ∀ a, Commute C (place j a)) (T : H ⊗̂ H →L[ℂ] H ⊗̂ H) :
    Commute C (placePair i j h T) :=
  commute_placePair i j h (allOp H) (allOp H) (fun a _ ↦ hi a) (fun a _ ↦ hj a) T
    (mem_vonNeumannTensor_of_forall_mem mem_allOp mem_allOp T)

/-- Localisation: a gate on the slots `i, j` commutes with everything in another slot.
`module: tensor-slot-extension.commute_place` -/
theorem commute_place_placePair {i j k : Fin n} (h : i ≠ j) (hi : k ≠ i) (hj : k ≠ j)
    (a : H →L[ℂ] H) (T : H ⊗̂ H →L[ℂ] H ⊗̂ H) : Commute (place k a) (placePair i j h T) :=
  commute_placePair_of_place h (fun b ↦ place_commute hi a b) (fun b ↦ place_commute hj a b) T

/-- Localisation: gates on disjoint pairs of slots commute.
`module: tensor-slot-extension.commute_pairs` -/
theorem commute_placePair_placePair {i j k l : Fin n} (h : i ≠ j) (h' : k ≠ l) (hik : i ≠ k)
    (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (S T : H ⊗̂ H →L[ℂ] H ⊗̂ H) :
    Commute (placePair i j h S) (placePair k l h' T) :=
  commute_placePair_of_place h'
    (fun a ↦ (commute_place_placePair h hik.symm hjk.symm a S).symm)
    (fun a ↦ (commute_place_placePair h hil.symm hjl.symm a S).symm) T

/-- A permutation of the slots moves placements. -/
private theorem permUnitary_conj_place (σ : Equiv.Perm (Fin n)) (k : Fin n) (a : H →L[ℂ] H) :
    (permUnitary (E := H) σ).conjStarAlgEquiv (place k a) = place (σ k) a := by
  ext z
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  have := congrArg (fun S : HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n ↦
    S ((permUnitary (E := H) σ).symm z)) (permUnitary_place σ k a)
  simpa using this

/-- A permutation of the slots moves pair placements. `module: tensor-slot-extension.permute` -/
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

/-- Intertwining two slots with `a ⊗ a` is intertwining the whole power with its tensor power.
`module: tensor-slot-extension.pair_power` -/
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

end HilbertTensorPow
end CftAnyons
