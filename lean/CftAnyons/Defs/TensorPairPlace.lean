/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.HilbertTensorPow
public import CftAnyons.Defs.VonNeumannTensor
import CftAnyons.ForMathlib.InnerProductFamily
import CftAnyons.ForMathlib.StrongConvergenceSpan
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Operators on two copies placed in two slots of a tensor power

For distinct slots `i` and `j` of a tensor power there is a unitary onto `G ⊗̂ (E ⊗̂ E)` that
carries the two slots to the second factor. The placement of `T` is `1 ⊗ T` seen through this
unitary. It is the only unital star homomorphism with the value `place i a * place j b` at `a ⊗ b`,
so the choice of the unitary does not matter.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace CftAnyons

open scoped HilbertTensor

universe u

/-! ### Amplification of operators on the second factor -/

section amplification

open HilbertTensor

variable {G F : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The amplification `T ↦ 1 ⊗ T` as a star homomorphism. -/
private def amplify : (F →L[ℂ] F) →⋆ₐ[ℂ] (G ⊗̂ F →L[ℂ] G ⊗̂ F) where
  toFun T := HilbertTensor.map 1 T
  map_zero' := ext_tmul fun x y ↦ by simp
  map_one' := map_one
  map_add' S T := ext_tmul fun x y ↦ by simp
  map_mul' S T := ext_tmul fun x y ↦ by simp
  commutes' c := ext_tmul fun x y ↦ by simp [Algebra.algebraMap_eq_smul_one]
  map_star' T := by simp

private theorem amplify_tmul (T : F →L[ℂ] F) (x : G) (y : F) :
    amplify T (tmul x y) = tmul x (T y) := by
  change HilbertTensor.map 1 T (tmul x y) = _
  simp

private theorem isNormalOn_amplify : IsNormalOn univ (amplify (G := G) (F := F)) := by
  intro r X hX
  let B : Set (F →Lₚₜ[ℂ] F) := {Y | (show F →L[ℂ] F from Y) ∈ univ ∧
    ‖(show F →L[ℂ] F from Y)‖ ≤ r}
  let toOp : (F →Lₚₜ[ℂ] F) → (F →L[ℂ] F) := fun Y ↦ Y
  refine PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr fun z ↦ ?_
  change Tendsto (fun Y ↦ amplify (toOp Y) z) (𝓝[B] X) (𝓝 (amplify (toOp X) z))
  refine ContinuousLinearMap.tendsto_apply_of_bounded_of_dense_span dense_span_tmul
    (C := 2 * r) (by linarith [hX.2, norm_nonneg (toOp X)]) ?_ ?_ z
  · filter_upwards [show ∀ᶠ Y in 𝓝[B] X, Y ∈ B from self_mem_nhdsWithin] with Y hY
    rw [← map_sub]
    exact (NonUnitalStarAlgHom.norm_apply_le amplify (toOp Y - toOp X)).trans
      ((norm_sub_le (toOp Y) (toOp X)).trans (by linarith [hY.2, hX.2]))
  · rintro _ ⟨x, y, rfl⟩
    simp only [amplify_tmul]
    have hY : Tendsto (fun Y : F →Lₚₜ[ℂ] F ↦ toOp Y y) (𝓝[B] X) (𝓝 (toOp X y)) :=
      (continuous_eval_const y).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact ((tmul x).continuous.tendsto _).comp hY

/-- The slice of an operator between two vectors of the first factor. -/
private def slice (ξ η : G) (C : G ⊗̂ F →L[ℂ] G ⊗̂ F) : F →L[ℂ] F :=
  (tmul ξ : F →L[ℂ] G ⊗̂ F).adjoint ∘L C ∘L tmul η

omit [CompleteSpace G] in
private theorem inner_slice (ξ η : G) (C : G ⊗̂ F →L[ℂ] G ⊗̂ F) (y z : F) :
    ⟪y, slice ξ η C z⟫_ℂ = ⟪tmul ξ y, C (tmul η z)⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

/-- An operator commutes with `1 ⊗ T` if and only if all its slices commute with `T`. -/
private theorem commute_amplify_iff {C : G ⊗̂ F →L[ℂ] G ⊗̂ F} {T : F →L[ℂ] F} :
    Commute C (amplify T) ↔ ∀ ξ η : G, Commute (slice ξ η C) T := by
  have hs (ξ : G) (y : F) (v : G ⊗̂ F) :
      ⟪tmul ξ y, amplify T v⟫_ℂ = ⟪tmul ξ (star T y), v⟫_ℂ := by
    rw [← amplify_tmul, map_star]
    exact (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
  have ht (y v : F) : ⟪y, T v⟫_ℂ = ⟪star T y, v⟫_ℂ :=
    (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
  constructor
  · intro h ξ η
    refine ContinuousLinearMap.ext fun z ↦ ext_inner_left ℂ fun y ↦ ?_
    change ⟪y, slice ξ η C (T z)⟫_ℂ = ⟪y, T (slice ξ η C z)⟫_ℂ
    rw [ht, inner_slice, inner_slice, ← hs, ← amplify_tmul]
    exact congrArg (fun S : G ⊗̂ F →L[ℂ] G ⊗̂ F ↦ ⟪tmul ξ y, S (tmul η z)⟫_ℂ) h.eq
  · intro h
    refine ext_tmul fun η z ↦ HilbertTensor.ext_inner_left fun ξ y ↦ ?_
    change ⟪tmul ξ y, C (amplify T (tmul η z))⟫_ℂ = ⟪tmul ξ y, amplify T (C (tmul η z))⟫_ℂ
    rw [hs, amplify_tmul, ← inner_slice, ← inner_slice, ← ht]
    exact congrArg (fun S : F →L[ℂ] F ↦ ⟪y, S z⟫_ℂ) (h ξ η).eq

end amplification

/-! ### Uniqueness -/

section uniqueness

open HilbertTensor

variable {E F K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Star homomorphisms on the operators of a tensor product that agree on the operators `a ⊗ b`
agree on the operators of rank one. -/
private theorem eq_on_rankOne {φ ψ : (E ⊗̂ F →L[ℂ] E ⊗̂ F) →⋆ₐ[ℂ] (K →L[ℂ] K)}
    (h : ∀ a b, φ (HilbertTensor.map a b) = ψ (HilbertTensor.map a b)) (ξ η : E ⊗̂ F) :
    φ (InnerProductSpace.rankOne ℂ ξ η) = ψ (InnerProductSpace.rankOne ℂ ξ η) := by
  let L (φ : (E ⊗̂ F →L[ℂ] E ⊗̂ F) →⋆ₐ[ℂ] (K →L[ℂ] K)) :
      (E ⊗̂ F →L[ℂ] E ⊗̂ F) →L[ℂ] (K →L[ℂ] K) :=
    LinearMap.mkContinuous φ.toAlgHom.toLinearMap 1
      fun T ↦ by simpa using NonUnitalStarAlgHom.norm_apply_le φ T
  -- the operator `ξ ↦ |ξ⟩⟨η|` is linear and continuous
  let R (η : E ⊗̂ F) : E ⊗̂ F →L[ℂ] (E ⊗̂ F →L[ℂ] E ⊗̂ F) :=
    ContinuousLinearMap.smulRightL ℂ (E ⊗̂ F) (E ⊗̂ F) (innerSL ℂ η)
  have hR (ξ η : E ⊗̂ F) : R η ξ = InnerProductSpace.rankOne ℂ ξ η := by ext; simp [R]
  have hstar (φ : (E ⊗̂ F →L[ℂ] E ⊗̂ F) →⋆ₐ[ℂ] (K →L[ℂ] K)) (ξ η : E ⊗̂ F) :
      φ (InnerProductSpace.rankOne ℂ ξ η) = star (φ (InnerProductSpace.rankOne ℂ η ξ)) := by
    rw [← map_star, ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]
  have h₁ (x : E) (y : F) (ξ : E ⊗̂ F) : φ (InnerProductSpace.rankOne ℂ ξ (tmul x y)) =
      ψ (InnerProductSpace.rankOne ℂ ξ (tmul x y)) := by
    have : (L φ).comp (R (tmul x y)) = (L ψ).comp (R (tmul x y)) := by
      refine ext_tmul fun x' y' ↦ ?_
      change φ (R _ _) = ψ (R _ _)
      have hm : R (tmul x y) (tmul x' y') = HilbertTensor.map (InnerProductSpace.rankOne ℂ x' x)
          (InnerProductSpace.rankOne ℂ y' y) :=
        ext_tmul fun u v ↦ by simp [hR, smul_smul, mul_comm]
      rw [hm, h]
    have h₂ : φ (R (tmul x y) ξ) = ψ (R (tmul x y) ξ) := DFunLike.congr_fun this ξ
    rwa [hR] at h₂
  have : (L φ).comp (R η) = (L ψ).comp (R η) := by
    refine ext_tmul fun x y ↦ ?_
    change φ (R _ _) = ψ (R _ _)
    rw [hR, hstar φ, hstar ψ, h₁]
  have h₂ : φ (R η ξ) = ψ (R η ξ) := DFunLike.congr_fun this ξ
  rwa [hR] at h₂

/-- A star homomorphism that agrees with a normal one on the operators `a ⊗ b` is equal to it. -/
private theorem eq_of_isNormalOn {φ ψ : (E ⊗̂ F →L[ℂ] E ⊗̂ F) →⋆ₐ[ℂ] (K →L[ℂ] K)}
    (hφ : IsNormalOn univ φ)
    (h : ∀ a b, φ (HilbertTensor.map a b) = ψ (HilbertTensor.map a b)) : φ = ψ := by
  classical
  refine StarAlgHom.ext fun T ↦ ContinuousLinearMap.ext fun z ↦ ?_
  let P (s : Finset (E ⊗̂ F)) : E ⊗̂ F →L[ℂ] E ⊗̂ F :=
    (Submodule.span ℂ (s : Set (E ⊗̂ F))).starProjection
  have hP (s : Finset (E ⊗̂ F)) (S : E ⊗̂ F →L[ℂ] E ⊗̂ F) : φ (S * P s) = ψ (S * P s) := by
    let b := stdOrthonormalBasis ℂ (Submodule.span ℂ (s : Set (E ⊗̂ F)))
    have hs : S * P s = ∑ k, InnerProductSpace.rankOne ℂ (S (b k)) (b k : E ⊗̂ F) := by
      change S * Submodule.starProjection _ = _
      rw [b.starProjection_eq_sum_rankOne, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ext; simp
    rw [hs, map_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ eq_on_rankOne h _ _
  have hlim : Tendsto (fun s ↦ φ (P s) z) atTop (𝓝 (φ 1 z)) := by
    refine hφ.tendsto_apply (r := 1) (Eventually.of_forall fun s ↦ ⟨mem_univ _,
      Submodule.starProjection_norm_le _⟩) ⟨mem_univ _, ContinuousLinearMap.norm_id_le⟩
      (fun ξ ↦ tendsto_const_nhds.congr' ?_) z
    filter_upwards [eventually_ge_atTop {ξ}] with s hs
    exact (Submodule.starProjection_eq_self_iff.mpr
      (Submodule.subset_span (hs (Finset.mem_singleton_self ξ)))).symm
  have hzero (s : Finset (E ⊗̂ F)) : φ T (φ (P s) z) = ψ T (φ (P s) z) := by
    have h₁ : φ (P s) = ψ (P s) := by simpa using hP s 1
    have h₂ := hP s T
    rw [map_mul, map_mul, ← h₁] at h₂
    exact DFunLike.congr_fun h₂ z
  have := tendsto_nhds_unique (((φ T).continuous.tendsto _).comp hlim)
    ((((ψ T).continuous.tendsto _).comp hlim).congr fun s ↦ (hzero s).symm)
  simpa using this

end uniqueness

namespace HilbertTensorPow

open HilbertTensor

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {n : ℕ}

/-! ### Existence -/

/-- Two distinct slots of a power can be carried to a separate second factor. -/
private theorem exists_pairUnitary {i j : Fin n} (h : i ≠ j) :
    ∃ (m : ℕ) (ρ : Fin m → Fin n)
      (V : HilbertTensorPow E n ≃ₗᵢ[ℂ] HilbertTensorPow E m ⊗̂ (E ⊗̂ E)),
      (∀ k, ρ k ≠ i ∧ ρ k ≠ j) ∧
      ∀ x, V (ptmul x) = tmul (ptmul (x ∘ ρ)) (tmul (x i) (x j)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by have := i.2; have := j.2; omega⟩
  obtain ⟨e, hi, hj⟩ : ∃ e : Equiv.Perm (Fin (m + 2)),
      e (Fin.last m).castSucc = i ∧ e (Fin.last (m + 1)) = j := by
    let a := (Fin.last m).castSucc
    let j' := Equiv.swap i a j
    have hj' : j' ≠ a := fun hh ↦ h ((Equiv.swap i a).injective
      ((Equiv.swap_apply_left i a).trans hh.symm))
    refine ⟨Equiv.swap i a * Equiv.swap j' (Fin.last (m + 1)), ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hj'.symm (Fin.castSucc_ne_last _),
        Equiv.swap_apply_right]
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      exact Equiv.swap_apply_self i a j
  let ρ (k : Fin m) : Fin (m + 2) := e k.castSucc.castSucc
  let f (x : Fin (m + 2) → E) := tmul (ptmul (x ∘ ρ)) (tmul (x i) (x j))
  have hf (x y : Fin (m + 2) → E) : ⟪f x, f y⟫_ℂ = ⟪ptmul x, ptmul y⟫_ℂ := by
    rw [inner_tmul, inner_tmul, inner_ptmul, inner_ptmul,
      ← Equiv.prod_comp e fun k ↦ ⟪x k, y k⟫_ℂ, Fin.prod_univ_castSucc,
      Fin.prod_univ_castSucc, hi, hj, mul_assoc]
    rfl
  obtain ⟨V, hV⟩ := exists_linearIsometry_of_inner_eq ptmul f dense_span_ptmul hf
  have hsurj : Function.Surjective V := by
    let R : Submodule ℂ (HilbertTensorPow E m ⊗̂ (E ⊗̂ E)) := LinearMap.range V.toLinearMap
    have hR : IsClosed (R : Set (HilbertTensorPow E m ⊗̂ (E ⊗̂ E))) :=
      V.isometry.isClosedEmbedding.isClosed_range
    have hmem (w : Fin m → E) (y z : E) : tmul (ptmul w) (tmul y z) ∈ R := by
      let x : Fin (m + 2) → E := (Fin.snoc (Fin.snoc w y : Fin (m + 1) → E) z) ∘ e.symm
      refine ⟨ptmul x, (hV x).trans ?_⟩
      have h₁ : x ∘ ρ = w := by funext k; simp [x, ρ]
      have h₂ : x i = y := by simp [x, ← hi]
      have h₃ : x j = z := by simp [x, ← hj]
      simp only [f, h₁, h₂, h₃]
    have hall (v : HilbertTensorPow E m) (w : E ⊗̂ E) : tmul v w ∈ R := by
      refine tmul.bilinear_mem_of_dense_span dense_span_ptmul dense_span_tmul hR ?_ v w
      rintro _ ⟨w, rfl⟩ _ ⟨y, z, rfl⟩
      exact hmem w y z
    intro v
    refine closure_minimal (Submodule.span_le.mpr ?_) hR (dense_span_tmul v)
    rintro _ ⟨v, w, rfl⟩
    exact hall v w
  refine ⟨m, ρ, LinearIsometryEquiv.ofSurjective V hsurj, fun k ↦ ⟨?_, ?_⟩, hV⟩
  · rw [← hi]
    exact fun hh ↦ Fin.castSucc_ne_last k (Fin.castSucc_injective _ (e.injective hh))
  · rw [← hj]
    exact fun hh ↦ Fin.castSucc_ne_last _ (e.injective hh)

variable [CompleteSpace E]

private theorem exists_placePair {i j : Fin n} (h : i ≠ j) :
    ∃ φ : (E ⊗̂ E →L[ℂ] E ⊗̂ E) →⋆ₐ[ℂ] (HilbertTensorPow E n →L[ℂ] HilbertTensorPow E n),
      IsNormalOn univ φ ∧ (∀ a b, φ (HilbertTensor.map a b) = place i a * place j b) ∧
      ∀ (M N : VonNeumannAlgebra E) (C : HilbertTensorPow E n →L[ℂ] HilbertTensorPow E n),
        (∀ a ∈ M, Commute C (place i a)) → (∀ b ∈ N, Commute C (place j b)) →
        ∀ T ∈ vonNeumannTensor M N, Commute C (φ T) := by
  obtain ⟨m, ρ, V, hρ, hV⟩ := exists_pairUnitary (E := E) h
  let φ : (E ⊗̂ E →L[ℂ] E ⊗̂ E) →⋆ₐ[ℂ] (HilbertTensorPow E n →L[ℂ] HilbertTensorPow E n) :=
    (StarAlgHom.ofClass V.symm.conjStarAlgEquiv).comp amplify
  have hφ (T : E ⊗̂ E →L[ℂ] E ⊗̂ E) (z : HilbertTensorPow E n) :
      φ T z = V.symm (amplify T (V z)) := rfl
  have hmap (a b : E →L[ℂ] E) : φ (HilbertTensor.map a b) = place i a * place j b := by
    refine ext_ptmul fun x ↦ ?_
    have hx : Function.update (Function.update x j (b (x j))) i (a (x i)) ∘ ρ = x ∘ ρ := by
      funext k
      simp [Function.update_of_ne (hρ k).1, Function.update_of_ne (hρ k).2]
    rw [hφ, V.symm_apply_eq, hV, amplify_tmul, map_tmul, mul_apply_eq_comp, place_ptmul,
      place_ptmul, Function.update_of_ne h, hV, hx, Function.update_self,
      Function.update_of_ne h.symm, Function.update_self]
  have hconj (T : E ⊗̂ E →L[ℂ] E ⊗̂ E) : V.conjStarAlgEquiv (φ T) = amplify T := by
    refine ContinuousLinearMap.ext fun z ↦ ?_
    change V (φ T (V.symm z)) = _
    rw [hφ, V.apply_symm_apply, V.apply_symm_apply]
  have hcomm (C : HilbertTensorPow E n →L[ℂ] HilbertTensorPow E n) (T : E ⊗̂ E →L[ℂ] E ⊗̂ E) :
      Commute C (φ T) ↔ Commute (V.conjStarAlgEquiv C) (amplify T) := by
    rw [← hconj]
    exact ⟨fun h ↦ h.map V.conjStarAlgEquiv,
      fun h ↦ Commute.of_map (f := V.conjStarAlgEquiv) V.conjStarAlgEquiv.injective h⟩
  refine ⟨φ, ?_, hmap, fun M N C hM hN T hT ↦ ?_⟩
  · exact isNormalOn_amplify.comp_clm V.symm.toContinuousLinearEquiv.toContinuousLinearMap
      V.toContinuousLinearEquiv.toContinuousLinearMap
  · refine (hcomm C T).mpr (commute_amplify_iff.mpr fun ξ η ↦
      mem_vonNeumannTensor_iff.mp hT _ (fun a ha ↦ ?_) fun b hb ↦ ?_)
    · refine (commute_amplify_iff.mp ((hcomm C _).mp ?_) ξ η).symm
      rw [hmap, _root_.map_one, mul_one]
      exact hM a ha
    · refine (commute_amplify_iff.mp ((hcomm C _).mp ?_) ξ η).symm
      rw [hmap, _root_.map_one, one_mul]
      exact hN b hb

/-- An operator on two copies, acting on the slots `i` and `j` of a power: the first copy goes to
slot `i`, the second to slot `j`. `db: tensor-pair-place` -/
@[no_expose] def placePair (i j : Fin n) (h : i ≠ j) :
    (E ⊗̂ E →L[ℂ] E ⊗̂ E) →⋆ₐ[ℂ] (HilbertTensorPow E n →L[ℂ] HilbertTensorPow E n) :=
  (exists_placePair h).choose

/-- The placement of an operator on two copies is normal. `db: tensor-pair-place` -/
theorem isNormalOn_placePair (i j : Fin n) (h : i ≠ j) :
    IsNormalOn univ (placePair (E := E) i j h) :=
  (exists_placePair h).choose_spec.1

/-- The placement of `a ⊗ b` acts by `a` in slot `i` and by `b` in slot `j`.
`db: tensor-pair-place` -/
@[simp] theorem placePair_map (i j : Fin n) (h : i ≠ j) (a b : E →L[ℂ] E) :
    placePair i j h (HilbertTensor.map a b) = place i a * place j b :=
  (exists_placePair h).choose_spec.2.1 a b

/-- The placement depends only on the two slots. `db: tensor-pair-place` -/
theorem placePair_congr {i i' j j' : Fin n} (hi : i = i') (hj : j = j') (h : i ≠ j) (h' : i' ≠ j')
    (T : E ⊗̂ E →L[ℂ] E ⊗̂ E) : placePair i j h T = placePair i' j' h' T := by
  subst hi hj; rfl

/-- An operator that commutes with `M` in slot `i` and with `N` in slot `j` commutes with the
placement of every member of the von Neumann tensor product of `M` and `N`.
`db: tensor-pair-place` -/
theorem commute_placePair (i j : Fin n) (h : i ≠ j) (M N : VonNeumannAlgebra E)
    {C : HilbertTensorPow E n →L[ℂ] HilbertTensorPow E n}
    (hi : ∀ a ∈ M, Commute C (place i a)) (hj : ∀ b ∈ N, Commute C (place j b)) :
    ∀ T ∈ vonNeumannTensor M N, Commute C (placePair i j h T) :=
  (exists_placePair h).choose_spec.2.2 M N C hi hj

/-- The placement in two slots is the only unital star homomorphism with its values on the operators
`a ⊗ b`; normality need not be assumed. `db: tensor-pair-place` -/
theorem eq_placePair (i j : Fin n) (h : i ≠ j)
    {φ : (E ⊗̂ E →L[ℂ] E ⊗̂ E) →⋆ₐ[ℂ] (HilbertTensorPow E n →L[ℂ] HilbertTensorPow E n)}
    (hφ : ∀ a b, φ (HilbertTensor.map a b) = place i a * place j b) : φ = placePair i j h :=
  (eq_of_isNormalOn (isNormalOn_placePair i j h) fun a b ↦ by rw [placePair_map, hφ]).symm

end HilbertTensorPow
end CftAnyons
