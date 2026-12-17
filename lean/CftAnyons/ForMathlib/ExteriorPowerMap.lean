/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.ExteriorPowerInner
public import CftAnyons.ForMathlib.ExteriorPowerMinors
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Exterior powers of linear maps between complex inner product spaces

Let `E`, `F` be finite-dimensional complex inner product spaces. For `S : E →ₗ[ℂ] F` we study
`exteriorPower.map p S : ⋀[ℂ]^p E →ₗ[ℂ] ⋀[ℂ]^p F` with respect to the inner products of
`CftAnyons.ForMathlib.ExteriorPowerInner`. Composition and identity are `exteriorPower.map_comp` and
`exteriorPower.map_id` in Mathlib.

## Main definitions

* `exteriorPower.mapIsometry`: the exterior power of a linear isometry, as a linear isometry.
* `exteriorPower.mapIsometryEquiv`: the exterior power of a unitary, as a linear isometry
  equivalence.

## Main results

* `exteriorPower.map_adjoint`: `exteriorPower.map p` commutes with adjoints.
* `exteriorPower.inner_basis_map_basis`: the matrix entries in orthonormal bases are the minors.
* `exteriorPower.norm_map_le`: the operator norm of `exteriorPower.map p S` is at most `‖S‖ ^ p`.
-/

@[expose] public noncomputable section

namespace exteriorPower

open Module Set.powersetCard

open scoped InnerProductSpace

variable {p : ℕ} {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-! ### Adjoints -/

/-- The exterior power of the adjoint is the adjoint of the exterior power.
`module: fock-functor.adjoint` -/
theorem map_adjoint (S : E →ₗ[ℂ] F) : map p S.adjoint = (map p S).adjoint := by
  rw [LinearMap.eq_adjoint_iff]
  suffices h : (innerₛₗ ℂ).comp (map p S.adjoint) = (innerₛₗ ℂ).compl₂ (map p S) from
    fun v u ↦ congr($h v u)
  refine semilinearMap_ext fun y ↦ semilinearMap_ext fun x ↦ ?_
  simp [LinearMap.adjoint_inner_left]

/-- `exteriorPower.map p` maps `S† ∘ S` to the same expression for `exteriorPower.map p S`. -/
theorem map_adjoint_comp_self (S : E →ₗ[ℂ] F) :
    map p (S.adjoint ∘ₗ S) = (map p S).adjoint ∘ₗ map p S := by
  rw [map_comp, map_adjoint]

/-! ### Matrix entries -/

section Minors

variable {I K : Type*} [Fintype I] [LinearOrder I] [Fintype K] [LinearOrder K]

omit [FiniteDimensional ℂ E] in
/-- The matrix entries of `exteriorPower.map p S` between products of orthonormal basis vectors are
the minors of the matrix of `S`. This is `exteriorPower.inner_basis_map_basis` with the basis
vectors in simp normal form. -/
theorem inner_ιMulti_family_map_ιMulti_family (b : OrthonormalBasis I ℂ E)
    (c : OrthonormalBasis K ℂ F) (S : E →ₗ[ℂ] F) (T : Set.powersetCard K p)
    (J : Set.powersetCard I p) :
    ⟪ιMulti_family ℂ p c T, map p S (ιMulti_family ℂ p b J)⟫_ℂ =
      ((LinearMap.toMatrix b.toBasis c.toBasis S).submatrix
        (ofFinEmbEquiv.symm T) (ofFinEmbEquiv.symm J)).det := by
  have h := basis_repr_map_ιMulti_family b.toBasis c.toBasis S T J
  rw [b.coe_toBasis, ← c.toBasis_exteriorPowerComplex, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, c.coe_exteriorPowerComplex] at h
  exact h

omit [FiniteDimensional ℂ E] in
/-- The matrix entries of `exteriorPower.map p S` in the orthonormal bases of the exterior powers
induced by orthonormal bases are the minors of the matrix of `S`.
`module: fock-functor.inner_minor` -/
theorem inner_basis_map_basis (b : OrthonormalBasis I ℂ E) (c : OrthonormalBasis K ℂ F)
    (S : E →ₗ[ℂ] F) (T : Set.powersetCard K p) (J : Set.powersetCard I p) :
    ⟪c.toBasis.exteriorPower p T, map p S (b.toBasis.exteriorPower p J)⟫_ℂ =
      ((LinearMap.toMatrix b.toBasis c.toBasis S).submatrix
        (ofFinEmbEquiv.symm T) (ofFinEmbEquiv.symm J)).det := by
  simpa using inner_ιMulti_family_map_ιMulti_family b c S T J

/-- The matrix entries of the exterior power of `Matrix.toEuclideanLin S` between products of
standard basis vectors are the minors of `S`. -/
theorem inner_ιMulti_family_map_toEuclideanLin (S : Matrix K I ℂ) (T : Set.powersetCard K p)
    (J : Set.powersetCard I p) :
    ⟪ιMulti_family ℂ p (EuclideanSpace.basisFun K ℂ) T,
      map p (Matrix.toEuclideanLin S) (ιMulti_family ℂ p (EuclideanSpace.basisFun I ℂ) J)⟫_ℂ =
      (S.submatrix (ofFinEmbEquiv.symm T) (ofFinEmbEquiv.symm J)).det := by
  rw [inner_ιMulti_family_map_ιMulti_family, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.toMatrix_toLin]

end Minors

/-! ### Isometries and unitaries -/

/-- The exterior power of a linear isometry, as a linear isometry.
`module: fock-functor.isometry` -/
def mapIsometry (p : ℕ) (S : E →ₗᵢ[ℂ] F) : ⋀[ℂ]^p E →ₗᵢ[ℂ] ⋀[ℂ]^p F :=
  (map p S.toLinearMap).isometryOfInner fun u v ↦ by
    suffices h : ((innerₛₗ ℂ).comp (map p S.toLinearMap)).compl₂ (map p S.toLinearMap) =
        innerₛₗ ℂ from congr($h u v)
    refine semilinearMap_ext fun x ↦ semilinearMap_ext fun y ↦ ?_
    simp

/-- The linear map underlying `exteriorPower.mapIsometry` is `exteriorPower.map`.
`module: fock-functor.isometry` -/
@[simp]
theorem mapIsometry_toLinearMap (S : E →ₗᵢ[ℂ] F) :
    (mapIsometry p S).toLinearMap = map p S.toLinearMap :=
  rfl

/-- `exteriorPower.mapIsometry` acts as `exteriorPower.map`. -/
theorem mapIsometry_apply (S : E →ₗᵢ[ℂ] F) (u : ⋀[ℂ]^p E) :
    mapIsometry p S u = map p S.toLinearMap u :=
  rfl

/-- `exteriorPower.mapIsometry` on products. -/
@[simp]
theorem mapIsometry_ιMulti (S : E →ₗᵢ[ℂ] F) (x : Fin p → E) :
    mapIsometry p S (ιMulti ℂ p x) = ιMulti ℂ p (S ∘ x) :=
  map_apply_ιMulti _ x

/-- The exterior power of the identity is the identity. -/
@[simp]
theorem mapIsometry_id : mapIsometry p (LinearIsometry.id : E →ₗᵢ[ℂ] E) = LinearIsometry.id :=
  LinearIsometry.toLinearMap_injective map_id

/-- The exterior power of a composition of isometries is the composition of exterior powers. -/
theorem mapIsometry_comp (T : F →ₗᵢ[ℂ] G) (S : E →ₗᵢ[ℂ] F) :
    mapIsometry p (T.comp S) = (mapIsometry p T).comp (mapIsometry p S) :=
  LinearIsometry.toLinearMap_injective (map_comp _ _)

/-- The exterior power of a unitary, as a linear isometry equivalence. Its inverse is the exterior
power of the inverse. `module: fock-functor.unitary` -/
def mapIsometryEquiv (p : ℕ) (U : E ≃ₗᵢ[ℂ] F) : ⋀[ℂ]^p E ≃ₗᵢ[ℂ] ⋀[ℂ]^p F where
  toLinearEquiv := .ofLinearMap (map p U.toLinearEquiv.toLinearMap)
    (map p U.symm.toLinearEquiv.toLinearMap)
    (by rw [← map_comp, LinearIsometryEquiv.toLinearEquiv_symm, LinearEquiv.comp_symm, map_id])
    (by rw [← map_comp, LinearIsometryEquiv.toLinearEquiv_symm, LinearEquiv.symm_comp, map_id])
  norm_map' := (mapIsometry p U.toLinearIsometry).norm_map

/-- The linear map underlying `exteriorPower.mapIsometryEquiv` is `exteriorPower.map`. See
`exteriorPower.mapIsometryEquiv_symm` for the inverse. `module: fock-functor.unitary` -/
@[simp]
theorem mapIsometryEquiv_toLinearMap (U : E ≃ₗᵢ[ℂ] F) :
    (mapIsometryEquiv p U).toLinearEquiv.toLinearMap = map p U.toLinearEquiv.toLinearMap :=
  rfl

/-- The isometry underlying `exteriorPower.mapIsometryEquiv` is `exteriorPower.mapIsometry`. -/
@[simp]
theorem mapIsometryEquiv_toLinearIsometry (U : E ≃ₗᵢ[ℂ] F) :
    (mapIsometryEquiv p U).toLinearIsometry = mapIsometry p U.toLinearIsometry :=
  rfl

/-- `exteriorPower.mapIsometryEquiv` acts as `exteriorPower.map`. -/
theorem mapIsometryEquiv_apply (U : E ≃ₗᵢ[ℂ] F) (u : ⋀[ℂ]^p E) :
    mapIsometryEquiv p U u = map p U.toLinearEquiv.toLinearMap u :=
  rfl

/-- The inverse of the exterior power of a unitary is the exterior power of the inverse.
`module: fock-functor.unitary` -/
theorem mapIsometryEquiv_symm (U : E ≃ₗᵢ[ℂ] F) :
    (mapIsometryEquiv p U).symm = mapIsometryEquiv p U.symm :=
  rfl

/-- `exteriorPower.mapIsometryEquiv` on products. -/
@[simp]
theorem mapIsometryEquiv_ιMulti (U : E ≃ₗᵢ[ℂ] F) (x : Fin p → E) :
    mapIsometryEquiv p U (ιMulti ℂ p x) = ιMulti ℂ p (U ∘ x) :=
  map_apply_ιMulti _ x

/-- The inverse of `exteriorPower.mapIsometryEquiv` on products. -/
@[simp]
theorem mapIsometryEquiv_symm_ιMulti (U : E ≃ₗᵢ[ℂ] F) (y : Fin p → F) :
    (mapIsometryEquiv p U).symm (ιMulti ℂ p y) = ιMulti ℂ p (U.symm ∘ y) :=
  map_apply_ιMulti _ y

/-- The exterior power of the identity is the identity. -/
@[simp]
theorem mapIsometryEquiv_refl :
    mapIsometryEquiv p (LinearIsometryEquiv.refl ℂ E) = LinearIsometryEquiv.refl ℂ _ :=
  LinearIsometryEquiv.toLinearEquiv_injective (LinearEquiv.toLinearMap_injective map_id)

/-- The exterior power of a composition of unitaries is the composition of exterior powers. -/
theorem mapIsometryEquiv_trans (U : E ≃ₗᵢ[ℂ] F) (V : F ≃ₗᵢ[ℂ] G) :
    mapIsometryEquiv p (U.trans V) = (mapIsometryEquiv p U).trans (mapIsometryEquiv p V) :=
  LinearIsometryEquiv.toLinearEquiv_injective (LinearEquiv.toLinearMap_injective (map_comp _ _))

/-! ### Operator norm -/

/-- A product of eigenvectors of `A` is an eigenvector of `exteriorPower.map p A`, for the product
of the eigenvalues. -/
theorem map_ιMulti_family_of_smul {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [LinearOrder ι] {A : M →ₗ[R] M} {v : ι → M} {l : ι → R} (h : ∀ i, A (v i) = l i • v i)
    (J : Set.powersetCard ι p) :
    map p A (ιMulti_family R p v J) = (∏ i ∈ J.1, l i) • ιMulti_family R p v J := by
  have hJ : ∏ i ∈ J.1, l i = ∏ r, l (ofFinEmbEquiv.symm J r) := by
    conv_lhs => rw [← J.1.map_orderEmbOfFin_univ J.2, Finset.prod_map]
    rfl
  rw [map_apply_ιMulti_family, hJ, ιMulti_family, ιMulti_family, ← AlternatingMap.map_smul_univ]
  congr 1
  ext r
  exact h _

/-- If `exteriorPower.map p S` is applied to a vector, the norm grows at most by `‖S‖ ^ p`. -/
theorem norm_map_apply_le (S : E →ₗ[ℂ] F) (u : ⋀[ℂ]^p E) :
    ‖map p S u‖ ≤ ‖S.toContinuousLinearMap‖ ^ p * ‖u‖ := by
  -- `h` is an orthonormal eigenbasis of `S† S` with eigenvalues `l`
  have hA := S.isSymmetric_adjoint_comp_self
  obtain ⟨h, l, hl⟩ : ∃ (h : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E)
      (l : Fin (finrank ℂ E) → ℝ), ∀ i, (S.adjoint ∘ₗ S) (h i) = (l i : ℂ) • h i :=
    ⟨_, _, hA.apply_eigenvectorBasis rfl⟩
  have hl' (i) : l i = ‖S (h i)‖ ^ 2 := by
    have : ⟪h i, (S.adjoint ∘ₗ S) (h i)⟫_ℂ = l i := by
      rw [hl, inner_smul_right, inner_self_eq_norm_sq_to_K, h.norm_eq_one]
      simp
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K] at this
    exact Complex.ofReal_injective (by simpa using this.symm)
  have hl₀ (i) : 0 ≤ l i := hl' i ▸ sq_nonneg _
  have hl₁ (i) : l i ≤ ‖S.toContinuousLinearMap‖ ^ 2 := by
    rw [hl']
    gcongr
    simpa using S.toContinuousLinearMap.le_opNorm (h i)
  -- hence `w` is an orthonormal eigenbasis of `(Λ^p S)† (Λ^p S)`
  let w := h.exteriorPowerComplex p
  have hw (J) : ⟪w J, (map p S).adjoint (map p S u)⟫_ℂ = (∏ i ∈ J.1, l i : ℝ) * ⟪w J, u⟫_ℂ := by
    rw [LinearMap.adjoint_inner_right, ← LinearMap.adjoint_inner_left, ← LinearMap.comp_apply,
      ← map_adjoint_comp_self, h.coe_exteriorPowerComplex, map_ιMulti_family_of_smul hl,
      inner_smul_left]
    simp
  have key : ‖map p S u‖ ^ 2 = ∑ J, (∏ i ∈ J.1, l i) * ‖⟪w J, u⟫_ℂ‖ ^ 2 := by
    have hu : (‖map p S u‖ ^ 2 : ℂ) = ⟪map p S u, map p S u⟫_ℂ := by
      simp [inner_self_eq_norm_sq_to_K]
    have : ((‖map p S u‖ ^ 2 : ℝ) : ℂ) = ∑ J, ((∏ i ∈ J.1, l i) * ‖⟪w J, u⟫_ℂ‖ ^ 2 : ℝ) := by
      rw [Complex.ofReal_pow, hu, ← LinearMap.adjoint_inner_right,
        ← w.sum_inner_mul_inner, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      rw [hw, ← inner_conj_symm, mul_left_comm, Complex.conj_mul']
      push_cast
      rfl
    exact_mod_cast this
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [key, mul_pow, ← w.sum_sq_norm_inner_right u, Finset.mul_sum]
  gcongr with J
  calc ∏ i ∈ J.1, l i ≤ ∏ _i ∈ J.1, ‖S.toContinuousLinearMap‖ ^ 2 :=
        Finset.prod_le_prod₀ (fun i _ ↦ hl₀ i) fun i _ ↦ hl₁ i
    _ = (‖S.toContinuousLinearMap‖ ^ p) ^ 2 := by
        rw [Finset.prod_const, card_eq, ← pow_mul, ← pow_mul, mul_comm]

/-- The operator norm of `exteriorPower.map p S` is at most the `p`-th power of that of `S`.
`module: fock-functor.norm_le` -/
theorem norm_map_le (S : E →ₗ[ℂ] F) :
    ‖(map p S).toContinuousLinearMap‖ ≤ ‖S.toContinuousLinearMap‖ ^ p :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_map_apply_le S)

/-- The exterior power of a contraction is a contraction. `module: fock-functor.contraction` -/
theorem norm_map_le_one {S : E →ₗ[ℂ] F} (hS : ‖S.toContinuousLinearMap‖ ≤ 1) :
    ‖(map p S).toContinuousLinearMap‖ ≤ 1 :=
  (norm_map_le S).trans (pow_le_one₀ (norm_nonneg _) hS)

end exteriorPower
