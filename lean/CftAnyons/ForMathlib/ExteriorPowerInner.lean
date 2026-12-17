/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Inner product on exterior powers of complex inner product spaces

For a finite-dimensional complex inner product space `E` we construct the inner product on
`⋀[ℂ]^n E` with `⟪x 0 ∧ ⋯ ∧ x (n - 1), y 0 ∧ ⋯ ∧ y (n - 1)⟫ = det (⟪x i, y j⟫)`. It is conjugate
linear in the first slot, as everywhere in Mathlib.

This is the complex analogue of `Mathlib/Analysis/InnerProductSpace/ExteriorPower.lean`, which is
about `⋀[ℝ]^n E`. The names here are those of that file with the suffix `_complex` or `Complex`, so
that both files can be imported together.

## Main definitions

* `exteriorPower.instNormedAddCommGroupComplex`, `exteriorPower.instInnerProductSpaceComplex`: the
  norm and the inner product on `⋀[ℂ]^n E`.
* `OrthonormalBasis.exteriorPowerComplex`: the orthonormal basis of `⋀[ℂ]^n E` induced by an
  orthonormal basis of `E`.

## Main results

* `exteriorPower.inner_ιMulti_ιMulti_complex`: the Gram determinant formula.
* `exteriorPower.eq_innerₛₗ_of_ιMulti`: no other sesquilinear form has that formula.
* `Orthonormal.ιMulti_family_complex`: products of members of an orthonormal family are orthonormal.

## Implementation notes

The additive group and the module structure are those that `⋀[ℂ]^n E` has as a submodule of the
exterior algebra. The instances are stated over `ℂ` and not over `RCLike 𝕜`, because the latter
would compete with Mathlib's instances at `𝕜 = ℝ`.

Mathlib has no semilinear alternating maps, so the sesquilinear form is built in two steps. A tuple
`y` defines the conjugate linear functional `⟪·, y 0 ∧ ⋯ ∧ y (n - 1)⟫`, the conjugate of a
functional given by `exteriorPower.pairingDual`. This functional is linear and alternating in `y`,
hence extends to `⋀[ℂ]^n E`.
-/

@[expose] public noncomputable section

namespace exteriorPower

open Matrix Module

open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ}

/-- Two semilinear maps on an exterior power are equal if they agree on all products. -/
theorem semilinearMap_ext {R S M P : Type*} [CommRing R] [Semiring S] [AddCommGroup M] [Module R M]
    [AddCommMonoid P] [Module S P] {σ : R →+* S} {f g : ⋀[R]^n M →ₛₗ[σ] P}
    (h : ∀ x : Fin n → M, f (ιMulti R n x) = g (ιMulti R n x)) : f = g :=
  LinearMap.ext_on_range (ιMulti_span R n M) h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The conjugate linear functional `⟪·, y 0 ∧ ⋯ ∧ y (n - 1)⟫` on `⋀[ℂ]^n E`, as an alternating map
in `y`. -/
private def innerProductFormAux : E [⋀^Fin n]→ₗ[ℂ] (⋀[ℂ]^n E →ₗ⋆[ℂ] ℂ) where
  toFun y := (starLinearEquiv ℂ (A := ℂ)).toLinearMap.comp
    (pairingDual ℂ E n (ιMulti ℂ n (innerₛₗ ℂ ∘ y)))
  map_update_add' y i a b := by
    ext u
    simp [Function.comp_update]
  map_update_smul' y i c a := by
    ext u
    simp [Function.comp_update]
  map_eq_zero_of_eq' y i j h hij := by
    ext u
    simp [(ιMulti ℂ n).map_eq_zero_of_eq (innerₛₗ ℂ ∘ y) (congrArg (innerₛₗ ℂ) h) hij]

/-- The inner product on `⋀[ℂ]^n E` as a sesquilinear form, with the linear argument first. This is
an implementation detail of the instance `exteriorPower.instInnerProductSpaceComplex`. -/
private def innerProductForm : ⋀[ℂ]^n E →ₗ[ℂ] ⋀[ℂ]^n E →ₗ⋆[ℂ] ℂ :=
  alternatingMapLinearEquiv innerProductFormAux

private lemma innerProductForm_ιMulti_ιMulti (x y : Fin n → E) :
    innerProductForm (ιMulti ℂ n y) (ιMulti ℂ n x) = (of fun i j ↦ ⟪x i, y j⟫_ℂ).det := by
  simp only [innerProductForm, alternatingMapLinearEquiv_apply_ιMulti]
  change conj (pairingDual ℂ E n (ιMulti ℂ n (innerₛₗ ℂ ∘ y)) (ιMulti ℂ n x)) = _
  rw [pairingDual_ιMulti_ιMulti, RingHom.map_det]
  congr 1
  ext i j
  simp

private lemma innerProductForm_symm (u v : ⋀[ℂ]^n E) :
    conj (innerProductForm u v) = innerProductForm v u := by
  suffices h : innerProductForm (E := E) (n := n) =
      LinearMap.flip (innerProductForm.compr₂ₛₗ (starLinearEquiv ℂ (A := ℂ)).toLinearMap) by
    exact congr($h v u).symm
  refine semilinearMap_ext fun y ↦ semilinearMap_ext fun x ↦ ?_
  change _ = conj (innerProductForm (ιMulti ℂ n x) (ιMulti ℂ n y))
  rw [innerProductForm_ιMulti_ιMulti, innerProductForm_ιMulti_ιMulti, RingHom.map_det,
    ← det_transpose]
  congr 1
  ext i j
  simp

private lemma innerProductForm_ιMulti_family_of_orthonormal {ι : Type*} [LinearOrder ι] {v : ι → E}
    (hv : Orthonormal ℂ v) (s t : Set.powersetCard ι n) :
    innerProductForm (ιMulti_family ℂ n v t) (ιMulti_family ℂ n v s) = if s = t then 1 else 0 := by
  rw [ιMulti_family, ιMulti_family, innerProductForm_ιMulti_ιMulti]
  split_ifs with h
  · subst h
    exact (congrArg det (gram_eq_one_iff_orthonormal.mpr
      (hv.comp _ (Set.powersetCard.ofFinEmbEquiv.symm s).injective))).trans det_one
  · obtain ⟨x, hxs, hxt⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne s t).mp h
    obtain ⟨i, rfl⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s x).mpr hxs
    refine det_eq_zero_of_row_eq_zero i fun j ↦ hv.inner_eq_zero fun hij ↦ hxt ?_
    exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t _).mp ⟨j, hij.symm⟩

private lemma innerProductForm_self (u : ⋀[ℂ]^n E) {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : OrthonormalBasis ι ℂ E) :
    innerProductForm u u = ∑ s, (‖(b.toBasis.exteriorPower n).repr u s‖ ^ 2 : ℝ) := by
  conv_lhs => rw [← (b.toBasis.exteriorPower n).sum_repr u]
  simp [innerProductForm_ιMulti_family_of_orthonormal b.orthonormal, Complex.conj_mul']

variable [FiniteDimensional ℂ E]

/-- The inner product on `⋀[ℂ]^n E` as an `InnerProductSpace.Core`. Use the instance
`exteriorPower.instInnerProductSpaceComplex` instead. -/
@[no_expose, instance_reducible]
def innerProductSpaceCoreComplex : InnerProductSpace.Core ℂ (⋀[ℂ]^n E) where
  inner u v := innerProductForm v u
  conj_inner_symm u v := innerProductForm_symm u v
  add_left := by simp
  smul_left := by simp
  re_inner_nonneg u := by
    rw [innerProductForm_self u (stdOrthonormalBasis ℂ E)]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  definite u h := by
    rw [innerProductForm_self u (stdOrthonormalBasis ℂ E), Complex.ofReal_eq_zero,
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h
    apply ((stdOrthonormalBasis ℂ E).toBasis.exteriorPower n).ext_elem
    simpa using h

/-- The norm on `⋀[ℂ]^n E` of the inner product given by Gram determinants. -/
instance instNormedAddCommGroupComplex : NormedAddCommGroup (⋀[ℂ]^n E) :=
  innerProductSpaceCoreComplex.toNormedAddCommGroup

/-- A shortcut instance. Without it, inference first tries `Submodule.seminormedAddCommGroup` and is
slow to see that the exterior algebra has no norm. -/
instance instSeminormedAddCommGroupComplex : SeminormedAddCommGroup (⋀[ℂ]^n E) :=
  instNormedAddCommGroupComplex.toSeminormedAddCommGroup

/-- The inner product on the exterior power `⋀[ℂ]^n E` of a finite-dimensional complex inner product
space, with `⟪x 0 ∧ ⋯ ∧ x (n - 1), y 0 ∧ ⋯ ∧ y (n - 1)⟫ = det (⟪x i, y j⟫)`, see
`exteriorPower.inner_ιMulti_ιMulti_complex`. `db: exterior-inner` -/
instance instInnerProductSpaceComplex : InnerProductSpace ℂ (⋀[ℂ]^n E) :=
  InnerProductSpace.ofCore innerProductSpaceCoreComplex.toCore

/-- Exterior powers of finite-dimensional spaces are finite-dimensional, hence complete. -/
instance instCompleteSpaceComplex : CompleteSpace (⋀[ℂ]^n E) :=
  FiniteDimensional.completeSpace ℂ _

/-! The instances above extend the structures that `⋀[ℂ]^n E` has as a submodule, and the shortcut
agrees with them. -/

example : (instNormedAddCommGroupComplex : NormedAddCommGroup (⋀[ℂ]^n E)).toAddCommGroup =
    (⋀[ℂ]^n E).addCommGroup := by
  with_reducible_and_instances rfl

example : (instInnerProductSpaceComplex : InnerProductSpace ℂ (⋀[ℂ]^n E)).toModule =
    (⋀[ℂ]^n E).module := by
  with_reducible_and_instances rfl

example : (instNormedAddCommGroupComplex : NormedAddCommGroup (⋀[ℂ]^n E)).toSeminormedAddCommGroup =
    instSeminormedAddCommGroupComplex := by
  with_reducible_and_instances rfl

example :
    letI : PreInnerProductSpace.Core ℂ (⋀[ℂ]^n E) := innerProductSpaceCoreComplex.toCore
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ) (F := ⋀[ℂ]^n E) =
      instSeminormedAddCommGroupComplex := rfl

example : (inferInstance : Norm (⋀[ℂ]^n E)) =
    (instSeminormedAddCommGroupComplex (E := E) (n := n)).toNorm := rfl

example : (inferInstance : UniformSpace (⋀[ℂ]^n E)) =
    (instSeminormedAddCommGroupComplex (E := E) (n := n)).toPseudoMetricSpace.toUniformSpace := rfl

example : (inferInstance : TopologicalSpace (⋀[ℂ]^n E)) =
    @UniformSpace.toTopologicalSpace (⋀[ℂ]^n E)
      instSeminormedAddCommGroupComplex.toPseudoMetricSpace.toUniformSpace := rfl

/-- The inner product of two products is the determinant of the matrix of inner products.
`module: exterior-inner.inner_wedge` -/
@[simp]
theorem inner_ιMulti_ιMulti_complex (x y : Fin n → E) :
    ⟪ιMulti ℂ n x, ιMulti ℂ n y⟫_ℂ = (of fun i j ↦ ⟪x i, y j⟫_ℂ).det :=
  innerProductForm_ιMulti_ιMulti x y

/-- The inner product of a product with itself is the Gram determinant. -/
theorem inner_ιMulti_self_complex (x : Fin n → E) :
    ⟪ιMulti ℂ n x, ιMulti ℂ n x⟫_ℂ = (gram ℂ x).det :=
  inner_ιMulti_ιMulti_complex x x

/-- The inner product on `⋀[ℂ]^n E` is the only sesquilinear form that is given by determinants of
inner products on products. `module: exterior-inner.inner_wedge` -/
theorem eq_innerₛₗ_of_ιMulti {B : ⋀[ℂ]^n E →ₗ⋆[ℂ] ⋀[ℂ]^n E →ₗ[ℂ] ℂ}
    (hB : ∀ x y : Fin n → E, B (ιMulti ℂ n x) (ιMulti ℂ n y) = (of fun i j ↦ ⟪x i, y j⟫_ℂ).det) :
    B = innerₛₗ ℂ :=
  semilinearMap_ext fun x ↦ semilinearMap_ext fun y ↦ by
    rw [hB, innerₛₗ_apply_apply, inner_ιMulti_ιMulti_complex]

/-- In degree `0` the inner product is the one of `ℂ`. -/
theorem inner_eq_zeroEquiv (u v : ⋀[ℂ]^0 E) :
    ⟪u, v⟫_ℂ = ⟪zeroEquiv ℂ E u, zeroEquiv ℂ E v⟫_ℂ := by
  let B : ⋀[ℂ]^0 E →ₗ⋆[ℂ] ⋀[ℂ]^0 E →ₗ[ℂ] ℂ :=
    ((innerₛₗ ℂ).comp (zeroEquiv ℂ E).toLinearMap).compl₂ (zeroEquiv ℂ E).toLinearMap
  have hB : B = innerₛₗ ℂ := eq_innerₛₗ_of_ιMulti fun x y ↦ by simp [B]
  exact congr($hB u v).symm

end exteriorPower

section Orthonormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The `n`-fold products of the members of an orthonormal family, each listed in increasing order,
are orthonormal. -/
theorem Orthonormal.ιMulti_family_complex {ι : Type*} [LinearOrder ι] {v : ι → E}
    (hv : Orthonormal ℂ v) (n : ℕ) : Orthonormal ℂ (exteriorPower.ιMulti_family ℂ n v) :=
  orthonormal_iff_ite.mpr (exteriorPower.innerProductForm_ιMulti_family_of_orthonormal hv)

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- An orthonormal basis of a finite-dimensional complex inner product space `E` induces an
orthonormal basis of `⋀[ℂ]^n E`, indexed by the `n`-element subsets of the index type.
`module: exterior-inner.onb` -/
def OrthonormalBasis.exteriorPowerComplex (b : OrthonormalBasis I ℂ E) (n : ℕ) :
    OrthonormalBasis (Set.powersetCard I n) ℂ (⋀[ℂ]^n E) :=
  (b.toBasis.exteriorPower n).toOrthonormalBasis <| by
    rw [exteriorPower.coe_basis, b.coe_toBasis]
    exact b.orthonormal.ιMulti_family_complex n

/-- The basis underlying `OrthonormalBasis.exteriorPowerComplex` is `Module.Basis.exteriorPower`. -/
@[simp]
theorem OrthonormalBasis.toBasis_exteriorPowerComplex (b : OrthonormalBasis I ℂ E) (n : ℕ) :
    (b.exteriorPowerComplex n).toBasis = b.toBasis.exteriorPower n :=
  (b.toBasis.exteriorPower n).toBasis_toOrthonormalBasis _

/-- The members of `OrthonormalBasis.exteriorPowerComplex` are the products of basis vectors. -/
@[simp]
theorem OrthonormalBasis.coe_exteriorPowerComplex (b : OrthonormalBasis I ℂ E) (n : ℕ) :
    ⇑(b.exteriorPowerComplex n) = exteriorPower.ιMulti_family ℂ n b := by
  rw [← OrthonormalBasis.coe_toBasis, toBasis_exteriorPowerComplex, exteriorPower.coe_basis,
    b.coe_toBasis]

end Orthonormal
