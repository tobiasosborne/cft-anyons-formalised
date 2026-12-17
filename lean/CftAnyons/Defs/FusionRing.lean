/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Tactic.Zify

/-!
# Fusion rings

A fusion ring is a ring with a finite `ℤ`-basis that contains the unit, has nonnegative structure
constants and carries a compatible duality (EGNO, Definitions 3.1.3 and 3.1.7). The based structure
is explicit data on a ring `R`, not a class. No category theory is used.

## Main definitions

* `CftAnyons.FusionRing ι R`: a fusion ring structure on `R` with label set `ι`.
* `CftAnyons.FusionRing.N`: the fusion multiplicities.
* `CftAnyons.FusionRing.dualMap`: the `ℤ`-linear extension of the duality of labels.
* `CftAnyons.FusionRing.IsFPDim`: a ring homomorphism to `ℝ` is a Frobenius–Perron dimension.
* `CftAnyons.FusionRing.IsNonneg`, `CftAnyons.FusionRing.FullSupport`, `CftAnyons.FusionRing.supp`:
  nonnegative elements, elements of full support, and the support of an element.
* `CftAnyons.FusionRing.IsFusionSubset`, `CftAnyons.FusionRing.Generates`: label sets closed under
  fusion, and sets of labels that generate.

## Main results

* `CftAnyons.FusionRing.basis_mul_basis`: `b i * b j = ∑ k, N i j k • b k`.
* `CftAnyons.FusionRing.sum_N_mul_N`: associativity in terms of multiplicities.
* `CftAnyons.FusionRing.exists_ringHom`: ring homomorphisms are given by their values on the basis.
-/

@[expose] public section

namespace CftAnyons

/-- A fusion ring structure on a ring `R` with finite label set `ι`: a `ℤ`-basis that contains the
unit, with nonnegative structure constants, and an involution `dual` of the labels such that the
unit occurs in `basis i * basis j` exactly when `j = dual i`, then once, and such that
`basis i ↦ basis (dual i)` reverses products. `db: fusion-ring` -/
structure FusionRing (ι : Type*) [Fintype ι] [DecidableEq ι] (R : Type*) [Ring R] where
  /-- The basis of simple classes. -/
  basis : Module.Basis ι ℤ R
  /-- The label of the unit. -/
  unit : ι
  basis_unit : basis unit = 1
  /-- The duality of labels. -/
  dual : ι → ι
  dual_dual : ∀ i, dual (dual i) = i
  repr_nonneg : ∀ i j k, 0 ≤ basis.repr (basis i * basis j) k
  repr_unit : ∀ i j, basis.repr (basis i * basis j) unit = if j = dual i then 1 else 0
  repr_dual : ∀ i j k, basis.repr (basis i * basis j) k =
    basis.repr (basis (dual j) * basis (dual i)) (dual k)

namespace FusionRing

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [Ring R] (F : FusionRing ι R)

attribute [simp] basis_unit dual_dual

/-- The duality of labels is an involution. `db: fusion-ring` -/
theorem dual_involutive : Function.Involutive F.dual := F.dual_dual

section Multiplicity

/-- The fusion multiplicity: the coefficient of `F.basis k` in `F.basis i * F.basis j`, as a natural
number. `db: fusion-coefficient` -/
noncomputable def N (i j k : ι) : ℕ := (F.basis.repr (F.basis i * F.basis j) k).toNat

/-- The fusion multiplicity, cast to `ℤ`, is the coefficient. `db: fusion-coefficient` -/
theorem cast_N (i j k : ι) : (F.N i j k : ℤ) = F.basis.repr (F.basis i * F.basis j) k :=
  Int.toNat_of_nonneg (F.repr_nonneg i j k)

/-- The coefficients of a product of two basis elements. Use this explicitly to avoid a simp
loop with `cast_N`. `db: fusion-coefficient` -/
theorem repr_basis_mul_basis (i j k : ι) : F.basis.repr (F.basis i * F.basis j) k = F.N i j k :=
  (F.cast_N i j k).symm

/-- The product of two basis elements in terms of the fusion multiplicities.
`db: fusion-coefficient` -/
theorem basis_mul_basis (i j : ι) : F.basis i * F.basis j = ∑ k, F.N i j k • F.basis k := by
  conv_lhs => rw [← F.basis.sum_repr (F.basis i * F.basis j)]
  simp [repr_basis_mul_basis]

/-- Multiplicities determined by an expansion of the product. `db: fusion-coefficient` -/
theorem N_eq_of_basis_mul_basis {i j : ι} {c : ι → ℕ}
    (h : F.basis i * F.basis j = ∑ k, c k • F.basis k) (k : ι) : F.N i j k = c k := by
  have := F.cast_N i j k
  rw [h] at this
  simpa [Finsupp.single_apply, -nsmul_eq_mul] using this

/-- Fusion with the unit on the left. `db: fusion-coefficient` -/
theorem N_unit_left (j k : ι) : F.N F.unit j k = if j = k then 1 else 0 := by
  zify
  simp [cast_N, Finsupp.single_apply]

/-- Fusion with the unit on the right. `db: fusion-coefficient` -/
theorem N_unit_right (i k : ι) : F.N i F.unit k = if i = k then 1 else 0 := by
  zify
  simp [cast_N, Finsupp.single_apply]

/-- The unit occurs in `i * j` exactly when `j` is dual to `i`. `db: fusion-coefficient` -/
theorem N_unit (i j : ι) : F.N i j F.unit = if j = F.dual i then 1 else 0 := by
  zify
  rw [cast_N, F.repr_unit]

/-- Duality reverses fusion. `db: fusion-coefficient` -/
theorem N_dual (i j k : ι) : F.N (F.dual j) (F.dual i) (F.dual k) = F.N i j k := by
  zify
  rw [cast_N, cast_N, ← F.repr_dual]

/-- Associativity in terms of fusion multiplicities. `db: fusion-coefficient` -/
theorem sum_N_mul_N (i j k l : ι) :
    ∑ w, F.N i j w * F.N w k l = ∑ w, F.N j k w * F.N i w l := by
  have h := congrArg (F.basis.repr · l) (mul_assoc (F.basis i) (F.basis j) (F.basis k))
  rw [F.basis_mul_basis i j, F.basis_mul_basis j k] at h
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_nsmul,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, repr_basis_mul_basis] at h
  simp only [nsmul_eq_mul] at h
  exact_mod_cast h

/-- The coefficients of a product in terms of those of the factors. `db: fusion-coefficient` -/
theorem repr_mul (X Y : R) (k : ι) : F.basis.repr (X * Y) k =
    ∑ i, ∑ j, F.basis.repr X i * F.basis.repr Y j * F.N i j k := by
  conv_lhs => rw [← F.basis.sum_repr X, ← F.basis.sum_repr Y, Finset.sum_mul_sum]
  simp [repr_basis_mul_basis, mul_left_comm, mul_assoc, -Module.Basis.sum_repr, -zsmul_eq_mul]

/-- The ring is commutative as soon as the multiplicities are symmetric. `db: fusion-coefficient` -/
theorem mul_comm_of_N_comm (h : ∀ i j k, F.N i j k = F.N j i k) (X Y : R) : X * Y = Y * X := by
  have key : LinearMap.mul ℤ R = (LinearMap.mul ℤ R).flip :=
    F.basis.ext fun i ↦ F.basis.ext fun j ↦ by simp [basis_mul_basis, h i j]
  exact LinearMap.congr_fun₂ key X Y

end Multiplicity

section RingHom

variable {S : Type*} [Ring S]

/-- A function on the labels that sends the unit to `1` and respects the fusion rules extends to a
ring homomorphism. `db: fusion-ring` -/
theorem exists_ringHom (f : ι → S) (h_one : f F.unit = 1)
    (h_mul : ∀ i j, f i * f j = ∑ k, F.N i j k • f k) :
    ∃ d : R →+* S, ∀ i, d (F.basis i) = f i := by
  let g : R →ₗ[ℤ] S := F.basis.constr ℤ f
  have hg (i : ι) : g (F.basis i) = f i := F.basis.constr_basis ℤ f i
  have key : (LinearMap.mul ℤ R).compr₂ g = (LinearMap.mul ℤ S).compl₁₂ g g :=
    F.basis.ext fun i ↦ F.basis.ext fun j ↦ by
      simp [hg, h_mul, basis_mul_basis, -nsmul_eq_mul]
  exact ⟨{ g with
    map_one' := by simpa [h_one] using hg F.unit
    map_mul' := LinearMap.congr_fun₂ key
    map_zero' := map_zero g }, hg⟩

/-- Two ring homomorphisms out of a fusion ring that agree on the basis are equal.
`db: fusion-ring` -/
theorem ringHom_ext {d d' : R →+* S} (h : ∀ i, d (F.basis i) = d' (F.basis i)) : d = d' :=
  RingHom.toIntAlgHom_injective <| AlgHom.toLinearMap_injective <| F.basis.ext h

end RingHom

section Dual

/-- The `ℤ`-linear map with `F.basis i ↦ F.basis (F.dual i)`. `db: fusion-dual-map` -/
noncomputable def dualMap : R →ₗ[ℤ] R := F.basis.constr ℤ fun i ↦ F.basis (F.dual i)

/-- The dual map on the basis. `db: fusion-dual-map` -/
@[simp]
theorem dualMap_basis (i : ι) : F.dualMap (F.basis i) = F.basis (F.dual i) :=
  F.basis.constr_basis ℤ _ i

end Dual

section Dimension

/-- A ring homomorphism to `ℝ` is a Frobenius–Perron dimension when it is positive on the basis.
`db: fp-dimension` -/
def IsFPDim (d : R →+* ℝ) : Prop := ∀ i, 0 < d (F.basis i)

end Dimension

section Support

variable {F} {X : R}

/-- An element with nonnegative coefficients. `db: nonnegative-element` -/
def IsNonneg (F : FusionRing ι R) (X : R) : Prop := ∀ i, 0 ≤ F.basis.repr X i

/-- An element in which every label occurs. `db: full-support` -/
def FullSupport (F : FusionRing ι R) (X : R) : Prop := ∀ i, 1 ≤ F.basis.repr X i

/-- The set of labels with a nonzero coefficient. `db: fusion-support` -/
noncomputable def supp (F : FusionRing ι R) (X : R) : Finset ι := (F.basis.repr X).support

/-- Membership in the support. `db: fusion-support` -/
@[simp]
theorem mem_supp {i : ι} : i ∈ F.supp X ↔ F.basis.repr X i ≠ 0 := Finsupp.mem_support_iff

/-- Membership in the support of a product of two basis elements. `db: fusion-support` -/
theorem mem_supp_basis_mul_basis {i j k : ι} :
    k ∈ F.supp (F.basis i * F.basis j) ↔ F.N i j k ≠ 0 := by
  simp [repr_basis_mul_basis]

/-- The support of a basis element. `db: fusion-support` -/
@[simp]
theorem supp_basis (i : ι) : F.supp (F.basis i) = {i} := by
  simp [supp]

/-- Basis elements are nonnegative. `db: nonnegative-element` -/
theorem isNonneg_basis (i : ι) : F.IsNonneg (F.basis i) := fun k ↦ by
  rw [F.basis.repr_self_apply]; split_ifs <;> simp

/-- Sums of nonnegative elements are nonnegative. `db: nonnegative-element` -/
theorem IsNonneg.add {Y : R} (hX : F.IsNonneg X) (hY : F.IsNonneg Y) : F.IsNonneg (X + Y) :=
  fun i ↦ by simpa using add_nonneg (hX i) (hY i)

/-- Products of nonnegative elements are nonnegative. `db: nonnegative-element` -/
theorem IsNonneg.mul {Y : R} (hX : F.IsNonneg X) (hY : F.IsNonneg Y) : F.IsNonneg (X * Y) :=
  fun k ↦ by
    rw [F.repr_mul]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (hX i) (hY j)) (Int.natCast_nonneg _)

/-- An element of full support is nonnegative. `db: full-support` -/
theorem FullSupport.isNonneg (hX : F.FullSupport X) : F.IsNonneg X :=
  fun i ↦ zero_le_one.trans (hX i)

/-- The support of an element of full support is everything. `db: full-support` -/
theorem FullSupport.supp_eq_univ (hX : F.FullSupport X) : F.supp X = Finset.univ :=
  Finset.eq_univ_iff_forall.2 fun i ↦ mem_supp.2 (zero_lt_one.trans_le (hX i)).ne'

/-- A nonnegative element whose support is everything has full support. `db: full-support` -/
theorem IsNonneg.fullSupport_iff (hX : F.IsNonneg X) :
    F.FullSupport X ↔ F.supp X = Finset.univ :=
  ⟨FullSupport.supp_eq_univ, fun h i ↦
    Int.add_one_le_of_lt ((hX i).lt_of_ne' (mem_supp.1 (h ▸ Finset.mem_univ i)))⟩

end Support

section Subset

/-- A set of labels that contains the unit and is closed under duality and fusion.
`db: fusion-subset` -/
def IsFusionSubset (S : Finset ι) : Prop :=
  F.unit ∈ S ∧ (∀ i ∈ S, F.dual i ∈ S) ∧ ∀ i ∈ S, ∀ j ∈ S, F.supp (F.basis i * F.basis j) ⊆ S

/-- A set of labels generates when every fusion subset that contains it is everything.
`db: generating-set` -/
def Generates (A : Finset ι) : Prop := ∀ S, F.IsFusionSubset S → A ⊆ S → S = Finset.univ

variable {F}

/-- Fusion subsets in terms of multiplicities. `db: fusion-subset` -/
theorem isFusionSubset_iff {S : Finset ι} : F.IsFusionSubset S ↔
    F.unit ∈ S ∧ (∀ i ∈ S, F.dual i ∈ S) ∧ ∀ i ∈ S, ∀ j ∈ S, ∀ k, F.N i j k ≠ 0 → k ∈ S := by
  simp only [IsFusionSubset, Finset.subset_iff, mem_supp_basis_mul_basis]

/-- The set of all labels is a fusion subset. `db: fusion-subset` -/
theorem isFusionSubset_univ : F.IsFusionSubset Finset.univ := by
  simp [IsFusionSubset]

end Subset

end FusionRing

end CftAnyons
