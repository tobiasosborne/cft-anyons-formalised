/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Matrices of exterior powers of linear maps, and minors

Let `R` be a commutative ring. A minor of a matrix `S : Matrix K I R` is written
`(S.submatrix (ofFinEmbEquiv.symm T) (ofFinEmbEquiv.symm J)).det`, where `T : powersetCard K p` and
`J : powersetCard I p` are the sets of rows and columns and `Set.powersetCard.ofFinEmbEquiv.symm`
lists such a set in increasing order.

## Main results

* `exteriorPower.toMatrix_map`: the matrix of `exteriorPower.map p S` in the bases induced by bases
  of the two modules is the matrix of `p × p` minors of the matrix of `S`.
* `Matrix.det_one_submatrix_powersetCard`: the minors of the identity matrix.
* `Matrix.det_mul_submatrix_powersetCard`: the Cauchy–Binet formula.
* `Matrix.det_submatrix_fromBlocks_powersetCard`: the minors of a block diagonal matrix.

## Implementation notes

Functoriality of exterior powers is `exteriorPower.map_comp` and `exteriorPower.map_id` in Mathlib.
The Cauchy–Binet formula is deduced from it.
-/

@[expose] public section

open Set Set.powersetCard

variable {R : Type*} [CommRing R] {p : ℕ}

namespace exteriorPower

variable {I K M N : Type*} [LinearOrder I] [LinearOrder K]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The coordinates of a product `y 0 ∧ ⋯ ∧ y (p - 1)` in the basis of the exterior power induced by
a basis `c` are the minors of the matrix of coordinates of `y`. -/
theorem basis_repr_ιMulti (c : Module.Basis K R N) (y : Fin p → N) (T : powersetCard K p) :
    (c.exteriorPower p).repr (ιMulti R p y) T =
      (Matrix.of fun i j ↦ c.repr (y j) (ofFinEmbEquiv.symm T i)).det := by
  rw [basis_repr_apply, ιMultiDual_apply_ιMulti, ← Matrix.det_transpose]
  rfl

variable [Fintype I] [Finite K]

/-- The coordinates of `exteriorPower.map p S` applied to a basis vector are minors of the matrix
of `S`. See `exteriorPower.toMatrix_map` for the matrix form. -/
theorem basis_repr_map_ιMulti_family (b : Module.Basis I R M) (c : Module.Basis K R N)
    (S : M →ₗ[R] N) (T : powersetCard K p) (J : powersetCard I p) :
    (c.exteriorPower p).repr (map p S (ιMulti_family R p b J)) T =
      ((LinearMap.toMatrix b c S).submatrix (ofFinEmbEquiv.symm T) (ofFinEmbEquiv.symm J)).det := by
  rw [ιMulti_family, map_apply_ιMulti, basis_repr_ιMulti]
  congr 1
  ext i j
  simp [LinearMap.toMatrix_apply]

/-- The matrix of `exteriorPower.map p S` in the bases induced by `b` and `c` is the matrix of
`p × p` minors of the matrix of `S` in the bases `b` and `c`. `module: fock-minors.minor` -/
theorem toMatrix_map (b : Module.Basis I R M) (c : Module.Basis K R N) (S : M →ₗ[R] N)
    (T : powersetCard K p) (J : powersetCard I p) :
    LinearMap.toMatrix (b.exteriorPower p) (c.exteriorPower p) (map p S) T J =
      ((LinearMap.toMatrix b c S).submatrix (ofFinEmbEquiv.symm T) (ofFinEmbEquiv.symm J)).det := by
  rw [LinearMap.toMatrix_apply, basis_apply, basis_repr_map_ιMulti_family]

/-- `exteriorPower.map p` of the linear map of a matrix `S` has the minors of `S` as its matrix. -/
theorem toMatrix_map_toLin (b : Module.Basis I R M) (c : Module.Basis K R N) (S : Matrix K I R)
    (T : powersetCard K p) (J : powersetCard I p) :
    LinearMap.toMatrix (b.exteriorPower p) (c.exteriorPower p) (map p (Matrix.toLin b c S)) T J =
      (S.submatrix (ofFinEmbEquiv.symm T) (ofFinEmbEquiv.symm J)).det := by
  rw [toMatrix_map, LinearMap.toMatrix_toLin]

/-- The expansion of `exteriorPower.map p S` on a basis vector, with minors as coefficients. -/
theorem map_ιMulti_family_eq_sum [Fintype K] (b : Module.Basis I R M) (c : Module.Basis K R N)
    (S : M →ₗ[R] N) (J : powersetCard I p) :
    map p S (ιMulti_family R p b J) = ∑ T : powersetCard K p,
      ((LinearMap.toMatrix b c S).submatrix (ofFinEmbEquiv.symm T) (ofFinEmbEquiv.symm J)).det •
        ιMulti_family R p c T := by
  rw [← (c.exteriorPower p).sum_repr (map p S (ιMulti_family R p b J))]
  simp only [basis_repr_map_ιMulti_family, basis_apply]

end exteriorPower

namespace Matrix

section Minors

variable {I K L : Type*} [LinearOrder I] [LinearOrder K] [LinearOrder L]

/-- A minor of the identity matrix is `1` if the sets of rows and columns agree, and `0`
otherwise. `module: fock-minors.minor_one` -/
theorem det_one_submatrix_powersetCard (T J : powersetCard I p) :
    ((1 : Matrix I I R).submatrix (ofFinEmbEquiv.symm T) (ofFinEmbEquiv.symm J)).det =
      if T = J then 1 else 0 := by
  split_ifs with h
  · rw [h, submatrix_one _ (ofFinEmbEquiv.symm J).injective, det_one]
  · obtain ⟨i, hT, hJ⟩ := (exists_mem_notMem_iff_ne T J).mp h
    obtain ⟨r, rfl⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem T i).mpr hT
    refine det_eq_zero_of_row_eq_zero r fun s ↦ one_apply_ne fun hrs ↦ hJ ?_
    exact (mem_range_ofFinEmbEquiv_symm_iff_mem J _).mp ⟨s, hrs.symm⟩

/-- The **Cauchy–Binet formula**: a minor of a product is the sum over all intermediate index sets
of the products of minors. `module: fock-minors.cauchy_binet` -/
theorem det_mul_submatrix_powersetCard [Finite I] [Fintype K] [Finite L]
    (A : Matrix L K R) (B : Matrix K I R) (U : powersetCard L p) (J : powersetCard I p) :
    ((A * B).submatrix (ofFinEmbEquiv.symm U) (ofFinEmbEquiv.symm J)).det =
      ∑ T : powersetCard K p, (A.submatrix (ofFinEmbEquiv.symm U) (ofFinEmbEquiv.symm T)).det *
        (B.submatrix (ofFinEmbEquiv.symm T) (ofFinEmbEquiv.symm J)).det := by
  have := Fintype.ofFinite I
  have := Fintype.ofFinite L
  have g := Pi.basisFun R I
  have h := Pi.basisFun R K
  have q := Pi.basisFun R L
  rw [← exteriorPower.toMatrix_map_toLin g q, toLin_mul g h q, exteriorPower.map_comp]
  refine (congr_fun₂ (LinearMap.toMatrix_comp _ (h.exteriorPower p) _ _ _) U J).trans
    (Matrix.mul_apply.trans ?_)
  simp only [exteriorPower.toMatrix_map_toLin]

end Minors

/-- A square matrix that vanishes on `A × Cᶜ` with `#C < #A` has determinant zero. -/
theorem det_eq_zero_of_card_lt {n : Type*} [Fintype n] [DecidableEq n] {X : Matrix n n R}
    {A C : Finset n} (hAC : C.card < A.card) (hX : ∀ a ∈ A, ∀ s ∉ C, X a s = 0) : X.det = 0 := by
  rw [← det_transpose, det_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  obtain ⟨a, ha, hσ⟩ : ∃ a ∈ A, σ a ∉ C := by
    by_contra! h
    exact hAC.not_ge (Finset.card_le_card_of_injOn σ h σ.injective.injOn)
  rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simpa using hX a ha _ hσ), smul_zero]

section Blocks

variable {M₁ M₂ N₁ N₂ m m' q q' : ℕ}

/-- A subset of `Fin (M₁ + M₂)` is put together from its parts in the two blocks. -/
theorem _root_.Set.powersetCard.eq_map_disjSum (T : powersetCard (Fin (M₁ + M₂)) p) :
    (T : Finset _) = ((T.1.preimage (Fin.castAdd M₂) (Fin.castAdd_injective M₁ M₂).injOn).disjSum
      (T.1.preimage (Fin.natAdd M₁) (Fin.natAdd_injective M₂ M₁).injOn)).map
        finSumFinEquiv.toEmbedding := by
  ext i
  cases i using Fin.addCases <;> simp [Finset.mem_disjSum]

/-- The sizes of the parts of a `p`-element subset of `Fin (M₁ + M₂)` in the two blocks add up
to `p`. -/
theorem _root_.Set.powersetCard.card_preimage_castAdd_add (T : powersetCard (Fin (M₁ + M₂)) p) :
    (T.1.preimage (Fin.castAdd M₂) (Fin.castAdd_injective M₁ M₂).injOn).card +
      (T.1.preimage (Fin.natAdd M₁) (Fin.natAdd_injective M₂ M₁).injOn).card = p := by
  simpa using congr(Finset.card $(eq_map_disjSum T)).symm

/-- The increasing listing of a subset of `Fin (M₁ + M₂)` lists the part in the first block and
then the part in the second block. -/
private theorem ofFinEmbEquiv_symm_finSumFinEquiv {T₁ : powersetCard (Fin M₁) m}
    {T₂ : powersetCard (Fin M₂) q} {T : powersetCard (Fin (M₁ + M₂)) p} (hp : m + q = p)
    (hT : (T : Finset _) = (T₁.1.disjSum T₂.1).map finSumFinEquiv.toEmbedding) (x : Fin m ⊕ Fin q) :
    ofFinEmbEquiv.symm T (finCongr hp (finSumFinEquiv x)) =
      finSumFinEquiv (Sum.map (ofFinEmbEquiv.symm T₁) (ofFinEmbEquiv.symm T₂) x) := by
  subst hp
  suffices h : finSumFinEquiv ∘ Sum.map (ofFinEmbEquiv.symm T₁) (ofFinEmbEquiv.symm T₂) ∘
      finSumFinEquiv.symm = ofFinEmbEquiv.symm T by simp [← h]
  refine Finset.orderEmbOfFin_unique T.2 (fun i ↦ ?_) fun i j hij ↦ ?_
  · rw [hT]
    cases i using Fin.addCases <;>
      simp [ofFinEmbEquiv_symm_apply, Finset.mem_disjSum, -Finset.mem_val,
        Finset.orderEmbOfFin_mem _ (T₁.2), Finset.orderEmbOfFin_mem _ (T₂.2)]
  · cases i using Fin.addCases <;> cases j using Fin.addCases
    · simpa using (Fin.strictMono_castAdd M₂).lt_iff_lt.mpr
        ((ofFinEmbEquiv.symm T₁).lt_iff_lt.mpr ((Fin.strictMono_castAdd q).lt_iff_lt.mp hij))
    · exact Fin.lt_def.mpr (by simp; omega)
    · exact absurd (Fin.lt_def.mp hij) (by simp; omega)
    · simpa using hij

/-- The minors of a block diagonal matrix with blocks in order factor, if the sets of rows and
columns meet the blocks in equal numbers. No sign occurs. -/
theorem det_submatrix_fromBlocks_of_eq_disjSum (S₁ : Matrix (Fin M₁) (Fin N₁) R)
    (S₂ : Matrix (Fin M₂) (Fin N₂) R) {T₁ : powersetCard (Fin M₁) m} {T₂ : powersetCard (Fin M₂) q}
    {J₁ : powersetCard (Fin N₁) m} {J₂ : powersetCard (Fin N₂) q}
    {T : powersetCard (Fin (M₁ + M₂)) p} {J : powersetCard (Fin (N₁ + N₂)) p}
    (hT : (T : Finset _) = (T₁.1.disjSum T₂.1).map finSumFinEquiv.toEmbedding)
    (hJ : (J : Finset _) = (J₁.1.disjSum J₂.1).map finSumFinEquiv.toEmbedding) :
    ((reindex finSumFinEquiv finSumFinEquiv (fromBlocks S₁ 0 0 S₂)).submatrix
        (ofFinEmbEquiv.symm T) (ofFinEmbEquiv.symm J)).det =
      (S₁.submatrix (ofFinEmbEquiv.symm T₁) (ofFinEmbEquiv.symm J₁)).det *
        (S₂.submatrix (ofFinEmbEquiv.symm T₂) (ofFinEmbEquiv.symm J₂)).det := by
  have hp : m + q = p := by simpa using congr(Finset.card $hT).symm
  rw [← det_submatrix_equiv_self (finSumFinEquiv.trans (finCongr hp)), ← det_fromBlocks_zero₂₁ _ 0]
  congr 1
  ext i j
  simp only [submatrix_apply, Equiv.trans_apply, ofFinEmbEquiv_symm_finSumFinEquiv hp hT,
    ofFinEmbEquiv_symm_finSumFinEquiv hp hJ, reindex_apply, Equiv.symm_apply_apply]
  cases i <;> cases j <;> simp

/-- The minors of a block diagonal matrix vanish, if the sets of rows and columns meet the blocks in
different numbers. -/
theorem det_submatrix_fromBlocks_of_ne (S₁ : Matrix (Fin M₁) (Fin N₁) R)
    (S₂ : Matrix (Fin M₂) (Fin N₂) R) {T₁ : powersetCard (Fin M₁) m} {T₂ : powersetCard (Fin M₂) q}
    {J₁ : powersetCard (Fin N₁) m'} {J₂ : powersetCard (Fin N₂) q'}
    {T : powersetCard (Fin (M₁ + M₂)) p} {J : powersetCard (Fin (N₁ + N₂)) p}
    (hT : (T : Finset _) = (T₁.1.disjSum T₂.1).map finSumFinEquiv.toEmbedding)
    (hJ : (J : Finset _) = (J₁.1.disjSum J₂.1).map finSumFinEquiv.toEmbedding) (hm : m ≠ m') :
    ((reindex finSumFinEquiv finSumFinEquiv (fromBlocks S₁ 0 0 S₂)).submatrix
        (ofFinEmbEquiv.symm T) (ofFinEmbEquiv.symm J)).det = 0 := by
  have hp : m + q = p := by simpa using congr(Finset.card $hT).symm
  have hp' : m' + q' = p := by simpa using congr(Finset.card $hJ).symm
  let e : Fin m ⊕ Fin q ≃ Fin p := finSumFinEquiv.trans (finCongr hp)
  let e' : Fin m' ⊕ Fin q' ≃ Fin p := finSumFinEquiv.trans (finCongr hp')
  have key (x y) : ((reindex finSumFinEquiv finSumFinEquiv (fromBlocks S₁ 0 0 S₂)).submatrix
      (ofFinEmbEquiv.symm T) (ofFinEmbEquiv.symm J)) (e x) (e' y) = fromBlocks S₁ 0 0 S₂
        (Sum.map (ofFinEmbEquiv.symm T₁) (ofFinEmbEquiv.symm T₂) x)
        (Sum.map (ofFinEmbEquiv.symm J₁) (ofFinEmbEquiv.symm J₂) y) := by
    simp only [submatrix_apply, e, e', Equiv.trans_apply, ofFinEmbEquiv_symm_finSumFinEquiv hp hT,
      ofFinEmbEquiv_symm_finSumFinEquiv hp' hJ, reindex_apply, Equiv.symm_apply_apply]
  obtain h | h := hm.lt_or_gt
  · refine det_eq_zero_of_card_lt (A := Finset.univ.map (.trans .inr e.toEmbedding))
      (C := Finset.univ.map (.trans .inr e'.toEmbedding)) (by simp; omega) fun a ha s hs ↦ ?_
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨s, rfl⟩ := e'.surjective s
    rw [key]
    cases a <;> cases s <;> simp_all
  · refine det_eq_zero_of_card_lt (A := Finset.univ.map (.trans .inl e.toEmbedding))
      (C := Finset.univ.map (.trans .inl e'.toEmbedding)) (by simpa) fun a ha s hs ↦ ?_
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨s, rfl⟩ := e'.surjective s
    rw [key]
    cases a <;> cases s <;> simp_all

/-- The minors of a block diagonal matrix with the blocks in order. The set `T` of rows is split
into its parts `T₁` and `T₂` in the two blocks, and the set `J` of columns likewise. The minor is
the product of the minors of the blocks if `T₁` and `J₁` have the same size, and `0` otherwise.
`module: fock-minors.minor_block` -/
theorem det_submatrix_fromBlocks_powersetCard (S₁ : Matrix (Fin M₁) (Fin N₁) R)
    (S₂ : Matrix (Fin M₂) (Fin N₂) R) (T : powersetCard (Fin (M₁ + M₂)) p)
    (J : powersetCard (Fin (N₁ + N₂)) p) :
    let T₁ := T.1.preimage (Fin.castAdd M₂) (Fin.castAdd_injective M₁ M₂).injOn
    let T₂ := T.1.preimage (Fin.natAdd M₁) (Fin.natAdd_injective M₂ M₁).injOn
    let J₁ := J.1.preimage (Fin.castAdd N₂) (Fin.castAdd_injective N₁ N₂).injOn
    let J₂ := J.1.preimage (Fin.natAdd N₁) (Fin.natAdd_injective N₂ N₁).injOn
    ((reindex finSumFinEquiv finSumFinEquiv (fromBlocks S₁ 0 0 S₂)).submatrix
        (ofFinEmbEquiv.symm T) (ofFinEmbEquiv.symm J)).det =
      if h : T₁.card = J₁.card then
        (S₁.submatrix (ofFinEmbEquiv.symm (ofCard (s := T₁) rfl))
          (ofFinEmbEquiv.symm (ofCard (s := J₁) h.symm))).det *
        (S₂.submatrix (ofFinEmbEquiv.symm (ofCard (s := T₂) rfl))
          (ofFinEmbEquiv.symm (ofCard (s := J₂) (by
            have hT : T₁.card + T₂.card = p := card_preimage_castAdd_add T
            have hJ : J₁.card + J₂.card = p := card_preimage_castAdd_add J
            omega)))).det
      else 0 := by
  intro T₁ T₂ J₁ J₂
  split_ifs with h
  · exact det_submatrix_fromBlocks_of_eq_disjSum S₁ S₂ (eq_map_disjSum T) (eq_map_disjSum J)
  · exact det_submatrix_fromBlocks_of_ne S₁ S₂ (T₁ := ofCard rfl) (T₂ := ofCard rfl)
      (J₁ := ofCard rfl) (J₂ := ofCard rfl) (eq_map_disjSum T) (eq_map_disjSum J) h

end Blocks

end Matrix
