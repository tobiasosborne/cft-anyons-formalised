/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.DiagonalBasis
public import CftAnyons.ForMathlib.FinrankSpan
public import CftAnyons.ForMathlib.OperatorTraceEigenbasis
public import CftAnyons.Results.Carrier.BottomEnergies

/-!
# An ordered orthonormal eigenbasis

Module `ordered-eigenbasis`. The bottom energies `bottomEnergy T j` of a self-adjoint operator `T`
on a finite-dimensional space come with an orthonormal basis of eigenvectors, and they are
determined by any orthonormal eigenbasis whose eigenvalues are nondecreasing: in such a basis the
spectral subspace below `c` is spanned by the vectors with eigenvalue at most `c`, so its dimension
is the length of an initial segment. Hence the bottom energies commute with nondecreasing functions
of `T` and with odd powers of `1 + T`, and a pointwise comparison of bottom energies gives an
isometry that compares the compressed operators in the Loewner order.

## Main results

* `CftAnyons.exists_orthonormalBasis_bottomEnergy`: an orthonormal eigenbasis ordered by the
  bottom energies.
* `CftAnyons.bottomEnergy_eq_of_orthonormalBasis`: the bottom energies are the nondecreasing
  eigenvalues of any orthonormal eigenbasis.
* `CftAnyons.bottomEnergy_cfc_of_monotone`, `CftAnyons.bottomEnergy_one_add_pow`: nondecreasing
  functions and odd powers.
* `CftAnyons.exists_isometry_compression_le_of_bottomEnergy_le`: an isometry realigning the
  eigenbases.
-/

@[expose] public section

open Module
open scoped InnerProduct InnerProductSpace

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H :=
  FiniteDimensional.completeSpace ℂ H

section Basis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

omit [FiniteDimensional ℂ H] in
/-- In an orthonormal eigenbasis the spectral subspace below `c` is spanned by the basis vectors
with eigenvalue at most `c`. -/
private theorem spectralSubspaceLE_eq_span {T : H →L[ℂ] H} {ι : Type*} [Fintype ι]
    (u : OrthonormalBasis ι ℂ H) (e : ι → ℝ) (hu : ∀ i, T (u i) = (e i : ℂ) • u i) (c : ℝ) :
    spectralSubspaceLE T c = Submodule.span ℂ (u '' {i | e i ≤ c}) := by
  refine le_antisymm (iSup₂_le fun μ hμ ↦ ?_) (Submodule.span_le.2 ?_)
  · rw [u.toBasis.eigenspace_eq_span_of_diagonal (T : H →ₗ[ℂ] H) (fun i ↦ (e i : ℂ))
      (by simpa using hu), u.coe_toBasis]
    refine Submodule.span_mono (Set.image_mono fun i hi ↦ ?_)
    have hi' : e i = μ := by exact_mod_cast hi
    exact (le_of_eq hi').trans hμ
  · rintro _ ⟨i, hi, rfl⟩
    exact eigenspace_le_spectralSubspaceLE T hi (Module.End.mem_eigenspace_iff.2 (hu i))

omit [FiniteDimensional ℂ H] in
/-- In an orthonormal eigenbasis the dimension of the spectral subspace below `c` counts the
eigenvalues at most `c`. -/
private theorem finrank_spectralSubspaceLE_eq_card {T : H →L[ℂ] H} {ι : Type*} [Fintype ι]
    (u : OrthonormalBasis ι ℂ H) (e : ι → ℝ) (hu : ∀ i, T (u i) = (e i : ℂ) • u i) (c : ℝ) :
    finrank ℂ (spectralSubspaceLE T c) = Finset.card {i | e i ≤ c} := by
  classical
  rw [spectralSubspaceLE_eq_span u e hu c, ← Finset.coe_filter_univ]
  exact LinearIndepOn.finrank_span_image (u.orthonormal.linearIndependent.linearIndepOn _)

/-- For nondecreasing `e`, the number of indices `i` with `e i ≤ c` exceeds `j` exactly when
`e j ≤ c`. -/
private theorem lt_card_iff {n : ℕ} {e : Fin n → ℝ} (he : Monotone e) (j : Fin n) (c : ℝ) :
    (j : ℕ) < Finset.card {i | e i ≤ c} ↔ e j ≤ c := by
  classical
  constructor
  · intro h
    by_contra hc
    have hsub : ({i | e i ≤ c} : Finset (Fin n)) ⊆ Finset.Iio j := fun i hi ↦ by
      rw [Finset.mem_filter_univ] at hi
      rw [Finset.mem_Iio]
      by_contra hij
      exact hc ((he (not_lt.1 hij)).trans hi)
    have := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio j)
    omega
  · intro h
    have hsub : Finset.Iic j ⊆ ({i | e i ≤ c} : Finset (Fin n)) := fun i hi ↦ by
      rw [Finset.mem_filter_univ]
      exact (he (Finset.mem_Iic.1 hi)).trans h
    have := (Fin.card_Iic j).symm.trans_le (Finset.card_le_card hsub)
    omega

/-- The bottom energies are the nondecreasing eigenvalues of any orthonormal eigenbasis.
`module: ordered-eigenbasis.unique` -/
theorem bottomEnergy_eq_of_orthonormalBasis (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (u : OrthonormalBasis (Fin (finrank ℂ H)) ℂ H) (e : Fin (finrank ℂ H) → ℝ) (he : Monotone e)
    (hu : ∀ j, T (u j) = (e j : ℂ) • u j) (j : Fin (finrank ℂ H)) : bottomEnergy T j = e j := by
  have key (c : ℝ) : bottomEnergy T j ≤ c ↔ e j ≤ c := by
    rw [(bottomEnergy_spec T hT j).1 c, finrank_spectralSubspaceLE_eq_card u e hu c,
      lt_card_iff he]
  exact le_antisymm ((key _).2 le_rfl) ((key _).1 le_rfl)

/-- A self-adjoint operator has an orthonormal basis of eigenvectors whose eigenvalues are the
bottom energies in order. `module: ordered-eigenbasis.basis` -/
theorem exists_orthonormalBasis_bottomEnergy (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) :
    ∃ u : OrthonormalBasis (Fin (finrank ℂ H)) ℂ H,
      ∀ j : Fin (finrank ℂ H), T (u j) = (bottomEnergy T j : ℂ) • u j := by
  refine ⟨(hT.isSymmetric.eigenvectorBasis rfl).reindex Fin.revPerm, fun j ↦ ?_⟩
  rw [OrthonormalBasis.reindex_apply, (bottomEnergy_spec T hT j).2, Fin.revPerm_symm,
    Fin.revPerm_apply]
  exact hT.isSymmetric.apply_eigenvectorBasis rfl j.rev

/-- The bottom energies are nondecreasing below the dimension. -/
private theorem bottomEnergy_mono {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {i j : ℕ} (hij : i ≤ j)
    (hj : j < finrank ℂ H) : bottomEnergy T i ≤ bottomEnergy T j := by
  rw [(bottomEnergy_spec T hT ⟨i, hij.trans_lt hj⟩).1]
  exact hij.trans_lt (((bottomEnergy_spec T hT ⟨j, hj⟩).1 _).1 le_rfl)

/-- The bottom energies of `f T` for a nondecreasing `f` are the values of `f` at those of `T`.
`module: ordered-eigenbasis.function` -/
theorem bottomEnergy_cfc_of_monotone (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (f : ℝ → ℝ)
    (hf : Monotone f) (j : ℕ) (hj : j < finrank ℂ H) :
    bottomEnergy (cfc f T) j = f (bottomEnergy T j) := by
  obtain ⟨u, hu⟩ := exists_orthonormalBasis_bottomEnergy T hT
  exact bottomEnergy_eq_of_orthonormalBasis (cfc f T) (cfc_predicate f T) u
    (fun i ↦ f (bottomEnergy T i)) (fun i k hik ↦ hf (bottomEnergy_mono hT hik k.isLt))
    (fun i ↦ ContinuousLinearMap.cfc_real_apply_of_apply_eq_smul f hT (hu i)) ⟨j, hj⟩

omit [FiniteDimensional ℂ H] in
/-- A power of an operator acts on an eigenvector by the power of its eigenvalue. -/
private theorem pow_apply_of_apply_eq_smul {A : H →L[ℂ] H} {a : ℂ} {x : H} (hx : A x = a • x)
    (p : ℕ) : (A ^ p) x = a ^ p • x := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ]
    change (A ^ p) (A x) = _
    rw [hx, map_smul, ih, smul_smul, pow_succ, mul_comm]

/-- The bottom energies of an odd power of `1 + T` are the odd powers of `1` plus those of `T`.
`module: ordered-eigenbasis.power` -/
theorem bottomEnergy_one_add_pow (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (p : ℕ) (hp : Odd p)
    (j : ℕ) (hj : j < finrank ℂ H) : bottomEnergy ((1 + T) ^ p) j = (1 + bottomEnergy T j) ^ p := by
  obtain ⟨u, hu⟩ := exists_orthonormalBasis_bottomEnergy T hT
  have hA : IsSelfAdjoint ((1 + T) ^ p) := ((IsSelfAdjoint.one _).add hT).pow p
  refine bottomEnergy_eq_of_orthonormalBasis _ hA u (fun i ↦ (1 + bottomEnergy T i) ^ p)
    (fun i k hik ↦ hp.pow_le_pow.2 ((add_le_add_iff_left 1).2 (bottomEnergy_mono hT hik k.isLt)))
    (fun i ↦ ?_) ⟨j, hj⟩
  have h1 : (1 + T) (u i) = ((1 + bottomEnergy T i : ℝ) : ℂ) • u i := by
    simp [hu, add_smul]
  rw [pow_apply_of_apply_eq_smul h1, Complex.ofReal_pow]

end Basis

/-- If the shifted bottom energies of `B` are at most `c` times those of `D`, an isometry from the
eigenbasis of `D` to that of `B` compresses `1 + B` below `c • (1 + D)`.
`module: ordered-eigenbasis.realign` -/
theorem exists_isometry_compression_le_of_bottomEnergy_le {K H : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (D : K →L[ℂ] K) (hD : IsSelfAdjoint D)
    (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (c : ℝ) (hKH : finrank ℂ K ≤ finrank ℂ H)
    (h : ∀ j < finrank ℂ K, 1 + bottomEnergy B j ≤ c * (1 + bottomEnergy D j)) :
    ∃ W : K →L[ℂ] H, W† ∘L W = 1 ∧ W† ∘L (1 + B) ∘L W ≤ c • (1 + D) := by
  obtain ⟨uD, huD⟩ := exists_orthonormalBasis_bottomEnergy D hD
  obtain ⟨uB, huB⟩ := exists_orthonormalBasis_bottomEnergy B hB
  set v : Fin (finrank ℂ K) → H := fun j ↦ uB (Fin.castLE hKH j)
  let L : K →ₗ[ℂ] H := uD.toBasis.constr ℂ v
  have hLv (j : Fin (finrank ℂ K)) : L (uD j) = v j := by
    have := uD.toBasis.constr_basis ℂ v j
    rwa [uD.coe_toBasis] at this
  have hon : Orthonormal ℂ (L ∘ uD.toBasis) := by
    convert uB.orthonormal.comp _ (Fin.castLE_injective hKH) using 1
    ext j
    simp [hLv, v]
  let I := L.isometryOfOrthonormal (by simp) hon
  let W : K →L[ℂ] H := I.toContinuousLinearMap
  have hW : W† ∘L W = 1 := (W.isometry_iff_adjoint_comp_self).1 I.isometry
  have hWu (j : Fin (finrank ℂ K)) : W (uD j) = v j := hLv j
  refine ⟨W, hW, ?_⟩
  rw [ContinuousLinearMap.le_def, ← ContinuousLinearMap.nonneg_iff_isPositive]
  refine uD.nonneg_of_apply_eq_smul
    (a := fun j ↦ c * (1 + bottomEnergy D j) - (1 + bottomEnergy B j))
    (fun j ↦ sub_nonneg.2 (h j j.isLt)) fun j ↦ ?_
  have hWW : (W†) (W (uD j)) = uD j := DFunLike.congr_fun hW _
  have h1 : (1 + B) (v j) = ((1 + bottomEnergy B j : ℝ) : ℂ) • v j := by
    simp [v, huB, add_smul]
  have h2 : (W† ∘L (1 + B) ∘L W) (uD j) = ((1 + bottomEnergy B j : ℝ) : ℂ) • uD j := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hWu, h1, map_smul, ← hWu,
      hWW]
  rw [sub_apply, h2, smul_apply, add_apply, one_apply_eq_self, huD, ← Complex.coe_smul]
  push_cast
  module

end CftAnyons
