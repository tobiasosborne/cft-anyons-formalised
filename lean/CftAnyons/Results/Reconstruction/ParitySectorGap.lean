/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.HeatTraceEigenbasis
public import CftAnyons.ForMathlib.OperatorTraceEigenbasis
public import CftAnyons.Results.Reconstruction.TraceGapStability
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # Spectral and trace bounds for parity sectors -/

@[expose] public section

open scoped InnerProduct InnerProductSpace
open ContinuousLinearMap Module

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H :=
  FiniteDimensional.completeSpace ℂ H

/-- A commuting operator preserves the eigenspaces of the other operator. -/
private theorem mapsTo_eigenspace_of_commute {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {S P : H →L[ℂ] H} (hSP : Commute S P) (z : ℂ) :
    ∀ x ∈ Module.End.eigenspace (P : H →ₗ[ℂ] H) z,
      S x ∈ Module.End.eigenspace (P : H →ₗ[ℂ] H) z := by
  intro x hx
  have hx' : P x = z • x := Module.End.mem_eigenspace_iff.mp hx
  have h : S (P x) = P (S x) := DFunLike.congr_fun hSP.eq x
  apply Module.End.mem_eigenspace_iff.mpr
  change P (S x) = z • S x
  rw [← h, hx', map_smul]

/-- Commuting self-adjoint operators with an involutive parity have a joint orthonormal basis.
`module: parity-sector-gap.eigenbasis` -/
theorem exists_orthonormalBasis_sum_of_commute_involution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (S P : H →L[ℂ] H) (hS : IsSelfAdjoint S) (hP :
    IsSelfAdjoint P) (hP2 : P ∘L P = 1) (hSP : Commute S P) : ∃ (np nm : ℕ) (u : OrthonormalBasis
    (Fin np ⊕ Fin nm) ℂ H) (Ep : Fin np → ℝ) (Em : Fin nm → ℝ), (∀ i, S (u (Sum.inl i)) = (Ep i :
    ℂ) • u (Sum.inl i) ∧ P (u (Sum.inl i)) = u (Sum.inl i)) ∧ ∀ j, S (u (Sum.inr j)) = (Em j : ℂ)
    • u (Sum.inr j) ∧ P (u (Sum.inr j)) = -u (Sum.inr j) := by
  classical
  let Vp := Module.End.eigenspace (P : H →ₗ[ℂ] H) 1
  let Vm := Module.End.eigenspace (P : H →ₗ[ℂ] H) (-1)
  have hp := hS.isSymmetric.restrict_invariant (mapsTo_eigenspace_of_commute hSP 1)
  have hm := hS.isSymmetric.restrict_invariant (mapsTo_eigenspace_of_commute hSP (-1))
  let bp : OrthonormalBasis (Fin (finrank ℂ Vp)) ℂ Vp := hp.eigenvectorBasis rfl
  let bm : OrthonormalBasis (Fin (finrank ℂ Vm)) ℂ Vm := hm.eigenvectorBasis rfl
  let v : Fin (finrank ℂ Vp) ⊕ Fin (finrank ℂ Vm) → H :=
    Sum.elim (fun i ↦ (bp i : H)) (fun j ↦ (bm j : H))
  have p_mem (x : Vp) : P (x : H) = x := by
    simpa using Module.End.mem_eigenspace_iff.mp x.property
  have m_mem (x : Vm) : P (x : H) = -(x : H) := by
    simpa using Module.End.mem_eigenspace_iff.mp x.property
  have horth (x : Vp) (y : Vm) : ⟪(x : H), (y : H)⟫_ℂ = 0 := by
    have h := hP.isSymmetric (x : H) (y : H)
    change ⟪P (x : H), (y : H)⟫_ℂ = ⟪(x : H), P (y : H)⟫_ℂ at h
    rw [p_mem x, m_mem y, inner_neg_right] at h
    exact CharZero.eq_neg_self_iff.mp h
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · simpa only [v, Sum.elim_inl, Sum.inl.injEq, Submodule.coe_inner] using
        orthonormal_iff_ite.mp bp.orthonormal i j
    · simp [v, horth (bp i) (bm j)]
    · simpa [v, inner_conj_symm] using congrArg star (horth (bp j) (bm i))
    · simpa only [v, Sum.elim_inr, Sum.inr.injEq, Submodule.coe_inner] using
        orthonormal_iff_ite.mp bm.orthonormal i j
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    intro x _
    have hPx : P (P x) = x := DFunLike.congr_fun hP2 x
    let xp : Vp := ⟨(2 : ℂ)⁻¹ • (x + P x), Module.End.mem_eigenspace_iff.mpr (by
      change P ((2 : ℂ)⁻¹ • (x + P x)) = _
      rw [map_smul, map_add, hPx, add_comm (P x), one_smul])⟩
    let xm : Vm := ⟨(2 : ℂ)⁻¹ • (x - P x), Module.End.mem_eigenspace_iff.mpr (by
      change P ((2 : ℂ)⁻¹ • (x - P x)) = _
      rw [map_smul, map_sub, hPx, neg_one_smul, ← smul_neg, neg_sub])⟩
    have hxp : (xp : H) ∈ Submodule.span ℂ (Set.range v) := by
      have h := congrArg Vp.subtype (bp.sum_repr xp)
      rw [map_sum] at h
      change Vp.subtype xp ∈ Submodule.span ℂ (Set.range v)
      rw [← h]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
    have hxm : (xm : H) ∈ Submodule.span ℂ (Set.range v) := by
      have h := congrArg Vm.subtype (bm.sum_repr xm)
      rw [map_sum] at h
      change Vm.subtype xm ∈ Submodule.span ℂ (Set.range v)
      rw [← h]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
    have hsplit : (xp : H) + (xm : H) = x := by
      change (2 : ℂ)⁻¹ • (x + P x) + (2 : ℂ)⁻¹ • (x - P x) = x
      rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ, smul_smul]
      norm_num
    exact hsplit ▸ Submodule.add_mem _ hxp hxm
  refine ⟨_, _, OrthonormalBasis.mk hv hspan, hp.eigenvalues rfl, hm.eigenvalues rfl, ?_, ?_⟩
  · intro i
    simp only [OrthonormalBasis.coe_mk]
    exact ⟨congrArg Vp.subtype (hp.apply_eigenvectorBasis rfl i), p_mem (bp i)⟩
  · intro j
    simp only [OrthonormalBasis.coe_mk]
    exact ⟨congrArg Vm.subtype (hm.apply_eigenvectorBasis rfl j), m_mem (bm j)⟩

/-- The ordinary and parity-weighted traces are the sum and difference of the sector sums.
`module: parity-sector-gap.decomposition` -/
theorem trace_exp_and_parity_eq_sums {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {ιp ιm : Type*} [Fintype ιp] [Fintype ιm] (S P : H →L[ℂ] H) (u :
    OrthonormalBasis (ιp ⊕ ιm) ℂ H) (Ep : ιp → ℝ) (Em : ιm → ℝ) (hu : (∀ i, S (u (Sum.inl i)) =
    (Ep i : ℂ) • u (Sum.inl i) ∧ P (u (Sum.inl i)) = u (Sum.inl i)) ∧ ∀ j, S (u (Sum.inr j)) = (Em
    j : ℂ) • u (Sum.inr j) ∧ P (u (Sum.inr j)) = -u (Sum.inr j)) (t : ℝ) : LinearMap.trace ℂ H
    (NormedSpace.exp (-t • S) : H →L[ℂ] H) = (((∑ i, Real.exp (-(t * Ep i))) + ∑ j, Real.exp (-(t
    * Em j)) : ℝ) : ℂ) ∧ LinearMap.trace ℂ H (P ∘L NormedSpace.exp (-t • S) : H →L[ℂ] H) = (((∑ i,
    Real.exp (-(t * Ep i))) - ∑ j, Real.exp (-(t * Em j)) : ℝ) : ℂ) := by
  have he (k : ιp ⊕ ιm) : S (u k) = ((Sum.elim Ep Em k : ℝ) : ℂ) • u k := by
    rcases k with i | j
    · exact (hu.1 i).1
    · exact (hu.2 j).1
  constructor
  · rw [trace_exp_neg_smul_eq_sum S t u _ he, Fintype.sum_sum_type]
    rfl
  · rw [LinearMap.trace_eq_sum_inner _ u, Fintype.sum_sum_type]
    have hplus (i : ιp) :
        ⟪u (Sum.inl i), P (NormedSpace.exp (-t • S) (u (Sum.inl i)))⟫_ℂ =
          (Real.exp (-(t * Ep i)) : ℂ) := by
      rw [exp_neg_smul_apply_of_apply_eq_smul S t _ _ (hu.1 i).1, map_smul, (hu.1 i).2,
        inner_smul_right, inner_self_eq_norm_sq_to_K, u.norm_eq_one, neg_mul]
      simp
    have hminus (j : ιm) :
        ⟪u (Sum.inr j), P (NormedSpace.exp (-t • S) (u (Sum.inr j)))⟫_ℂ =
          -(Real.exp (-(t * Em j)) : ℂ) := by
      rw [exp_neg_smul_apply_of_apply_eq_smul S t _ _ (hu.2 j).1, map_smul, (hu.2 j).2,
        inner_smul_right, inner_neg_right, inner_self_eq_norm_sq_to_K, u.norm_eq_one, neg_mul]
      simp
    rw [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_sum, sub_eq_add_neg]
    simp only [coe_coe, comp_apply, hplus, hminus, Finset.sum_neg_distrib]

/-- An invertible parity flip forces the parity-weighted heat trace to vanish.
`module: parity-sector-gap.flip` -/
theorem trace_parity_comp_exp_eq_zero_of_anticommute {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (S P T : H →L[ℂ] H) (hT : IsUnit T) (hTS :
    Commute T S) (hTP : T ∘L P = -(P ∘L T)) (t : ℝ) : LinearMap.trace ℂ H (P ∘L NormedSpace.exp
    (-t • S) : H →L[ℂ] H) = 0 := by
  obtain ⟨U, rfl⟩ := hT
  let E := NormedSpace.exp (-t • S)
  let A := P * E
  have hE : Commute (U : H →L[ℂ] H) E :=
    (exp_comp_eq_comp_exp (hTS.smul_right (-t)).symm.eq).symm
  have hanti : (U : H →L[ℂ] H) * A = -(A * U) := by
    change (U : H →L[ℂ] H) * P = -(P * U) at hTP
    dsimp [A]
    rw [← mul_assoc, hTP, neg_mul, mul_assoc, hE.eq, ← mul_assoc]
  have hconj : (↑U⁻¹ : H →L[ℂ] H) * (A * U) = -A := by
    rw [← neg_eq_iff_eq_neg, ← mul_neg, ← hanti, ← mul_assoc, Units.inv_mul, one_mul]
  change LinearMap.trace ℂ H (A : H →ₗ[ℂ] H) = 0
  apply CharZero.eq_neg_self_iff.mp
  calc
    LinearMap.trace ℂ H (A : H →ₗ[ℂ] H) =
        LinearMap.trace ℂ H (((A * U) * ↑U⁻¹ : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
      rw [mul_assoc, Units.mul_inv, mul_one]
    _ = LinearMap.trace ℂ H ((↑U⁻¹ * (A * U) : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
      simp only [toLinearMap_mul]
      exact LinearMap.trace_mul_comm ℂ (↑(A * U) : H →ₗ[ℂ] H) (↑(↑U⁻¹ : H →L[ℂ] H))
    _ = _ := by rw [hconj, toLinearMap_neg, map_neg]

/-- A parity flip maps a joint eigenspace into the joint eigenspace of opposite parity. -/
private theorem mapsTo_joint_eigenspace_of_anticommute {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {S P T : H →L[ℂ] H} (hTS : Commute T S)
    (hTP : T * P = -(P * T)) (e z : ℂ)
    (x : ↥(Module.End.eigenspace (S : H →ₗ[ℂ] H) e ⊓
      Module.End.eigenspace (P : H →ₗ[ℂ] H) z)) :
    T (x : H) ∈ Module.End.eigenspace (S : H →ₗ[ℂ] H) e ⊓
      Module.End.eigenspace (P : H →ₗ[ℂ] H) (-z) := by
  refine ⟨mapsTo_eigenspace_of_commute hTS e _ x.property.1, ?_⟩
  have hx : P (x : H) = z • (x : H) := Module.End.mem_eigenspace_iff.mp x.property.2
  have h : T (P (x : H)) = -P (T (x : H)) := DFunLike.congr_fun hTP (x : H)
  apply Module.End.mem_eigenspace_iff.mpr
  change P (T (x : H)) = -z • T (x : H)
  rw [← neg_neg (P (T (x : H))), ← h, hx, map_smul, neg_smul]

/-- An invertible parity flip pairs the joint eigenspaces at every eigenvalue.
`module: parity-sector-gap.pairing` -/
theorem finrank_eigenspace_inf_parity_eq_of_anticommute {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (S P T : H →L[ℂ] H) (hT : IsUnit T) (hTS :
    Commute T S) (hTP : T ∘L P = -(P ∘L T)) (e : ℂ) : Module.finrank ℂ ↥(Module.End.eigenspace (S
    : H →ₗ[ℂ] H) e ⊓ Module.End.eigenspace (P : H →ₗ[ℂ] H) 1) = Module.finrank ℂ
    ↥(Module.End.eigenspace (S : H →ₗ[ℂ] H) e ⊓ Module.End.eigenspace (P : H →ₗ[ℂ] H) (-1)) := by
  obtain ⟨U, rfl⟩ := hT
  change (U : H →L[ℂ] H) * P = -(P * U) at hTP
  have hInv : (↑U⁻¹ : H →L[ℂ] H) * P = -(P * ↑U⁻¹) := by
    calc
      (↑U⁻¹ : H →L[ℂ] H) * P = (↑U⁻¹ : H →L[ℂ] H) * ((P * U) * ↑U⁻¹) := by
        rw [mul_assoc, Units.mul_inv, mul_one]
      _ = -(P * ↑U⁻¹) := by
        rw [← neg_eq_iff_eq_neg, ← mul_neg, ← neg_mul, ← hTP, ← mul_assoc, ← mul_assoc,
          Units.inv_mul, one_mul]
  let Vp := Module.End.eigenspace (S : H →ₗ[ℂ] H) e ⊓
    Module.End.eigenspace (P : H →ₗ[ℂ] H) 1
  let Vm := Module.End.eigenspace (S : H →ₗ[ℂ] H) e ⊓
    Module.End.eigenspace (P : H →ₗ[ℂ] H) (-1)
  let f : Vp →ₗ[ℂ] Vm := LinearMap.codRestrict Vm
    ((↑(U : H →L[ℂ] H) : H →ₗ[ℂ] H).domRestrict Vp)
    (mapsTo_joint_eigenspace_of_anticommute hTS hTP e 1)
  let g : Vm →ₗ[ℂ] Vp := LinearMap.codRestrict Vp
    ((↑(↑U⁻¹ : H →L[ℂ] H) : H →ₗ[ℂ] H).domRestrict Vm)
    (by
      change ∀ x : Vm, (↑U⁻¹ : H →L[ℂ] H) (x : H) ∈ Vp
      simpa only [Vp, neg_neg] using
        mapsTo_joint_eigenspace_of_anticommute hTS.units_inv_left hInv e (-1))
  have hgf : Function.LeftInverse g f := by
    intro x
    apply Subtype.ext
    change ((↑U⁻¹ : H →L[ℂ] H) * U) (x : H) = x
    rw [Units.inv_mul, one_apply_eq_self]
  have hfg : Function.LeftInverse f g := by
    intro x
    apply Subtype.ext
    change ((U : H →L[ℂ] H) * ↑U⁻¹) (x : H) = x
    rw [Units.mul_inv, one_apply_eq_self]
  exact le_antisymm (LinearMap.finrank_le_finrank_of_injective hgf.injective)
    (LinearMap.finrank_le_finrank_of_injective hfg.injective)

end CftAnyons
