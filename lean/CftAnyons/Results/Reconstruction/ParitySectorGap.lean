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

/-- Level bounds on the nonzero coefficients imply bounds on the quadratic form. -/
private theorem form_bounds_of_supported_levels {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype ι] {S : H →L[ℂ] H} (u : OrthonormalBasis ι ℂ H)
    (E : ι → ℝ) (hu : ∀ i, S (u i) = (E i : ℂ) • u i) (x : H) (l : ℝ)
    (h : ∀ i, ⟪u i, x⟫_ℂ ≠ 0 → l ≤ E i) :
    l * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, S x⟫_ℂ ∧
      ((∃ i, ⟪u i, x⟫_ℂ ≠ 0 ∧ l < E i) → l * ‖x‖ ^ 2 < RCLike.re ⟪x, S x⟫_ℂ) := by
  let w (i : ι) := ‖⟪u i, x⟫_ℂ‖ ^ 2
  have hdiff : RCLike.re ⟪x, S x⟫_ℂ - l * ‖x‖ ^ 2 = ∑ i, (E i - l) * w i := by
    change (⟪x, S x⟫_ℂ).re - l * ‖x‖ ^ 2 = _
    rw [u.inner_apply_of_eigenbasis hu, Complex.ofReal_re, ← u.sum_sq_norm_inner_right x,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_inner_symm (𝕜 := ℂ) x (u i), sub_mul]
  have hnonneg (i : ι) : 0 ≤ (E i - l) * w i := by
    by_cases hz : ⟪u i, x⟫_ℂ = 0
    · simp [w, hz]
    · exact mul_nonneg (sub_nonneg.mpr (h i hz)) (sq_nonneg _)
  constructor
  · apply sub_nonneg.mp
    rw [hdiff]
    exact Finset.sum_nonneg fun i _ ↦ hnonneg i
  · rintro ⟨i, hi, hlt⟩
    apply sub_pos.mp
    rw [hdiff]
    exact Finset.sum_pos' (fun j _ ↦ hnonneg j)
      ⟨i, Finset.mem_univ _, mul_pos (sub_pos.mpr hlt) (by dsimp [w]; positivity)⟩

/-- A positive finite sum requires an inhabited index type. -/
private theorem nonempty_of_sum_pos {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (h : 0 < ∑ i, f i) : Nonempty ι := by
  cases isEmpty_or_nonempty ι with
  | inl he =>
    let := he
    simp at h
  | inr hn => exact hn

/-- The vanishing parity trace makes both sector sums half the full trace. -/
private theorem parity_sector_heat_bounds {H ιp ιm : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Fintype ιp] [Fintype ιm]
    {S P T : H →L[ℂ] H} (hT : IsUnit T) (hTS : Commute T S) (hTP : T ∘L P = -(P ∘L T))
    (u : OrthonormalBasis (ιp ⊕ ιm) ℂ H) (Ep : ιp → ℝ) (Em : ιm → ℝ)
    (hu : (∀ i, S (u (Sum.inl i)) = (Ep i : ℂ) • u (Sum.inl i) ∧
        P (u (Sum.inl i)) = u (Sum.inl i)) ∧
      ∀ j, S (u (Sum.inr j)) = (Em j : ℂ) • u (Sum.inr j) ∧
        P (u (Sum.inr j)) = -u (Sum.inr j))
    (t L U : ℝ)
    (hb : 2 * L ≤ (LinearMap.trace ℂ H (NormedSpace.exp (-t • S) : H →L[ℂ] H)).re ∧
      (LinearMap.trace ℂ H (NormedSpace.exp (-t • S) : H →L[ℂ] H)).re ≤ 2 * U) :
    (L ≤ ∑ i, Real.exp (-(t * Ep i))) ∧ (∑ i, Real.exp (-(t * Ep i))) ≤ U ∧
      (L ≤ ∑ j, Real.exp (-(t * Em j))) ∧ (∑ j, Real.exp (-(t * Em j))) ≤ U := by
  obtain ⟨ha, hp⟩ := trace_exp_and_parity_eq_sums S P u Ep Em hu t
  rw [trace_parity_comp_exp_eq_zero_of_anticommute S P T hT hTS hTP t] at hp
  have hzero := congrArg Complex.re hp
  simp only [Complex.zero_re, Complex.ofReal_re] at hzero
  rw [ha, Complex.ofReal_re] at hb
  exact ⟨by linarith [hb.1], by linarith [hb.2], by linarith [hb.1], by linarith [hb.2]⟩

/-- A primed minus margin above the exponential error forces a minus level. -/
private theorem nonempty_minus_of_trace_margin {ι : Type*} [Fintype ι] (f : ι → ℝ)
    {Z Yp Ym b c τ : ℝ} (hYp : 0 < Yp) (hτ : Real.exp c - 1 < τ) (hYm : τ * Yp ≤ Ym)
    (hA : (Yp + Ym) * Real.exp (b - c) ≤ Z + ∑ j, f j)
    (hP : Z - (∑ j, f j) ≤ (Yp - Ym) * Real.exp (b + c)) : Nonempty ι := by
  by_contra hn
  let : IsEmpty ι := not_nonempty_iff.mp hn
  have h : (Yp + Ym) * Real.exp (b - c) ≤ (Yp - Ym) * Real.exp (b + c) :=
    (by simpa using hA : (Yp + Ym) * Real.exp (b - c) ≤ Z).trans (by simpa using hP)
  let y := Real.exp c
  have he : Real.exp (b + c) = y ^ 2 * Real.exp (b - c) := by
    rw [show b + c = 2 * c + (b - c) by ring, Real.exp_add, two_mul, Real.exp_add, pow_two]
  rw [he, ← mul_assoc] at h
  have hy : Yp + Ym ≤ (Yp - Ym) * y ^ 2 := (mul_le_mul_iff_left₀ (Real.exp_pos _)).1 h
  have hratio : τ * (1 + y ^ 2) ≤ y ^ 2 - 1 := by
    apply (mul_le_mul_iff_left₀ hYp).1
    calc
      τ * (1 + y ^ 2) * Yp = (τ * Yp) * (1 + y ^ 2) := by ring
      _ ≤ Ym * (1 + y ^ 2) := mul_le_mul_of_nonneg_right hYm (by positivity)
      _ ≤ (y ^ 2 - 1) * Yp := by linarith only [hy]
  have hpoly : y ^ 2 - 1 ≤ (y - 1) * (1 + y ^ 2) := by
    have hy₀ : 0 ≤ y := (Real.exp_pos _).le
    nlinarith only [mul_nonneg hy₀ (sq_nonneg (y - 1))]
  exact (not_le_of_gt hτ) ((mul_le_mul_iff_left₀ (by positivity)).1 (hratio.trans hpoly))

/-- The trace bounds give a simple ground level, form bounds and upper bounds on sector bottoms.
`module: parity-sector-gap.gap` -/
theorem exists_ground_gap_of_parity_traces {Hn Hr : Type*}
    [NormedAddCommGroup Hn] [InnerProductSpace ℂ Hn] [FiniteDimensional ℂ Hn]
    [NormedAddCommGroup Hr] [InnerProductSpace ℂ Hr] [FiniteDimensional ℂ Hr]
    (Sn Pn : Hn →L[ℂ] Hn) (hSn : IsSelfAdjoint Sn) (hPn : IsSelfAdjoint Pn)
    (hPn2 : Pn ∘L Pn = 1) (hSPn : Commute Sn Pn)
    (Sr Pr T : Hr →L[ℂ] Hr) (hSr : IsSelfAdjoint Sr) (hPr : IsSelfAdjoint Pr)
    (hPr2 : Pr ∘L Pr = 1) (hSPr : Commute Sr Pr) (hT : IsUnit T) (hTS : Commute T Sr)
    (hTP : T ∘L Pr = -(Pr ∘L T)) (s : ℝ) (hs : 0 < s) (Yp Ym YR Yp' Ym' YR' β c : ℝ)
    (hYm : 0 ≤ Ym) (hYmp : Ym ≤ Yp) (hYp : 0 < Yp) (hYR : 0 ≤ YR)
    (hYm' : 0 ≤ Ym') (hYp' : 0 < Yp') (hYR' : 0 ≤ YR')
    (hA : (Yp + Ym) * Real.exp (β - c) ≤
        (LinearMap.trace ℂ Hn (NormedSpace.exp (-s • Sn) : Hn →L[ℂ] Hn)).re ∧
      (LinearMap.trace ℂ Hn (NormedSpace.exp (-s • Sn) : Hn →L[ℂ] Hn)).re ≤
        (Yp + Ym) * Real.exp (β + c))
    (hP : (Yp - Ym) * Real.exp (β - c) ≤
        (LinearMap.trace ℂ Hn (Pn ∘L NormedSpace.exp (-s • Sn) : Hn →L[ℂ] Hn)).re ∧
      (LinearMap.trace ℂ Hn (Pn ∘L NormedSpace.exp (-s • Sn) : Hn →L[ℂ] Hn)).re ≤
        (Yp - Ym) * Real.exp (β + c))
    (hR : (2 * YR) * Real.exp (β - c) ≤
        (LinearMap.trace ℂ Hr (NormedSpace.exp (-s • Sr) : Hr →L[ℂ] Hr)).re ∧
      (LinearMap.trace ℂ Hr (NormedSpace.exp (-s • Sr) : Hr →L[ℂ] Hr)).re ≤
        (2 * YR) * Real.exp (β + c))
    (hA' : (Yp' + Ym') * Real.exp (2 * β - c) ≤
        (LinearMap.trace ℂ Hn (NormedSpace.exp (-(2 * s) • Sn) : Hn →L[ℂ] Hn)).re ∧
      (LinearMap.trace ℂ Hn (NormedSpace.exp (-(2 * s) • Sn) : Hn →L[ℂ] Hn)).re ≤
        (Yp' + Ym') * Real.exp (2 * β + c))
    (hP' : (Yp' - Ym') * Real.exp (2 * β - c) ≤
        (LinearMap.trace ℂ Hn (Pn ∘L NormedSpace.exp (-(2 * s) • Sn) : Hn →L[ℂ] Hn)).re ∧
      (LinearMap.trace ℂ Hn (Pn ∘L NormedSpace.exp (-(2 * s) • Sn) : Hn →L[ℂ] Hn)).re ≤
        (Yp' - Ym') * Real.exp (2 * β + c))
    (hR' : (2 * YR') * Real.exp (2 * β - c) ≤
        (LinearMap.trace ℂ Hr (NormedSpace.exp (-(2 * s) • Sr) : Hr →L[ℂ] Hr)).re ∧
      (LinearMap.trace ℂ Hr (NormedSpace.exp (-(2 * s) • Sr) : Hr →L[ℂ] Hr)).re ≤
        (2 * YR') * Real.exp (2 * β + c))
    (r₀ tm tR : ℝ) (hr₀ : r₀ * Yp ^ 2 ≤ Yp') (htm : Ym ≤ tm * Yp) (htR : YR ≤ tR * Yp)
    (hr : 1 / 2 < Real.exp (-(3 * c)) * r₀) (a : ℝ)
    (ha : a = (1 + Real.sqrt (2 * (Real.exp (-(3 * c)) * r₀) - 1)) / 2) (m : ℝ)
    (hm₁ : (1 - a) / a ≤ m) (hm₂ : Real.exp c * (tm + (Real.exp c - 1)) / a ≤ m)
    (hm₃ : Real.exp (2 * c) * tR / a ≤ m) :
    ∃ (e₀ : ℝ) (Ω : Hn), ‖Ω‖ = 1 ∧ Pn Ω = Ω ∧ Sn Ω = (e₀ : ℂ) • Ω ∧
      (∀ x : Hn, Pn x = x → ⟪Ω, x⟫_ℂ = 0 → x ≠ 0 →
        e₀ * ‖x‖ ^ 2 < RCLike.re ⟪x, Sn x⟫_ℂ) ∧
      (∀ x : Hn, ⟪Ω, x⟫_ℂ = 0 → (e₀ - s⁻¹ * Real.log m) * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, Sn x⟫_ℂ) ∧
      (∀ x : Hr, (e₀ - s⁻¹ * Real.log m) * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, Sr x⟫_ℂ) ∧
      (∀ τ : ℝ, 0 < τ → τ * Yp' ≤ YR' → ∀ ς : ℂ, ς = 1 ∨ ς = -1 →
        ∃ (e : ℝ) (x : Hr), x ≠ 0 ∧ Pr x = ς • x ∧ Sr x = (e : ℂ) • x ∧
          e ≤ e₀ + s⁻¹ * Real.log (Real.exp (4 * c) * tR / (a * τ))) ∧
      (∀ τ : ℝ, Real.exp c - 1 < τ → τ * Yp' ≤ Ym' →
        ∃ (e : ℝ) (x : Hn), x ≠ 0 ∧ Pn x = -x ∧ Sn x = (e : ℂ) • x ∧
          e ≤ e₀ + s⁻¹ * Real.log (Real.exp (2 * c) * (tm + (Real.exp c - 1)) /
            (a * (τ - (Real.exp c - 1))))) := by
  classical
  obtain ⟨np, nm, u, Ep, Em, hu⟩ :=
    exists_orthonormalBasis_sum_of_commute_involution Sn Pn hSn hPn hPn2 hSPn
  obtain ⟨rp, rm, w, Fp, Fm, hw⟩ :=
    exists_orthonormalBasis_sum_of_commute_involution Sr Pr hSr hPr hPr2 hSPr
  obtain ⟨hnA, hnP⟩ := trace_exp_and_parity_eq_sums Sn Pn u Ep Em hu s
  obtain ⟨hnA', hnP'⟩ := trace_exp_and_parity_eq_sums Sn Pn u Ep Em hu (2 * s)
  rw [hnA, Complex.ofReal_re] at hA
  rw [hnP, Complex.ofReal_re] at hP
  rw [hnA', Complex.ofReal_re] at hA'
  rw [hnP', Complex.ofReal_re] at hP'
  let : Nonempty (Fin np) := nonempty_of_sum_pos (f := fun i ↦ Real.exp (-(s * Ep i)))
    (by
      have hpos : 0 < Yp * Real.exp (β - c) := mul_pos hYp (Real.exp_pos _)
      linarith [hA.1, hP.1])
  let κ : Bool → Type := fun b ↦ if b then Fin rp else Fin rm
  let : ∀ b, Fintype (κ b) := fun b ↦ by cases b <;> dsimp [κ] <;> infer_instance
  let F : (b : Bool) → κ b → ℝ
    | true => Fp
    | false => Fm
  have hRb := parity_sector_heat_bounds hT hTS hTP w Fp Fm hw s
    (YR * Real.exp (β - c)) (YR * Real.exp (β + c)) (by simpa only [mul_assoc] using hR)
  have hRb' := parity_sector_heat_bounds hT hTS hTP w Fp Fm hw (2 * s)
    (YR' * Real.exp (2 * β - c)) (YR' * Real.exp (2 * β + c)) (by simpa only [mul_assoc] using hR')
  have hRsum (b : Bool) :
      YR * Real.exp (β - c) ≤ ∑ j, Real.exp (-(s * F b j)) ∧
        ∑ j, Real.exp (-(s * F b j)) ≤ YR * Real.exp (β + c) := by
    cases b
    · exact hRb.2.2
    · exact ⟨hRb.1, hRb.2.1⟩
  have hRsum' (b : Bool) :
      YR' * Real.exp (2 * β - c) ≤ ∑ j, Real.exp (-(2 * s * F b j)) ∧
        ∑ j, Real.exp (-(2 * s * F b j)) ≤ YR' * Real.exp (2 * β + c) := by
    cases b
    · exact hRb'.2.2
    · exact ⟨hRb'.1, hRb'.2.1⟩
  obtain ⟨i₀, hmin, hgapP, hgapM, hgapR, hbottomR, hbottomM⟩ :=
    exists_gap_of_trace_margins Ep Em F s hs Yp Ym Yp' Ym' (fun _ ↦ YR) (fun _ ↦ YR') β c
      hYm hYmp hYp (fun _ ↦ hYR) hYm' hYp' (fun _ ↦ hYR')
      hA hP hRsum hA' hP' hRsum' r₀ tm tR hr₀ htm (fun _ ↦ htR) hr a ha m hm₁ hm₂ hm₃
  have huS (i : Fin np ⊕ Fin nm) :
      Sn (u i) = ((Sum.elim Ep Em i : ℝ) : ℂ) • u i := by
    rcases i with i | j
    · exact (hu.1 i).1
    · exact (hu.2 j).1
  have hwS (i : Fin rp ⊕ Fin rm) :
      Sr (w i) = ((Sum.elim Fp Fm i : ℝ) : ℂ) • w i := by
    rcases i with i | j
    · exact (hw.1 i).1
    · exact (hw.2 j).1
  refine ⟨Ep i₀, u (Sum.inl i₀), u.norm_eq_one _, (hu.1 i₀).2, (hu.1 i₀).1, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hxP hx₀ hx
    have hactive (i : Fin np ⊕ Fin nm) (hi : ⟪u i, x⟫_ℂ ≠ 0) : Ep i₀ < Sum.elim Ep Em i := by
      rcases i with i | j
      · exact hmin i (fun he ↦ hi (he.symm ▸ hx₀))
      · exfalso
        apply hi
        have hsym := hPn.isSymmetric (u (Sum.inr j)) x
        change ⟪Pn (u (Sum.inr j)), x⟫_ℂ = ⟪u (Sum.inr j), Pn x⟫_ℂ at hsym
        rw [(hu.2 j).2, hxP, inner_neg_left] at hsym
        exact CharZero.eq_neg_self_iff.mp hsym.symm
    have hcoeff : ∃ i, ⟪u i, x⟫_ℂ ≠ 0 := by
      by_contra! hz
      exact hx ((u.sum_repr' x).symm.trans (by simp [hz]))
    obtain ⟨i, hi⟩ := hcoeff
    exact (form_bounds_of_supported_levels u _ huS x _ (fun j hj ↦ (hactive j hj).le)).2
      ⟨i, hi, hactive i hi⟩
  · intro x hx₀
    apply (form_bounds_of_supported_levels u _ huS x _ ?_).1
    intro i hi
    rcases i with i | j
    · exact hgapP i (fun he ↦ hi (he.symm ▸ hx₀))
    · exact hgapM j
  · intro x
    apply (form_bounds_of_supported_levels w _ hwS x _ ?_).1
    intro i _
    rcases i with i | j
    · exact hgapR true i
    · exact hgapR false j
  · intro τ hτ hτR ς hς
    have hpos : 0 < YR' * Real.exp (2 * β - c) :=
      mul_pos ((mul_pos hτ hYp').trans_le hτR) (Real.exp_pos _)
    have hne (b : Bool) : Nonempty (κ b) :=
      nonempty_of_sum_pos (hpos.trans_le (hRsum' b).1)
    rcases hς with rfl | rfl
    · obtain ⟨j, -, hj⟩ := hbottomR true (hne true) τ hτ hτR
      exact ⟨Fp j, w (Sum.inl j), w.orthonormal.ne_zero _, by simpa using (hw.1 j).2,
        (hw.1 j).1, hj⟩
    · obtain ⟨j, -, hj⟩ := hbottomR false (hne false) τ hτ hτR
      exact ⟨Fm j, w (Sum.inr j), w.orthonormal.ne_zero _, by simpa using (hw.2 j).2,
        (hw.2 j).1, hj⟩
  · intro τ hτ hτm
    have hne := nonempty_minus_of_trace_margin (fun j ↦ Real.exp (-(2 * s * Em j)))
      hYp' hτ hτm hA'.1 hP'.2
    obtain ⟨j, -, hj⟩ := hbottomM hne τ hτ hτm
    exact ⟨Em j, u (Sum.inr j), u.orthonormal.ne_zero _, (hu.2 j).2, (hu.2 j).1, hj⟩

end CftAnyons
