/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Limits.VirasoroLimit

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Int.Interval

/-!
# Central charge from local commutator averages

The normalized lift measures half the central charge in the constant smeared bracket.
The cubic term of the phase then gives a finite sum of averaged local commutators.
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped InnerProduct InnerProductSpace Topology

namespace CftAnyons.LocalModeSystem

variable {ι : Type*} {l : Filter ι} {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)] {𝓗 : Type*}
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
  (M : LocalModeSystem l H 𝓗)

private noncomputable def unitLift (ξ : M.dom) (i : ι) : H i :=
  ((‖M.lifts.lift i ξ‖⁻¹ : ℝ) : ℂ) • M.lifts.lift i ξ

private theorem norm_unitLift_le (ξ : M.dom) (i : ι) : ‖M.unitLift ξ i‖ ≤ 1 := by
  by_cases h : ‖M.lifts.lift i ξ‖ = 0
  · simp [unitLift, h]
  · simp [unitLift, norm_smul, Complex.norm_real, h]

private theorem tendsto_norm_unitLift_sub (ξ : M.dom) (hξ : ‖(ξ : 𝓗)‖ = 1) :
    Tendsto (fun i ↦ ‖M.unitLift ξ i - M.S.Λ i ξ‖) l (𝓝 0) := by
  have hn := M.S.tendsto_norm_lift M.lifts ξ
  rw [hξ] at hn
  have hi := hn.inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)
  rw [inv_one] at hi
  have hc := tendsto_iff_norm_sub_tendsto_zero.mp
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hi)
  simp only [Function.comp_apply, Complex.ofReal_one] at hc
  have h₁ : Tendsto (fun i ↦ ‖M.unitLift ξ i - M.lifts.lift i ξ‖) l (𝓝 0) := by
    simpa only [unitLift, sub_smul, one_smul, norm_smul, zero_mul] using (hc.mul hn).congr'
      (Eventually.of_forall fun i ↦ by rw [← norm_smul, sub_smul, one_smul])
  have h₂ := M.S.tendsto_comparison_sub_lift M.lifts ξ
  refine squeeze_zero_norm' (a := fun i ↦ ‖M.unitLift ξ i - M.lifts.lift i ξ‖ +
    ‖M.S.Λ i ξ - M.lifts.lift i ξ‖) (Eventually.of_forall fun i ↦ ?_) ?_
  · rw [norm_norm, norm_sub_rev (M.S.Λ i ξ)]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  · simpa only [add_zero] using h₁.add h₂

private theorem tendsto_smeared_form_sub (s : ℤˣ) (ξ : M.dom) (hξ : ‖(ξ : 𝓗)‖ = 1) :
    Tendsto (fun i ↦ ⟪M.unitLift ξ i, M.smearedBracket i s 1 (M.unitLift ξ i)⟫_ℂ -
      ⟪M.S.Λ i ξ, M.smearedBracket i s 1 (M.S.Λ i ξ)⟫_ℂ) l (𝓝 0) := by
  let K : ℝ := 4 * M.R * M.C ^ 2 * (2 * Real.pi * M.R) ^ 3
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hnorm := M.tendsto_norm_unitLift_sub ξ hξ
  refine squeeze_zero_norm' (a := fun i ↦ 2 * K * ‖M.unitLift ξ i - M.S.Λ i ξ‖) ?_ ?_
  · filter_upwards [M.norm_smearedBracket_le s] with i hi
    let x := M.unitLift ξ i
    let y := M.S.Λ i ξ
    let T := M.smearedBracket i s 1
    have hT : ‖T‖ ≤ K := by simpa [T, K] using hi 1
    have hx : ‖x‖ ≤ 1 := M.norm_unitLift_le ξ i
    have hy : ‖y‖ ≤ 1 := by simpa [y, hξ] using M.S.toStageComparison.norm_Λ_apply_le i ξ
    have h₁ : ‖⟪x - y, T x⟫_ℂ‖ ≤ ‖x - y‖ * K := by
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        ((T.le_opNorm _).trans (by simpa only [mul_one] using mul_le_mul hT hx (norm_nonneg _) hK))
        (norm_nonneg _))
    have h₂ : ‖⟪y, T (x - y)⟫_ℂ‖ ≤ K * ‖x - y‖ := by
      refine (norm_inner_le_norm _ _).trans ?_
      simpa only [one_mul] using mul_le_mul hy
        ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))) (norm_nonneg _)
        zero_le_one
    have heq : ⟪x, T x⟫_ℂ - ⟪y, T y⟫_ℂ = ⟪x - y, T x⟫_ℂ + ⟪y, T (x - y)⟫_ℂ := by
      simp only [inner_sub_left, map_sub, inner_sub_right]
      abel
    change ‖⟪x, T x⟫_ℂ - ⟪y, T y⟫_ℂ‖ ≤ _
    exact (congrArg norm heq).le.trans ((norm_add_le _ _).trans
      ((add_le_add h₁ h₂).trans_eq (by change _ = 2 * K * ‖x - y‖; ring)))
  · simpa only [mul_zero] using hnorm.const_mul (2 * K)

/-- The normalized lifted diagonal form of the constant smeared bracket tends to half the
central charge. `module: central-charge-diagnostic.smeared` -/
theorem tendsto_inner_smearedBracket_one [l.NeBot]
    (hW : ∀ s : ℤˣ, @IsMobiusWard ℂ (Module.End ℂ M.dom) _ LieRing.ofAssociativeRing
      LieAlgebra.ofAssociativeAlgebra (M.L s))
    (_hmix : ∀ (s : ℤˣ) (i : ℤ), i ∈ ({-1, 0, 1} : Set ℤ) → ∀ n, ⁅M.L s i, M.L (-s) n⁆ = 0)
    (𝒜 : Set (𝓗 →L[ℂ] 𝓗)) (_h𝒜 : ∀ T, (∀ A ∈ 𝒜, T * A = A * T) → ∃ z : ℂ, T = z • 1)
    (_hloc : ∀ A ∈ 𝒜, M.CoarselyLocal A)
    (c : ℤˣ → ℝ) (hc : ∀ s, @IsVirasoro ℂ (Module.End ℂ M.dom) _ LieRing.ofAssociativeRing
      LieAlgebra.ofAssociativeAlgebra (M.L s) ((c s : ℂ) • 1)) (s : ℤˣ)
    (ξ : M.dom) (hξ : ‖(ξ : 𝓗)‖ = 1) :
    let ξhat i := ((‖M.lifts.lift i ξ‖⁻¹ : ℝ) : ℂ) • M.lifts.lift i ξ
    Tendsto (fun i ↦ ⟪ξhat i, M.smearedBracket i s 1 (ξhat i)⟫_ℂ) l (𝓝 ((c s : ℂ) / 2)) := by
  change Tendsto (fun i ↦ ⟪M.unitLift ξ i, M.smearedBracket i s 1 (M.unitLift ξ i)⟫_ℂ)
    l (𝓝 ((c s : ℂ) / 2))
  obtain ⟨B, _, hBx, hB⟩ := M.exists_tendsto_smearedBracket s (hW s)
  have heq : ⁅M.L s 2, M.L s (-2)⁆ = (4 : ℂ) • M.L s 0 + (1 / 2 : ℂ) • ((c s : ℂ) • 1) := by
    have hl : (((2 : ℤ) : ℂ) - ((-2 : ℤ) : ℂ)) = 4 := by norm_num
    have hz : (2 : ℤ) + (-2) = 0 := by decide
    have hr : (((((2 : ℤ) : ℂ) ^ 3 - ((2 : ℤ) : ℂ)) / 12) *
        (if (2 : ℤ) + (-2) = 0 then 1 else 0)) = 1 / 2 := by norm_num
    have hh := hc s 2 (-2)
    rw [hl, hr, hz] at hh
    exact hh
  have hBξ := hBx ξ
  rw [heq, add_sub_cancel_left, smul_smul (1 / 2 : ℂ)] at hBξ
  simp only [LinearMap.smul_apply, one_apply_eq_self, Submodule.coe_smul, smul_smul] at hBξ
  have hlim : (6 : ℂ) * (∫ x, (1 : C(UnitAddCircle, ℂ)) x) *
      ⟪(ξ : 𝓗), B ξ⟫_ℂ = (c s : ℂ) / 2 := by
    have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
      simpa only [ENNReal.ofReal_one, one_smul] using
        (AddCircle.volume_eq_smul_haarAddCircle (T := 1))
    rw [hvol, hBξ]
    simp only [ContinuousMap.one_apply, integral_const, probReal_univ, one_smul, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hξ]
    norm_num
    ring
  have h := hB 1 ξ ξ
  rw [hlim] at h
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    ← M.S.inner_Λ_left] at h
  simpa only [sub_add_cancel, zero_add] using (M.tendsto_smeared_form_sub s ξ hξ).add h

private def signedOffsets (R : ℕ) : Finset ℤ := (Icc (-(R : ℤ)) R).erase 0

private theorem mem_signedOffsets {R : ℕ} {d : ℤ} :
    d ∈ signedOffsets R ↔ d ≠ 0 ∧ d.natAbs ≤ R := by
  simp only [signedOffsets, mem_erase, mem_Icc]
  omega

private theorem sum_nearby {N R : ℕ} [NeZero N] (hN : 2 * R < N) (t : ZMod N)
    {G : Type*} [AddCommMonoid G] (f : ZMod N → G) :
    ∑ j ∈ univ.filter (fun j : ZMod N ↦ (j - t).valMinAbs ≠ 0 ∧ (j - t).valMinAbs.natAbs ≤ R),
      f j = ∑ d ∈ signedOffsets R, f (t + (d : ZMod N)) := by
  have hval (d : ℤ) (hd : d ∈ signedOffsets R) : ((d : ZMod N)).valMinAbs = d := by
    rw [mem_signedOffsets] at hd
    refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩
    rw [Set.mem_Ioc]
    omega
  refine sum_bij' (fun j _ ↦ (j - t).valMinAbs) (fun d _ ↦ t + (d : ZMod N)) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simpa only [mem_filter, mem_univ, true_and, mem_signedOffsets] using hj
  · intro d hd
    simpa only [mem_filter, mem_univ, true_and, add_sub_cancel_left, hval d hd, mem_signedOffsets]
      using hd
  · intro j _
    rw [ZMod.coe_valMinAbs]
    abel
  · intro d hd
    rw [add_sub_cancel_left, hval d hd]
  · intro j _
    rw [ZMod.coe_valMinAbs]
    congr 1
    abel

private theorem sum_signedOffsets {G : Type*} [AddCommMonoid G] (R : ℕ) (f : ℤ → G) :
    ∑ d ∈ signedOffsets R, f d = ∑ r ∈ Icc 1 R, (f r + f (-(r : ℤ))) := by
  have h : signedOffsets R = (Icc 1 R).image (fun r : ℕ ↦ (r : ℤ)) ∪
      (Icc 1 R).image (fun r : ℕ ↦ -(r : ℤ)) := by
    ext d
    simp only [mem_signedOffsets, mem_union, mem_image, mem_Icc]
    constructor
    · rintro ⟨hd, hR⟩
      rcases lt_or_gt_of_ne hd with hd | hd
      · exact Or.inr ⟨d.natAbs, ⟨by omega, by omega⟩, by omega⟩
      · exact Or.inl ⟨d.natAbs, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨r, ⟨hr, hR⟩, rfl⟩ | ⟨r, ⟨hr, hR⟩, rfl⟩) <;> omega
  have hd : Disjoint ((Icc 1 R).image (fun r : ℕ ↦ (r : ℤ)))
      ((Icc 1 R).image (fun r : ℕ ↦ -(r : ℤ))) := by
    rw [Finset.disjoint_left]
    simp only [mem_image, mem_Icc]
    rintro d ⟨r, ⟨hr, _⟩, heq₁⟩ ⟨t, ⟨ht, _⟩, heq₂⟩
    change (r : ℤ) = d at heq₁
    change -(t : ℤ) = d at heq₂
    omega
  have hpos : Function.Injective (fun r : ℕ ↦ (r : ℤ)) := Int.ofNat_injective
  have hneg : Function.Injective (fun r : ℕ ↦ -(r : ℤ)) := neg_injective.comp hpos
  rw [h, sum_union hd, sum_image hpos.injOn, sum_image hneg.injOn, sum_add_distrib]

private noncomputable def scaledDensity (i : ι) (s : ℤˣ) (j : ZMod (M.N i)) : H i →L[ℂ] H i :=
  ((2 * Real.pi / M.N i : ℝ) : ℂ) • M.density i s j

private noncomputable def commutatorAverage (ξ : M.dom) (i : ι) (s : ℤˣ) (d : ℤ) : ℂ :=
  (M.N i : ℂ)⁻¹ * ∑ t : ZMod (M.N i), ⟪M.unitLift ξ i,
    ⁅M.scaledDensity i s (t + (d : ZMod (M.N i))), M.scaledDensity i s t⁆ (M.unitLift ξ i)⟫_ℂ

private noncomputable def phaseCoeff (i : ι) (s : ℤˣ) (d : ℤ) : ℂ :=
  ((M.N i : ℂ) * (ZMod.stdAddChar (((s : ℤ) * d : ℤ) : ZMod (M.N i)) - 1)) ^ 3 /
    (2 * (Real.pi : ℂ)) ^ 2

private theorem commutatorAverage_neg (ξ : M.dom) (i : ι) (s : ℤˣ) (d : ℤ) :
    M.commutatorAverage ξ i s (-d) = -M.commutatorAverage ξ i s d := by
  simp only [commutatorAverage, ← mul_neg, ← sum_neg_distrib]
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight (-(d : ZMod (M.N i)))) _ _ fun t ↦ ?_
  simp only [Equiv.coe_addRight, Int.cast_neg, add_assoc, neg_add_cancel, add_zero, Ring.lie_def,
    sub_apply, inner_sub_right]
  abel

private theorem norm_commutatorAverage_le (ξ : M.dom) (i : ι) (s : ℤˣ) (d : ℤ) :
    ‖M.commutatorAverage ξ i s d‖ ≤ 2 * (2 * Real.pi * M.C) ^ 2 := by
  have hn : (M.N i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  let K := 2 * Real.pi * M.C
  have hK : 0 ≤ K := mul_nonneg (by positivity) M.C_pos.le
  have hD (j : ZMod (M.N i)) : ‖M.scaledDensity i s j‖ ≤ K := by
    have hpos : 0 ≤ 2 * Real.pi / (M.N i : ℝ) :=
      div_nonneg (by positivity) (Nat.cast_nonneg _)
    rw [scaledDensity, norm_smul, Complex.norm_of_nonneg hpos]
    calc
      _ ≤ (2 * Real.pi / M.N i) * (M.C * M.N i) := by
        gcongr
        exact M.norm_density_le i s j
      _ = K := by dsimp [K]; field_simp
  have ht (t : ZMod (M.N i)) : ‖⟪M.unitLift ξ i,
      ⁅M.scaledDensity i s (t + (d : ZMod (M.N i))), M.scaledDensity i s t⁆ (M.unitLift ξ i)⟫_ℂ‖ ≤
      2 * K ^ 2 := by
    let x := M.unitLift ξ i
    let A := M.scaledDensity i s (t + (d : ZMod (M.N i)))
    let B := M.scaledDensity i s t
    have hx : ‖x‖ ≤ 1 := M.norm_unitLift_le ξ i
    have hb : ‖⁅A, B⁆‖ ≤ 2 * K ^ 2 := by
      rw [Ring.lie_def]
      calc
        _ ≤ ‖A * B‖ + ‖B * A‖ := norm_sub_le _ _
        _ ≤ ‖A‖ * ‖B‖ + ‖B‖ * ‖A‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ K * K + K * K := by gcongr <;> apply hD
        _ = _ := by ring
    calc
      _ ≤ ‖x‖ * ‖⁅A, B⁆ x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖⁅A, B⁆‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ 1 * (2 * K ^ 2 * 1) := by gcongr
      _ = _ := by simp
  rw [commutatorAverage, norm_mul, norm_inv, Complex.norm_natCast]
  change _ ≤ 2 * K ^ 2
  calc
    _ ≤ (M.N i : ℝ)⁻¹ * ∑ _t : ZMod (M.N i), (2 * K ^ 2) := by
      gcongr
      exact (norm_sum_le _ _).trans (sum_le_sum fun t _ ↦ ht t)
    _ = _ := by simp [ZMod.card, ← mul_assoc, inv_mul_cancel₀ hn]

private theorem smeared_form_eq_sum_offsets (ξ : M.dom) (i : ι) (s : ℤˣ)
    (hN : 2 * M.R < M.N i) (hR : CommRange M.R (M.density i s) (M.density i s)) :
    ⟪M.unitLift ξ i, M.smearedBracket i s 1 (M.unitLift ξ i)⟫_ℂ =
      ∑ d ∈ signedOffsets M.R, M.phaseCoeff i s d * M.commutatorAverage ξ i s d := by
  let x := M.unitLift ξ i
  let w (d : ZMod (M.N i)) :=
    (ZMod.stdAddChar (((s : ℤ) : ZMod (M.N i)) * d) - 1) ^ 3
  let F (j t : ZMod (M.N i)) := w (j - t) * ⟪x, ⁅M.density i s j, M.density i s t⁆ x⟫_ℂ
  have hform : ⟪x, M.smearedBracket i s 1 x⟫_ℂ = ∑ j, ∑ t, F j t := by
    simp only [smearedBracket, ContinuousMap.one_apply, one_mul, sum_apply, inner_sum, smul_apply,
      inner_smul_right, F, w]
  rw [hform, sum_comm]
  calc
    _ = ∑ t : ZMod (M.N i), ∑ d ∈ signedOffsets M.R, F (t + (d : ZMod (M.N i))) t := by
      refine sum_congr rfl fun t _ ↦ ?_
      rw [← sum_nearby hN t (fun j ↦ F j t)]
      symm
      refine sum_subset (filter_subset _ _) fun j _ hj ↦ ?_
      simp only [mem_filter, mem_univ, true_and, not_and_or, not_not] at hj
      rcases hj with hj | hj
      · rw [ZMod.valMinAbs_eq_zero] at hj
        simp [F, w, hj]
      · simp [F, hR j t (lt_of_not_ge hj)]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ ↦ ?_
      have hn : (M.N i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
      have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      simp only [F, phaseCoeff, commutatorAverage, add_sub_cancel_left, ← mul_assoc, mul_sum]
      refine sum_congr rfl fun t _ ↦ ?_
      simp only [scaledDensity, Ring.lie_def, smul_mul_smul_comm, ← smul_sub, smul_apply,
        inner_smul_right, w]
      push_cast
      field_simp
      ring

private theorem tendsto_phaseCoeff (s : ℤˣ) (d : ℤ) :
    Tendsto (fun i ↦ M.phaseCoeff i s d) l
      (𝓝 (-2 * (Real.pi : ℂ) * Complex.I * (s : ℤ) * (d : ℂ) ^ 3)) := by
  let α : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (((s : ℤ) * d : ℤ) : ℂ)
  have hN : Tendsto (fun i ↦ (M.N i : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp M.tendsto_N
  have hzero : Tendsto (fun i ↦ (M.N i : ℂ)⁻¹) l (𝓝 0) := by
    have hi : Tendsto (fun i ↦ (M.N i : ℝ)⁻¹) l (𝓝 0) := hN.inv_tendsto_atTop
    simpa only [Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_zero] using
      Filter.tendsto_ofReal_iff.mpr hi
  have hpunctured : Tendsto (fun i ↦ (M.N i : ℂ)⁻¹) l (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hzero, Eventually.of_forall fun i ↦ ?_⟩
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne (M.N i)))
  have hderiv : HasDerivAt (fun z : ℂ ↦ Complex.exp (α * z)) α 0 := by
    simpa [Function.comp_def] using
      (Complex.hasDerivAt_exp (α * 0)).comp 0 ((hasDerivAt_id (0 : ℂ)).const_mul α)
  have hslope := ((hderiv.tendsto_slope.comp hpunctured).pow 3).div_const
    ((2 * (Real.pi : ℂ)) ^ 2)
  have hα : α ^ 3 / (2 * (Real.pi : ℂ)) ^ 2 =
      -2 * (Real.pi : ℂ) * Complex.I * (s : ℤ) * (d : ℂ) ^ 3 := by
    have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq, neg_one_mul]
    rcases Int.isUnit_eq_one_or s.isUnit with hs | hs
    all_goals
      dsimp [α]
      rw [hs]
      push_cast
      simp only [mul_pow, hI]
      field_simp
  simpa only [Function.comp_apply, slope_def_field, sub_zero, mul_zero, Complex.exp_zero,
    div_inv_eq_mul, ← div_eq_mul_inv, ← ZMod.stdAddChar_coe, mul_comm (ZMod.stdAddChar _ - 1),
    hα, α, phaseCoeff] using hslope

private theorem tendsto_smeared_sub_commutatorAverage
    (s : ℤˣ) (ξ : M.dom) :
    Tendsto (fun i ↦ 2 * ⟪M.unitLift ξ i, M.smearedBracket i s 1 (M.unitLift ξ i)⟫_ℂ -
      (-8 * (Real.pi : ℂ) * Complex.I * (s : ℤ) *
        ∑ r ∈ Icc 1 M.R, (r : ℂ) ^ 3 * M.commutatorAverage ξ i s r)) l (𝓝 0) := by
  let p (d : ℤ) : ℂ := -2 * (Real.pi : ℂ) * Complex.I * (s : ℤ) * (d : ℂ) ^ 3
  have hp (d : ℤ) : Tendsto (fun i ↦ ‖M.phaseCoeff i s d - p d‖) l (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (M.tendsto_phaseCoeff s d)
  have hterm (d : ℤ) :
      Tendsto (fun i ↦ (M.phaseCoeff i s d - p d) * M.commutatorAverage ξ i s d) l (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun i ↦ ‖M.phaseCoeff i s d - p d‖ *
      (2 * (2 * Real.pi * M.C) ^ 2)) (Eventually.of_forall fun i ↦ ?_) ?_
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (M.norm_commutatorAverage_le ξ i s d) (norm_nonneg _)
    · simpa only [zero_mul] using (hp d).mul_const (2 * (2 * Real.pi * M.C) ^ 2)
  have hsum : Tendsto (fun i ↦ ∑ d ∈ signedOffsets M.R,
      (M.phaseCoeff i s d - p d) * M.commutatorAverage ξ i s d) l (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finsetSum (signedOffsets M.R) (fun d _ ↦ hterm d)
  have heq (i : ι) : 2 * (∑ d ∈ signedOffsets M.R, p d * M.commutatorAverage ξ i s d) =
      -8 * (Real.pi : ℂ) * Complex.I * (s : ℤ) *
        ∑ r ∈ Icc 1 M.R, (r : ℂ) ^ 3 * M.commutatorAverage ξ i s r := by
    rw [sum_signedOffsets, mul_sum, mul_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    simp only [commutatorAverage_neg, p, Int.cast_neg, Int.cast_natCast]
    ring
  refine Tendsto.congr' ?_ (by simpa only [mul_zero] using hsum.const_mul (2 : ℂ))
  filter_upwards [M.eventually_two_mul_lt, M.eventually_commRange] with i hi hR
  simp only [sub_mul, sum_sub_distrib, mul_sub, heq,
    M.smeared_form_eq_sum_offsets ξ i s hi (hR s s)]

/-- The positive offsets of the scaled local commutators recover the central charge.
`module: central-charge-diagnostic.commutators` -/
theorem tendsto_commutator_average [l.NeBot]
    (hW : ∀ s : ℤˣ, @IsMobiusWard ℂ (Module.End ℂ M.dom) _ LieRing.ofAssociativeRing
      LieAlgebra.ofAssociativeAlgebra (M.L s))
    (hmix : ∀ (s : ℤˣ) (i : ℤ), i ∈ ({-1, 0, 1} : Set ℤ) → ∀ n, ⁅M.L s i, M.L (-s) n⁆ = 0)
    (𝒜 : Set (𝓗 →L[ℂ] 𝓗)) (h𝒜 : ∀ T, (∀ A ∈ 𝒜, T * A = A * T) → ∃ z : ℂ, T = z • 1)
    (hloc : ∀ A ∈ 𝒜, M.CoarselyLocal A)
    (c : ℤˣ → ℝ) (hc : ∀ s, @IsVirasoro ℂ (Module.End ℂ M.dom) _ LieRing.ofAssociativeRing
      LieAlgebra.ofAssociativeAlgebra (M.L s) ((c s : ℂ) • 1)) (s : ℤˣ)
    (ξ : M.dom) (hξ : ‖(ξ : 𝓗)‖ = 1) :
    let ξhat i := ((‖M.lifts.lift i ξ‖⁻¹ : ℝ) : ℂ) • M.lifts.lift i ξ
    let h i (j : ZMod (M.N i)) := ((2 * Real.pi / M.N i : ℝ) : ℂ) • M.density i s j
    Tendsto (fun i ↦ -8 * (Real.pi : ℂ) * Complex.I * (s : ℤ) * ∑ r ∈ Icc 1 M.R, (r : ℂ) ^ 3 *
      ((M.N i : ℂ)⁻¹ * ∑ t : ZMod (M.N i), ⟪ξhat i, ⁅h i (t + r), h i t⁆ (ξhat i)⟫_ℂ))
      l (𝓝 (c s : ℂ)) := by
  have h := (M.tendsto_inner_smearedBracket_one hW hmix 𝒜 h𝒜 hloc c hc s ξ hξ).const_mul (2 : ℂ)
  have hc' : (2 : ℂ) * ((c s : ℂ) / 2) = c s := by ring
  rw [hc'] at h
  have hdiff := M.tendsto_smeared_sub_commutatorAverage s ξ
  simpa only [unitLift, commutatorAverage, scaledDensity, Int.cast_natCast, sub_sub_cancel,
    sub_zero] using h.sub hdiff

end CftAnyons.LocalModeSystem
