/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.DensePointwiseLimit
public import CftAnyons.Results.Limits.BracketDifferences
public import CftAnyons.Results.Limits.WardCubic
public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Weak limits of smeared lattice brackets

A uniform bound on the cubic phase difference and convergence on Fourier characters give
weak convergence for continuous test functions. The zero Fourier mode supplies the
bounded extension of the central term.
-/

@[expose] public section

open Filter Finset Function MeasureTheory fwdDiff
open scoped InnerProduct InnerProductSpace Topology

namespace CftAnyons.LocalModeSystem

variable {ι : Type*} {l : Filter ι} {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)] {𝓗 : Type*}
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
  (M : LocalModeSystem l H 𝓗)

private noncomputable def bracketBound : ℝ := 4 * M.R * M.C ^ 2 * (2 * Real.pi * M.R) ^ 3

private theorem bracketBound_nonneg : 0 ≤ M.bracketBound := by
  unfold bracketBound
  positivity

private noncomputable def smearLinear (i : ι) (s : ℤˣ) :
    C(UnitAddCircle, ℂ) →ₗ[ℂ] (H i →L[ℂ] H i) where
  toFun := M.smearedBracket i s
  map_add' g h := by
    simp [smearedBracket, add_mul, add_smul, sum_add_distrib]
  map_smul' c g := by
    simp [smearedBracket, mul_assoc, mul_smul, smul_sum]

/-- The smeared brackets are eventually uniformly bounded by a multiple of the sup norm.
`module: local-average-limit.bound` -/
theorem norm_smearedBracket_le (s : ℤˣ) :
    ∀ᶠ i in l, ∀ g : C(UnitAddCircle, ℂ),
      ‖M.smearedBracket i s g‖ ≤ 4 * M.R * M.C ^ 2 * (2 * Real.pi * M.R) ^ 3 * ‖g‖ := by
  filter_upwards [M.eventually_commRange] with i hi g
  let S := M.smearLinear i s
  change ‖S g‖ ≤ M.bracketBound * ‖g‖
  by_cases hg : g = 0
  · simp [hg]
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
  let g' := ((‖g‖ : ℂ)⁻¹) • g
  have hg' (x : UnitAddCircle) : ‖g' x‖ ≤ 1 := by
    simpa [g', norm_mul, norm_inv, abs_of_nonneg hgn.le, inv_mul_cancel₀ hgn.ne']
      using mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm g x)
        (inv_nonneg.mpr hgn.le)
  have h := norm_sum_commutator_phase_le (M.density i s) (M.density i s) (M.C * M.N i)
    (M.norm_density_le i s) (M.norm_density_le i s) (hi s s) (s : ℤ)
    (Int.isUnit_eq_one_or s.isUnit) 3 (by decide) (fun _ t ↦ g' (ZMod.toAddCircle t))
    (fun _ t ↦ hg' (ZMod.toAddCircle t))
  simp only [← Ring.lie_def] at h
  change ‖S g'‖ ≤ _ at h
  have hN : (M.N i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hb : ‖S g'‖ ≤ M.bracketBound := by
    refine h.trans_eq ?_
    unfold bracketBound
    field_simp
  have heq : g = (‖g‖ : ℂ) • g' := by
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hgn.ne'), one_smul]
  calc
    ‖S g‖ = ‖g‖ * ‖S g'‖ := by conv_lhs => rw [heq, map_smul, norm_smul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hgn.le]
    _ ≤ _ := by rw [mul_comm]; gcongr

private theorem smearLinear_apply (i : ι) (s : ℤˣ) (g : C(UnitAddCircle, ℂ)) :
    M.smearLinear i s g = M.smearedBracket i s g := rfl

private theorem fourier_toAddCircle {N : ℕ} [NeZero N] (k : ℤ) (t : ZMod N) :
    fourier k (ZMod.toAddCircle t) = ZMod.stdAddChar ((k : ZMod N) * t) := by
  rw [← zsmul_eq_mul]
  have h (u : ZMod N) : ZMod.stdAddChar u = fourier (T := 1) 1 (ZMod.toAddCircle u) := by
    simp only [ZMod.stdAddChar_apply, ZMod.toCircle, AddChar.compAddMonoidHom_apply,
      fourier_apply, one_zsmul]
    rfl
  rw [h, (ZMod.toAddCircle (N := N)).map_zsmul]
  simp only [fourier_apply, one_zsmul]

/-- On a Fourier character, the smeared bracket is the third forward difference of the
lattice mode bracket at fixed total index. `module: local-average-limit.lattice_third_diff` -/
theorem smearedBracket_fourier (s : ℤˣ) (k : ℤ) :
    ∀ᶠ i in l, M.smearedBracket i s (fourier (s * k)) =
      ((Δ_[1])^[3] (fun m : ℤ ↦ ⁅M.mode i s m, M.mode i s (k - m)⁆)) 0 := by
  refine Eventually.of_forall fun i ↦ ?_
  let z (x : ZMod (M.N i) × ZMod (M.N i)) :=
    ZMod.stdAddChar (((s : ℤ) : ZMod (M.N i)) * (x.1 - x.2))
  let w (t : ZMod (M.N i)) := ZMod.stdAddChar ((((s : ℤ) * k : ℤ) : ZMod (M.N i)) * t)
  have heq : (fun m ↦ ⁅M.mode i s m, M.mode i s (k - m)⁆) =
      fun m : ℤ ↦ ∑ x, z x ^ m • (w x.2 • ⁅M.density i s x.1, M.density i s x.2⁆) := by
    funext m
    rw [latticeMode_lie, ← Finset.univ_product_univ, Finset.sum_product]
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun t _ ↦ ?_
    have hphase : (((s : ℤ) * m : ℤ) : ZMod (M.N i)) * j +
        (((s : ℤ) * (k - m) : ℤ) : ZMod (M.N i)) * t =
        m • (((s : ℤ) : ZMod (M.N i)) * (j - t)) + (((s : ℤ) * k : ℤ) : ZMod (M.N i)) * t := by
      rw [zsmul_eq_mul]
      push_cast
      ring
    simp only [hphase, z, w, AddChar.map_add_eq_mul, ZMod.stdAddChar_apply,
      AddChar.map_zsmul_eq_zpow, smul_smul]
  rw [heq, fwdDiff_iter_sum_zpow_smul z (fun x ↦ Circle.coe_ne_zero _),
    ← Finset.univ_product_univ, Finset.sum_product]
  simp only [smearedBracket, fourier_toAddCircle, zpow_zero, one_mul, smul_smul, z, w]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun t _ ↦ by rw [mul_comm]

private noncomputable def centralCoeff (s : ℤˣ) : Module.End ℂ M.dom :=
  (6 : ℂ)⁻¹ • (⁅M.L s 2, M.L s (-2)⁆ - (4 : ℂ) • M.L s 0)

private theorem tendsto_inner_smearedBracket_fourier [l.NeBot] (s : ℤˣ)
    (hW : @IsMobiusWard ℂ (Module.End ℂ M.dom) _ LieRing.ofAssociativeRing
      LieAlgebra.ofAssociativeAlgebra (M.L s)) (k : ℤ) (η ξ : M.dom) :
    Tendsto (fun i ↦ ⟪M.lifts.lift i η,
      M.smearedBracket i s (fourier (s * k)) (M.lifts.lift i ξ)⟫_ℂ)
      l (𝓝 ⟪(η : 𝓗), (if k = 0 then (6 : ℂ) • M.centralCoeff s else 0) ξ⟫_ℂ) := by
  let : LieRing (Module.End ℂ M.dom) := LieRing.ofAssociativeRing
  have hthird := fwdDiff_three_lie_bracket_of_mobiusWard (M.L s) hW
    (fun k m ↦ (M.fwdDiff_four_bracket s k m).1) k
  rw [← show _ = (if k = 0 then (6 : ℂ) • M.centralCoeff s else 0) from hthird]
  refine Tendsto.congr' (f₁ := fun i ↦ ⟪M.lifts.lift i η,
    ((Δ_[1])^[3] (fun m ↦ ⁅M.mode i s m, M.mode i s (k - m)⁆)) 0
      (M.lifts.lift i ξ)⟫_ℂ) ?_ ?_
  · filter_upwards [M.smearedBracket_fourier s k] with i hi
    rw [hi]
  · suffices ∀ (p : ℕ) (m : ℤ), Tendsto (fun i ↦ ⟪M.lifts.lift i η,
        ((Δ_[1])^[p] (fun m ↦ ⁅M.mode i s m, M.mode i s (k - m)⁆)) m
          (M.lifts.lift i ξ)⟫_ℂ)
        l (𝓝 ⟪(η : 𝓗), ((Δ_[1])^[p] (fun m ↦ ⁅M.L s m, M.L s (k - m)⁆)) m ξ⟫_ℂ) from
      this 3 0
    intro p
    induction p with
    | zero => exact fun m ↦ M.tendsto_inner_bracket s s m (k - m) η ξ
    | succ p ih =>
      intro m
      simpa only [iterate_succ_apply', fwdDiff, sub_apply, LinearMap.sub_apply,
        Submodule.coe_sub, inner_sub_right] using (ih (m + 1)).sub (ih m)

private theorem norm_inner_apply_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) (x y : E) : ‖⟪x, T y⟫_ℂ‖ ≤ ‖x‖ * (‖T‖ * ‖y‖) :=
  (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (T.le_opNorm y) (norm_nonneg x))

private theorem norm_centralCoeff_apply_le [l.NeBot] (s : ℤˣ)
    (hW : @IsMobiusWard ℂ (Module.End ℂ M.dom) _ LieRing.ofAssociativeRing
      LieAlgebra.ofAssociativeAlgebra (M.L s)) (ξ : M.dom) :
    ‖(M.centralCoeff s ξ : 𝓗)‖ ≤ M.bracketBound / 6 * ‖(ξ : 𝓗)‖ := by
  let η := M.centralCoeff s ξ
  have h := (M.tendsto_inner_smearedBracket_fourier s hW 0 η ξ).norm
  have hlim : ‖⟪(η : 𝓗), (6 : ℂ) • (η : 𝓗)⟫_ℂ‖ = 6 * ‖(η : 𝓗)‖ ^ 2 := by
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, norm_mul, Complex.norm_ofNat]
    congr 1
    rw [norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
  rw [mul_zero, ite_eq_left (show (0 : ℤ) = 0 by rfl)] at h
  change Tendsto _ l (𝓝 ‖⟪(η : 𝓗), (6 : ℂ) • (η : 𝓗)⟫_ℂ‖) at h
  rw [hlim] at h
  have h' := (M.S.tendsto_norm_lift M.lifts η).mul
    ((tendsto_const_nhds (x := M.bracketBound)).mul (M.S.tendsto_norm_lift M.lifts ξ))
  have hle := le_of_tendsto_of_tendsto h h' (by
    filter_upwards [M.norm_smearedBracket_le s] with i hi
    have hg : (fourier (0 : ℤ) : C(UnitAddCircle, ℂ)) = 1 := by ext x; exact fourier_zero
    refine (norm_inner_apply_le _ _ _).trans ?_
    simpa [hg, bracketBound] using
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hi (fourier (0 : ℤ))) (norm_nonneg (M.lifts.lift i ξ)))
        (norm_nonneg (M.lifts.lift i η)))
  change ‖(η : 𝓗)‖ ≤ _
  rcases (norm_nonneg (η : 𝓗)).eq_or_lt with hzero | hpos
  · rw [← hzero]
    exact mul_nonneg (div_nonneg M.bracketBound_nonneg (by norm_num)) (norm_nonneg _)
  · apply (mul_le_mul_iff_right₀ hpos).mp
    nlinarith only [hle]

private theorem volume_unitAddCircle :
    (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  simpa only [ENNReal.ofReal_one, one_smul] using (AddCircle.volume_eq_smul_haarAddCircle (T := 1))

private theorem norm_integral_le (g : C(UnitAddCircle, ℂ)) : ‖∫ x, g x‖ ≤ ‖g‖ := by
  rw [volume_unitAddCircle]
  simpa using norm_integral_le_of_norm_le_const (μ := AddCircle.haarAddCircle)
    (Eventually.of_forall (ContinuousMap.norm_coe_le_norm g))

private theorem integrable_test (g : C(UnitAddCircle, ℂ)) : Integrable g :=
  g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem integral_fourier (n : ℤ) :
    (∫ x : UnitAddCircle, fourier n x) = if n = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := 1) n) 0
  rw [volume_unitAddCircle]
  simpa [fourierCoeff, fourier_zero, Pi.single_apply, eq_comm] using h

private theorem tendsto_sub_lift_form (s : ℤˣ) (g : C(UnitAddCircle, ℂ)) (η ξ : M.dom) :
    Tendsto (fun i ↦
      ⟪M.S.Λ i η, M.smearedBracket i s g (M.S.Λ i ξ)⟫_ℂ -
      ⟪M.lifts.lift i η, M.smearedBracket i s g (M.lifts.lift i ξ)⟫_ℂ) l (𝓝 0) := by
  let T i := M.smearedBracket i s g
  let K := M.bracketBound * ‖g‖
  have hη := M.S.tendsto_comparison_sub_lift M.lifts η
  have hξ := M.S.tendsto_comparison_sub_lift M.lifts ξ
  have hK : 0 ≤ K := mul_nonneg M.bracketBound_nonneg (norm_nonneg _)
  have h₁ : Tendsto (fun i ↦ ⟪M.S.Λ i η - M.lifts.lift i η, T i (M.S.Λ i ξ)⟫_ℂ)
      l (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun i ↦ ‖M.S.Λ i η - M.lifts.lift i η‖ *
      (K * ‖(ξ : 𝓗)‖)) ?_ ?_
    · filter_upwards [M.norm_smearedBracket_le s] with i hi
      refine (norm_inner_apply_le _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact mul_le_mul (hi g) (M.S.toStageComparison.norm_Λ_apply_le i ξ) (norm_nonneg _) hK
    · simpa only [zero_mul] using hη.mul_const (K * ‖(ξ : 𝓗)‖)
  have h₂ : Tendsto (fun i ↦ ⟪M.lifts.lift i η, T i (M.S.Λ i ξ - M.lifts.lift i ξ)⟫_ℂ)
      l (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun i ↦ ‖M.lifts.lift i η‖ *
      (K * ‖M.S.Λ i ξ - M.lifts.lift i ξ‖)) ?_ ?_
    · filter_upwards [M.norm_smearedBracket_le s] with i hi
      exact (norm_inner_apply_le _ _ _).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hi g) (norm_nonneg _))
          (norm_nonneg _))
    · simpa only [mul_zero] using (M.S.tendsto_norm_lift M.lifts η).mul (hξ.const_mul K)
  convert h₁.add h₂ using 1
  · ext i
    simp only [inner_sub_left, map_sub, inner_sub_right, T]
    abel
  · simp

private theorem tendsto_smearedBracket_of_dense [l.NeBot] (s : ℤˣ)
    (hW : @IsMobiusWard ℂ (Module.End ℂ M.dom) _ LieRing.ofAssociativeRing
      LieAlgebra.ofAssociativeAlgebra (M.L s))
    (B : 𝓗 →L[ℂ] 𝓗) (hB : ‖B‖ ≤ M.bracketBound / 6)
    (hB_apply : ∀ ξ : M.dom, B ξ = (M.centralCoeff s ξ : 𝓗)) :
    ∀ (g : C(UnitAddCircle, ℂ)) (η ξ : 𝓗),
      Tendsto (fun i ↦ ⟪M.S.Λ i η, M.smearedBracket i s g (M.S.Λ i ξ)⟫_ℂ)
        l (𝓝 (6 * (∫ x, g x) * ⟪η, B ξ⟫_ℂ)) := by
  let K := M.bracketBound
  let Φ (i : ι) (g : C(UnitAddCircle, ℂ)) (η ξ : 𝓗) :=
    ⟪M.S.Λ i η, M.smearedBracket i s g (M.S.Λ i ξ)⟫_ℂ - 6 * (∫ x, g x) * ⟪η, B ξ⟫_ℂ
  have hK : 0 ≤ K := M.bracketBound_nonneg
  have hΦ : ∀ᶠ i in l, ∀ g η ξ, ‖Φ i g η ξ‖ ≤ 2 * K * ‖g‖ * ‖η‖ * ‖ξ‖ := by
    filter_upwards [M.norm_smearedBracket_le s] with i hi g η ξ
    have hc := M.S.toStageComparison.norm_Λ_apply_le i
    have h₁ : ‖⟪M.S.Λ i η, M.smearedBracket i s g (M.S.Λ i ξ)⟫_ℂ‖ ≤
        ‖η‖ * (K * ‖g‖ * ‖ξ‖) := by
      refine (norm_inner_apply_le _ _ _).trans ?_
      exact mul_le_mul (hc η) (mul_le_mul (hi g) (hc ξ) (norm_nonneg _)
        (mul_nonneg hK (norm_nonneg _))) (by positivity) (norm_nonneg _)
    have h₂ : ‖(6 : ℂ) * (∫ x, g x) * ⟪η, B ξ⟫_ℂ‖ ≤
        6 * ‖g‖ * (‖η‖ * (K / 6 * ‖ξ‖)) := by
      simp only [norm_mul, Complex.norm_ofNat]
      have := norm_inner_apply_le B η ξ
      gcongr
      · exact norm_integral_le g
      · exact this.trans (by gcongr)
    exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have hg (i : ι) (g g' : C(UnitAddCircle, ℂ)) (η ξ : 𝓗) :
      Φ i g η ξ - Φ i g' η ξ = Φ i (g - g') η ξ := by
    change _ = ⟪M.S.Λ i η, M.smearLinear i s (g - g') (M.S.Λ i ξ)⟫_ℂ - _
    simp only [Φ, map_sub, sub_apply, inner_sub_right, ContinuousMap.coe_sub, Pi.sub_apply,
      integral_sub (integrable_test g) (integrable_test g'), mul_sub, sub_mul, smearLinear_apply]
    abel
  have hη (i : ι) (g : C(UnitAddCircle, ℂ)) (η η' ξ : 𝓗) :
      Φ i g η ξ - Φ i g η' ξ = Φ i g (η - η') ξ := by
    simp only [Φ, map_sub, inner_sub_left, mul_sub]
    abel
  have hξ (i : ι) (g : C(UnitAddCircle, ℂ)) (η ξ ξ' : 𝓗) :
      Φ i g η ξ - Φ i g η ξ' = Φ i g η (ξ - ξ') := by
    simp only [Φ, map_sub, inner_sub_right, mul_sub]
    abel
  have hfourier (k : ℤ) (η ξ : M.dom) :
      Tendsto (fun i ↦ Φ i (fourier ((s : ℤ) * k)) η ξ) l (𝓝 0) := by
    have h := (M.tendsto_sub_lift_form s (fourier ((s : ℤ) * k)) η ξ).add
      (M.tendsto_inner_smearedBracket_fourier s hW k η ξ)
    have hconv : Tendsto
        (fun i ↦ ⟪M.S.Λ i η, M.smearedBracket i s (fourier (s * k)) (M.S.Λ i ξ)⟫_ℂ)
        l (𝓝 ⟪(η : 𝓗), (if k = 0 then (6 : ℂ) • M.centralCoeff s else 0) ξ⟫_ℂ) := by
      simpa only [sub_add_cancel, zero_add] using h
    have hz : (s : ℤ) * k = 0 ↔ k = 0 := by simp [s.ne_zero]
    have heq : ⟪(η : 𝓗), (if k = 0 then (6 : ℂ) • M.centralCoeff s else 0) ξ⟫_ℂ =
        6 * (∫ x : UnitAddCircle, fourier (s * k) x) * ⟪(η : 𝓗), B ξ⟫_ℂ := by
      rw [hB_apply]
      simp only [integral_fourier, hz]
      split_ifs <;> simp [inner_smul_right]
    rw [heq] at hconv
    simpa only [Φ, sub_self] using hconv.sub
      (tendsto_const_nhds (x := 6 * (∫ x : UnitAddCircle, fourier (s * k) x) * ⟪(η : 𝓗), B ξ⟫_ℂ))
  let P := Submodule.span ℂ (Set.range (@fourier 1))
  have hP : Dense (P : Set C(UnitAddCircle, ℂ)) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    exact span_fourier_closure_eq_top
  have hpoly (g : C(UnitAddCircle, ℂ)) (hgP : g ∈ P) (η ξ : M.dom) :
      Tendsto (fun i ↦ Φ i g η ξ) l (𝓝 0) := by
    induction hgP using Submodule.span_induction with
    | mem g hm =>
      obtain ⟨n, rfl⟩ := hm
      obtain hs | hs := Int.isUnit_eq_one_or s.isUnit
      · simpa only [hs, one_mul] using hfourier n η ξ
      · simpa only [hs, neg_mul, one_mul, neg_neg] using hfourier (-n) η ξ
    | zero => simp [Φ, ← show M.smearLinear _ s 0 = M.smearedBracket _ s 0 from rfl]
    | add g g' _ _ hg hg' =>
      have hadd i : Φ i (g + g') η ξ = Φ i g η ξ + Φ i g' η ξ := by
        change ⟪M.S.Λ i η, M.smearLinear i s (g + g') (M.S.Λ i ξ)⟫_ℂ - _ = _
        simp only [map_add, add_apply, inner_add_right, ContinuousMap.coe_add, Pi.add_apply,
          integral_add (integrable_test g) (integrable_test g'), mul_add, add_mul, Φ,
          smearLinear_apply]
        abel
      simpa only [hadd, add_zero] using hg.add hg'
    | smul a g _ h =>
      have hsmul i : Φ i (a • g) η ξ = a * Φ i g η ξ := by
        change ⟪M.S.Λ i η, M.smearLinear i s (a • g) (M.S.Λ i ξ)⟫_ℂ - _ = _
        simp only [Φ, map_smul, smul_apply, inner_smul_right, ContinuousMap.coe_smul, Pi.smul_apply,
          smearLinear_apply, smul_eq_mul, integral_const_mul, mul_sub]
        ring
      simpa only [hsmul, mul_zero] using h.const_mul a
  have htest (g : C(UnitAddCircle, ℂ)) (η ξ : M.dom) :
      Tendsto (fun i ↦ Φ i g η ξ) l (𝓝 0) := by
    refine hP.tendsto_nhds_const_of_eventually_dist_le
      (K := 2 * K * ‖(η : 𝓗)‖ * ‖(ξ : 𝓗)‖) (by positivity) ?_
      (fun g hg ↦ hpoly g hg η ξ) g
    filter_upwards [hΦ] with i hi g g'
    rw [dist_eq_norm, hg, dist_eq_norm]
    exact (hi (g - g') η ξ).trans_eq (by ring)
  have hleft (g : C(UnitAddCircle, ℂ)) (η : 𝓗) (ξ : M.dom) :
      Tendsto (fun i ↦ Φ i g η ξ) l (𝓝 0) := by
    refine M.lifts.dense_dom.tendsto_nhds_const_of_eventually_dist_le
      (f := fun i η ↦ Φ i g η ξ) (K := 2 * K * ‖g‖ * ‖(ξ : 𝓗)‖) (by positivity) ?_
      (fun η hη ↦ htest g ⟨η, hη⟩ ξ) η
    filter_upwards [hΦ] with i hi η η'
    rw [dist_eq_norm, hη, dist_eq_norm]
    exact (hi g (η - η') ξ).trans_eq (by ring)
  intro g η ξ
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hright : Tendsto (fun i ↦ Φ i g η ξ) l (𝓝 0) := by
    refine M.lifts.dense_dom.tendsto_nhds_const_of_eventually_dist_le
      (f := fun i ξ ↦ Φ i g η ξ) (K := 2 * K * ‖g‖ * ‖η‖) (by positivity) ?_
      (fun ξ hξ ↦ hleft g η ⟨ξ, hξ⟩) ξ
    filter_upwards [hΦ] with i hi ξ ξ'
    rw [dist_eq_norm, hξ, dist_eq_norm]
    exact hi g η (ξ - ξ')
  simpa only [Φ, norm_zero] using hright.norm

/-- Smeared brackets have weak operator limits proportional to the circle average of the test
function. The proportionality operator extends the central coefficient on the common domain.
`module: local-average-limit.limit` -/
theorem exists_tendsto_smearedBracket [l.NeBot] (s : ℤˣ)
    (hW : @IsMobiusWard ℂ (Module.End ℂ M.dom) _ LieRing.ofAssociativeRing
      LieAlgebra.ofAssociativeAlgebra (M.L s)) :
    ∃ B : 𝓗 →L[ℂ] 𝓗, ‖B‖ ≤ 4 * M.R * M.C ^ 2 * (2 * Real.pi * M.R) ^ 3 / 6 ∧
      (∀ ξ : M.dom, B ξ =
        (6 : ℂ)⁻¹ • ((⁅M.L s 2, M.L s (-2)⁆ - (4 : ℂ) • M.L s 0) ξ : 𝓗)) ∧
      ∀ (g : C(UnitAddCircle, ℂ)) (η ξ : 𝓗),
        Tendsto (fun i ↦ ⟪η, ((M.S.J i).toContinuousLinearMap ∘L
          M.smearedBracket i s g ∘L M.S.Λ i) ξ⟫_ℂ) l
          (𝓝 (6 * (∫ x, g x) * ⟪η, B ξ⟫_ℂ)) := by
  let f := M.dom.subtype.comp (M.centralCoeff s)
  let B := f.extendOfNorm M.dom.subtype
  have hd : DenseRange M.dom.subtype := M.lifts.dense_dom.denseRange_val
  have hb : ∀ ξ : M.dom, ‖f ξ‖ ≤ M.bracketBound / 6 * ‖M.dom.subtype ξ‖ :=
    M.norm_centralCoeff_apply_le s hW
  have hB := LinearMap.opNorm_extendOfNorm_le hd
    (div_nonneg M.bracketBound_nonneg (by norm_num : (0 : ℝ) ≤ 6)) hb
  have hBx (ξ : M.dom) : B ξ = (M.centralCoeff s ξ : 𝓗) :=
    LinearMap.extendOfNorm_eq hd ⟨_, hb⟩ ξ
  refine ⟨B, hB, hBx, fun g η ξ ↦ ?_⟩
  simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    ← M.S.inner_Λ_left] using M.tendsto_smearedBracket_of_dense s hW B hB hBx g η ξ

end CftAnyons.LocalModeSystem
