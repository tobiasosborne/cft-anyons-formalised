/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ExtendedTraceNorm
public import CftAnyons.Defs.SectorSpins
public import CftAnyons.Defs.TraceNorm
import CftAnyons.ForMathlib.ExponentialShift
import CftAnyons.ForMathlib.HeatContraction
import CftAnyons.ForMathlib.IsometryCompression
import CftAnyons.ForMathlib.LoewnerForm
import CftAnyons.ForMathlib.PartialIsometryCode
import CftAnyons.Results.Carrier.TraceNorm
import CftAnyons.Results.Limits.ExtendedTraceNorm

/-!
# Heat of the spins of a sector

Module `sector-spin-heat`. The finite spins of a representation determine its heat `X` as the strong
limit of the heats `exp (-E k)` of the spins. So `X` is a positive injective contraction, although
nothing is assumed of it, the heat traces of the spins are bounded if `X ^ t` has finite trace norm,
and operators that approximate the heat of the spins on isometric copies of the spin spaces
approximate `X ^ t` through the encodings.
-/

public section

open ContinuousLinearMap Filter NormedSpace Topology

namespace CftAnyons.SectorSpins

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X₀ : H →L[ℂ] H} {F : FiniteSpinTower A Rot X₀}
  {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} {U : ℝ → unitary (K →L[ℂ] K)} {X : K →L[ℂ] K}
  {spin : ℝ}

/-- The heat of the spins, with a real scalar in the exponent. -/
private theorem exp_eq (T : SectorSpins F π U X spin) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    exp (-t • T.E k) = T.T k ∘L (X ^ t) ∘L adjoint (T.T k) +
      ((Real.exp (-(t * F.c k)) : ℝ) : ℂ) • (1 - T.T k ∘L adjoint (T.T k)) :=
  (exp_real_smul (T.E k) t).trans (T.exp_neg_E k t ht)

/-- The heat of the spins on the code. -/
private theorem exp_comp_T (T : SectorSpins F π U X spin) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    exp (-t • T.E k) ∘L T.T k = T.T k ∘L (X ^ t) ∘L T.P k := by
  have h : (1 - T.T k ∘L adjoint (T.T k)) ∘L T.T k = 0 := by
    rw [sub_comp, comp_assoc, T.adjoint_comp_T,
      comp_eq_self_of_adjoint_comp_self (T.isStarProjection k) (T.adjoint_comp_T k)]
    exact sub_self _
  rw [T.exp_eq k ht, add_comp, smul_comp, h, smul_zero, add_zero, comp_assoc, comp_assoc,
    T.adjoint_comp_T]

/-- A vector that no band sees is zero. -/
private theorem eq_zero_of_P (T : SectorSpins F π U X spin) {ξ : K} (h : ∀ k, T.P k ξ = 0) :
    ξ = 0 :=
  tendsto_nhds_unique (T.tendsto_P ξ) (by simp [h])

/-- The heat of the representation is nonnegative, because otherwise its powers vanish. -/
private theorem heat_nonneg (T : SectorSpins F π U X spin) : 0 ≤ X := by
  by_contra hX
  have h0 : X ^ (0 : ℝ) = 0 := cfc_apply_of_not_predicate X hX
  have hQ (k : ℕ) : T.T k ∘L adjoint (T.T k) = 0 := by
    have h := T.exp_eq k le_rfl
    rw [h0, zero_comp, comp_zero, zero_add, neg_zero, zero_smul, exp_zero, zero_mul, neg_zero,
      Real.exp_zero, Complex.ofReal_one, one_smul] at h
    exact sub_eq_self.1 h.symm
  have hP (k : ℕ) (ξ : K) : T.P k ξ = 0 := by
    have h1 : T.P k (T.P k ξ) = T.P k ξ :=
      DFunLike.congr_fun (T.isStarProjection k).isIdempotentElem ξ
    have h2 (η : K) : T.P k η = adjoint (T.T k) (T.T k η) :=
      (DFunLike.congr_fun (T.adjoint_comp_T k) η).symm
    have h3 := DFunLike.congr_fun (hQ k) (T.T k ξ)
    rw [← h1, h2, h2]
    exact (congrArg _ h3).trans (map_zero _)
  refine hX (le_of_eq ?_)
  ext ξ
  rw [T.eq_zero_of_P (hP · ξ), map_zero, map_zero]

/-- The bands reduce the heat. -/
private theorem heat_comp_P (T : SectorSpins F π U X spin) (k : ℕ) : X * T.P k = T.P k * X := by
  have hX := T.heat_nonneg
  have hP := T.isStarProjection k
  have hPP : T.P k * T.P k = T.P k := hP.isIdempotentElem
  have hXs : star X = X := (IsSelfAdjoint.of_nonneg hX).star_eq
  have reassoc (Z : K →L[ℂ] K) : T.P k * (T.P k * Z) = T.P k * Z := by rw [← mul_assoc, hPP]
  have hPs : star (T.P k) = T.P k := hP.isSelfAdjoint
  have hXP : X * T.P k = T.P k * X * T.P k := by
    have h1 : exp (-(1 : ℝ) • T.E k) ∘L T.T k = T.T k ∘L (X * T.P k) := by
      rw [T.exp_comp_T k zero_le_one, CFC.rpow_one X hX]
      rfl
    have h2 : exp (-(2 : ℝ) • T.E k) ∘L T.T k = T.T k ∘L (X * X * T.P k) := by
      have hX2 : X ^ (2 : ℝ) = X * X := (CFC.rpow_natCast X 2 hX).trans (sq X)
      rw [T.exp_comp_T k zero_le_two, hX2]
      rfl
    have h3 : exp (-(2 : ℝ) • T.E k) =
        adjoint (exp (-(1 : ℝ) • T.E k)) ∘L exp (-(1 : ℝ) • T.E k) := by
      have hs : IsSelfAdjoint (exp (-(1 : ℝ) • T.E k)) :=
        ((IsSelfAdjoint.all _).smul (.of_nonneg (T.E_nonneg k))).exp
      let _ : NormedAlgebra ℚ (SpinWords (F.n k) (F.d k) →L[ℂ] SpinWords (F.n k) (F.d k)) :=
        .restrictScalars ℚ ℂ _
      rw [← star_eq_adjoint, hs.star_eq, show -(2 : ℝ) = -1 + -1 by norm_num, add_smul]
      exact exp_add_of_commute (Commute.refl _)
    have h4 : T.P k * (X * X * T.P k) = star (X * T.P k) * (T.P k * (X * T.P k)) := by
      calc T.P k * (X * X * T.P k) = adjoint (T.T k) ∘L (T.T k ∘L (X * X * T.P k)) := by
            rw [← T.adjoint_comp_T k]; rfl
        _ = adjoint (exp (-(1 : ℝ) • T.E k) ∘L T.T k) ∘L (exp (-(1 : ℝ) • T.E k) ∘L T.T k) := by
            rw [← h2, h3, adjoint_comp]; rfl
        _ = _ := by rw [h1, adjoint_comp, ← T.adjoint_comp_T k]; rfl
    refine sub_eq_zero.1 (star_mul_self_eq_zero.1 ?_)
    rw [star_mul, hXs, hPs] at h4
    simp only [star_sub, star_mul, hXs, hPs, sub_mul, mul_sub, mul_assoc] at h4 ⊢
    simp [h4, reassoc]
  have h := congrArg star hXP
  simp only [star_mul, hXs, hPs, ← mul_assoc] at h
  rw [hXP, h, mul_assoc _ (T.P k), hPP]

/-- The heat of a representation with finite spins is a positive injective contraction.
`module: sector-spin-heat.contraction` -/
theorem heat_facts {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X₀ : H →L[ℂ] H}
    {F : FiniteSpinTower A Rot X₀} {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}
    {U : ℝ → unitary (K →L[ℂ] K)} {X : K →L[ℂ] K} {spin : ℝ} (T : SectorSpins F π U X spin) :
    0 ≤ X ∧ X ≤ 1 ∧ Function.Injective X := by
  have hX := T.heat_nonneg
  have hE (k : ℕ) (ξ : K) :
      exp (-(1 : ℝ) • T.E k) (T.T k ξ) = T.T k (X (T.P k ξ)) := by
    have h := DFunLike.congr_fun (T.exp_comp_T k zero_le_one) ξ
    rwa [CFC.rpow_one X hX] at h
  refine ⟨hX, le_of_re_inner_le (.of_nonneg hX) (.one _) fun ξ ↦ ?_, ?_⟩
  · have hlim := (Complex.continuous_re.tendsto _).comp ((T.tendsto_P ξ).inner (𝕜 := ℂ)
      ((X.continuous.tendsto ξ).comp (T.tendsto_P ξ)))
    refine le_of_tendsto' hlim fun k ↦ ?_
    have hT := norm_le_one_of_adjoint_comp_self_eq (T.isStarProjection k) (T.adjoint_comp_T k)
    have h : inner ℂ (T.P k ξ) (X (T.P k ξ)) =
        inner ℂ (T.T k ξ) (exp (-(1 : ℝ) • T.E k) (T.T k ξ)) := by
      rw [hE, ← adjoint_inner_left (T.T k)]
      exact congrArg (inner ℂ · (X (T.P k ξ))) (DFunLike.congr_fun (T.adjoint_comp_T k) ξ).symm
    have hTξ : ‖T.T k ξ‖ ≤ ‖ξ‖ := (T.T k).le_of_opNorm_le_of_le hT le_rfl |>.trans_eq (one_mul _)
    have hexp : ‖exp (-(1 : ℝ) • T.E k) (T.T k ξ)‖ ≤ ‖ξ‖ :=
      ((exp (-(1 : ℝ) • T.E k)).le_of_opNorm_le_of_le
        (CStarAlgebra.norm_exp_neg_smul_le_one (T.E_nonneg k) zero_le_one) hTξ).trans_eq (one_mul _)
    change (inner ℂ (T.P k ξ) (X (T.P k ξ))).re ≤ RCLike.re (inner ℂ ξ ξ)
    rw [h, inner_self_eq_norm_mul_norm]
    exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul hTξ hexp (norm_nonneg _) (norm_nonneg _)))
  · refine (injective_iff_map_eq_zero X).2 fun ξ hξ ↦ T.eq_zero_of_P fun k ↦ ?_
    have h1 : X (T.P k ξ) = 0 := by
      rw [show X (T.P k ξ) = T.P k (X ξ) from DFunLike.congr_fun (T.heat_comp_P k) ξ, hξ, map_zero]
    have hinj := (exp_heat_facts ((IsSelfAdjoint.all (-(1 : ℝ))).smul (.of_nonneg (T.E_nonneg k)))
      (CStarAlgebra.norm_exp_neg_smul_le_one (T.E_nonneg k) zero_le_one)).2.2
    have h2 : T.T k ξ = 0 := hinj (by rw [hE, h1, map_zero, map_zero])
    rw [← T.adjoint_comp_T k, comp_apply, h2, map_zero]

/-- The heat traces of the spins at a fixed time are bounded uniformly in the stage, if the heat of
the representation has finite trace norm. `module: sector-spin-heat.trace` -/
theorem exists_trace_exp_le {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X₀ : H →L[ℂ] H}
    {F : FiniteSpinTower A Rot X₀} {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}
    {U : ℝ → unitary (K →L[ℂ] K)} {X : K →L[ℂ] K} {spin : ℝ} (T : SectorSpins F π U X spin)
    {t : ℝ} (ht : 0 < t) (hX : extendedTraceNorm (X ^ t) ≠ ⊤) :
    ∃ M : ℝ, ∀ k, (LinearMap.trace ℂ (SpinWords (F.n k) (F.d k))
      (exp (-t • T.E k) : SpinWords (F.n k) (F.d k) →L[ℂ] SpinWords (F.n k) (F.d k))).re ≤ M := by
  obtain ⟨C, hC⟩ := (F.tendsto_complement t ht).bddAbove_range
  refine ⟨(extendedTraceNorm (X ^ t)).toReal + C, fun k ↦ ?_⟩
  have hP := T.isStarProjection k
  have hT := T.adjoint_comp_T k
  have hcode := (re_trace_le_traceNorm _).trans
    (traceNorm_conj_le_toReal (norm_le_one_of_adjoint_comp_self_eq hP hT) hX)
  have hcompl := mul_le_mul_of_nonneg_left ((re_trace_le_traceNorm _).trans
    (traceNorm_one_sub_le (isStarProjection_comp_adjoint hP hT))) (Real.exp_nonneg (-(t * F.c k)))
  have hdim : Module.finrank ℂ (SpinWords (F.n k) (F.d k)) = F.d k ^ F.n k := by
    simp [SpinWords, ZMod.card]
  rw [hdim, Nat.cast_pow, mul_comm (Real.exp _) ((F.d k : ℝ) ^ _)] at hcompl
  rw [T.exp_eq k ht.le, toLinearMap_add, map_add, toLinearMap_smul, map_smul, smul_eq_mul,
    Complex.add_re, Complex.re_ofReal_mul]
  exact add_le_add hcode (hcompl.trans (hC ⟨k, rfl⟩))

/-- Operators that approximate the heat of the spins on isometric copies of the spin spaces
approximate the heat of the representation through the encodings.
`module: sector-spin-heat.heat` -/
theorem tendsto_heat {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X₀ : H →L[ℂ] H}
    {F : FiniteSpinTower A Rot X₀} {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}
    {U : ℝ → unitary (K →L[ℂ] K)} {X : K →L[ℂ] K} {spin : ℝ} (T : SectorSpins F π U X spin)
    {E : ℕ → Type*} [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)]
    [∀ k, FiniteDimensional ℂ (E k)] [∀ k, CompleteSpace (E k)]
    (D : ∀ k, SpinWords (F.n k) (F.d k) →L[ℂ] E k) (hD : ∀ k, adjoint (D k) ∘L D k = 1)
    (B : ∀ k, E k →L[ℂ] E k) {t : ℝ} (ht : 0 < t)
    (hB : Tendsto (fun k ↦ traceNorm (B k - D k ∘L exp (-t • T.E k) ∘L adjoint (D k)))
      atTop (𝓝 0)) :
    Tendsto (fun k ↦ extendedTraceNorm
      (B k - (D k ∘L T.T k) ∘L (X ^ t) ∘L adjoint (D k ∘L T.T k))) atTop (𝓝 0) := by
  have hle (k : ℕ) : traceNorm (B k - (D k ∘L T.T k) ∘L (X ^ t) ∘L adjoint (D k ∘L T.T k)) ≤
      traceNorm (B k - D k ∘L exp (-t • T.E k) ∘L adjoint (D k)) +
        (F.d k : ℝ) ^ F.n k * Real.exp (-(t * F.c k)) := by
    have hQ := isStarProjection_comp_adjoint (T.isStarProjection k) (T.adjoint_comp_T k)
    have hdim : (Module.finrank ℂ (SpinWords (F.n k) (F.d k)) : ℝ) = (F.d k : ℝ) ^ F.n k := by
      simp [SpinWords, ZMod.card]
    have h : B k - (D k ∘L T.T k) ∘L (X ^ t) ∘L adjoint (D k ∘L T.T k) =
        (B k - D k ∘L exp (-t • T.E k) ∘L adjoint (D k)) + ((Real.exp (-(t * F.c k)) : ℝ) : ℂ) •
          (D k ∘L (1 - T.T k ∘L adjoint (T.T k)) ∘L adjoint (D k)) := by
      rw [T.exp_eq k ht.le, add_comp, comp_add, smul_comp, comp_smul, adjoint_comp,
        sub_add_eq_sub_sub, sub_add_cancel]
      rfl
    rw [h]
    refine (traceNorm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm,
      ← hdim]
    exact mul_le_mul_of_nonneg_right ((traceNorm_conj_le (norm_le_one_of_adjoint_comp_self (hD k))
      _).trans (traceNorm_one_sub_le hQ)) (Real.exp_nonneg _)
  have h0 := ENNReal.tendsto_ofReal (hB.add (F.tendsto_complement t ht))
  rw [add_zero, ENNReal.ofReal_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun k ↦ zero_le)
    fun k ↦ ?_
  change extendedTraceNorm _ ≤ _
  rw [extendedTraceNorm_eq_traceNorm]
  exact ENNReal.ofReal_le_ofReal (hle k)

end CftAnyons.SectorSpins
