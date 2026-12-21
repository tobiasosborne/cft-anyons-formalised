/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.TraceNorm
public import CftAnyons.ForMathlib.OperatorExponential
public import CftAnyons.Results.Carrier.TraceNorm
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The spin energy of a cyclic code -/

@[expose] public section

open ContinuousLinearMap Filter NormedSpace
open scoped ComplexOrder InnerProduct InnerProductSpace Topology

namespace CftAnyons

private theorem comp_of_adjoint_comp_eq_projection
    {H 𝒦 : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦] [CompleteSpace 𝒦]
    (T : H →L[ℂ] 𝒦) (P : H →L[ℂ] H) (hP : IsStarProjection P) (hT : T† ∘L T = P) :
    T ∘L P = T := by
  ext x
  change T (P x) = T x
  rw [← sub_eq_zero, ← map_sub]
  have hx : P x - x ∈ T.ker := by
    rw [← T.ker_adjoint_comp_self, hT]
    change P (P x - x) = 0
    rw [map_sub, ← comp_apply]
    change (P * P) x - P x = 0
    rw [hP.isIdempotentElem.eq, sub_self]
  exact hx

private theorem isStarProjection_comp_adjoint
    {H 𝒦 : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦] [CompleteSpace 𝒦]
    (T : H →L[ℂ] 𝒦) (P : H →L[ℂ] H) (hP : IsStarProjection P) (hT : T† ∘L T = P) :
    IsStarProjection (T ∘L T†) := by
  constructor
  · change (T ∘L T†) ∘L T ∘L T† = T ∘L T†
    rw [comp_assoc, ← comp_assoc (T†), hT, ← comp_assoc,
      comp_of_adjoint_comp_eq_projection T P hP hT]
  · change (T ∘L T†)† = T ∘L T†
    rw [adjoint_comp, adjoint_adjoint]

/-- The spin-energy exponential splits over the code and its orthogonal complement.

`module: spin-energy.exp` -/
theorem spinEnergy_exp {H 𝒦 : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦] [CompleteSpace 𝒦]
    (T : H →L[ℂ] 𝒦) (P : H →L[ℂ] H) (hP : IsStarProjection P) (hT : T† ∘L T = P)
    (A : H →L[ℂ] H) (hAP : A ∘L P = A) (hPA : P ∘L A = A) (c : ℝ) (z : ℂ) :
    exp (z • (T ∘L A ∘L T† + (c : ℂ) • (1 - T ∘L T†))) =
      T ∘L exp (z • A) ∘L T† + Complex.exp (z * c) • (1 - T ∘L T†) := by
  let E := T ∘L T†
  let J := 1 - E
  let K := T ∘L A ∘L T† + (c : ℂ) • J
  have hTP := comp_of_adjoint_comp_eq_projection T P hP hT
  have hJT : J ∘L T = 0 := by
    simp [J, E, sub_comp, comp_assoc, hT, hTP, one_def]
  have hAJ : (T ∘L A ∘L T†) ∘L J = 0 := by
    have hAE : (T ∘L A ∘L T†) ∘L E = T ∘L A ∘L T† := by
      change T ∘L A ∘L (T† ∘L T) ∘L T† = _
      rw [hT, ← comp_assoc A P (T†), hAP]
    simp [J, comp_sub, hAE, one_def]
  have hJ : IsStarProjection J := (isStarProjection_comp_adjoint T P hP hT).one_sub
  have hCode : exp (z • K) ∘L T = T ∘L exp (z • A) := by
    apply exp_comp_eq_comp_exp
    simp only [K, smul_comp, comp_smul, add_comp, hJT, smul_zero, add_zero, comp_assoc,
      hT]
    rw [hAP.trans hPA.symm, ← comp_assoc T P A, hTP]
  have hComplement : exp (z • K) ∘L J = Complex.exp (z * c) • J := by
    ext x
    change exp (z • K) (J x) = Complex.exp (z * c) • J x
    rw [Complex.exp_eq_exp_ℂ]
    apply exp_apply_of_apply_eq_smul
    have hKJ : (z • K) ∘L J = (z * c) • J := by
      have hJJ : J ∘L J = J := hJ.isIdempotentElem.eq
      simp only [K, smul_comp, add_comp, hAJ, zero_add, hJJ, smul_smul]
    exact DFunLike.congr_fun hKJ x
  change exp (z • K) = T ∘L exp (z • A) ∘L T† + Complex.exp (z * c) • J
  calc
    exp (z • K) = exp (z • K) ∘L (E + J) := by simp [J, one_def]
    _ = _ := by rw [comp_add, ← comp_assoc, hCode, hComplement, comp_assoc]

/-- The encoding map intertwines the spin and input exponentials.

`module: spin-energy.exp_comp` -/
theorem spinEnergy_exp_comp {H 𝒦 : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦] [CompleteSpace 𝒦]
    (T : H →L[ℂ] 𝒦) (P : H →L[ℂ] H) (hP : IsStarProjection P) (hT : T† ∘L T = P)
    (A : H →L[ℂ] H) (hAP : A ∘L P = A) (hPA : P ∘L A = A) (c : ℝ) (z : ℂ) :
    exp (z • (T ∘L A ∘L T† + (c : ℂ) • (1 - T ∘L T†))) ∘L T = T ∘L exp (z • A) := by
  rw [spinEnergy_exp T P hP hT A hAP hPA c z, add_comp, smul_comp, sub_comp]
  have hTP := comp_of_adjoint_comp_eq_projection T P hP hT
  have hComm : Commute (exp (z • A)) P := by
    apply Commute.symm
    apply Commute.exp_right
    change P ∘L (z • A) = (z • A) ∘L P
    rw [comp_smul, smul_comp, hPA, hAP]
  have hEP : exp (z • A) ∘L P = P ∘L exp (z • A) := hComm.eq
  simp only [comp_assoc, hT, one_def, id_comp, hTP, sub_self, smul_zero, add_zero, hEP]
  rw [← comp_assoc, hTP]

/-- The complementary heat has trace norm at most the dimension times its scalar weight.

`module: spin-energy.trace` -/
theorem traceNorm_spinEnergy_exp_sub_le {H 𝒦 : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦] [CompleteSpace 𝒦]
    [FiniteDimensional ℂ 𝒦]
    (T : H →L[ℂ] 𝒦) (P : H →L[ℂ] H) (hP : IsStarProjection P) (hT : T† ∘L T = P)
    (A : H →L[ℂ] H) (hAP : A ∘L P = A) (hPA : P ∘L A = A) (c : ℝ) (t : ℝ) :
    traceNorm (exp (-(t : ℂ) • (T ∘L A ∘L T† + (c : ℂ) • (1 - T ∘L T†))) -
      T ∘L exp (-(t : ℂ) • A) ∘L T†) ≤ Module.finrank ℂ 𝒦 * Real.exp (-(t * c)) := by
  rw [spinEnergy_exp T P hP hT A hAP hPA c (-(t : ℂ)), add_sub_cancel_left]
  let E := T ∘L T†
  let J := 1 - E
  have hE : IsStarProjection E := isStarProjection_comp_adjoint T P hP hT
  have hTraceJ := traceNorm_of_nonneg J hE.one_sub_nonneg
  have hTraceE := traceNorm_of_nonneg E hE.nonneg
  have htrace : ((traceNorm J + traceNorm E : ℝ) : ℂ) = Module.finrank ℂ 𝒦 := by
    rw [Complex.ofReal_add, hTraceJ, hTraceE, ← map_add]
    change LinearMap.trace ℂ 𝒦 (J + E : 𝒦 →L[ℂ] 𝒦).toLinearMap = _
    rw [show J + E = 1 by simp [J, sub_add_cancel]]
    exact LinearMap.trace_one ℂ 𝒦
  have hj : traceNorm J ≤ (Module.finrank ℂ 𝒦 : ℝ) := by
    have h := congrArg Complex.re htrace
    simp only [Complex.ofReal_re, Complex.natCast_re] at h
    linarith [(traceNorm_isNorm E E 1).2.2.2.2.2.1]
  change traceNorm (Complex.exp (-(t : ℂ) * c) • J) ≤ _
  rw [(traceNorm_isNorm J J _).2.2.1, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
    ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    neg_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hj (Real.exp_pos _).le

/-- The spin energy inherits the lower and upper scalar bounds of the input energy.

`module: spin-energy.bounds` -/
theorem spinEnergy_nonneg_and_le {H 𝒦 : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦] [CompleteSpace 𝒦]
    (T : H →L[ℂ] 𝒦) (P : H →L[ℂ] H) (hP : IsStarProjection P) (hT : T† ∘L T = P)
    (A : H →L[ℂ] H) (c : ℝ) (hA0 : 0 ≤ A) (hAc : A ≤ (c : ℂ) • 1) (hc : 0 ≤ c) :
    0 ≤ (T ∘L A ∘L T† + (c : ℂ) • (1 - T ∘L T†)) ∧
      (T ∘L A ∘L T† + (c : ℂ) • (1 - T ∘L T†)) ≤ (c : ℂ) • 1 := by
  have hE := isStarProjection_comp_adjoint T P hP hT
  have hB := (nonneg_iff_isPositive.mp hA0).conj_adjoint T
  have hJ := (nonneg_iff_isPositive.mp hE.one_sub_nonneg).smul_of_nonneg
    (by exact_mod_cast hc : (0 : ℂ) ≤ (c : ℂ))
  refine ⟨nonneg_iff_isPositive.mpr (hB.add hJ), ?_⟩
  have h := nonneg_iff_isPositive.mpr
    ((nonneg_iff_isPositive.mp (sub_nonneg.mpr hAc)).conj_adjoint T)
  simp only [sub_comp, smul_comp, one_def, id_comp, comp_sub, comp_smul] at h
  rw [← sub_nonneg, smul_sub]
  convert h using 1
  abel

/-- Unitary symmetries compatible with the input energy and encoding preserve the spin energy.

`module: spin-energy.commute` -/
theorem spinEnergy_commute {H 𝒦 : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦] [CompleteSpace 𝒦]
    (T : H →L[ℂ] 𝒦) (A : H →L[ℂ] H) (c : ℝ) (R : H →L[ℂ] H) (S : 𝒦 →L[ℂ] 𝒦)
    (hR : R ∈ unitary (H →L[ℂ] H)) (hS : S ∈ unitary (𝒦 →L[ℂ] 𝒦))
    (hST : S ∘L T = T ∘L R) (hRA : R ∘L A = A ∘L R) :
    S ∘L (T ∘L A ∘L T† + (c : ℂ) • (1 - T ∘L T†)) =
      (T ∘L A ∘L T† + (c : ℂ) • (1 - T ∘L T†)) ∘L S := by
  have hAdj := congrArg adjoint hST
  simp only [adjoint_comp] at hAdj
  have hRR : R ∘L R† = 1 := Unitary.mul_star_self_of_mem hR
  have hSS : S† ∘L S = 1 := Unitary.star_mul_self_of_mem hS
  have hRT : R ∘L T† = T† ∘L S := by
    calc
      R ∘L T† = R ∘L T† ∘L S† ∘L S := by
        change R ∘L T† ∘L 1 = R ∘L T† ∘L (S† ∘L S)
        rw [hSS]
      _ = T† ∘L S := by
        change R ∘L (T† ∘L S†) ∘L S = _
        rw [hAdj]
        change (R ∘L R†) ∘L T† ∘L S = _
        rw [hRR, one_def, id_comp]
  have hE : S ∘L (T ∘L T†) = (T ∘L T†) ∘L S := by
    rw [← comp_assoc, hST, comp_assoc, hRT, comp_assoc]
  have hB : S ∘L (T ∘L A ∘L T†) = (T ∘L A ∘L T†) ∘L S := by
    rw [← comp_assoc, hST, comp_assoc, ← comp_assoc R A, hRA, comp_assoc, hRT]
    rfl
  simp only [comp_add, add_comp, comp_smul, smul_comp, comp_sub, sub_comp, one_def, id_comp,
    comp_id, hE, hB]

/-- The complementary weight tends to zero as the number of spins tends to infinity.

`module: spin-energy.complement` -/
theorem tendsto_pow_mul_exp_neg_spinEnergy (n d : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ k, 1 ≤ d k) (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun k ↦ (d k : ℝ) ^ n k * Real.exp (-(t * (2 + n k * d k + a k) ^ 2))) atTop
      (𝓝 0) := by
  have hnR : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hnR)
  filter_upwards [(tendsto_atTop.1 hnR) (2 / t)] with k hk
  let x : ℝ := n k * d k
  have hdR : (1 : ℝ) ≤ d k := by exact_mod_cast hd k
  have hdn : (0 : ℝ) < d k := lt_of_lt_of_le zero_lt_one hdR
  have hx : (n k : ℝ) ≤ x := by dsimp [x]; exact le_mul_of_one_le_right (by positivity) hdR
  have hx0 : 0 ≤ x := (Nat.cast_nonneg _).trans hx
  have hlog : Real.log (d k) ≤ d k :=
    (Real.log_le_sub_one_of_pos hdn).trans (sub_le_self _ zero_le_one)
  have he : (d k : ℝ) ^ n k = Real.exp ((n k : ℝ) * Real.log (d k)) := by
    rw [Real.exp_nat_mul, Real.exp_log hdn]
  have hsq : x ^ 2 ≤ (2 + x + a k) ^ 2 := by gcongr; linarith [ha k]
  have hlarge : 2 ≤ x * t := (div_le_iff₀ ht).mp (hk.trans hx)
  change _ ≤ Real.exp (-(n k : ℝ))
  rw [he, ← Real.exp_add, Real.exp_le_exp]
  change (n k : ℝ) * Real.log (d k) + -(t * (2 + x + a k) ^ 2) ≤ -(n k : ℝ)
  nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) (n k)),
    mul_le_mul_of_nonneg_left hsq ht.le, mul_le_mul_of_nonneg_right hlarge hx0]

end CftAnyons
