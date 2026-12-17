/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.OperatorExponential
public import CftAnyons.Results.Carrier.TraceNorm
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Perturbation estimates for heat and unitary evolution -/

@[expose] public section

open NormedSpace ContinuousLinearMap
open scoped InnerProductSpace

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

local notation "Tr" => LinearMap.trace ℂ H

omit [FiniteDimensional ℂ H] in
private theorem re_inner_le_of_le {A B : H →L[ℂ] H} (h : A ≤ B) (v : H) :
    (⟪v, A v⟫_ℂ).re ≤ (⟪v, B v⟫_ℂ).re := by
  change RCLike.re ⟪v, A v⟫_ℂ ≤ RCLike.re ⟪v, B v⟫_ℂ
  simpa only [sub_apply, inner_sub_right, map_sub, sub_nonneg] using
    (le_def.mp h).re_inner_nonneg_right v

omit [FiniteDimensional ℂ H] in
private theorem re_inner_real_smul (v w : H) (r : ℝ) :
    (⟪v, r • w⟫_ℂ).re = r * (⟪v, w⟫_ℂ).re := by
  change RCLike.re ⟪v, r • w⟫_ℂ = r * RCLike.re ⟪v, w⟫_ℂ
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, RCLike.re_ofReal_mul]

omit [FiniteDimensional ℂ H] in
private theorem re_inner_self_eq_one {v : H} (hv : ‖v‖ = 1) : (⟪v, v⟫_ℂ).re = 1 := by
  change RCLike.re ⟪v, v⟫_ℂ = 1
  rw [inner_self_eq_norm_sq, hv, one_pow]

private theorem re_inner_exp_ge (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    {v : H} (hv : ‖v‖ = 1) :
    Real.exp (⟪v, A v⟫_ℂ).re ≤ (⟪v, exp A v⟫_ℂ).re := by
  let a := (⟪v, A v⟫_ℂ).re
  have ht : cfc (fun x : ℝ ↦ Real.exp a * (x + (1 - a))) A =
      Real.exp a • (A + (1 - a) • 1) := by
    rw [cfc_const_mul (Real.exp a) (fun x ↦ x + (1 - a)) A (by fun_prop)]
    change Real.exp a • cfc (fun x ↦ id x + (1 - a)) A = _
    rw [cfc_add_const (1 - a) id A continuousOn_id hA, cfc_id ℝ A hA,
      Algebra.algebraMap_eq_smul_one]
  have h : Real.exp a • (A + (1 - a) • 1) ≤ exp A := by
    rw [← CFC.real_exp_eq_normedSpace_exp hA, ← ht]
    refine cfc_mono (fun x _ ↦ ?_) (by fun_prop) (by fun_prop)
    have hx : Real.exp x = Real.exp a * Real.exp (x - a) := by rw [← Real.exp_add]; congr 1; ring
    rw [hx]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (x - a)]) (by positivity)
  have he := re_inner_le_of_le h v
  have hinner : (⟪v, (A + (1 - a) • 1) v⟫_ℂ).re = 1 := by
    rw [add_apply, inner_add_right, Complex.add_re, smul_apply, one_apply_eq_self,
      re_inner_real_smul, re_inner_self_eq_one hv, mul_one]
    dsimp [a]
    ring
  simpa only [smul_apply, re_inner_real_smul, hinner, mul_one] using he

/-- A norm perturbation of self-adjoint operators gives the corresponding Loewner bound.
`module: exp-perturbation.trace_mono` -/
theorem le_add_smul_one_of_norm_sub_le (X Y : H →L[ℂ] H)
    (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) {ε : ℝ} (hε : ‖X - Y‖ ≤ ε) :
    Y ≤ X + ε • 1 := by
  have h := IsSelfAdjoint.le_algebraMap_norm_self (Y - X) (hY.sub hX)
  rw [norm_sub_rev Y X, Algebra.algebraMap_eq_smul_one] at h
  exact sub_le_iff_le_add'.mp (h.trans (smul_le_smul_of_nonneg_right hε zero_le_one))

/-- The heat traces of two self-adjoint operators compare when `Y ≤ X + ε • 1` in the Loewner order,
in particular when `‖X - Y‖ ≤ ε`. `module: exp-perturbation.trace_mono` -/
theorem re_trace_exp_neg_le (X Y : H →L[ℂ] H) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (ε s : ℝ) (hs : 0 ≤ s) (h : Y ≤ X + ε • 1 ∨ ‖X - Y‖ ≤ ε) :
    (Tr (exp (-s • X) : H →L[ℂ] H)).re ≤
      Real.exp (s * ε) * (Tr (exp (-s • Y) : H →L[ℂ] H)).re := by
  replace h : Y ≤ X + ε • 1 := h.elim id (le_add_smul_one_of_norm_sub_le X Y hX hY)
  have hsym := isSelfAdjoint_iff_isSymmetric.mp hX
  let b := hsym.eigenvectorBasis rfl
  change (Tr ((exp (-s • X) : H →L[ℂ] H) : H →ₗ[ℂ] H)).re ≤ _
  rw [LinearMap.trace_eq_sum_inner _ b, LinearMap.trace_eq_sum_inner _ b]
  simp only [Complex.re_sum, Finset.mul_sum, coe_coe]
  apply Finset.sum_le_sum
  intro i _
  let eigenvalue := hsym.eigenvalues rfl i
  have hXi : X (b i) = eigenvalue • b i := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact hsym.apply_eigenvectorBasis rfl i
  have hv : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
  have hdiag : (⟪b i, Y (b i)⟫_ℂ).re ≤ eigenvalue + ε := by
    have := re_inner_le_of_le h (b i)
    simpa only [add_apply, smul_apply, one_apply_eq_self, hXi, inner_add_right,
      Complex.add_re, re_inner_real_smul, re_inner_self_eq_one hv, mul_one]
      using this
  have heig : (-s • X) (b i) = ((-s * eigenvalue : ℝ) : ℂ) • b i := by
    rw [smul_apply, hXi, smul_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  have hJ := re_inner_exp_ge (-s • Y) ((IsSelfAdjoint.all _).smul hY) hv
  rw [smul_apply, re_inner_real_smul] at hJ
  rw [exp_apply_of_apply_eq_smul _ _ _ heig, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp]
  change (⟪b i, Real.exp (-s * eigenvalue) • b i⟫_ℂ).re ≤ _
  rw [re_inner_real_smul, re_inner_self_eq_one hv, mul_one]
  calc
    Real.exp (-s * eigenvalue) ≤ Real.exp (s * ε + -s * (⟪b i, Y (b i)⟫_ℂ).re) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hdiag hs])
    _ ≤ _ := by rw [Real.exp_add]; exact mul_le_mul_of_nonneg_left hJ (by positivity)

/-- A lower spectral bound controls the operator norm of the heat operator.
`module: exp-perturbation.heat` -/
theorem norm_exp_neg_smul_le (X : H →L[ℂ] H) (hX : IsSelfAdjoint X)
    {κ s : ℝ} (hκ : -κ • 1 ≤ X) (hs : 0 ≤ s) : ‖exp (-s • X)‖ ≤ Real.exp (s * κ) := by
  have ha : IsSelfAdjoint (-s • X) := (IsSelfAdjoint.all _).smul hX
  have hb : -s • X ≤ algebraMap ℝ (H →L[ℂ] H) (s * κ) := by
    simpa only [Algebra.algebraMap_eq_smul_one, smul_neg, smul_smul, neg_smul, neg_neg] using
      neg_le_neg (smul_le_smul_of_nonneg_left hκ hs)
  rw [← CFC.real_exp_eq_normedSpace_exp ha]
  refine norm_cfc_le (Real.exp_nonneg _) fun x hx ↦ ?_
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
  exact (le_algebraMap_iff_spectrum_le ha).mp hb x hx

/-- Real-time heat operators are positive, and their trace norm is the real heat trace.
`module: exp-perturbation.heat` -/
theorem traceNorm_exp_neg_smul (X : H →L[ℂ] H) (hX : IsSelfAdjoint X) (s : ℝ) :
    traceNorm (exp (-s • X)) = (Tr (exp (-s • X) : H →L[ℂ] H)).re := by
  have h := traceNorm_of_nonneg (exp (-s • X)) ((IsSelfAdjoint.all (-s)).smul hX).exp_nonneg
  simpa only [Complex.ofReal_re] using congrArg Complex.re h

/-- A lower spectral bound `lam` controls the heat trace by the dimension.
`module: effective-heat.heat_bound` -/
theorem traceNorm_exp_neg_smul_le_finrank (X : H →L[ℂ] H) (hX : IsSelfAdjoint X)
    {lam s : ℝ} (hlam : lam • 1 ≤ X) (hs : 0 ≤ s) :
    traceNorm (exp (-s • X)) ≤ Module.finrank ℂ H * Real.exp (-s * lam) := by
  have hn : ‖exp (-s • X)‖ ≤ Real.exp (-s * lam) := by
    simpa only [mul_neg, neg_mul] using
      norm_exp_neg_smul_le X hX (κ := -lam) (by simpa only [neg_neg] using hlam) hs
  let b := stdOrthonormalBasis ℂ H
  rw [traceNorm_exp_neg_smul X hX, LinearMap.trace_eq_sum_inner _ b, Complex.re_sum]
  calc
    _ ≤ ∑ _ : Fin (Module.finrank ℂ H), Real.exp (-s * lam) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hv : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
      refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      simpa only [coe_coe, hv, one_mul, mul_one] using (exp (-s • X)).le_of_opNorm_le hn (b i)
    _ = _ := by simp

private theorem exp_neg_smul_add (X : H →L[ℂ] H) (a b : ℝ) :
    exp (-(a + b) • X) = exp (-a • X) * exp (-b • X) := by
  let : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  rw [neg_add, add_smul, exp_add_of_commute ((Commute.refl X).smul_left _ |>.smul_right _)]

/-- The heat trace at time `s` is bounded by the heat trace at half time.
`module: effective-heat.heat_bound` -/
theorem traceNorm_exp_neg_smul_le_half (X : H →L[ℂ] H) (hX : IsSelfAdjoint X)
    {κ s : ℝ} (hκ : -κ • 1 ≤ X) (hs : 0 ≤ s) :
    traceNorm (exp (-s • X)) ≤
      Real.exp (s * κ / 2) * (Tr (exp (-(s / 2) • X) : H →L[ℂ] H)).re := by
  have hL : exp (-s • X) = exp (-(s / 2) • X) ∘L exp (-(s / 2) • X) ∘L .id ℂ H := by
    nth_rw 1 [← add_halves s]
    exact exp_neg_smul_add X _ _
  rw [← traceNorm_exp_neg_smul X hX, hL, mul_div_right_comm]
  have h₀ := traceNorm_nonneg (exp (-(s / 2) • X))
  refine (traceNorm_comp_comp_le _ _ _).trans
    ((mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) h₀) norm_id_le).trans ?_)
  exact mul_le_mul_of_nonneg_right (norm_exp_neg_smul_le X hX hκ (by positivity)) h₀

private theorem norm_exp_sub_le_of_deriv_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : H →L[ℂ] H) (φ : (H →L[ℂ] H) →L[ℝ] E) (M : ℝ)
    (h : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖φ (exp ((1 - u) • A) * (B - A) * exp (u • B))‖ ≤ M) :
    ‖φ (exp A - exp B)‖ ≤ M := by
  have hd (u : ℝ) : HasDerivAt (fun v : ℝ ↦ exp ((1 - v) • A) * exp (v • B))
      (exp ((1 - u) • A) * (B - A) * exp (u • B)) u := by
    have h₁ := (hasDerivAt_exp_smul_const A (1 - u)).scomp u
      ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u))
    have h₂ := hasDerivAt_exp_smul_const' B u
    convert h₁.fun_mul h₂ using 1
    · rfl
    · simp only [Function.comp_apply, zero_sub, one_smul, neg_smul, neg_mul,
        mul_sub, sub_mul, mul_assoc]
      abel
  have hb := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun u _ ↦ (φ.hasFDerivAt.comp_hasDerivAt u (hd u)).hasDerivWithinAt)
    (fun u hu ↦ h u (Set.Ico_subset_Icc_self hu))
  simpa [map_sub, norm_sub_rev] using hb

/-- Imaginary-time exponentials of self-adjoint operators are contractions.
`module: exp-perturbation.unitary` -/
theorem norm_exp_neg_I_smul_le_one (X : H →L[ℂ] H) (hX : IsSelfAdjoint X) (t : ℝ) :
    ‖exp ((-(t : ℂ) * Complex.I) • X)‖ ≤ 1 := by
  have hs : -(t : ℂ) * Complex.I ∈ skewAdjoint ℂ := by
    rw [skewAdjoint.mem_iff]
    simp
  let : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  have hu := exp_mem_unitary_of_mem_skewAdjoint (hX.smul_mem_skewAdjoint hs)
  exact opNorm_le_bound _ zero_le_one (fun x ↦ by
    rw [norm_map_of_mem_unitary hu, one_mul])

/-- The difference of two unitary evolutions is Lipschitz in the Hamiltonians.
`module: exp-perturbation.unitary` -/
theorem norm_exp_neg_I_sub_le (X Y : H →L[ℂ] H) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (t : ℝ) :
    ‖exp ((-(t : ℂ) * Complex.I) • X) - exp ((-(t : ℂ) * Complex.I) • Y)‖ ≤
      |t| * ‖X - Y‖ := by
  let z := -(t : ℂ) * Complex.I
  apply norm_exp_sub_le_of_deriv_bound (z • X) (z • Y) (.id ℝ _) _
  intro u _
  have hx : ‖exp ((1 - u) • z • X)‖ ≤ 1 := by
    simpa [z, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, mul_assoc] using
      norm_exp_neg_I_smul_le_one X hX ((1 - u) * t)
  have hy : ‖exp (u • z • Y)‖ ≤ 1 := by
    simpa [z, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, mul_assoc] using
      norm_exp_neg_I_smul_le_one Y hY (u * t)
  have hz : ‖z • Y - z • X‖ = |t| * ‖X - Y‖ := by
    rw [← smul_sub, norm_smul, norm_sub_rev Y X]
    simp [z, Real.norm_eq_abs]
  calc
    _ ≤ (‖exp ((1 - u) • z • X)‖ * ‖z • Y - z • X‖) * ‖exp (u • z • Y)‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ |t| * ‖X - Y‖ := by
      rw [← hz]
      simpa only [one_mul, mul_one] using
        mul_le_mul (mul_le_mul_of_nonneg_right hx (norm_nonneg _)) hy (norm_nonneg _)
          (mul_nonneg zero_le_one (norm_nonneg _))

private theorem traceNorm_heat_product_le (X Y : H →L[ℂ] H)
    (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) {κ ε t s : ℝ}
    (hκX : -κ • 1 ≤ X) (hκY : -κ • 1 ≤ Y) (hε : ‖X - Y‖ ≤ ε)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    traceNorm (exp (-(t - s) • X) * (X - Y) * exp (-s • Y)) ≤
      ε * Real.exp (t * (κ + ε) / 2) * traceNorm (exp (-(t / 2) • Y)) := by
  have ht := hs.trans hst
  have hε₀ := (norm_nonneg _).trans hε
  let τ := traceNorm (exp (-(t / 2) • Y))
  have hτ : 0 ≤ τ := traceNorm_nonneg _
  rcases le_total (t / 2) s with h | h
  · have hy : exp (-s • Y) = exp (-(t / 2) • Y) * exp (-(s - t / 2) • Y) := by
      nth_rw 1 [show s = t / 2 + (s - t / 2) by ring]
      exact exp_neg_smul_add Y _ _
    rw [hy, ← mul_assoc]
    refine (traceNorm_comp_comp_le (exp (-(t - s) • X) * (X - Y)) _ _).trans ?_
    have hx := (norm_mul_le (exp (-(t - s) • X)) (X - Y)).trans <|
      mul_le_mul (norm_exp_neg_smul_le X hX hκX (sub_nonneg.mpr hst)) hε
        (norm_nonneg _) (by positivity)
    have hy' := norm_exp_neg_smul_le Y hY hκY (sub_nonneg.mpr h)
    calc
      _ ≤ (Real.exp ((t - s) * κ) * ε) * τ * Real.exp ((s - t / 2) * κ) := by gcongr
      _ = ε * Real.exp (t * κ / 2) * τ := by
        rw [show t * κ / 2 = (t - s) * κ + (s - t / 2) * κ by ring, Real.exp_add]
        ring
      _ ≤ _ := by
        gcongr
        nlinarith
  · have hx : exp (-(t - s) • X) = exp (-(t / 2 - s) • X) * exp (-(t / 2) • X) := by
      nth_rw 1 [show t - s = (t / 2 - s) + t / 2 by ring]
      exact exp_neg_smul_add X _ _
    rw [hx, mul_assoc, mul_assoc]
    refine (traceNorm_comp_comp_le (exp (-(t / 2 - s) • X)) _ ((X - Y) * exp (-s • Y))).trans ?_
    have hx' := norm_exp_neg_smul_le X hX hκX (sub_nonneg.mpr h)
    have hy := (norm_mul_le (X - Y) (exp (-s • Y))).trans <|
      mul_le_mul hε (norm_exp_neg_smul_le Y hY hκY hs) (norm_nonneg _) hε₀
    have htr : traceNorm (exp (-(t / 2) • X)) ≤ Real.exp (t / 2 * ε) * τ := by
      dsimp [τ]
      rw [traceNorm_exp_neg_smul X hX, traceNorm_exp_neg_smul Y hY]
      exact re_trace_exp_neg_le X Y hX hY ε (t / 2) (by positivity) (.inr hε)
    calc
      _ ≤ Real.exp ((t / 2 - s) * κ) * (Real.exp (t / 2 * ε) * τ) *
          (ε * Real.exp (s * κ)) := by gcongr; apply traceNorm_nonneg
      _ = _ := by
        rw [show t * (κ + ε) / 2 = (t / 2 - s) * κ + t / 2 * ε + s * κ by ring,
          Real.exp_add, Real.exp_add]
        ring

/-- Duhamel's estimate in trace norm, with a heat trace at half time.
`module: exp-perturbation.heat` -/
theorem traceNorm_exp_neg_sub_le (X Y : H →L[ℂ] H) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (κ ε t : ℝ) (hκX : -κ • 1 ≤ X) (hκY : -κ • 1 ≤ Y) (hε : ‖X - Y‖ ≤ ε) (ht : 0 ≤ t) :
    traceNorm (exp (-t • X) - exp (-t • Y)) ≤
      t * ε * Real.exp (t * (κ + ε) / 2) * (Tr (exp (-(t / 2) • Y) : H →L[ℂ] H)).re := by
  let A := -t • X
  let B := -t • Y
  obtain ⟨W, hW, htrace⟩ := (traceNorm_dual (exp A - exp B)).2
  let f : (H →L[ℂ] H) →ₗ[ℂ] ℂ :=
    Tr ∘ₗ (Module.End.toContinuousLinearMap (𝕜 := ℂ) H).symm.toLinearMap ∘ₗ
      (LinearMap.mul ℂ (H →L[ℂ] H) W)
  let φ := f.toContinuousLinearMap.restrictScalars ℝ
  have hφ (Z : H →L[ℂ] H) : φ Z = Tr ((W * Z : H →L[ℂ] H) : H →ₗ[ℂ] H) := rfl
  have hn : ‖φ (exp A - exp B)‖ = traceNorm (exp A - exp B) := by
    rw [hφ, htrace, Complex.norm_real, Real.norm_of_nonneg (traceNorm_nonneg _)]
  rw [← traceNorm_exp_neg_smul Y hY]
  change traceNorm (exp A - exp B) ≤ _
  rw [← hn]
  apply norm_exp_sub_le_of_deriv_bound A B φ
  intro u hu
  let s := u * t
  have hs : 0 ≤ s := mul_nonneg hu.1 ht
  have hst : s ≤ t := by simpa [s] using mul_le_mul_of_nonneg_right hu.2 ht
  have hA : (1 - u) • A = -(t - s) • X := by dsimp [A, s]; rw [smul_smul]; congr 1; ring
  have hB : u • B = -s • Y := by dsimp [B, s]; rw [smul_smul, mul_neg]
  have hD : B - A = t • (X - Y) := by simp [A, B, sub_eq_add_neg, add_comm]
  rw [hA, hB, hD, mul_smul_comm, smul_mul_assoc, map_smul, norm_smul, Real.norm_of_nonneg ht]
  have hb := (traceNorm_dual (exp (-(t - s) • X) * (X - Y) * exp (-s • Y))).1 W hW
  rw [← hφ] at hb
  calc
    _ ≤ t * traceNorm (exp (-(t - s) • X) * (X - Y) * exp (-s • Y)) :=
      mul_le_mul_of_nonneg_left hb ht
    _ ≤ t * (ε * Real.exp (t * (κ + ε) / 2) * traceNorm (exp (-(t / 2) • Y))) :=
      mul_le_mul_of_nonneg_left (traceNorm_heat_product_le X Y hX hY hκX hκY hε hs hst) ht
    _ = _ := by ring

end CftAnyons
