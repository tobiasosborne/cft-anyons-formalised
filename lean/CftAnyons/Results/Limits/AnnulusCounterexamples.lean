/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Limits.AnnulusPropagation
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Counterexamples to weaker annulus tests

Whitening imposes the Gram identity directly. Two-coordinate examples distinguish the first
ratio, weight in a target eigenspace, and control of the energy moment from stronger tests.
At the upper endpoint the first ratio does suffice, and a vanishing residual controls the
weight outside a fixed spectral window.
-/

@[expose] public section

open scoped Topology InnerProductSpace InnerProduct Matrix
open Filter ContinuousLinearMap NormedSpace

namespace CftAnyons.Annulus

/-- An invertible Gram operator gives an isometry after right multiplication by its inverse
square root. `module: annulus-counterexamples.whitening` -/
theorem adjoint_whitened_mul_whitened {K H : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (X : K →L[ℂ] H) (hM : IsUnit (X† ∘L X)) :
    (X ∘L (X† ∘L X) ^ (-(1 / 2) : ℝ))† ∘L
      (X ∘L (X† ∘L X) ^ (-(1 / 2) : ℝ)) = 1 := by
  let M := X† ∘L X
  let B := M ^ (-(1 / 2) : ℝ)
  have hM₀ : 0 ≤ M := nonneg_iff_isPositive.mpr X.isPositive_adjoint_comp_self
  have hB : IsSelfAdjoint B := .of_nonneg CFC.rpow_nonneg
  change (X ∘L B)† ∘L (X ∘L B) = 1
  rw [adjoint_comp, hB.adjoint_eq, comp_assoc, ← comp_assoc (X†) X B]
  change B * (M * B) = 1
  calc
    B * (M * B) = M ^ (-(1 / 2) + (1 + -(1 / 2)) : ℝ) := by
      rw [CFC.rpow_add hM, CFC.rpow_add hM, CFC.rpow_one M hM₀]
    _ = 1 := by norm_num [CFC.rpow_zero M hM₀]

/-- The normalized sewing defect is the variance. For positive contractions whose first
ratio tends to one, the normalized endpoint residual vanishes.
`module: annulus-counterexamples.variance` -/
theorem sewing_defect_eq_variance :
    (∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (A : H →L[ℂ] H), IsSelfAdjoint A → ∀ x : H, x ≠ 0 →
      let M (j : ℕ) := (⟪x, (A ^ j) x⟫_ℂ).re
      let μ := M 1 / M 0
      (M 2 - M 1 ^ 2 / M 0) / M 0 = ‖A x - (μ : ℂ) • x‖ ^ 2 / ‖x‖ ^ 2) ∧
    (∀ {ι : Type*} {l : Filter ι} {H : ι → Type*}
      [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
      [∀ i, CompleteSpace (H i)] (A : ∀ i, H i →L[ℂ] H i) (x : ∀ i, H i),
      (∀ i, 0 ≤ A i) → (∀ i, A i ≤ 1) → (∀ i, x i ≠ 0) →
      Tendsto (fun i ↦ (⟪x i, A i (x i)⟫_ℂ).re / ‖x i‖ ^ 2) l (𝓝 1) →
      Tendsto (fun i ↦ ‖A i (x i) - x i‖ / ‖x i‖) l (𝓝 0)) := by
  constructor
  · intro H _ _ _ A hA x hx M μ
    have hM₀ : M 0 = ‖x‖ ^ 2 := by
      simp [M, ← Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]
    have hM₂ : M 2 = ‖A x‖ ^ 2 := by
      rw [A.apply_norm_sq_eq_inner_adjoint_right, hA.adjoint_eq]
      change (⟪x, (A ^ 2) x⟫_ℂ).re = (⟪x, (A * A) x⟫_ℂ).re
      rw [pow_two]
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hcross : RCLike.re ⟪A x, (μ : ℂ) • x⟫_ℂ = μ * M 1 := by
      rw [inner_smul_right]
      change ((μ : ℂ) * ⟪A x, x⟫_ℂ).re = _
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      congr 1
      change RCLike.re ⟪A x, x⟫_ℂ = RCLike.re ⟪x, (A ^ 1) x⟫_ℂ
      rw [pow_one, inner_re_symm]
    rw [hM₀, hM₂, @norm_sub_sq ℂ, hcross, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
    have hμ : μ = M 1 / ‖x‖ ^ 2 := by dsimp [μ]; rw [hM₀]
    rw [hμ]
    field_simp
    ring
  · intro ι l H _ _ _ A x hA hA₁ hx h
    have hbound (i : ι) : (‖A i (x i) - x i‖ / ‖x i‖) ^ 2 ≤
        1 - (⟪x i, A i (x i)⟫_ℂ).re / ‖x i‖ ^ 2 := by
      let B := 1 - A i
      have hB : 0 ≤ B := sub_nonneg.mpr (hA₁ i)
      have hAB : 0 ≤ A i * B := Commute.mul_nonneg (hA i) hB
        (Commute.sub_right (Commute.one_right _) (Commute.refl _))
      have hBB : B ^ 2 ≤ B := by
        apply sub_nonneg.mp
        convert hAB using 1
        dsimp [B]
        noncomm_ring
      have hle := (le_def.mp hBB).re_inner_nonneg_right (x i)
      change 0 ≤ (⟪x i, (B - B ^ 2) (x i)⟫_ℂ).re at hle
      rw [sub_apply, inner_sub_right, Complex.sub_re, sub_nonneg] at hle
      have hsq : (⟪x i, (B ^ 2) (x i)⟫_ℂ).re = ‖B (x i)‖ ^ 2 := by
        rw [B.apply_norm_sq_eq_inner_adjoint_right, (IsSelfAdjoint.of_nonneg hB).adjoint_eq]
        rfl
      rw [hsq, show B (x i) = x i - A i (x i) by rfl, norm_sub_rev] at hle
      rw [inner_sub_right, Complex.sub_re, show (⟪x i, x i⟫_ℂ).re = ‖x i‖ ^ 2 from
        inner_self_eq_norm_sq (𝕜 := ℂ) (x i)] at hle
      rw [div_pow, one_sub_div (pow_ne_zero _ (norm_ne_zero_iff.mpr (hx i)))]
      exact div_le_div_of_nonneg_right hle (by positivity)
    have hsq := squeeze_zero (fun i ↦ sq_nonneg (‖A i (x i) - x i‖ / ‖x i‖)) hbound
      (by simpa using h.const_sub (1 : ℝ))
    simpa [Real.sqrt_sq (div_nonneg (norm_nonneg _) (norm_nonneg _))] using hsq.sqrt

/-- A vanishing annular residual implies vanishing weight outside any fixed window whose
interior contains the target energy. `module: annulus-counterexamples.window_weight` -/
theorem tendsto_window_weight {ι K : Type*} {l : Filter ι} {H : ι → Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, FiniteDimensional ℂ (H i)]
    (t : ℝ) (ht : 0 < t) (D : ∀ i, H i →L[ℂ] H i) (hD : ∀ i, 0 ≤ D i)
    (X : ∀ i, K →L[ℂ] H i) (Δ : K →L[ℂ] K) (hΔ : 0 ≤ Δ)
    (e : K) (δ : ℝ) (he : Δ e = (δ : ℂ) • e)
    (hR : Tendsto (fun i ↦ ‖exp (-t • D i) ∘L X i - X i ∘L exp (-t • Δ)‖) l (𝓝 0))
    (E' E : ℝ) (h₁ : E' < δ) (h₂ : δ < E) :
    Tendsto (fun i ↦ ‖X i e - ((spectralSubspaceLE (D i) E).starProjection -
      (spectralSubspaceLE (D i) E').starProjection) (X i e)‖) l (𝓝 0) := by
  let R (i : ι) := exp (-t • D i) ∘L X i - X i ∘L exp (-t • Δ)
  let P (i : ι) (s : ℝ) := (spectralSubspaceLE (D i) s).starProjection
  change Tendsto (fun i ↦ ‖R i‖) l (𝓝 0) at hR
  have hRe : Tendsto (fun i ↦ ‖R i e‖) l (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ (R i).le_opNorm e)
      (by simpa using hR.mul_const ‖e‖)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) (show Tendsto
    (fun i ↦ ‖R i e‖ / (Real.exp (-t * δ) - Real.exp (-t * E)) +
      ‖R i e‖ / (Real.exp (-t * E') - Real.exp (-t * δ))) l (𝓝 0) from by
    simpa using (hRe.div_const _).add (hRe.div_const _))
  change ‖X i e - (P i E - P i E') (X i e)‖ ≤ _
  rw [show X i e - (P i E - P i E') (X i e) =
      (1 - P i E) (X i e) + P i E' (X i e) by
    simp only [sub_apply, one_apply_eq_self]; abel]
  obtain ⟨hu, hl⟩ := norm_window_le t ht (D i) (hD i) (X i) Δ hΔ e δ he
  exact (norm_add_le _ _).trans (add_le_add (hu E h₂) (hl E' h₁))

private theorem diagonal_apply (d : Fin 2 → ℝ) (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Matrix.diagonal (fun j ↦ (d j : ℂ))) x) i =
      (d i : ℂ) * x i := by
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]

open scoped ComplexOrder in
private theorem diagonal_nonneg (d : Fin 2 → ℝ) (hd : ∀ i, 0 ≤ d i) :
    0 ≤ Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Matrix.diagonal (fun i ↦ (d i : ℂ))) := by
  rw [nonneg_iff_isPositive, ← isPositive_toLinearMap_iff,
    Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.isPositive_toEuclideanLin_iff,
    Matrix.posSemidef_diagonal_iff]
  exact fun i ↦ RCLike.ofReal_nonneg.mpr (hd i)

private theorem exp_diagonal_apply (d : Fin 2 → ℝ) (s : ℝ)
    (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    (exp (-s • Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      (Matrix.diagonal (fun j ↦ (d j : ℂ)))) x) i =
      (Real.exp (-s * d i) : ℂ) * x i := by
  let D := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Matrix.diagonal (fun j ↦ (d j : ℂ)))
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  have he (j : Fin 2) : (-s • D) (b j) = ((-s * d j : ℝ) : ℂ) • b j := by
    ext k
    simp only [smul_apply, PiLp.smul_apply, D, diagonal_apply, b, EuclideanSpace.basisFun_apply,
      PiLp.single_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_neg]
    split_ifs with h
    · subst k
      ring
    · simp
  have hD : exp (-s • D) =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (Matrix.diagonal (fun j ↦ (Real.exp (-s * d j) : ℂ))) := by
    apply ContinuousLinearMap.coe_injective
    apply b.toBasis.ext
    intro j
    change exp (-s • D) (b j) = _
    rw [exp_apply_of_apply_eq_smul _ _ _ (he j), ← Complex.exp_eq_exp_ℂ,
      ← Complex.ofReal_exp]
    ext k
    change (Real.exp (-s * d j) : ℂ) * b j k =
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (Matrix.diagonal (fun j ↦ (Real.exp (-s * d j) : ℂ))) (b j)) k
    rw [diagonal_apply]
    simp only [b, EuclideanSpace.basisFun_apply, PiLp.single_apply]
    split_ifs with h
    · subst k
      rfl
    · simp
  change (exp (-s • D) x) i = _
  rw [hD, diagonal_apply]

/-- A positive two-level generator can reproduce an eigenvector's first ratio while
its second moment has the extra factor `1 + u ^ 2`. `module: annulus-counterexamples.one_ratio` -/
theorem exists_one_ratio (t b c lam u : ℝ) (ht : 0 < t) (_hc : 0 < c) (hl : 0 < lam)
    (hu : 0 < u) (hu₁ : u < 1) (h : lam * (1 + u) ≤ 1) :
    ∃ (D : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (v : EuclideanSpace ℂ (Fin 2)), 0 ≤ D ∧
      let x := exp (-b • D) v
      let M (j : ℕ) := ⟪x, exp ((-(j : ℝ) * t) • D) x⟫_ℂ
      M 0 = 2 * (c : ℂ) ^ 2 ∧ M 1 = (lam : ℂ) * M 0 ∧
        M 2 = (lam : ℂ) ^ 2 * (1 + (u : ℂ) ^ 2) * M 0 := by
  let q : Fin 2 → ℝ := ![lam * (1 + u), lam * (1 - u)]
  have hq₀ (i : Fin 2) : 0 < q i := by
    fin_cases i
    · exact mul_pos hl (by linarith)
    · exact mul_pos hl (by linarith)
  have hq₁ (i : Fin 2) : q i ≤ 1 := by
    fin_cases i
    · exact h
    · exact (mul_le_mul_of_nonneg_left (by linarith) hl.le).trans h
  let d (i : Fin 2) := -Real.log (q i) / t
  let D := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Matrix.diagonal (fun j ↦ (d j : ℂ)))
  let v : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 fun i ↦ ((c * Real.exp (b * d i) : ℝ) : ℂ)
  refine ⟨D, v, diagonal_nonneg d (fun i ↦
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos (hq₀ i).le (hq₁ i))) ht.le), ?_⟩
  intro x M
  have hx (i : Fin 2) : x i = (c : ℂ) := by
    change (exp (-b • D) v) i = _
    rw [exp_diagonal_apply]
    change (Real.exp (-b * d i) : ℂ) * ((c * Real.exp (b * d i) : ℝ) : ℂ) = _
    rw [← Complex.ofReal_mul, mul_left_comm, ← Real.exp_add]
    simp
  have hexp (i : Fin 2) (j : ℕ) : Real.exp (-((j : ℝ) * t) * d i) = q i ^ j := by
    rw [show -((j : ℝ) * t) * d i = j * Real.log (q i) by dsimp [d]; field_simp,
      Real.exp_nat_mul, Real.exp_log (hq₀ i)]
  have hM (j : ℕ) : M j = (c : ℂ) ^ 2 * ((q 0 : ℂ) ^ j + (q 1 : ℂ) ^ j) := by
    have hcoord (i : Fin 2) : (exp ((-(j : ℝ) * t) • D) x) i = (q i : ℂ) ^ j * (c : ℂ) := by
      rw [show -(j : ℝ) * t = -((j : ℝ) * t) by ring, exp_diagonal_apply d,
        hexp, Complex.ofReal_pow, hx]
    dsimp only [M]
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [hcoord, hx, RCLike.inner_apply, Complex.conj_ofReal]
    ring
  rw [hM 0, hM 1, hM 2, show q 0 = lam * (1 + u) from rfl, show q 1 = lam * (1 - u) from rfl]
  simp only [pow_zero, pow_one, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_one]
  exact ⟨by ring, by ring, by ring⟩

/-- The two-level weight-loss example has constant Gram norm, loses all target weight, and
its first ratio tends to the heat weight at the other energy.
`module: annulus-counterexamples.weight_loss` -/
theorem tendsto_weight_loss (t b c Δ E : ℝ) (_ht : 0 < t) (hc : 0 < c)
    (_hΔ : 0 ≤ Δ) (_hE : 0 ≤ E) (_hne : E ≠ Δ) (θ : ℕ → ℝ)
    (hθ : Tendsto θ atTop (𝓝 (Real.pi / 2))) :
    let D := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      (Matrix.diagonal (fun i ↦ ((![Δ, E] : Fin 2 → ℝ) i : ℂ)))
    let v (N : ℕ) : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2
      ![((c * Real.cos (θ N) : ℝ) : ℂ),
        ((c * (Real.exp (-b * (Δ - E)) * Real.sin (θ N)) : ℝ) : ℂ)]
    let x (N : ℕ) := exp (-b • D) (v N)
    (∀ N, ‖x N‖ ^ 2 = c ^ 2 * Real.exp (-2 * b * Δ)) ∧
      Tendsto (fun N ↦ ‖⟪EuclideanSpace.single 0 1, x N⟫_ℂ‖) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ (⟪x N, exp (-t • D) (x N)⟫_ℂ).re / ‖x N‖ ^ 2)
        atTop (𝓝 (Real.exp (-t * E))) := by
  intro D v x
  let d : Fin 2 → ℝ := ![Δ, E]
  have hD : D = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      (Matrix.diagonal (fun i ↦ (d i : ℂ))) := rfl
  let a := c * Real.exp (-b * Δ)
  have hx₀ (N : ℕ) : x N 0 = ((a * Real.cos (θ N) : ℝ) : ℂ) := by
    dsimp only [x]
    rw [hD, exp_diagonal_apply]
    change (Real.exp (-b * Δ) : ℂ) * ((c * Real.cos (θ N) : ℝ) : ℂ) = _
    rw [← Complex.ofReal_mul]
    congr 1
    dsimp [a]
    ring
  have hx₁ (N : ℕ) : x N 1 = ((a * Real.sin (θ N) : ℝ) : ℂ) := by
    dsimp only [x]
    rw [hD, exp_diagonal_apply]
    change (Real.exp (-b * E) : ℂ) *
      ((c * (Real.exp (-b * (Δ - E)) * Real.sin (θ N)) : ℝ) : ℂ) = _
    rw [← Complex.ofReal_mul]
    congr 1
    dsimp [a]
    rw [show Real.exp (-b * E) * (c * (Real.exp (-b * (Δ - E)) * Real.sin (θ N))) =
      c * (Real.exp (-b * E) * Real.exp (-b * (Δ - E))) * Real.sin (θ N) by ring,
      ← Real.exp_add, show -b * E + -b * (Δ - E) = -b * Δ by ring]
  have hnorm (N : ℕ) : ‖x N‖ ^ 2 = a ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hx₀, hx₁]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
    rw [← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  have hcos : Tendsto (fun N ↦ Real.cos (θ N)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_cos.tendsto _).comp hθ
  have hsin : Tendsto (fun N ↦ Real.sin (θ N)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_sin.tendsto _).comp hθ
  refine ⟨fun N ↦ ?_, ?_, ?_⟩
  · rw [hnorm, show -2 * b * Δ = -b * Δ + -b * Δ by ring, Real.exp_add]
    dsimp [a]
    ring
  · simp only [EuclideanSpace.inner_single_left, map_one, one_mul, hx₀,
      Complex.norm_real, Real.norm_eq_abs]
    simpa using (hcos.const_mul a).abs
  · have heq (N : ℕ) : (⟪x N, exp (-t • D) (x N)⟫_ℂ).re / ‖x N‖ ^ 2 =
        Real.cos (θ N) ^ 2 * Real.exp (-t * Δ) + Real.sin (θ N) ^ 2 * Real.exp (-t * E) := by
      rw [hD]
      simp only [PiLp.inner_apply, Fin.sum_univ_two, exp_diagonal_apply, hx₀, hx₁,
        RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_add,
        Complex.ofReal_re, hnorm]
      change (Real.exp (-t * Δ) * (a * Real.cos (θ N)) * (a * Real.cos (θ N)) +
        Real.exp (-t * E) * (a * Real.sin (θ N)) * (a * Real.sin (θ N))) / a ^ 2 = _
      have ha : a ≠ 0 := (mul_pos hc (Real.exp_pos _)).ne'
      field_simp
    simp_rw [heq]
    simpa using ((hcos.pow 2).mul_const (Real.exp (-t * Δ))).add
      ((hsin.pow 2).mul_const (Real.exp (-t * E)))

/-- A vanishing heat defect and asymptotically unit norm can coexist with a diverging
undamped energy moment. `module: annulus-counterexamples.tail` -/
theorem exists_unbounded_tail (t Δ : ℝ) (ht : 0 < t) (hΔ : 0 ≤ Δ) :
    ∃ (D : ℕ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (x : ℕ → EuclideanSpace ℂ (Fin 2)), (∀ N, 0 ≤ D N) ∧
      Tendsto (fun N ↦ ‖x N‖) atTop (𝓝 1) ∧
      Tendsto (fun N ↦ ‖exp (-t • D N) (x N) - (Real.exp (-t * Δ) : ℂ) • x N‖)
        atTop (𝓝 0) ∧ Tendsto (fun N ↦ ‖D N (x N)‖) atTop atTop := by
  let n (N : ℕ) : ℝ := N + 1
  have hn (N : ℕ) : 0 < n N := by dsimp [n]; positivity
  let d (N : ℕ) : Fin 2 → ℝ := ![Δ, n N ^ 2]
  let D (N : ℕ) := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
    (Matrix.diagonal (fun i ↦ (d N i : ℂ)))
  let x (N : ℕ) : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, (((n N)⁻¹ : ℝ) : ℂ)]
  have hx₀ (N : ℕ) : x N 0 = 1 := rfl
  have hx₁ (N : ℕ) : x N 1 = ((n N)⁻¹ : ℝ) := rfl
  have hnTop : Tendsto n atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have hinv := tendsto_inv_atTop_zero.comp hnTop
  refine ⟨D, x, fun N ↦ diagonal_nonneg _ (fun i ↦ ?_), ?_, ?_, ?_⟩
  · fin_cases i
    · exact hΔ
    · exact sq_nonneg _
  · have hs : Tendsto (fun N ↦ ‖x N‖ ^ 2) atTop (𝓝 1) := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hx₀, hx₁, norm_one, one_pow,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simpa using (hinv.pow 2).const_add (1 : ℝ)
    simpa [Real.sqrt_sq (norm_nonneg _)] using hs.sqrt
  · refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hinv
    let r := exp (-t • D N) (x N) - (Real.exp (-t * Δ) : ℂ) • x N
    change ‖r‖ ≤ (n N)⁻¹
    have hr₀ : r 0 = 0 := by
      change ((exp (-t • D N)) (x N)) 0 - (Real.exp (-t * Δ) : ℂ) * x N 0 = 0
      rw [exp_diagonal_apply (d N), show d N 0 = Δ from rfl, sub_self]
    have hr₁ : r 1 = (((Real.exp (-t * n N ^ 2) - Real.exp (-t * Δ)) * (n N)⁻¹ : ℝ) : ℂ) := by
      change ((exp (-t • D N)) (x N)) 1 - (Real.exp (-t * Δ) : ℂ) * x N 1 = _
      rw [exp_diagonal_apply (d N), show d N 1 = n N ^ 2 from rfl, hx₁, Complex.ofReal_mul,
        Complex.ofReal_sub, sub_mul]
    have hdiff : |Real.exp (-t * n N ^ 2) - Real.exp (-t * Δ)| ≤ 1 := by
      have h₀ := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (sq_nonneg (n N)))
      have h₁ := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) hΔ)
      exact abs_le.mpr ⟨by linarith [Real.exp_pos (-t * n N ^ 2)],
        by linarith [Real.exp_pos (-t * Δ)]⟩
    have hnorm : ‖r‖ = ‖r 1‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hr₀]
      simp
    rw [hnorm, hr₁, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (hn N).le)]
    simpa using mul_le_mul_of_nonneg_right hdiff (inv_nonneg.mpr (hn N).le)
  · refine tendsto_atTop_mono (fun N ↦ ?_) hnTop
    have hcoord : (D N (x N)) 1 = (n N : ℂ) := by
      rw [diagonal_apply, hx₁, ← Complex.ofReal_mul]
      congr 1
      change n N ^ 2 * (n N)⁻¹ = n N
      field_simp
    calc
      n N = ‖(D N (x N)) 1‖ := by
        rw [hcoord, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hn N)]
      _ ≤ ‖D N (x N)‖ := PiLp.norm_apply_le _ _

end CftAnyons.Annulus
