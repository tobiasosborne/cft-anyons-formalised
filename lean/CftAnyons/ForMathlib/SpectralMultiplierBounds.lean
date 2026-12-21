/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.CfcFiniteSpectrum
public import CftAnyons.ForMathlib.DiagonalBounds
public import CftAnyons.ForMathlib.EffectCompression
public import CftAnyons.ForMathlib.LoewnerForm
public import CftAnyons.ForMathlib.ProjectionCoefficients
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-! # Spectral multiplier bounds on reducing subspaces -/

@[expose] public section

open NormedSpace ContinuousLinearMap Module
open scoped InnerProduct InnerProductSpace

namespace CftAnyons

universe u

/-- The spectrum of the negative generator is nonpositive if its exponential is at most one. -/
theorem spectrum_nonpos_of_exp_neg_le_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {D : E →L[ℂ] E} (hD : IsSelfAdjoint D)
    (hle : exp (-D) ≤ 1) : ∀ t ∈ spectrum ℝ (-D), t ≤ 0 := by
  have h := (cfc_le_iff Real.exp (fun _ : ℝ ↦ 1) (-D) (ha := hD.neg)).1
  rw [CFC.real_exp_eq_normedSpace_exp hD.neg, cfc_const_one (R := ℝ) (a := -D) (ha := hD.neg)] at h
  intro t ht
  exact Real.exp_le_one_iff.mp (h hle t ht)

/-- On a reducing band, the norm of the generator times the heat contraction is at most one. -/
theorem norm_generator_comp_heat_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {X D P : E →L[ℂ] E}
    (hX : X ≤ 1) (hD : IsSelfAdjoint D) (hP : IsStarProjection P)
    (hPX : Commute P X) (hDP : D ∘L P = D) (hXD : X ∘L P = exp (-D) ∘L P) :
    ‖D ∘L X‖ ≤ 1 := by
  have hD' : D * (1 - P) = 0 := by rw [mul_sub, mul_one, show D * P = D from hDP, sub_self]
  have h₀ : exp (-D) * (1 - P) = 1 - P := by
    have h : (-D) ∘L (1 - P) = (1 - P) ∘L 0 := by
      change (-D) * (1 - P) = (1 - P) * 0
      rw [neg_mul, hD', neg_zero, mul_zero]
    have h := exp_comp_eq_comp_exp h
    rw [exp_zero, one_def, comp_id] at h
    exact h
  have he : exp (-D) = X * P + (1 - P) := by
    calc
      exp (-D) = exp (-D) * (P + (1 - P)) := by rw [add_sub_cancel, mul_one]
      _ = _ := by rw [mul_add, h₀, ← show X * P = exp (-D) * P from hXD]
  have hle : exp (-D) ≤ 1 := by
    rw [ContinuousLinearMap.le_def]
    have hpos := (ContinuousLinearMap.le_def.mp hX).adjoint_conj P
    change (P† ∘L (1 - X) ∘L P).IsPositive at hpos
    rw [hP.isSelfAdjoint.adjoint_eq] at hpos
    have h : 1 - exp (-D) = P * (1 - X) * P := by
      rw [he, mul_sub, mul_one, sub_mul, hPX.eq, mul_assoc, hP.isIdempotentElem.eq]
      abel
    exact h ▸ hpos
  have hspec := spectrum_nonpos_of_exp_neg_le_one hD hle
  have heq : D ∘L X = D * exp (-D) := by
    change D * X = D * exp (-D)
    rw [he, mul_add, hD', add_zero, ← hPX.eq, ← mul_assoc, show D * P = D from hDP]
  have hident : cfc (fun x : ℝ ↦ -x * Real.exp x) (-D) = D * exp (-D) := by
    rw [cfc_mul _ _ _ (by fun_prop) (by fun_prop), cfc_neg_id (R := ℝ) (-D) hD.neg, neg_neg,
      CFC.real_exp_eq_normedSpace_exp hD.neg]
  rw [heq, ← hident]
  refine norm_cfc_le zero_le_one fun t ht ↦ ?_
  have htn := hspec t ht
  rw [Real.norm_of_nonneg (mul_nonneg (neg_nonneg.mpr htn) (Real.exp_pos _).le)]
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at he
  nlinarith [Real.exp_pos t]

/-- A map whose adjoint square is a projection is supported on that projection, has an
orthogonal range projection and is a contraction. -/
theorem partial_isometry_support {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {B : E →L[ℂ] F} {P : E →L[ℂ] E} (hP : IsStarProjection P)
    (hB : B† ∘L B = P) : B ∘L P = B ∧ IsStarProjection (B ∘L B†) ∧ ‖B‖ ≤ 1 := by
  have hpx (x : E) : B (P x) = B x := by
    have hz : P (P x - x) = 0 := by
      rw [map_sub, ← mul_apply_eq_comp, hP.isIdempotentElem.eq, sub_self]
    have hm : P x - x ∈ B.ker := by
      rw [← ker_adjoint_comp_self, hB]
      exact hz
    simpa only [LinearMap.mem_ker, coe_coe, map_sub, sub_eq_zero] using hm
  have hBP : B ∘L P = B := ext hpx
  refine ⟨hBP, ⟨?_, ?_⟩, ?_⟩
  · change (B ∘L B†) ∘L (B ∘L B†) = B ∘L B†
    rw [comp_assoc, ← comp_assoc (B†) B (B†), hB, ← comp_assoc B P, hBP]
  · change (B ∘L B†)† = B ∘L B†
    rw [adjoint_comp, adjoint_adjoint]
  · refine B.opNorm_le_bound zero_le_one fun x ↦ ?_
    have h := (norm_map_le_norm_iff_le B).2 ?_ x
    · simpa only [one_mul] using h
    rw [hB, ← one_def, ← sub_nonneg]
    exact hP.one_sub.nonneg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

local instance completeSpaceOfFiniteDimensionalMultiplier {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] : CompleteSpace V :=
  FiniteDimensional.completeSpace ℂ V

/-- A complex multiplier of the real spectrum acts by its value on each eigenvector. -/
theorem cfc_re_apply_eigenvector {A : E →L[ℂ] E} (hA : IsSelfAdjoint A)
    (F : ℝ → ℂ) {e : ℝ} {x : E} (hx : A x = (e : ℂ) • x) :
    cfc (fun z : ℂ ↦ F z.re) A x = F e • x := by
  simpa only [Complex.ofReal_re] using
    cfc_apply_of_apply_eq_smul (fun z : ℂ ↦ F z.re) A hx hA.isStarNormal

/-- A bounded multiplier continuous at zero admits an action estimate in terms of the
vector and its image under the nonnegative operator. -/
theorem norm_cfc_sub_one_apply_le (F : ℝ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ x ≥ 0, ‖F x‖ ≤ M) (hFc : ContinuousAt F 0) (hF₀ : F 0 = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      [FiniteDimensional ℂ V] {A : V →L[ℂ] V} (_hA : 0 ≤ A) (x : V),
      ‖cfc (fun z : ℂ ↦ F z.re) A x - x‖ ≤ ε * ‖x‖ + C * ‖A x‖ := by
  obtain ⟨δ, hδ, hFδ⟩ := Metric.continuousAt_iff.mp hFc ε hε
  refine ⟨(M + 1) / δ, by positivity, ?_⟩
  intro E _ _ _ A hA x
  let h := hA.isSelfAdjoint.isSymmetric
  let b := h.eigenvectorBasis (n := finrank ℂ E) rfl
  let e : Fin (finrank ℂ E) → ℝ := h.eigenvalues rfl
  have hb (i) : A (b i) = (e i : ℂ) • b i := h.apply_eigenvectorBasis rfl i
  have he (i) : 0 ≤ e i := by
    have hp := (ContinuousLinearMap.le_def.mp hA).re_inner_nonneg_right (b i)
    simpa only [sub_zero, hb, inner_smul_right, inner_self_eq_norm_sq_to_K,
      b.norm_eq_one, one_pow, RCLike.ofReal_one, mul_one, Complex.ofReal_re,
      RCLike.re_eq_complex_re] using hp
  let a i := if e i < δ then F (e i) - 1 else 0
  let d i := if e i < δ then 0 else F (e i) - 1
  have hsplit : cfc (fun z : ℂ ↦ F z.re) A - 1 = b.diagonalCLM a + b.diagonalCLM d := by
    apply ContinuousLinearMap.coe_injective
    apply b.toBasis.ext
    intro i
    change cfc (fun z : ℂ ↦ F z.re) A (b i) - b i =
      b.diagonalCLM a (b i) + b.diagonalCLM d (b i)
    rw [cfc_re_apply_eigenvector hA.isSelfAdjoint F (hb i), b.diagonalCLM_apply_basis,
      b.diagonalCLM_apply_basis, ← add_smul]
    conv_lhs => rhs; rw [← one_smul ℂ (b i)]
    rw [← sub_smul]
    simp only [a, d]
    split_ifs <;> simp
  have ha : ‖b.diagonalCLM a‖ ≤ ε := by
    refine b.opNorm_le_of_diagonal (b.diagonalCLM_apply_basis a) hε.le fun i ↦ ?_
    by_cases hi : e i < δ
    · have hdist : dist (e i) 0 < δ := by simpa [Real.dist_0_eq_abs, abs_of_nonneg (he i)] using hi
      simpa only [a, ite_eq_left hi, dist_eq_norm, hF₀] using (hFδ hdist).le
    · simp [a, hi, hε.le]
  have hd : ‖b.diagonalCLM d x‖ ≤ (M + 1) / δ * ‖A x‖ := by
    have hcompare := b.norm_apply_le_of_diagonal
      (S := (((M + 1) / δ : ℝ) : ℂ) • A) (s := fun i ↦ (((M + 1) / δ : ℝ) : ℂ) * e i)
      (b.diagonalCLM_apply_basis d) (fun i ↦ by rw [smul_apply, hb, smul_smul]) ?_ x
    · simpa only [smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg
        (by positivity : 0 ≤ (M + 1) / δ)] using hcompare
    · intro i
      by_cases hi : e i < δ
      · simpa only [d, ite_eq_left hi, norm_zero] using
          (norm_nonneg ((((M + 1) / δ : ℝ) : ℂ) * e i))
      · simp only [d, ite_eq_right hi, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (he i), Real.norm_of_nonneg (by positivity : 0 ≤ (M + 1) / δ)]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one]
        exact (add_le_add (hF (e i) (he i)) (le_refl 1)).trans
          (by
            rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
            exact mul_le_mul_of_nonneg_left (le_of_not_gt hi) (by positivity))
  change ‖(cfc (fun z : ℂ ↦ F z.re) A - 1) x‖ ≤ _
  rw [hsplit, add_apply]
  exact (norm_add_le _ _).trans (add_le_add ((b.diagonalCLM a).le_of_opNorm_le ha x) hd)

/-- The norm of a multiplier compressed to a reducing projection is bounded by the
supremum over energies above the form bound on its range. -/
theorem norm_cfc_comp_complement_le {A Q : E →L[ℂ] E} (hA : IsSelfAdjoint A)
    (hQ : IsStarProjection Q) (hAQ : Commute A Q) {g r : ℝ} (hr : 0 ≤ r)
    (hgap : g • Q ≤ Q ∘L A ∘L Q) (F : ℝ → ℂ) (hF : ∀ x ≥ g, ‖F x‖ ≤ r) :
    ‖cfc (fun z : ℂ ↦ F z.re) A ∘L Q‖ ≤ r := by
  classical
  let b := hA.isSymmetric.eigenvectorBasis (n := finrank ℂ E) rfl
  let e : Fin (finrank ℂ E) → ℝ := hA.isSymmetric.eigenvalues rfl
  let T := cfc (fun z : ℂ ↦ F z.re) A
  let S := b.diagonalCLM (fun i ↦ if g ≤ e i then F (e i) else 0)
  have heq : T ∘L Q = Q ∘L S := by
    apply ContinuousLinearMap.coe_injective
    apply b.toBasis.ext
    intro i
    change T (Q (b i)) = Q (S (b i))
    have hb : A (b i) = (e i : ℂ) • b i := hA.isSymmetric.apply_eigenvectorBasis rfl i
    have hQb : A (Q (b i)) = (e i : ℂ) • Q (b i) := by
      rw [← mul_apply_eq_comp, hAQ.eq, mul_apply_eq_comp, hb, map_smul]
    rw [show T (Q (b i)) = F (e i) • Q (b i) from cfc_re_apply_eigenvector hA F hQb]
    dsimp only [S]
    rw [b.diagonalCLM_apply_basis, map_smul]
    split_ifs with hi
    · rfl
    · suffices hz : Q (b i) = 0 by rw [hz, smul_zero, smul_zero]
      have h := re_inner_le_of_le hgap (b i)
      change RCLike.re ⟪b i, (g • Q) (b i)⟫_ℂ ≤ RCLike.re ⟪b i, (Q ∘L A ∘L Q) (b i)⟫_ℂ at h
      have hmove : ⟪b i, (Q ∘L A ∘L Q) (b i)⟫_ℂ = ⟪Q (b i), A (Q (b i))⟫_ℂ := by
        rw [comp_apply, comp_apply, ← adjoint_inner_left, hQ.isSelfAdjoint.adjoint_eq]
      rw [re_inner_real_smul_apply, hmove, hQb, inner_smul_right, RCLike.re_eq_complex_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
      have hn : (⟪Q (b i), Q (b i)⟫_ℂ).re = ‖Q (b i)‖ ^ 2 :=
        inner_self_eq_norm_sq (𝕜 := ℂ) _
      rw [hn] at h
      have hp : RCLike.re ⟪b i, Q (b i)⟫_ℂ = ‖Q (b i)‖ ^ 2 :=
        re_inner_apply_of_isStarProjection hQ (b i)
      rw [RCLike.re_eq_complex_re] at hp
      rw [hp] at h
      by_contra hz
      have : 0 < (g - e i) * ‖Q (b i)‖ ^ 2 := mul_pos (sub_pos.mpr (lt_of_not_ge hi))
        (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz))
      linarith
  change ‖T ∘L Q‖ ≤ r
  rw [heq]
  refine (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hQ.norm_le).trans ?_)
  refine b.opNorm_le_of_diagonal (b.diagonalCLM_apply_basis _) hr fun i ↦ ?_
  split_ifs with hi
  · exact hF _ hi
  · simpa

end CftAnyons
