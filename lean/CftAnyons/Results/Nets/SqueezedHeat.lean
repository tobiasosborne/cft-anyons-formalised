/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.RotationWeightSpace
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.InnerProductSpace.l2Space
import CftAnyons.ForMathlib.DiffContOnClApply
import CftAnyons.ForMathlib.HilbertSchmidtSum
import CftAnyons.ForMathlib.ImaginaryTimeSemigroup
import CftAnyons.ForMathlib.TrigonometricImaginaryPart
import CftAnyons.ForMathlib.UpperHalfPlaneUniqueness
import CftAnyons.Results.Nets.MobiusGenerators
import CftAnyons.Results.Nets.PositiveTranslations
import CftAnyons.Results.Nets.RotationWeights
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # The conjugates of a squeezing map by the dilations, at imaginary time

The maps `h c l = mobiusTranslate c * (mobiusRot π * mobiusTranslate (-l⁻¹) * mobiusRot (-π))` send
the positive half-line onto `(c, c + l)`. For a product `k` of two of them the unitaries of
`mobiusDilate t * k * mobiusDilate (-t)` extend to a strip in `t`, and on its upper line they are a
product of two Hilbert–Schmidt operators, up to unitaries.

Module `squeezed-heat`. Let `T` and `T'` be the extensions of the translations and of their
conjugates by the half turn to the upper half-plane. The extension of one factor is
`T (c * exp z) * T' (-(l⁻¹ * exp (-z)))`, and its value on the upper line is
`T (c * I) * T' (l⁻¹ * I)` between dilations. At imaginary `r` the relation
`mobiusRot (2 * r) = τ (tan (r / 2)) * τ' (sin r) * τ (tan (r / 2))` writes the heat of the
rotations as `T (α * I) * T' (β * I) * T (α * I)`, so `T' (β / 2 * I) * T (α * I)` is
Hilbert–Schmidt.

## Main result

* `CftAnyons.exists_extension_dilate_squeeze`: the extension to the strip. -/

@[expose] public section

open Set
open scoped ENNReal InnerProductSpace

namespace CftAnyons

local notation "PSL" => Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : PSL →* unitary (H →L[ℂ] H)}

/-- The conjugate of the translation through `a` by the half turn. -/
local notation "τ'" a:max => mobiusRot Real.pi * mobiusTranslate a * mobiusRot (-Real.pi)

section Group

private theorem mobiusRot_neg_pi_eq_inv : mobiusRot (-Real.pi) = (mobiusRot Real.pi)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← mobiusRot_add, neg_add_cancel]
  simpa using (mobiusRot_periodic 0).symm.trans (by rw [zero_add, mobiusRot_two_pi])

private theorem mobiusDilate_neg (t : ℝ) : mobiusDilate (-t) = (mobiusDilate t)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← mobiusDilate_add, neg_add_cancel, mobiusDilate_zero]

private theorem conj_translate_add (a b : ℝ) : τ' (a + b) = (τ' a) * (τ' b) := by
  rw [mobiusTranslate_add, mobiusRot_neg_pi_eq_inv]
  group

private theorem dilate_mul_conj_translate (t a : ℝ) :
    mobiusDilate t * (τ' a) * mobiusDilate (-t) = τ' (Real.exp (-t) * a) := by
  have h := mobiusDilate_mul_mobiusRot_pi t
  have h' : mobiusRot (-Real.pi) * mobiusDilate (-t) = mobiusDilate t * mobiusRot (-Real.pi) := by
    rw [mobiusRot_neg_pi_eq_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]
    simpa using (mobiusDilate_mul_mobiusRot_pi (-t))
  rw [← mobiusDilate_mul_translate_mul_neg, neg_neg]
  calc _ = mobiusDilate t * mobiusRot Real.pi * mobiusTranslate a *
        (mobiusRot (-Real.pi) * mobiusDilate (-t)) := by group
    _ = _ := by rw [h, h']; group

/-- A rotation is a product of translations and of a translation conjugated by the half turn. -/
private theorem mobiusRot_two_mul {r : ℝ} (hr : Real.cos (r / 2) ≠ 0) :
    mobiusRot (2 * r) =
      mobiusTranslate (Real.tan (r / 2)) * (τ' (Real.sin r)) *
        mobiusTranslate (Real.tan (r / 2)) := by
  obtain ⟨g, hg, hg'⟩ := mobiusRot_matrix (2 * r)
  obtain ⟨p, hp, hp'⟩ := mobiusRot_matrix Real.pi
  obtain ⟨q, hq, hq'⟩ := mobiusRot_matrix (-Real.pi)
  have hsin : Real.sin r = 2 * Real.sin (r / 2) * Real.cos (r / 2) := by
    rw [← Real.sin_two_mul, mul_div_cancel₀ r two_ne_zero]
  have hcos : Real.cos r = 2 * Real.cos (r / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul, mul_div_cancel₀ r two_ne_zero]
  have h1 := Real.sin_sq_add_cos_sq (r / 2)
  rw [mul_div_cancel_left₀ r two_ne_zero, hsin, hcos] at hg'
  rw [← hg, ← hp, ← hq, Real.tan_eq_sin_div_cos, hsin]
  refine congrArg _ (Subtype.ext ?_)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hg', hp', hq', Matrix.mul_apply, Fin.sum_univ_two, neg_div] <;> field_simp <;> grind

end Group

section Extension

/-- The operators `T z` extend the unitaries of the family `g` in the group to the upper half-plane,
as in `HasUpperExtension`. -/
private structure IsExtension (U : PSL →* unitary (H →L[ℂ] H)) (g : ℝ → PSL)
    (T : ℂ → H →L[ℂ] H) : Prop where
  ofReal (a : ℝ) : T a = U (g a)
  norm_le {z : ℂ} (hz : 0 ≤ z.im) : ‖T z‖ ≤ 1
  diffContOnCl (ξ : H) : DiffContOnCl ℂ (fun z ↦ T z ξ) {z | 0 < z.im}

private theorem coe_map_mul (g h : PSL) :
    (U (g * h) : H →L[ℂ] H) = (U g : H →L[ℂ] H) * (U h : H →L[ℂ] H) := by
  rw [map_mul]
  rfl

private theorem norm_coe_map_le (g : PSL) : ‖(U g : H →L[ℂ] H)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by
    rw [ContinuousLinearMap.norm_map_of_mem_unitary (U g).2, one_mul]

private theorem norm_mul_le_one {A B : H →L[ℂ] H} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) : ‖A * B‖ ≤ 1 :=
  (norm_mul_le A B).trans (by simpa using mul_le_mul hA hB (norm_nonneg _) zero_le_one)

namespace IsExtension

variable {g : ℝ → PSL} {T : ℂ → H →L[ℂ] H}

/-- The extension of the family conjugated by group elements. -/
private theorem conj (h : IsExtension U g T) (k k' : PSL) :
    IsExtension U (fun a ↦ k * g a * k') fun z ↦ (U k : H →L[ℂ] H) * T z * (U k' : H →L[ℂ] H) where
  ofReal a := by rw [h.ofReal, coe_map_mul, coe_map_mul]
  norm_le hz :=
    norm_mul_le_one (norm_mul_le_one (norm_coe_map_le k) (h.norm_le hz)) (norm_coe_map_le k')
  diffContOnCl ξ := (U k : H →L[ℂ] H).differentiable.comp_diffContOnCl (h.diffContOnCl _)

/-- The extension on a holomorphic image of another domain, applied to a holomorphic vector. -/
private theorem comp_apply (h : IsExtension U g T) {φ : ℂ → ℂ} {u : ℂ → H} {s : Set ℂ}
    (hs : IsOpen s) (hφ : DiffContOnCl ℂ φ s) (hm : ∀ z ∈ s, 0 < (φ z).im)
    (hu : DiffContOnCl ℂ u s) : DiffContOnCl ℂ (fun z ↦ T (φ z) (u z)) s :=
  .clm_comp_apply h.diffContOnCl
    (fun z hz ↦ h.norm_le (by rwa [Complex.closure_setOfPred_lt_im] at hz)) hφ hm hu hs

variable (hg : ∀ a b, g (a + b) = g a * g b)
include hg

private theorem apply_add (h : IsExtension U g T) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    T ((x + y : ℝ) * Complex.I) = T (x * Complex.I) * T (y * Complex.I) :=
  ContinuousLinearMap.apply_add_mul_I h.diffContOnCl
    (fun a b ↦ by rw [h.ofReal, h.ofReal, h.ofReal, hg, coe_map_mul]) hx hy

private theorem isSelfAdjoint (h : IsExtension U g T) {y : ℝ} (hy : 0 ≤ y) :
    IsSelfAdjoint (T (y * Complex.I)) := by
  refine ContinuousLinearMap.isSelfAdjoint_apply_mul_I h.diffContOnCl (fun a ↦ ?_) hy
  have h0 : g 0 = 1 := by simpa using hg 0 0
  have h1 : g (-a) = (g a)⁻¹ := by rw [eq_inv_iff_mul_eq_one, ← hg, neg_add_cancel, h0]
  rw [h.ofReal, h.ofReal, h1, map_inv]
  rfl

omit hg

private theorem dilate (h : IsExtension U g T) {t r : ℝ} (hr : 0 < r)
    (hd : ∀ a, mobiusDilate t * g a * mobiusDilate (-t) = g (r * a)) {y : ℝ} (hy : 0 ≤ y) :
    T ((r * y : ℝ) * Complex.I) = (U (mobiusDilate t) : H →L[ℂ] H) * T (y * Complex.I) *
      (U (mobiusDilate (-t)) : H →L[ℂ] H) :=
  (ContinuousLinearMap.mul_apply_mul_I_mul h.diffContOnCl h.diffContOnCl hr
    (fun a ↦ by rw [h.ofReal, h.ofReal, ← hd, coe_map_mul, coe_map_mul]) hy).symm

end IsExtension

/-- The translations and their conjugates by the half turn have extensions. -/
private theorem exists_isExtension
    (hc : ∀ ξ : H, Continuous fun g ↦ (U g : H →L[ℂ] H) ξ) (hU : HasPositiveRotationEnergy U) :
    ∃ T T' : ℂ → H →L[ℂ] H,
      IsExtension U mobiusTranslate T ∧ IsExtension U (fun a ↦ τ' a) T' := by
  obtain ⟨T, h1, h2, h3⟩ := hasUpperExtension_mobiusTranslate hc hU
  have h : IsExtension U mobiusTranslate T := ⟨h1, h2 _, h3⟩
  exact ⟨T, _, h, h.conj _ _⟩

end Extension

section Heat

variable {T T' : ℂ → H →L[ℂ] H}

/-- On a vector of weight `n` the product `T (α * I) * T' (β * I) * T (α * I)` with
`α = tanh (σ / 2)` and `β = sinh σ` is the heat `exp (-(2 * σ * n))`. -/
private theorem apply_eq_exp_smul (h : IsExtension U mobiusTranslate T)
    (h' : IsExtension U (fun a ↦ τ' a) T') {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ < 1) {n : ℕ} {ξ : H}
    (hξ : ξ ∈ rotationWeightSpace U n) :
    T (Real.tanh (σ / 2) * Complex.I) (T' (Real.sinh σ * Complex.I)
      (T (Real.tanh (σ / 2) * Complex.I) ξ)) = (Real.exp (-(2 * σ * n)) : ℂ) • ξ := by
  let s : Set ℂ := Metric.ball 0 1 ∩ {z | 0 < z.im}
  have hpi : 1 < Real.pi := by linarith [Real.pi_gt_three]
  have hs : IsOpen s :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hre {z : ℂ} (hz : z ∈ closure s) : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans <|
    mem_closedBall_zero_iff.1 (closure_minimal (inter_subset_left.trans
      Metric.ball_subset_closedBall) Metric.isClosed_closedBall hz)
  have ht : DiffContOnCl ℂ (fun z ↦ Complex.tan (z / 2)) s :=
    DifferentiableOn.diffContOnCl fun z hz ↦
      (DifferentiableAt.fun_comp' z (Complex.differentiableAt_tan.2
        (Complex.cos_half_ne_zero ((hre hz).trans_lt hpi)))
        (by fun_prop : DifferentiableAt ℂ (fun z : ℂ ↦ z / 2) z)).differentiableWithinAt
  have hm (z : ℂ) (hz : z ∈ s) : 0 < (Complex.tan (z / 2)).im :=
    Complex.im_tan_half_pos ((hre (subset_closure hz)).trans_lt hpi) hz.2
  have hd : DiffContOnCl ℂ (fun z ↦ T (Complex.tan (z / 2)) (T' (Complex.sin z)
      (T (Complex.tan (z / 2)) ξ)) - Complex.exp (2 * n * z * Complex.I) • ξ) s :=
    (h.comp_apply hs ht hm (h'.comp_apply hs Complex.differentiable_sin.diffContOnCl
      (fun z hz ↦ Complex.im_sin_pos ((hre (subset_closure hz)).trans_lt
        (by linarith [Real.pi_gt_three])) hz.2)
      (h.comp_apply hs ht hm diffContOnCl_const))).sub
      (Differentiable.diffContOnCl (by fun_prop))
  have key := sub_eq_zero.1 <| Complex.eq_zero_mul_I_of_forall_abs_lt hd (fun r hr ↦ ?_) h0 h1
  · rw [Complex.sin_mul_I, show (σ : ℂ) * Complex.I / 2 = (σ / 2 : ℂ) * Complex.I by ring,
      Complex.tan_mul_I] at key
    push_cast
    rw [key]
    congr 2
    linear_combination (2 * n * σ : ℂ) * Complex.I_mul_I
  · have hcos : Complex.cos ((r : ℂ) / 2) ≠ 0 :=
      Complex.cos_half_ne_zero (by simpa using hr.trans hpi)
    have h2 := mem_rotationWeightSpace.1 hξ (2 * r)
    rw [mobiusRot_two_mul (by exact_mod_cast hcos), coe_map_mul, coe_map_mul, ← h.ofReal,
      ← h'.ofReal] at h2
    push_cast at h2
    rw [sub_eq_zero]
    refine h2.trans ?_
    congr 2
    ring

/-- An orthonormal basis of weight vectors, with a finite partition function. -/
private theorem exists_hilbertBasis_weights
    (hc : ∀ ξ : H, Continuous fun g ↦ (U g : H →L[ℂ] H) ξ) (hU : HasPositiveRotationEnergy U)
    (hh : HasTraceClassRotationHeat U) :
    ∃ (ι : Type) (f : HilbertBasis ι ℂ H) (m : ι → ℕ),
      (∀ j, f j ∈ rotationWeightSpace U (m j)) ∧
      ∀ t : ℝ, 0 < t → Summable fun j ↦ Real.exp (-(t * m j)) := by
  have := hh.finiteDimensional
  have ho : OrthogonalFamily ℂ (fun n : ℕ ↦ rotationWeightSpace U n)
      fun n ↦ (rotationWeightSpace U n).subtypeₗᵢ := by
    intro m n hmn ξ η
    have hd : ((n : ℂ) - m) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmn.symm)
    have h := ContinuousLinearMap.inner_map_map_of_mem_unitary
      (U (mobiusRot (Real.pi / (n - m)))).2 (ξ : H) η
    rw [mem_rotationWeightSpace.mp ξ.2, mem_rotationWeightSpace.mp η.2, inner_smul_left,
      inner_smul_right, ← Complex.exp_conj, ← mul_assoc, ← Complex.exp_add] at h
    have he : (starRingEnd ℂ) (((m : ℤ) : ℂ) * ((Real.pi / (n - m) : ℝ) : ℂ) * Complex.I) +
        ((n : ℤ) : ℂ) * ((Real.pi / (n - m) : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I := by
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast]
      push_cast
      field_simp
      ring
    rwa [he, Complex.exp_pi_mul_I, neg_one_mul, neg_eq_self] at h
  let v (n : ℕ) := stdOrthonormalBasis ℂ (rotationWeightSpace U n)
  have hsp : ⊤ ≤ (Submodule.span ℂ (range fun a : (n : ℕ) × Fin (Module.finrank ℂ
      (rotationWeightSpace U n)) ↦ (rotationWeightSpace U a.1).subtypeₗᵢ
        (v a.1 a.2))).topologicalClosure := by
    rw [← topologicalClosure_iSup_rotationWeightSpace hc hU]
    refine Submodule.topologicalClosure_mono (iSup_le fun n ξ hξ ↦ ?_)
    have h := congrArg (Subtype.val) ((v n).sum_repr ⟨ξ, hξ⟩)
    rw [← show _ = ξ from h, Submodule.coe_sum]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨n, i⟩, rfl⟩)
  refine ⟨_, .mk (ho.orthonormal_sigma_orthonormal fun n ↦ (v n).orthonormal) hsp, Sigma.fst,
    fun j ↦ ?_, fun t ht ↦ ?_⟩
  · rw [HilbertBasis.coe_mk]
    exact (v j.1 j.2).2
  · refine (summable_sigma_of_nonneg fun _ ↦ (Real.exp_pos _).le).2
      ⟨fun n ↦ .of_finite, (hh.summable t ht).congr fun n ↦ ?_⟩
    simp

/-- The product of the two extensions at imaginary points is a Hilbert–Schmidt operator. -/
private theorem tsum_apply_mul_apply_ne_top
    (hc : ∀ ξ : H, Continuous fun g ↦ (U g : H →L[ℂ] H) ξ) (hU : HasPositiveRotationEnergy U)
    (hh : HasTraceClassRotationHeat U) (h : IsExtension U mobiusTranslate T)
    (h' : IsExtension U (fun a ↦ τ' a) T') {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {ι : Type*}
    (b : HilbertBasis ι ℂ H) :
    ∑' i, ‖(T' (q * Complex.I) * T (p * Complex.I)) (b i)‖ₑ ^ 2 ≠ ∞ := by
  obtain ⟨σ, ⟨h0, h1⟩, hσp, hσq⟩ : ∃ σ : ℝ, σ ∈ Ioo 0 1 ∧ Real.tanh (σ / 2) < p ∧
      Real.sinh σ / 2 < q := by
    have hc : Continuous fun σ : ℝ ↦ Real.tanh (σ / 2) := by
      simp only [Real.tanh_eq_sinh_div_cosh]
      exact Continuous.div₀ (by fun_prop) (by fun_prop) fun σ ↦ (Real.cosh_pos _).ne'
    have e1 : ∀ᶠ σ : ℝ in nhds 0, Real.tanh (σ / 2) < p :=
      hc.continuousAt.eventually_lt continuousAt_const (by simpa using hp)
    have e2 : ∀ᶠ σ : ℝ in nhds 0, Real.sinh σ / 2 < q :=
      (by fun_prop : Continuous fun σ : ℝ ↦ Real.sinh σ / 2).continuousAt.eventually_lt
        continuousAt_const (by simpa using hq)
    have e3 : ∀ᶠ σ : ℝ in nhdsWithin 0 (Ioi 0), σ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
    exact (e3.and ((e1.and e2).filter_mono nhdsWithin_le_nhds)).exists
  have hα : 0 ≤ Real.tanh (σ / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.2 (by linarith)) (Real.cosh_pos _).le
  have hβ : 0 ≤ Real.sinh σ / 2 := div_nonneg (Real.sinh_nonneg_iff.2 h0.le) zero_le_two
  let Z := T' ((Real.sinh σ / 2 : ℝ) * Complex.I) * T (Real.tanh (σ / 2) * Complex.I)
  obtain ⟨κ, f, m, hf, hm⟩ := exists_hilbertBasis_weights hc hU hh
  have hZ (j : κ) : ‖Z (f j)‖ ^ 2 = Real.exp (-(2 * σ * m j)) := by
    have hadd := h'.apply_add conj_translate_add hβ hβ
    rw [add_halves] at hadd
    have e := apply_eq_exp_smul h h' h0.le h1 (hf j)
    have hs := (h.isSelfAdjoint mobiusTranslate_add hα).isSymmetric
    have hs' := (h'.isSelfAdjoint conj_translate_add hβ).isSymmetric
    have hin : ⟪Z (f j), Z (f j)⟫_ℂ = (Real.exp (-(2 * σ * m j)) : ℂ) := by
      calc ⟪Z (f j), Z (f j)⟫_ℂ = ⟪f j, T (Real.tanh (σ / 2) * Complex.I)
            (T' (Real.sinh σ * Complex.I) (T (Real.tanh (σ / 2) * Complex.I) (f j)))⟫_ℂ := by
            rw [hadd]
            exact (hs' _ _).trans (hs _ _)
        _ = _ := by
          rw [e, inner_smul_right, inner_self_eq_norm_sq_to_K, f.orthonormal.1]
          simp
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hin]
    exact Complex.ofReal_re _
  have hZf : ∑' j, ‖Z (f j)‖ₑ ^ 2 ≠ ∞ :=
    summable_norm_sq_iff_tsum_eNorm_sq_ne_top.1 <| (hm (2 * σ) (by linarith)).congr
      fun j ↦ (hZ j).symm
  have hp' : 0 ≤ p - Real.tanh (σ / 2) := by linarith
  have hq' : 0 ≤ q - Real.sinh σ / 2 := by linarith
  have e : T' (q * Complex.I) * T (p * Complex.I) =
      T' ((q - Real.sinh σ / 2 : ℝ) * Complex.I) ∘L
        (Z ∘L T ((p - Real.tanh (σ / 2) : ℝ) * Complex.I)) := by
    have e1 := h'.apply_add conj_translate_add hq' hβ
    have e2 := h.apply_add mobiusTranslate_add hα hp'
    rw [sub_add_cancel] at e1
    rw [add_sub_cancel] at e2
    rw [e1, e2]
    rfl
  rw [e]
  refine ((ContinuousLinearMap.tsum_eNorm_comp_apply_sq_le_left _ _ _).trans_lt
    (ENNReal.mul_lt_top (by finiteness) ?_)).ne
  exact (ContinuousLinearMap.tsum_eNorm_comp_apply_sq_le_right _ _ b f).trans_lt
    (ENNReal.mul_lt_top (by finiteness) hZf.lt_top)

end Heat

/-- The extension for one squeezing map, stated for all vectors that depend on `z`
holomorphically. -/
private theorem exists_extension_squeeze
    (hc : ∀ ξ : H, Continuous fun g ↦ (U g : H →L[ℂ] H) ξ) (hU : HasPositiveRotationEnergy U)
    (hh : HasTraceClassRotationHeat U) {c l : ℝ} (hc₀ : 0 < c) (hl : 0 < l) :
    ∃ (S : ℂ → H →L[ℂ] H) (X : H →L[ℂ] H),
      (∀ t : ℝ, S t = (U (mobiusDilate t * (mobiusTranslate c * (τ' (-l⁻¹))) *
        mobiusDilate (-t)) : H →L[ℂ] H)) ∧
      (∀ z : ℂ, 0 ≤ z.im → z.im ≤ Real.pi / 2 → ‖S z‖ ≤ 1) ∧
      (∀ u : ℂ → H, DiffContOnCl ℂ u {z | 0 < z.im ∧ z.im < Real.pi / 2} →
        DiffContOnCl ℂ (fun z ↦ S z (u z)) {z | 0 < z.im ∧ z.im < Real.pi / 2}) ∧
      (∀ t : ℝ, S (t + (Real.pi / 2 : ℝ) * Complex.I) =
        (U (mobiusDilate t) : H →L[ℂ] H) * X * (U (mobiusDilate (-t)) : H →L[ℂ] H)) ∧
      ∀ {ι : Type*} (b : HilbertBasis ι ℂ H),
        (Summable fun i ↦ ‖X (b i)‖ ^ 2) ∧ Summable fun i ↦ ‖(star X) (b i)‖ ^ 2 := by
  obtain ⟨T, T', h, h'⟩ := exists_isExtension hc hU
  have hl' : 0 < l⁻¹ := inv_pos.2 hl
  have him (z : ℂ) : ((c : ℂ) * Complex.exp z).im = c * (Real.exp z.re * Real.sin z.im) := by
    rw [Complex.im_ofReal_mul, Complex.exp_im]
  have him' (z : ℂ) : (-((l⁻¹ : ℝ) * Complex.exp (-z))).im =
      l⁻¹ * (Real.exp (-z.re) * Real.sin z.im) := by
    rw [Complex.neg_im, Complex.im_ofReal_mul, Complex.exp_im]
    simp
  have hdd (t : ℝ) :
      (U (mobiusDilate (-t)) : H →L[ℂ] H) * (U (mobiusDilate t) : H →L[ℂ] H) = 1 := by
    rw [← coe_map_mul, ← mobiusDilate_add, neg_add_cancel, mobiusDilate_zero, map_one]
    rfl
  refine ⟨fun z ↦ T (c * Complex.exp z) * T' (-((l⁻¹ : ℝ) * Complex.exp (-z))),
    T (c * Complex.I) * T' ((l⁻¹ : ℝ) * Complex.I), fun t ↦ ?_, fun z h0 h1 ↦ ?_, fun u hu ↦ ?_,
    fun t ↦ ?_, fun b ↦ ?_⟩
  · have e : mobiusDilate t * (mobiusTranslate c * (τ' (-l⁻¹))) * mobiusDilate (-t) =
        mobiusTranslate (Real.exp t * c) * (τ' (Real.exp (-t) * -l⁻¹)) := by
      rw [← mobiusDilate_mul_translate_mul_neg, ← dilate_mul_conj_translate, mobiusDilate_neg]
      group
    rw [e, coe_map_mul, ← h.ofReal, ← h'.ofReal]
    push_cast
    ring_nf
  · have hsin := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
    exact norm_mul_le_one (h.norm_le (by rw [him]; positivity))
      (h'.norm_le (by rw [him']; positivity))
  · have hs : IsOpen {z : ℂ | 0 < z.im ∧ z.im < Real.pi / 2} :=
      (isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)
    have hsin (z : ℂ) (hz : z ∈ {z : ℂ | 0 < z.im ∧ z.im < Real.pi / 2}) : 0 < Real.sin z.im :=
      Real.sin_pos_of_pos_of_lt_pi hz.1 (by linarith [hz.2, Real.pi_pos])
    refine h.comp_apply hs (Differentiable.diffContOnCl (by fun_prop)) (fun z hz ↦ ?_)
      (h'.comp_apply hs (Differentiable.diffContOnCl (by fun_prop)) (fun z hz ↦ ?_) hu)
    · rw [him]
      have := hsin z hz
      positivity
    · rw [him']
      have := hsin z hz
      positivity
  · have e1 : (c : ℂ) * Complex.exp (t + (Real.pi / 2 : ℝ) * Complex.I) =
        (Real.exp t * c : ℝ) * Complex.I := by
      rw [Complex.exp_add]
      push_cast
      rw [Complex.exp_pi_div_two_mul_I]
      ring
    have e2 : -((l⁻¹ : ℝ) * Complex.exp (-(t + (Real.pi / 2 : ℝ) * Complex.I))) =
        (Real.exp (-t) * l⁻¹ : ℝ) * Complex.I := by
      rw [neg_add, Complex.exp_add, ← neg_mul ((Real.pi / 2 : ℝ) : ℂ)]
      push_cast
      rw [← neg_div, Complex.exp_neg_pi_div_two_mul_I]
      ring
    have e3 := h.dilate (Real.exp_pos t) (mobiusDilate_mul_translate_mul_neg t) hc₀.le
    have e4 := h'.dilate (Real.exp_pos (-t)) (dilate_mul_conj_translate t) hl'.le
    dsimp only
    rw [e1, e2, e3, e4]
    calc _ = (U (mobiusDilate t) : H →L[ℂ] H) * T (c * Complex.I) *
          ((U (mobiusDilate (-t)) : H →L[ℂ] H) * (U (mobiusDilate t) : H →L[ℂ] H)) *
          T' ((l⁻¹ : ℝ) * Complex.I) * (U (mobiusDilate (-t)) : H →L[ℂ] H) := by
            simp only [mul_assoc]
      _ = _ := by rw [hdd, mul_one]; simp only [mul_assoc]
  · have hV := tsum_apply_mul_apply_ne_top hc hU hh h h' hc₀ hl' b
    have hstar : star (T (c * Complex.I) * T' ((l⁻¹ : ℝ) * Complex.I)) =
        T' ((l⁻¹ : ℝ) * Complex.I) * T (c * Complex.I) := by
      rw [star_mul, (h.isSelfAdjoint mobiusTranslate_add hc₀.le).star_eq,
        (h'.isSelfAdjoint conj_translate_add hl'.le).star_eq]
    rw [summable_norm_sq_iff_tsum_eNorm_sq_ne_top, summable_norm_sq_iff_tsum_eNorm_sq_ne_top, hstar]
    refine ⟨?_, hV⟩
    rwa [← ContinuousLinearMap.tsum_eNorm_adjoint_apply_sq _ b b,
      ← ContinuousLinearMap.star_eq_adjoint, hstar]

/-- In a strongly continuous representation of the Möbius group with positive rotation energy and
trace-class heat the conjugates by dilations of a product of two squeezing maps extend to a strip.
The extension is contractive, and on the upper line it is a product of two fixed Hilbert–Schmidt
operators between dilations. `module: squeezed-heat.main` -/
theorem exists_extension_dilate_squeeze
    (hc : ∀ ξ : H, Continuous fun g ↦ (U g : H →L[ℂ] H) ξ) (hU : HasPositiveRotationEnergy U)
    (hh : HasTraceClassRotationHeat U) {c₁ l₁ c₂ l₂ : ℝ} (hc₁ : 0 < c₁) (hl₁ : 0 < l₁)
    (hc₂ : 0 < c₂) (hl₂ : 0 < l₂) {k : PSL}
    (hk : k = mobiusTranslate c₁ *
        (mobiusRot Real.pi * mobiusTranslate (-l₁⁻¹) * mobiusRot (-Real.pi)) *
      (mobiusTranslate c₂ *
        (mobiusRot Real.pi * mobiusTranslate (-l₂⁻¹) * mobiusRot (-Real.pi)))) :
    ∃ (S : ℂ → H →L[ℂ] H) (X₁ X₂ : H →L[ℂ] H),
      (∀ t : ℝ, S t = (U (mobiusDilate t * k * mobiusDilate (-t)) : H →L[ℂ] H)) ∧
      (∀ z : ℂ, 0 ≤ z.im → z.im ≤ Real.pi / 2 → ‖S z‖ ≤ 1) ∧
      (∀ ξ : H, DiffContOnCl ℂ (fun z ↦ S z ξ) {z | 0 < z.im ∧ z.im < Real.pi / 2}) ∧
      (∀ t : ℝ, S (t + (Real.pi / 2 : ℝ) * Complex.I) =
        (U (mobiusDilate t) : H →L[ℂ] H) * (X₁ * X₂) * (U (mobiusDilate (-t)) : H →L[ℂ] H)) ∧
      ∀ {ι : Type*} (b : HilbertBasis ι ℂ H),
        (Summable fun i ↦ ‖X₁ (b i)‖ ^ 2) ∧ Summable fun i ↦ ‖(star X₂) (b i)‖ ^ 2 := by
  obtain ⟨S₁, X₁, ha₁, hb₁, hd₁, hu₁, hs₁⟩ := exists_extension_squeeze hc hU hh hc₁ hl₁
  obtain ⟨S₂, X₂, ha₂, hb₂, hd₂, hu₂, hs₂⟩ := exists_extension_squeeze hc hU hh hc₂ hl₂
  refine ⟨fun z ↦ S₁ z * S₂ z, X₁, X₂, fun t ↦ ?_, fun z h0 h1 ↦ ?_,
    fun ξ ↦ hd₁ _ (hd₂ _ diffContOnCl_const), fun t ↦ ?_, fun b ↦ ⟨(hs₁ b).1, (hs₂ b).2⟩⟩
  · dsimp only
    rw [ha₁, ha₂, ← coe_map_mul, hk, mobiusDilate_neg]
    congr 2
    group
  · exact norm_mul_le_one (hb₁ z h0 h1) (hb₂ z h0 h1)
  · have hdd : (U (mobiusDilate (-t)) : H →L[ℂ] H) * (U (mobiusDilate t) : H →L[ℂ] H) = 1 := by
      rw [← coe_map_mul, ← mobiusDilate_add, neg_add_cancel, mobiusDilate_zero, map_one]
      rfl
    dsimp only
    rw [hu₁, hu₂]
    calc _ = (U (mobiusDilate t) : H →L[ℂ] H) * X₁ *
          ((U (mobiusDilate (-t)) : H →L[ℂ] H) * (U (mobiusDilate t) : H →L[ℂ] H)) * X₂ *
          (U (mobiusDilate (-t)) : H →L[ℂ] H) := by simp only [mul_assoc]
      _ = _ := by rw [hdd, mul_one]; simp only [mul_assoc]

end CftAnyons
