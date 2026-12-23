/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.HilbertTensor
public import CftAnyons.Defs.RotationWeightSpace
public import CftAnyons.Defs.SplitProperty
public import Mathlib.MeasureTheory.Function.L2Space
import CftAnyons.ForMathlib.HilbertSchmidtSequence
import CftAnyons.ForMathlib.HyperbolicIntegral
import CftAnyons.ForMathlib.L2ProdCount
import CftAnyons.Results.Nets.SqueezedHeat
import CftAnyons.Results.Nets.TwoSidedStrip
import CftAnyons.Results.Nets.VacuumPairing.Arcs
import Mathlib.Analysis.Calculus.Deriv.Star

/-! # The vacuum functional on two separated algebras as a pairing of two vectors

Let `P` be the positive half-line, `I = g • P` and `J = (g * k) • P` with a product `k` of two
squeezing maps. The conjugates of `k` by the dilations send `P` into itself. So for `a` in the
algebra of `J` and `b` in the commutant of the algebra of `I` the functions
`⟪U(g)⁻¹ b† Ω, S(z) U(g k)⁻¹ a Ω⟫` and `⟪S(z̄) U(g k)⁻¹ a† Ω, U(g)⁻¹ b Ω⟫` agree on the real line.
Here `S(z)` is the extension of module `squeezed-heat` to a strip. The value at `0` is an average
over the two outer lines, where `S` is a product of two Hilbert–Schmidt operators between dilations.
-/

@[expose] public section

namespace CftAnyons

open scoped HilbertTensor InnerProductSpace
open MeasureTheory

local notation "PSL" => Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Representation

variable (U : PSL →* unitary (H →L[ℂ] H))

private theorem coe_mul_apply (g h : PSL) (ξ : H) :
    (U (g * h) : H →L[ℂ] H) ξ = (U g : H →L[ℂ] H) ((U h : H →L[ℂ] H) ξ) := by
  rw [map_mul]
  rfl

private theorem coe_inv_eq_adjoint (g : PSL) :
    (U g⁻¹ : H →L[ℂ] H) = (U g : H →L[ℂ] H).adjoint := by
  rw [map_inv]
  rfl

private theorem inner_coe_inv_left (g : PSL) (ξ η : H) :
    ⟪(U g⁻¹ : H →L[ℂ] H) ξ, η⟫_ℂ = ⟪ξ, (U g : H →L[ℂ] H) η⟫_ℂ := by
  rw [coe_inv_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

private theorem inner_coe_inv_right (g : PSL) (ξ η : H) :
    ⟪ξ, (U g⁻¹ : H →L[ℂ] H) η⟫_ℂ = ⟪(U g : H →L[ℂ] H) ξ, η⟫_ℂ := by
  rw [coe_inv_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

private theorem norm_coe_apply (g : PSL) (ξ : H) : ‖(U g : H →L[ℂ] H) ξ‖ = ‖ξ‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (U g).2 ξ

end Representation

/-- If `r` carries `J` into `I`, then an operator of the arc `J`, moved by `r`, commutes with the
commutant of the algebra of `I`. This is the vacuum expectation of the two products. -/
private theorem LocalMobiusNet.inner_vacuum_comm (A : LocalMobiusNet H) {J I : ProperArc} {r : PSL}
    (hr : r • J ≤ I) {a b : H →L[ℂ] H} (ha : a ∈ A.algebras J)
    (hb : b ∈ (A.algebras I).commutant) :
    ⟪A.vacuum, b ((A.U r : H →L[ℂ] H) (a A.vacuum))⟫_ℂ =
      ⟪A.vacuum, a ((A.U r⁻¹ : H →L[ℂ] H) (b A.vacuum))⟫_ℂ := by
  have hm := A.algebras.monotone hr ((A.mem_algebras_iff_conj_mem r J a).1 ha)
  have hc := VonNeumannAlgebra.mem_commutant_iff.1 hb _ hm
  rw [ContinuousLinearMap.star_eq_adjoint, ← coe_inv_eq_adjoint] at hc
  have h1 := congrArg (fun T : H →L[ℂ] H ↦ ⟪A.vacuum, T A.vacuum⟫_ℂ) hc
  simp only [mul_apply_eq_comp, A.vacuum_invariant] at h1
  rw [← h1, ← inner_coe_inv_left, A.vacuum_invariant]

/-- Conjugation of the variable and of the value sends functions on the strip above the real line to
functions on the strip below. -/
private theorem diffContOnCl_conj_conj {f : ℂ → ℂ} {c : ℝ}
    (hf : DiffContOnCl ℂ f {z | 0 < z.im ∧ z.im < c}) :
    DiffContOnCl ℂ (starRingEnd ℂ ∘ f ∘ starRingEnd ℂ) {z | -c < z.im ∧ z.im < 0} := by
  have hm : Set.MapsTo (starRingEnd ℂ) {z | -c < z.im ∧ z.im < 0} {z | 0 < z.im ∧ z.im < c} := by
    rintro z ⟨h1, h2⟩
    exact ⟨by simpa using h2, by simpa using neg_lt.1 h1⟩
  have ho : IsOpen {z : ℂ | 0 < z.im ∧ z.im < c} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · exact (differentiableAt_conj_conj_iff.2
      (hf.differentiableAt ho (hm hz))).differentiableWithinAt
  · exact Complex.continuous_conj.comp_continuousOn
      (hf.continuousOn.comp Complex.continuous_conj.continuousOn
        (hm.closure Complex.continuous_conj))

/-- The vacuum expectation as an integral over the two outer lines, where the extension `S` is
expanded with the sequences `x` and `y`. -/
private theorem LocalMobiusNet.inner_vacuum_eq_integral (A : LocalMobiusNet H) {P : ProperArc}
    {g k : PSL} (hP : ∀ t : ℝ, (mobiusDilate t * k * mobiusDilate (-t)) • P ≤ P)
    {S : ℂ → H →L[ℂ] H} {X : H →L[ℂ] H} {x y : ℕ → H}
    (hS : ∀ t : ℝ, S t = (A.U (mobiusDilate t * k * mobiusDilate (-t)) : H →L[ℂ] H))
    (hS1 : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ Real.pi / 2 → ‖S z‖ ≤ 1)
    (hSd : ∀ ξ : H, DiffContOnCl ℂ (fun z ↦ S z ξ) {z | 0 < z.im ∧ z.im < Real.pi / 2})
    (hSX : ∀ t : ℝ, S (t + (Real.pi / 2 : ℝ) * Complex.I) =
      (A.U (mobiusDilate t) : H →L[ℂ] H) * X * (A.U (mobiusDilate (-t)) : H →L[ℂ] H))
    (hxy : ∀ ξ ζ : H, HasSum (fun n ↦ ⟪y n, ξ⟫_ℂ * ⟪ζ, x n⟫_ℂ) ⟪ζ, X ξ⟫_ℂ)
    {a b : H →L[ℂ] H} (ha : a ∈ A.algebras ((g * k) • P))
    (hb : b ∈ (A.algebras (g • P)).commutant) :
    ⟪A.vacuum, a (b A.vacuum)⟫_ℂ = ∫ t : ℝ, ((2 * Real.pi * Real.cosh t)⁻¹ : ℝ) •
      ((∑' n, ⟪(A.U (g * k * mobiusDilate t) : H →L[ℂ] H) (y n), a A.vacuum⟫_ℂ *
          ⟪A.vacuum, b ((A.U (g * mobiusDilate t) : H →L[ℂ] H) (x n))⟫_ℂ) +
        ∑' n, ⟪A.vacuum, a ((A.U (g * k * mobiusDilate t) : H →L[ℂ] H) (y n))⟫_ℂ *
          ⟪(A.U (g * mobiusDilate t) : H →L[ℂ] H) (x n), b A.vacuum⟫_ℂ) := by
  have hneg (t : ℝ) : mobiusDilate (-t) = (mobiusDilate t)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← mobiusDilate_add, neg_add_cancel, mobiusDilate_zero]
  -- the expansion of a matrix element on the upper line
  have hout (t : ℝ) (ξ ζ : H) :
      HasSum (fun n ↦ ⟪(A.U (g * k * mobiusDilate t) : H →L[ℂ] H) (y n), ξ⟫_ℂ *
          ⟪ζ, (A.U (g * mobiusDilate t) : H →L[ℂ] H) (x n)⟫_ℂ)
        ⟪(A.U g⁻¹ : H →L[ℂ] H) ζ, S (t + (Real.pi / 2 : ℝ) * Complex.I)
          ((A.U (g * k)⁻¹ : H →L[ℂ] H) ξ)⟫_ℂ := by
    have h := hxy ((A.U (g * k * mobiusDilate t)⁻¹ : H →L[ℂ] H) ξ)
      ((A.U (g * mobiusDilate t)⁻¹ : H →L[ℂ] H) ζ)
    simp only [inner_coe_inv_left, inner_coe_inv_right] at h
    convert h using 1
    rw [inner_coe_inv_left, hSX, hneg, mul_inv_rev (g * k), coe_mul_apply, coe_mul_apply]
    simp only [mul_apply_eq_comp]
  let F : ℂ → ℂ := fun z ↦ ⟪(A.U g⁻¹ : H →L[ℂ] H) (b.adjoint A.vacuum),
    S z ((A.U (g * k)⁻¹ : H →L[ℂ] H) (a A.vacuum))⟫_ℂ
  let Φ : ℂ → ℂ := fun z ↦ ⟪(A.U g⁻¹ : H →L[ℂ] H) (b A.vacuum),
    S z ((A.U (g * k)⁻¹ : H →L[ℂ] H) (a.adjoint A.vacuum))⟫_ℂ
  let G : ℂ → ℂ := starRingEnd ℂ ∘ Φ ∘ starRingEnd ℂ
  let C : ℝ := ‖b.adjoint A.vacuum‖ * ‖a A.vacuum‖ + ‖b A.vacuum‖ * ‖a.adjoint A.vacuum‖
  have hbound (ξ ζ : H) (z : ℂ) (h0 : 0 ≤ z.im) (h1 : z.im ≤ Real.pi / 2) :
      ‖⟪(A.U g⁻¹ : H →L[ℂ] H) ζ, S z ((A.U (g * k)⁻¹ : H →L[ℂ] H) ξ)⟫_ℂ‖ ≤ ‖ζ‖ * ‖ξ‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_coe_apply]
    refine mul_le_mul_of_nonneg_left (((S z).le_opNorm _).trans ?_) (norm_nonneg _)
    rw [norm_coe_apply]
    exact mul_le_of_le_one_left (norm_nonneg _) (hS1 z h0 h1)
  have hd (ξ ζ : H) : DiffContOnCl ℂ (fun z ↦ ⟪ζ, S z ξ⟫_ℂ) {z | 0 < z.im ∧ z.im < Real.pi / 2} :=
    (innerSL ℂ ζ).differentiable.comp_diffContOnCl (hSd ξ)
  -- on the real line
  have hr (t : ℝ) : (g * (mobiusDilate t * k * mobiusDilate (-t)) * (g * k)⁻¹) • (g * k) • P ≤
      g • P := by
    rw [mul_smul, inv_smul_smul, mul_smul]
    exact mobius_smul_mono g (hP t)
  have hFG (t : ℝ) : F t = G t := by
    have h := A.inner_vacuum_comm (hr t) ha hb
    have h1 : F t = ⟪A.vacuum, b ((A.U (g * (mobiusDilate t * k * mobiusDilate (-t)) * (g * k)⁻¹) :
        H →L[ℂ] H) (a A.vacuum))⟫_ℂ := by
      simp only [F, hS, inner_coe_inv_left, ContinuousLinearMap.adjoint_inner_left, coe_mul_apply]
    have h2 : G t = ⟪A.vacuum, a ((A.U (g * (mobiusDilate t * k * mobiusDilate (-t)) *
        (g * k)⁻¹)⁻¹ : H →L[ℂ] H) (b A.vacuum))⟫_ℂ := by
      simp only [G, Φ, Function.comp_apply, Complex.conj_ofReal, hS, inner_conj_symm]
      rw [← ContinuousLinearMap.adjoint_inner_left a, inner_coe_inv_right, inner_coe_inv_right,
        coe_mul_apply A.U (g * _), coe_mul_apply A.U g]
    rw [h1, h2, h]
  have hF0 : F 0 = ⟪A.vacuum, a (b A.vacuum)⟫_ℂ := by
    have h := A.inner_vacuum_comm (r := 1) (J := (g * k) • P) (I := g • P) (by
      simpa using hr 0) ha hb
    have h0 : S 0 = (A.U k : H →L[ℂ] H) := by simpa using hS 0
    simp only [inv_one, map_one, OneMemClass.coe_one, one_apply_eq_self] at h
    simp only [F, h0, inner_coe_inv_left, ContinuousLinearMap.adjoint_inner_left]
    rw [← coe_mul_apply, ← coe_mul_apply, mul_inv_cancel, ← h, map_one, OneMemClass.coe_one,
      one_apply_eq_self]
  have key := eq_integral_of_eq_on_real (F := F) (G := G) (C := C) (hd _ _)
    (diffContOnCl_conj_conj (hd _ _))
    (fun z h0 h1 ↦ (hbound _ _ z h0 h1).trans (le_add_of_nonneg_right (by positivity)))
    (fun z h0 h1 ↦ by
      simp only [G, Function.comp_apply, RCLike.norm_conj]
      exact (hbound _ _ _ (by simpa using h1) (by simpa using neg_le.1 h0)).trans
        (le_add_of_nonneg_left (by positivity))) hFG
  rw [← hF0, key]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only
  congr 2
  · refine (HasSum.tsum_eq ?_).symm
    simpa only [ContinuousLinearMap.adjoint_inner_left] using
      hout t (a A.vacuum) (b.adjoint A.vacuum)
  · refine (HasSum.tsum_eq ?_).symm
    have h := (hout t (a.adjoint A.vacuum) (b A.vacuum)).mapL (Complex.conjCLE : ℂ →L[ℝ] ℂ)
    have he : starRingEnd ℂ (t - (Real.pi / 2 : ℝ) * Complex.I) =
        t + (Real.pi / 2 : ℝ) * Complex.I := by
      rw [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, mul_neg,
        sub_neg_eq_add]
    simp only [G, Φ, Function.comp_apply, he]
    refine h.congr_fun fun n ↦ ?_
    simp [inner_conj_symm, ContinuousLinearMap.adjoint_inner_left]

/-- For an arc `J` compactly inside an arc `I` the vacuum expectation of `a b`, `a` in the algebra
of `J` and `b` in the commutant of the algebra of `I`, is given by two square-integrable functions
with values in `H ⊗̂ H`, on which `a ⊗ b` acts pointwise. `module: vacuum-pairing.main` -/
theorem LocalMobiusNet.exists_vacuum_pairing (A : LocalMobiusNet H)
    (hh : HasTraceClassRotationHeat A.U) {J I : ProperArc} (hJI : J.CompactlyInside I) :
    ∃ (μ : Measure (ℝ × ℕ)) (χ₁ χ₂ : Lp (H ⊗̂ H) 2 μ),
      ∀ a ∈ A.algebras J, ∀ b ∈ (A.algebras I).commutant,
        inner ℂ A.vacuum (a (b A.vacuum)) =
          inner ℂ χ₁ ((HilbertTensor.map a b).compLpL 2 μ χ₂) +
            inner ℂ χ₂ ((HilbertTensor.map a b).compLpL 2 μ χ₁) := by
  obtain ⟨g, c₁, l₁, c₂, l₂, hc₁, hl₁, hc₂, hl₂, rfl, rfl⟩ :=
    exists_mobius_smul_eq_of_compactlyInside hJI
  have hP := dilate_mul_mul_dilate_smul_le (subset_closure.trans hJI)
  generalize hk : mobiusTranslate c₁ *
        (mobiusRot Real.pi * mobiusTranslate (-l₁⁻¹) * mobiusRot (-Real.pi)) *
      (mobiusTranslate c₂ *
        (mobiusRot Real.pi * mobiusTranslate (-l₂⁻¹) * mobiusRot (-Real.pi))) = k at hP ⊢
  obtain ⟨S, X₁, X₂, hS, hS1, hSd, hSX, hsum⟩ := exists_extension_dilate_squeeze
    A.stronglyContinuous A.positiveEnergy hh hc₁ hl₁ hc₂ hl₂ hk.symm
  obtain ⟨s, e, -⟩ := exists_hilbertBasis ℂ H
  obtain ⟨x, y, hx, hy, hxy⟩ := e.exists_nat_hasSum_inner_mul_inner (hsum e).1 (hsum e).2
  let w (t : ℝ) : ℝ := (2 * Real.pi * Real.cosh t)⁻¹
  have hw0 (t : ℝ) : 0 ≤ w t := by positivity
  have hwc : Continuous w :=
    (continuous_const.mul Real.continuous_cosh).inv₀ fun t ↦
      (mul_pos Real.two_pi_pos (Real.cosh_pos t)).ne'
  have hwi : Integrable w := by
    simpa only [w, mul_inv] using Real.integrable_inv_cosh.const_mul ((2 : ℝ)⁻¹ * Real.pi⁻¹)
  let ν : Measure ℝ := volume.withDensity fun t ↦ ((w t).toNNReal : ENNReal)
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hwi.2
  let f₁ : ℝ × ℕ → H ⊗̂ H := fun p ↦
    HilbertTensor.tmul ((A.U (g * k * mobiusDilate p.1) : H →L[ℂ] H) (y p.2)) A.vacuum
  let f₂ : ℝ × ℕ → H ⊗̂ H := fun p ↦
    HilbertTensor.tmul A.vacuum ((A.U (g * mobiusDilate p.1) : H →L[ℂ] H) (x p.2))
  have horbit (h : PSL) (ξ : H) : Continuous fun t : ℝ ↦ (A.U (h * mobiusDilate t) : H →L[ℂ] H) ξ :=
    (A.stronglyContinuous ξ).comp (continuous_const.mul continuous_mobiusDilate)
  have hc1 : Continuous f₁ := continuous_prod_of_discrete_right.2 fun n ↦
    (HilbertTensor.tmul.flip A.vacuum).continuous.comp (horbit (g * k) (y n))
  have hc2 : Continuous f₂ := continuous_prod_of_discrete_right.2 fun n ↦
    (HilbertTensor.tmul A.vacuum).continuous.comp (horbit g (x n))
  have h1 : MemLp f₁ 2 (ν.prod .count) := memLp_two_prod_count hc1.aestronglyMeasurable hy
    fun t n ↦ by simp [f₁, A.vacuum_norm, norm_coe_apply]
  have h2 : MemLp f₂ 2 (ν.prod .count) := memLp_two_prod_count hc2.aestronglyMeasurable hx
    fun t n ↦ by simp [f₂, A.vacuum_norm, norm_coe_apply]
  refine ⟨ν.prod .count, h1.toLp f₁, h2.toLp f₂, fun a ha b hb ↦ ?_⟩
  have hi1 := h1.integrable_inner_clm (𝕜 := ℂ) h2 (HilbertTensor.map a b)
  have hi2 := h2.integrable_inner_clm (𝕜 := ℂ) h1 (HilbertTensor.map a b)
  rw [h1.inner_toLp_compLpL h2, h2.inner_toLp_compLpL h1, integral_prod_count hi1,
    integral_prod_count hi2, ← integral_add hi1.tsum_prod_count hi2.tsum_prod_count,
    integral_withDensity_eq_integral_smul hwc.measurable.real_toNNReal,
    A.inner_vacuum_eq_integral hP hS hS1 hSd hSX hxy ha hb]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [f₁, f₂, HilbertTensor.map_tmul, HilbertTensor.inner_tmul, NNReal.smul_def,
    Real.coe_toNNReal _ (hw0 t), w]

end CftAnyons
