/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.HeatLimit
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.InnerProductSpace.StarOrder
import CftAnyons.ForMathlib.HilbertBasisDiagonalConj
import CftAnyons.ForMathlib.HilbertBasisSum
import CftAnyons.ForMathlib.OperatorExponential
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# A heat limit of operators that are diagonal in nested bases

Part of the module `majorana-ring-heat`. Isometries `V r` map a Hilbert basis of `K r` into one
Hilbert basis `b` of `H`. The generators `R r` are diagonal with the energies `E' r`, and the limit
heat `X` is diagonal with the weights `exp (-E)`. If the energies converge, `E' r` is at least a
fixed multiple of `E`, and all partition functions of `E` are finite, then dominated convergence
gives the convergence of the heats in the trace norm.
-/

@[expose] public section

open ContinuousLinearMap Filter Topology
open scoped ENNReal InnerProductSpace

namespace CftAnyons

/-- The extended trace norm of a diagonal operator is at most the sum of the absolute values of its
entries. -/
private theorem extendedTraceNorm_le_tsum {ι L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] (b : HilbertBasis ι ℂ L) {A : L →L[ℂ] L} {a : ι → ℂ}
    (hA : ∀ i, A (b i) = a i • b i) : extendedTraceNorm A ≤ ∑' i, ‖a i‖ₑ :=
  iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun he ↦ iSup_le fun hf ↦
    b.sum_eNorm_inner_apply_le hA he hf

/-- The adjoint of an isometry that maps the basis `a` into the basis `b` annihilates the other
vectors of `b`. -/
private theorem adjoint_apply_eq_zero {ι κ E H : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (a : HilbertBasis ι ℂ E) (b : HilbertBasis κ ℂ H) {f : ι → κ}
    {V : E →ₗᵢ[ℂ] H} (hV : ∀ i, V (a i) = b (f i)) {k : κ} (hk : k ∉ Set.range f) :
    adjoint V.toContinuousLinearMap (b k) = 0 := by
  refine a.eq_zero_of_inner_eq_zero fun i ↦ ?_
  rw [adjoint_inner_right]
  exact (congrArg (⟪·, b k⟫_ℂ) (hV i)).trans (b.orthonormal.2 fun h ↦ hk ⟨i, h⟩)

/-- The exponential of a diagonal generator is diagonal. -/
private theorem exp_neg_smul_apply {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {R : K →L[ℂ] K} {x : K} {e : ℝ} (hx : R x = (e : ℂ) • x) (t : ℝ) :
    NormedSpace.exp ((-t : ℂ) • R) x = (Real.exp (-(t * e)) : ℂ) • x := by
  have h : ((-t : ℂ) • R) x = ((-(t * e) : ℝ) : ℂ) • x := by
    rw [smul_apply, hx, smul_smul]
    push_cast
    ring_nf
  rw [exp_apply_of_apply_eq_smul _ _ _ h, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp]

/-- Diagonal heats on nested bases with converging energies are a heat limit in the space of the
limit, with bounded traces. This is the analytic part of `module: majorana-ring-heat.heat`. -/
theorem exists_heatLimit_of_diagonal {κ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis κ ℂ H) {E : κ → ℝ} (hE : ∀ k, 0 ≤ E k)
    (hs : ∀ t : ℝ, 0 < t → Summable fun k ↦ Real.exp (-(t * E k)))
    {X : H →L[ℂ] H} (h0 : 0 ≤ X) (hX : ∀ k, X (b k) = (Real.exp (-E k) : ℂ) • b k)
    {K : ℕ → Type*} [∀ r, NormedAddCommGroup (K r)] [∀ r, InnerProductSpace ℂ (K r)]
    [∀ r, FiniteDimensional ℂ (K r)] [∀ r, CompleteSpace (K r)]
    {ι : ℕ → Type*} (a : ∀ r, HilbertBasis (ι r) ℂ (K r)) {f : ∀ r, ι r → κ}
    (hf : ∀ r, Function.Injective (f r)) (hfκ : ∀ k, ∀ᶠ r in atTop, k ∈ Set.range (f r))
    {V : ∀ r, K r →ₗᵢ[ℂ] H} (hV : ∀ r i, V r (a r i) = b (f r i))
    {R : ∀ r, K r →L[ℂ] K r} {E' : ℕ → κ → ℝ}
    (hR : ∀ r i, R r (a r i) = (E' r (f r i) : ℂ) • a r i)
    {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hE' : ∀ r i, θ * E (f r i) ≤ E' r (f r i))
    (hlim : ∀ k, Tendsto (fun r ↦ E' r k) atTop (𝓝 (E k))) {t : ℝ} (ht : 0 < t) :
    (∃ C : NNReal, ∀ r, extendedTraceNorm (NormedSpace.exp ((-t : ℂ) • R r)) ≤ C) ∧
      ∃ P : HeatLimit atTop K H H, (∀ r, P.heat r = NormedSpace.exp ((-t : ℂ) • R r)) ∧
        P.limitHeat = X ^ t ∧ P.emb = V ∧ P.limitEmb = LinearIsometry.id := by
  classical
  have hQ (r) (i : ι r) : NormedSpace.exp ((-t : ℂ) • R r) (a r i) =
      ((Real.exp (-(t * E' r (f r i))) : ℝ) : ℂ) • a r i := exp_neg_smul_apply (hR r i) t
  have hXt (k : κ) : (X ^ t) (b k) = ((Real.exp (-(t * E k)) : ℝ) : ℂ) • b k := by
    rw [rpow_apply_of_apply_eq_smul_of_nonneg h0 ht.le (hX k), ← Real.exp_mul, neg_mul,
      mul_comm (E k)]
  have hle₁ {x : ℝ} (hx : 0 ≤ x) : Real.exp (-(t * x)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  -- the common majorant of all entries
  set M : κ → ℝ := fun k ↦ Real.exp (-(t * θ * E k)) with hM
  have hMs : Summable M := hs _ (by positivity)
  have hM₀ (k : κ) : Real.exp (-(t * E k)) ≤ M k := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hE k) hθ₁) ht.le
  have hM₁ (r) (i : ι r) : Real.exp (-(t * E' r (f r i))) ≤ M (f r i) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hE' r i) ht.le
  have hbound (r) : extendedTraceNorm (NormedSpace.exp ((-t : ℂ) • R r)) ≤
      ENNReal.ofReal (∑' k, M k) := calc
    _ ≤ ∑' i, ‖((Real.exp (-(t * E' r (f r i))) : ℝ) : ℂ)‖ₑ := extendedTraceNorm_le_tsum _ (hQ r)
    _ ≤ ∑' i, ENNReal.ofReal (M (f r i)) := tsum_le_tsum fun i ↦ by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
      exact ENNReal.ofReal_le_ofReal (hM₁ r i)
    _ ≤ ∑' k, ENNReal.ofReal (M k) :=
      tsum_comp_le_tsum_of_injective (hf r) fun k ↦ ENNReal.ofReal (M k)
    _ = _ := (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (Real.exp_pos _).le) hMs).symm
  -- the entries of the embedded heats, extended by zero, and of the differences
  let w (r : ℕ) (k : κ) : ℝ := if k ∈ Set.range (f r) then Real.exp (-(t * E' r k)) else 0
  have hw₁ (r) (i : ι r) : w r (f r i) = Real.exp (-(t * E' r (f r i))) := ite_eq_left ⟨i, rfl⟩
  have hw₀ (r) {k : κ} (hk : k ∉ Set.range (f r)) : w r k = 0 := ite_eq_right hk
  have hw (r) (k : κ) : 0 ≤ w r k ∧ w r k ≤ M k := by
    by_cases hk : k ∈ Set.range (f r)
    · obtain ⟨i, rfl⟩ := hk
      rw [hw₁]
      exact ⟨(Real.exp_pos _).le, hM₁ r i⟩
    · rw [hw₀ r hk]
      exact ⟨le_rfl, (Real.exp_pos _).le⟩
  have hD (r) (k : κ) : ((V r).toContinuousLinearMap ∘L NormedSpace.exp ((-t : ℂ) • R r) ∘L
      adjoint (V r).toContinuousLinearMap - X ^ t) (b k) =
        ((w r k - Real.exp (-(t * E k)) : ℝ) : ℂ) • b k := by
    rw [sub_apply, hXt, HilbertBasis.conj_isometry_apply_eq_smul (a r) b
      (c := fun k ↦ (w r k : ℂ)) (hV r) (fun k hk ↦ adjoint_apply_eq_zero (a r) b (hV r) hk)
      (fun i ↦ by rw [hQ, hw₁]) (fun k hk ↦ by rw [hw₀ r hk, Complex.ofReal_zero]),
      Complex.ofReal_sub, sub_smul]
  have hDM (r) (k : κ) : ‖w r k - Real.exp (-(t * E k))‖ ≤ M k :=
    abs_le.mpr ⟨by linarith [hw r k, hM₀ k], by linarith [hw r k, Real.exp_pos (-(t * E k))]⟩
  have hD₀ : Tendsto (fun r ↦ ∑' k, ‖w r k - Real.exp (-(t * E k))‖) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (g := fun _ : κ ↦ (0 : ℝ))
      (f := fun r k ↦ ‖w r k - Real.exp (-(t * E k))‖) hMs (fun k ↦ ?_)
      (.of_forall fun r k ↦ by simpa using hDM r k)
    · simpa using h
    · have h₁ : Tendsto (fun r ↦ Real.exp (-(t * E' r k))) atTop (𝓝 (Real.exp (-(t * E k)))) :=
        (Real.continuous_exp.tendsto _).comp ((hlim k).const_mul t).neg
      have h₂ : Tendsto (fun r ↦ w r k) atTop (𝓝 (Real.exp (-(t * E k)))) :=
        h₁.congr' ((hfκ k).mono fun r hr ↦ (ite_eq_left hr).symm)
      simpa using (h₂.sub_const (Real.exp (-(t * E k)))).norm
  have hXfin : extendedTraceNorm (X ^ t) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (extendedTraceNorm_le_tsum b hXt)
    simp_rw [← ofReal_norm, Complex.norm_real]
    exact (hs t ht).norm.tsum_ofReal_ne_top
  have hE₁ (r) (i : ι r) : 0 ≤ E' r (f r i) := (mul_nonneg hθ.le (hE _)).trans (hE' r i)
  refine ⟨⟨(∑' k, M k).toNNReal, hbound⟩,
    ⟨fun r ↦ NormedSpace.exp ((-t : ℂ) • R r),
      fun r ↦ (a r).nonneg_of_apply_eq_smul (fun i ↦ (Real.exp_pos _).le) (hQ r),
      fun r ↦ (a r).le_one_of_apply_eq_smul (fun i ↦ hle₁ (hE₁ r i)) (hQ r),
      fun r ↦ (a r).injective_of_apply_eq_smul
        (fun i ↦ Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (hQ r),
      X ^ t, b.nonneg_of_apply_eq_smul (fun k ↦ (Real.exp_pos _).le) hXt,
      b.le_one_of_apply_eq_smul (fun k ↦ hle₁ (hE k)) hXt,
      b.injective_of_apply_eq_smul (fun k ↦ Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') hXt,
      V, LinearIsometry.id, hXfin, ?_⟩, fun _ ↦ rfl, rfl, rfl, rfl⟩
  simp only [LinearIsometry.id_toContinuousLinearMap, adjoint_id, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_id]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hD₀)
    (fun r ↦ bot_le) fun r ↦ ?_
  refine (extendedTraceNorm_le_tsum b (hD r)).trans_eq ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ norm_nonneg _)
    (hMs.of_nonneg_of_le (fun k ↦ norm_nonneg _) (hDM r))]
  simp_rw [← ofReal_norm, Complex.norm_real]

end CftAnyons
