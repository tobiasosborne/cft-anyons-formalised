/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Limits.TraceInBases.Basic
public import CftAnyons.Results.Limits.TraceInBases.Trace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Trace

/-! # Traces of positive and of trace class operators in orthonormal bases

The extended trace norm of a positive operator is the sum of its diagonal
entries in any Hilbert basis; in finite dimension it is the usual trace.
A subspace on which the quadratic form of an operator of finite extended
trace norm is uniformly positive is finite-dimensional with an explicit
dimension bound. The basis independence of the trace of a general operator
of finite extended trace norm is in `TraceInBases.Trace`.
-/

@[expose] public section

open scoped ENNReal InnerProductSpace ComplexOrder
open Filter

namespace CftAnyons

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- In finite dimension, the extended trace norm of a positive operator is
its trace, a nonnegative real number. `module: trace-in-bases.finite` -/
theorem extendedTraceNorm_eq_trace [FiniteDimensional ℂ H] (X : H →L[ℂ] H) (hX : 0 ≤ X) :
    extendedTraceNorm X = ENNReal.ofReal (LinearMap.trace ℂ H (X : H →ₗ[ℂ] H)).re ∧
      0 ≤ (LinearMap.trace ℂ H (X : H →ₗ[ℂ] H)).re ∧
      (LinearMap.trace ℂ H (X : H →ₗ[ℂ] H)).im = 0 := by
  have htr : (traceNorm X : ℂ) = LinearMap.trace ℂ H (X : H →ₗ[ℂ] H) :=
    traceNorm_of_nonneg X hX
  have hre : (LinearMap.trace ℂ H (X : H →ₗ[ℂ] H)).re = traceNorm X := by
    rw [← htr, Complex.ofReal_re]
  have him : (LinearMap.trace ℂ H (X : H →ₗ[ℂ] H)).im = 0 := by
    rw [← htr, Complex.ofReal_im]
  refine ⟨?_, hre ▸ traceNorm_nonneg X, him⟩
  rw [extendedTraceNorm_eq_traceNorm, hre]

/-- The extended trace norm of a positive operator is the sum of its
diagonal entries in any Hilbert basis. `module: trace-in-bases.basis` -/
theorem extendedTraceNorm_eq_tsum {κ : Type*} (X : H →L[ℂ] H) (hX : 0 ≤ X)
    (b : HilbertBasis κ ℂ H) :
    extendedTraceNorm X = ∑' n, ‖⟪b n, X (b n)⟫_ℂ‖ₑ := by
  classical
  set P : Finset κ → H →L[ℂ] H :=
    fun F ↦ ∑ n ∈ F, InnerProductSpace.rankOne ℂ (b n) (b n) with hPdef
  have hPapply : ∀ (F : Finset κ) (x : H), P F x = ∑ n ∈ F, ⟪b n, x⟫_ℂ • b n := by
    intro F x
    simp [hPdef, sum_apply, InnerProductSpace.rankOne_apply]
  have hPsymm : ∀ (F : Finset κ) (y w : H), ⟪y, P F w⟫_ℂ = ⟪P F y, w⟫_ℂ := by
    intro F y w
    rw [hPapply F w, hPapply F y, inner_sum, sum_inner]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [inner_smul_right, inner_smul_left]
    simp [inner_conj_symm, mul_comm]
  have hPtendsto : ∀ x : H, Tendsto (fun F : Finset κ ↦ P F x) atTop (nhds x) := by
    intro x
    have hfun : (fun F : Finset κ ↦ P F x) =
        fun F : Finset κ ↦ ∑ n ∈ F, (b.repr x n : ℂ) • b n := by
      funext F
      rw [hPapply]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [HilbertBasis.repr_apply_apply]
    rw [hfun]
    exact b.hasSum_repr x
  have hbound : ∀ F : Finset κ, extendedTraceNorm (P F ∘L X ∘L P F) ≤
      ∑' n, ‖⟪b n, X (b n)⟫_ℂ‖ₑ := by
    intro F
    set v : F → H := fun i ↦ b i with hvdef
    have hon : Orthonormal ℂ v := b.orthonormal.comp ((↑) : F → κ) Subtype.val_injective
    set E : Submodule ℂ H := Submodule.span ℂ (Set.range v) with hEdef
    have hfin : FiniteDimensional ℂ E :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
    have hcomp : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
    obtain ⟨bF, hbF⟩ := exists_orthonormalBasis_span_range hon
    set ι : E →ₗᵢ[ℂ] H := E.subtypeₗᵢ with hιdef
    have hPeq : P F = E.starProjection := by
      ext x
      have hsum : (∑ n ∈ F, ⟪b n, x⟫_ℂ • b n) = ∑ i : F, ⟪v i, x⟫_ℂ • v i :=
        (Finset.sum_coe_sort F (fun n ↦ ⟪b n, x⟫_ℂ • b n)).symm
      rw [hPapply, hsum, ← starProjection_span_range_eq_sum hon x]
    set XF : E →L[ℂ] E :=
      ContinuousLinearMap.adjoint ι.toContinuousLinearMap ∘L X ∘L ι.toContinuousLinearMap with
      hXFdef
    have hPX : P F ∘L X ∘L P F =
        ι.toContinuousLinearMap ∘L XF ∘L ContinuousLinearMap.adjoint ι.toContinuousLinearMap := by
      rw [hPeq, ← subtype_comp_adjoint_eq_starProjection E]
      simp only [hXFdef, hιdef, ContinuousLinearMap.comp_assoc]
    have hXFnn : 0 ≤ XF := by
      rw [hXFdef, ContinuousLinearMap.nonneg_iff_isPositive]
      exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hX).adjoint_conj _
    have htraceF : extendedTraceNorm XF = ∑ n ∈ F, ‖⟪b n, X (b n)⟫_ℂ‖ₑ := by
      obtain ⟨hEq, -, -⟩ := extendedTraceNorm_eq_trace XF hXFnn
      have htrace : LinearMap.trace ℂ E (XF : E →ₗ[ℂ] E) =
          ∑ i : F, ⟪b i, X (b i)⟫_ℂ := by
        rw [LinearMap.trace_eq_sum_inner _ bF]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : ((bF i : E) : H) = b i := hbF i
        calc ⟪bF i, XF (bF i)⟫_ℂ = ⟪((bF i : E) : H), X ((bF i : E) : H)⟫_ℂ := by
              simp only [hXFdef, ContinuousLinearMap.comp_apply]
              rw [ContinuousLinearMap.adjoint_inner_right]
              rfl
          _ = ⟪b i, X (b i)⟫_ℂ := by rw [hi]
      have hzi : ∀ i : F, ⟪b i, X (b i)⟫_ℂ = ((‖⟪b i, X (b i)⟫_ℂ‖ : ℝ) : ℂ) := by
        intro i
        obtain ⟨hn, -, him⟩ := norm_inner_self_of_nonneg X hX (b i)
        apply Complex.ext
        · rw [Complex.ofReal_re]
          exact hn.symm
        · rw [Complex.ofReal_im]
          exact him
      have hre : (LinearMap.trace ℂ E (XF : E →ₗ[ℂ] E)).re =
          ∑ i : F, ‖⟪b i, X (b i)⟫_ℂ‖ := by
        have hsumz : (∑ i : F, ⟪b i, X (b i)⟫_ℂ) =
            ((∑ i : F, ‖⟪b i, X (b i)⟫_ℂ‖ : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
          exact Finset.sum_congr rfl fun i _ ↦ hzi i
        rw [htrace, hsumz, Complex.ofReal_re]
      rw [hEq, hre, ← Finset.sum_coe_sort F (fun n ↦ ‖⟪b n, X (b n)⟫_ℂ‖ₑ),
        ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ norm_nonneg _)]
      exact Finset.sum_congr rfl fun i _ ↦ (eNorm_eq_ofReal_norm _).symm
    calc extendedTraceNorm (P F ∘L X ∘L P F) = extendedTraceNorm XF := by
          rw [hPX]
          exact extendedTraceNorm_isometry_comp XF ι ι
      _ = ∑ n ∈ F, ‖⟪b n, X (b n)⟫_ℂ‖ₑ := htraceF
      _ ≤ ∑' n, ‖⟪b n, X (b n)⟫_ℂ‖ₑ := by
          rw [tsum_eq_iSup_sum]
          exact le_iSup (fun s : Finset κ ↦ ∑ a ∈ s, ‖⟪b a, X (b a)⟫_ℂ‖ₑ) F
  have htend : ∀ x y : H, Tendsto (fun F : Finset κ ↦ ⟪y, (P F ∘L X ∘L P F) x⟫_ℂ)
      atTop (nhds ⟪y, X x⟫_ℂ) := by
    intro x y
    have heq : (fun F : Finset κ ↦ ⟪y, (P F ∘L X ∘L P F) x⟫_ℂ) =
        fun F : Finset κ ↦ ⟪P F y, X (P F x)⟫_ℂ := by
      funext F
      simp only [ContinuousLinearMap.comp_apply]
      exact hPsymm F y (X (P F x))
    rw [heq]
    exact (hPtendsto y).inner ((X.continuous.tendsto x).comp (hPtendsto x))
  refine le_antisymm ?_ (tsum_eNorm_inner_le X b)
  exact extendedTraceNorm_le_of_tendsto (fun F ↦ P F ∘L X ∘L P F) X htend _
    (Eventually.of_forall hbound)

-- The interface assumes a Hilbert space; the bound does not use completeness.
set_option linter.unusedSectionVars false in
/-- A subspace on which the quadratic form of `X` is bounded below by
`r * ‖x‖ ^ 2` with `r > 0` is finite-dimensional when `X` has finite
extended trace norm, with `r * dim V ≤ ‖X‖₁`. `module: trace-in-bases.few_large` -/
theorem finrank_le_of_extendedTraceNorm (X : H →L[ℂ] H) (V : Submodule ℂ H) (r : ℝ)
    (hr : 0 < r) (hV : ∀ x ∈ V, r * ‖x‖ ^ 2 ≤ (⟪x, X x⟫_ℂ).re)
    (hT : extendedTraceNorm X ≠ ⊤) :
    FiniteDimensional ℂ V ∧ r * (Module.finrank ℂ V : ℝ) ≤ (extendedTraceNorm X).toReal := by
  classical
  set C : ℝ := (extendedTraceNorm X).toReal with hCdef
  have hcount : ∀ {n : ℕ} {v : Fin n → H}, Orthonormal ℂ v → (∀ k, v k ∈ V) →
      r * (n : ℝ) ≤ C := by
    intro n v hv hvV
    have htest := extendedTraceNorm_testSum_le X hv hv
    rw [sum_eNorm_eq_ofReal] at htest
    have hreal : (∑ k, ‖⟪v k, X (v k)⟫_ℂ‖) ≤ C :=
      (ENNReal.ofReal_le_iff_le_toReal hT).mp htest
    have hterm : ∀ k, r ≤ ‖⟪v k, X (v k)⟫_ℂ‖ := by
      intro k
      have h1 := hV (v k) (hvV k)
      rw [hv.norm_eq_one k] at h1
      simp only [one_pow, mul_one] at h1
      exact h1.trans (Complex.re_le_norm _)
    calc r * (n : ℝ) = ∑ _k : Fin n, r := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ k, ‖⟪v k, X (v k)⟫_ℂ‖ := Finset.sum_le_sum fun k _ ↦ hterm k
      _ ≤ C := hreal
  have hfin : FiniteDimensional ℂ V := by
    by_contra hinf
    obtain ⟨n, hn⟩ := exists_nat_gt (C / r)
    have hrank : (n : Cardinal) ≤ Module.rank ℂ V := by
      by_contra hle
      have hlt : Module.rank ℂ V < Cardinal.aleph0 :=
        (lt_of_not_ge hle).trans Cardinal.natCast_lt_aleph0
      exact hinf (Module.rank_lt_aleph0_iff.mp hlt)
    obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_rank hrank
    set E : Submodule ℂ V := Submodule.span ℂ (Set.range f) with hEdef
    have hfinE : FiniteDimensional ℂ E :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range f)
    have hcard : Module.finrank ℂ E = n := by
      have h := finrank_span_eq_card hf
      rwa [Fintype.card_fin] at h
    set b' := (stdOrthonormalBasis ℂ E).reindex (finCongr hcard) with hb'def
    set v : Fin n → H := fun k ↦ (((b' k : E) : V) : H) with hvdef
    have hon : Orthonormal ℂ v := by
      rw [orthonormal_iff_ite]
      intro i j
      have h := orthonormal_iff_ite.mp b'.orthonormal i j
      rwa [E.coe_inner, V.coe_inner] at h
    have hvV : ∀ k, v k ∈ V := fun k ↦ ((b' k : E) : V).2
    have hle := hcount hon hvV
    have hgt : C < r * (n : ℝ) := by
      rw [div_lt_iff₀ hr, mul_comm] at hn
      exact_mod_cast hn
    exact (not_le.mpr hgt) hle
  refine ⟨hfin, ?_⟩
  set bV := stdOrthonormalBasis ℂ V with hbVdef
  set v : Fin (Module.finrank ℂ V) → H := fun k ↦ ((bV k : V) : H) with hvdef
  have hon : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    have h := orthonormal_iff_ite.mp bV.orthonormal i j
    rwa [V.coe_inner] at h
  have hvV : ∀ k, v k ∈ V := fun k ↦ (bV k : V).2
  exact hcount hon hvV

end CftAnyons
