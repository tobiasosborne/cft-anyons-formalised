/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.TraceNorm

/-! # Duality and the ideal property of the finite-dimensional trace norm -/

@[expose] public section

open scoped InnerProductSpace

namespace CftAnyons

open ContinuousLinearMap

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

private theorem norm_abs_apply (X : H →L[ℂ] H) (x : H) :
    ‖CFC.abs X x‖ = ‖X x‖ := by
  have hR : IsSelfAdjoint (CFC.abs X) := (CFC.abs_nonneg X).isSelfAdjoint
  have h := CFC.abs_mul_abs X
  have hs : (CFC.abs X).adjoint ∘L CFC.abs X = X.adjoint ∘L X := by
    change star (CFC.abs X) * CFC.abs X = star X * X
    rw [hR.star_eq, h]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    (CFC.abs X).apply_norm_sq_eq_inner_adjoint_right, X.apply_norm_sq_eq_inner_adjoint_right, hs]

private theorem trace_eq_sum_norm_apply_of_nonneg (R : H →L[ℂ] H) (hR : 0 ≤ R) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H,
      LinearMap.trace ℂ H (R : H →ₗ[ℂ] H) = (∑ i, ‖R (b i)‖ : ℝ) := by
  have hp := nonneg_iff_isPositive.mp hR
  have hs := isSelfAdjoint_iff_isSymmetric.mp hp.isSelfAdjoint
  let b := hs.eigenvectorBasis rfl
  refine ⟨b, ?_⟩
  rw [LinearMap.trace_eq_sum_inner _ b, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : R (b i) = (hs.eigenvalues rfl i : ℂ) • b i := hs.apply_eigenvectorBasis rfl i
  have hi : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
  have hn := hp.re_inner_nonneg_right (b i)
  rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, hi] at hn
  have hn' : 0 ≤ hs.eigenvalues rfl i := by simpa using hn
  rw [coe_coe, he, inner_smul_right, inner_self_eq_norm_sq_to_K, hi, norm_smul,
    Complex.norm_real, Real.norm_of_nonneg hn']
  simp

private theorem exists_traceNorm_basis (X : H →L[ℂ] H) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H,
      traceNorm X = ∑ i, ‖X (b i)‖ := by
  obtain ⟨b, hb⟩ := trace_eq_sum_norm_apply_of_nonneg _ (CFC.abs_nonneg X)
  exact ⟨b, by simpa [traceNorm, norm_abs_apply] using congrArg Complex.re hb⟩

/-- The trace norm is nonnegative. `module: trace-norm.norm` -/
theorem traceNorm_nonneg (X : H →L[ℂ] H) : 0 ≤ traceNorm X := by
  obtain ⟨b, hb⟩ := exists_traceNorm_basis X
  rw [hb]
  positivity

private theorem abs_trace_mul_le (X Y : H →L[ℂ] H) :
    ‖LinearMap.trace ℂ H ((Y * X : H →L[ℂ] H) : H →ₗ[ℂ] H)‖ ≤ ‖Y‖ * traceNorm X := by
  obtain ⟨b, hb⟩ := exists_traceNorm_basis X
  rw [LinearMap.trace_eq_sum_inner _ b, hb, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  change ‖⟪b i, Y (X (b i))⟫_ℂ‖ ≤ _
  exact (norm_inner_le_norm (b i) (Y (X (b i)))).trans
    (by rw [b.orthonormal.norm_eq_one, one_mul]; exact Y.le_opNorm _)

private theorem exists_contraction_comp_eq_abs (X : H →L[ℂ] H) :
    ∃ Y : H →L[ℂ] H, ‖Y‖ ≤ 1 ∧ Y * X = CFC.abs X := by
  let f : H →ₗ[ℂ] H := X
  let R : H →ₗ[ℂ] H := (CFC.abs X : H →L[ℂ] H)
  have hker : LinearMap.ker f ≤ LinearMap.ker R := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    exact norm_eq_zero.mp ((norm_abs_apply X x).trans (by simpa [f] using congrArg norm hx))
  let L : LinearMap.range f →ₗ[ℂ] H :=
    ((LinearMap.ker f).liftQ R hker).comp f.quotKerEquivRange.symm.toLinearMap
  have hL (x : H) : L (f.rangeRestrict x) = R x := by
    change (LinearMap.ker f).liftQ R hker
      (f.quotKerEquivRange.symm (f.rangeRestrict x)) = _
    rw [← show f.quotKerEquivRange (Submodule.Quotient.mk x) = f.rangeRestrict x from rfl,
      LinearEquiv.symm_apply_apply, Submodule.liftQ_apply]
  let Y := L.toContinuousLinearMap ∘L (LinearMap.range f).orthogonalProjectionOnto
  have hn (y : LinearMap.range f) : ‖L y‖ = ‖y‖ := by
    obtain ⟨x, hx⟩ := y.property
    have hy : f.rangeRestrict x = y := Subtype.ext hx
    rw [← hy, hL]
    exact norm_abs_apply X x
  refine ⟨Y, opNorm_le_bound _ zero_le_one fun x ↦ ?_, ?_⟩
  · change ‖L ((LinearMap.range f).orthogonalProjectionOnto x)‖ ≤ 1 * ‖x‖
    rw [hn, one_mul]
    exact (LinearMap.range f).norm_orthogonalProjectionOnto_apply_le x
  · ext x
    change L ((LinearMap.range f).orthogonalProjectionOnto (f x)) = R x
    rw [show (LinearMap.range f).orthogonalProjectionOnto (f x) = f.rangeRestrict x from
      (LinearMap.range f).orthogonalProjectionOnto_mem_subspace_eq_self (f.rangeRestrict x), hL]

/-- Trace duality and attainment by a contraction. `module: trace-norm.dual` -/
theorem traceNorm_dual (X : H →L[ℂ] H) :
    (∀ Y : H →L[ℂ] H, ‖Y‖ ≤ 1 →
      ‖LinearMap.trace ℂ H ((Y * X : H →L[ℂ] H) : H →ₗ[ℂ] H)‖ ≤ traceNorm X) ∧
    ∃ Y : H →L[ℂ] H, ‖Y‖ ≤ 1 ∧
      LinearMap.trace ℂ H ((Y * X : H →L[ℂ] H) : H →ₗ[ℂ] H) = (traceNorm X : ℂ) := by
  refine ⟨fun Y hY ↦ (abs_trace_mul_le X Y).trans ?_, ?_⟩
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right hY (traceNorm_nonneg X)
  · obtain ⟨Y, hY, hYX⟩ := exists_contraction_comp_eq_abs X
    obtain ⟨b, hb⟩ := trace_eq_sum_norm_apply_of_nonneg _ (CFC.abs_nonneg X)
    exact ⟨Y, hY, by rw [hYX, traceNorm, hb, Complex.ofReal_re]⟩

/-- The trace norm agrees with the trace on positive operators. `module: trace-norm.pos` -/
theorem traceNorm_of_nonneg (X : H →L[ℂ] H) (hX : 0 ≤ X) :
    (traceNorm X : ℂ) = LinearMap.trace ℂ H (X : H →ₗ[ℂ] H) := by
  obtain ⟨b, hb⟩ := trace_eq_sum_norm_apply_of_nonneg X hX
  rw [traceNorm, CFC.abs_of_nonneg X hX, hb, Complex.ofReal_re]

/-- The trace norm dominates the operator norm. `module: trace-norm.norm` -/
theorem norm_le_traceNorm (X : H →L[ℂ] H) : ‖X‖ ≤ traceNorm X := by
  obtain ⟨b, hb⟩ := exists_traceNorm_basis X
  refine X.opNorm_le_bound (traceNorm_nonneg X) fun x ↦ ?_
  conv_lhs => rw [← b.sum_repr x]
  rw [map_sum, hb, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [map_smul, norm_smul, b.repr_apply_apply, mul_comm ‖X (b i)‖]
  refine mul_le_mul_of_nonneg_right ((norm_inner_le_norm (b i) x).trans_eq ?_) (norm_nonneg _)
  rw [b.orthonormal.norm_eq_one, one_mul]

/-- The trace norm of zero is zero. `module: trace-norm.norm` -/
@[simp] theorem traceNorm_zero : traceNorm (0 : H →L[ℂ] H) = 0 := by
  simp [traceNorm]

/-- The trace norm satisfies the triangle inequality. `module: trace-norm.norm` -/
theorem traceNorm_add_le (X Z : H →L[ℂ] H) :
    traceNorm (X + Z) ≤ traceNorm X + traceNorm Z := by
  obtain ⟨Y, hY, he⟩ := (traceNorm_dual (X + Z)).2
  have hn := norm_add_le (LinearMap.trace ℂ H ((Y * X : H →L[ℂ] H) : H →ₗ[ℂ] H))
    (LinearMap.trace ℂ H ((Y * Z : H →L[ℂ] H) : H →ₗ[ℂ] H))
  rw [← map_add, ← toLinearMap_add, ← mul_add, he, Complex.norm_real,
    Real.norm_of_nonneg (traceNorm_nonneg _)] at hn
  exact hn.trans (add_le_add ((traceNorm_dual X).1 Y hY) ((traceNorm_dual Z).1 Y hY))

private theorem traceNorm_smul_le (c : ℂ) (X : H →L[ℂ] H) :
    traceNorm (c • X) ≤ ‖c‖ * traceNorm X := by
  obtain ⟨Y, hY, he⟩ := (traceNorm_dual (c • X)).2
  have h := mul_le_mul_of_nonneg_left ((traceNorm_dual X).1 Y hY) (norm_nonneg c)
  rw [← norm_mul, ← smul_eq_mul, ← map_smul, ← toLinearMap_smul, ← mul_smul_comm, he,
    Complex.norm_real, Real.norm_of_nonneg (traceNorm_nonneg _)] at h
  exact h

/-- The trace norm is absolutely homogeneous. `module: trace-norm.norm` -/
theorem traceNorm_smul (c : ℂ) (X : H →L[ℂ] H) :
    traceNorm (c • X) = ‖c‖ * traceNorm X := by
  by_cases hc : c = 0
  · simp [hc]
  refine le_antisymm (traceNorm_smul_le c X) ?_
  have h := traceNorm_smul_le c⁻¹ (c • X)
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul, norm_inv, ← div_eq_inv_mul] at h
  simpa only [mul_comm] using (le_div_iff₀ (norm_pos_iff.mpr hc)).mp h

private theorem trace_star (X : H →L[ℂ] H) :
    LinearMap.trace ℂ H ((star X : H →L[ℂ] H) : H →ₗ[ℂ] H) =
      star (LinearMap.trace ℂ H (X : H →ₗ[ℂ] H)) := by
  let b := stdOrthonormalBasis ℂ H
  rw [LinearMap.trace_eq_sum_inner _ b, LinearMap.trace_eq_sum_inner _ b, star_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [star_eq_adjoint, coe_coe, adjoint_inner_right]
  exact (inner_conj_symm (𝕜 := ℂ) (X (b i)) (b i)).symm

private theorem traceNorm_star_le (X : H →L[ℂ] H) : traceNorm (star X) ≤ traceNorm X := by
  obtain ⟨Y, hY, he⟩ := (traceNorm_dual (star X)).2
  have hc : LinearMap.trace ℂ H ((Y * star X : H →L[ℂ] H) : H →ₗ[ℂ] H) =
      star (LinearMap.trace ℂ H ((star Y * X : H →L[ℂ] H) : H →ₗ[ℂ] H)) := by
    rw [← trace_star, star_mul, star_star]
    exact LinearMap.trace_comp_comm' ((star X : H →L[ℂ] H) : H →ₗ[ℂ] H) (Y : H →ₗ[ℂ] H)
  have h := (traceNorm_dual X).1 (star Y) (by rwa [norm_star])
  rwa [← norm_star (LinearMap.trace ℂ H _), ← hc, he, Complex.norm_real,
    Real.norm_of_nonneg (traceNorm_nonneg _)] at h

/-- Taking the adjoint preserves the trace norm. `module: trace-norm.norm` -/
theorem traceNorm_star (X : H →L[ℂ] H) : traceNorm (star X) = traceNorm X :=
  le_antisymm (traceNorm_star_le X) (by simpa using traceNorm_star_le (star X))

/-- The trace norm vanishes exactly at zero. `module: trace-norm.norm` -/
theorem traceNorm_eq_zero (X : H →L[ℂ] H) : traceNorm X = 0 ↔ X = 0 :=
  ⟨fun h ↦ norm_eq_zero.mp (le_antisymm (h ▸ norm_le_traceNorm X) (norm_nonneg _)),
    fun h ↦ h.symm ▸ traceNorm_zero⟩

/-- The trace norm satisfies the norm axioms, is invariant under adjoint, and dominates the
operator norm. `module: trace-norm.norm` -/
theorem traceNorm_isNorm (X Z : H →L[ℂ] H) (c : ℂ) :
    traceNorm (0 : H →L[ℂ] H) = 0 ∧ traceNorm (X + Z) ≤ traceNorm X + traceNorm Z ∧
    traceNorm (c • X) = ‖c‖ * traceNorm X ∧ traceNorm (star X) = traceNorm X ∧
    ‖X‖ ≤ traceNorm X ∧ 0 ≤ traceNorm X ∧ (traceNorm X = 0 ↔ X = 0) :=
  ⟨traceNorm_zero, traceNorm_add_le X Z, traceNorm_smul c X, traceNorm_star X,
    norm_le_traceNorm X, traceNorm_nonneg X, traceNorm_eq_zero X⟩

/-- The trace norm is an operator ideal norm, allowing different domain and codomain spaces.
`module: trace-norm.ideal` -/
theorem traceNorm_comp_comp_le (A : K →L[ℂ] H) (X : K →L[ℂ] K) (B : H →L[ℂ] K) :
    traceNorm (A ∘L X ∘L B) ≤ ‖A‖ * traceNorm X * ‖B‖ := by
  obtain ⟨Y, hY, he⟩ := (traceNorm_dual (A ∘L X ∘L B)).2
  have hc : LinearMap.trace ℂ K (((B ∘L Y ∘L A) * X : K →L[ℂ] K) : K →ₗ[ℂ] K) =
      LinearMap.trace ℂ H ((Y * (A ∘L X ∘L B) : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
    exact LinearMap.trace_comp_comm' ((Y ∘L A ∘L X) : K →ₗ[ℂ] H) (B : H →ₗ[ℂ] K)
  have h := abs_trace_mul_le X (B ∘L Y ∘L A)
  rw [hc, he, Complex.norm_real, Real.norm_of_nonneg (traceNorm_nonneg _)] at h
  have hn : ‖B ∘L Y ∘L A‖ ≤ ‖B‖ * ‖A‖ := calc
    _ ≤ ‖B‖ * ‖Y ∘L A‖ := opNorm_comp_le _ _
    _ ≤ ‖B‖ * (‖Y‖ * ‖A‖) := mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ _ := by gcongr; simpa only [one_mul] using mul_le_mul_of_nonneg_right hY (norm_nonneg A)
  exact (h.trans (mul_le_mul_of_nonneg_right hn (traceNorm_nonneg X))).trans_eq (by ring)

/-- The real part of a trace is at most the trace norm. Auxiliary to `module: trace-norm.dual`. -/
theorem re_trace_le_traceNorm (X : H →L[ℂ] H) : (LinearMap.trace ℂ H X).re ≤ traceNorm X := by
  have h := (traceNorm_dual X).1 1 norm_id_le
  rw [one_mul] at h
  exact (Complex.re_le_norm _).trans h

/-- The trace norm of a nonnegative operator is the real part of its trace.
Auxiliary to `module: trace-norm.pos`. -/
theorem traceNorm_eq_re_trace {X : H →L[ℂ] H} (hX : 0 ≤ X) :
    traceNorm X = (LinearMap.trace ℂ H X).re := by
  have h := congrArg Complex.re (traceNorm_of_nonneg X hX)
  rwa [Complex.ofReal_re] at h

/-- The complement of an orthogonal projection has trace norm at most the dimension.
Auxiliary to `module: trace-norm.pos`. -/
theorem traceNorm_one_sub_le {Q : H →L[ℂ] H} (hQ : IsStarProjection Q) :
    traceNorm (1 - Q) ≤ Module.finrank ℂ H := by
  have h := traceNorm_eq_re_trace hQ.nonneg
  rw [traceNorm_eq_re_trace hQ.one_sub.nonneg, toLinearMap_sub, map_sub, toLinearMap_one,
    LinearMap.trace_one, Complex.sub_re, ← h, Complex.natCast_re]
  linarith [traceNorm_nonneg Q]

/-- Conjugation by a contraction does not increase the trace norm.
Auxiliary to `module: trace-norm.ideal`. -/
theorem traceNorm_conj_le {A : K →L[ℂ] H} (hA : ‖A‖ ≤ 1) (X : K →L[ℂ] K) :
    traceNorm (A ∘L X ∘L adjoint A) ≤ traceNorm X := by
  refine (traceNorm_comp_comp_le _ _ _).trans ?_
  have h1 : ‖adjoint A‖ ≤ 1 := (adjoint.norm_map A).trans_le hA
  have h0 := traceNorm_nonneg X
  calc ‖A‖ * traceNorm X * ‖adjoint A‖ ≤ 1 * traceNorm X * 1 := by gcongr
    _ = _ := by ring

end CftAnyons
