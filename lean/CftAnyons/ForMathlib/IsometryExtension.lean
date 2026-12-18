/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Extending an operator by a scalar beyond the range of an isometry

Let `V : E → F` be an isometry, `K` an operator on `E` and `λ` real. The operator
`L = V K V† + λ (1 - V V†)` on `F` acts as `K` on the range of `V` and as `λ` on its orthogonal
complement. This file collects its elementary properties.

## Main results

* `ContinuousLinearMap.isSelfAdjoint_isometryExtension`: `L` is self-adjoint if `K` is.
* `ContinuousLinearMap.norm_isometryExtension_le`: `‖L‖ ≤ max ‖K‖ |λ|`.
* `ContinuousLinearMap.le_isometryExtension`: `L ≥ -κ` if `K ≥ -κ` and `λ ≥ -κ`.
* `ContinuousLinearMap.trace_one_sub_comp_adjoint`: `Tr (1 - V V†) = dim F - dim E`.
* `ContinuousLinearMap.trace_comp_comp_adjoint`: `Tr (V A V†) = Tr A`.
-/

@[expose] public section

open scoped InnerProduct InnerProductSpace

namespace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {V : E →L[ℂ] F} (hV : V† ∘L V = 1)

include hV

private theorem adjoint_apply_apply (x : E) : adjoint V (V x) = x := DFunLike.congr_fun hV x

/-- The compression of `V K V† + λ (1 - V V†)` by `V` is `K`. -/
theorem adjoint_comp_isometryExtension_comp (K : E →L[ℂ] E) (lam : ℝ) :
    V† ∘L (V ∘L K ∘L V† + lam • (1 - V ∘L V†)) ∘L V = K := by
  ext x
  simp [adjoint_apply_apply hV]

/-- `V K V† + λ (1 - V V†)` commutes with the range projection `V V†`. -/
theorem commute_isometryExtension (K : E →L[ℂ] E) (lam : ℝ) :
    Commute (V ∘L K ∘L V† + lam • (1 - V ∘L V†)) (V ∘L V†) := by
  ext x
  simp [adjoint_apply_apply hV]

/-- `V K V† + λ (1 - V V†)` acts as `λ` on the orthogonal complement of the range of `V`. -/
theorem isometryExtension_apply_sub (K : E →L[ℂ] E) (lam : ℝ) (v : F) :
    (V ∘L K ∘L V† + lam • (1 - V ∘L V†)) (v - V (adjoint V v)) =
      lam • (v - V (adjoint V v)) := by
  simp [adjoint_apply_apply hV]

omit hV in
private theorem isSelfAdjoint_comp_adjoint (V : E →L[ℂ] F) : IsSelfAdjoint (V ∘L V†) := by
  rw [isSelfAdjoint_iff', adjoint_comp, adjoint_adjoint]

omit hV in
private theorem isSelfAdjoint_smul_one_sub (V : E →L[ℂ] F) (lam : ℝ) :
    IsSelfAdjoint (lam • (1 - V ∘L V†)) := by
  rw [← Complex.coe_smul]
  exact IsSelfAdjoint.smul (Complex.conj_ofReal lam)
    ((IsSelfAdjoint.one _).sub (isSelfAdjoint_comp_adjoint V))

omit hV in
/-- `V K V† + λ (1 - V V†)` is self-adjoint if `K` is. -/
theorem isSelfAdjoint_isometryExtension {K : E →L[ℂ] E} (hK : IsSelfAdjoint K) (lam : ℝ) :
    IsSelfAdjoint (V ∘L K ∘L V† + lam • (1 - V ∘L V†)) :=
  (hK.conj_adjoint V).add (isSelfAdjoint_smul_one_sub V lam)

/-- `‖V K V† + λ (1 - V V†)‖ ≤ max ‖K‖ |λ|`. -/
theorem norm_isometryExtension_le (K : E →L[ℂ] E) (lam : ℝ) :
    ‖V ∘L K ∘L V† + lam • (1 - V ∘L V†)‖ ≤ max ‖K‖ |lam| := by
  have hn : ∀ x, ‖V x‖ = ‖x‖ := V.norm_map_iff_adjoint_comp_self.2 hV
  refine opNorm_le_bound _ (le_max_of_le_right (abs_nonneg lam)) fun v ↦ ?_
  set M := max ‖K‖ |lam|
  set u := adjoint V v
  set w := v - V u
  have hw : ∀ a, ⟪V a, w⟫_ℂ = 0 := fun a ↦ by
    simp [w, u, inner_sub_right, ← adjoint_inner_right, adjoint_apply_apply hV]
  have hv : v = V u + w := by simp [w]
  have hL : (V ∘L K ∘L V† + lam • (1 - V ∘L V†)) v = V (K u) + lam • w := by
    simp [w, u, smul_sub]
  have hKu : ‖K u‖ ≤ M * ‖u‖ := (K.le_opNorm u).trans (by gcongr; exact le_max_left _ _)
  have hlw : ‖lam • w‖ ≤ M * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs]; gcongr; exact le_max_right _ _
  have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (V (K u)) (lam • w)
    (by rw [← Complex.coe_smul, inner_smul_right, hw, mul_zero])
  have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (V u) w (hw u)
  rw [hn] at h1 h2
  rw [← hv] at h2
  rw [hL, mul_self_le_mul_self_iff (norm_nonneg _) (by positivity), h1]
  calc ‖K u‖ * ‖K u‖ + ‖lam • w‖ * ‖lam • w‖
      ≤ (M * ‖u‖) * (M * ‖u‖) + (M * ‖w‖) * (M * ‖w‖) := by gcongr
    _ = M * ‖v‖ * (M * ‖v‖) := by linear_combination (M * M) * h2.symm

/-- The projection `1 - V V†` onto the orthogonal complement of the range of `V` is positive. -/
theorem isPositive_one_sub_comp_adjoint : (1 - V ∘L V†).IsPositive := by
  have hQ : (1 - V ∘L V†)† ∘L (1 - V ∘L V†) = 1 - V ∘L V† := by
    rw [((IsSelfAdjoint.one _).sub (isSelfAdjoint_comp_adjoint V)).adjoint_eq]
    ext x
    simp [adjoint_apply_apply hV]
  exact hQ ▸ isPositive_adjoint_comp_self _

/-- `V K V† + λ (1 - V V†) ≥ -κ` if `K ≥ -κ` and `λ ≥ -κ`. -/
theorem le_isometryExtension {K : E →L[ℂ] E} (lam κ : ℝ) (hK : -κ • 1 ≤ K) (hlam : -κ ≤ lam) :
    -κ • 1 ≤ V ∘L K ∘L V† + lam • (1 - V ∘L V†) := by
  have heq : V ∘L K ∘L V† + lam • (1 - V ∘L V†) - -κ • 1 =
      V ∘L (K - -κ • 1) ∘L V† + ((lam + κ : ℝ) : ℂ) • (1 - V ∘L V†) := by
    ext x
    simp only [add_apply, sub_apply, comp_apply, smul_apply, map_sub, map_smul_of_tower,
      Complex.coe_smul, one_apply_eq_self]
    module
  rw [← sub_nonneg, heq, nonneg_iff_isPositive]
  refine ((nonneg_iff_isPositive.1 (sub_nonneg.2 hK)).conj_adjoint V).add ?_
  refine (isPositive_one_sub_comp_adjoint hV).smul_of_nonneg ?_
  exact_mod_cast (by linarith : (0 : ℝ) ≤ lam + κ)

section Trace

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

/-- Conjugation by an isometry preserves the trace: `Tr (V A V†) = Tr A`. -/
theorem trace_comp_comp_adjoint (A : E →L[ℂ] E) :
    LinearMap.trace ℂ F (V ∘L A ∘L V† : F →L[ℂ] F) = LinearMap.trace ℂ E (A : E →ₗ[ℂ] E) := by
  have h : ((V ∘L A ∘L V† : F →L[ℂ] F) : F →ₗ[ℂ] F) =
      (V : E →ₗ[ℂ] F) ∘ₗ ((A ∘L V† : F →L[ℂ] E) : F →ₗ[ℂ] E) := rfl
  rw [h, LinearMap.trace_comp_comm', ← toLinearMap_comp, comp_assoc, hV, one_def, comp_id]

/-- The orthogonal complement of the range of an isometry `V : E → F` has dimension
`dim F - dim E`: `Tr (1 - V V†) = dim F - dim E`. -/
theorem trace_one_sub_comp_adjoint :
    LinearMap.trace ℂ F (1 - V ∘L V† : F →L[ℂ] F) =
      (Module.finrank ℂ F : ℂ) - Module.finrank ℂ E := by
  have h := trace_comp_comp_adjoint hV 1
  rw [one_def, id_comp, ← one_def] at h
  rw [toLinearMap_sub, map_sub, h, toLinearMap_one, toLinearMap_one, LinearMap.trace_one,
    LinearMap.trace_one]

end Trace

end ContinuousLinearMap
