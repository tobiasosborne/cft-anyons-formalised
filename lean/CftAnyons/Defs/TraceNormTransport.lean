/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.TraceNorm
import CftAnyons.ForMathlib.IsometryExtension
public import CftAnyons.ForMathlib.UnitaryTransport

/-! # The trace norm under isometries, and transport of a heat estimate along a unitary -/

@[expose] public section

open scoped InnerProduct
open ContinuousLinearMap

namespace CftAnyons

variable {E F K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [CompleteSpace F] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Conjugation by an isometry preserves the trace norm. `db: trace-norm` -/
theorem traceNorm_comp_comp_adjoint {W : E →L[ℂ] F} (hW : W† ∘L W = 1) (A : E →L[ℂ] E) :
    traceNorm (W ∘L A ∘L W†) = traceNorm A := by
  have hleft (x : E) : (W†) (W x) = x := DFunLike.congr_fun hW x
  have h : CFC.abs (W ∘L A ∘L W†) = W ∘L CFC.abs A ∘L W† := by
    refine CFC.sqrt_unique ?_ (nonneg_iff_isPositive.2
      ((nonneg_iff_isPositive.1 (CFC.abs_nonneg A)).conj_adjoint W))
    ext x
    have hA := DFunLike.congr_fun (CFC.abs_mul_abs A) ((W†) x)
    simp only [mul_apply_eq_comp, comp_apply, star_eq_adjoint, adjoint_comp, adjoint_adjoint,
      hleft] at hA ⊢
    rw [hA]
  rw [traceNorm, h, trace_comp_comp_adjoint hW, traceNorm]

/-- A unitary that intertwines two operators carries the distance of the heat of the first to an
operator `D Z D†` to the distance of the heat of the second to `(W D) Z (W D)†`.
`db: trace-norm` -/
theorem traceNorm_transport {W : E →L[ℂ] F} (h1 : W† ∘L W = 1) (h2 : W ∘L W† = 1)
    {A : E →L[ℂ] E} {B : F →L[ℂ] F} (h : B ∘L W = W ∘L A) (D : K →L[ℂ] E) (Z : K →L[ℂ] K) (t : ℝ) :
    traceNorm (NormedSpace.exp (-t • B) - (W ∘L D) ∘L Z ∘L (W ∘L D)†) =
      traceNorm (NormedSpace.exp (-t • A) - D ∘L Z ∘L D†) := by
  have hkey : NormedSpace.exp (-t • B) - (W ∘L D) ∘L Z ∘L (W ∘L D)† =
      W ∘L (NormedSpace.exp (-t • A) - D ∘L Z ∘L D†) ∘L W† := by
    rw [exp_smul_eq_conj h2 h, sub_comp, comp_sub, adjoint_comp]
    rfl
  rw [hkey, traceNorm_comp_comp_adjoint h1]

end CftAnyons
