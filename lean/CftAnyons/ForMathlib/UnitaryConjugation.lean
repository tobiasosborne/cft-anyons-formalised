/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.Group.Center
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Unitary conjugations that agree on a set of operators -/

@[expose] public section

open Set

namespace LinearIsometryEquiv

variable {𝕜 H K : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

/-- The conjugations by two unitaries `e` and `f` agree on an operator if and only if it commutes
with `f⁻¹ e`. -/
theorem conjStarAlgEquiv_eq_iff_commute (e f : H ≃ₗᵢ[𝕜] K) (x : H →L[𝕜] H) :
    e.conjStarAlgEquiv x = f.conjStarAlgEquiv x ↔
      Commute ((e.trans f.symm).toContinuousLinearEquiv : H →L[𝕜] H) x := by
  constructor
  · intro h
    ext ξ
    have := congr(f.symm ($h (e ξ)))
    simpa using this
  · intro h
    ext ζ
    have := congr(f ($(h.eq) (e.symm ζ)))
    simpa using this

/-- If the conjugations by two unitaries agree on a set of operators, then they agree on its
bicommutant. -/
theorem eqOn_conjStarAlgEquiv_centralizer_centralizer {e f : H ≃ₗᵢ[𝕜] K} {S : Set (H →L[𝕜] H)}
    (h : EqOn e.conjStarAlgEquiv f.conjStarAlgEquiv S) :
    EqOn e.conjStarAlgEquiv f.conjStarAlgEquiv S.centralizer.centralizer := fun b hb ↦
  (conjStarAlgEquiv_eq_iff_commute e f b).2 <| hb _ <| mem_centralizer_iff.2 fun x hx ↦
    ((conjStarAlgEquiv_eq_iff_commute e f x).1 (h hx)).eq.symm

end LinearIsometryEquiv
