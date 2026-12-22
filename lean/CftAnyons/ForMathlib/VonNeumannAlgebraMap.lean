/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.VonNeumannAlgebra.Basic
import CftAnyons.ForMathlib.VonNeumannAlgebra
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-! # Maps that are star homomorphisms on a von Neumann algebra -/

@[expose] public section

/-- A map between operators that is a unital star homomorphism on a von Neumann algebra does not
increase the norm there. -/
theorem VonNeumannAlgebra.norm_map_le {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (M : VonNeumannAlgebra H) {π : (H →L[ℂ] H) → (K →L[ℂ] K)} (hone : π 1 = 1)
    (hadd : ∀ a ∈ M, ∀ b ∈ M, π (a + b) = π a + π b)
    (hsmul : ∀ (z : ℂ), ∀ a ∈ M, π (z • a) = z • π a)
    (hmul : ∀ a ∈ M, ∀ b ∈ M, π (a * b) = π a * π b)
    (hstar : ∀ a ∈ M, π (star a) = star (π a)) {a : H →L[ℂ] H} (ha : a ∈ M) :
    ‖π a‖ ≤ ‖a‖ := by
  let _ : CStarAlgebra M.toStarSubalgebra :=
    StarSubalgebra.cstarAlgebra M.toStarSubalgebra (h_closed := M.isClosed)
  let f : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K) :=
    { toFun := fun x ↦ π x
      map_one' := hone
      map_zero' := by simpa using hsmul 0 1 (one_mem _)
      map_add' := fun x y ↦ hadd x x.2 y y.2
      map_mul' := fun x y ↦ hmul x x.2 y y.2
      commutes' := fun z ↦ by
        change π (z • 1) = algebraMap ℂ (K →L[ℂ] K) z
        rw [hsmul z 1 (one_mem _), hone, Algebra.algebraMap_eq_smul_one]
      map_star' := fun x ↦ hstar x x.2 }
  exact NonUnitalStarAlgHom.norm_apply_le f (⟨a, ha⟩ : M.toStarSubalgebra)
