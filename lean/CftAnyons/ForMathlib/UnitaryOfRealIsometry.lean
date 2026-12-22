/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Unitary representations from real-linear isometric actions

A real-linear isometric action of a group on a complex Hilbert space that commutes with the
imaginary unit is a unitary representation. -/

@[expose] public section

/-- An action of a group by real-linear isometric equivalences that commute with the multiplication
by the imaginary unit is an action by unitary operators. -/
theorem exists_monoidHom_unitary_apply_eq {G H : Type*} [Group G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (R : G →* (H ≃ₗᵢ[ℝ] H))
    (hR : ∀ g x, R g (Complex.I • x) = Complex.I • R g x) :
    ∃ u : G →* unitary (H →L[ℂ] H), ∀ g x, (u g : H →L[ℂ] H) x = R g x := by
  have hsmul (g : G) (c : ℂ) (x : H) : R g (c • x) = c • R g x := by
    rw [← Complex.re_add_im c, add_smul, add_smul, map_add, mul_smul, mul_smul, Complex.coe_smul,
      Complex.coe_smul, map_smul, map_smul, hR, Complex.coe_smul, Complex.coe_smul]
  let e (g : G) : H ≃ₗᵢ[ℂ] H := { R g with map_smul' := hsmul g }
  exact ⟨Unitary.linearIsometryEquiv.symm.toMonoidHom.comp
    { toFun := e
      map_one' := by
        ext x
        change R 1 x = x
        rw [map_one]
        rfl
      map_mul' g h := by
        ext x
        change R (g * h) x = R g (R h x)
        rw [map_mul]
        rfl }, fun _ _ ↦ rfl⟩
