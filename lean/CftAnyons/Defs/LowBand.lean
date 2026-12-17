/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# The low-band setting

An isometry `U : K → H` embeds a low-energy space into the kernel of an operator `A` on `H` that is
at least `Γ` on the orthogonal complement of the range, and a self-adjoint perturbation `B` is small
compared with the gap `Γ`. Results about `A + B` in this setting are in
`CftAnyons.Results.Carrier.LowBandAngles` and `CftAnyons.Results.Carrier.LowBandCompression`.

## Main definitions

* `CftAnyons.LowBand`: the hypotheses on `U`, `A`, `B`, `β` and `Γ`.
-/

@[expose] public section

open scoped InnerProduct

namespace CftAnyons

/-- The low-band setting for an isometry `U : K → H` between Hilbert spaces, with range projection
`P = U ∘L U†`, operators `A` and `B` on `H`, and real numbers `β` and `Γ`: `A` vanishes on the range
of `P` and `A ≥ Γ (1 - P)`, and `B` is self-adjoint with `‖B‖ ≤ β` and `4 β < Γ`.
`db: low-band-setting` -/
structure LowBand {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : K →L[ℂ] H) (A B : H →L[ℂ] H) (β Γ : ℝ) : Prop where
  /-- `U` is an isometry. -/
  adjoint_comp_self : U† ∘L U = 1
  /-- `A` vanishes on the range of `U`. -/
  comp_proj : A ∘L (U ∘L U†) = 0
  /-- `A` is at least `Γ` on the orthogonal complement of the range of `U`. -/
  smul_compl_le : Γ • (1 - U ∘L U†) ≤ A
  /-- The perturbation `B` is self-adjoint. -/
  isSelfAdjoint : IsSelfAdjoint B
  /-- The perturbation `B` is bounded by `β`. -/
  norm_le : ‖B‖ ≤ β
  /-- The perturbation is small compared with the gap. -/
  four_mul_lt : 4 * β < Γ

end CftAnyons
