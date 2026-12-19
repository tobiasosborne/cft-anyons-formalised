/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FineChainExcitation
public import CftAnyons.Defs.FineChainFourier
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! # Fine-chain spectral moments -/

@[expose] public section

open scoped InnerProductSpace ComplexOrder
open ContinuousLinearMap

namespace CftAnyons.FineChain

variable {N : ℕ} [NeZero N] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (c : FineChain N H)

/-- The sum of the spectral moments of the two vectors obtained by applying the Fourier mode
and its adjoint to the ground vector, divided by the number of fine sites.
`db: fine-chain-moment` -/
noncomputable def moment (l : ℕ) (q : ZMod (2 * N)) : ℝ :=
  (⟪c.fourier q c.Ω, (c.G ^ l) (c.fourier q c.Ω)⟫_ℂ +
    ⟪star (c.fourier q) c.Ω, (c.G ^ l) (star (c.fourier q) c.Ω)⟫_ℂ).re / (2 * N)

/-- The real quadratic forms defining the moment. `db: fine-chain-moment` -/
theorem moment_eq (l : ℕ) (q : ZMod (2 * N)) :
    c.moment l q =
      (⟪c.fourier q c.Ω, (c.G ^ l) (c.fourier q c.Ω)⟫_ℂ +
        ⟪star (c.fourier q) c.Ω, (c.G ^ l) (star (c.fourier q) c.Ω)⟫_ℂ).re / (2 * N) := rfl

private theorem inner_pow_nonneg (l : ℕ) (x : H) : 0 ≤ ⟪x, (c.G ^ l) x⟫_ℂ :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (CStarAlgebra.pow_nonneg c.G l c.G_nonneg)).inner_nonneg_right x

/-- The sum of the two vector quadratic forms is real and gives the moment after normalization.
`db: fine-chain-moment` -/
theorem ofReal_moment_eq_inner (l : ℕ) (q : ZMod (2 * N)) :
    (c.moment l q : ℂ) =
      (⟪c.fourier q c.Ω, (c.G ^ l) (c.fourier q c.Ω)⟫_ℂ +
        ⟪star (c.fourier q) c.Ω, (c.G ^ l) (star (c.fourier q) c.Ω)⟫_ℂ) / (2 * N) := by
  rw [moment]
  push_cast
  congr 1
  refine Complex.ext (Complex.ofReal_re _) ?_
  exact (Complex.nonneg_iff.mp
    (add_nonneg (c.inner_pow_nonneg l _) (c.inner_pow_nonneg l _))).2

/-- The moment has the stated complex expectation, whose imaginary part is zero.
`db: fine-chain-moment` -/
theorem ofReal_moment (l : ℕ) (q : ZMod (2 * N)) :
    (c.moment l q : ℂ) =
      (⟪c.Ω, (star (c.fourier q) * c.G ^ l * c.fourier q) c.Ω⟫_ℂ +
        ⟪c.Ω, (c.fourier q * c.G ^ l * star (c.fourier q)) c.Ω⟫_ℂ) / (2 * N) := by
  have h (X : H →L[ℂ] H) :
      ⟪c.Ω, (star X * c.G ^ l * X) c.Ω⟫_ℂ = ⟪X c.Ω, (c.G ^ l) (X c.Ω)⟫_ℂ := by
    change ⟪c.Ω, X.adjoint ((c.G ^ l) (X c.Ω))⟫_ℂ = _
    rw [adjoint_inner_right]
  have h' := h (star (c.fourier q))
  rw [star_star] at h'
  rw [h, h', ofReal_moment_eq_inner]

/-- The first moment is the normalized ground-vector double commutator.
`db: fine-chain-moment` -/
theorem ofReal_moment_one_eq_inner_energy (q : ZMod (2 * N)) :
    (c.moment 1 q : ℂ) =
      ⟪c.Ω, ⁅star (c.fourier q), ⁅c.G, c.fourier q⁆⁆ c.Ω⟫_ℂ / (2 * N) := by
  rw [c.inner_energy, c.ofReal_moment_eq_inner, pow_one]

/-- Every fine-chain spectral moment is nonnegative. `db: fine-chain-moment` -/
theorem moment_nonneg (l : ℕ) (q : ZMod (2 * N)) : 0 ≤ c.moment l q := by
  exact div_nonneg
    (Complex.nonneg_iff.mp (add_nonneg (c.inner_pow_nonneg l _) (c.inner_pow_nonneg l _))).1
    (by positivity)

end CftAnyons.FineChain
