/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FineChain
public import CftAnyons.ForMathlib.ZModAddChar

/-! # Fine-ring Fourier sums -/

@[expose] public section

namespace CftAnyons.FineChain

variable {N : ℕ} [NeZero N] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (c : FineChain N H)

/-- Fourier sum of the fine density with positive phase, indexed by a fine momentum.
`db: fine-chain-fourier` -/
noncomputable def fourier (q : ZMod (2 * N)) : H →L[ℂ] H :=
  ∑ r, ZMod.stdAddChar (q * r) • c.U r

/-- The site sum for a fine Fourier mode. `db: fine-chain-fourier` -/
theorem fourier_eq (q : ZMod (2 * N)) : c.fourier q = ∑ r, ZMod.stdAddChar (q * r) • c.U r := rfl

/-- The fine zero mode is the sum of all site operators. `db: fine-chain-fourier` -/
@[simp] theorem fourier_zero : c.fourier 0 = ∑ r, c.U r := by simp [fourier]

/-- Taking the adjoint reverses the fine momentum. `db: fine-chain-fourier` -/
@[simp] theorem star_fourier (q : ZMod (2 * N)) : star (c.fourier q) = c.fourier (-q) := by
  simp [fourier, star_sum, star_smul, (c.selfAdjoint_U _).star_eq]

end CftAnyons.FineChain
