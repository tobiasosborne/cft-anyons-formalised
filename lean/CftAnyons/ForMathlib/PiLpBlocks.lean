/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Single components in finite Hilbert sums -/

@[expose] public section

open scoped InnerProductSpace

namespace PiLp

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace 𝕜 (F i)]

/-- Pairing with a vector supported at one index in the first slot reads that component. -/
theorem inner_single_left (i : ι) (v : F i) (x : PiLp 2 F) :
    ⟪single 2 i v, x⟫_𝕜 = ⟪v, x i⟫_𝕜 := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · rw [PiLp.single_eq_same]
  · intro j _ hj
    simp [PiLp.single_eq_of_ne _ hj]
  · simp

/-- Pairing with a vector supported at one index in the second slot reads that component. -/
theorem inner_single_right (i : ι) (v : F i) (x : PiLp 2 F) :
    ⟪x, single 2 i v⟫_𝕜 = ⟪x i, v⟫_𝕜 := by
  rw [← inner_conj_symm, inner_single_left, inner_conj_symm]

end PiLp
