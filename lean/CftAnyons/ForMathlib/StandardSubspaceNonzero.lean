/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.StandardSubspace
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # A standard subspace of a space that is not zero is not zero -/

public section

/-- A space with a nonempty Hilbert basis is not zero. -/
theorem HilbertBasis.nontrivial {ι 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Nonempty ι] (b : HilbertBasis ι 𝕜 E) : Nontrivial E :=
  ‹Nonempty ι›.elim fun i ↦ ⟨b i, 0, b.orthonormal.ne_zero i⟩

/-- A standard subspace of a space that is not zero is not zero. -/
theorem StandardSubspace.toClosedSubmodule_ne_bot {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Nontrivial H] (K : StandardSubspace H) :
    K.toClosedSubmodule ≠ ⊥ := by
  intro h
  have hI : K.toClosedSubmodule.mulI ≤ ⊥ := fun x hx ↦ by
    rw [ClosedSubmodule.mulI, ClosedSubmodule.mem_mapEquiv_iff, scalarSMulCLE_symm_apply, h] at hx
    exact ClosedSubmodule.mem_bot.mpr ((smul_eq_zero_iff_eq _).mp (ClosedSubmodule.mem_bot.mp hx))
  have htop : (⊤ : ClosedSubmodule ℝ H) ≤ ⊥ := K.IsCyclic ▸ sup_le h.le hI
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  exact hx (ClosedSubmodule.mem_bot.mp (htop (ClosedSubmodule.mem_top (x := x))))
