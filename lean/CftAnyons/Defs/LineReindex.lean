/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.LpReindex

/-! # Reindexing the line Hilbert space -/

@[expose] public section

open scoped lp

namespace CftAnyons

/-- Reindex a square-summable sequence by an injective site map, extending by zero.
`db: line-reindex` -/
noncomputable def lineReindex (f : ℤ → ℤ) (hf : Function.Injective f) :
    ℓ²(ℤ, ℂ) →ₗᵢ[ℂ] ℓ²(ℤ, ℂ) :=
  lp.reindexIsometry f hf

/-- Reindexing a site vector sends its coefficient to the image site. `db: line-reindex` -/
@[simp] theorem lineReindex_single (f : ℤ → ℤ) (hf : Function.Injective f) (x : ℤ) (c : ℂ) :
    lineReindex f hf (lp.single 2 x c) = lp.single 2 (f x) c :=
  lp.reindexIsometry_single f hf x c

/-- Translation along the line is unitary. `db: line-reindex` -/
theorem lineReindex_add_surjective (k : ℤ) :
    Function.Surjective (lineReindex (· + k) (fun _ _ h ↦ add_right_cancel h)) :=
  lp.reindexIsometry_surjective (Equiv.addRight k)

end CftAnyons
