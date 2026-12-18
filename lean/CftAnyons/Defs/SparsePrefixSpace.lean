/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.SparseWord
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Sparse prefix spaces

The sparse prefix space `sparsePrefixSpace n R V k` is spanned by the basis vectors of the words on
`n * R` sites that agree with some sparse word at the first `k` sites. The sparse code is the space
at `k = n * R`.

## Main definitions

* `CftAnyons.sparsePrefixSpace`: the sparse prefix spaces.
-/

@[expose] public section

namespace CftAnyons

/-- The sparse prefix space `D_k`: the span of the basis vectors of the words
`w : Fin (n * R) → Option V` that agree with some sparse word at every position `t < k`.
The sparse code is `sparsePrefixSpace n R V (n * R)`. `db: sparse-prefix-space` -/
def sparsePrefixSpace (n R : ℕ) (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (Fin (n * R) → Option V)) :=
  Submodule.span ℂ {v | ∃ w : Fin (n * R) → Option V, v = EuclideanSpace.single w 1 ∧
    ∃ (s : Fin R) (x : Fin n → V), ∀ t : Fin (n * R), (t : ℕ) < k → w t = sparseWord s x t}

end CftAnyons
