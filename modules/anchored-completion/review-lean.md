# Lean review of anchored-completion
Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol. 17 December 2026. Branch `t3/lean-modes-factorisation`,
reviewed at commit 3b77283 and refactored on top of it.

Verdict: PASS

## Semantics
The Lamport review was waived, so the statements were compared with `module.toml`, `lamport.tex` and
Theorem W9 and Proposition W9′ of `research/rectangular.md`.

- **ordered**, `exists_unitary_completion_ordered`: for `Sᴴ * S = 1` and monotone integer `l`, `h` that bound
  the support of each column, there are a unitary `U` and an order embedding `b : Fin N ↪o Fin M` with
  (i) to (iv). Agrees. The interface type elaborates verbatim against the theorem.
  - In Lean `w` is fixed before `U` and `b`. The Lamport statement says that one pair serves every admissible
    `w`. This follows by applying the theorem to the least admissible `w`, which was checked in Lean.
  - The detail condition is the form the interface calls equivalent to `[k, max(k, h_{J(k)})]`. The equivalence
    uses only that `h` is monotone.
- **anchored**, `exists_unitary_completion_anchored`: the case `l = a - r`, `h = a + r`, `w = 2 * r`. Agrees.
  Ties between anchors are allowed, as in the interface.
- **`BandwidthLE`** is the database definition, with the difference taken in `ℤ`. It is stated for rectangular
  matrices over any type with zero, and is used here only for square complex ones.

Edge cases, checked by instantiation in Lean:
- `N = 0` with `w = 0` gives a diagonal unitary, and `M = 0` is included. `N > M` contradicts `Sᴴ * S = 1`.
- `N = M` forces `b = id` and `U = S`.
- Windows may stick out of the range on either side. `[-5, 7]` on one site satisfies the hypotheses.
- All window and slot inequalities are in `ℤ`. There is no natural subtraction, no division and no junk value.

## Refactored
- The 230-line proof of `ordered` is now about 25 lines over named private lemmas: `conjTranspose_detail`,
  `ker_defect`, `card_filter_slots`, `card_slots`, `le_slot`, `slot_le`, `detail_apply_of_lt`,
  `exists_window_of_detail_apply_ne_zero`, `orthonormal_completion`, `bandwidthLE_of_windows`.
- The columns of `U` are a `Function.extend` instead of a `dite` with `Classical.choose`.
- The hand-built equivalence for the rank count is replaced by `ker_domRestrict`, `map_comap_eq` and
  `equivMapOfInjective`. The triangularity argument is Mathlib's `gramSchmidt_inv_triangular`.
- `ForMathlib/GramSchmidtPivots`: the public lemma is now `finrank_span_gramSchmidtNormed_image`, the dimension
  itself. The version with a sum of two counts is dropped.
- `ForMathlib/FinrankSpan` is new, with `LinearIndepOn.finrank_span_image`, used twice.
- `ForMathlib/EuclideanCoordinates`: `toEuclideanLin_basisFun` is a vector equation with `Matrix.col`,
  unitarity by columns is an `iff`, and `leftInverse_toEuclideanLin` replaces repeated computations.

## Left as is, with the reason
- The names and statements of the two outputs and of `BandwidthLE`, as instructed.
- `sites` is a private abbreviation in both Lean files. A shared public one would need a database entry.
