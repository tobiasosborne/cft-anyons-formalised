# Lean review of standard-duals-exist

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.5. Date: 2026-12-17.
Branch: `t3/fusion-lean-results`. Reviewed commit: `3591af4`.

Verdict: PASS

## Semantics

- `simple` takes a simple `X` and an exact pairing with the specified `X'`. It returns a pairing on the same objects whose evaluation and coevaluation obey both triangles and whose two traces agree on every endomorphism of `X`. The explicit `IsStandard` argument is the returned pairing. Agrees.
- `exists` unfolds to a dual object and an exact pairing for every `X`, with equality of the two traces for that very pairing. The resulting dual is the orthogonal sum of the chosen summand duals. Agrees.

The triangle on the simple object and its nonzero identity force both structure maps to be nonzero. The unit scalar identifies each squared norm with a strictly positive real. Thus the positive fourth root and the inverse used by `rescale` are defined, and scaling by reciprocal factors preserves the triangles. For the general case, `sumPairing` builds both triangles from the summands. Standardness compares the two traces of the same compressed endomorphism in each summand. In the empty case, the two identity resolutions and both traces are zero.

## Refactored

Named the pairing witnesses explicitly, scoped summand instances to the existence proof, and corrected the module summary to describe the use of orthogonality. Applied the public-section convention.

## Left as is, with the reason

The two private pairing constructors package data and proofs of the triangles. The local summand instances make their intended pairings available during elaboration. The witnesses at the simple and general outputs are explicit existential data.
