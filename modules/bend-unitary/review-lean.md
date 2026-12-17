# Lean review of bend-unitary

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.5. Date: 2026-12-17.
Branch: `t3/implement-fusion-lean-proofs`. Reviewed commit: `136a636`.

Verdict: PASS

## Semantics

- `unitary` gives bijectivity and preservation of the scalar trace of `g ≫ f†` in the input and output Hom spaces for the same standard pairing of the source. Agrees.
- `covariance` moves postcomposition by `S ⊗ₘ T` through the bend as postcomposition by `T ⊗ₘ S`. Agrees.
- `source` moves precomposition by the underlying morphism of a centre endomorphism through the bend. Agrees.
- `compose` identifies successive bends of `X` and `Y` with the bend of `X ⊗ Y`, using the nested pairing with `Y' ⊗ X'`. The two forward associators regroup the intermediate and final targets, and the inverse associator prepares the input to the combined bend. Agrees.

The underlying linear map of `bendEquiv` is definitionally `bend ℂ z X X' V`. Its inverse uses the inverse half-braiding and the two exact-pairing Hom equivalences. The examples removed from `Tests.lean` restated these four outputs and the two `bend-full-turn` outputs. The linearity example and all earlier tests are present.

## Refactored

Moved `traceForm_comp_hom` to `ExactPairing` beside `traceForm`. Used Mathlib's exact-pairing Hom equivalences for the inverse laws of the individual bends and documented the bend-equivalence API.

## Left as is, with the reason

The registered statements retain the half-braiding unitarity assumptions in `covariance`, `source`, and `compose`, and the standardness assumptions in `source` and `compose`, as required by the interface.
