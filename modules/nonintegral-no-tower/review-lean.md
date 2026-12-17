# Lean review of nonintegral-no-tower

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.5. Date: 2026-12-17.
Branch: `t3/formalize-fusion-fpdim-results`. Reviewed commit: `1cbf291`.

Verdict: PASS

## Semantics

- `no_tower` rules out a sequence indexed by all natural numbers of elements with every integer coordinate at least one, where the next element raised to the given natural exponent `s j ≥ 2` equals `k j ≥ 1` copies of the current element. The given dimension is positive on the basis and has a value outside the integer image in the reals. Positive integer exponents and multiplicities in the prose correspond to these natural numbers. Agrees.

## Refactored

Specify the natural exponent in the roots helper and its use here. Clarify the given dimension and the field containing the quotients in the docstrings.

## Left as is, with the reason

The Lean proof works with `φ(δ(X j)) / δ(X j)` in the compositum of the dimension field and its image. The Lamport proof uses a determinant-normalized value in the dimension field. Both arguments yield infinitely many roots of one element in a fixed number field. In Lean, the complexes in the denominator come from the field inclusion and are nonzero by positivity. The positive natural multiplicity has a nonzero complex cast and cancels. Powers of a single element require only the ambient ring structure. The only direct result import is the declared conjugate module.

The number-field helper applies also to the zero element and uses the declared bounded-integral-elements finiteness theorem. The local Mathlib sources give that finiteness theorem, with no corresponding finiteness statement for roots of arbitrary positive order. The nonintegral dimension and full-support hypotheses are realized by the half‑E₈ example checked during the conjugate review.

## Checks

`lean/scripts/check.sh` passed, including the axiom check for every registered output.
