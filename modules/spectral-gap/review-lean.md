# Lean review of spectral-gap

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.5. 2026-12-17.
Branch `t3/formalize-spectral-carrier-results`, reviewed head `42064a9`.
Verdict: PASS

## Semantics

`commute` — `T` commutes with the orthogonal projection onto the sum of its real eigenspaces with eigenvalues `μ ≤ c`. Commutation preserves both range and kernel, as stated.

`form_le` — The real quadratic form is at most `c * ‖x‖ ^ 2` on that sum. Agrees.

`form_gt` — The real quadratic form is strictly above `c * ‖x‖ ^ 2` on every nonzero vector in the orthogonal complement. Agrees.

`norm_le` — The vector bound and the operator norm bound both use `max |a| |c|`. The Lean statement implies the interface by applying it with the same global lower form bound. If `c < a`, every eigenvalue is above `c` and the spectral subspace is zero.

`count` — For every `a ≤ c < b`, the subspace equals the one at `a` and has the complex dimension of `W`. The spectral subspace definition and the self-adjoint eigenbasis identify its dimension with the eigenvalue count with multiplicity. Agrees.

`form_ge` — On the orthogonal complement of this same subspace the real quadratic form is at least `b * ‖x‖ ^ 2`. Agrees.

## Refactored

Removed the local completeness instance. Mathlib synthesizes `CompleteSpace H` through `FiniteDimensional.complexToReal`, `FiniteDimensional.proper_real`, and `complete_of_proper`. The spectral-subspace file imports `Mathlib.LinearAlgebra.Complex.FiniteDimensional` directly. Applied the project’s public-section convention.

## Left as is, with the reason

The eigenbasis uses the actual finrank, so empty sums cover dimension zero. The gap statements also allow either extremal subspace `W`.
