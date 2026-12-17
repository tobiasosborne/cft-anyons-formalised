# Lean review of low-band-angles

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.5. 2026-12-17.
Branch `t3/formalize-spectral-carrier-results`, reviewed head `42064a9`.
Verdict: PASS

## Semantics

`rank` — The spectral subspace at `c` equals the one at `β`. Its complex dimension and the rank of `U ∘L U†` both equal the dimension of `K`. Agrees.

`low_norm` — The operator norm of `(A + B) ∘L Q` is at most `β`. Agrees.

`high_form` — The real quadratic form of `A + B` is at least `(Γ - β) * ‖x‖ ^ 2` for every `x` orthogonal to the spectral subspace. Agrees.

`angle` — The operator norm of `(1 - P) ∘L Q` is at most `2 * β / Γ`. Agrees.

`angle_rev` — The operator norm of `(1 - Q) ∘L P` is at most `β / (Γ - β)`, which is at most `2 * β / Γ`. Agrees.

The six fields of `LowBand` match `low-band-setting` and bundle exactly the operator and gap hypotheses of both interfaces. Completeness follows from finite dimensionality, which the output theorems assume. The threshold is a separate parameter with both interface inequalities. The norm bound implies `β ≥ 0`, so both angle denominators are strictly positive. Mathlib's Loewner order makes the positive difference self-adjoint, and the proof recovers self-adjointness of `A` from this and that of the lower bound.

## Refactored

Used Mathlib's completeness inference, expanded composition and subtraction with the corresponding operator application lemmas, and applied the project’s public-section convention.

## Left as is, with the reason

The direct reverse estimate uses the declared spectral-gap commutation and high form bound. It gives the interface's first inequality even when the low band or its complement has dimension zero.
