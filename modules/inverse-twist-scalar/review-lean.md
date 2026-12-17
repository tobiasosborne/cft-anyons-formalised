# Lean review of inverse-twist-scalar

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.5. Date: 2026-12-17.
Branch: `t3/implement-fusion-lean-proofs`. Reviewed commit: `136a636`.

Verdict: PASS

## Semantics

- `central` supplies a centre endomorphism whose underlying morphism is the composite defining `inverseTwist`. Agrees.
- `unitary` gives both dagger inverse identities on the underlying object. Agrees.
- `scalar` takes the scalar-endomorphism hypothesis in the centre and gives a complex number of norm one whose scalar action on `inverseTwist` yields the identity. Agrees.

The second bend uses the full turn at the identity, followed by naturality in the remainder. The third uses naturality in the remainder with the adjoint pairing of `B'` with `B`. That pairing and its standardness are introduced inside the proofs that use them. The third bend is computed for arbitrary `t`. Centrality follows by comparing the three bends with the whole-target bend and recovering the crossed morphism using the coevaluation triangle.

In `scalar`, a zero identity forces the inverse twist to vanish by composition with that identity, so the witness is one. When the identity is nonzero, scalar cancellation is valid and the witness is the conjugate of the scalar of the inverse twist.

## Refactored

Corrected the private trace-isometry helper's docstring to describe the surjectivity it establishes.

## Left as is, with the reason

The second and third bends use the same composites as the Lamport proof. The full-turn and naturality lemmas establish them independently of this module's outputs.
