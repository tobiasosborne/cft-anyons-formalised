# Lean review of ring-rotation-power

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.5. Date: 2026-12-17.
Branch: `t3/implement-fusion-lean-proofs`. Reviewed commit: `136a636`.

Verdict: PASS

## Semantics

- `isometry` says the rotation preserves the trace form for every cell count with the specified standard pairings. The rotation is already a linear equivalence, including at zero cells. Agrees.
- `power` says that precomposition by `inverseTwist z a'` after applying the positive rotation `M` times recovers each state for `0 < M`. In Lean the resulting composition is `inverseTwist z a' ≫ (ringRotation z Y Y' M ^ M) f`. Agrees.
- `source` says the rotation commutes with precomposition by the underlying morphism of every centre endomorphism, including at zero cells. Agrees.

The tensor powers start at the unit and recurse on the right by adjoining a factor on the left. The zero case of `tensorPowIso` is the left unitor with transport along the forced equality of exponents. The impossible successor-to-zero case is excluded by the sum equality. The successor case applies the forward associator and then the recursively regrouped right-hand factor. Its unitarity follows from that recursion. For `M = n + 1`, the inverse rotation applies the bend, then applies the inverse right unitor of `Y` on the last factor and regroups by `r_{n,1}`. The rotation itself is the inverse equivalence. At `M = 0` it is the identity.

## Refactored

Scoped instance registration for the private nested pairing and its standardness to the power proof. Documented the tensor-power and rotation API.

## Left as is, with the reason

The Lean induction starts with the unit block and adds cells on the left using the nested pairing. The Lamport induction starts at one cell and builds left-nested blocks. The last Lean step uses the full turn with the whole block and applies it to `U^M f`, giving the registered statement in the same coordinates. The positivity assumption on `M` remains part of that statement.
