# Lean review of bend-full-turn

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.5. Date: 2026-12-17.
Branch: `t3/implement-fusion-lean-proofs`. Reviewed commit: `136a636`.

Verdict: PASS

## Semantics

- `full_turn` inserts the inverse right unitor before bending the entire target with unit remainder, then removes the unit via the left unitor. The result is `inverseTwist z a' ≫ f`, with both pairings standard. Agrees.
- `braiding` inserts the adjoint of the evaluation to the left of the source, applies the inverse half-braiding at the source, and contracts with the evaluation. It applies to every exact pairing and half-braiding. Agrees.

The definition of `inverseTwist` agrees with both database forms. In composition order it inserts `R_a` on the right, crosses `a'` by the forward half-braiding, and contracts by `R_a†`, leaving the last factor `a`.

## Refactored

Reused the explicit associator and unitor formula for `inverseTwist` in the proof of `braiding`. Documented the defining composite and recorded the use of the half-braiding lemmas in `braiding`.

## Left as is, with the reason

The registered full turn retains half-braiding unitarity as specified by the interface. The half-braiding lemmas use only the general monoidal structure and belong in `ForMathlib`.
