# Lean review of orthogonal-decomposition

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.5. Date: 2026-12-17.
Branch: `t3/fusion-lean-results`. Reviewed commit: `3591af4`.

Verdict: PASS

## Semantics

- `unitary_iso` assumes both objects are simple and an isomorphism exists. It returns an isomorphism with `i.hom† = i.inv`. Agrees.
- `decomposition` gives a finite family of simple objects and maps into the given object, with `u i ≫ (u j)†` the identity on the diagonal and zero off it, and `∑ i, (u i)† ≫ u i` the identity of the given object. Agrees.
- `biproduct` gives the same three equations for inclusions of any given finite family into a new object. Agrees.

Lean's `≫` puts the first morphism on the left, so the two orders give the summand identities and the identity on the sum, respectively. The empty family has the zero object for its sum, whose identity is zero. A zero summand also has zero identity and zero inclusion. In a decomposition of a zero object, a nonempty family would give a simple object with zero identity, so the family is empty.

The polar argument uses both clauses of `DaggerPositive` and finite-dimensional hom spaces to turn injectivity of right composition by the endomorphism factor into surjectivity. Those properties come from the given unitary fusion category. Finite biproducts and the algebraic decomposition come from `IsSemisimpleCategory`.

## Refactored

Applied the public-section convention and clarified the cancellation hypothesis of the polar-decomposition helper.

## Left as is, with the reason

The stronger isomorphism helper works for arbitrary objects and is used by the decomposition proof. The named output retains both simplicity hypotheses, as required by the interface. The polar route proves the same equations as the accepted argument.
