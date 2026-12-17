# Lean review of fpdim-unique

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.5. Date: 2026-12-17.
Branch: `t3/formalize-fusion-fpdim-results`. Reviewed commit: `1cbf291`.

Verdict: PASS

## Semantics

- `nonneg_pos` takes a unital real character nonnegative on the basis and proves strict positivity on every label. Agrees.
- `unique` identifies two given strictly positive real characters as ring homomorphisms. Agrees.
- `dual` equates the given dimension on each dual label and the original label. Agrees.
- `ge_one` bounds every basis value of the given dimension below by one. Agrees.

## Refactored

Removed the unused equation from the choice of maximum ratio in the shared nonnegative matrix helper.

## Left as is, with the reason

Every result takes the requisite character or dimension as input. The integer example with basis `1` and the real cast satisfies the hypotheses in Lean. In the matrix argument a unit coordinate equal to one gives a nonzero eigenvector, and the helper uses nonnegative real entries and works over either real or complex eigenvectors via `RCLike`. The local Mathlib sources have no corresponding bound for nonnegative matrices without symmetry. The composition with duality uses commutativity only in the real target. The only imported result module is the declared duality module.

## Checks

`lean/scripts/check.sh` passed, including the axiom check for every registered output.
