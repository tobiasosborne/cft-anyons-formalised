# Lean review of lie-product

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.5. Date: 2026-12-17.
Branch `t3/lean-product-heat-proofs`, reviewed at commit `d5032d3`.

Verdict: PASS

## Semantics

- `tendsto` agrees. In a complete complex normed algebra, the natural powers of the ordered product of the scaled exponentials converge in norm to the exponential of the sum. `List.ofFn` follows increasing `Fin p` order and its product preserves that order. The coefficient is the inverse of the complex cast of `q`. Here `exp` is `NormedSpace.exp`, which is the factorial series by `NormedSpace.exp_eq_tsum`.
- At `q = 0` the zeroth power gives the unit and the limit uses an eventual positive tail. At `p = 0` the empty product and the exponential of the empty sum both give the unit. This also covers the zero algebra, since the proof bounds the degree-zero term by `max 1 ‖(1 : A)‖` and uses `norm_pow_le'` only for positive degrees.

Compiled the exact TOML type in `scratch/InterfaceReview.lean` with
`lean/scripts/lake.sh env lean`. The proof term was
`CftAnyons.tendsto_listProd_exp_pow X`.

## Refactored

Removed redundant public imports of Complex Basic from `LieProduct.lean` and RCLike Basic from
`TendstoPowExp.lean`. Both are reexported by Normed Algebra Exponential.

## Left as is, with the reason

- Searched pinned Mathlib v4.36.0 for Lie product formulas and power-to-exponential limits. The
  `tendsto_one_add_pow_exp_of_tendsto` lemmas in Complex LogBounds cover real and complex scalars.
  The project lemma also covers noncommutative complete normed algebras. Its `NormedSpace`
  namespace, `RCLike` scalars and docstring suit its use. It reuses `isEquivalent_choose` and
  `tendsto_tsum_of_dominated_convergence`.
- The derivative lemma and the three power-limit implementation lemmas are file-private. Imports
  are limited to ForMathlib and specific Mathlib modules for the exponential, differentiation and
  binomial estimates.
