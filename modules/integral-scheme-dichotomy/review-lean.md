# Lean review of integral-scheme-dichotomy

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.5. Date: 2026-12-17.
Branch: `t3/formalize-fusion-fpdim-results`. Reviewed commit: `1cbf291`.

Verdict: PASS

## Semantics

- `regular` uses each integer lift of the given basis values to form the stated regular element and sum of squares. It proves full support, the lower bound on that sum, multiplication by a basis element on the right, the square identity, and the power identity for every natural exponent at least one. Positive integer exponents in the interface prose correspond to these natural exponents. Agrees.
- `no_scheme` excludes every inhabited finite type set with the specified ordered word equations. `Finite T` subsumes the interface's `Fintype T`, with an independent universe for `T`. Positive integer multiplicities correspond to the positive naturals used by the theorem. Agrees.
- `iff` characterizes integrality by a scheme on `Fin (n + 1)`, which represents any nonempty finite type set after relabeling. At each `s ≥ 2`, `regular` and `exists_one_type_scheme` give the regular element with multiplicity `((∑ x, e x ^ 2) ^ (s - 1)).toNat`. Taking the word of `s` copies of the sole label gives precisely the required scheme. Agrees.

## Refactored

Cancel the positive factor in the maximal ratio contradiction using order lemmas. Clarify the role of the given dimension in the docstrings.

## Left as is, with the reason

The equations use ordered list products in the original ring. The exponent in `regular` is at least one, so natural subtraction implements the claimed exponent. The lower bound on the sum of squares makes conversion of the multiplicity to a natural exact. A rank-one integral dimension gives a scheme for arbitrary `s ≥ 2` in Lean. The exclusion theorem applies to an empty type in an independent universe, as checked in Lean with `PEmpty`. The direct result imports are the declared dimension modules, with reciprocity available through the uniqueness module.

## Checks

`lean/scripts/check.sh` passed, including the axiom check for every registered output.
