# Review 1 of int-newton

Reviewer: GPT-6.2 Sol (high). Prover: Claude Opus 5.5.
Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **Minor**, opening statement and step ⟨1⟩3. Register the integer binomial coefficient and cite the entry in both proofs. For a direct justification of integrality at negative arguments, write \(x=-u\), \(u>0\), and factor \((-1)^j\) out of the numerator to obtain \((-1)^j\binom{u+j-1}{j}\).
2. **Minor**, interface `iff_poly` and `cubic_roots`. Write `∑ p : Fin n, ((m : K) ^ (p : ℕ)) • a p` so Lean quantifies over `Fin n`. The bare sum binder is inferred as `ℕ` from the exponent annotation. Rename `h₋` to `hneg` because the subscript minus is rejected in that identifier.
3. **Nit**, interface difference notation. Parenthesise the operator as `(Δ_[1]) ^[n]` with `open scoped fwdDiff` and `open Function`. With the umbrella Mathlib import the adjacent `]^` was tokenised together and failed to parse.

## Proposed database entries

- Integer binomial coefficient \(\binom{x}{j}\) for \(x\in\mathbb Z\) and \(j\in\mathbb N\), corresponding to `Ring.choose x j`. Its factorial identity identifies it with the falling product divided by \(j!\), including the empty product. The Mathlib locators are `Ring.descPochhammer_eq_factorial_smul_choose` in `Mathlib/RingTheory/Binomial.lean` and `Polynomial.descPochhammer_eval_eq_prod_range` in `Mathlib/RingTheory/Polynomial/Pochhammer.lean`.

## Checked

- Compared all three outputs with the use of cubics in R1 §3, Steps 2–3, and the linked source review at `213a115`. Re-derived the Pascal identity and Newton induction. Subtracting the proposed Newton sum leaves a function with zero first difference and value zero at the base point, so stepping in either direction gives zero. This uses only the integer action on an additive commutative group. Checked orders zero through four by exact arithmetic modulo 2, 6 and 11, with the argument on both sides of the base point.
- Checked the use of `fwdDiff_iter_pow_eq_zero_of_lt` at `R = ℤ` against its Mathlib declaration. Additivity transports the result to the module. In the converse, every factorial is invertible in the field and the finite triangular sum supplies the indicated `Fin n` coefficients. Both directions include the empty family at \(n=0\).
- Recomputed the three initial differences at \(-1\), the factor \(6\binom{m+1}{3}=m^3-m\), and the cancellation for the fourth root. The root-output hypothesis `[NoZeroSMulDivisors ℤ M]` expresses the torsion-freeness used for cancellation. Its universal implication in `r` is equivalent to the informal condition of one further root. All three propositions elaborate after the stated syntax and binder repairs.
