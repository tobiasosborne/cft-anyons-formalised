# Lean review of trace-norm

Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol. 2026-12-17.
Branch `t3/formalize-heat-results`, reviewed head `21ac2b0`.
Verdict: PASS

## Semantics

Definition `traceNorm X` — The real part of the trace of `CFC.abs X`, where `CFC.abs X = CFC.sqrt (star X * X)`. No junk value enters. `star X * X ≥ 0` in the Loewner order, `CFC.abs_nonneg` and `CFC.abs_mul_abs` give `R ≥ 0` and `R * R = star X * X`, and Lean checked that every `R` with these two properties has trace `traceNorm X`. That identity holds in `ℂ`, so taking the real part loses nothing.

`dual` — `‖Tr (Y * X)‖ ≤ traceNorm X` for every `Y` with `‖Y‖ ≤ 1`, and some such `Y` has `Tr (Y * X) = traceNorm X` in `ℂ`. `Y * X` is `Y ∘L X`. Lean derived from this theorem that `traceNorm X` is the greatest element of the set of all `‖Tr (Y ∘L X)‖`. Agrees.

`norm` — One theorem contains zero, the triangle inequality, homogeneity for complex scalars, invariance under `star`, `‖X‖ ≤ traceNorm X`, nonnegativity, and `traceNorm X = 0 ↔ X = 0`. Agrees.

`ideal` — `traceNorm (A ∘L X ∘L B) ≤ ‖A‖ * traceNorm X * ‖B‖` for `A : K → H`, `X : K → K`, `B : H → K` with different spaces allowed. Agrees.

`pos` — For `0 ≤ X` in the Loewner order, `(traceNorm X : ℂ) = Tr X`. Agrees.

For `H = 0` all sums are empty and both sides are `0`.

## Refactored

Removed the local completeness instance, which was repeated in four files. Mathlib infers completeness once the two finite-dimensionality files are imported in `Defs/TraceNorm.lean`.

## Left as is, with the reason

The steps written with `change` only pass between `*` and `∘L`, which are equal by definition.
