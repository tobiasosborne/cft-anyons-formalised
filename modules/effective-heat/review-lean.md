# Lean review of effective-heat

Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol. 2026-12-17.
Branch `t3/formalize-heat-results`, reviewed head `21ac2b0`.
Verdict: PASS

## Semantics

`heat_bound` — Hypotheses and constants are those of the interface. The bound parses as `(dim H - dim K) * Real.exp (-t * lam) + (t * ε * Real.exp (t * (κ / 2 + ε)) + 2 * η * Real.exp (t * κ / 2)) * (Tr (exp (-(t / 2) • K₀))).re`. Both dimensions are cast to `ℝ` before the subtraction. `lam`, `ε`, `κ`, `η` are arbitrary reals. No sign hypothesis was added, and none of the interface was dropped. The lower bound by `lam` is assumed only on the orthogonal complement of the range of `W`. Lean derived the interface form with complex scalars from the theorem. Agrees.

For `K = 0` Lean checked that the theorem gives `traceNorm (exp (-t • T)) ≤ dim H * Real.exp (-t * lam)`. If `W` is onto, the condition on `lam` is empty and the first term is `0`.

`evolution_bound` — `‖exp ((-t * I) • T) ∘L D - D ∘L exp ((-t * I) • K₀)‖ ≤ 2 * η + |t| * ε` for every real `t`, without `lam` and `κ`. The hypothesis `‖D‖ ≤ 1` of the interface is not needed and was removed, so Lean proves slightly more. Agrees.

`heat_limit` — The spaces, operators and `lam n` depend on `n`, and `κ` is one real for all `n`. The trace hypothesis is `∀ s > 0, ∃ C, ∀ n`, so the bound may depend on `s` but not on `n`. An upper bound suffices because heat traces are nonnegative. The errors `‖W† T W - K₀‖` and `‖D - W‖` tend to `0`, and `dim (H n) * Real.exp (-t * lam n)` tends to `0` for every `t > 0`. The conclusion is convergence to `0` of the trace norm along `atTop` in `ℕ`, for every `t > 0` separately. Nothing uniform in `t` is claimed in either version. Agrees.

## Refactored

Removed the unused contraction hypothesis of `norm_evolution_sub_le` and the local completeness instance. Moved the dimension bound and the half-time bound of a heat trace into lemmas in `ExpPerturbation.lean`, which shortens the two long proofs by 27 lines.

## Left as is, with the reason

`traceNorm_heat_sub_le` remains about fifty lines, because the four error terms share all their local data.
