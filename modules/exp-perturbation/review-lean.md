# Lean review of exp-perturbation

Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol. 2026-12-17.
Branch `t3/formalize-heat-results`, reviewed head `21ac2b0`.
Verdict: PASS, after one repair of a named theorem (see `trace_mono`).

## Semantics

`trace_mono` — For self-adjoint `X, Y`, real `ε` and `s ≥ 0`, the real part of `Tr exp (-s • X)` is at most `Real.exp (s * ε)` times that of `Tr exp (-s • Y)`. At the reviewed head the named theorem `re_trace_exp_neg_le` had only the Loewner hypothesis. The case `‖X - Y‖ ≤ ε` was proved in a second theorem that the interface does not name. The named theorem now assumes `Y ≤ X + ε • 1 ∨ ‖X - Y‖ ≤ ε`, so it contains both claims. Agrees.

`heat` — With `-κ • 1 ≤ X`, `-κ • 1 ≤ Y`, `‖X - Y‖ ≤ ε` and `t ≥ 0`, the trace norm of the difference is at most `t * ε * Real.exp (t * (κ + ε) / 2) * (Tr (exp (-(t / 2) • Y))).re`. `κ` and `ε` are arbitrary reals, as in the interface. Agrees.

`unitary` — `‖exp ((-t * I) • X) - exp ((-t * I) • Y)‖ ≤ |t| * ‖X - Y‖` for every real `t`, in the operator norm. Agrees.

Heat traces are traces of positive operators, hence real, so the real part is the intended number.

Exponential: `NormedSpace.exp` takes no scalar field. It depends on the ring and the topology, here the operator norm topology, and returns the junk value `1` only for a ring without a `ℚ`-algebra structure. Lean checked that `exp T` is the sum of `(n!)⁻¹ • T ^ n` over `ℂ` and that the series is summable.

Scalars: the interface writes `-(t : ℂ) • X` and Lean writes `-t • X`, parsed as `(-t) • X`, with real scalars. Lean checked that the two are equal and derived the interface form of `trace_mono`, `heat` and `effective-heat.heat_bound`. The real scalar action on operators is found pointwise, through `NormedSpace.complexToReal` on the operator space, and through the real algebra. All three agree by `rfl` at instance transparency, so there is no diamond.

## Refactored

Merged the norm form into `re_trace_exp_neg_le`. Removed the local completeness instance. Added `traceNorm_exp_neg_smul_le_finrank` and `traceNorm_exp_neg_smul_le_half`, taken out of the long proofs in `EffectiveHeat.lean`.

## Left as is, with the reason

`traceNorm_heat_product_le` has two parallel cases of about fifteen lines. They use different factorisations, and splitting them would only repeat the hypotheses.
