# Lean review of polar-isometry

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.5. 2026-12-17.
Branch `t3/formalize-spectral-carrier-results`, reviewed head `42064a9`.
Verdict: PASS

## Semantics

`lower` — The Gram operator `X = U† ∘L Q ∘L U` lies between `(1 - ε ^ 2) • 1` and `1` in Loewner order and is a unit. Agrees.

`isometry` — For `V = Q ∘L U ∘L CFC.rpow X (-(1 / 2))`, `V† ∘L V = 1`. The proof uses positivity and the unit proof in the CFC power law. Agrees.

`range` — `Q ∘L V = V`, which implies the range inclusion. The Lean theorem follows from idempotence for every right factor, so its projection hypothesis alone suffices and the interface follows directly. With the interface hypotheses the power has its intended meaning. The stronger Lean statement also covers singular bases, for example `U = 1` and `Q = 0` on `ℂ`.

`onto` — Equal complex dimensions of `ran Q` and `K` give `V ∘L V† = Q`. Agrees.

`close` — The operator norm of `V - U` is at most `ε + ε ^ 2 / (1 - ε ^ 2)`, which is at most `2 * ε`. Agrees.

In the setting of every interface output, the Gram form is nonnegative and its lower bound has `1 - ε ^ 2 ≥ 3/4`. Its spectrum lies in `[1 - ε ^ 2, 1]`, so the negative half power is continuous on the spectrum and is the inverse square root. If `K` has dimension zero, its endomorphism algebra is subsingleton and the unique element is the identity and a unit. The spectrum is empty, the CFC value is the unique endomorphism, and `V` and `U` are zero. The rank hypothesis for `onto` then also forces `Q = 0`. Lean checked the unit and isometry outputs at `K = EuclideanSpace ℂ (Fin 0)` and the singular range example on `ℂ`.

## Refactored

Used Mathlib's completeness inference and the operator norm bound for a star projection. Documented the scope of the range identity and applied the project’s public-section convention.

## Left as is, with the reason

The stronger range theorem is valid independently of inversion. The database parenthetical saying every statement about the definition assumes invertibility describes the interface setting. It would need qualification if read as a claim about all Lean statements.
