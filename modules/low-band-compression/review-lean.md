# Lean review of low-band-compression

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.5. 2026-12-17.
Branch `t3/formalize-spectral-carrier-results`, reviewed head `42064a9`.
Verdict: PASS

## Semantics

`isometry` — For the orthogonal spectral projection `Q` of `A + B` at `c` and `V = Q ∘L U ∘L CFC.rpow (U† ∘L Q ∘L U) (-(1 / 2))`, the Gram operator is a unit, `V† ∘L V = 1`, and `V ∘L V† = Q`. Agrees.

`close` — The operator norm of `V - U` is at most `4 * β / Γ`. Agrees.

`compression` — The operator norm on `K` of `V† ∘L (A + B) ∘L V - U† ∘L B ∘L U` is at most `8 * β ^ 2 / Γ`. Agrees.

`LowBand` supplies exactly the six operator and gap conditions, and the theorem arguments supply finite dimension and the two threshold inequalities. We have `Γ > 0` and `0 ≤ 2 * β / Γ < 1 / 2`. The reverse angle bound supplies the proximity hypothesis of the polar Gram bounds, giving positivity and invertibility for every occurrence of the negative half power. The equal rank statement and the norm estimates also apply when `K` is zero or `β = 0`.

## Refactored

Used Mathlib's completeness inference, ordinary `let` bindings for operators in the statements, and the project’s public-section convention.

## Left as is, with the reason

The compression estimate uses the exact operator identity from the Lamport proof. The two summands each have norm at most `4 * β ^ 2 / Γ`, with no dimension-dependent factor.
