# Lean review of lift-forms
Reviewer: Claude Opus 5.5 (high). Prover: GPT-6.2 Sol (high). 2026-12-17. Branch `t3/formalize-local-mode-lifts`, commit 5d2131d.
Verdict: PASS

## Semantics
Each interface type was typed out in a scratch file and proved by the corresponding theorem.

- `norm`: `‖lift i ξ‖ → ‖ξ‖` along `l`, for any filter. Agrees.
- `adjoint_lift`: `‖Λ i η - lift i η‖ → 0`, where `Λ i` is the comparison map, the adjoint of `J i`. Agrees.
- `inner`: if `J i (A i (lift i ξ)) → A₀ ξ` for all `ξ` in the domain, then `⟪lift i η, A i (lift i ξ)⟫ → ⟪η, A₀ ξ⟫`.
  Agrees. `A₀` maps the domain into the limit space, and completeness is not assumed.
- `adjoint`: for a nontrivial filter and complete stages, `⟪A₁ η, ξ⟫ = ⟪η, A₀ ξ⟫`. Agrees. `[l.NeBot]` is there, as the
  remark in `lamport.tex` requires.
- `product`: `⟪lift i η, (A i * B i) (lift i ξ)⟫ → ⟪A₁ η, B₀ ξ⟫`, for any filter. Agrees. The product is composition:
  the form with `A i (B i (lift i ξ))` written out is proved by the same term.

Parentheses and coercions: `(A i)† (x)` in the interface does not parse, because the argument of a postfix operator
cannot follow it directly. `((A i)†) (x)` is the adjoint of `A i` applied to `x`. This was checked by stating both
outputs with `ContinuousLinearMap.adjoint (A i) (x)` and no notation. The coercions `(η : 𝓗)` and `(ξ : 𝓗)` are the
inclusion of the domain. The meaning is that of the interface.

The notation in the statements (`†`, `⟪·, ·⟫_ℂ`, `𝓝`) is Mathlib's. There is no local instance.

## Refactored
Nothing.

## Left as is, with the reason
- `tendsto_inner_of_tendsto_J` (step 1.4) stays private, since the outputs cover its uses so far.

## Proposed wording of the interface
The present types of two outputs do not parse. The binders stay as they are, with these changes.

- `adjoint`: `(hA' : ∀ ξ : Λ.dom, Tendsto (fun i ↦ S.J i (((A i)†) (Λ.lift i ξ))) l (𝓝 (A₁ ξ)))` and the conclusion
  `⟪A₁ η, (ξ : 𝓗)⟫_ℂ = ⟪(η : 𝓗), A₀ ξ⟫_ℂ`.
- `product`: `(hA' : ∀ η : Λ.dom, Tendsto (fun i ↦ S.J i (((A i)†) (Λ.lift i η))) l (𝓝 (A₁ η)))`.
