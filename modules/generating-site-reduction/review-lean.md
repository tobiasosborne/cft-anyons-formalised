# Lean review of generating-site-reduction
Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol. 2026-12-17. Branch `t3/formalize-generating-site-reduction`, commit 960af68.
Verdict: PASS

## Semantics
Each interface type, typed out verbatim, is proved by the corresponding theorem.

- `support_only`: the support of `F(n)` is the union of the supports of the central simples with `n σ > 0`. Agrees.
  That it depends only on this set is read off from the right side and is not a separate statement.
- `existence`: if every label lies under a central simple, `n ≡ 1` is admissible and has full support. Agrees.
- `indicator`: the criterion for the indicator of any `S`, also the empty one, and its cost for every ring
  homomorphism `d : R →+* ℝ`, with no positivity. Agrees.
- `reduction`: an admissible site of least cost is the indicator of some `S` that contains the central unit. Agrees.
- `minimum`: if a site is admissible, some admissible indicator costs at most as much as every admissible site.
  Agrees. A scratch file derives the second sentence of the prose: the cost of `S` is the least element of the
  set of costs, and the least sum over the sets that contain the central unit and generate.
- `lower_bound`: the non-unit part of the support generates, and `1 + ∑ d_a ≤ d(F(n))`. Agrees.
- `weight_bound`: a generating set of non-unit labels of least weight exists, and one plus its weight bounds every
  admissible cost. It needs no admissible site. Agrees.

Definitions: `LiftData`, `under` and `Admissible` say what the entries `lift-data`, `lift-data-under` and
`admissible-site` say. The three adapted `lean_form` fields keep the meaning: `κ` lives in its own universe, the
first universe parameter of `LiftData`, and the product `n σ * m σ a` is taken in `ℕ` and acts by the `ℕ`-action.
The scratch file proves `F(n) = ∑ n_σ F(σ)` with `F(σ) = ∑ m_σa b_a`. There is no subtraction in the statements.
The casts `ℕ → ℤ` and `ℕ → ℝ` occur only in the proofs.

Instances: the two instance projections apply only to the type `L.κ` of a given `L`. For lift data whose `κ` is the
label type, both are the given instances by `rfl`, so there is no diamond.

Examples, checked in the scratch file:
- One label (the ring `ℤ`): the empty set generates, a Frobenius–Perron dimension exists, and with the central unit
  as the only central simple the cost of `n` is `n` at that unit, so the bound `1 + 0` is attained.
- Half-E8 with only the central unit: no site is admissible, so the hypothesis of `minimum` is needed.
- One central simple for each label, over any fusion ring: `n ≡ 1` is admissible.
- The hypotheses of `reduction` hold for some site whenever `d` is a Frobenius–Perron dimension and a site is
  admissible. `IsFPDim` is a hypothesis everywhere, and its existence is not claimed.

The module imports only its declared definitions and Mathlib. It does not use `support-iteration`.

## Refactored
- The private lemmas on `under` are now its public API in `Defs/LiftData.lean`: `repr_under`, `under_single`,
  `under_eq_sum`, `isNonneg_under`, `mem_supp_under_single`. `under_single` is the second sentence of `lift-data-under`.
- `generates_univ` replaces two copies of one argument. `generates_erase_unit` is a term proof.
- The finite families are filters of `univ` instead of filters of a powerset.
- Shorter proofs of `supp_under`, `admissible_one`, `cost_under`, `admissible_indicator_iff` and `indicator_le`.
- Docstrings for the private lemmas and a list of the definitions in `LiftData.lean`.

## Left as is, with the reason
- `map_nsmul` and `nsmul_eq_mul` stay in two successive `simp only` calls. In one call `nsmul_eq_mul` rewrites first
  inside `d`, and the proof gets stuck.
- `supp_under` and `cost_under` are not `simp` lemmas. The right side contains the left side for `Pi.single σ 1`, so
  they would loop.
- `generates_univ` and `generates_erase_unit` are private. They belong in `Defs/FusionRing.lean` when a second module
  needs them.
