# Lean review of clock-gap

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.5. Date: 2026-12-17.
Branch: `t3/formalize-clock-gap-lean`. Reviewed head: `25695f9`.

Verdict: PASS

## Semantics

- **kernel** agrees. The form vanishes exactly when `f` belongs to every `X k`, `j g = δ • i f`, all ordinary entries equal `δ • i f`, and all branch entries equal `δ • f` in `F`.
- **norm** agrees. At a zero, each entry other than `f` has norm `δ * ‖f‖`, including `g` by the isometry `j`. The sum of squared norms counts `n + m + 1` such entries.
- **gap** agrees. For each tuple it supplies a zero of the same form in the same entry spaces and bounds the sum of squared coordinate differences with coefficient `δ²σ² / (8(1 + σ)²(n + m + 1)²)`. Both lengths are cast to `ℝ` before addition.
- **complement** agrees. The hypothesis ranges over every zero and places its coordinates in the conjugate-linear slots and the current coordinates in the linear slots. The branch inner products are in `F` and the norms are the inherited submodule norms. The conclusion uses the same coefficient times the sum of squared norms of the current coordinates.
- **comparison** agrees. `T.adjoint ∘ₗ T` is self-adjoint, so all its complex eigenvalues come from real eigenvalues. The hypothesis bounds each nonzero eigenvalue by `σ²` from below. The witness belongs to `T.ker`. In `comparison_sub`, `WithLp 2 (F × G)` gives exactly the sum of the two squared norms. The kernel equation gives `i f' = j g'`, and the pointwise formula for `T` makes the right side the squared residual in `gap`. The lemma applies directly under the quantifiers in that hypothesis.

The definition of `clockForm` matches the database. On the main path, `Fin.snoc` gives the right-hand endpoints, ending in `j g`, and `Fin.cons` gives the left-hand endpoints, starting at `δ • i f`. There are `n + 1` edges. The branch uses `k.castSucc` to select the predecessor of `w k` in `Fin.cons (δ • f) w`, for `m` edges. The expansion lemmas keep both insertion squares when `n = 1` and the branch sum is empty when `m = 0`.

For both gap outputs, write `D = ⨅ k, X k`. With a nonempty antitone family, `D ≤ X (Fin.last _)` by the infimum property, and `X (Fin.last _) ≤ D` because the last subspace lies in every subspace. The empty infimum is `⊤`. Membership in the range of `j` is existence of a preimage, so `hD` says exactly that projection onto `D` preserves `{f | i f ∈ ran j}`. In the empty branch case projection onto `⊤` is the identity. For a nonempty branch, take `F = M = ℂ²`, `i = id`, and `j` the first-coordinate inclusion. Taking `D = ran j` satisfies compatibility on a nonzero subspace. Taking `D = span((1,t))` for small real `t ≠ 0` fails compatibility, as in the Lamport review. With `n = m = δ = σ = 1`, the insertion comparison holds by choosing `f' = j g` and `g' = g`. The tuple `(e₁, e₁, 1, (1,t))` has form value `t²`, and its squared distance to the unique zero is `4 + t²`. At `t = 1/10` this violates the bound with coefficient `1/288` when compatibility is omitted.

Separate Lean checks elaborated the two one-site expansions, the descriptions of the empty and nonempty intersections, the range formulation of compatibility, a finite-dimensional application of the gap theorem, and the insertion hypothesis obtained from `comparison_sub`.

## Refactored

- Renamed the Lean declarations for kernel, norm, gap and complement to describe their conclusions and avoid generic identifiers, especially the standard name `norm`. Updated the corresponding four `lean` locators.
- Made the real casts explicit in the norm and gap statements. Shared the main-path expansion proof between the two clock-form expansion lemmas and narrowed the imports of the definition file.

## Left as is, with the reason

- The weaker assumptions give the accepted statements directly. At `n = 0`, `clockForm` counts the single edge from `δ • i f` to `j g`. Kernel and norm use each branch entry separately and need neither the upper bound on `δ` nor nesting. The comparison depends on `σ²`, so it also applies without the sign condition on `σ`.
- Finite dimension of `F` gives finite dimension and completeness of `D` by instance inference. Mathlib then supplies `D.HasOrthogonalProjection`, so the gap and complement outputs apply directly under the finite-dimensional interface. The module declares no new instances.
- The output types use public symbols and Mathlib's standard scoped notation. The comparison proof uses the declared Mathlib eigenbasis input.
