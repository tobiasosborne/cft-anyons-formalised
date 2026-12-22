# Review 1 of split-arc-algebras

Reviewer: GPT-6.2 Sol (high). Prover: Claude Opus 5.6 (orchestrator). Date: 2026-12-22.

Verdict: ACCEPT

## Findings

1. **nit**, steps ⟨1⟩2–⟨1⟩5. Rename the containing arc in ⟨1⟩2, since `J₀` also denotes the first dyadic subarc in the family `(Jₙ)ₙ∈ℕ`.

## Checked

- In ⟨1⟩1, for `y = c′x ≠ 0`, one has `θ_(u,y)c′θ_(x,v) = ‖y‖²θ_(u,v)`. Thus if `c′ ⊗ 1` annihilates the commuting operator `d′`, so does every rank-one projection on the first factor tensored with the identity. Orthogonality to all elementary tensors forces `d′ = 0`.
- In ⟨1⟩2–⟨1⟩5, the middle half of the lifted interval is compactly inside the original. The dyadic intervals are disjoint as open intervals, which suffices for locality. Each inner arc forces its interpolating type I factor to be non-scalar. The spatial form then supplies a proper nonzero projection `pₙ`. Both `pₙ` and `1 − pₙ` are nonzero elements of `Fₙ`, and the nonzero induction product `rₙ` commutes with the whole of `Fₙ`. Step ⟨1⟩1 gives both `rₙpₙ ≠ 0` and `rₙ₊₁ ≠ 0`. The projections `rₙpₙ` lie in `F` by isotony and are pairwise orthogonal because the product for indices `m < n` contains `pₘ(1 − pₘ)`.
- In ⟨1⟩6–⟨1⟩8, these projections are linearly independent, so the first factor of the spatial decomposition is infinite-dimensional. It is separable by its isometric embedding into `H` using a unit vector in the second factor. Reindexing its basis by pairs gives orthogonal ranges with dense sum. The finite-set range projections are contractions, so the strong convergence on elementary tensors extends to the Hilbert tensor product and survives unitary conjugation. This gives the unconditional `HasSum` in the output.
- In ⟨1⟩9–⟨1⟩10 and QED, an arc of length at most the initial scalar arc length fits in a rotated copy. Each bisection applies strong additivity at an actual interior point, including if that point is infinity in the real chart. Each child has at most half the parent length. Since the initial length is positive, finitely many bisections suffice for any proper arc. The scalar algebra is its own bicommutant.
- The inclusion order in the split proof agrees with `compactly-inside` and with the text and `lean_form` of `split-property`. The two forms of `type-i-factor` state spatial unitary equivalence to `B(K₁) ⊗ 1`, which agrees with Blackadar III.1.5.3 for nonzero `H`. The documented zero-space convention is excluded by the unit vacuum. [Definitions](/home/tobiasosborne/Projects/cft-anyons-formalised/db/definitions/vacuum-scaling-limit.toml:180) · [Blackadar](/home/tobiasosborne/Projects/cft-anyons-formalised/refs/blackadar/Cycr.pdf)
- Both typed outputs match their statements. Unitality and complex linearity give scalar membership automatically. Separability is used for the countable basis in this argument. Rotation covariance and strong additivity are used for scalar propagation. On the trivial net the non-scalar premise fails, as required. The module has no separate prose proof.
