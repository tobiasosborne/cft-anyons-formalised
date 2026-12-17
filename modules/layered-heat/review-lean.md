# Lean review of layered-heat

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.5. Date: 2026-12-17.
Branch `t3/lean-product-heat-proofs`, reviewed at commit `d5032d3`.

Verdict: PASS

## Semantics

- `layers` agrees. The colouring assigns one of `2 * k - 1` colours to each site and forces distinct sites of one colour to have disjoint arcs. The two images of the offsets from `1` through `k - 1` bound the number of neighbours even when residues coincide. This justifies dropping `2 * k < M`, as documented. It covers the one-site ring, and `k ≥ 1` gives a positive number of colours.
- `factorisation` agrees. Each supplied list enumerates exactly one fibre of the colouring without repetition, so the layers partition the sites. The outer product is in increasing `Fin p` order and each inner product follows its supplied list. Pairwise commutation lets the inner product collapse to the exponential of the layer sum, after which the declared Lie product theorem gives convergence in norm to the exponential of the full sum. When `k = 0` the arcs are empty and the commutation hypothesis covers all sites. With `p = 0` a colouring is impossible because the ring contains `0`. At `q = 0` the whole power is the unit.

`cyclicArc` matches the database's `lean_form` and statement. The image of `Finset.range k`
takes natural offsets modulo `M`. It is empty at `k = 0` and fills the ring for `k ≥ M),
since every residue has a representative in `Finset.range M`. Repeated residues are counted once.

Compiled both exact TOML types in `scratch/InterfaceReview.lean` with
`lean/scripts/lake.sh env lean`. The proof terms were

- `fun hk _ ↦ CftAnyons.exists_layers_cyclicArc M k hk`
- `CftAnyons.tendsto_layered_exp_pow c`

## Refactored

The module docstring now gives the colouring result for `k ≥ 1` on any nonempty ring.
The list exponential proof now uses Mathlib's `Commute.list_sum_right`, replacing a nested
induction.

## Left as is, with the reason

- Searched pinned Mathlib v4.36.0 for ordered list exponentials and finite graph colourings by
  degree. Mathlib has scalar `exp_list_sum` lemmas for `ℝ` and `ℂ`, and
  `NormedSpace.exp_sum_of_commute` for finsets. The ordered list lemma works in a potentially
  noncommutative complete normed algebra over `ℚ` and belongs in `NormedSpace`.
- The finite graph colouring lemma states the degree bound for any finite simple graph with
  decidable adjacency and belongs in `SimpleGraph`. The checked colouring and degree files
  have cardinality and special-graph bounds. Both project lemmas have docstrings, with the
  induction details local to their proofs.
- The rational normed-algebra instance is local to the layer subproof. The theorem statements
  use the instance-independent `NormedSpace.exp`. The arc offset lemma is file-private and
  imports are limited to the declared Lie product module, the arc definition and the two
  ForMathlib helpers.
