# Lean review of half-e8-ring

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.5. Date: 2026-12-17.
Branch: `t3/implement-fusion-ring-half-e8`. Reviewed commit: `5a7d4d9`.

Verdict: PASS

## Semantics

- `axioms` — `HalfE8.table` gives the unit and self-duality of every label, all the registered multiplicities by symmetry, and commutativity on the carrier. Its carrier and basis supply associativity, the unit laws, freeness, and the fusion axioms. Agrees.
- `relations` — The three equalities are for the basis elements at `t`, `x` and `y`, with the ring unit on the right where required. Agrees.
- `fpdim` — A unital ring homomorphism to `ℝ` is strictly positive on all four basis elements and has the stated values at `x`, `y` and `t`. Its value at the unit basis element is one by `map_one`. Agrees.
- `site` — The square of the four-label sum is unconditional. The given values of a unital real character imply the stated site dimension and the sum of the four squared dimensions. Agrees.
- `nonintegral` — A unital real character with the stated values at `x` and `t` takes neither value in the image of `ℤ → ℝ`. Agrees.

### Base definitions

- `fusion-ring` — The supplied `Ring` can be noncommutative. The integral basis gives unique coordinates, its unit vector is the ring unit, and the three coefficient laws are the registered ones in the stated argument order. I checked in Lean that the basis rules force `1 ≠ 0`, that the dual fixes the unit, and that its linear extension is involutive and reverses multiplication. In particular the distinguished unit label rules out an empty label set, and the basis rules out the zero ring.
- `fusion-coefficient` and `fusion-dual-map` — Applying `Int.toNat` recovers the full coefficient because `repr_nonneg` guarantees its sign. The linear extension sends each basis element to the basis element with the dual label.
- `fp-dimension` — The input is a unital real character and the predicate requires strict positivity on every label.
- `nonnegative-element`, `full-support` and `fusion-support` — These use integer coordinates with thresholds zero, one, and nonzero respectively. The support includes negative coordinates when present.
- `fusion-subset` and `generating-set` — A finite label subset contains the unit and is closed under duality and the full support of products. Generation quantifies over every such superset. Finsets represent all subsets of the finite label set.
- `fusion-table`, `fusion-table-ring` and `fusion-table-fusion-ring` — The natural-valued table encodes the left unit, associativity, dual involution, unit coefficient, and reversal of dual products. The right unit follows. The wrapped coefficient functions are the free abelian group on the finite labels, with the bilinear table product and the unit delta function. The coordinate equivalence gives the delta basis and `N_toFusionRing` recovers the input table.
- `half-e8-labels`, `half-e8-fusion-table` and `half-e8-fusion-ring` — There are four distinct labels and the enumeration is exhaustive. The unit row and column, all six products up to symmetry, and identity duality agree with the database.
- `FusionRing` has independent label and carrier universes. `FusionTable.Carrier` stays in the label universe, and `FusionRing.exists_ringHom` permits a target ring in a third universe.
- The trigonometric helper uses Mathlib's value of `cos (π / 5)`, the triple-angle identity, the golden-ratio quadratic, and positivity to select the stated root. Its conclusions give the quadratic used in `fpdim`.

## Refactored

- Made `FusionRing.repr_basis_mul_basis` an explicit rewrite. With its original simp attribute, `simp [FusionRing.cast_N]` rewrote back and forth and exceeded the recursion limit. The resulting simp rules still reduce concrete table coordinates and multiplicities.
- Added definitional-equality checks for the direct `Ring` paths to natural and integer scalar multiplication. These agree with the declared scalar actions, as do the existing paths through `AddCommGroup` and the canonical `ℕ` and `ℤ` modules.
- Used the coefficient equalities directly in the basis-product proof and extracted the commutativity proof by pattern matching on `table`.

## Left as is, with the reason

- The carrier wrapper gives the table its own multiplication and keeps the pointwise function ring out of instance search.
- The site statement retains the specified value of `d x` from the interface. Additivity and the hypotheses on `d y` and `d t` suffice for its two dimension formulas.
- The general fusion ring and the concrete table use their registered declarations and all outputs retain their types.

## Checks

I ran `#print axioms` separately on all five outputs. Each uses only `propext`, `Classical.choice` and `Quot.sound`.

`lean/scripts/check.sh` passed. The separate database check reports three stale generated files: `dag.md`, `tex/macros.tex` and `tex/all.tex`.
