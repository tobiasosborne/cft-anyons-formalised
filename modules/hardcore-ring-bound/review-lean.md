# Lean review of hardcore-ring-bound

Reviewer: Muse Wonder Full 1.0. Prover: GPT-6.2 Sol. Date: 2026-12-17.
Branch `t3/hardcore-ring-bound-hopping`, reviewed at commit `10bc5ee`.
Files: `lean/CftAnyons/Defs/HardcoreMove.lean`,
`lean/CftAnyons/Results/Carrier/HardcoreRingBound.lean`,
`lean/CftAnyons/ForMathlib/FinSquareSum.lean`.
Database: `db/definitions/clock.toml` (`hardcore-move`,
`hardcore-move-source`, `hardcore-move-target`).

Verdict: PASS

**Semantic difference: none found.** The one interface discrepancy is in the
proof, not the statement: the Lean proof uses `fock-dgamma.adjoint`
(`CftAnyons.Modes.adjoint_dGamma`, in `dGamma_laplacian_form`), an output of
the same upstream module and Lean file as the declared input
`fock-dgamma.hop`, where the Lamport proof (step ⟨1⟩4) applies
`fock-dgamma.hop` to the adjoint expansion instead. The interface does not
declare `adjoint` as an input. Per the orchestrator's decision the interface
stays as it is and the module docstring of `HardcoreRingBound.lean` now says
so; see Refactored. The checks below are in `lean/scratch/ReviewHardcore.lean`
(not part of the library), which also `#print axioms` the outputs: only
`propext`, `Classical.choice`, `Quot.sound`.

## Semantics

### The definitions against db: `hardcore-move`, `hardcore-move-source`, `hardcore-move-target`

`HardcoreMove n k` is an `abbrev` for the subtype of pairs
`p : Set.powersetCard (Fin n) k × Fin n` with `p.2 ∈ p.1.1 ∧ finRotate n p.2 ∉ p.1.1`.
Unfolded: a pair `(A, a)` with `A` a finset of card `k`, `a ∈ A` and the
successor `a⁺ = finRotate n a` not in `A` — in `A`, not in some other set.
By `val_finRotate` (`ForMathlib/FinRotate.lean`), `(finRotate n a).val = (a.val + 1) % n`,
so the move is upwards: `a⁺ = a + 1` for `a < n - 1` and `(n-1)⁺ = 0` (checked
by `decide`: `finRotate 3 2 = 0`, `finRotate 2 1 = 0`). `HardcoreMove.source m`
is `m.1.1`, i.e. `A` itself, and
`(HardcoreMove.target m).1 = insert (finRotate n a) (A.erase a)`, i.e.
`A^a = (A ∖ {a}) ∪ {a⁺}`; both are `rfl`, and the card proof inside `target`
gives card `k` again. So source and target are the database's, in the right
order. At `n = 1` there are no moves (`finRotate 1 a = a ∈ A` contradicts the
second condition), as the database's "n ≥ 1" allows. The `Fintype` instance
behind `∑ m : HardcoreMove n k` is Mathlib's subtype instance over the product
instance; a move is determined by its pair (the membership proof is
irrelevant), so every pair `(A, a)` is counted exactly once — "moves are
counted as pairs", word for word. Checked by `native_decide` in the scratch
file: `Fintype.card (HardcoreMove 2 1) = 2` with
`Finset.univ = {m01, m10}`, where `m01 : {0} → {1}` at site `0` and
`m10 : {1} → {0}` at site `1` (the wrapped move) — at `n = 2` two moves
connect `{0}` and `{1}`, one in each direction, as the database says. Also
`card (HardcoreMove 3 2) = 3`, `card (HardcoreMove 3 1) = 3`, and `0` moves
at `(3, 3)`, `(3, 0)` and `(2, 3)`.

### Output `bound`: `CftAnyons.Carrier.hardcore_ring_bound`

Interface, quoted (type): "`(n k : ℕ) (hn : 2 ≤ n) (ψ : Set.powersetCard (Fin n) k → ℂ) :
(4 * k * (k ^ 2 - 1) / (3 * n ^ 2) : ℝ) * ∑ A, ‖ψ A‖ ^ 2 ≤ 2 * k * ∑ A, ‖ψ A‖ ^ 2 -
2 * ∑ m : HardcoreMove n k, (conj (ψ m.target) * ψ m.source).re`"; statement:
`2k∑_A|ψ_A|² - 2 Re ∑_(A,a) conj(ψ_{A^a}) ψ_A ≥ 4k(k²-1)/(3n²) ∑_A|ψ_A|²`.

Lean, unfolded: the registered statement prints (`#check @`) as
`4 * ↑k * (↑k ^ 2 - 1) / (3 * ↑n ^ 2) * ∑ A, ‖ψ A‖ ^ 2 ≤ 2 * ↑k * ∑ A, ‖ψ A‖ ^ 2 -
2 * ∑ m, ((starRingEnd ℂ) (ψ m.target) * ψ m.source).re`, with `source` and
`target` as above, `‖z‖` the modulus on `ℂ`, and the sums over
`Finset.univ` of the configurations and of the moves.

Agreement. This is the interface type verbatim, so neither direction is
stronger or weaker once the definitions above are agreed. The points where a
silent difference could hide: (i) *casts* — the elaborated constant is
`4 * ↑k * (↑k ^ 2 - 1) / (3 * ↑n ^ 2)` over `ℝ`: `k` and `n` are cast first,
the subtraction and division are real, so there is no natural truncation at
`k = 0` (where the factor `↑k` makes it `0` anyway) and no division by zero
(`3n² ≠ 0` for `n ≥ 2`); likewise `2 * ↑k`. (ii) *Conjugation and order* —
`conj (ψ m.target) * ψ m.source` is `conj(ψ_{A^a}) ψ_A`, conjugate on the
target factor, source second. (iii) *Quantifiers* — `n k hn ψ` are explicit
in interface order; no hypothesis constrains `k` against `n`. Edge cases,
read off the unfolded statement: `k = 0` gives `0 ≤ 0` (constant and `2k`
vanish, no moves); `k = 1` has constant `4·1·0/(3n²) = 0` and the form
`∑_a |ψ_{a⁺} - ψ_a|²`, at `n = 2` twice `|ψ_1 - ψ_0|²` since both moves
occur; `k = n` has no moves and reads `(4n/3)(1 - 1/n²)|ψ|² ≤ 2n|ψ|²`;
`k > n` has no configurations, `0 ≤ 0`. Hand-checked from the database
definition (Python, independent of the Lean definitions, whose move sets the
scratch file enumerates and finds identical): at `n = 2, k = 1`,
`ψ = (1 + 2i, 3 - i)` gives form `26 = 2|ψ_1 - ψ_0|²` against bound `0`; at
`n = 3, k = 2` the moves are the cycle `{0,1}→{0,2}→{1,2}→{0,1}` (sites
`1, 0, 2`, the last the wrapped move `2⁺ = 0`), the constant is `24/27 = 8/9`,
`ψ ≡ 1` gives form `6 ≥ 8/3` and a basis vector gives `4 ≥ 8/9`.

The `ForMathlib` lemma used, `Fin.sum_sq_lower_bound`, states for
`f : Fin k → ℝ` with `(j:ℝ) - i ≤ f j - f i` for `i ≤ j` that
`↑k * (↑k ^ 2 - 1) / 12 ≤ ∑ i, f i ^ 2` — again real casts, `0` at `k = 0` —
which is Lamport step ⟨1⟩9, applied to the labels in `sum_energy_ge`. It is a
general fact in the `Fin` namespace, not an output.

File-local notation and private names: none of the four files declares a
`notation`; the statements use only Mathlib scoped notations (`∑`, `conj`,
`⟪·, ·⟫_ℂ`), and the `#check` forms above contain no private definition
(`seam`, `weight`, `label`, `energy`, …). The private `seam` and `label` use
the natural `k - 1` and `(k - 1) % 2`; at `k = 0` that is `0`, not the
mathematical parity of `-1`, but `exp_label` proves the phase equals `seam k`
for every `k`, so the choice is internally consistent and invisible in the
output. (The Lamport proof treats `k = 0, 1, n, > n` separately; the Lean
spectral argument covers them uniformly because the wedge basis and the sums
degenerate correctly. This changes the proof, not the statement.)

## Refactored

- `HardcoreRingBound.lean`, module docstring: added the decided sentence
  recording that the Lean proof takes the reverse hop from
  `fock-dgamma.adjoint`, whereas the Lamport proof applies `fock-dgamma.hop`
  to the adjoint expansion. Nothing else.

## Left as is, with the reason

- No instance diamonds: `HardcoreMove` is an `abbrev` for a subtype and
  inherits Mathlib's instances once; `Defs/HardcoreMove.lean` declares no
  instance, and neither do the other files.
- The nine `change`s in `HardcoreRingBound.lean` are inside private proofs and
  unfold `WithLp`/basis-fun coercions and `Fin` order to their definitional
  forms; replacing them means new API lemmas in files outside this review.
  Left, per "do not polish proofs that build".
- `public import Mathlib.Analysis.InnerProductSpace.PiL2` is used only inside
  the proof (`EuclideanSpace`, `WithLp`); demoting it is import polish with
  downstream risk and no semantic content. Left.
- `Fin.sum_sq_lower_bound`'s docstring writes "(k)" with parentheses; a nit,
  left.
