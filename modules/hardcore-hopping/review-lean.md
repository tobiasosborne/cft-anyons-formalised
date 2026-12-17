# Lean review of hardcore-hopping

Reviewer: Muse Wonder Full 1.0. Prover: GPT-6.2 Sol. Date: 2026-12-17.
Branch `t3/hardcore-ring-bound-hopping`, reviewed at commit `10bc5ee`.
Files: `lean/CftAnyons/Results/Carrier/HardcoreHopping.lean`, with
`lean/CftAnyons/Defs/HardcoreMove.lean` as reviewed under
`hardcore-ring-bound` (same branch, same commit).
Database: `db/definitions/clock.toml` (`hardcore-move` and projections),
`contraction`.

Verdict: PASS

**Semantic difference: none found.** Checks are in
`lean/scratch/ReviewHardcore.lean` (not part of the library); both outputs
`#print axioms` to `propext`, `Classical.choice`, `Quot.sound` only. The
definitions `HardcoreMove`, `source` and `target` are unfolded and verified
in the companion review of `hardcore-ring-bound`: a move is a pair `(A, a)`
with `a ∈ A`, `a⁺ ∉ A`, counted once per pair, `source = A`,
`target = (A ∖ {a}) ∪ {a⁺}`, the wrapped move `(n-1)⁺ = 0` included. Both
outputs below are read with those unfoldings.

## Semantics

Both theorems share the binders of the `variable` line, which `#check @`
prints as: `∀ (n k : ℕ), 2 ≤ n → ∀ (F : Set.powersetCard (Fin n) k → Type u_1)
[∀ A, NormedAddCommGroup (F A)] [∀ A, InnerProductSpace ℂ (F A)]
(X : (m : HardcoreMove n k) → F m.source →L[ℂ] F m.target),
(∀ m, ‖X m‖ ≤ 1) → ∀ (v : ∀ A, F A), …`. This is the interface's data in the
interface's order, and it is all of it: the spaces `F A` are arbitrary
(`Type u_1`, any universe), with no `CompleteSpace`, no finite-dimension and
no non-triviality hypothesis anywhere; the contractions `X m` are one
independent continuous linear map per move with only `‖X m‖ ≤ 1` — db:
`contraction` — and no relation between different moves is assumed, in
particular no adjoint- or composition-compatibility, so multi-mark
holonomies are admitted exactly as the notes require. Since the binders and
hypotheses coincide, each output is neither stronger nor weaker than its
interface once its displayed formula agrees, which is checked next term by
term.

### Output `form_ge`: `CftAnyons.Carrier.hardcore_hopping_form_ge`

Interface: `2k∑_A‖v_A‖² - 2 Re ∑_(A,a) ⟪v_{A^a}, X_{A,a} v_A⟫ ≥ 4k(k²-1)/(3n²) ∑_A‖v_A‖²`,
with the constant typed as in `hardcore-ring-bound.bound`.

Lean, unfolded: `(4 * ↑k * (↑k ^ 2 - 1) / (3 * ↑n ^ 2)) * ∑ A, ‖v A‖ ^ 2 ≤
2 * ↑k * ∑ A, ‖v A‖ ^ 2 - 2 * ∑ m, RCLike.re ⟪v m.target, X m (v m.source)⟫_ℂ`.
The constant is the same elaborated real expression as in the scalar bound
(casts first, real subtraction and division; see the companion review). The
inner product is taken in `F m.target`, conjugate linear in the first slot
(db: `inner`), with `v m.target` in that slot and `X m (v m.source)`, the
moved source vector, in the second: `⟪v_{A^a}, X_{A,a} v_A⟫`, the interface's
slots. `RCLike.re` of a complex number is its real part. As a bridge check,
the scratch file instantiates `form_ge` at the constant family `F A = ℂ` with
`X m = 1` and recovers the scalar ring-bound statement verbatim
(`RCLike.inner_apply` writes the product as `ψ source * conj (ψ target)`, so
one `mul_comm` inside `.re` is the whole translation). Both directions
therefore agree: every instance of the informal claim is the Lean instance
with the same data, and conversely.

### Output `mark_count`: `CftAnyons.Carrier.hardcore_hopping_mark_count`

Interface: with `g(v) = 2k∑‖v_A‖² - 2 Re∑⟪v_{A^a}, X_{A,a}v_A⟫ - (k-1)/n² ∑‖v_A‖²`,
`g(v) ≥ 0`, and `g(v) ≥ 1/n² ∑‖v_A‖²` if `k ≠ 1`; the type writes the second
bound against "(the same)".

Lean, unfolded: a conjunction of
`0 ≤ 2 * ↑k * S - 2 * ∑ m, RCLike.re ⟪v m.target, X m (v m.source)⟫_ℂ - (↑k - 1) / ↑n ^ 2 * S`
and `k ≠ 1 → 1 / ↑n ^ 2 * S ≤ (the identical expression)`, where
`S = ∑ A, ‖v A‖ ^ 2`. "The same" is written out in full: the `#check` form
shows the hopping form with its chemical term repeated character for
character in the second conjunct, not a bare `2k∑ - 2Re∑` and not a reference
to some local abbreviation (there is none). The coefficient is
`((k : ℝ) - 1) / ↑n ^ 2`: real subtraction, so at `k = 0` it is `-1/n²`, not
the natural `0`. Read at the edges: `k = 0` has `2k = 0` and no moves, so
`g(v) = S/n²`, the first claim is `0 ≤ S/n²` and the second — `k = 0` is
included in `k ≠ 1` — is the equality `S/n² ≤ S/n²`, matching Lamport step
⟨1⟩4 ("at `k = 0`, `g(v) = S/n²`"); `k = 1` makes the chemical term `0` and
the second claim vacuous; `k > n` has `S = 0` and no moves, `0 ≤ 0` and
`0 ≤ 0`. The gap coefficient `1 / ↑n ^ 2` is real division with `n ≥ 2`, no
junk value. So the Lean conjunction is the interface's two claims, with the
same strength in both directions.

File-local notation and private names: the file declares no `notation` and
no private definition at all; the statements use only Mathlib scoped
notations (`∑`, `⟪·, ·⟫_ℂ`, `→L[ℂ]`) and name only `HardcoreMove`
(`.source`, `.target`), `Set.powersetCard` and `RCLike.re`.

## Refactored

Nothing in this module's file. (The one decided edit of this review, the
`fock-dgamma.adjoint` docstring sentence, is in `HardcoreRingBound.lean` and
is recorded in the companion review.)

## Left as is, with the reason

- The shared `variable … include hn hX` block: it produces exactly the
  interface's binder order and instance-implicit `F`-instances in both
  theorems (verified by `#check @` above), so there is nothing to gain by
  spelling the binders out twice.
- `public import Mathlib.Analysis.InnerProductSpace.Basic` is needed publicly:
  the statements themselves mention `InnerProductSpace`, `→L[ℂ]` and the
  inner-product notation.
- No instance diamonds: the per-`A` instances are the variable's
  dependent instance arguments, taken once; the file declares no instance.
- The proof of `form_ge` compares `RCLike.re ⟪v target, X (v source)⟫` with
  `(conj ‖v target‖ * ‖v source‖).re` via `re_inner_le_norm` and feeds
  `ψ A = ‖v A‖` to the scalar bound, as in Lamport steps ⟨1⟩1–⟨1⟩3; the two
  `show ψ _ = (‖v _‖ : ℂ) from rfl` rewrites are the `let`-unfolding of `ψ`
  and are left as proof-internal.
