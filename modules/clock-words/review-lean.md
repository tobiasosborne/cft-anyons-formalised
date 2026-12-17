# Lean review of clock-words

Reviewer: Muse Wonder Full 1.0. Prover: GPT-6.2 Sol. Date: 2026-12-17.
Branch `t3/formalize-clock-words-lean`, reviewed at commit `3bb12d0`.
Files: `lean/CftAnyons/Defs/ClockWord.lean`,
`lean/CftAnyons/Results/Carrier/ClockWords.lean`.
Database: `db/definitions/clock.toml` (`clock-letter`, `clock-word`,
`clock-mark`, `clock-adjacency`, `clock-move`).

Verdict: PASS

## Semantics

Conventions. Both files quantify over `{Q : Type*} {n : ℕ}` implicitly; a word
is `w : Fin n → ClockLetter Q n`. The successor of site `j` is
`finRotate n j`, with `(finRotate n j).val = (j.val + 1) % n` (the
`ForMathlib` lemma `val_finRotate`), so the successor of site `n - 1` is
site `0`. The definitions in `Defs/ClockWord.lean` are part of what this
module registers, so they are unfolded first.

### The definitions against db: `clock-letter`, `clock-mark`, `clock-word`, `clock-adjacency`, `clock-move`

*Letters.* `ClockLetter Q n` is the inductive type with constructors
`B0 q`, `A q`, `B1 q`, `P q`, `R`, `L q`, `H q`,
`D q i (hi : 1 ≤ i) (hn : i + 2 ≤ n)` and
`G q i (hi : 1 ≤ i) (hn : i + 1 ≤ n)`. Unfolded: the four marks `B⁰_q, A_q,
B¹_q, P_q`; the ordinary letters `R`, `L_q`, `H_q`; `D q i _ _` exists exactly
for `1 ≤ i ∧ i + 2 ≤ n`, i.e. `1 ≤ i ≤ n - 2`; `G q i _ _` exactly for
`1 ≤ i ∧ i + 1 ≤ n`, i.e. `1 ≤ i ≤ n - 1`. This is db: `clock-letter` word for
word, including its index ranges. "Different symbols are different letters"
is injectivity and disjointness of inductive constructors; the two proof
arguments of `D` and `G` do not create distinct letters, by proof
irrelevance, so a letter is determined by its symbol, its `q` and its index.
For `n = 2` there is no `D` letter at all (`1 ≤ i ∧ i + 2 ≤ 2` is empty), as
the database's parenthesis says. `IsMark` (db: `clock-mark`) is `True` on
`B0, A, B1, P` and `False` on `R, L, H, D, G` — exactly the four marks.

*Allowed pairs, line by line.* `ClockLetter.Adj` (db: `clock-adjacency`) is an
inductive proposition with nineteen constructors. Against the list in
db: `clock-word` ("for `q ∈ Q` and every index `i` for which both letters
exist"):

| Database pair | Constructor | Index side condition in Lean |
|---|---|---|
| `RR` | `rr` | — |
| `L_q L_q` | `ll q` | same `q` both sides |
| `L_q H_q` | `lh q` | same `q` |
| `H_q R` | `hr q` | — |
| `D_{q,i} D_{q,i+1}` | `dd q (hi : 1 ≤ i) (hn : i + 1 + 2 ≤ n)` | `i + 1 ≤ n - 2`, so the second `D` exists; the first then exists too |
| `D_{q,i} G_{q,i+1}` | `dg q (hi : 1 ≤ i) (hn : i + 2 ≤ n)` | `i ≤ n - 2` (the `D` exists); then `i + 1 ≤ n - 1`, so `G_{q,i+1}` exists |
| `G_{q,i} R`, `i < n - 1` | `gr q (hi : 1 ≤ i) (hn : i + 2 ≤ n)` | `i + 2 ≤ n ↔ i < n - 1` for integers |
| `B⁰_q R` | `b0r q` | — |
| `A_q L_q` | `al q` | same `q` |
| `A_q H_q` | `ah q` | same `q` |
| `B¹_q L_q` | `b1l q` | same `q` |
| `P_q D_{q,1}` | `pd q (hn : 3 ≤ n)` | `D_{q,1}` exists iff `1 + 2 ≤ n` iff `3 ≤ n` |
| `P_q G_{q,1}` | `pg q (hn : 2 ≤ n)` | `G_{q,1}` exists iff `2 ≤ n` |
| `R B⁰_q` | `rb0 q` | — |
| `R A_q` | `ra q` | — |
| `H_q A_q` | `ha q` | same `q` |
| `L_q B¹_q` | `lb1 q` | same `q` |
| `R P_q` | `rp q` | — |
| `G_{q,n-1} P_q` | `gp q (hi : 1 ≤ i) (hn : i + 1 = n)` | `i = n - 1` exactly |

Every listed pair occurs, with the same `q` in both letters wherever the
list writes one `q`, and the side conditions are neither wider nor narrower
than "both letters exist" (for `gr`, the database's own extra condition
`i < n - 1`). Since `Adj` is an inductive with no other constructors, "no
other pair is allowed" is the elimination principle: in particular no
constructor has a mark in both places (the six with a mark first end in
`R, L, H, D, G`; the six with a mark second start with `R, H, L, G`), and
e.g. `G_{q,n-1} R`, `R L_q`, `B⁰_q A_q` are refutable by `cases` (checked in
`lean/scratch/ReviewB.lean`). At `n = 2` the only pair starting with `P_q`
is `pg`, i.e. `P_q G_{q,1}` — `pd` needs `3 ≤ 2` and its target letter does
not exist — as the database states. The proof arguments written `(by omega)`
inside the target letters of `dd`, `dg`, `gr`, `pd`, `pg`, `gp` have no
semantic content: by proof irrelevance the constructors apply to the letters
`D_{q,i+1}` etc. with any proofs of their bounds, so no listed pair is lost
to a choice of proof term.

*Legal words.* `IsClockWord w` is `∀ j, (w j).Adj (w (finRotate n j))`.
Unfolded with `(finRotate n j).val = (j.val + 1) % n`: for `j.val < n - 1` the
pair is `(w_j, w_{j+1})`, and for `j.val = n - 1` it is `(w_{n-1}, w_0)`. That
is exactly "legal if `w_j w_{j+1}` is allowed for every `j < n - 1` and
`w_{n-1} w_0` is allowed", all `n` cyclically adjacent pairs, the wrapped
pair included and no pair twice (checked at `n = 2, 3` in
`lean/scratch/ReviewB.lean`).

*Moves, line by line.* `ClockLetter.Move` (db: `clock-move`) is a relation on
ordered pairs of letters with five constructors:
`b0r_ah : (B⁰_q, R) → (A_q, H_q)`; `hr_lh : (H_q, R) → (L_q, H_q)`;
`lb1_ha : (L_q, B¹_q) → (H_q, A_q)`; `b0r_pg (hn : 2 ≤ n) : (B⁰_q, R) →
(P_q, G_{q,1})`; and `gr_dg (hi : 1 ≤ i) (hn : i + 2 ≤ n) : (G_{q,i}, R) →
(D_{q,i}, G_{q,i+1})`. Against db: `clock-word`: the five moves are
`B⁰_qR → A_qH_q`, `H_qR → L_qH_q`, `L_qB¹_q → H_qA_q`, `B⁰_qR → P_qG_{q,1}` and
`G_{q,i}R → D_{q,i}G_{q,i+1}` for `i < n - 1`. They agree constructor by
constructor, source pair first and target pair second, first letter first:
the two different moves with source `B⁰_qR` are both present (the relation
is not a function, on either side); `b0r_pg`'s side condition `2 ≤ n` is
exactly the existence of `G_{q,1}` (and is automatic where the move is used,
since `n ≥ 2` is fixed); `gr_dg`'s condition `i + 2 ≤ n` is `i < n - 1`, which
is also exactly the existence of the target letter `D_{q,i}`. No other pairs
are related. I checked `gr_dg` applies at `i = 1, n = 3` and that no move has
source `(G_{q,2}, R)` at `n = 3` (the case `i = n - 1`), in
`lean/scratch/ReviewB.lean`.

### Output `classify`: `CftAnyons.ClockWords.classify`

Interface, quoted (type): "`(n : ℕ) (hn : 2 ≤ n) (w : Fin n → ClockLetter Q n)
(h0 : (w 0).IsMark) (h : ∀ j ≠ 0, ¬ (w j).IsMark) : IsClockWord w ↔ ∃ q,
w = B⁰_q R^{n-1} ∨ (∃ y, 1 ≤ y ≤ n-1, w = A_q L_q^{y-1} H_q R^{n-1-y}) ∨
w = B¹_q L_q^{n-1} ∨ (∃ k, 1 ≤ k ≤ n-1, w = P_q D_{q,1} ⋯ D_{q,k-1} G_{q,k}
R^{n-1-k})`"; statement adds: "In particular a legal word with the mark `A_q`
contains exactly one `H_q`, and these words are pairwise different."

Lean, unfolded: for `hn : 2 ≤ n`, `w : Fin n → ClockLetter Q n`,
`hz : (w ⟨0, by omega⟩).IsMark` (site `0` of `Fin n`, the proof being
`0 < n` from `hn`) and `ho : ∀ j, j.val ≠ 0 → ¬ (w j).IsMark`, the conclusion
is a conjunction of three claims about the locally defined function
`word : (Q ⊕ (Q × P)) ⊕ (Q ⊕ (Q × P)) → Fin n → ClockLetter Q n`, where
`P = {i : ℕ // 1 ≤ i ∧ i < n}`:

1. `IsClockWord w ↔ ∃ p, w = word p`, where `word` is, by the four summands
   in order: `(q) ↦ (j ↦ if j.val = 0 then B0 q else R)`;
   `(q, y) ↦ (j ↦ if j.val = 0 then A q else if j.val < y.val then L q else
   if j.val = y.val then H q else R)`; `(q) ↦ (j ↦ if j.val = 0 then B1 q
   else L q)`; `(q, k) ↦ (j ↦ if j.val = 0 then P q else if j.val < k.val
   then D q j.val _ _ else if j.val = k.val then G q k.val _ _ else R)`.
2. `IsClockWord w → ∀ q, w ⟨0, _⟩ = A q → ∃! j, w j = H q`.
3. `Function.Injective word`.

Agreement. The hypotheses first: `hz` is `(w 0).IsMark` with `0 : Fin n`
written as the explicit term `⟨0, _⟩`, and `ho` ranges over `j` with
`j.val ≠ 0`, which for `j : Fin n` is `j ≠ ⟨0, _⟩` by `Fin.ext` — so Lean's
pair of hypotheses is "the only mark is at site `0`", the interface's
`h0` and `h`, neither stronger nor weaker (`ho` at `j.val = 0` is vacuous,
as `∀ j ≠ 0` is at `j = 0`).

For claim 1, read the four families against the interface's four words, in
the same order (the summand structure `(Q ⊕ (Q × P)) ⊕ (Q ⊕ (Q × P))` puts
`B⁰`, `A`, `B¹`, `P` in that order):

- `B⁰_q R^{n-1}`: `B0 q` at site `0`, `R` at all `n - 1` remaining sites.
- `A_q L_q^{y-1} H_q R^{n-1-y}`: `A q` at `0`; `L q` at the sites
  `1 ≤ j < y.val`, which are `y - 1` sites; `H q` at `j = y.val`; `R` at
  `j > y.val`, which are `n - 1 - y` sites. The parameter ranges over
  `P`, i.e. `1 ≤ y.val ∧ y.val < n`, i.e. `1 ≤ y ≤ n - 1`.
- `B¹_q L_q^{n-1}`: `B1 q` at `0`, `L q` elsewhere.
- `P_q D_{q,1} ⋯ D_{q,k-1} G_{q,k} R^{n-1-k}`: `P q` at `0`; at
  `1 ≤ j < k.val` the letter `D q j.val _ _`, i.e. `D_{q,j}` at site `j` —
  so `D_{q,1}, …, D_{q,k-1}` at sites `1, …, k-1` (these letters exist:
  `j < k.val < n` gives `j + 2 ≤ n`, which is what the `(by omega)` proofs
  discharge); `G q k.val _ _`, i.e. `G_{q,k}`, at site `k`; `R` at
  `j > k.val`, `n - 1 - k` sites. Again `1 ≤ k ≤ n - 1` is membership in `P`.

Both directions of `classify` between the two forms: an interface witness
(a `q`, a choice of one of the four words, and a `y` or `k` in range) is a
parameter `p` with `w = word p`, and a parameter `p` destructs into exactly
one of the four interface words with its `q` read off, so
`∃ p, w = word p` and the interface's `∃ q, (fourfold disjunction)` are the
same proposition, and the `↔` with `IsClockWord w` is the same on both sides.
The interface's informal exponents `y - 1`, `n - 1 - y`, `n - 1 - k` are
counts of consecutive sites here, not natural subtractions that could
truncate: e.g. at `y = 1` the `L`-clause `1 ≤ j < 1` is empty, giving
`A_qH_qR^{n-2}`, and at `y = n - 1` the `R`-clause is empty. At `n = 2` the
four words are `B⁰_qR`, `A_qH_q` (only `y = 1`), `B¹_qL_q`, `P_qG_{q,1}` (only
`k = 1`, and the `D`-clause `1 ≤ j < 1` is empty, so no nonexistent `D`
letter is required); I extracted exactly this fourfold alternative at
`n = 2`, `Q = Unit` from the registered theorem in
`lean/scratch/ReviewB.lean`. If `Q` is empty, `hz` is unprovable (every mark
carries a `q`), so both sides are vacuous, matching the Lamport remark.

Closing claims. Claim 2 is "a legal word with the mark `A_q` contains
exactly one `H_q`": `∃! j, w j = H q` says there is a unique site whose
letter is `H q`, under the standing hypotheses that the only mark is at
site `0` (the context of the "in particular" sentence). Read together with
claim 1 it also gives the Lamport form (`⟨1⟩7`: the word is `α_{q,y}`, whose
only `H`-letter anywhere is `H q` at site `y`, so there is no `H_{q'}` for
`q' ≠ q` either). Claim 3 is "these words are pairwise different":
`Function.Injective word` says `word p = word p' → p = p'`, and `p` codes
precisely the family together with `(q)`, `(q, y)` or `(q, k)`, so
contrapositively any two of the displayed words with different parameters
(family, `q`, `y` or `k`) are different words. These two conjuncts are
therefore the interface's closing sentence, not merely consequences left to
the consumer; and they are not stronger than it (injectivity is exactly
pairwise distinctness of a parametrised family, and `∃!` is exactly
"exactly one").

### Output `moves`: `CftAnyons.ClockWords.moves`

Interface, quoted (type): "`(n) (hn : 2 ≤ n) (w) (hw : IsClockWord w)
(exactly one mark in w) (j : Fin n) (w' := w with the pair at (j, j+1)
replaced by a clock move or the reverse of one) : IsClockWord w' ∧ w' has
exactly one mark, at the same site as w`"; statement: if a cyclically
adjacent pair of a legal one-mark word `w` is the source or the target of a
clock move, replacing it by the target or the source respectively gives a
legal word with exactly one mark, at the same site.

Lean, unfolded: for `hn : 2 ≤ n`, `w` with `hw : IsClockWord w`, a site
`m : Fin n` and `hu : ∀ i, (w i).IsMark ↔ i = m`, a site `j : Fin n`, letters
`a b : ClockLetter Q n`, and
`hm : Move (w j, w (finRotate n j)) (a, b) ∨ Move (a, b) (w j, w (finRotate n j))`,
the conclusion, for `w' := Function.update (Function.update w j a)
(finRotate n j) b`, is `IsClockWord w' ∧ ∀ i, (w' i).IsMark ↔ i = m`.

Agreement, point by point:

- *Exactly one mark, at any site.* `hu` says the set of mark sites of `w` is
  exactly `{m}`: one mark, at `m`. The interface's "(exactly one mark in w)"
  is the existence of such an `m`; Lean takes `m` as a explicit argument
  with the characterising `↔`, which is how the conclusion can (and does)
  say "at the same site": the very same `m` and the very same `↔` for `w'`.
  Nothing restricts `m` to `0` — the proof rotates by `m` and uses
  `classify` internally, but the statement quantifies over all `m : Fin n`,
  as the interface does ("a legal clock word with exactly one mark", no
  position fixed).
- *The pair and the wrapped pair.* The pair acted on is
  `(w j, w (finRotate n j))`, i.e. sites `(j, j+1)` for `j.val < n - 1` and
  the wrapped pair `(n - 1, 0)` for `j.val = n - 1`. Every cyclically
  adjacent pair arises for exactly one `j`, the wrapped pair included; this
  is also the pair that the move `L_qB¹_q → H_qA_q` with the mark at site `0`
  acts on (at `j = n - 1`), and I exercised that case concretely: at `n = 2`,
  `Q = Unit`, applying `moves` to `w = B¹_qL_q` (mark at `0`) at `j = 1` with
  `Move.lb1_ha` yields a legal word, in `lean/scratch/ReviewB.lean`.
- *Both directions.* `hm` is the disjunction of the two orientations:
  `Move (pair of w) (a, b)` — the pair of `w` is a source and `(a, b)` its
  target — or `Move (a, b) (pair of w)` — the pair of `w` is a target and
  `(a, b)` its source. In both cases the replacement installs `(a, b)`,
  which is "replacing it by the target or the source respectively". Since
  `B⁰_qR` is the source of two moves, both targets are covered by the
  existential shape (`a, b` are arbitrary subjects of `hm`); no uniqueness
  of the replacement is assumed or claimed, on either side.
- *The replacement.* `Function.update (Function.update w j a) (finRotate n j) b`
  is `w` with `a` at site `j`, `b` at the successor site, and the letters of
  `w` at every other site. The order of the two updates is the right one
  (`a` first letter at the first site, `b` second at the second), and it
  cannot collapse onto one site: `j ≠ finRotate n j` for `n ≥ 2` (the
  successor is `j.val + 1` or wraps `n - 1 ↦ 0`, and `n - 1 ≠ 0` when
  `n ≥ 2`), so the two updates touch different sites — for `n = 1` they
  would coincide, which is one place `hn : 2 ≤ n` is essential, on both
  sides.
- *The conclusion* is `IsClockWord w'` in the same unfolded sense as above
  (all `n` cyclic pairs of `w'` allowed, not only the changed ones) and the
  mark characterisation of `w'` with the same `m`. So `w'` has exactly one
  mark, at the same site as `w`, as claimed; in particular a move that
  changes the mark letter (e.g. `B⁰` to `A` at `j`, or `B¹` to `A` at the
  successor) still leaves the mark at that same site, which the `↔` states.

Hence `moves` in both directions says what the interface says: every
instance of the informal claim is an instance of the Lean theorem (take `m`
the mark site, `a, b` the other end of the move), and every instance of the
Lean theorem is one of the informal claim (the disjunction `hm` says the
pair of `w` is an end of a clock move and `(a, b)` is the other end).

## Refactored

Nothing. The registered statements match the interface and the database as
they stand; the checks above were done in `lean/scratch/ReviewB.lean`, which
is not part of the library.

## Left as is, with the reason

- No instance diamonds to fix: neither file declares an instance. The
  inductive types carry no instance arguments beyond the parameters `Q, n`.
- `classify` spells its `word` function out in a `let` inside the statement,
  duplicating the private `family`. That is deliberate and correct: the
  statement is self-contained for a consumer, and making `family` public so
  the statement could name it would create a public `def` that the database
  does not name (AGENTS.md, Databases 2). The proof steps from the `let`
  form to `family` by one defeq `change`. Left as is.
- `ClockLetter.IsMark` is a `def` to `Prop` by pattern matching returning
  `True`/`False`, rather than an inductive predicate or a `Bool` coercion.
  It is the declaration db: `clock-mark` names, it computes on constructors,
  and the proofs use it through `simp [IsMark]`; no change.
- `Results/Carrier/ClockWords.lean` is 483 lines, above the "about 400
  lines" convention. It is one module of the DAG and the file its interface
  names; splitting is the orchestrator's call, flagged here.
- The private `Position`/`Parameters` abbreviations and the `family_moves`
  case analysis (ten cases, five moves in two orientations, closed by a
  `funext`/`Function.update_apply` normalisation) are as the prover left
  them: private, with the public surface exactly the two registered outputs
  and the five database declarations of `Defs/ClockWord.lean`. No `erw`, no
  non-terminal `simp` findings, no `sorry`/`axiom`/`native_decide` (also
  gate-checked).
