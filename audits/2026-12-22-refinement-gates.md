ACCEPT WITH CHANGES

Reviewer: Claude Opus 5.6, 2026-12-22, independent of the design. Object: `modules/refinement-gates/proposal.md` and `Draft.lean`
at 1101601 (branch `t3/refinement-gates-design`). Source: cft-anyons a19ec78, L38 §§2 and 4, its review, L39. "P n" and "D n" are lines of
the proposal and of the draft.

I found no false statement, no vacuous conclusion and no gap in the source. No type of a recommended theorem has to change. The one open
lemma is true: **I proved `exists_extendSlots` in Lean, word for word**. With it `insertAll`, `insert` and `intertwiner_pad` have the standard
axioms only. The changes concern a taken id, outputs that the second consumer needs, the order of the rounds, and the module interfaces.

Files in `scratch/review-gates/` (not in git): `Extend.lean` (the proof), `Combined.lean` (draft, proof, additions), `Imports2.lean`, `ineq.py`.

## Findings

**Blocker: none. Major: none. Minor:**

- **M1. The id `slot-embedding` is taken** (P 85). `db/definitions/modes.toml:12` has it for the isometry ℂ^N → ℂ^M, and
  `anchored-completion` and `banded-factorisation` cite it. `db.py` reports a duplicate id as an error. The search in P 78 missed it.
  Repair: `tensor-slot-extension` and `tensor-slot-filling`; rename the module of P 96 as well.
- **M2. Outputs for the second consumer are missing.** The draft has covariance and continuity on H⊗H only, and filling for
  `succAbove` only. The vacuum family J_k needs, on H^{⊗n}:
  (a) R(u)^{⊗n} times a placed gate equals the shifted placed gate times R(u)^{⊗n}, and so for the products in `changeList` and
  `insertAll`; (b) strong continuity of placed gates and of these products; (c) for the filling F along i ↦ 2i: F R(u)^{⊗n} = R(u)^{⊗2n} F, from
  `IsRotationCovariant.vacuum`, and "intertwiner to intertwiner". Repair: add them to `transition-gate-rules` and `refinement-gates`. They are
  short. (a) in the two slots and (b) for one gate are proved in `Combined.lean` (`placeGate_covariant`, `continuous_placeGate`). (c),
  second half, is the third clause of `exists_extendSlots`. R(u)^{⊗n} needs a database entry or must be written as a product of `place i`.
- **M3. The order of the rounds is easy to get wrong** (D 970–973, P 35). In `changeList` the *last* member of the list acts first. "All even
  labels first" therefore means `l = odds ++ evens`, not `evens ++ odds`. Both lists give a pasted representation, but the products differ,
  since neighbours need not commute. Repair: say this, and add the corollary for all cuts with final data x′, r′, W′ and the product written as
  (odd round)·(even round). The consumer also gets rid of the `if i ∈ l` terms.
- **M4. Rounds do not compose, single gates do** (P 30). g(V′,V″)g(V,V′) = g(V,V″) holds for one cut. For all cuts the product of two passes is
  in general not the pass from first to last data, because an odd gate of the first pass stands before an even gate of the
  second. The target representation still depends on the final cuts only. An intertwiner carried along depends on the history. Repair: add
  this to the warning in P 35–38. The consumer's error estimate does not use composition of passes.
- **M5. The import of `PastedRepresentation/Cuts.lean` is not allowed** (P 145, D 2). By `lean/ARCHITECTURE.md` only the parent module imports a
  part, so a module input does not repair it. It is not needed: `nextCut_eq_or` is the only lemma used, and it is
  `by simpa using nextCut_sub_one x (i + 1)`. The imports of `PastedRepresentation`, `CircleDilations` and `TwoCopyFamily` are not needed
  either. `Imports2.lean` builds with four files of `Defs/`, `ArcGeneration` and two of `ForMathlib/`. So the only result that `cut-change`
  needs from outside this tranche is `arc-generation.off_finite`.
- **M6. Rows and review are not stated** (P 92–99). `slot-…` and `transition-gate-rules` are helpers without upstream row (`rows = []`), so they are
  reviewed as usual. `cut-change` belongs to L38 §4, but W′W* replaces gate (4) and also moves cuts. That is a new argument, so
  `review_waived` does not apply. In `refinement-gates` the absorber comes from the spatial split instead of type III; I would not waive there
  either. Repair: write this in the table and in the notes of the interfaces.
- **M7. `doubled-labels` is three declarations** (P 87), while an entry is one Lean declaration. Repair: three entries, or one entry
  `interleave` with the labels written out. With `Fin (n * 2)` Mathlib has it: `finProdFinEquiv (i, 0)`, `finProdFinEquiv (i, 1)`. Also
  `placeGate` and `insertGates` must be written out as announced, and `allOp` must be private.

**Nits:**

- N1. The hypotheses force many cuts, which the statements should say. Adding up the inequalities gives n ≥ 9 for `changeList` over all cuts and n ≥ 5 for
  `insertAll`. So `hn` in `insertAll` is redundant. `change` alone does not bound n in this way, since the other cells may be long.
- N2. P 38: "for the family it holds" is true for a change of radius at a *fixed* centre, as in `transitionGate_local`. It says nothing about moved cuts.
- N3. P 64: in moving coordinates the gate at x_i also depends on x_{i−1}, because slot i−1 is turned by R(−x_{i−1}). "Differences of cuts" is
  right, "only on its own cuts" is right in fixed coordinates only.
- N4. State uniqueness of the slot extension, since the text says "the". Add the example for `insertAll` (`Combined.lean`: 16 cuts, trivial net).

## Answers

1. **Compatibility: yes.** The conclusion is the full `IsPasted` for the new data, not only an equality on some arcs. `changeList` recovers `IsCircleCuts`
   and every hypothesis of the next change: an enlarged middle only shrinks inside the old one, so lower ends rise and upper ends fall. In exact
   arithmetic all hypotheses hold for 8 stages from n = 9, 16, 17, 18 unequal cuts, with one radius ρ_k = 2^{−k}ρ_0 per stage, the largest
   allowed shifts and jittered midpoints. By scaling this goes on for all stages: gaps, radii and shifts halve, and the bound 1/8 stays fixed.
2. **Order: right.** Left shoulder a⊗1 goes to slot i−1, right shoulder to slot i, as in `IsPasted.middle` and in "left-to-right" of L38 §3. The
   fresh slot 2i+1 takes the old right middle, whose other leg stays in slot 2(i+1), as in L38 §4. Seam: the new cut of the last cell
   lies below x_0 + 1, and its next cut is x_0 + 1. For n = 3 the two other middles share the slot i+1, where the gate acts trivially.
3. **Localisation: right, and so is the warning.** Own example: for unitary c ∈ A((x_i+1/8, x_i+1−r_i)) the unitary (1⊗c)W_i is again a transition, and
   its gate from W_i is 1⊗c. At the cut i+1 take c′⊗1 with c′ ∈ A((x_{i+1}+r_{i+1}, x_{i+1}+7/8)). Both act in slot i, and the arcs overlap, so c and c′ can be
   chosen not to commute as soon as the algebra of the overlap is not abelian. The order by labels suffices for covariance: each factor is
   covariant and a rotation does not change labels. For odd n the pairs (n−2, n−1) and (n−1, 0) are both in the even round, so a third round is
   needed. `changeList` itself stays true, and after one `insertAll` the number is even.
4. **`exists_extendSlots`: true as stated**, for m = 0, m = n and H = 0 too. The paper proof is complete. My Lean proof takes a unitary
   H^{⊗n} ≅ H^{⊗m} ⊗ H^{⊗(n−m)} and T ↦ T⊗1. It uses the public interface of `HilbertTensorPow` only, so its construction need not be opened. The three
   other `sorry`s (`transitionGate_local`, `transitionGate_far`, `renumber`) are used by no other theorem of the draft. `#print axioms`: `change`,
   `changeList`, both absorption lemmas, all continuity and covariance lemmas and `commute_gates_of_haag` are free of `sorryAx`.
   I went through the three on paper and believe them.
5. **Absorption: right.** b = 1 gives SaS* = a⊗1 for a ∈ A(I₁); any arc with closure off that of I₁ serves, in the draft (1/4, 1/2). `hl'` and `hr'` say
   exactly that (x_i − r_i, x_i^+ + r_{i+1}) lies in (y_i − 1/8, y_i + 1/8). For gaps below 1/16 and r = min/16 it reaches at most 17/256 from y_i.
6. **Uniformity.** Covariance is exact, period one follows from R(1) = 1, continuity needs R only. This suffices for the second consumer after M2.
   For L39 there are missing: Borel dependence on (x, r, r′) and of the inverses, commuting neighbours (the two paper lemmas), several cuts per
   cell (iterate `insert`, now without `sorry`), and that π_I depends on nearby cuts only. The proposal says so.
7. **Definitions.** Gate, slot extension and filling are needed and are neither in the database nor in Mathlib. `pad` is a special case of the
   filling and should be linked by a lemma. The split into four modules is sensible, and all are small now.
8. **Hypotheses.** They hold together for the trivial net (Lean for `insertAll`). For the usual rational nets I expect them, but no source is checked:
   "no non-trivial net is checked" is right. L38 §4: gate (4), T_x after Repair 1 and the insertion are correct as I read them.

## Not checked

The second consumer's own proposal, beyond what it asks of this one. The Borel part of L38 §4, beyond reading. (a) for whole products and (b) for products are argued, not proved in Lean. `change` and `changeList` have no Lean example
of their own; there I rely on the arithmetic and on the trivial net having every unitary as a transition.
