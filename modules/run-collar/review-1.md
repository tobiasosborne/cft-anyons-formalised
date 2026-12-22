# Review 1 of run-collar
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high), a separate agent. 2026-12-22.
Verdict: ACCEPT
## Findings
None that needs an edit.

## Checked
- **Words against type.** `Disjoint I (circleTurnPoint '' Ioo …)` is "no point with t − 2/n < s < t + 2/n lies in I". The threshold depends on I and J only, the run on n too. `cut-code-lifts` uses the contraposition: I meets the 2/n-neighbourhood of t, so t is in the open arc.
- **Steps.** Re-derived all of them. The points that could go wrong:
  - *Nearly closed circle.* r/n < b′ − a′ < 1 gives r < n however small the complement of J is, because the margin is taken inside J and δ is measured there. A small gap only raises the threshold 3/δ.
  - *Turn 0 and ∞.* Both arcs are read in one interval (c, c+1), with c interior to the complement of J. ⟨1⟩3 keeps a, b, a′, b′ away from its ends, so ⟨1⟩4 may use injectivity. Neither turn 0 nor half a turn is special.
  - *Seam.* h may be negative or larger than n. ⟨1⟩7 shifts both ends by the same integer, as `cellArc` requires (it reads j as its representative and lets j + r exceed n).
  - *End points of the run.* They are not in C, so the second claim covers them, and it holds there: the inequalities of ⟨1⟩5 towards the run are not strict, but |s − t| < 2/n is. That the first end lies in the first bin is harmless in the use, see the review of `cut-code-lifts`.
  - *Closure.* ⟨1⟩1(c) holds for all a < b and is used for the closures of I and of C.
- **Computed.** Exact rational test (`scratch/lifts-review/run.py`): 3000 random pairs of arcs, about a third of them with J missing only 1/500 of the circle, c of either sign, n just above 3/δ. 0 < r < n and the closure of C in J always held. In 87972 tests with t off the arc, end points included, none violated the margin.
- **Lean draft.** I elaborated it: `run_collar` uses only the three standard axioms, and its conclusion agrees textually with the interface.
