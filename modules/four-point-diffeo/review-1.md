# Review 1 of four-point-diffeo
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT

## Findings
None of any grade in the statement or the proof.

For the Lean prover, not findings:
- `ProperArc.turnArc_of_cut` with cut -1/2 gives an equality of carriers, so `ProperArc.ext` is needed to get step <1>5. On that route the input `arc-lifts.exists_turn_arc` is not used and
  the interface may drop it.
- `map_turn_arc` gives `ofTurnIoo (f r₁) (f r₂) _ _`. Go through `ProperArc.ext` and `coe_ofTurnIoo` to rewrite the end points, not through a rewrite under the proof arguments.
- The induction for `interpolate` must generalise x and y. The case distinction of <2>9 is on n.

## Checked
- Statements against the Lean types in the interface and `Defs/{CellArc,BoundedArc,CircleDiffeo}.lean`: the same. `Disjoint` of the closures and `IsBounded` are the text's hypotheses, and `map` is the
  direct image.
- `interpolate`, degenerate cases. n = 0: the identity, no condition is left. x = y: the construction takes the branch w ≤ z with s = 1. The half-open choice c ≤ l covers both l = c (first point) and
  l = y_n. Points of (c, c+1) never meet c, so the fixed point c does not conflict with any prescribed value.
- `arcs`, orientation. A lift is increasing and g fixes infinity, so g keeps the order of the arcs in the chart. One fixed order of the images would be false in general, for example for J₁ = I₂ and J₂ = I₁.
  The alternative in the statement is therefore needed, and it suffices.
- Point at infinity: its Cayley image is -1 = e^{πi}, so it is TurnPt(t) exactly for t in 1/2 + ℤ (`circleTurnPoint_half`). The cut c = -1/2 is right.
- <1>1, <1>2: the dilation is used with (a,u,c,v,b) = (l,u,m,v,c+1). a < u ≤ m ≤ v < b holds in both branches, and b ≤ a + 1 is c ≤ l. Branch w ≤ z: m < w ≤ z, so 0 < s ≤ 1. Branch z < w: z < w < m,
  so 0 < s < 1. In both m + s(z-m) = w. The identity on [b, a+1] = [c+1, l+1] gives the identity on [c, l] by periodicity, also for l = c.
- <1>3: l < f(x_{n+1}) < c+1 uses f(c) = c for n = 0, f(x_n) = y_n for n ≥ 1, and f(c+1) = c+1. The later map fixes all earlier y_i, since they lie in (c, l].
- The whole induction in exact rational arithmetic, with a piecewise linear model of the lift, on nearly 5000 random data sets with up to 6 points, some with x = y: every hypothesis of the dilation held and all values
  came out right. Both branches occurred more than 6000 times.
- <1>5: the integer k and both strict inequalities. The shift by k keeps the points of the arc.
- <1>6, <2>16: if neither b₁ < a₂ nor b₂ < a₁, then max(a₁,a₂) lies in both closed intervals. So the four end points are strictly ordered.
- <1>7: the hypotheses r_j < r_i + 1 and f(r_j) < f(r_i) + 1 of `map_turn_arc` hold, since all eight numbers lie in an open interval of length one.
- <1>8: the four cases, each with its images.
- Inputs: `circle-dilations` and `arc-lifts` are verified, and the types quoted in the interface are those of the Lean theorems for `dilation` and `map_turn_arc`.
