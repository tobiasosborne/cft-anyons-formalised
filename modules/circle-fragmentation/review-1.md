# Review 1 of circle-fragmentation
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-22.
Verdict: ACCEPT
## Findings
No blocker, major or minor. No step has a false claim.

1. **nit**, steps <1>11 and <1>14: letters are reused. In <1>11 `p` is a point of the circle and `p_k` a lift. In <1>14 `s` is the
   dilation parameter, while `s_k` are the diffeomorphisms, and `a`, `b` are the ends of `K` and also the names in the cited input. The
   text says which is meant each time.
2. **nit**, statement of `shrink`: "proper arc" has no `\dref{proper-circle-arc}`, and the definition is not among the inputs.
## Checked
**Statement against the source** (L38 §3 at a19ec78, the paragraph of formula (3), and its review).

- With g_{k+1} = s_{k+1} s_k⁻¹ one gets g_m⋯g_1 = s_m s_0⁻¹ = g, in the order of the source. The closure of the moved set lies in an
  *open* arc shorter than ε, which is what a local implementer in the algebra of that arc needs.
- The second clause bounds s_k(I) for every k ≤ m, with one δ for all k and all arcs I. So at move k+1 both the support arc and s_k(I)
  are shorter than ε. If they meet, their union is an arc shorter than 2ε, and it contains s_{k+1}(I). This is below the 4ε of the
  source. If they do not meet, locality applies. Nothing else about the moves enters (3).
- `shrink` gives gK shorter than ε, so its closure lies in a chart once ε is below the chart length. Lengths are in turns, as in the
  source.
- Left to the consumer: the representatives (a,b) of the support arc and of s_k(I) are chosen separately and may differ by an integer.
  To form the union, one of them has to be shifted first. This is not a defect of the statement.

**Edge cases.**

- ε ≥ 1: the proof works with ε₀ = min(ε,1), so p_k(b) − p_k(a) < 1 and the arcs stay proper. The bound by ε then says no more than
  properness, and the statement is still true.
- g = 1: with the lift t all s_k are 1 and the moved sets are empty, which the statement allows. With the lift t+n the path is a
  nontrivial loop, and s_m = 1 still holds because TurnPt has period 1.
- Lifts that differ by an integer: f′, Λ, L and δ are unchanged. Only C, η, N and m change.
- Arcs across 0 or across ∞: a and b are arbitrary reals, and no step fixes a fundamental domain. Step <1>11 uses the window
  [x_k − w, x_k + 1 − w), and what remains after [x_k − w, x_k + w) is inside the interval where step <1>4 gives equality.

**Steps**, each derived again.

- <1>1, <1>2: the zero set of β for w ≤ 1/2, including w = 1/2, and D > 0 from 1/q < w.
- <1>3, <1>4: S_{k+q} = S_k + 1, so M is uniform in k, S_{Nq} = N, and the increment is χ_k/N.
- <1>5, <1>6: p′ = (1−θ) + θf′ + θ′φ lies in [c/2, Λ+2]. The bound L does not depend on w or η. So the choice in <1>8 of L, then w and
  η, then the ladder is not circular. This is the point on which the departure from the source rests, and it holds.
- <1>7: surjectivity, the smooth inverse, and the descent to the circle.
- <1>8 to <1>12: w ≤ 1/16, ηC ≤ c/2, 4wL = ε₀/2, and the hypothesis f(b) < f(a)+1 of `map_turn_arc`.
- <1>14: the hypotheses of `dilation` hold with u = c = a, v = b, and b+ρ = (a−ρ)+1 exactly. The length is s(b−a) < s ≤ ε/2.

**Computation.** A floating-point run of the construction for ε = 0.2, 1 and 3, with the identity (lifts t and t+1), the half turn, and
t + 0.3 + 0.14 sin 2πt (this lift and the one shifted by −3). It covered the first, a middle and the last block of q steps. In each
case θ_k was in [0,1], the slopes of p_k in [c/2, L] up to rounding, the moved set within w of x_k modulo 1, and the arc of <1>12 at most
ε₀/2. The run used a C² bump with the same zero set, because e^{-1/x} underflows at these w. It is a check of the constants, not of
smoothness.

**Lean.** I read `CircleFragmentation.lean` and `PeriodicSteps.lean`. The two types agree with the interface, the argument is the one of
the Lamport proof, and neither file contains `sorry`, `axiom` or `native_decide`. I did not build them.
