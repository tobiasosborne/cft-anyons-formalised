# Review 1 of index-from-one-pair
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT

## Findings
1. **nit**, steps <1>1 and <1>3: the order on operators is used without `\dref{loewner-order}`, and the commutant is defined inside <1>3 although the database has it. Cite `\dref{loewner-order}` in <1>1 and
   `\dref{commutant}` in <1>3, and declare both as inputs.

For the Lean prover, not findings:
- `IsNormalOn.comp` for E after β needs `hball` with s = r. This is the bound ‖β(x)‖ ≤ ‖x‖ of <1>1 together with <2>1.
- The Pimsner–Popa constant acts as a real scalar (`c • x`), while `map_smul` is stated for complex scalars. Only the linearity of α over ℝ is needed in <2>8, not that of E.

## Checked
- Statements against the Lean types and `Defs/{TwoIntervalIndex,FiniteIndex,NormalMap,LocalImplementers}.lean`: the same. `HasFiniteIndex` contains the inclusion N ≤ M, so "of finite index" in the text and
  in Lean agree. The set equations `hN`, `hM` are the text's N' = uNu*, M' = uMu*.
- `conj`, degenerate cases. H = 0, u = 1 and N = M: trivial, and the proof goes through. ‖u‖ ≤ 1, not = 1, is what the proof uses, so H = 0 does no harm.
- `main`: Haag duality, the split property, strong additivity, (D2) and (D3) are not used, and nothing hidden replaces them. If the pair (J₁,J₂) is the given pair, the claim is the hypothesis.
- The conjugated expectation E' = α∘E∘β, field by field against `IsNormalExpectation`: `le` (<2>2), `mem` (<2>2), `map_add`, `map_smul`, `map_star` (<2>3), `nonneg` (<2>4), `of_mem` (<2>5), `bimodule` (<2>6),
  `normal` (<2>7). Each one uses E only on M, where β(M') lies, so the meaningless values of E off M do not enter.
- Normality: β is continuous for pointwise convergence, since β(x)ξ = u*(x(uξ)) evaluates x at the fixed vector uξ, and it takes the r-ball of M' into the r-ball of M. α is continuous on all of B(H), so no
  bound on E is needed. For r < 0 the ball is empty.
- The Pimsner–Popa inequality: α preserves the order, and αβ = id gives the same constant c.
- <1>3: α(S') = (α(S))' uses that α is injective, multiplicative and onto, and S need not be closed under adjoints. Used twice it gives the bicommutant in <1>6.
- <1>4, <1>5: K ↦ gK maps the bounded arcs that miss I and J onto those that miss gI and gJ. Surjectivity needs that g⁻¹L is bounded, which is the reverse direction of the equivalence, and it holds because
  g fixes infinity. For a g that moves infinity the step fails, and the proof uses it only for g from `four-point-diffeo.arcs`, which fixes infinity.
- <1>7: `twoArcDual` is the commutant of the union over exactly these arcs, disjoint from each of the two, as in `mem_twoArcDual_iff`. The case of no such arc is consistent.
- <1>8, <2>11: both algebras are symmetric in the two arcs, so the exchanged case gives the claim for (J₁,J₂) and not only for (J₂,J₁).
- <2>9: the hypotheses of `four-point-diffeo.arcs` are the boundedness and the disjoint closures of both pairs. All are available.
