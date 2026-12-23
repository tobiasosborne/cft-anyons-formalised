# Review 1 of localised-even-covariance

Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT

Read at commit 020bcfa6. No upstream row (briefs/goals-2026-12-23.md, ruling 1), so the statement was judged on its own. `localised-even-duality.haag` is under review elsewhere and was taken as given: ⟨1⟩10, and through (D2)
also ⟨1⟩15, rest on it.

## Findings

No blocker, no major, no minor.

1. **nit**, hypothesis (d) follows from (b) and (e): along the path of ⟨1⟩5 the set of s for which the sum of R at d_s is finite is open and closed, since the real-linear isometries onto h with a finite sum form a group, and it contains 0.
   It is harmless and convenient. Keep it.
2. **nit**, notation: S is a set of points of the circle in (a) and a subset of ℝⁿ in (e), and s is a parameter in (e) and a matrix in (f). No step mixes them.

## Checked

**Statement.** True, and the LaTeX agrees with the Lean type. For h = 0 the space H has dimension one and everything is a phase. Each sign is quantified as the proof uses it: in (c) one sign for all x in V(I'), in (e) one sign for each s,
the same for all x, in (f) one for each pair (g, s). In (f) the sign must depend on s, since s and −s have the same class. The second claim of (e) contains no sign, rightly, because the sum does not see one.

**Where the signs disappear.**
- ⟨1⟩1 to ⟨1⟩3: P_σ T implements σR and P_σ j = j, so implementers of R and of ±R agree on H up to a phase. Uniqueness is used for two implementers of the same map R, as `shale-stinespring.unique` asks.
- ⟨1⟩9: both fields get the same σ, and σ² = 1.
- ⟨1⟩11 and ⟨1⟩16: by ⟨1⟩3.
- ⟨1⟩12: the relative map gets the factor σ_{s₀}σ_s in both terms of each summand.

**Continuity with signs that jump** (⟨1⟩12, ⟨1⟩13). `implementer-continuity.continuous` is applied to T_s = σ_s R_{d_s}, which is strongly continuous by (e), and to its implementers P_{σ_s}W_{d_s}. No continuity of σ, of W or of R_{d_s} itself is
used. On the range of j the factor P_{σ_s} is the identity, so the matrix elements are those of Y(d_s). The data are arbitrary n, S and Φ, as the definition of projective continuity asks.

**The implementer of R_g is even** (⟨1⟩4 to ⟨1⟩6). Φ(s,t) = (1−s)t + sφ(t) has a positive t-derivative for 0 ≤ s ≤ 1, also at s = 1 because φ' > 0, and commutes with the shift. So d_s is in the group, d₀ = 1 and d₁ = g, and Φ is smooth on
all of ℝ¹ × ℝ. `implementer-continuity.connected` needs only the relative sums and one point with sum below 4; it does not need strong continuity, so the uncorrected family R_{d_s} is allowed. At s = 0 the sum is 0, because R₁ = ±1 by (b).
The bound 4 matters: computed for the reflection f ↦ 2Re⟨v,f⟩v − f, whose implementer c(v) is odd, the sum is exactly 4.

**The four clauses of `diffeomorphism-covariant-net`**, against text and Lean form.
- (i) (D1): R_g maps V(I) onto V(gI) by (a) and surjectivity, then `covariance`. (D2): (c) has the same hypothesis on the closure of the moved points; `even-algebra-rules.commutant` is used in its exact form; Haag duality for the
  complementary arc of I, whose complementary arc is I. (D3): ⟨1⟩3.
- (ii) ⟨1⟩13.
- (iii) `fixed-arc-implementers.commutant` needs a local Möbius net and projective local implementers of a group of homeomorphisms. Both are there, from (i) alone, so there is no circle.
- (iv) For every m: a matrix s in its class, g from `mobius-diffeo.mem`, the sign from (f), and W = Γ(u(s)), which fixes Ω and implements u(s). So the hypothesis on U applies to W and gives jU(m) = Wj, and ⟨1⟩3 gives Y(g) = zU(m).
  This holds for every element of the group, not only for rotations. u(−1) = −1 is not needed.

**Nothing special to one fermion.** The step from R_g to u(s) is hypothesis (f), not a rigidity of the localised spaces. V enters only through (a), (c) and the cited duality.

**Cited inputs.** `shale-stinespring.exists` needs (d) in the same form. The input types in the interface agree with the types of the outputs they name, and the cited references are exactly the declared inputs (compared by a script).
