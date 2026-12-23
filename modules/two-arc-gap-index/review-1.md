# Review 1 of two-arc-gap-index
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT

No blocker, no major, no minor. The statement is true and the type in `module.toml` says the same as the words.

## Findings
1. **nit**, notes of `module.toml`: "The commutant of the full gaps is smaller" should read "is contained in it". With strong
   additivity the two are equal.
2. **nit**, step <2>1 of <1>1, hint for Lean: that the complement of K is the closure of the complementary arc needs no coordinates.
   `coe_compl` gives $K^c=\mathrm{int}(\complement K)=\complement\overline K$ for every proper arc. Apply it to $K^c$ and use `compl_compl`.

## Checked
- **Statement.** By <1>1 the hypothesis on the union forces $K_1$ and $K_2$ to be the two gaps, one each. $K_1=K_2$ or an overlap is
  impossible. None of the four arcs has to be bounded. If $H$ has dimension one, all algebras are $\mathbb C$ and the claim is trivial.
- **<1>1.** Re-derived. The closure of $I_1$ and $I_2$ are nonempty, closed and disjoint, so their union is not connected.
- **<1>2.** `index-from-one-pair.main` asks only for `LocalImplementers`, the first clause of `IsDiffeomorphismCovariant`, and for one
  pair of bounded arcs with disjoint closures, which is `HasFiniteIndexPair`. It has no hypothesis on strong additivity, split or
  Haag duality. `twoArcDual` in Lean is the commutant of the bounded arcs that miss both arcs, as the proof reads it. So
  $\mathrm{twoArcAlgebra}\,I_1I_2\subseteq D\subseteq\mathrm{twoArcDual}$, in this direction. Every field of `IsNormalExpectation`, also
  normality on norm-bounded parts, passes from the larger algebra to $D$, and the constant is the same.
- **<1>3.** The matrix has determinant 1 and carries $r$ to infinity. $gK_1$ is an open set around infinity that misses $gI_1$ and
  $gI_2$, so infinity is in neither closure.
- **QED.** $U(g^{-1})A(gL)U(g^{-1})^*=A(L)$ by covariance, and conjugation respects bicommutant and commutant. This is what
  `index-from-one-pair.conj` asks for.
- **Circularity.** No module below this one has strong additivity in the type of an output.
