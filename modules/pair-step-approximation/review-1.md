# Review 1 of pair-step-approximation

Reviewer: GPT-6.2 Sol. Prover: unspecified in the module interface. Date: 2026-12-21.

Verdict: ACCEPT

## Findings

None.

## Checked

- Compared the two matrix conditions and the eventual norm estimate with `BinCircuit.hasSum_pair`, `BinCircuit.inner_pairOp`, L40 §2 and its review at `a19ec78`, and the interface audit. The finite target chart labels both child coordinates by the same alphabet, with the supplied enumeration for each cutoff. The order of conjugation matches the inner product that is linear in its second slot.
- In ⟨1⟩1–⟨1⟩4 and the three substeps, `hasSum_pair` gives unit norm and orthogonality for the restricted old columns. The projections on $G_j\times G_j$ exhaust the pair space strongly. For each fixed parent and column, the induction makes the correction coefficients tend to zero and the residual tend to the original unit column. Its norm tends to one, so eventual normalization gives the same limit. Taking a common threshold over the finite parent and column sets makes every residual nonzero. At every such cutoff the earlier normalized columns are exactly orthonormal by induction, so the projection subtraction gives zero inner product with each earlier column. The columns $(\delta_{00}\pm\delta_{11})/\sqrt2$ become dependent at the one-letter cutoff and orthonormal at the two-letter cutoff, which tests the zero-residual branch. For $d=0$ the output conditions on columns and input words are vacuous. For $d>0$, an empty target alphabet is incompatible with the diagonal sum at any parent and input letter.
- In ⟨1⟩5–⟨1⟩8, quotient and remainder by two give the inverse of the child indexing, including the last child $2n-1$. The sum of squared moduli of a product column factors on finite boxes, and these boxes contain every finite subset of assignments at some stage. Thus the product norm is the product of the norms. Telescoping the finitely many factors bounds each column error by the sum of the local column errors. Every new coefficient outside the full chart vanishes because one of the child pairs lies outside $G_j\times G_j$.
- In ⟨1⟩9–QED, $e'_j(e'_j)^*$ fixes those product columns. The norm on the finite input is bounded by the square root of the sum of squared column errors by Cauchy–Schwarz. This tends to zero without any uniform estimate on the ambient input. Pulling back coefficients uses the bijection with $G_j\times G_j$, so the finite `HasSum` and product matrix match the output. The positive tolerance is needed in general. In the remark's single-column example with $G_j=\{0,\ldots,j-1\}$, the component outside the target chart has norm $2^{-j}$.
- The module passed the database reference check and typeset with the shared preamble.
