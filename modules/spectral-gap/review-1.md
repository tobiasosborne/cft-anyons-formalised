# Review 1 of spectral-gap

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.5. Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **Minor**, interface types `commute`, `norm_le` and `count`. The literal fields give commutation alone, the vector norm bound alone, and threshold equality with a dimension count. The statements also give invariance of both subspaces, the operator-norm bound, and the absence of eigenvalues in the open gap with the count interpreted by multiplicity. These are consequences of the typed conclusions using projection identities and the spectral-subspace definition, with proofs in the draft. Include them in the types or identify them explicitly as derived statements.

## Checked

- Compared the statement with L8 §2 and the linked review at `d907147`. The dimension count replaces min–max using the two complementary form bounds. The abstract statement allows the reference subspace to mix the eigenspaces of the operator.
- Checked the eigenbasis citation in pinned Mathlib and re-derived both coordinate-support descriptions, invariance, commutation, the strict form inequality on the complement, and the norm estimate from the squared diagonal expansion.
- Re-derived the dimension count using the injections from the reference subspace into the low spectral subspace and from the low spectral subspace into the reference subspace, each by orthogonal projection. Nesting and equal dimensions fix the threshold subspace, so an eigenvector with eigenvalue in the open gap would belong to both the low subspace and its complement at the left endpoint. Diagonal expansion then yields the upper-band form bound. Repeated eigenvalues are counted by the number of basis vectors in their eigenspace.
- Checked the empty space and the two extreme reference subspaces. For the non-invariant line spanned by the first coordinate in the real symmetric matrix `[[0,1],[1,2]]` acting on the complex plane, the form endpoints are 0 and 2, the eigenvalues are $1\pm\sqrt{2}$, and the low dimension is one throughout the stated threshold interval.
