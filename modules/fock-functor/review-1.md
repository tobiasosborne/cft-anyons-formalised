# Review 1 of fock-functor

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.5. 2026-12-17.
Verdict: ACCEPT

## Findings

1. **Minor**, norm-bound paragraph of the prose. Replace the stale “not yet in the database” note with `\tref{mathlib-selfadjoint-eigenbasis}`, the blessed input used in step ⟨2⟩2 under ⟨1⟩6. The declared locator's source confirms the result. The repository check still requires a signature record for `LinearMap.IsSymmetric.apply_eigenvectorBasis` before landing.
2. **Nit**, proof opening and step ⟨1⟩1. Define the tuple notation for either underlying space. In ⟨1⟩1, say explicitly that the tuples take values in the underlying spaces whose exterior powers are \(V,W\).

## Checked

The interface extracts the degreewise Hilbert-space part of W10(1–2). The draft's input results give composition, identity and the coordinate minor formula. I re-derived the adjoint matrix equality with conjugate linearity in the first slot and extended it in both slots by spanning. The target wedge vector in the first slot extracts the coordinate with no conjugation on the coefficient. Inner-product preservation follows from the Gram formula, and the lifted inverse follows from the two composition identities.

For the bound, I checked the spectral theorem against `Mathlib/Analysis/InnerProductSpace/Spectrum.lean`. The symmetry shown in step ⟨2⟩1 is precisely its hypothesis. The eigenvalues of \(S^*S\) are real in \([0,\|S\|^2]\), so the wedge eigenvalues are products of \(p\) such numbers. The orthonormal expansion then gives the squared-norm inequality for every vector. The empty product is one even for the zero map, and in positive degree the estimate also covers an empty wedge basis or a zero target. Exact compound-matrix computations checked complex rectangular adjoints, products with adjoints, and coordinate inclusions as isometries, including dimensions zero and degree zero.

## Upstream discrepancy

**Blocker in W10(2) as written.** Its coisometry sentence asserts non-injectivity. With \(N=M=1\) and \(S=[1]\), the lift is the identity, which is injective. Even for \(M<N\), if \(B=0\) and \(i=1_{\mathbf{1}}\), the vacuum term gives \(V_S=1_{\mathbf{1}}\) for \(S=[1\ 0]\). The module's outputs concern the degreewise adjoint, minors, isometries, unitaries and norm bounds. I sent both counterexamples to the orchestrator for upstream reporting through the advisor.
