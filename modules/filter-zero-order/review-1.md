# Review 1 of filter-zero-order

Reviewer: GPT-6.2 Sol (high). Prover: Claude Opus 5.5 (high).
Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **Minor**, `module.toml`, `staggered.type`. It gives the eventual upper bound alone. Bind the real staggered summand as `τ N` and use `(∃ K : ℝ, ∀ᶠ N in atTop, 0 ≤ τ N ∧ τ N ≤ K * (N : ℝ) ^ (4 - 2 * (m : ℤ))) ∧ (3 ≤ m → Tendsto τ atTop (𝓝 0))` to expose the sign and convergence in the Lamport statement. Step ⟨1⟩3 proves all three claims.
2. **Nit**, normalization and Lean evaluation. Write \(\kappa_N=N/(2\pi)\) in the statements so the denominator is explicit. Write `LaurentPolynomial.eval₂ (RingHom.id ℝ) (1 : ℝˣ) W` and the corresponding expression at `(-1 : ℝˣ)` for the evaluation hypotheses in `necessary.type`.

## Checked

- Compared both outputs to R17 §2 items 1–2 and §3 Steps 4–5, including the review at `213a115`. The weaker target \(F_{N,2}\not\to0\) suffices for the stated contradiction. The necessary output's interface has the same eventual hypotheses and the same divisibility conclusion.
- Re-derived ⟨1⟩1–⟨1⟩4. Intersect the eventual chain hypotheses with \(N\ge3\), then choose \(A_N,B_N\) for each size on that tail. The first-moment output gives the same pair for every fine index, so the two branches use \(v_{N,k}\) and \(1-v_{N,k}\) with common coefficients. The prefactor is \(a^2N^4/(16\pi^3)\). The coefficient sum of \(V\) bounds its evaluations on the unit circle, making the staggered upper bound valid for each fixed \(k\), including \(k=0\) and \(m=0\). Clearing negative powers by a monomial gives the ordinary polynomial factor test at \(-1\).
- Re-derived ⟨1⟩5–⟨1⟩8. For \(k=1\), \(N^2v_{N,1}\ge1\) and the two scalar factors are bounded away from zero eventually by \(W(1)=2\), \(V(-1)\ne0\) and \(a\ne0\). The sum of the two nonnegative terms tends to zero, so division gives the two limits for the affine expression. For \(e=4-2m\in\{0,2\}\), the ratio \(N^{e-2}\) is bounded by one. Rescaling the smooth limit and subtracting gives \(N^eB_N(1-2v_{N,1})\to0\). Hence \(N^eB_N\to0\) and \(B_N\to0\). Boundedness of \(N^2v_{N,1}\) then gives \(N^2A_N\to0\). The same pair \(A_N,B_N\) gives both limits at \(k=2\) since \(N^2v_{N,2}\) and the two scalar factors are bounded. The lower-bound threshold is for \(k=1\) only, and the staggered estimate fixes \(k\) before bounding its prefactor.
