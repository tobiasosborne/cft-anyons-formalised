# Review 1 of plane-waves

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.5. Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **Minor**, interface type for `laplacian_eigen`. Write the seam as a local let or substitute its value in both shift terms. An optional binder in Lean would let the caller override this value. At $n=1$, $j=1/4$, overriding $\gamma$ with $1$ gives eigenvalue $0$ instead of $2$. The statement and proof both fix $\gamma=e^{-2\pi i j}$.
2. **Minor**, interface type for `onb`. The type displays the consecutive-label case. Include the arbitrary representatives from the statement or mark that part as a derived consequence. Step $\langle1\rangle4$ already proves it.
3. **Nit**, W11 comparison in the interface notes. Specify that $\varphi_q=\mathsf e^n_{-q}$ uses the same integer argument. Under literal reindexing of W11's sites $1,\ldots,n$ by $y\mapsto y+1$, the transported vector has the additional global factor $e^{-2\pi i q/n}$. Both conventions give the same eigenvalue and seam. This distinction matters when comparing phase-normalized vectors across sizes.

## Checked

- Compared W11 items 2 and 5 and Steps 3–6 with W42 §1 and the three database definitions. W42 has label $j$, quasi-periodic phase $\eta=e^{2\pi i j}$ and seam $\gamma=\bar\eta$. With $q=-j$, W11 has $\gamma=e^{2\pi i q}$ and shift eigenvalue $e^{2\pi i q/n}$.
- Checked the non-real twist $j=1/4$ by hand. With $z=e^{2\pi i j/n}$ and $\gamma=-i$, at $n=2$ the shift sends $(1,z)$ to $(z^{-1},1)$, and at $n=3$ it sends $(1,z,z^2)$ to $(z^{-1},1,z)$. The seam identity is $\gamma z^{n-1}=z^{-1}$. At $n=1$ the shift is $[\gamma]$, so the same eigenvalue formula holds and the Laplacian gives $2-\gamma-\bar\gamma$. Checked the antiperiodic and periodic cases and ran matrix checks at $n=1,2,3,5$.
- Re-derived both periods, the geometric sum for any integer label difference, and the basis conclusion by dimension. Verified the column proof of unitarity, the adjoint eigenvalue and the trigonometric identity for the Laplacian. The seam cofactor is the identity minor, including the empty determinant at $n=1$, and gives the determinant also at $\gamma=0$.
