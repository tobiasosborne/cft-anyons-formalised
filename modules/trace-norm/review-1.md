# Review 1 of trace-norm

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.5. Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **Minor**, interface output `norm`. The literal type lists trace norm laws and domination of the operator norm. The statement also explicitly says that vanishing forces the operator to be zero. Include `traceNorm X = 0 ↔ X = 0` or label it as a consequence of domination and `traceNorm 0 = 0`. Step $\langle1\rangle7$ already gives the result.
2. **Minor**, proof preamble and $\langle1\rangle11$. Justify rectangular trace cyclicity from the trace formula, or cite it through a database entry. In orthonormal bases of $H$ and $K$, each trace sums the same products $C_{ij}D_{ji}$ over the two index sets. Trace linearity and the adjoint-conjugation identity likewise follow from the diagonal formula.
3. **Nit**, $\langle1\rangle3$ substep $\langle2\rangle1$ and the prose eigenvalue paragraph. Use $\RePart\ip{x}{\adj{X}Xx}$ in the positivity test and $\RePart\ip{v_i}{Tv_i}$ for the real eigenvalue. In the prose duality paragraph use the database's `\abs` macro for the absolute value of the diagonal sum.

## Checked

- L8 §2 at `d907147` uses the trace ideal estimate to put the trace norm on either heat factor. The interface proves the rectangular form needed for the isometric embeddings.
- Re-derived the singular-value formula using the positive square root of $\adj{X}X$. The equality witness sends the orthonormal family $s_i^{-1}Xv_i$ for $s_i>0$ back to $v_i$ and kills its orthogonal complement. The rectangular ideal proof applies duality on $H$ and then on $K$, with the test operator $BYA/(\norm{A}\norm{B})$ on $K$. Verified the homogeneity, adjoint, positivity and definiteness arguments, including the zero-factor case.
- Checked the eigenbasis citation against pinned Mathlib's `LinearMap.IsSymmetric.apply_eigenvectorBasis` and the square-root convention against `CFC.abs`. The zero space and zero operator give empty or zero sums. For unequal dimensions, $A(1)=e_1$, $B=e_1^*$ and $X=(3i)$ give equality in the ideal bound on $H=\CC^2$, $K=\CC$.
