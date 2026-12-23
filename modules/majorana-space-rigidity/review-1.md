# Review of majorana-space-rigidity
Module: majorana-space-rigidity. Commit of the reviewed text: 7ed37e70 (worktree space-rigidity).
Reviewer: Claude Opus 5.6 (high). Date: 2026-12-23.
Verdict: ACCEPT

## Findings
None.

## Checked
- Statement. True as stated, and the Lean type says the words. T is a bounded complex-linear map, no isometry and no invertibility is assumed. T = 0 and negative scalars are covered (a is any real number).
- Every set S. The hypothesis is applied only to S = {point(t) : t in A} and its complement for a Borel set A. For these, "vanishes for almost every t off S" is the statement for A, because t ↦ point(t) is injective on R/Z. So the quantifier over non-measurable S makes the hypothesis stronger than needed, and it is never used for them. The user of the module must supply the hypothesis for all S.
- Periodic form. From conj f = e^{2πit} f: f^(-1) = ∫ e^{2πit} f = conj f^(0) = x_0/√2, so conj f^(-1) = conj(x_0)/√2. With x_n = √2 conj f^(n), (M_q x)_0 = (x_1 + conj x_0)/2 and (M_q x)_n = (x_{n-1} + x_{n+1})/2 for n ≥ 1. The signs and the index shift are right.
- <1>4: the integer part of N cos(2πt) runs over -N..N, both ends included, so the sum with 2N+1 terms covers all t.
- <1>7, <1>8: K(ix) = -iKx, so M_q(iy) = i(L-K)y. The separation of the linear and antilinear parts needs only T(ix) = iTx.
- <1>9: T δ_0 = conj(a) δ_0 and the coordinate at 0 give a real. <1>10 is a correct two-term recursion from δ_0 alone.
- The remark (real-linear counterexamples M_p) is correct.
