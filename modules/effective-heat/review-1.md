# Review 1 of effective-heat

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.5. Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **Minor**, interface input `heat`. The literal summary drops $t\ge0$ and is false for negative times. With scalars $X=0$, $Y=1$, $\kappa=0$, $\varepsilon=1$, $t=-1$, it says $\ee-1\le-1$. Add the time restriction and explicitly state the common lower bound for both self-adjoint operators. The referenced output has these hypotheses, and $\langle1\rangle8$ satisfies them.
2. **Nit**, $\langle1\rangle5$. Put the two claims in the parent step's heading. Use $\RePart\ip{x}{Lx}\ge0$ in the second substep's positivity test.
3. **Nit**, interface input summaries. Spell out the finite-dimensional setting for the operator estimates. The `tnorm_norm` summary records the norm laws used here. The cited output also supplies adjoint invariance and domination of the operator norm.

## Checked

- Compared with L8 §2, equation (4), and the signed review at `d907147`. Taking $W$ as the polar identification and $D$ as the idle embedding recovers the source comparison. The type and statement of `heat_limit` both use the ambient dimension as the sufficient growth hypothesis. The finite estimate uses the complement dimension.
- Re-derived the intertwining identity from $TW=W(\adj{W}TW)$ and the exponential series. The orthogonal complement contributes the trace of the heat restricted to it. The band estimate uses the common floor $-(\kappa+\varepsilon)$, producing $t(\kappa/2+\varepsilon)$ in the exponent. Replacing the two embedding factors costs $\eta$ per side by the rectangular ideal property. The evolution estimate uses the unitary comparison and two embedding errors. The trace bound at $t/2$ controls the product in the limit.
- Tested each bound on 500 seeded complex Hermitian block systems in ambient dimensions 1–6 with randomly rotated reducing subspaces, contractions, and time of both signs for evolution. Also checked zero-dimensional spaces and zero time. No violation at the script's floating-point tolerance. For $T=\operatorname{diag}(0,2,2)$, $W=D=e_1$, $K_0=0$ and $\lambda=2$, the heat bound is attained by the complement term. Scalar band and contraction cases reached ratios about 0.999999995. The scalar evolution ratio approached one to within $4.2\cdot10^{-18}$. Mixing the idle map into an opposite-phase complement at $t=-1$ gave 0.998746073110 against $2\eta$. Reproduction script: `scratch/review-heat/check_bounds.py`.
