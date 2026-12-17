# Review 1 of exp-perturbation

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.5. Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **Minor**, interface outputs `unitary` and `trace_mono`. The literal `unitary` type omits the finite-dimensional hypothesis in the statement and used in $\langle1\rangle8$. Add `[FiniteDimensional ℂ H]`. The literal `trace_mono` type has only the Loewner-order formulation. Mark the norm-distance formulation as a corollary, as proved in $\langle1\rangle7$, or expose it in the type.
2. **Minor**, interface input `tnorm_dual` and $\langle1\rangle10$ substep $\langle2\rangle4$. The input summary gives a maximum of absolute values. The proof uses a witness with trace equal to the nonnegative real trace norm. State that witness explicitly, as in the referenced output. It also follows from the maximum by multiplying a maximizer by a unit scalar.
3. **Nit**, $\langle1\rangle4$ and $\langle1\rangle6$. Where an inner product enters an ordered comparison, use its real part explicitly. Defining $a_i=\RePart\ip{v_i}{Yv_i}$ also makes the domain of the scalar exponential inequality explicit.

## Checked

- Compared L8 §2 and its signed review at `d907147`. The weighted scalar exponential inequality gives the needed trace comparison from the Loewner hypothesis. Pairing the differentiated product with a functional and applying the scalar mean value theorem gives the same split-time bound as the source's Duhamel integral.
- Re-derived the derivative from the two eigenbases, including its sign and the factor $\zeta$. Each half of the interval leaves exactly $t/2$ of time on the operator-norm factors. The half with the $X$ trace adds the factor $\ee^{t\varepsilon/2}$ by trace monotonicity. The comparison of the two bounds uses $t\varepsilon\ge0$, with no sign restriction on $\kappa$. For real-time evolution the unitary norms remove both exponential factors, and the argument with $\abs{t}$ covers either time orientation.
- Tested `heat` on 500 seeded complex Hermitian pairs in dimensions 1–6, including zero time, signed spectral floors and perturbations of varying size. No violation at the script's floating-point tolerance. The largest random ratio of left to right was 0.99999886. The scalar case $X=0$, $Y=\varepsilon=10^{-8}$, $\kappa=0$, $t=1$ gave a ratio of about 0.999999995 at 60-digit precision. Also checked dimension zero. Reproduction script: `scratch/review-heat/check_bounds.py`.
