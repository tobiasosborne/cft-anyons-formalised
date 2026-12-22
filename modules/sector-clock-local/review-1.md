# Review 1 of sector-clock-local
Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.6. 2026-12-22.
Verdict: ACCEPT

## Findings

1. **Minor**, final remark. `ring-locality.commute` is already declared, and `ring-locality.plain` is absent from the interface. Use the declared disjoint-arc result where applicable, or keep the tensor-factor argument and correct the remark. If Lean uses `plain`, declare that output before importing it.
2. **Nit**, step <1>7 and the corresponding prose. With the convention that $gf$ applies $f$ first, say each summand starts by applying a letter-pair adjoint on the right. Identify the terminal-unit insertion in “Cells” with the registered `letter-pair`.

## Checked

- The local adjoint calculation works for arbitrary letter morphisms. In the program matrix the input is $x$ and the output is $y$. Self-adjointness of $K_q$ gives the conjugate transpose identity.
- The bend is natural in the untouched $N-1$ factors. After recutting at the gate and reducing the relative cell index modulo $N$, the two-cell gate is annihilated on both sides by the unused projections on its own two factors. Every other unused projection acts on a separate factor. For $N=2$ the recut tests just the two factors of the gate. For $N=3$ it also tests the sole complementary factor. I checked wrapped bonds in both sizes with a sign on the wrapping grade-one letters. The argument compares each gate to a one-cell projection, so overlap between two bonds requires no additional identity.
- With the source and target payloads indexed by the same ordered pair of registers, different triples $(q,\alpha,\beta)$ give orthogonal source copies and orthogonal target copies, including trials with the same mark object. Thus $h^*h$ is the source projection and its complementary projection gives the norm certificate with $c=1$. For the program, compressing $K_q$ along the shifted inclusion gives the matrix bound even when $K_q$ sends allowed payloads out of their span. The program certificates combine across orthogonal trial letters, and $\kappa(1-\Theta)$ supplies the complement. I checked both certificates in finite matrices with two trial labels and program leakage outside the payload span.
- The arc norm citation takes a certificate for $c^2I-B^*B$, with the corresponding diagrammatic composition in Lean. The common kernel reduces to $N$ indices for `unused-sector.union`. The two nonnegative terms can be dropped, leaving a loss at most $N^{40}(2N+1)+2N^6\le 4N^{41}\le N^{108}/2$ for $N\ge2$. The checks at $N=2,3$ give $Z=19/16,86/81$, respectively.
- The shift and periodicity outputs advance the start by $+R$ and reduce modulo $N$. At the resulting cell $t'$, the readout shift is $S_N^{t'+1}=S_N^R S_N^{t+1}$ even across the seam. This recovers the conjugated readout of L68 §1. I checked a period-two example at $N=4$ with distinct consecutive cell matrices.
