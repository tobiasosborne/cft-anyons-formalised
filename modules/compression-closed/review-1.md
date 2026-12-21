# Review 1 of compression-closed

Reviewer GPT-6.2 Sol. Prover unspecified. 2026-12-21.

Verdict **ACCEPT WITH MINORS**.

## Findings

1. **Minor**, ⟨1⟩1, ⟨1⟩4 and ⟨1⟩5 and the corresponding prose. Cite the coefficient characterization of WOT for the closed equations, the continuity of compression and the finite-coefficient neighborhoods. Cite Cauchy–Schwarz for the coefficient norm estimates.

## Proposed database entries

- The matrix-coefficient convergence and continuity characterization in `Mathlib/Analysis/InnerProductSpace/WeakOperatorTopology.lean:47,71` and the coefficient bound `norm_inner_le_norm` in `Mathlib/Analysis/InnerProductSpace/Basic.lean:454`. These are the same proposed entries as in the `wot-compact-ball` review.

## Checked

- With $N=T'$, adjoint closure of $T$ gives adjoint closure of $N$, and $P=JJ^*\in T$ gives commutation with $P$ on $N$. The coefficient equations prove WOT and norm closedness. The compression is a unital star homomorphism of C*-algebras, since $PY=YP$ and $PJ=J$ give multiplicativity on $N$. The resulting bicommutant equation has the direction and carrier in `main.type`.
- The successive differences in the norm-closure argument have summable norms and bounded lifts. The resulting series converges in $N$ and maps to the target, as needed for the closed star subalgebra hypothesis of `kaplansky-density.selfadjoint`.
- The image of the unit ball of $N$ is WOT compact and closed. Kaplansky applies to every self-adjoint contraction in the bicommutant of the image, including an empty finite vector list. Each approximant has a unit-ball lift, so the contraction belongs to the range. Scaling real and imaginary parts covers the whole bicommutant. This gives the range property used in L42 §3, including the case where the codomain Hilbert space is zero.
