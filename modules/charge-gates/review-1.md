# Review 1 of charge-gates

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.6 (xhigh). 2026-12-22.
Verdict: ACCEPT

## Findings

1. **Minor**, prose, the induction step. After proving commutation with odd-slot unitaries, add that every bounded operator is a linear combination of unitaries and placement is linear, as in Lamport step $\langle 2\rangle 3$ under $\langle 1\rangle 8$.

## Checked

The interface, Lamport statement and M10 give one function $P$ of the stage-$k$ configuration, with the same intertwining direction, exterior inequalities and dependence on the two ends of the cyclic label range. The recursion used in the proof agrees with the Lean definition of `cutGates` and gives the circuit and label bound used in the exterior comparison in `briefs/l68.md` §2.3.

Within each parity the pairs are disjoint, including the seam pair $(N_k-1,0)$. At $N_k=2$ each layer has a single gate and the order still matters. The product in Lean is odd times even, so even acts first. Commutation on each of two slots determines commutation with the pair placement by normality and agreement on simple tensors. This lets the disjoint gates whose pairs miss the support cancel. The other gates enlarge the cyclic range by at most one per layer. At stage 0 the only relevant even gate is at cut 0, with new transition $W_{0,0}$. The odd gates use only the retained $x_i-x_0$. Conjugating by the tensor power of $R(x_0)$ preserves slot support and uses the already retained coordinate $x_0$.

At refinement, the fill identity applies to the even injection and the unit vacuum vector. On an even slot, extension preserves the old commutation by multiplicativity. Conjugation by an odd-slot unitary agrees with extension on every old placement, so uniqueness applies, and the linear span of unitaries gives commutation with every bounded odd-slot operator. Only insert pairs indexed by $i\in\Lambda_{N_k}(t_k+2)$ can then contribute. Agreement on the finer range gives agreement on their odd coordinates and on every even coordinate needed for the moves and the old $P$. Both $2i$ and $2i+1$ lie in the finer range with $t_{k+1}=2t_k+4$. The cyclic inequalities cover overlap of the two ends, including the case in which they exhaust the labels. I also enumerated the support bounds for even $m=2,4,\dots,200$ through stage 6.
