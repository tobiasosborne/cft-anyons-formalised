# Review 1 of sector-site-form
Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.6. 2026-12-22.
Verdict: ACCEPT

## Findings

1. **Nit**, step <1>1. Name the stage algebra equivalence when viewing $x$ as an operator on the Hilbert sum. The density argument then applies directly to the image of $x$ under that equivalence.

## Checked

- In <1>4 the quantifiers of `site-spin-lift.gate` give one element of the stage arc algebra before quantifying over punctures. Its block after transport through the stage algebra equivalence is the stage puncture projection. Take $a=1,2$, $l=N-a$, $a_1=am$, $l_1=(N-a)m$ and the residue of $jm$ in $\mathbb Z/M\mathbb Z$. The lift applies to both gates for arbitrary letter morphisms. It supplies naturality and boundedness over the entire puncture family, as required for the common local Hamiltonian of L68.
- Positive $m$ makes $M$ nonzero. Together with $N\ge3$ it makes $2m<M$, the strict length bound for `stage-algebra.mono`. At $j=N-1$ the long run is the last block followed by the first, and the short run is the last block. For $N=3$ I checked the long seam runs $(2,0)$ at $m=1$ and $(4,5,0,1)$ at $m=2$. The same inclusion works for every start.
- The nested standard solution and the standard puncture solution meet `ring-locality.adjoint` at both arc lengths. `sparse-program.energy` supplies self-adjoint programs, and `sector-clock-local.terms` applies without orthonormality. Unitary regrouping identifies each block of $x_j$ with the corresponding sum of self-adjoint arc operators. Joint faithfulness of the blocks proves self-adjointness in the stage algebra and also proves uniqueness.
- `sparse-program.shift` takes the supplied bin-shift identity and operator commutation and gives the exact pointwise commutation needed by `sector-clock-local.period`. The regrouping intertwines $U_X$ with $U^m$ by `ring-of-blocks.rotation`. Taking powers gives $U^{Rm}$. At $m=0$ the regrouping and rotation citations still apply, and the claimed commutation is with the identity. Both cited `sector-clock-local` outputs match their uses. That module is currently open and precedes this one in acceptance order.
