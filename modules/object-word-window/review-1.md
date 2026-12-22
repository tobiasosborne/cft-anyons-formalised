# Review 1 of object-word-window

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.6. 2026-12-22.
Verdict: ACCEPT

## Findings

1. **Nit**, step <2>1 and the final remark. Write the rotated family as $v\circ\sigma^{-1}$ throughout so the singleton family is unambiguous. Say that the maps at $j$ and $j+M$ can differ by a full turn.

## Checked

- The Lean and LaTeX outputs agree on the signs, both endpoints of the cut, and the quantifiers. Positive rotation moves an old letter from $i$ to $i+1$, so the new letter at $i$ comes from $\sigma^{-1}i$. Turning back by $j$ instead gives $A_{\sigma^ji}$. For three cells at $j=2$ the turned order is $(2,0,1)$, including the seam. At $M=1$ the permutation is the identity and the turn-back map on the multiplicity space is $R_A^{-j}$. I checked both cuts with a nontrivial scalar full turn. The regrouping reduces to the unitors, and the scalar and its inverse cancel in the displayed formula.
- The two induction steps use `object-words.rotate` at the shifted families $A\circ\sigma^j$ and $A\circ\sigma^{j+1}$, respectively. Its index is $M-1$ and its category and half-braiding hypotheses are supplied. The inverse of its linear bijection preserves each trace form. Its intertwining identity quantifies over arbitrary morphisms, so this argument applies to complements of the letter projections as well.
- `object-words.split` applies by the dagger monoidal structure and $k+n=M$, including $k=0$ and $n=0$. Its unitary has the direction used in <1>2. Postcomposition with its adjoint preserves the morphism product used in the trace form. Both ingredients are chosen before the ambient site, its pairing and the letter morphisms. This supplies the window used for the L15 and L68 local terms.
