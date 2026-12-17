# Review 1 of lattice-annulus

Reviewer: Opus 5.5. Prover: GPT-6.2 Sol. Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **nit**, step <1>2: in $b_{[j]}=B_{[j]}$ the same subscript means a residue class on the left and the arc operator at the integer $j$ on the right. Write $b_{\bar\jmath}=B_{[j]}$, with $\bar\jmath$ the class of $j$.

## Statement

Both outputs agree with `type` and `statement` in the interface.

- `setting`: unitarity of $U$, then one family $b$ on $\mathbb Z/M$ with $b_j=B_{[j]}$ for every integer $j$, self-adjointness, $b_{j+1}U=Ub_j$, and commutation for disjoint arcs. $k=0$ and $k=M$ are allowed.
- `twist`: any $\omega\in\mathbb C$ with $\omega\tau=1$, where $\tau$ is the inverse twist. Simplicity of $z$ is not assumed, and neither is $|\omega|=1$.
- Against the source: this is the part of Step 5 that gives $B_{j+N}=B_j$, self-adjointness of $B_j$ and $U^N=\omega_z$. Nothing identifies $\tau$ with the inverse of the ribbon twist.

## Step by step

- **<1>1, correct.** Isometry with second argument $U^{-1}g$ gives $\langle Uf,g\rangle=\langle f,U^{-1}g\rangle$, so $U^*=U^{-1}$ and $U^*U=UU^*=1$. This holds on the zero space too.
- **<1>2, correct.** Two representatives differ by $qM$ with $q\in\mathbb Z$. Iterating $B_{[j+M]}=B_{[j]}$ in both directions shows that the choice in $0,\dots,M-1$ gives the value at every integer.
- **<1>3, correct.** $\langle B_{[i]}f,g\rangle=\langle f,(B^\dagger)_{[i]}g\rangle=\langle f,B_{[i]}g\rangle$. If $i$ represents $j$, then $i+1$ represents $j+1$, and `shift` gives $B_{[i+1]}U=UB_{[i]}$.
- **<1>4, correct.** The arc depends only on the class of the start, so `commute` applies with $m=m'=k$ and $S=T=B$. For $k=0$ all arcs are empty and the operators are scalars. For $k=M\ge1$ no two arcs are disjoint, so the claim is empty.
- **<1>5, correct.** In the order "first $\tau$, then $U^Mf$": $U^Mf=(U^Mf)(\omega\tau)=\omega\,((U^Mf)\tau)=\omega f$. This matches the type of the power input, `inverseTwist ≫ U^M f = f`. Reading maps as bounded operators preserves powers and scalars, as stated at the start of the proof.
- **QED, correct.** <1>1 to <1>4 give all clauses of `setting`.

The hypotheses of every input are met: unitary half-braiding, standard solutions of $a$ and $Y$, and $M\ge1$ where the input needs it.

## Checked

Every step was derived independently. In the $\mathrm{Vec}_{S_3}$ model of the review of ring-locality, $U$ is unitary and $U^M=\omega1$ with $\omega\tau=1$ to $10^{-14}$ for $M=1,\dots,5$. There $a$ is reducible and $\omega=\mathrm e^{-2\pi\mathrm i/3}\neq1$, so a wrong order or sign would show.
