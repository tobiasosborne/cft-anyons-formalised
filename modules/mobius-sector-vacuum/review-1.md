# Review 1 of mobius-sector-vacuum
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT
## Findings
1. **nit**, conventions, steps 1.2 and 2.2: `mobius-cover-rotation`, `net-mobius-rotation` and `locally-normal-family` are declared inputs
   and are used here, but `lamport.tex` never cites them. Cite them at $\rho(x)$, at $\NetRot{\theta}$ and in step 2.2.

No blocker, no major, no minor.
## Checked
**Texts**, by a script, up to white space: the type of `vacuum` is the approved `LocalMobiusNet.isMobiusSector_vacuum` with the variables
written out; the statement in `lamport.tex` is the one of the interface; the Lean forms of the definitions are those of the approved file.

**The statement in Lean.** I proved it in full from the approved definitions, along the steps of the paper proof
(`scratch/mobius-sector-vacuum-review/Check.lean`, not tracked). `#print axioms` gives only `propext`, `Classical.choice` and `Quot.sound`.
The proof of `toMobius_rot` is copied from the branch of the definitions; the rest is mine. So the statement is true as typed.

**The points of the task.**
- Sign and factor (1.2, 1.3): `rot x` has the matrix of `mobiusRot (2πx)`, since $\theta/2=\pi x$. With $\theta=2\pi x$ the factors
  $\ee^{2\pi\ii nx}$ and $\ee^{\ii n\theta}$ agree, with the same sign, in both directions.
- Whole numbers (1.4, 1.5): `rot 1` has the matrix $-1$, which is central, so $V$ of it is $\one$ and $\ee^{2\pi\ii a}=1$. The field
  `positiveEnergy` of the net then excludes $n<0$. It is a condition on eigenvectors for negative integers, which is what is used.
- Continuity (1.1): the topology of the cover is induced by $(g,f)\mapsto(g,f(0))$, so the first coordinate is continuous, and $\NetMobius$
  has the quotient topology.
- The sum (2.9): the function vanishes off the image of the injection $\NN\to\RR$, so summability over $\RR$ and over $\NN$ is the same.
  Finite dimension is needed for every real $a$, and 2.8 gives it.
- Irreducibility (2.4): `IsIrreducible` says that the commutant of the union of all $A(I)$ is in $\CC\one$. With $\pi_I(a)=a$ this is the
  field of `mobius-sector`.
- The remaining fields hold by definition with $W=\one$. $H\ne0$ because the vacuum has norm one.

**Degenerate case.** Trivial net on $\CC$: $K_0=\CC$, all other weight spaces are zero, weight $0$, and the heat sum is $1$.

Not checked: the remark in the notes that irreducibility is equivalent to uniqueness of the vacuum. It is not used.
