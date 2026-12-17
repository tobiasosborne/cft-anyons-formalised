# Review 1 of annulus-heat

Reviewer: Opus 5.5. Prover: GPT-6.2 Sol. Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **nit**, steps <1>8 to <1>10: the inputs use the integer power $U^l$ in the unitary group, and the definition of the annulus operator uses the integer power of the linear equivalence. They agree for $l<0$ because reading maps as bounded operators preserves inverses. Add half a sentence in <1>8.

## Statement

All nine outputs agree with `type` and `statement` in the interface. The hypotheses are separated correctly.

- `vacuum` assumes no $z$ and no pairing of the unit. `spin` uses no ring data. `sectors` does not assume $B=B^\dagger$. `local` assumes only exact pairings and allows $M=0$. `factorisation` alone needs $k\ge1$ and $M>2k$.
- The case $v=0$, which the types allow, is included with generator $0$. In `semigroup` and `factorisation` $t$ may be negative, and `norm` has $t\ge0$.
- In `factorisation` the quantifiers are "there is $c$, for all enumerations $w$, for all $v,t$", as in the type. The scalar factor stands outside the power $q$ in both.
- Against the source (A2 items 2 to 5): $E_{\rm vac}$ is the least eigenvalue for the trivial puncture, the heat generator and the phases have the same signs, and $p=2k-1$ colours replace $p\le2k-1$. Positivity of the generator and bounds uniform in $M$ are not claimed.
- Nothing identifies the inverse twist with the inverse of the ribbon twist.

## Step by step

$E$ is the vacuum energy, $D$ the generator, $H$ the Hamiltonian and $\alpha=tM/(2\pi v)$.

- **<1>1, correct.** The zero bond is self-adjoint and $U$ does not depend on the bond, so $U$ is unitary for arbitrary $B$. For $B=B^\dagger$, $\sum_{x\in\mathbb Z/M}b_x=\sum_{j=0}^{M-1}B_{[j]}$ by the bijection of residues with $0,\dots,M-1$.
- **<1>2, correct.** The input needs $U$ unitary, $b_j$ self-adjoint and $b_{j+1}U=Ub_j$. `setting` gives all three.
- **<1>3, correct.** $D=\frac{M}{2\pi v}(H-E)$ with both numbers real. The coefficient is $0$ at $v=0$. Self-adjointness and commutation with $U$ pass to real combinations with $1$.
- **<1>4, correct.**
  - The half-braiding of the unit object is first $\lambda_X$, then $\rho_X^{-1}$. This is Mathlib's `tensorUnit_β`, and it is unitary. Its underlying object is the unit, and standard-duals-exist supplies a dual and a standard solution, so <1>2 applies.
  - On a nonzero finite-dimensional space a symmetric operator has an orthonormal eigenbasis with real eigenvalues $\lambda_i$. If $Hx=\mu x$ and $x_i\ne0$, then $\mu=\lambda_i$. So the set of real eigenvalues is finite and nonempty and its infimum is its least element.
  - The set in the definition of $E$ uses only the linear map, so the chosen dual does not matter. For the zero space the set is empty and $E=0$. That value is a convention and is not claimed to be an eigenvalue.
- **<1>5, correct.** $\omega=\mathrm e^{\mathrm i\arg\omega}$ as $|\omega|=1$, and $2\pi s_0=\arg\omega$.
- **<1>6, correct.** `twist` with $\omega=\mathrm e^{2\pi\mathrm is_0}$. No condition on $B$ enters.
- **<1>7, correct.** All clauses are those of the input with $s=s_0+m$. The clause on operators commuting with $U$ is applied to $H$, which is where $B=B^\dagger$ is used.
- **<1>8, correct.** The input needs $D$ self-adjoint and $DU=UD$, both from <1>3. See the nit for $l<0$.
- **<1>9, correct.** The input allows an arbitrary operator as generator, so self-adjointness of $B$ is not needed, and unitarity of $U$ comes from the zero bond. $\mathrm e^{-tD}=A(t,0)$ since $U^0=1$.
- **<1>10, correct.** Self-adjoint $D$, least point $m$ of the real spectrum and $t\ge0$ are exactly the hypotheses of the input. The existence of $m$ is a hypothesis, so a zero space does no harm.
- **<1>11, correct.** $T\mapsto r(T\otimes1)r^{-1}\mapsto P\mapsto U^jPU^{-j}$ is linear, unital and multiplicative, since $P_{Q}P_{Q'}=P_{QQ'}$ for "first $Q'$, then $Q$". Only invertibility of $U$ is used, which holds for any exact pairing, and $U=1$ for $M=0$.
- **<1>12, correct.** Every partial sum of $\sum_n(sB_{[j]})^n/n!$ is the image of the same partial sum in $\mathrm{End}(Y^{\otimes k})$. The range is finite-dimensional, hence closed, so it contains the limit. The trace form is positive definite for any exact pairing of $a$ by the conjugate equations, so the Hilbert space exists without standardness.
- **<1>13, correct.** $c$ comes from `layers` and depends only on $M,k$. $X_j=-\alpha b_j$ commute for disjoint arcs, $\sum X_j=-\alpha H$, and $q^{-1}X_j=-\frac{tM}{2\pi vq}B_{[j]}$. At $v=0$ both sides are $0$. The order inside a layer and of the layers is the one of the input, for every enumeration.
- **<1>14, correct.** $-tD=-\alpha H+\alpha E\,1$, the summands commute, so $\mathrm e^{-tD}=\mathrm e^{\alpha E}\mathrm e^{-\alpha H}$. The scalar $\mathrm e^{\alpha E}$ does not depend on $q$ and multiplies the limit. The sign agrees with the source.
- **QED, correct.** <1>3, <1>4, <1>5, <1>7, <1>8, <1>9, <1>10, <1>12 and <1>14 are the nine outputs.

## Checked

Every step was derived independently, and the Mathlib names cited exist with the meaning used.

Numerical model: $\mathrm{Vec}_{S_3}$ as in the review of ring-locality, with $k=2$, $M=5$, a random self-adjoint $B$, $v=1.3$ and $s_0=-1/3$. The puncture space has dimension $341$, and $E$ is computed on the separate vacuum space.

- $[D,U]=0$, $U\Pi_s=\mathrm e^{2\pi\mathrm is/M}\Pi_s$, $\sum_s\Pi_s=1$ and $\|A(t,3)\|=\mathrm e^{-t\min\operatorname{spec}D}$ hold to $10^{-14}$.
- Control: for $s\notin s_0+\mathbb Z$ the averaged operator is not a projection.
- The layered product with three layers and reversed order inside the layers has relative error $2.5\cdot10^{-2}$, $2.5\cdot10^{-3}$, $2.5\cdot10^{-4}$ at $q=10,100,1000$ for $t=0.4$, and about the same for $t=-0.4$. This confirms the limit and the scalar factor $\mathrm e^{\alpha E}$.
