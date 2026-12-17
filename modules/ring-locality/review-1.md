# Review 1 of ring-locality

Reviewer: Opus 5.5. Prover: GPT-6.2 Sol. Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **nit**, statement of `plain`: it says "transported to $Y^{\otimes M}$" without naming the regrouping. The type uses $r_{l,m+p}(1\otimes r_{m,p})$, and step <1>3 says so. Name it in the statement too.

## Statement

All five outputs agree with `type` and `statement` in the interface, quantifier by quantifier.

- `shift` assumes only an exact pairing of $Y$. `plain` adds the unitary half-braiding and standardness of $Y$, with no pairing of $a$. The other three use all hypotheses.
- $M=0$ is allowed in all outputs except `commute`. $j$ runs over $\mathbb Z$.
- Against the source (A2 item 1 and Step 5): rotation of the algebras is `shift`, plain action off the seam is `plain`, dependence on the arc only is `periodic` for $m<M$, and `commute` covers two different lengths. The shift of the numbering by one is recorded in the notes. The full arc $m=M$ is an extension, and nothing is claimed there beyond `periodic`.
- Nothing identifies the inverse twist with the inverse of the ribbon twist.

## Step by step

Here $P_Q$ is postcomposition with $Q$.

- **<1>1, correct.** $T_{[j+h]}=U^{h}(U^jP U^{-j})U^{-h}$. At $h=1$, right multiplication by $U$ gives `shift`. Only the linear equivalence $U$ is used, also for $M=0$.
- **<1>2, correct.** Let $c=r_{M-1,1}(1\otimes\rho_Y^{-1})$, so that $U^{-1}f=c\,L_Yf$, which is `ringRotation_succ_symm_apply`. Covariance with $S=1_Y$, $T=W$ gives $L_Y((1_Y\otimes W)f)=(W\otimes1_Y)L_Yf$. Hence $U^{-1}P_{1\otimes W}=P_{c(W\otimes1)c^{-1}}U^{-1}$ and $P_{1\otimes W}=U\,P_{c(W\otimes1)c^{-1}}\,U^{-1}$. This is the stated direction: $U$ moves a free last cell to the front. The input needs the unitary half-braiding and standardness of $Y$, and both are assumed.
- **<1>3, correct.**
  - Base $l=0$: $m+p=M=m+n$ forces $p=n$, $r_{0,M}$ is the left unitor, and its naturality removes $1_{A_0}$. For $M=0$ all lengths vanish.
  - Step: $(l+1)+(m+p)=M$ is $l+(m+(p+1))=M$, so the hypothesis applies with the same $n$. Under $c_p=r_{p,1}(1\otimes\rho_Y^{-1})\colon A_p\otimes Y\to A_{p+1}$, $1_{A_{p+1}}$ is $1_{A_p}\otimes1_Y$. Two uses of `tensorPowIso_assoc`, with $(m,p,1)$ and $(l,m+p,1)$, turn the operator at $l$ into $c(W\otimes1_Y)c^{-1}$. Then <1>1 and <1>2 give $P_{1_Y\otimes W}$.
  - Since $r_{l+1,m+p}=(1_Y\otimes r_{l,m+p})\alpha$ and $\alpha$ carries $1_{Y\otimes A_l}\otimes X$ to $1_Y\otimes(1_{A_l}\otimes X)$, this is the required transport at $l+1$. Blocks of size $0$ need no separate case, because `tensorPowIso_assoc` covers them.
- **<1>4, correct.** The input reads $(U^Mf)\tau=f$ with $\tau$ first, so $U^Mf=f\tau^{-1}$. Associativity gives $Q(f\tau^{-1})=(Qf)\tau^{-1}$, so $U^M$ commutes with $T_{[0]}$ and with $U^j$. Then $T_{[j+M]}=U^MT_{[j]}U^{-M}=T_{[j]}$. $M=0$ is trivial and is treated separately, as the power input needs $M\ge1$.
- **<1>5, correct.** $\mathrm{End}(1)=\mathbb C\,1$, so $T=c\,1$, $T\otimes1=c\,1$, and the conjugate by $U^j$ is $c\,1$.
- **<1>6, correct.** After translation $d$ lies in the second arc. If $d<m$, it would lie in $\{0,\dots,m-1\}$. If $d+m'>M$, then $r=M-d$ satisfies $1\le r<m'$ and $d+r\equiv0$ lies in both arcs, since $m\ge1$. For $m=M$ the hypotheses contradict each other, which is consistent.
- **<1>7, correct.** Length zero follows from <1>5, with an arbitrary other operator. Otherwise $U^{-i}S_{[i]}U^i=S_{[0]}$, $U^{-i}T_{[j]}U^i=T_{[j-i]}=T_{[d]}$. `plain` applies with $(l,m,p)=(0,m,M-m)$ and $(d,m',M-d-m')$. In the common grouping $m\,|\,d-m\,|\,m'\,|\,M-d-m'$ the operators act on blocks one and three, and interchange makes them commute.
- **<1>8, correct.** $r$ is unitary, so $Q^\dagger=r(T^\dagger\otimes1)r^{-1}$. The form uses $(Qf)^\dagger g=f^\dagger Q^\dagger g$, with the first slot conjugate linear as in the definition.
- **<1>9, correct.** $\langle U^jx,y\rangle=\langle x,U^{-j}y\rangle$ for every integer $j$ from the isometry and bijectivity. Two uses around <1>8 give $(T^\dagger)_{[j]}$. The isometry input holds for every $M$, so $M=0$ is covered.
- **QED, correct.** The five steps named are the five outputs.

## Checked

Every step was derived independently against the Lean definitions of the bend map, the regrouping and the ring rotation.

Numerical model: $\mathrm{Vec}_{S_3}$ with $Y$ the sum of four simple objects (the unit, two transpositions, one 3-cycle). The puncture is the class of 3-cycles with a nontrivial character of the centraliser, so $a$ is reducible and its half-braiding permutes the summands. With random $T$ preserving the grading, $M=1,\dots,4$ and all $m,m'\le3$ (including $0$):

- `plain`, `periodic` for $-M\le j\le M$, `adjoint`, $(U^Mf)\tau=f$ and `commute` for all pairs of disjoint arcs (including those across the seam) hold to $10^{-14}$.
- Control: operators on overlapping arcs fail to commute by order $10$.
