# Review 1 of program-polar-step

Reviewer: GPT-6.2 Sol (high). Prover: GPT-6.2 Sol (high). Date: 2026-12-21.

## Findings

1. **Minor**, interface inputs `close`, `isometry` and `onto`. Include the common setting of `polar-isometry.lower` in the input summaries. All three require an isometry, an orthogonal projection and $0\le\varepsilon\le1/2$ with $\|(1-Q)U\|\le\varepsilon$. The rank equality is an additional hypothesis for `onto`. Step ⟨1⟩7 applies the full hypotheses correctly.
2. **Minor**, step ⟨1⟩2 and its prose counterpart. Use the existing blessed input `mathlib-selfadjoint-eigenbasis` for the eigenbasis. The argument using a root of the characteristic polynomial invokes the fundamental theorem of algebra without an input citation.

## Checked

- Compared `main` and both proofs with L57 §4 and items 2–3 of its independent review at `a19ec78`. The finite statement has the separation needed in the source application. In that application $c=c_k\ge n_k^2$ supplies the scale for both $8(s+\eta)\le c$ eventually and $6\eta/c\to0$.
- The label range reduces $A_0$, and its form bound there is $-s$. The complementary form bound is $c$. Adding $R$ gives $A\ge-(s+\eta)I$, so the selected eigenvalues are in $[-c/8,c/2]$ and $\|AQ\|\le c/2$. The spectral projection commutes with $A$ and the complement has the asserted form bound.
- With $W=(1-Q)L$, the identity $AW-WD_0=(1-Q)RL$ and coercivity on the high band give $(c/2-s)\|W\|\le\eta$. The denominator is at least $3c/8$, so $\|W\|\le1/3$. The map $QL$ is bounded below by $2/3$, giving one rank inequality and $L^*QL\ge(4/9)I$. For the reverse inequality $L^*|_{\operatorname{ran}Q}$ is injective because a vector in its kernel has lower and upper energy bounds $c-\eta\ge7c/8$ and $c/2$. The argument includes the zero-dimensional cases.
- The verified polar inputs give both isometry identities and $\|V-L\|\le16\eta/(3c)\le6\eta/c$. The compression identity is exact, with $QV=V$ and $\|AV\|\le c/2$. Its norm is at most $(c/2+s)(6\eta/c)+\eta\le19\eta/4\le5\eta$. Checked $\eta=0$ and the two-dimensional example $A_0=\operatorname{diag}(0,8)$ with off-diagonal perturbation entries $1$. The latter gives distance about $0.122413$ and compression error about $0.123106$.

Verdict: ACCEPT
