# Review 1 of polar-isometry

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.5. Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **Minor**, interface types `close` and `lower`. The literal `close` type gives only the $2\varepsilon$ bound, omitting the stronger bound $\varepsilon+\varepsilon^2/(1-\varepsilon^2)$ and the comparison of constants in the statement. State the chain explicitly. The literal `lower` type returns the two Loewner bounds, with invertibility and the formula for $V$ appearing as consequences in prose. Expose `IsUnit X` as a conclusion or label invertibility and the formula as derived. The proof already establishes all these facts. In `range`, the inclusion in prose is equivalent to the typed identity since $Q$ is idempotent.
2. **Minor**, steps $\langle1\rangle3$–$\langle1\rangle5$ and $\langle1\rangle13$, and the corresponding prose. The inner product has complex codomain in the database. Put $\RePart$ on the inner products in the inequalities, using the real-valued identity from step $\langle1\rangle3$.
3. **Minor**, final sentence of `prose.tex`. For $K=0$, $Q$ can be nonzero on $H$. Say that the operators on $K$ and maps from $K$ vanish, and that the dimension hypothesis in `onto` forces $Q=0$.

## Checked

- Compared with the polar construction in L8 §2 and its linked review at `d907147`. Substituting $\varepsilon=2\beta/\Gamma<1/2$ yields the source's dimension-independent order estimate and the range equality under the low-band rank identity.
- Re-derived $X=\one-W^*W$ for $W=(\one-Q)U$, the lower endpoint $m=1-\varepsilon^2\ge3/4$, and invertibility by injectivity on $K$. Checked the three functional-calculus citations against pinned Mathlib. The spectrum lies in $[m,1]$, where the negative half power is continuous. The power product law gives the isometry identity, and range inclusion plus finite-dimensional equality gives $VV^*=Q$.
- Recomputed the distance using $V-U=QU(X^{-1/2}-\one)-W$. Orthogonal projection and isometry give $\lVert QU\rVert\le1$, and the scalar maximum gives $m^{-1/2}-1\le m^{-1}-1\le\varepsilon$. Checked $\varepsilon=0$, $K=0$, and the endpoint example $U(1)=(\sqrt{3}/2,1/2)$ with $Q$ the first-coordinate projection. Here $X=3/4$, $V(1)=(1,0)$ and the distance is $\sqrt{2-\sqrt3}$, below the stated $5/6$ bound.
