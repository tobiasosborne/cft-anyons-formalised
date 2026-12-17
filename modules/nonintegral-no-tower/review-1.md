# Review 1 of nonintegral-no-tower

Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol. Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **nit**, interface notes. Difference (2) covers only the source's step 4. Steps 1 to 3 also change: the Galois automorphism $\sigma$ becomes an embedding $\phi\colon K\to\CC$ from `fpdim-conjugate.exists_conj`. Say so, as the notes of integral-scheme-dichotomy do.
2. **nit**, interface notes. "The rest of the source's finiteness argument is unchanged" is slightly too strong. The bound on the conjugates of $\beta_0$ comes from `fpdim-conjugate.bound` and not from a maximum over embeddings, and the count of characteristic polynomials is replaced by the Mathlib truth. Suggested wording: "the rest follows the source, with the final count taken from Mathlib".
3. **nit**, final step. The truth requires an algebraically closed target. Its text names $\CC$ as an example, so the use is covered, but the database has the blessed truth `mathlib-complex-algebraically-closed`, which could be declared and cited here. In Lean this is an instance.
4. **nit**, interface notes. $K=\QQ(d_x)$ is not part of the statement of `exists_conj`. The proof correctly uses only that $K$ is finite over $\QQ$ and contains the values of $d$.

## Checked

- **Statement against the source.** It is K3 of intervals.md, with $d$ given. $d_x\notin\ZZ$ is the source's hypothesis, and there is no bound on $s_j$ or $k_j$ in either. The link to (L), (Q) refinements through K1 is correctly declared as not covered.
- **Sharpness.** Both essential hypotheses matter. In an integral ring the constant sequence $X_j=\sum_xd_x\bas{x}$ is a tower. Finite towers exist in every fusion ring: take any full-support $X_1$ and divide $X_1^s$ by the greatest common divisor of its coefficients. So the proof must use infinitely many levels, and it does, in the last step only.
- **<1>1 to <1>3.** The hypotheses of `exists_conj` and `strict` are met. $\alpha_j\ne0$ and $\phi(\alpha_j)\ne0$, the $k_j$ cancel, and $r_j=r_{j+1}^{s_j}<r_{j+1}$.
- **Normalisation by the field norm, <1>4 and <1>5.** This is the part that differs from the source, and I re-derived it. $\alpha\mapsto M_\alpha$ is a $\QQ$-linear ring homomorphism, so $M_{j+1}^{s_j}=k_jM_j$ and $q_{j+1}^{s_j}=k_j^nq_j$ with $n=[K:\QQ]$. The numerator satisfies $\alpha_{j+1}^{ns_j}=k_j^n\alpha_j^n$, so the same factor $k_j^n$ cancels and $\beta_{j+1}^{s_j}=\beta_j$ exactly. $q_j$ is a nonzero rational, so every embedding fixes it. It therefore cancels in $\abs{\phi(\beta_j)}/\abs{\beta_j}=r_j^n$, and $n\ge1$ with strictly increasing $r_j>0$ gives distinct $\beta_j$. No Galois closure and no normality of $K$ is needed, because only the two embeddings $\phi$ and the inclusion are compared.
- **<1>6 and <1>7.** $\beta_j^{D_j}=\beta_0$. With $q_0=u/v$ and $A=\abs{u}$, $b=A/q_0=\pm v$ is an integer and $A\beta_0=b\alpha_0^n=\delta(bX_0^n)$, so `alg_int` applies. Integrality passes from $\CC$ to $K$ because the inclusion is injective. I checked the explicit polynomial term by term: its value at $A\beta_j$ is $A^{(D_j-1)m}p(A\beta_0)=0$, it is monic, and its exponents are nonnegative. $A$ does not depend on $j$, which is the essential point.
- **<1>8.** $\psi\circ\delta$ is a ring homomorphism $R\to\CC$, so `bound` applies for every embedding $\psi$. The bound $B\ge1$ survives $D_j$-th roots and is uniform in $j$ and $\psi$.
- **Final step.** I checked the elaborated signature of `NumberField.Embeddings.finite_of_norm_le`. $K$ is a number field, since it has characteristic $0$ and finite degree. $A=\CC$ is an algebraically closed normed field and a normed $\QQ$-algebra. The elements are integral over $\ZZ$ in $K$ itself, and the bound holds for every $K\to\CC$. The truth now carries the algebraic-closure hypothesis whose absence was reported in review 1 of fpdim-conjugate.
- **The remark on $\alpha_j$** in the notes is right: $\alpha_j^{D_j}$ is $\alpha_0$ times a product of powers of the $k_i$, which $\alpha_0$ does not bound.
- **Computation.** In $\QQ(\sqrt5)$, for 500 random one-step Fibonacci towers with $s\le5$ and $k$ the content of $X_1^s$, $\beta_1^s=\beta_0$ holds exactly, $A\beta_0$ lies in $\ZZ[\tau]$ and $0<r_1<1$.
- Every declared input is used, and all of them are accepted or blessed.
