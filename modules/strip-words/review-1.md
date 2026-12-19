# Review 1 of strip-words

Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol (xhigh). Date: 2026-12-19.

Verdict: ACCEPT

## Findings

1. **nit**, interface: `strip-unitary` is used neither by the statement nor by the proof. Drop it. `mathlib-cfc-calculus` is declared and not cited. Its one use is in <2>1, where $(\mathbf 1-X^h)/h$ is the value at $X$ of $t\mapsto(1-t^h)/h$. Cite it there or drop it. `generator-power` should be declared, since the Lean form of $P_i^s$ is `generatorPower`, as in strip-limits and strip-generator-calculus.
2. **nit**, notation: $D_i^s$ is a domain and $D_i(h)$, $D(h)$ are difference quotients. Another letter for the quotients would avoid the clash.

## Checked

- *Statement.* `lattice` is the lattice estimate of Step 3 of energy.md §3 for one generator, and `words` is E1 item 4. Boundedness is asked eventually and not for all $i$, which is harmless. The source has $R\ge1$. Here $R=0$ is allowed and gives `lattice` at $s=0$ and `words` at $k=0$, both true. The label order is right: $p_{k-1}$ acts first and $y_0$ is the full word, as in `y j.castSucc = A (p j) (y j.succ)`.
- *Heat in place of spectral cutoffs.* The replacement proves the same statement. It is made in <1>4 at one fixed stage $i$, to extend an estimate from $\mathcal E(X_{i,0})$ to $\mathcal D^{s+1}(X_{i,0})$. The constant $C_{s,p}$ in the smooth estimate does not depend on $\tau$ or $i$, so it survives $\tau\downarrow0$ at each $i$. No uniformity in $i$ of the convergence $X_{i,0}^\tau z\to z$ is needed or claimed, and the limit $\tau\downarrow0$ is never exchanged with the limit along $l$.
- *Order of limits.* The only exchange is between $h\downarrow0$ and $l$, in <1>6. There $h$ is fixed first from $D(h)u\to A_pu$ and $hM_2/2<\varepsilon/3$, and the stage error $hM_2/2$ holds eventually in $i$ with $M_2$ independent of $h$. Then $l$ is used at that $h$. This is correct.
- *<1>1.* $z=L(z+w)$ and $z=L^sw$ describe the graphs because the log-resolvents are injective. This agrees with `stripGenerator_graph` and `generatorPower_graph`.
- *<1>2, <1>3.* Re-derived by induction with Pascal's rule, with $s=0$ as base. $K_r$ is the iterate `(fun B ↦ ⁅1 + gen i 0, B⁆)^[r]` of `StripSystem`. The bound is applied to $P_i^{s-r}z\in\mathcal E(X_{i,0})$ with $r\le s\le R$, and $s-r+1\le s+1$ gives $C_{s,p}=\sum_{r\le s}\binom src_{r,p}$. $C_{0,p}=c_{0,p}$.
- *<1>4.* Both Cauchy sequences are justified, the second by the case $s=0\le R$ and $\|P_iv\|\le\|P_i^{s+1}v\|$. Closedness of $A_{i,p}$ is used before that of $P_i^s$, so $A_{i,p}z$ is defined before it is shown to lie in $\mathcal D^s$.
- *<1>5.* At index $j<k$ the estimate is used with $s=j+1\le k\le R$ on $z_{i,j+1}\in\mathcal D^{j+2}$. The product of constants is right, and $k=0$ gives the empty product.
- *<1>6, <1>7.* For $k\ge1$ the induction hypothesis applies since $x_i\in\mathcal D^{k+1}\subset\mathcal D^k$ with the smaller norm. $u_i=z_{i,1}\in\mathcal D^2$, so $s=1\le k\le R$ gives $A_{i,p_0}u_i\in\mathcal D^1$, and $s=0$ gives $A_{i,p_0}^2u_i$ with a bound. Each $y_{j+1}$ with $0\le j<k$ is shown to lie in $\mathrm{Dom}A_{p_j}$: $y_1$ by <2>2 through `domain_of_bounded`, the others by the induction. Nontriviality of $l$ is used exactly where a bound passes to the limit and for `kernels`.
- *Inputs, against their Lean forms.* `tendsto_cfc_apply` needs $0\le T_i\le1$, strong convergence of $J_iT_iJ_i^*$ and convergence of $J_iy_i$, with no separate norm bound on $y_i$. All are fields of `StripSystem` or hypotheses. Its symbol is complex. The real form `tendsto_cfc_real_apply` is public in `StripTransfer.lean`. `stripGenerator_difference` and `mem_domain_stripGenerator_of_bound` need an injective positive contraction, which holds at the stages by the structure and in the limit by `injective_limit`. The second estimate needs $u_i,A u_i\in\mathrm{Dom}A$, which is supplied. `powerDomain_core` gives the heat range, the convergence $X^\sigma P^{s}z\to P^{s}z$ and the adjacent norm comparison in the form used.
- *Computation* (a diagnostic), `scratch/review-e1/leibniz.py`: the identity of <1>2 and the bound $C_{s,p}$ for $s\le5$ on 300 random $6\times6$ pairs. Relative error below $10^{-14}$ and no violation.
