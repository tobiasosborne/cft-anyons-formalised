# Review 1 of collar-representatives
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT
## Findings
1. **nit**, `module.toml`, notes: "without that, or a filter finer than the cofinite one, the statement is false" reads as if
   a filter finer than the cofinite one could replace closedness. That holds for a countable index set only. For the cofinite filter on an
   uncountable $I$, with the data of Remark (1) at every index, the hypothesis holds with error $0$, and the conclusion says that
   $\{i:\norm{C_i-b}\ge1/k\}$ is finite for every $k$. So $C_i=b$ for all but countably many $i$, while $b\notin S_i$. Write "on a countable
   index set". The statement and the proof are not touched.
## Checked
- **Statement.** It is L83.1 without the geometry, in the time unit of the heat limit. Interface type, prose statement and Lean statement
  agree. The hypothesis at $s=s_0/2$ gives a contraction in every $S_i$, so the conclusion can be met at every index, also outside the sets of $l$.
- **Every filter.** Re-derived without any use of properness, countable generation or $\bigcap l=\varnothing$.
  - A common index $i$ in all sets of $l$: then $F_i(y_i)\to0$ forces $F_i(y_i)=0$, a true zero of the error, which the compact $Q_i$ allows and a set
    that is not closed does not. For principal $l$ at one index the conclusion is $j_iC_i\adj{j_i}J=Jb$ and the adjoint equation.
  - $l=\bot$: the limits are void, and what remains is $C_i\in Q_i$ and the bound $\max(1,\norm b)$. Both are proved for all $i$.
  - $I=\varnothing$ and $\kappa=\varnothing$ are harmless. $\langle1\rangle1$ needs no Hausdorff property.
- **Selection $\langle1\rangle1$.** Uniform convergence, the minimiser, $\frac\varepsilon2\sum_{\kappa_0}w_k+\sum_{k\notin\kappa_0}w_k<\varepsilon$, and the way
  back through $w_k\min(1,e_{i,k})\le F_i$. The $z_i$ may depend on $\kappa_0$ and $\varepsilon$, and $y_i$ does not.
- **Adjoints.** $\delta_i$ contains both errors, so $\langle1\rangle1$ controls both with one $C_i$. The input `smeared-convergence.convergence` gives both,
  and $\langle1\rangle4$ treats $\adj b$ through $\adj{b_s}=\smear{X}{\adj b}{f_s}$, where $f_s$ real is used.
- **Inputs.** `smeared-convergence.convergence` asks for a uniform bound, an integrable kernel and total boundedness of the one-point family, for any filter.
  `output-words.continuity`, `smeared-probe.*` and `strip-generator-calculus.basic` ask for $X$ injective with $0\le X\le\one$, and
  `heat-separability.of_trace` for finite $\xtnorm X$. All are fields of the heat limit.
- **Order of limits.** $s$ is chosen first from $\langle1\rangle4$, then the member of $l$ from $\langle1\rangle3$. This order is right.
- **Remark (1).** The flip has the translates with entries $\ee^{\pm\ii t\log2}$, with average $\frac{\sin(s\log2)}{s\log2}\ne1$ for $0<s<1$. The counterexample is right.
