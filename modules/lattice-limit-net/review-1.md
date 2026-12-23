# Review 1 of lattice-limit-net
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT
## Findings
1. **nit**, `lamport.tex` and `prose.tex`: the marks $(\ast)$, the sentence that explains them and Remark (4) are out of date. The interface now
   declares all seven entries. Cite them with `\dref`, `\tref` and `\mref` and delete the remark.
2. **nit**, $\langle1\rangle10$: before `smeared-probe.eigenvector` is applied, say that $X_i$ is injective with $0\le X_i\le\one$ as a field of the heat
   limit. These are hypotheses of that output, and for arbitrary $e_i\in\RR$ the bound $X_i\le\one$ does not follow from the formula for $X_i$.
## Checked
- **Statements.** The six outputs agree with the interface types and with the Lean statements. `main` against L83.3 with (5) and (6): as in
  `audits/2026-12-23-lattice-net-definitions.md`, no new difference found.
- **Time units, $\langle1\rangle10$, $\langle1\rangle23$, $\langle1\rangle24$.** On an eigenvector of $H_i$ with eigenvalue $\lambda$ the heat is
  $y=\ee^{-\theta(\lambda-e_i)}$, and $\Ug{X_i}{s}$ is $\ee^{-\ii s\log y}=\ee^{\ii s\theta(\lambda-e_i)}$. So $\ttr{X_i}{s}{A}=\tau_{i,\theta s}(A)$, with the sign of the source,
  and lattice time $t$ is strip time $t/\theta$. This agrees with `stripUnitary_exp_neg_add` on the branch. For the limit
  $\ee^{\ii(t/t_0)t_0E_k}=\ee^{\ii tE_k}$, which is the group of $Q=\ee^{-D}$ at time $t$. Negative $t$ is allowed; only $\abs t$ enters the neighbourhoods.
- **Averages, $\langle1\rangle11$, $\langle1\rangle14$.** $H_i^W\in M_i(W)$ by isotony (the empty sum included), $M_i(W)$ is closed as a subspace of a finite-dimensional space, so
  the exponentials and the integral stay in it. The integrand has norm at most $1$ and the weight has integral $1$. The integral over $\abs t\le s$ in strip time
  is lattice time up to $\theta s$, and $v\theta s<v\delta/(2(v+1))<\delta$ if $v>0$, while $0<\delta$ if $v=0$. So `lieb-robinson.uniform` applies with the strict inequality it asks for.
- **`collar-representatives.representatives`.** Closed sets $M_i(U)$, contractions, weak limit, and an approximation for every $s\in(0,s_0)$. All its hypotheses are supplied,
  for every filter.
- **Proper filters.** Uniqueness $\langle1\rangle4$(a) is used only in `local`, where $l$ is proper. `weak` needs $l$ proper to take $l'=l$, and has it.
  For $l=\bot$ the other four general outputs hold as Remark (2) says.
- **Bicommutants.** $\langle1\rangle1$(a) to (d) re-derived; (c) uses $\cmt{(\cmt{(\cmt N)})}=\cmt N$. $L(U)$ is closed under adjoints by `output-words.adjoint`, so $\Lambda(U)$ is the plain
  bicommutant and a von Neumann algebra. In `propagation` normality is not needed: conjugation by a unitary commutes with forming commutants.
- **Pseudometric space, $\langle1\rangle9$.** No Hausdorff property is used. $X\setminus U$ is closed, hence compact, $d(\cdot,O)$ is continuous, and closures are compact as closed subsets
  of $X$. $V=\{d(\cdot,O)<\rho+\delta\}$ has $\clo V\subseteq O^{\rho+\delta}\subseteq U$. The cases $O=\emptyset$ (then $V=\emptyset$) and $U=X$ are right, and
  $O^\rho$ is `Metric.cthickening` for $\rho\ge0$, also for $O=\emptyset$. In $\langle1\rangle12$ the neighbourhood is taken of $O_1$, not of $O$, which suffices.
- **Interpolation.** $\langle1\rangle6$ uses that compact sets are closed, and is used only where $X$ is Hausdorff. $\langle1\rangle16$: finite unions of basis sets in small balls,
  the empty union for $F=\emptyset$; $U=X$ and $X=\emptyset$ give no trouble.
- **One subsequence.** $\varphi_2$ is chosen once, for $P'_{t_0}$ and all $W\in\kappa$. A pair $O$, $U$ of open sets with $\clo O\subseteq U$ is reduced to some $W\in\kappa$ between them, so no uncountable choice
  enters. The collar is then applied to $W$ and $U$ with $\theta=t_0$.
- **Independence of $t$, $\langle1\rangle19$.** Full output convergence and weak limits read only the filter, the spaces and the isometries, and `heat-selection.subsequence` gives the same
  $j$ and $J'$ for all $t>\beta$. So limit algebras and capture of weak limits pass from $t_0$ to every $t>\beta$.
- **Inputs.** Read against their interface types: `heat-selection.subsequence` for $H_n-e_n\ge0$ with a kernel vector, `weak-limit-selection.subsequence` for nonempty sets of contractions and a
  countable label set, `output-words.product`, `.translate` ($t/\theta\in[-\abs t/\theta,\abs t/\theta]$) and `.adjoint`, which hold for every filter, `lieb-robinson.uniform` for contractions, used after division by $m\ge1$.
- **Existence of $Q$ and the rest of `main`.** $0<\ee^{-E_k}\le1$ gives $Q$ injective with $0\le Q\le\one$. The union in (ii) may omit the compactness of $\clo O$ since $X$ is compact.
