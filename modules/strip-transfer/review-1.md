# Review 1 of strip-transfer

Reviewer: Claude Opus 5.5 (high). Prover: GPT-6.2 Sol (high). Date: 2026-12-17. Read at commit 2777151.

Verdict: ACCEPT

## Findings

1. **nit**, step <1>8: "the two given limits" are $v_i\to y$ and $B_iw\to Xw$. Name them.

## Statement

- `functions` is Lemma 1(a) and (c) of the source. The source assumes $\sup_n\norm{y_n}<\infty$. Here only $\Emb{i}y_i\to y$ is assumed, which bounds $\norm{y_i}$ eventually, and that is enough.
- `unitary` replaces Lemma 1(b) for the functions $x^{-\mathrm it}$, as `notes` says. It covers the only use of (b) in Step 2 of the source.
- `statement`, `type` and lamport.tex agree. The compressed form is the case $y_i=\adj{\Emb{i}}\xi$ of the type, and pointwise convergence is the case of a one-point set.
- Order of quantifiers: for each compact set and each $\varepsilon$ there is one eventual set that serves all $g$, respectively all $t\in[a,b]$. This is uniform convergence, in the type and in the proof.
- The filter is arbitrary. Nontriviality is used only for $0\le X\le1$. For the trivial filter every eventual claim holds, including those about $g(X)$ with $X$ not a contraction, and the type makes the order bound conditional on `l.NeBot`.

## Step by step

- **<1>1, correct.** $\norm{\adj{\Emb{i}}}\le1$, and self-adjointness passes to the limit.
- **<1>2, correct.** The real and complex calculi are identified by the cited truth, and the extension from $[0,1]$ is continuous on $\mathbb C$.
- **<1>3, correct.** $B_i\Emb{i}=\Emb{i}T_i$. The induction uses $\norm{B_i}\le1$ and strong convergence at the fixed vector $X^ky$, so no sequence argument is hidden. $k=0$ is included, which is why the splitting $f=f(0)+f_0$ of the source is not needed.
- **<1>4, correct.** The Lipschitz constant $M=2\norm y+1$ holds on one eventual set independent of $g$. The error of the complex polynomial is below $\sqrt2\,\varepsilon/(4M)<\varepsilon/(2M)$, so the total is strictly below $\varepsilon$.
- **<1>5, correct.** A finite subcover gives finitely many eventual sets, whose intersection is eventual for any filter. $\Emb{i}\adj{\Emb{i}}\to1$ strongly is part of the definition of a stage embedding.
- **<1>6, correct.** $u(-\log u)\le1$, so $t\mapsto g_t$ is 1-Lipschitz into $C[0,1]$ and the image of $[a,b]$ is compact.
- **<1>7, correct.** Self-contained proof of dense range.
- **<1>8, correct.** I expanded the difference as $\Emb{i}U_i(y_i-T_i\adj{\Emb{i}}w)+(\Emb{i}g_t(T_i)\adj{\Emb{i}}w-g_t(X)w)+U(Xw-y)$. The first norm is $\norm{v_i-B_iw}$ by isometry. $w$ is chosen from $\varepsilon$ and $y$ only, before $i$ and $t$. The five terms are each below $\varepsilon/5$. The relation $U_tX=g_t(X)$ and unitarity come from `basic`, for $T_i$ and for $X$, whose hypotheses hold by <1>1 and injectivity.
- **QED, correct.** For $a>b$ and for the empty set the claim is vacuous.

Cases $H=\{0\}$, $X=1$ and $y=0$ (where $M=1$) cause no trouble. Everything cited is a declared input and every declared input is cited. prose.tex gives the same argument.

## Checked

Script `scratch/review-e1/unitary.py`. Limit space of dimension 400, stages the first $n$ coordinates, $T_n=e^{-A_n}$ with $A_n$ the $n\times n$ corner of the tridiagonal matrix with diagonal $k+1$ and off-diagonal entries $0.45k$ (least eigenvalue 0.718), and $y_n=\adj{\Emb{n}}\xi$, $\xi_k=e^{-k/3}$. The supremum of the unitary defect over 41 times in $[-1,1]$ is 3.0e-1, 5.3e-2, 1.5e-3, 1.2e-6, 7.1e-13 for $n=10,20,40,80,160$. The defects for $T_n^h$ at $h=0.01,0.1,1$ fall in the same way, from 4.1e-2, 6.5e-3, 2.4e-4 at $n=10$ to below 1e-12 at $n=80$. This illustrates the claim and does not replace the proof.
