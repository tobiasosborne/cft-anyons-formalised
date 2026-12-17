# Review 1 of strip-limits

Reviewer: Claude Opus 5.5 (high). Prover: GPT-6.2 Sol (high). Date: 2026-12-17. Read at commit 2777151.

Verdict: ACCEPT

## Findings

1. **nit**, step <1>1: strip-transfer uses the complex calculus, while <1>2 reads $T^h$ in the real calculus. They agree by mathlib-selfadjoint-spectrum, as strip-transfer <1>2 notes, but that truth is not an input here. Declare it and cite it in <1>1, or leave the conversion to Lean, where it is `cfc_real_eq_complex`.
2. **nit**, inputs: `power-domain`, `smooth-domain` and `strip-unitary` are declared and used in the statement but never cited. Cite them at $\Esm{X_{i,0}}$, at the domain of $P$ in <1>8 and at $\Ug{X_p}{t}$ in <1>9.
3. **nit**, input `basic`: its `type` says "self-adjoint and positive", but <1>8 uses closedness. Write "self-adjoint, positive and closed".

## Statement

- It covers E1 items 1 and 2, Steps 1 and 2 and the heat lifts of the source. $X_p^h=e^{-hA_p}$ and $A_0=H$ are notation here. Real $s\ge0$ is restricted to natural $s$, as `notes` says. Only (C$_R$) at $r=0$ is used, so any $R\in\mathbb N$ is allowed where the source has $R\ge1$.
- `statement`, `type` and lamport.tex agree for all three outputs. The extended `heat_lifts` type now has $x_i\in\Esm{X_{i,0}}$ for every $i$ and the convergence for every $s$, as the statement does. `l.NeBot` is carried by "(same)".
- (N) in the definition reads: for $\xi$ in a dense set and $\varepsilon>0$ there is $h_0$ such that for each $h<h_0$, eventually the form is at least $\norm\xi^2-\varepsilon$. This is the source's $\lim_h\liminf_n$ condition, because the form is at most $\norm\xi^2$. The eventual set may depend on $h$.

## Step by step

- **<1>1, correct.** (M) supplies the hypothesis of `functions`, and $u^h$ is continuous on $[0,1]$ for $h>0$.
- **<1>2, correct.** This is the step changed after the prover finished. A positive contraction is self-adjoint, so the order truth applies and gives spectrum in $[0,1]$. The norm bound is then the one of the calculus. $u^h-uf_\delta(u)$ is $0$ for $u\ge\delta$ and $u^h(1-u/\delta)\in[0,\delta^h]$ for $u<\delta$. For $Tv=0$ this gives $\norm{T^hv}\le\delta^h\norm v\to0$. Injectivity of $T$ is not assumed, which matters because the step is applied to $X_p$ before its kernel is known. The passage in prose.tex says the same.
- **<1>3, correct.** $h_0$ is fixed before $h$, and the limit in $i$ is taken at fixed $h$, so dependence of the eventual set on $h$ does no harm. Nontriviality of the filter is used for the passage to the limit. $\norm{\xi-X_0^h\xi}^2\le2\norm\xi^2-2\RePart\ip{\xi}{X_0^h\xi}\le2\varepsilon$ for all $h<h_0$. The extension to all vectors uses $\norm{1-X_0^h}\le2$.
- **<1>4, correct.** `powers` needs injective positive contractions, which holds for $X_{i,0}$ by definition and for $X_0$ by <1>1 and <1>3. The same function $f$ serves the stages and the limit.
- **<1>5, correct.** (C$_R$) at $r=0$ applies because $x_i\in\Esm{X_{i,0}}$, and it puts $x_i$ in the domain of $\Gen{X_{i,p}}$, which `difference` needs. The limits are taken at fixed $h$, $p$, $\tau$. No generator of $X_p$ is used before its kernel is known to be trivial.
- **<1>6, correct.** Density of $\operatorname{ran}X_0^\tau$ is `powers` at $s=0$. The label $p=0$ rests on <1>3, not on itself.
- **<1>7, correct.** The bound holds for all $h>0$, so `domain_of_bounded` applies with $C=c_{0,p}\norm{Py}\ge0$. $C=0$ gives $A_py=0$.
- **<1>8, correct.** $y_n\to x$ by the norm inequality of `powers` at $s=0$, and closedness of $A_p$ is an output of `basic`. The case $p=0$ with the constant $c_{0,0}$ is included.
- **<1>9, correct.** Injectivity of $X_{i,p}$ is part of the definition of a strip system, and that of $X_p$ is <1>6.

No step uses the assertions inside the definitions of the generator, the unitary or the power domains. They are taken from strip-generator-calculus. Every cited output is used within its hypotheses, and everything cited is a declared input.

## Checked

Scripts `scratch/review-e1/check.py` and `unitary.py`.

- $f_\delta$ in <1>2: $h\in\{0.001,0.1,0.5,1,3\}$, $\delta\in\{10^{-12},10^{-3},0.5,0.99\}$, 20002 points $u$ in $\{0\}\cup[10^{-300},1]$. Largest violation of $0\le u^h-uf_\delta\le\delta^h$ is 1.1e-16, which is rounding.
- Model strip system of dimension 400 with stages $\mathbb C^n$, $A_{n,0}=\operatorname{diag}(k+\frac{k}{n(1+k)})$ and $A_{n,p}$ tridiagonal with diagonal $k+1$ and off-diagonal entries $0.45k$. $c_{0,p}$ is 1.765, 1.844, 1.877, 1.890, 1.896 for $n=10,\dots,160$ and 1.898 in the limit.
  - Heat lifts at $\tau=0.3$: the defects for $s=0,1,2,3$ fall from 6.2e-3, 3.2e-2, 4.1e-1, 5.6 at $n=10$ to 3.6e-4, 4.4e-4, 3.5e-3, 2.4e-2 at $n=160$.
  - <1>5 in the limit: the largest ratio of the two sides over 50 values $h\in[10^{-6},10]$ is 0.913 at $\tau=0.05$ and 0.819 at $\tau=0.5$, below 1.
- (N) cannot be dropped: $A_{n,0}=n$ on a fixed vector satisfies (M) with $X_0=0$ there. The form at $h=0.01$ is 0.90, 0.37, 4.5e-5, 3.7e-44 for $n=10,10^2,10^3,10^4$.
