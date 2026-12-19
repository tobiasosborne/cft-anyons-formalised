# Review 1 of gevrey-cutoff

Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol (xhigh). Date: 2026-12-19.

Verdict: ACCEPT

## Findings

1. **minor**, step <1>2, <2>2: the proof that $F>0$ cites "<2>4 of fourier", a step inside the closed proof of <1>1, where $s,R,f,A$ are fixed differently. Cite <1>1 instead, with $s=s_0$, $f=\Phi'$ and $\eta=0$: $1=|\widehat{\Phi'}(0)|\le2\mathrm e^{s_0}\|\Phi'\|_{R,J}\le F$. This gives $F\ge1>0$, which is all that is needed. Replace "Hence $F\ge\mathrm e^{s_0}>0$" accordingly.
2. **nit**, interface: the input `bank-windows` is not used by the statement or the proof. It is only reached through the text of `transition-profiles`. Drop it.

## Checked

- *Statement.* `fourier` is the Fourier lemma of variable-bank.md §3 at `277bbb3`, with the same constant and rate, extended from $s>1$ to $s\ge1$. `cutoff` unfolds to the Lean `GevreyFourierBound`, with $F,\kappa$ chosen before $\sigma$, the profile and $\eta$.
- *Constant.* Re-derived. With $X=2\pi R|\eta|$, $q=X^{1/s}/\mathrm e$ and $n=\lfloor q\rfloor$, one has $(n!)^s\le(n^s)^n\le(\mathrm e^{-s}X)^n$, so $|\hat f|\le2A\mathrm e^{-sn}\le2A\mathrm e^{s}\mathrm e^{-sq}$ and $sq=\kappa|\eta|^{1/s}$. The factor 2 is the length of $[-1,1]$.
- *Small $|\eta|$.* If $q<1$ then $n=0$, the bound used is $|\hat f|\le2A$, and the right side is at least $2A$ because $\mathrm e^{s-sq}>1$. At $\eta=0$ both $q$ and $|\eta|^{1/s}$ vanish, also in Lean, since $1/s\ne0$.
- *$s=1$.* The argument uses only $s>0$. The case is true but empty of content: a finite norm at $s=1$ makes $f$ equal to its Taylor series near $1$, where all derivatives vanish, and continuing this along $[-1,1]$ gives $f=0$. This does not affect the statement or its use at $s_0>1$.
- *Inputs.* `mathlib-fourier-deriv` is blessed and has the same sign and $2\pi$ convention. It needs $f^{(n)}$ integrable and differentiable and $f^{(n+1)}$ integrable, which <2>1 gives. The norm is over the closed interval and each $f^{(n)}$ vanishes off it, so the supremum over $J$ bounds the integral. `gevrey-profiles.profiles` gives one $R$ for all profiles. `gevrey-profiles.transition` gives smoothness and the constant values that put the support of every profile in $[-1,1]$. Both are outputs of a module still in `draft`, reviewed today with verdict ACCEPT, which has to be accepted first.
- *Six profiles.* $F$ is a maximum over $\Phi',\Psi'$ and $E_\sigma',E_{2,\sigma}'$ for both signs, and $\kappa$ depends only on $s_0$ and the common $R$.
- *Computation* (a diagnostic, not a proof), `scratch/review-gevrey/check.py`, independent of the prover's script. All six profiles for $s_0=1.5,2,3$, at $R=1/(4C_0)$ and 3 and 10 times that, at $\eta=0$ and 500 points from $10^{-6}$ to $400$, where $|\hat f|>10^{-12}$. Negative $\eta$ follows from $\widehat{E_{\sigma}'}(-\eta)=\overline{\widehat{E_{-\sigma}'}(\eta)}$ and the same for $E_2'$, and $\Phi',\Psi'$ are real. The norms were truncated at order 70 with suprema on a grid, which makes the right side smaller and the test stricter. The largest ratio of left to right side is 0.068. At $s_0=2$, $R=0.036$ the norm of $\Phi'$ is 1.42 and its largest ratio 0.053. $\widehat{\Phi'}(0)=1$ to $10^{-14}$. The elementary inequality $(n!)^s/X^n\le\mathrm e^{s-sq}$ held for $s=1,1.0001,1.5,2,5$ at 20001 values of $X$ from $10^{-9}$ to $10^6$.
