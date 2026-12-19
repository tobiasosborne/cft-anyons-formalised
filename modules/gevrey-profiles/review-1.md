# Review 1 of gevrey-profiles

Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol (xhigh). Date: 2026-12-19.

Verdict: ACCEPT

## Findings

None.

## Checked

- *Statement.* It agrees with variable-bank.md §1 ("Cutoff") and the second paragraph of its Fourier lemma at `277bbb3`, with one $R$ quantified before $\sigma$ and the profile, as gevrey-cutoff needs. The Lean definitions `gevreyNorm`, `gevreyBump`, `IsSymmetricTransition` and `transitionProfiles` say the same as the database entries.
- *The norm.* The supremum runs over the points of $J=[-1,1]$, of derivatives taken on $\mathbb R$. Every function in the proof is smooth on all of $\mathbb R$, so there are no one-sided derivatives at $\pm1$, and the rules hold for any set $J$.
- *Cited inputs, hypothesis by hypothesis.* `mul`, `exp` and `primitive` need $s_0\ge1$, $R>0$ and smoothness on $\mathbb R$, and `exp` also needs a finite norm. `add` and `smul` need only smoothness. All are met where used. `exp` is applied to $\mathrm i\pi\sigma G$ and $\pm\mathrm i\pi G/2$ after their norms are bounded in <1>5. The bound in `gevrey-bump-bound.deriv` holds for every real $x$, so it applies at $1\pm x$ for $x\in J$.
- *Transition.* Re-derived $B\ge\delta\beta(0)>0$, $G'=\beta/B$ on $\mathbb R$, the constant values including $x=\pm1$, and $G(-x)=1-G(x)$ for every real $x$.
- *Constants.* Re-derived $\sum4^{-n}=4/3$, $16/9$, $16/(9B)$, $A=1+16R/(9B)$, $\exp(\pi A/2)$ for $\Phi,\Psi$, $\exp(\pi A)$ for $H_\sigma$, and the two bounds of <1>8 with $\pi+\pi/2=3\pi/2$ and $\exp(\pi A)\exp(\pi A/2)=\exp(3\pi A/2)$.
- *Six profiles.* Re-derived the four formulas of <1>7 for general $\sigma$. The only use of $\sigma=\pm1$ is $|\sigma|=1$, so both signs get the same bound at the same $R=1/(4C_0)$.
- *Computation* (a diagnostic, not a proof), `scratch/review-gevrey/check.py`, own Taylor arithmetic in extended precision to order 70 for $s_0=1.5,2,3$. The formulas of <1>7 agree with direct differentiation to $10^{-18}$ through order 29 for all six profiles. With the $C_0$ of the Lean proof, the norms, truncated and with suprema on a grid, lie below every bound of <1>4 to <1>6 that was tried and below <1>8 for all six. At $s_0=2$: $\rho(1+x)$ 0.63 against 1.33, $G'$ 1.09 against 13.4, $G$ 1.04 against 1.48, $\Phi$ 1.05 against 10.3.
