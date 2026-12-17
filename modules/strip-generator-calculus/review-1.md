# Review 1 of strip-generator-calculus

Reviewer: Claude Opus 5.5 (high). Prover: GPT-6.2 Sol (high). Date: 2026-12-17. Read at commit 2777151.

Verdict: ACCEPT

## Findings

1. **nit**, `notes` in module.toml: the text on `domain_of_bounded` describes a weak argument, with $\abs{\langle(1-\rho(X))x,u\rangle}\le C\norm{\rho(X)u}$. Steps <1>11 and <1>12 prove it by a norm-Cauchy argument instead. Replace the last clause by "$\norm{D_kx-D_hx}^2\le\norm{D_kx}^2-\norm{D_hx}^2$ for $k\le h$, so $D_{h_n}x$ is Cauchy with limit $w$, and $\rho(X)w=(1-\rho(X))x$".
2. **nit**, output `basic`: lamport.tex also states that $\Ug{X}{t}$ is the unique bounded operator with $UX=g_t(X)$. The `statement` and the `type` say only that it exists. It is proved in <1>5. Either add uniqueness to the output or leave it to the definition.
3. **nit**, output `basic`: the `statement` does not display $\Ug{X}{t}X=g_t(X)$, which the `type` and lamport.tex do and which strip-transfer uses. Add "with $\Ug{X}{t}X=g_t(X)$".
4. **nit**, output `powers`: in the `type`, `x` is free in the recursion clause. Add `∀ x`. In the `statement`, $\tau$ is both fixed and the variable of the limit. The `type` uses σ for the second.
5. **nit**, inputs: `self-adjoint` is declared and never cited. It can be cited in <1>1.

## Statement

- The four outputs agree in `statement`, `type` and lamport.tex up to the nits. I read the extended types clause by clause.
  - `basic`: injectivity and both bounds of $R$, dense domain, self-adjoint, closed, nonnegative form, $U_tX=g_t(X)$, unitary, group law. The type has the real part of the form. Reality follows from self-adjointness.
  - `powers`: range inclusion, the formula for $P^sX^\tau$, density, recursion, $X^\sigma x\to x$, monotone norms. The density clause says that $\{v' : R^sv'\in\operatorname{ran}X^\tau\}$ is dense in $H$. This is density in the norm $\norm{P^sx}$, since $P^sR^sv'=v'$.
- In `domain_of_bounded`, `∃ᶠ h in 𝓝[>] 0` is the same as "for arbitrarily small $h>0$".
- Degenerate cases hold. For $H=\{0\}$ the spectrum is empty and everything is $0$. For $X=1$: $a(1)=0$, $R=1$, $A=0$, $D_h=0$. For $s=0$: $R^0=1$ and $f(u)=u^\tau$. For $C=0$: $D_{h_n}x=0$ and $Ax=0$. $C<0$ contradicts the hypothesis at a single $h$.

## Step by step

Here $r$ is the scalar function of $R$, and $a=-\log u$.

- **<1>1, <1>2, correct.** The positive square root is continuous on $[0,1]$. Dense range is proved and not taken from the definition.
- **<1>3, correct.** $u(1+a)\to0$ from $e^a\ge a^2/2$, and $u(1+a)\cdot r=u$ also at $0$. Injectivity of $R$ is proved here, although the definition of the log-resolvent also asserts it.
- **<1>4, correct.** The adjoint condition is $(1-R)y=Rz$, that is $y=R(y+z)$. This gives both inclusions of domains. Self-adjointness is proved from the domain and the formula alone, and the assertion in the definition is not used.
- **<1>5, <1>6, correct.** $U_sU_tX^2v=U_sXg_t(X)v=g_s(X)g_t(X)v$ and $g_sg_t=u\,g_{s+t}$. Unitarity comes from the two-sided inverse $U_{-t}$, again not from the definition.
- **<1>7, correct.** Re-derived: $a\int_0^1e^{-hav}dv=d_h$ and $h\int_0^1(1-v)e^{-hav}dv=1/a-(1-e^{-ha})/(ha^2)$. Also $b_h\le hq_h\le1/a\to0$ at $u=0$.
- **<1>8, correct.** $d_hr=aq_hr=(1-r)q_h$ and $(1-r)r-d_hr^2=r^2(a-d_h)=(1-r)^2b_h$. At $u=0$ all terms vanish although $d_h(0)=1/h$.
- **<1>9, correct.** $x=R^2w$ gives $Ax=R(1-R)w$ and $A^2x=(1-R)^2w$.
- **<1>10, correct.** $u(1-q_h)\le hua/2\le h/2$, and the value at $0$ is $0$. The approximation error is bounded uniformly in $h$.
- **<1>11, correct.** $d_k^2-d_h^2-(d_k-d_h)^2=2d_h(d_k-d_h)\ge0$ for $k\le h$, including $d_h(0)=1/h\le1/k$. The quadratic form of the square is the squared norm, since $D_h$ is self-adjoint.
- **<1>12, correct.** The frequently-true hypothesis gives some admissible $h$ below every positive number, which is all the recursive choice needs. The bound is never used at other $h$. Monotonicity is used only between chosen points, so the squared norms increase, are at most $C^2$, and converge. <1>11 makes $D_{h_n}x$ Cauchy. Then $RD_{h_n}x=D_{h_n}Rx\to(1-R)x$, so $Rw=(1-R)x$, $x=R(x+w)$ and $Ax=w$ with $\norm w\le C$. No spectral measure or weak compactness is needed.
- **<1>13, correct.** The recursion is proved in both directions. Invariance of $\Esm{X}$ under $P$ and $A$ follows from it and is not taken from the definition.
- **<1>14, correct.** The constant $2^s(s+1)!/(\tau^{s+1}a)$ is right for $a\ge1$, and $r^sf=u^\tau$ holds at $0$ for $s=0$ too.
- **<1>15, correct.** $X^{n-\tau}X^\tau=X^n$ gives injectivity of $X^\tau=R^sf(X)$, hence of $f(X)$.
- **<1>16, correct.** $u(1-u^\tau)=\tau\,ua\,q_\tau\le\tau$.

Every truth is used within its hypotheses, and everything cited is a declared input. prose.tex gives the same argument.

## Checked

Script `scratch/review-e1/check.py`, 60 digits for the scalar part.

- Scalars with $a=0$ and $a=10^{j/4}$ for $-24\le j\le24$, so $u$ goes down to $e^{-10^6}$, and $h\in\{3,1,10^{-1},\dots,10^{-6}\}$. The integral formulas hold to $2\cdot10^{-55}$ (tested for $a<100$, $ha<200$). The two identities of <1>8 hold to $2\cdot10^{-61}$. No violation of the bounds in <1>7, <1>10, <1>11 and <1>16, nor of <1>14 for $s\le4$, $\tau\in\{0.1,1,2.5\}$.
- `domain_of_bounded` on the diagonal operator $X=\operatorname{diag}(e^{-k})$, $k\le4\cdot10^6$, $x_k=k^{-s}$. The vector is in the domain exactly for $s>3/2$. At $h=10^{-1},\dots,10^{-5}$ the norms $\norm{D_hx}$ are
  - $s=1.4$: 1.76, 2.73, 3.79, 5.04, 6.54, unbounded as it must be.
  - $s=1.6$: 1.43, 1.82, 2.04, 2.16, 2.24, below $\norm{Ax}\approx2.31$ (truncated sum).
  - $s=2$: 1.149, 1.261, 1.280, 1.282, 1.2825, with $\norm{Ax}=1.2825$.
