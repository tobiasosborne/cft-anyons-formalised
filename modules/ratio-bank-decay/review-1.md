# Review 1 of ratio-bank-decay
Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol. 2026-12-18.
Verdict: ACCEPT

## Findings

1. **minor**, preamble, steps ⟨1⟩4 and ⟨1⟩12: three definitions are used but neither cited nor declared
   as inputs. The parameters $N,M,D,h,s_D$ and the bound $0<h<\frac14\min(a,D)$ come from
   \dref{ratio-bank-data}, not from \dref{bank-windows}. The plateau values $G=0$ on $(-\infty,-1]$ and
   $G=1$ on $[1,\infty)$ used in ⟨1⟩4 come from \dref{symmetric-transition}. The periodic extension of the
   layout used in ⟨1⟩12 is in \dref{bank-layout}, not in \dref{line-kernel} as cited. Repair: add these
   three definitions to the interface inputs and cite them at those three places. Nothing in the argument
   changes.
2. **nit**, step ⟨1⟩19: the extension of the offsets "to all periods" is redundant. \mref{bank-layout.offsets}
   is already stated for every integer slot $x$ and $u$, and so is `bankLayout_offsets` in Lean. The sentence
   is correct and can stay or go.
3. **nit**, output type: `b/a` should read `(d.b : ℝ) / d.a`, so that the division is not read in ℕ.
4. **nit**, step ⟨1⟩2: the statement already appears in \dref{ratio-bank-data} as $0<h<\frac14\min(a,D)$.
   The step can cite it instead of re-deriving it.

## Checked

Statement against the source. W43 item 3 of `research/variable-bank.md` at 277bbb3 claims
$\abs{\langle\delta_y,Q\delta_z\rangle}\le C\exp(-c\abs{y-z}^{1/s_0})$ for $1+\delta\le b/a\le C_r$ with $c,C$
depending on $s_0,\delta,C_r$. The source's $F_*,\kappa$ are functions of $s_0$ for its fixed Gevrey cutoff.
The module keeps them as parameters of an explicit hypothesis \dref{gevrey-fourier-bound}. This is a faithful
generalisation, as the interface notes say, and the quantifier order in the Lean type ($\exists c\,C$ before
$\forall$ bank) gives the claimed uniformity. The entry $\Kl{y}{z}$ is the matrix element of $Q$ by
\mref{ratio-bank-line.unitary}.

Re-derived before reading the justifications:

- ⟨1⟩2–⟨1⟩3. $h/a=D/(4b)$, $h/D=a/(4b)$, both in $(0,\frac14)$. $h/M=aD/(16b^2)=u(1-u)/16$ with $u=a/b$.
  From $1/C_r\le u\le 1/(1+\delta)$: $1-u\ge\delta/(1+\delta)$, $b/D=1/(1-u)\le B$, $h/M\ge L$.
- ⟨1⟩4. Values on $(-\infty,-1]$: $\Phi,\Psi,E,E_2=0,1,1,0$. On $[1,\infty)$: $1,0,0,1$, the last from
  $-\ee^{\ii\pi s_D}=1$ for both signs. Matches \dref{bank-windows}.
- ⟨1⟩5–⟨1⟩7, question 1 of the brief. Product rule for $W_+$: the term $h^{-1}\Phi'(j/h)\Psi((j-2a)/h)$ is
  nonzero only for $j\in[-h,h]$, where $(j-2a)/h\le(h-2a)/h<-1$ iff $h<a$, so $\Psi=1$ there. The term with
  $\Psi'$ lives on $[2a-h,2a+h]$, where $j/h>1$ iff $h<a$, so $\Phi=1$. Elsewhere both sides vanish. So the
  formulas hold on all of $\RR$. For $V$: $E_2'$ lives on $[-D-h,-D+h]$ where $(q-D)/h<-1$ iff $h<D$, so
  $E=1$. $E'$ lives on $[D-h,D+h]$ where $(q+D)/h>1$, so $E_2=1$. $h<a$ and $h<D$ are exactly what is needed.
  Supports $[-h,2a+h]$, $[-2a-h,h]$, $[-D-h,D+h]$ confirmed. The profiles and the sign $s_D=(-1)^{D+1}$ are
  those of \dref{bank-windows} and \dref{gevrey-fourier-bound}, and the two windows are numerically equal to the
  piecewise form used in the proof (max deviation $1.6\cdot10^{-16}$ on a grid of $2\cdot10^4$ points).
- ⟨1⟩8–⟨1⟩11, question 2. With $x=A+ht$, $\int h^{-1}f((x-A)/h)\ee^{-2\pi\ii\xi x}dx=\ee^{-2\pi\ii\xi A}\hat f(h\xi)$.
  \tref{mathlib-fourier-deriv}: `Real.fourier_deriv` needs `Integrable f`, `Differentiable ℝ f`,
  `Integrable (deriv f)`; all three hold for smooth compactly supported $W$. Its convention,
  `Real.fourier_real_eq` with `fourierChar x = exp(2πix)`, is $\int\ee^{-2\pi\ii vw}f(v)dv$, the same as in
  \dref{gevrey-fourier-bound}. Hence $\abs{\hat W(\xi)}\le 2F\ee^{-\kappa(h\abs\xi)^p}/(2\pi\abs\xi)$.
- ⟨1⟩13, ⟨1⟩15, question 3. From the Lean statements `lineKernel_coarse` and `lineKernel_detail`:
  the $W_+$ term is $\ee^{2\pi\ii Dy/M}\int W_+(j)\ee^{-2\pi\ii j(x/N-y/M)}dj$, so $\xi=x/N-y/M=-\Delta/M$ with
  $\Delta=y-Mx/N$. The detail integrand phase is $\ee^{2\pi\ii q(y/M-u/(2D))}=\ee^{-2\pi\ii q\xi}$ with
  $\xi=u/(2D)-y/M=-\Delta/M$. Normalisations $(NM)^{-1/2}$ and $(2DM)^{-1/2}$ agree with Lean. Prefactors:
  $M/\sqrt{NM}=\sqrt{b/a}\le\sqrt{C_r}$, $M/\sqrt{2DM}=\sqrt{2b/D}\le\sqrt{2B}$. Exponent
  $\kappa(h\abs\xi)^p=\kappa((h/M)\abs\Delta)^p\ge\kappa L^p\abs\Delta^p$.
- ⟨1⟩12, question 4. $z=z_0+mM$ uniquely; the bijection gives a unique (stream, slot $v_0$) at $z_0$; slot
  $v_0+mn$ sits at $z$. A slot $w=w_0+m'n$ at $z$ has site $\mathrm{site}(w_0)+m'M$ with
  $\mathrm{site}(w_0)\in\upto M$, so $m'=m$ and $w_0=v_0$. Existence is all the later steps need.
  Checked on the layouts of $(1,2)$, $(2,3)$, $(3,5)$: the first-period sites are a permutation of $\upto{M}$.
- ⟨1⟩17–⟨1⟩18, question 5. $\abs{\Kl yz}\le1$ by Cauchy–Schwarz on a unitary. For $\abs\Delta<1$,
  $\abs\Delta^p\le1$, so $A_0\ee^{-c\abs\Delta^p}\ge\ee^{c(1-\abs\Delta^p)}\ge1$. The constant $A_0\ge\ee^c$
  absorbs it. The two ranges cover every $\Delta$, and $\Delta$ is defined for every $(y,z)$ through the
  stream of $z$, for the coarse stream and both detail rings.
- ⟨1⟩19–⟨1⟩21, question 6. Coarse offset $4(c_i-bi/a)+r(1-b/a)\in[-3(C_r-1),4)$; detail offset at most
  $6+2B$ in modulus, both for all integer slots (Lean `bankLayout_offsets`, which states exactly these). So
  $\abs{y-z}\le\abs\Delta+K$. Subadditivity of $t\mapsto t^p$ for $0<p<1$ via $r\le r^p$ on $[0,1]$: correct.
  Then $\abs{y-z}^p\le\abs\Delta^p+K^p$ and $C=A_0\ee^{cK^p}$.
- Question 7, constants. $B$, $L$, $K$, $c$, $A_0$, $C$ are formulas in $s_0,F,\kappa,\delta,C_r$ only. The chain
  rests on $h/M=u(1-u)/16$, $\sqrt{b/a}$, $\sqrt{2b/D}$ and the offsets, all functions of $u$ alone, so
  nothing grows with $a$, $b$ or $\gcd(a,b)$. By hand, with general $F,\kappa$ and $s_0=2$ ($p=\frac12$):
  - $(a,b)=(1,2)$, $\delta=1$, $C_r=2$: $B=2$, $L=1/64=h/M$ (tight), $b/D=2=B$ (tight), $K=\max(4,3,10)=10$,
    $c=\kappa/8$, $A_0=\max(\ee^c,\,2\sqrt2F/\pi,\,2F/\pi)$. With $F=22$, $\kappa=2.5$: $c=0.3125$,
    $A_0=19.807$, $C=19.807\,\ee^{0.3125\sqrt{10}}=53.21$.
  - $(a,b)=(2,3)$, $\delta=\frac12$, $C_r=2$: $B=3$, $L=1/96\le h/M=1/72$, $b/D=3=B$, $K=\max(4,3,12)=12$,
    $c=\kappa/\sqrt{96}$, $A_0=\max(\ee^c,\,2\sqrt2F/\pi,\,\sqrt6F/\pi)$. With $F=22$, $\kappa=2.5$:
    $c=0.25516$, $A_0=19.807$, $C=47.94$.
  My script printed the same values.
- Question 8, numerics (scripts in `scratch/ratio-bank-decay-review/`, written from the definitions; the
  prover's scratch was not read).
  - Transition: the W19′ cutoff at $s_0=2$, $\beta(x)=\exp(-2/(1-x^2))$, $G=\int_{-1}^x\beta/\int\beta$,
    computed by composite 8-point Gauss–Legendre ($2\cdot10^4$ cells), $G(0)=0.5$ and $G(1)=1$ to
    $10^{-15}$.
  - Fourier constants: $\abs{\hat f(\eta)}$ for the six profiles $\Phi',\Psi',E'_\pm,E'_{2,\pm}$ on
    $\abs\eta\le90$, kept where above the roundoff floor $10^{-13}$ (that is $\abs\eta\lesssim62$–$67$).
    $\sup\abs{\hat f}\ee^{\kappa\sqrt{\abs\eta}}$ is $13.44$ at $\kappa=2$, $21.59$ at $\kappa=2.5$ and
    $35.17$ at $\kappa=3$, attained at $\eta\approx0.95$ ($E',E_2'$) or $\eta\approx0.5$ ($\Phi',\Psi'$).
    At the end of the resolved range the weighted quantity has fallen to $4\cdot10^{-6}$ of its maximum
    at $\kappa=2.5$. I took $\kappa=2.5$ and $F=22$ (2% margin over the sampled sup). This is an estimate,
    not a certificate, for $\abs\eta>67$; it rests on the asymptotic rate $2\sqrt\pi\approx3.54>2.5$ of the
    endpoint singularity $\ee^{-1/(1-x)}$.
  - Kernel: $\Kl yz$ from the verified Fourier formulas, with $\hat W_\pm,\hat V$ computed directly by
    quadrature of the windows (the proof's integration by parts was not used), for $(a,b)=(1,2)$, $(2,3)$
    ($s_D=+1$) and $(3,5)$ ($D=2$, $s_D=-1$), every $z$ of one period, and all $y$ with $\abs{y-z}\le3000$.
    Sanity: the column norms $\sum_y\abs{\Kl yz}^2$ equal $1$ to $10^{-10}$ in every case, and the
    factored formulas of ⟨1⟩13 and ⟨1⟩15 agree with the unfactored integrals to $1.5\cdot10^{-14}$.
  - Result: $\max\abs{\Kl yz}/(C\ee^{-c\abs{y-z}^{1/2}})$ is at most $2.5\cdot10^{-2}$ for $\abs{y-z}\le12$
    and at most $6.7\cdot10^{-3}$ beyond, in all three banks. The intermediate bound
    $\abs{\Kl yz}\le A_0\ee^{-c\abs\Delta^{1/2}}$ of ⟨1⟩18 holds with ratio at most $4.8\cdot10^{-2}$.
    Sample at $(1,2)$: $\abs{y-z}=0,1,20,100,1000,3000$ give $\max\abs K=0.72$, $0.48$, $7.4\cdot10^{-2}$,
    $2.1\cdot10^{-3}$, $5.1\cdot10^{-10}$, $3.1\cdot10^{-15}$ against bounds $53.2$, $38.9$, $13.2$, $2.34$,
    $2.7\cdot10^{-3}$, $2.0\cdot10^{-6}$. The bound holds near the diagonal as well as far from it.
    The hypothesis \dref{gevrey-fourier-bound} has an example, up to the caveat on large $\eta$ above.
