# Review 1 of ratio-bank-line
Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol. 2026-12-18.
Verdict: ACCEPT

## Findings
1. **minor**, step <1>2: the step needs the volume on $\RR/\ZZ$ (the measure in \tref{mathlib-addcircle-ioc}, total mass $T$) to equal the Haar
   probability measure (the measure in \tref{mathlib-fourier-l2-basis}) at $T=1$. Neither truth says this, and the step says only "by the definitions of
   the circle measures". The fact is true and definitional: `AddCircle.volume_eq_smul_haarAddCircle : volume = ENNReal.ofReal T • haarAddCircle`
   (Mathlib/Analysis/Fourier/AddCircle.lean:91, proved by `rfl`, same Mathlib as the two truths). Repair: the orchestrator adds this declaration to
   the locator of \tref{mathlib-addcircle-ioc} or of \tref{mathlib-fourier-l2-basis}, and the step cites it.
2. **nit**, statement, item `unitary`: "its Bloch fibre at twist $\alpha$ is $\Qb\alpha$" uses a term that no database entry defines (only the
   prose of \dref{line-kernel} mentions it). The Lean type leaves the clause out, and the kernel identity already carries its content. The orchestrator
   should either drop the clause or define the Bloch transform $B_n$ of steps <1>4–<1>5. The Lean proof needs $B_n$ anyway, as a private
   declaration or as a database entry.
3. **nit**, output `fermi`: the Lean type writes $Q$ but $Q$ is bound by an existential in `unitary`. Step <1>27 settles this, because the kernel
   determines $Q$ uniquely. The interface should say "for the $Q$ of `unitary`", or quantify over every $Q$ with that kernel.
4. **nit**, step <1>15: the hypothesis $n=4p$ is not used there. It matters only from <1>16 on.

## Checked

Statement against the source (variable-bank.md at 277bbb3, §1 "Layout on the line" and "The line operator", W43 item 1, §3 "W43, item 1"). The
source item says unitary, commutes with translation by $M$, fibres $Q_\alpha$, and coarse Fermi projection $\mathbf 1_{(-\pi/2,\pi/2]}(k)$ in the slot
coordinate plus all filled details goes to the fine Fermi projection in $y$. The module says the same, with the line operator given by its kernel. I
checked the kernel form of $\mathbf 1_{(-\pi/2,\pi/2]}$ myself: $\frac1{2\pi}\int_{-\pi/2}^{\pi/2}\ee^{\ii td}dt=\sin(\pi d/2)/(\pi d)$ and
$\frac12$ at $d=0$. The endpoint convention cannot be seen on the line. Filled detail slots are the whole of detail ring 0, by \dref{bank-layout}. The
measurability hypothesis is a genuine addition: the source's $G$ is smooth, and for a non-measurable $G$ the integrand of \dref{line-kernel} need not be
measurable. The statement is true, see the computation below.

Exact computation at $(a,b)=(1,2)$, $N=4$, $M=8$, $D=1$, $h=\frac18$, script `scratch/ratio-bank-line-review/check.py`. I took
$G(x)=\frac{1+x}2+0.9\sin\pi x$ on $(0,1)$, overwritten by $2$ on $(0.3,0.45)$, extended by $G(-x)=1-G(x)$, $G(0)=\frac12$. This $G$ is
measurable, symmetric, discontinuous, not monotone, and leaves $[0,1]$.
- Layout: $c_0=0$, $c'_0=1$. Coarse slots go to sites 0–3, filled detail to 4,5, vacant detail to 6,7.
- Fibres at $\alpha\in\{0.1,0.37,0.5,0.9,1\}$, built from (B1)–(B3) with the windows of \dref{ratio-bank}. At $\alpha=0.1$ the mixing pair is
  coarse $j=0.1$ and detail $q=1.1$, with $G(0.8)=1.43\notin[0,1]$. At $\alpha=0.9$ it is $j=-0.1$ with $G=-0.43$. At $\alpha=1$ it is $j=0$ with
  $G=\frac12$. In every case $\|A_\alpha^*A_\alpha-1\|\le1.2\cdot10^{-15}$ and $\|A_\alpha E_{\rm in}(\alpha)A_\alpha^*-E_M(\alpha)\|\le6\cdot10^{-16}$.
  I checked $\alpha=\frac12$ by hand: coarse $\pm\frac12\mapsto\pm\frac32$, run 1 gives $\frac32\mapsto\frac52$ and $\frac52\mapsto-\frac52$,
  detail 0 gives $\pm\frac12$ and detail 1 gives $\frac72,\frac92$. That is 8 distinct classes mod 8, and run 0 fills $(-2,2]$.
- Exact discrete analogue of steps <1>4–<1>27: on a ring of $L$ periods ($L=6,7$) I set $Q=\frac1L\sum_{k=1}^L\ee^{2\pi\ii\frac kL(m'-m)}A_{k/L}$,
  the kernel of \dref{line-kernel} with the twist integral replaced by the twist grid. Then $\|QQ^*-1\|<10^{-15}$, and
  $\|QP_{\rm in}Q^*-P_{\rm f}\|<2\cdot10^{-15}$, where the ring Fermi projections are built directly from momenta, not through the Bloch transform.
  With the sign of the Bloch phase flipped the error is $0.19$, so the check is sensitive to the conventions.
- Kernel entries by quadrature with breakpoints at the jumps (the integrand is bounded on a compact interval, unlike the prover's sinc cutoff), for
  example $K(0,0)=0.634317$, $K(1,6)=-0.401417$, $K(-3,5)=-0.085533$. The transported $E_8$ entries of <1>19 match <1>21 for $|d|\le3$ to $10^{-12}$.
  I do not rest on the prover's check.py.

Steps, each re-derived before reading the justification:
- <1>1: $\ZZ\ni x\mapsto(x\bmod n,\lfloor x/n\rfloor)$ is a bijection onto $\upto n\times\ZZ$. Regrouping a sum of nonnegative terms gives the norm.
- <1>2: `measurePreserving_equivIoc` with $T=1$, $a=0$ maps volume to Lebesgue measure on $\mathrm{Ioc}\,0\,1=(0,1]$, matching $I$. The inverse is the
  continuous quotient map. For measurable $S$, $f(S)=g^{-1}(S)$ is measurable and has measure $\mathrm{vol}(S)$, so both maps are measure-preserving.
  At $T=1$, volume $=\mathrm{ofReal}(1)\cdot$haar $=$ haar. This fact is outside both truths (finding 1).
- <1>3: $\|F_\alpha\|^2=\sum_r|F_\alpha(r)|^2$, a finite sum, and a finite union of null sets is null.
- <1>4: the inverse of `fourierBasis.repr` sends `single k 1` to `fourierLp 2 k`, which is $\ee^{2\pi\ii k\alpha}$ (coe_fourierBasis, fourier_coe_apply,
  $T=1$). After reversal $k=-m$, so $\sv{r+mn}\mapsto\ee^{-2\pi\ii\alpha m}\sv r$. Finite sums give the formula.
- <1>5: the coordinate of $v$ at $r+mn$ is the reversed entry at $-m$, that is fourierCoeff at $-m$, which is $\int_0^1\ee^{2\pi\ii m\alpha}F_\alpha(r)d\alpha$
  by fourierCoeff_eq_intervalIntegral with $T=1$, $a=0$ and $\mathrm{fourier}(m)$. $L^2\subset L^1$ on a set of mass 1. The adjoint is the inverse
  because $B_n$ is unitary. The sign agrees with the truth: the coefficient at $n$ is $\int e_{-n}f$.
- <1>6: $A_\alpha=\Qb\alpha\Pi$, with $\Pi$ the permutation $\sv r\mapsto\sv{\sigma(r)}$ from \mref{bank-layout.bijection}. A unitary composed with a
  permutation is unitary. The twist lies in $(0,1]$, as \mref{ratio-bank-unitary.unitary} requires.
- <1>7: the first label in $(s,s+n]$ is $\alpha+\lfloor s-\alpha\rfloor+1$, and in $[s,s+n)$ it is $\alpha+\lceil s-\alpha\rceil$. Distinct labels differ
  by an integer of modulus $<n$, and the geometric sum of a nontrivial $n$th root of unity vanishes.
- <1>8: $A_\alpha(r',r)=\sum_\ell\overline{e_\ell(s)}\,\langle\sv{r'},\Qb\alpha e_\ell\rangle$, summed over finitely many $k$ with $\ell=k+\alpha$ and
  indicators of intervals in $\alpha$. The amplitudes are $\cos/\sin(\frac\pi2G(\cdot/h))$ and $\ee^{\ii\pi s_DG(\cdot/h)}$ composed with affine maps of
  $\alpha$. This is the one place where measurability of $G$ is used, and the step says so. The measurability claimed follows.
- <1>9, <1>10: the coordinates of $A_\alpha F_\alpha$ are finite sums of products of measurable functions, using <1>8 again. The norm is preserved
  pointwise, and $A_\alpha^*$ (conjugate entries, also measurable) is a pointwise two-sided inverse.
- <1>11: $Q=B^*UB$ is unitary, and $BQB^*=U$.
- <1>12: $B\sv z=\ee^{-2\pi\ii\alpha m}\sv r$, $U$ gives $\ee^{-2\pi\ii\alpha m}A_\alpha(\cdot,r)$, and <1>5 at $y=r'+m'M$ gives
  $\int_0^1\ee^{2\pi\ii\alpha(m'-m)}A_\alpha(r',r)d\alpha$, which is \dref{line-kernel}. The integrand is measurable by <1>8, which the step cites, and
  bounded by 1.
- <1>13, <1>14: $B^*(\ee^{2\pi\ii\alpha}F)(r+mM)=(B^*F)(r+(m+1)M)=(TB^*F)(r+mM)$, so $BTB^*$ is multiplication by $\ee^{2\pi\ii\alpha}$. The scalar
  commutes with $A_\alpha$, so $TQ=QT$, and $T^{-1}$ follows.
- <1>15: $B_n^*(S_\alpha F)(r+mn)$ is $(B_n^*F)(r+1+mn)$ for $r<n-1$, and $\int\ee^{2\pi\ii\alpha(m+1)}F_\alpha(0)=(B_n^*F)((m+1)n)$ for $r=n-1$.
- <1>16: $e_j(r+1)=\ee^{2\pi\ii j/n}e_j(r)$. At the seam, $\ee^{2\pi\ii\alpha}e_j(0)=\ee^{2\pi\ii j}e_j(0)=e_j(n)=\ee^{2\pi\ii j/n}e_j(n-1)$.
- <1>17: $2\pi j/n\in(-\pi/2,3\pi/2]$ for $j\in(-p,3p]$, and the arc $(-\pi/2,\pi/2]$ is exactly $j\in(-p,p]$. The retained labels are $k+\alpha$ with
  $k=-p,\dots,p-1$ for every $\alpha\in(0,1]$. The entries $\sum_je_j(r)\overline{e_j(s)}$ are continuous in $\alpha$.
- <1>18: the pointwise projection has norm $\le1$ and is idempotent and self-adjoint, and integration carries this over to $L^2$.
- <1>19: the phase is $\ee^{2\pi\ii\alpha(m-m')}\ee^{2\pi\ii j(r-s)/n}=\ee^{2\pi\ii j(x-x')/n}$, because $j-\alpha\in\ZZ$. Only finite sums occur.
- <1>20, <1>21: $\int_0^1f(k+\alpha)d\alpha=\int_k^{k+1}f$, and the pieces tile $(-p,p]$. With $t=2\pi j/n$ the integral is $\frac1{2\pi}\int_{-\pi/2}^{\pi/2}$,
  which equals $\frac12$ at $d=0$ and $\sin(\pi d/2)/(\pi d)$ otherwise (checked numerically for $n=8$, $|d|\le3$).
- <1>22: finitely supported vectors are dense in $\ell^2$, and bounded operators that agree on a dense set agree.
- <1>23: <1>18–<1>21 with $n=M=4b$, $p=b$, and uniqueness by <1>22. This also shows that $P_{\rm f}$ exists.
- <1>24: $(B_M v)_\alpha(\mathrm{site}(x))=\sum_m\ee^{-2\pi\ii\alpha m}v(\mathrm{site}(x)+mM)=\sum_m\ee^{-2\pi\ii\alpha m}v(\mathrm{site}(x+mn))$,
  which is the $B_n$ component at slot $x$. The three streams partition $\ZZ$ by the bijection.
- <1>25: the coarse block is <1>18–<1>21 with $n=N$, $p=a$. The identity and the zero are invariant. There are no cross terms.
- <1>26: the range of $E_N(\alpha)\oplus1\oplus0$ is the span of $e^N_j$, $j\in(\ZZ+\alpha)\cap(-a,a]$, together with detail ring 0. That is the left
  side of \mref{ratio-bank-unitary.fills} at $\delta=0$. The right side, $q\in(-b,b]$, is the range of $E_M(\alpha)$. A unitary maps orthogonal
  complements onto orthogonal complements. The computation above confirms this at five twists.
- <1>27: $BQP_{\rm in}Q^*B^*=U\,M_{E_{\rm in}}U^*=M_{A E_{\rm in}A^*}=M_{E_M}=BP_{\rm f}B^*$.

Point by point on the questions in the brief:
- Measurability of $G$ is used only in <1>8, and through it in <1>9, <1>10 and <1>12. Each of those steps cites <1>8. The $E_n$ entries are continuous
  and do not involve $G$.
- The truths: period $T=1$ throughout. Haar mass 1 equals volume mass 1 at $T=1$ (finding 1). The interval is $\mathrm{Ioc}(0,1)=(0,1]=I$, which is the
  twist interval including $\alpha=1$. The characters are $\ee^{+2\pi\ii n x}$, the coefficient is $\int e_{-n}f$, and the reversal in <1>4 is consistent
  with $(B\sv{r+mn})_\alpha=\ee^{-2\pi\ii\alpha m}\sv r$ and with the twisted sector $\eta=\ee^{2\pi\ii\alpha}$ of \dref{plane-wave}: the fibre satisfies
  $F_\alpha(r+n)=\ee^{2\pi\ii\alpha}F_\alpha(r)$.
- Exchanges and limits: none is infinite. <1>4 is stated only for finitely supported $v$. <1>12, <1>13, <1>15 and <1>19 use only site vectors or the
  closed form of $B^*$. <1>20 exchanges a finite sum with an integral. Every extension to all of $\ell^2$ goes through boundedness and density (<1>22)
  or through unitarity of the pieces.

Not checked: the Lean feasibility of <1>2–<1>3 (the transport between `Lp` on the subtype `Ioc` with comap volume and $L^2$ of the restricted
measure), beyond the fact that the needed declarations exist.

## Resolution (orchestrator, Claude Opus 5.5, 2026-12-18)
I checked all four findings and fixed them. The module is accepted.
1. A new blessed truth `mathlib-addcircle-haar-volume` (`AddCircle.volume_eq_smul_haarAddCircle`, signature recorded) is declared in the interface and cited in step <1>2.
2. The Bloch-fibre clause is dropped from the statement of `unitary`. The interface notes say that the kernel identity carries it, because \dref{line-kernel} is the twist integral of the fibres.
3. The type of `fermi` now says "for the $Q$ of `unitary` (its kernel determines it)".
4. Step <1>15 is stated for every positive integer $n$, and $n=4p$ is introduced in <1>16.
