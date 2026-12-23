# Review 1 of majorana-odd-weight
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT

## Findings
1. **nit**, step <1>9: it uses two notions that it does not cite and the interface does not declare: the net on the
   circle underlying $A$ (`local-mobius-net-to-circle-net`) and the irreducible covariant sector of
   `majorana-odd-sector.sector` (a) (`covariant-sector`, "that notion"). Repair: declare both as definition inputs and
   cite them in <1>9. The mathematics does not change.
2. **nit**, `statement` in `module.toml`: "there are $\pi$ and $V$" does not say what they are. `lamport.tex` does (maps
   $\pi_I\colon\BH H\to\BH K$ for all proper arcs, a homomorphism $V$ of the covering group into the unitaries of $K$).
   Copy that wording.

## Checked
**Statement.** The output type equals `exists_isMobiusSector_majoranaOdd` of `scratch/law/G11/Statements.lean`, compared
by script up to white space. The text says the same. It is not vacuous: the last clause of the net output of
`majorana-even-net` is the hypothesis on $U$ word for word, so that net satisfies all hypotheses on $A$.

1. **Fields from the odd sector.** `nontrivial`, `family`, `localisable`, `irreducible` of `IsCovariantSector`
   (`lean/CftAnyons/Defs/CovariantSector.lean`) and of `IsMobiusSector` are the same formulas, both for `A.toCircleNet`,
   on all proper arcs. The hypothesis on $R(x)=U([\rho_x])$ is met: `spinor-mobius.exists` (d) with $\theta=2\pi x$
   gives the same eigenvalues, two bounded complex linear maps that agree on the $\delta_n$ are equal, and (c) gives the
   localisation condition for every set $S$. The other three fields are proved in the module: `continuous` <1>6,
   `covariant` <1>11, `positiveEnergy` <1>17.
2. **Covariance on all of $A(I)$.** Re-derived. $U([p])ZY=Y'V(p)$ holds since $Y$ and $U([p])$ are unitary. The
   relation of $Y'$ is used only for $b\in A(J)$, which is the covariance of $A$, and that of $Y$ only for $a\in A(I)$.
   `even-algebra-rules.commutant` holds for any set $V\subseteq h$; its condition on $j$ is `even-algebra-rules.invariant`,
   and with `even-algebra-rules.generator` its criterion is $Za=aZ$ on the generators. No density and no normality is
   needed. `localisable` is for every proper arc, `majorana-space` is defined by turns, and $[p]I$ is the direct image.
   So an arc with infinity in it, or moved over infinity, is no special case.
3. **Both matrices $\pm g$.** The hypothesis on $U$ is for every admissible $r$, and $u(-g)=-u(g)$ is admissible for the
   class of $g$. The two operators differ by the parity $P$, which is $1$ on $j(H)$, so there is no contradiction.
   On $j_1(K)$ they differ by a sign, and $V$ is defined on the covering group through $g_p$, so no choice is made.
4. **Sign and factor.** $g_{\rho_x}v(t)=v(t+x)$, and $\theta/2=\pi x$. By hand: moving $f$ by $+x$ turns multiplies
   $x_n=\sqrt2\,\overline{\hat f(n)}$ by $e^{2\pi ixn}$, and the reality condition adds $e^{i\pi x}$. Numerically, for
   three functions on arcs, two of them with infinity inside, the phases $e^{+2\pi ix(n+1/2)}$ move the support by $+x$
   and the opposite sign moves it by $-x$. With five modes: the convention $c(f)\Omega+ic(if)\Omega=0$ makes the creation
   part complex linear, $Wc(f)=c(rf)W$ holds for the diagonal $W$ with the eigenvalues $e^{2\pi ixE_S}$, the vector
   $b_{\{0\}}$ has the eigenvalue $e^{i\pi x}$, so the weight $+\frac12$, and the full turn is the parity.
5. **Weight spaces and heat.** <1>15 is right for the inner product that is linear in the second entry, and the choice of
   $x$ gives the factor $-1$. <1>14 and <1>16 hold for every real $a$, also negative. The dimensions
   $1,1,1,1,2,2,3,4,5,6,\dots$ at $a=\frac12,\frac32,\dots$ give at $t=1$ the sum $0.98091451$, equal to
   $\frac12\bigl(\prod(1+q^{n+1/2})-\prod(1-q^{n+1/2})\bigr)$, $q=e^{-1}$, up to the truncation at $a\le30$. The bound over finite sets of $a$ in
   <1>18 gives the summability over all real $a$, since the terms are nonnegative.
6. **Least weight.** A set with an odd number of elements is not empty, all terms are positive, and $\{0\}$ attains
   $\frac12$. By <1>16 $K_{1/2}\ne0$.
7. **Continuity.** The topology is induced by $(g,\varphi)\mapsto(g,\varphi(0))$, so the matrix is continuous. The last
   clause of `fock-representation-rules.unitary` is for an arbitrary topological space and gives the orbits on $F$, and
   $j_1$ carries this to $K$.

The other steps, <1>4, <1>5, <1>10 and <1>12, were re-derived and are right. All module inputs are `verified`. The
remark is right and is not used. Script: `scratch/majorana-odd-weight-review/check.py`.
