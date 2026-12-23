# Review 1 of split-of-commuting-factors
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (xhigh). 2026-12-23.
Verdict: ACCEPT

No blocker and no major. The statement is true as written and the proof is complete, given the two outputs of
`vector-state-transport`. That module is still `open`; its proof was not reviewed here.

## Findings
1. **minor**, statement and Lean type: two of the five density hypotheses are redundant. $M'\cap N'$ is contained in $M'$
   and in $N'$, so density of $(M'\cap N')\Omega$ gives density of $M'\Omega$ and of $N'\Omega$. The statement is not wrong,
   only longer than needed, and every user has to supply two facts that follow from a third. Repair: drop `hΩM'` and
   `hΩN'` from the interface and from the statement, and say in <1>9 <2>2 that both densities follow from that of
   $(M'\cap N')\Omega$ by inclusion (in Lean `h.mono (Set.image_mono Set.inter_subset_left)`, and `inter_subset_right`;
   I compiled both). Adapt remark (2). If the hypotheses are kept for readability, the proof stands unchanged.
2. **nit**, preamble: $\mathbb C[S]$ is only the vector space of finitely supported functions here, not the monoid algebra.
   The text says so. In Lean `S →₀ ℂ` is enough.
3. **nit**, <1>9 <2>3: for Lean no approximating sequence is needed. The set of $f\in L$ that lie in $Y$ is closed and
   additive and contains the indicators $J_A\zeta$ with $\mu(A)<\infty$, so `MeasureTheory.Lp.induction` for exponent
   $2\ne\infty$ gives $Y=L$ directly.

## Checked
- **Statement, degenerate cases.** $H=0$: $K=0$ and $W=0$ is the unitary. $\mu=0$, or $\chi_1=\chi_2=0$: with $a=b=1$
  the hypothesis gives $\Omega=0$, and density gives $H=0$. Finite dimension: $M\Omega$ and $(M'\cap N')\Omega$ dense for
  type I factors on $K_1\otimes K_2\otimes K_3$ force $k_1\ge k_2k_3$, $k_2\ge k_1k_3$ and $k_3\ge k_1k_2$, so all are $1$ and
  $H$ is a line, where the conclusion holds. With all three infinite dimensional and separable the hypotheses can be met,
  so the statement is not empty. No separability of $H$ and no finiteness of $\mu$ is used: a nonzero value of a
  square-integrable simple function is taken on a set of finite measure.
- **Factoriality is needed.** The example in the notes ($M=N$ diagonal on $\mathbb C^2$) is right: $\chi_1=\chi_2=\frac12\sum_ie_i\otimes e_i$
  over a point satisfies the hypothesis, and $2\ne4$.
- **Use of the hypotheses.** $M\Omega$: cyclicity in <1>10 and <1>13. $N\Omega$: <1>13. $M'\Omega$, $N'\Omega$: <1>9.
  $(M'\cap N')\Omega$: <1>12. Centre of $M$: <1>11 <2>2. Centre of $N$: <1>11 <2>3. Commutation of $M$ and $N$: (R) for $\pi$.
- **The three representations.** (R) holds for $\pi$, $\tau$ and $\lambda$. In $\pi(st)$ it is $a'\in M$ and $b\in N$ that are
  exchanged, and the adjoint uses that $a^*$ and $b^*$ commute. The $L^2$ case follows almost everywhere.
- **<1>7 and <1>8.** $\|\alpha(w)\|^2=2\operatorname{Re}\langle f_1,f_2\rangle\le\frac12\|f_1+f_2\|^2=\|\beta(w)\|^2$ with the factor
  $2^{-1/2}$ in $\chi$. So $D$ is well defined and a contraction. It intertwines on $E^\perp$ too, because $E$ is invariant
  under $\lambda(s^*)$.
- **<1>9.** $J_A(m'\otimes n')$ intertwines $\tau$ and $\lambda$, the set $L_0$ is a subspace, and <1>5 applies to $M'\Omega$ and $N'\Omega$.
- **<1>11.** $Q$ commutes with $M\otimes1$, $M'\otimes1$, $1\otimes N$ and $1\otimes N'$. The slice $l_y^*Ql_{y'}$ lies in $M'\cap M''=M'\cap M$,
  the other slice in $N'\cap N$. Comparing them at a unit vector $e$ gives $Q=\gamma_{e,e}1$, and $Ve\ne0$ gives $Q=1$.
- **Inputs.** `vector` is used in <1>10 with $(K,L,\eta,\chi):=(H\hat\otimes H,H,\Omega\otimes\Omega,\Omega)$ and in <1>13 with
  $(H,H\hat\otimes H,\Omega,\Omega\otimes\Omega)$. The direction of the intertwiners and the closure hypothesis are right both times.
  `equivalence` is used with $V$ and $V'$ in the right directions.
- **Final identity.** $Wab\,W^*=\tau(s)WW^*=a\otimes b$.
- **Lean type.** It elaborates against the current library (with `sorry` for the proof), and `Monoid (M × N)` and
  `StarMul (M × N)` are found by instance search. It says the same as the statement: $z\in M$ and $z\in M'$ is the centre,
  `compLpL` is the pointwise action almost everywhere, `a (b Ω)` is $ab\Omega$, and `W.conjStarAlgEquiv x` is $WxW^*$.

## Orchestrator
Finding 1 entered on 2026-12-23: `hΩM'` and `hΩN'` dropped from interface, statement, proof and Lean. Findings 2 and 3 passed on to the Lean proof.
